(* IF10B R2 diagnostic: stream the retained graph to a file, not PIDE.
   The graph's edges and root oracle counts have the same meaning as in R1.
   Non-target node propositions are omitted by default; opt in to full text
   via IF10B_FULL_NODE_PROPS=1. No completeness or axiom PASS is implied. *)
local
  val ctxt = @{context};
  val path = (case OS.Process.getEnv "IF10B_RECORDED_OUTPUT" of
      SOME p => if p = "" then OS.FileSys.tmpName () else p
    | NONE => OS.FileSys.tmpName ());
  val out = TextIO.openOut path;
  val full_props = OS.Process.getEnv "IF10B_FULL_NODE_PROPS" = SOME "1";
  fun clean s = String.translate (fn #"\t" => " " | #"\n" => " " | #"\r" => " " | c => str c) s;
  fun emit xs = TextIO.output (out, "IF10\t" ^ space_implode "\t" (map clean xs) ^ "\n");
  fun progress xs = (emit ("PROGRESS" :: xs); TextIO.flushOut out);
  val seen = Unsynchronized.ref (Inttab.empty : unit Inttab.table);
  val count = Unsynchronized.ref 0;
  fun print_prop t = Syntax.string_of_term ctxt t;
  fun important name = List.exists (fn n => Long_Name.base_name name = n)
    ["ri_rc_b_supplied_match", "ri_rc_b_supplied_trace_match", "ri_if10_supplied_star_match"];
  fun walk parent (Proofterm.PBody {thms, ...}) =
    List.app (fn (i,node) =>
      let
        val id = "node:" ^ string_of_int i;
        val _ = emit ["EDGE", parent, id];
      in if Inttab.defined (!seen) i then () else
        let
          val _ = seen := Inttab.update (i, ()) (!seen);
          val _ = count := !count + 1;
          val (name,index) = Proofterm.thm_node_name node;
          val prop = if full_props orelse important name then
            print_prop (Proofterm.thm_node_prop node) else "[not rendered]";
          val _ = emit ["NODE", id, name, string_of_int index, prop];
          val _ = if !count mod 500 = 0 then progress ["NODES", string_of_int (!count)] else ();
        in walk id (Future.join (Proofterm.thm_node_body node)) end
      end) thms;
  fun group (name, ts) =
    let
      val _ = if null ts then error ("Empty fact group: " ^ name) else ();
      fun one (i,t) =
        let val id = "root:" ^ name ^ ":" ^ string_of_int (i+1);
            val _ = progress ["ORACLE_BEGIN", id];
            val _ = emit ["ROOT", id, print_prop (Thm.prop_of t)];
            val _ = emit ["ORACLE_COUNT", id, string_of_int (length (Thm_Deps.all_oracles [t]))];
            val _ = progress ["WALK_BEGIN", id];
            val _ = walk id (Proofterm.strip_thm_body (Thm.proof_body_of t));
        in progress ["ROOT_DONE", id, string_of_int (!count)] end;
    in List.app one (map_index I ts) end;
  fun run () =
    (progress ["START", "groups", string_of_int (length IF10_Targets.groups),
       if full_props then "full_node_propositions" else "selected_node_propositions"];
     List.app group IF10_Targets.groups;
     emit ["RECORDED_GRAPH_END", "NOT_A_COMPLETE_AXIOM_AUDIT"];
     TextIO.flushOut out);
in
  val _ = writeln ("IF10B recorded graph file: " ^ path);
  val result = Exn.capture run ();
  val _ = TextIO.closeOut out;
  val _ = Exn.release result;
  val _ = writeln ("IF10B_RECORDED_GRAPH_FINISHED: " ^ path ^
    " (" ^ string_of_int (!count) ^ " nodes; retained graph only)");
end;
