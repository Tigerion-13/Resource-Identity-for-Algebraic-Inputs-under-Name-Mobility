theory RI_EXT4_Axiom_Diagnostics
  imports "RI_EXT4_Preservation.RI_EXT4_Typed_Preservation"
begin

ML \<open>
(* Candidate for Isabelle2026, not locally compiled. This is a dependency
   inventory, NOT a whitelist. Type-class obligations require review. *)
local
  val ctxt = @{context};
  val ext_targets = map (fn n => (n, Proof_Context.get_thms ctxt n)) ["ri_ext_forwarding_dimension", "ri_ext_forwarding_reduction", "ri_ext_acquisition_enabling", "ri_ext_selected_vsync", "ext_thin_exact_iff", "ext_section_factor", "ri_ext_uniform_preservation", "ri_ext_every_section_preserves", "ri_ext_typed_uniform_preservation", "ri_ext_typed_every_section"];
  val thy = @{theory};
  val line = (fn xs => writeln ("EXT4_AXIOM\t" ^ space_implode "\t" xs));
  val axioms = Theory.all_axioms_of thy;
  val level = Proofterm.get_proofs_level ();
  val _ = line ["PROOF_RECORD_LEVEL", string_of_int level];
  val _ = if Proofterm.proof_enabled level then () else
    error "Traditional proof terms not enabled; record_proofs=2 required";
  fun atom (Proofterm.PAxm (name, _, _)) (ax, m, cl) = (insert (op =) name ax, m, cl)
    | atom Proofterm.MinProof (ax, m, cl) = (ax, m+1, cl)
    | atom (Proofterm.PClass (T, c)) (ax, m, cl) =
        (ax, m, insert (op =) (Syntax.string_of_typ ctxt T, c) cl)
    | atom _ a = a;
  fun body_atoms body accum =
    Proofterm.fold_proof_atoms false atom [Proofterm.proof_of body] accum;
  fun inventory th =
    let val body = Thm.proof_body_of th;
        val start = Proofterm.fold_proof_atoms true atom [Proofterm.proof_of body] ([], 0, []);
    in Proofterm.fold_body_thms (fn {body = b, ...} => body_atoms b) [body] start end;
  (* Positive control uses an existing HOL axiom fact, not a new axiom. *)
  val (control, missing_control, _) = inventory @{thm HOL.refl};
  val _ = line ["POSITIVE_CONTROL_HOL.refl", string_of_int (length control), string_of_int missing_control];
  val _ = if not (null control) andalso missing_control = 0 then () else
       writeln "EXT4: positive control failed; all inventories are incomplete";
  fun audit (name, th) =
    let
      val (ax, missing, classes) = inventory th;
      val names = sort_strings ax;
      val unresolved = filter (fn n => is_none (AList.lookup (op =) axioms n)) names;
      val _ = List.app (fn n =>
        case AList.lookup (op =) axioms n of
          SOME prop => line ["PAxm", name, n, "UNCLASSIFIED_REVIEW_REQUIRED", Syntax.string_of_term ctxt prop]
        | NONE => line ["PAxm_UNRESOLVED", name, n]) names;
      val _ = List.app (fn (T,c) => line ["PClass_UNRESOLVED", name, T, c]) classes;
      val _ = line ["AXIOM_SUMMARY", name, string_of_int (length names),
                    string_of_int missing, string_of_int (length classes), string_of_int (length unresolved)];
      val _ = line ["AXIOM_STATUS", name,
          if missing > 0 orelse null control orelse missing_control > 0 then "INCOMPLETE_PROOF_TERMS"
          else if not (null unresolved) orelse not (null classes) then "UNRESOLVED_DEPENDENCIES"
          else "PA_XM_INVENTORY_PROVENANCE_REVIEW_REQUIRED"];
    in missing > 0 orelse not (null unresolved) orelse not (null classes) end;
  val _ = List.app (fn (n,t) => line ["THEORY_AXIOM_INVENTORY", n,
                                        Syntax.string_of_term ctxt t]) axioms;
  val bad = map audit (maps (fn (n,ts) => map_index (fn (i,t) => (n ^ ":" ^ string_of_int (i+1),t)) ts) ext_targets);
  val _ = line ["AXIOM_AUDIT_RESULT", "MANUAL_PROVENANCE_REVIEW_REQUIRED", string_of_int (length (filter I bad))];
  val _ = line ["INVENTORY_COMPLETE_NOT_CERTIFICATE"];
in
end;

\<close>

end
