theory RI_Substitution_Function
  imports RI_Substitution_Context
begin

text \<open>Only now introduce the function, using the proven existence
and uniqueness of the graph. Outside the well-typed domain the HOL
function has no specified semantics. All evaluation laws below carry
the original formation premises (or a graph witness).\<close>

definition ri_psubst where
  "ri_psubst G T H U g s P = (THE Q. ri_proc_subst G T H U g s P Q)"

lemma ri_psubst_eq:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_psubst G T H U g s P = Q"
  unfolding ri_psubst_def
proof (rule the_equality)
  show "ri_proc_subst G T H U g s P Q" by (rule r)
next
  fix R assume r': "ri_proc_subst G T H U g s P R"
  show "R = Q" by (rule ri_proc_subst_unique[OF r' r])
qed

lemma ri_psubst_graph:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_proc_subst G T H U g s P (ri_psubst G T H U g s P)"
proof -
  obtain Q where r: "ri_proc_subst G T H U g s P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have eq: "ri_psubst G T H U g s P = Q" by (rule ri_psubst_eq[OF r])
  show ?thesis unfolding eq by (rule r)
qed

lemma ri_psubst_wf:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_proc_wf H U (ri_psubst G T H U g s P)"
  by (rule ri_proc_subst_target[OF ri_psubst_graph[OF wf pair]])

lemma ri_psubst_graph_iff:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_proc_subst G T H U g s P Q \<longleftrightarrow> ri_psubst G T H U g s P = Q"
proof (rule iffI)
  assume r: "ri_proc_subst G T H U g s P Q"
  show "ri_psubst G T H U g s P = Q" by (rule ri_psubst_eq[OF r])
next
  assume eq: "ri_psubst G T H U g s P = Q"
  show "ri_proc_subst G T H U g s P Q" by (rule ri_psubst_graph[OF wf pair, unfolded eq])
qed

lemma ri_psubst_identity:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_psubst G T G T id RI_X P = P"
  by (rule ri_psubst_eq[OF ri_proc_subst_identity[OF wf]])

lemma ri_psubst_comp:
  assumes wf: "ri_proc_wf G T P" and p: "ri_subst_pair G T H U g s"
    and q: "ri_subst_pair H U J W h t"
  shows "ri_psubst H U J W h t (ri_psubst G T H U g s P) =
         ri_psubst G T J W (h \<circ> g) (ri_vmap_comp t s) P"
proof -
  have r: "ri_proc_subst G T H U g s P (ri_psubst G T H U g s P)"
    by (rule ri_psubst_graph[OF wf p])
  have w: "ri_proc_wf H U (ri_psubst G T H U g s P)" by (rule ri_proc_subst_target[OF r])
  have r': "ri_proc_subst H U J W h t (ri_psubst G T H U g s P)
       (ri_psubst H U J W h t (ri_psubst G T H U g s P))"
    by (rule ri_psubst_graph[OF w q])
  show ?thesis by (rule sym, rule ri_psubst_eq[OF ri_proc_subst_comp[OF r r']])
qed

lemma ri_psubst_agree:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_psubst G T H U h t P = ri_psubst G T H U g s P"
  by (rule ri_psubst_eq, rule ri_proc_subst_agree[OF ri_psubst_graph[OF wf pair] ag])

lemma ri_psubst_context_extension:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and pair': "ri_subst_pair G' T' H' U' h t"
    and eg: "ri_ctx_extends G G'" and et: "ri_ctx_extends T T'"
    and eh: "ri_ctx_extends H H'" and eu: "ri_ctx_extends U U'"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_psubst G' T' H' U' h t P = ri_psubst G T H U g s P"
  by (rule ri_psubst_eq, rule ri_proc_subst_context_extension[OF ri_psubst_graph[OF wf pair] pair' eg et eh eu ag])

lemma ri_psubst_bimap:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_psubst (p \<bullet> G) (p \<bullet> T) (q \<bullet> H) (q \<bullet> U)
           (ri_bimap p q g) (ri_bimap p q s) (p \<bullet> P) =
         q \<bullet> ri_psubst G T H U g s P"
  by (rule ri_psubst_eq, rule ri_proc_subst_bimap[OF ri_psubst_graph[OF wf pair]])

end
