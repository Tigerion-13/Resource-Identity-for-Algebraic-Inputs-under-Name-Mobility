theory RI_Seal_Weak_Foreign_Open
  imports RI_Seal_Foreign_Open
begin

text \<open>The connected prefix, selected middle step and suffix are
transported with the old handle retained. The suffix has the new
handle declared as well. No own-owner Open is used here.\<close>
lemma ri_seal_weak_foreign_open:
  fixes G :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and weak_at: "ri_weak_bout_at k G (H(h := Some K)) T X u L a Y"
  shows "\<exists>V. ri_weak_bout_at k G H T U u L a V \<and>
    ri_handle_seal G (H(a := Some L)) T h K Y V"
proof -
  from weak_at obtain A B where pre_at: "ri_sem_tau_star k G (H(h := Some K)) T X A"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T A u L a B"
    and post_at: "ri_sem_tau_star k G ((H(h := Some K))(a := Some L)) T B Y"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  have ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact ah)
  obtain A' where pre_new: "ri_sem_tau_star k G H T U A'"
    and seal_a: "ri_handle_seal G H T h K A A'"
    using ri_seal_tau_star_forward[OF sealed pre_at] by (elim exE conjE)
  obtain B' where edge_new: "ri_bout_class_step k G H T A' u L a B'"
    and seal_b: "ri_handle_seal G (H(a := Some L)) T h K B B'"
    using ri_seal_strong_foreign_open[OF seal_a ref_at af edge_at] by (elim exE conjE)
  have post_mid: "ri_sem_tau_star k G ((H(a := Some L))(h := Some K)) T B Y"
    unfolding comm_at by (fact post_at)
  obtain V where post_new: "ri_sem_tau_star k G (H(a := Some L)) T B' V"
    and seal_end: "ri_handle_seal G (H(a := Some L)) T h K Y V"
    using ri_seal_tau_star_forward[OF seal_b post_mid] by (elim exE conjE)
  have weak_new: "ri_weak_bout_at k G H T U u L a V" unfolding ri_weak_bout_at_def
    by (rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact pre_new, rule conjI, fact edge_new, fact post_new)
  show ?thesis by (rule exI[where x=V], rule conjI, fact weak_new, fact seal_end)
qed

end
