theory RI_Marked_SC_Local
  imports RI_Marked_Substitution
begin

text \<open>One exact structural square, not an induction over arbitrary
original SC. The crossed branch is related at the smaller interface.
Lift that branch before extrusion, preserving the absence of the crossed
name. Both horizontal legs are original typed structural congruences.
This isolates the extra strengthening obligation for a general SC proof.\<close>
lemma ri_marked_extrusion_square:
  assumes fr: "a \<notin> dom G"
    and left: "ri_marked k G T P P'"
    and right: "ri_marked k (G(a := Some K)) T Q Q'"
  shows "ri_marked k G T (RIPNew a K (RIPPar P Q)) (RIPNew a K (RIPPar P' Q'))"
    and "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
    and "ri_sc G T (RIPNew a K (RIPPar P' Q')) (RIPPar P' (RIPNew a K Q'))"
    and "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar P' (RIPNew a K Q'))"
proof -
  have wp: "ri_proc_wf G T P" by (rule ri_marked_source, rule left)
  note fin = ri_proc_wf_finite[OF wp]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have fh: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite, rule fg)
  have eg: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, rule fr)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have big: "ri_marked k (G(a := Some K)) T P P'"
    by (rule ri_marked_weaken[where G=G and T=T and H="G(a := Some K)" and U=T and P=P and Q=P'], rule left, rule fh, rule ft, rule eg, rule et)
  have ns: "ri_proc_names P \<subseteq> dom G" by (rule ri_proc_wf_names, rule wp)
  have absent: "a \<notin> ri_proc_names P" using ns fr by auto
  have names: "ri_proc_names P = ri_proc_names P'" by (rule ri_marked_names, rule left)
  have absent': "a \<notin> ri_proc_names P'" by (fact absent[unfolded names])
  show "ri_marked k G T (RIPNew a K (RIPPar P Q)) (RIPNew a K (RIPPar P' Q'))"
    by (rule ri_marked.MNew, rule fg, rule ft, rule fr, rule ri_marked.MPar, rule big, rule right)
  show "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
    by (rule ri_sc_extrusion, rule fr, rule absent, rule ri_marked_source, rule big, rule ri_marked_source, rule right)
  show "ri_sc G T (RIPNew a K (RIPPar P' Q')) (RIPPar P' (RIPNew a K Q'))"
    by (rule ri_sc_extrusion, rule fr, rule absent', rule ri_marked_target, rule big, rule ri_marked_target, rule right)
  show "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar P' (RIPNew a K Q'))"
    by (rule ri_marked.MPar, rule left, rule ri_marked.MNew, rule fg, rule ft, rule fr, rule right)
qed

end
