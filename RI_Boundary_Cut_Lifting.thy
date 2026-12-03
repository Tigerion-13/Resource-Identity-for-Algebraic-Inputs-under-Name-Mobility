theory RI_Boundary_Cut_Lifting
  imports RI_Boundary_Cut_Sequence
begin

text \<open>Lift a concrete cut without changing its chosen address. Retyping
  is justified by totality and the existing alpha-quotient uniqueness,
  not by a new weakening principle.\<close>
lemma ri_boundary_cut_retype:
  assumes cut: "ri_boundary_cut G T P i A" and wf: "ri_proc_wf H U P"
  shows "ri_boundary_cut H U P i A"
proof -
  have pos: "i \<in> ri_output_positions P" by (rule ri_boundary_cut_selected[OF cut])
  obtain B where b: "ri_boundary_cut H U P i B"
    using ri_boundary_cut_exists[OF wf pos] by (elim exE)
  have eq: "B = A" by (rule ri_boundary_cut_unique[OF b cut])
  show ?thesis by (fact b[unfolded eq])
qed

lemma ri_boundary_cut_fresh_name:
  assumes cut: "ri_boundary_cut G T P i A" and fresh: "n \<notin> ri_proc_names P"
  shows "n \<notin> ri_proc_names A"
  using ri_boundary_cut_support[OF cut] fresh unfolding ri_proc_names_def by auto

lemma ri_boundary_wf_new_body:
  assumes wf: "ri_proc_wf G T (RIPNew a K P)" and fresh: "a \<notin> dom G"
  shows "ri_proc_wf (G(a := Some K)) T P"
proof -
  have s: "ri_proc_subst G T G T id RI_X (RIPNew a K P) (RIPNew a K P)"
    by (rule ri_proc_subst_identity[OF wf])
  obtain A where "RIPNew a K P = RIPNew a K A"
    and body: "ri_proc_subst (G(a := Some K)) T (G(a := Some K)) T (id(a := a)) RI_X P A"
    by (rule ri_subst_new_at[where a=a and b=a, OF s fresh fresh])
  show ?thesis by (rule ri_proc_subst_source[OF body])
qed

lemma ri_boundary_cut_frame:
  assumes cut: "ri_boundary_cut H U P i A" and ctx: "ri_act_wf G T [f] H U"
  shows "ri_boundary_cut G T (ri_act_plug [f] P) (ri_active_address [f] @ i) (ri_act_plug [f] A)"
proof -
  obtain C I V a v where c: "ri_act_wf H U C I V" and out: "ri_proc_wf I V (RIPVOut a v)"
    and p: "P = ri_act_plug C (RIPVOut a v)" and ix: "i = ri_active_address C"
    and q: "A = ri_act_plug C RIPZero" using cut unfolding ri_boundary_cut_def by (elim exE conjE)
  have cc: "ri_act_wf G T (f # C) I V"
    using ri_act_append[OF ctx c] by (simp only: append_Cons append_Nil)
  have pp: "ri_act_plug [f] P = ri_act_plug (f # C) (RIPVOut a v)" unfolding p by (cases f) simp_all
  have qq: "ri_act_plug [f] A = ri_act_plug (f # C) RIPZero" unfolding q by (cases f) simp_all
  have ii: "ri_active_address [f] @ i = ri_active_address (f # C)" unfolding ix by (cases f) simp_all
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="f # C"], rule exI[where x=I], rule exI[where x=V],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule cc, rule conjI, rule out,
        rule conjI, rule pp, rule conjI, rule ii, rule qq)
qed

lemma ri_boundary_cut_left:
  assumes cut: "ri_boundary_cut G T P i A" and wf: "ri_proc_wf G T Q"
  shows "ri_boundary_cut G T (RIPPar P Q) (RIBLeft # i) (RIPPar A Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParL Q] G T" by (rule ri_act_wf.ALeft[OF h wf])
  show ?thesis using ri_boundary_cut_frame[OF cut c] by simp
qed
lemma ri_boundary_cut_right:
  assumes cut: "ri_boundary_cut G T Q i B" and wf: "ri_proc_wf G T P"
  shows "ri_boundary_cut G T (RIPPar P Q) (RIBRight # i) (RIPPar P B)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParR P] G T" by (rule ri_act_wf.ARight[OF wf h])
  show ?thesis using ri_boundary_cut_frame[OF cut c] by simp
qed
lemma ri_boundary_cut_new:
  assumes cut: "ri_boundary_cut (G(a := Some K)) T P i A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fresh: "a \<notin> dom G"
  shows "ri_boundary_cut G T (RIPNew a K P) (RIBBody # i) (RIPNew a K A)"
proof -
  have h: "ri_act_wf (G(a := Some K)) T [] (G(a := Some K)) T"
    by (rule ri_act_wf.AHole, rule ri_ctx_update_finite[OF fg], rule ft)
  have c: "ri_act_wf G T [RIANew a K] (G(a := Some K)) T"
    by (rule ri_act_wf.ANew[OF fg ft fresh h])
  show ?thesis using ri_boundary_cut_frame[OF cut c] by simp
qed

end
