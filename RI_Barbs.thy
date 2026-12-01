theory RI_Barbs
  imports RI_Context_Equivariance
begin

text \<open>FV157 Barb / Reachable-Barb and Appendix B.74: a public subject, a typed active presentation, and an actual output at its hole. No reduction under a prefix, guard or replication is built into immediate observation.\<close>
definition ri_output_on :: "ri_name \<Rightarrow> 'd::fs ri_proc \<Rightarrow> bool" where
  "ri_output_on a L \<longleftrightarrow> (\<exists>m. L = RIPNOut a m) \<or> (\<exists>v. L = RIPVOut a v)"

definition ri_barb :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name \<Rightarrow> bool" where
  "ri_barb G T P a \<longleftrightarrow> a \<in> dom G \<and>
    (\<exists>A H U L. ri_act_wf G T A H U \<and> ri_proc_wf H U L \<and> ri_output_on a L \<and>
       ri_sc G T P (ri_act_plug A L) \<and> a \<in> ri_proc_names (ri_act_plug A L))"

definition ri_weak_barb where
  "ri_weak_barb k G T P a \<longleftrightarrow> (\<exists>Q. ri_red_star k G T P Q \<and> ri_barb G T Q a)"

lemma ri_barbI:
  assumes a: "a \<in> dom G" and c: "ri_act_wf G T A H U" and w: "ri_proc_wf H U L"
    and o: "ri_output_on a L" and s: "ri_sc G T P (ri_act_plug A L)"
    and f: "a \<in> ri_proc_names (ri_act_plug A L)"
  shows "ri_barb G T P a"
  unfolding ri_barb_def
  by (rule conjI, rule a, rule exI[where x=A], rule exI[where x=H], rule exI[where x=U],
      rule exI[where x=L], rule conjI, rule c, rule conjI, rule w, rule conjI, rule o,
      rule conjI, rule s, rule f)

lemma ri_barbE:
  assumes b: "ri_barb G T P a"
  obtains A H U L where "a \<in> dom G" "ri_act_wf G T A H U" "ri_proc_wf H U L"
    "ri_output_on a L" "ri_sc G T P (ri_act_plug A L)" "a \<in> ri_proc_names (ri_act_plug A L)"
  using b unfolding ri_barb_def by (elim conjE exE) (rule that; assumption)

lemma ri_output_names:
  assumes o: "ri_output_on a L"
  shows "a \<in> ri_proc_names L"
  using o unfolding ri_output_on_def by (auto simp: ri_names_nout ri_names_vout)

lemma ri_barb_output:
  assumes w: "ri_proc_wf G T L" and o: "ri_output_on a L"
  shows "ri_barb G T L a"
proof -
  note fin = ri_proc_wf_finite[OF w]
  have f: "a \<in> ri_proc_names L" by (rule ri_output_names, rule o)
  have a: "a \<in> dom G" by (rule subsetD[OF ri_proc_wf_names[OF w] f])
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have s: "ri_sc G T L (ri_act_plug [] L)" unfolding ri_act_plug.simps by (rule ri_sc.SCRef, rule w)
  have f': "a \<in> ri_proc_names (ri_act_plug [] L)" unfolding ri_act_plug.simps by (rule f)
  show ?thesis by (rule ri_barbI[where A="[]" and H=G and U=T and L=L], rule a, rule c, rule w, rule o, rule s, rule f')
qed

lemma ri_barb_source:
  assumes b: "ri_barb G T P a"
  shows "ri_proc_wf G T P"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and s: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  show ?thesis by (rule ri_sc_source, rule s)
qed

lemma ri_barb_free:
  assumes b: "ri_barb G T P a"
  shows "a \<in> ri_proc_names P"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and s: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  show ?thesis unfolding ri_sc_names[OF s] by (rule f)
qed

lemma ri_barb_sc:
  assumes s: "ri_sc G T P Q" and b: "ri_barb G T P a"
  shows "ri_barb G T Q a"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and pre: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  have scq: "ri_sc G T Q (ri_act_plug A L)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule s, rule pre)
  show ?thesis by (rule ri_barbI[where A=A and H=H and U=U and L=L], rule a, rule c, rule w, rule o, rule scq, rule f)
qed

lemma ri_output_perm:
  assumes o: "ri_output_on a L"
  shows "ri_output_on (p \<bullet> a) (p \<bullet> L)"
  using o unfolding ri_output_on_def by (auto simp: ri_proc.perm_simps)

lemma ri_proc_name_mem_perm:
  assumes m: "a \<in> ri_proc_names P"
  shows "p \<bullet> a \<in> ri_proc_names (p \<bullet> P)"
proof (rule ccontr)
  assume n: "\<not> p \<bullet> a \<in> ri_proc_names (p \<bullet> P)"
  have old: "(-p) \<bullet> (p \<bullet> a) \<notin> ri_proc_names ((-p) \<bullet> (p \<bullet> P))"
    by (rule ri_sc_name_fresh_perm, rule n)
  have no: "a \<notin> ri_proc_names P" by (rule old[unfolded permute_minus_cancel])
  show False by (rule notE[OF no m])
qed

lemma ri_barb_perm_forward:
  assumes b: "ri_barb G T P a"
  shows "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and s: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  have d: "p \<bullet> a \<in> dom (p \<bullet> G)" unfolding ri_ctx_perm_dom by (rule imageI, rule a)
  have cp: "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_act_wf_perm_forward, rule c)
  have wp: "ri_proc_wf (p \<bullet> H) (p \<bullet> U) (p \<bullet> L)" by (rule ri_proc_wf_perm_forward, rule w)
  have op: "ri_output_on (p \<bullet> a) (p \<bullet> L)" by (rule ri_output_perm, rule o)
  have sp: "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule s)
  have fp: "p \<bullet> a \<in> ri_proc_names (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_proc_name_mem_perm, rule f)
  show ?thesis by (rule ri_barbI, rule d, rule cp, rule wp, rule op, rule sp, rule fp)
qed

lemma ri_barb_perm_iff:
  "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a) \<longleftrightarrow> ri_barb G T P a"
proof (rule iffI)
  assume b: "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
  have old: "ri_barb ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_barb_perm_forward, rule b)
  show "ri_barb G T P a" by (rule old[unfolded permute_minus_cancel])
next
  assume b: "ri_barb G T P a"
  show "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)" by (rule ri_barb_perm_forward, rule b)
qed

lemma ri_weak_barbI:
  assumes r: "ri_red_star k G T P Q" and b: "ri_barb G T Q a"
  shows "ri_weak_barb k G T P a"
  unfolding ri_weak_barb_def by (rule exI[where x=Q], rule conjI, rule r, rule b)

lemma ri_weak_barbE:
  assumes b: "ri_weak_barb k G T P a"
  obtains Q where "ri_red_star k G T P Q" "ri_barb G T Q a"
  using b unfolding ri_weak_barb_def by (elim exE conjE) (rule that; assumption)

lemma ri_barb_weak:
  assumes b: "ri_barb G T P a"
  shows "ri_weak_barb k G T P a"
  by (rule ri_weak_barbI, rule rtranclp.rtrancl_refl, rule b)

lemma ri_weak_barb_prepend:
  assumes r: "ri_red_star k G T P Q" and b: "ri_weak_barb k G T Q a"
  shows "ri_weak_barb k G T P a"
proof -
  from b obtain S where tail: "ri_red_star k G T Q S" and hit: "ri_barb G T S a"
    by (rule ri_weak_barbE)
  have path: "ri_red_star k G T P S" by (rule rtranclp_trans, rule r, rule tail)
  show ?thesis by (rule ri_weak_barbI[OF path hit])
qed

lemma ri_weak_barb_perm_forward:
  assumes b: "ri_weak_barb k G T P a"
  shows "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
proof -
  from b obtain Q where r: "ri_red_star k G T P Q" and hit: "ri_barb G T Q a" by (rule ri_weak_barbE)
  show ?thesis by (rule ri_weak_barbI, rule ri_red_star_perm_forward, rule r, rule ri_barb_perm_forward, rule hit)
qed

lemma ri_weak_barb_perm_iff:
  "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a) \<longleftrightarrow> ri_weak_barb k G T P a"
proof (rule iffI)
  assume b: "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
  have old: "ri_weak_barb k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_weak_barb_perm_forward, rule b)
  show "ri_weak_barb k G T P a" by (rule old[unfolded permute_minus_cancel])
next
  assume b: "ri_weak_barb k G T P a"
  show "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)" by (rule ri_weak_barb_perm_forward, rule b)
qed

end
