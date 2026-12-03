theory RI_Owner_SC_Local_Squares
  imports RI_Owner_Extraction_Transport
begin

text \<open>Actual selected-owner squares for the two scope-moving SC
  generators. A square has two extraction certificates and an original
  typed SC between the opened bodies. Its reverse uses the same two
  certificates and the symmetric SC, not another selected owner.
  These lemmas take the selected position in the elementary rule as
  input; they do not yet invert arbitrary extraction certificates at
  alpha-equivalent constructor representatives.\<close>

definition ri_owner_square where
  "ri_owner_square G T n K P Q A B \<longleftrightarrow>
    ri_owner_extract G T n K P A \<and> ri_owner_extract G T n K Q B \<and>
    ri_sc (G(n := Some K)) T A B"

lemma ri_owner_squareI:
  assumes l: "ri_owner_extract G T n K P A" and r: "ri_owner_extract G T n K Q B"
    and s: "ri_sc (G(n := Some K)) T A B"
  shows "ri_owner_square G T n K P Q A B"
  unfolding ri_owner_square_def by (rule conjI, fact l, rule conjI, fact r, fact s)

lemma ri_owner_square_sym:
  assumes sq: "ri_owner_square G T n K P Q A B"
  shows "ri_owner_square G T n K Q P B A"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  show ?thesis by (rule ri_owner_squareI, fact r, fact l, rule ri_sc.SCSym, fact sc_at)
qed

lemma ri_owner_square_new_comm_outer:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T P"
  shows "ri_owner_square G T n K
      (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))
      (RIPNew m L P) (RIPNew m L P)"
proof -
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by auto
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have body_at: "ri_proc_wf (G(n := Some K)) T (RIPNew m L P)"
    by (rule ri_owner_close_wf, fact mf_big, fact wf_at)
  have l: "ri_owner_extract G T n K (RIPNew n K (RIPNew m L P)) (RIPNew m L P)"
    by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  have r: "ri_owner_extract G T n K (RIPNew m L (RIPNew n K P)) (RIPNew m L P)"
    by (rule ri_owner_extract.OENew, fact fg, fact ft, fact mf,
        rule ri_owner_extract.OEHere, fact nf_big, fact wf_at[unfolded env_at])
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, rule ri_sc.SCRef, fact body_at)
qed

lemma ri_owner_square_new_comm_inner:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T P"
  shows "ri_owner_square G T m L
      (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))
      (RIPNew n K P) (RIPNew n K P)"
proof -
  have mn: "m \<noteq> n" using nm by simp
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have sq: "ri_owner_square G T m L
      (RIPNew m L (RIPNew n K P)) (RIPNew n K (RIPNew m L P))
      (RIPNew n K P) (RIPNew n K P)"
    by (rule ri_owner_square_new_comm_outer, fact mf, fact nf, fact mn, fact fg, fact ft, fact wf_at[unfolded env_at])
  show ?thesis by (rule ri_owner_square_sym, fact sq)
qed

lemma ri_owner_square_new_comm_deep:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and at: "ri_owner_extract ((G(n := Some K))(m := Some L)) T c J P A"
  shows "ri_owner_square G T c J
      (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))
      (RIPNew n K (RIPNew m L A)) (RIPNew m L (RIPNew n K A))"
proof -
  have cf_big: "c \<notin> dom ((G(n := Some K))(m := Some L))" by (rule ri_owner_extract_fresh, fact at)
  have cf: "c \<notin> dom G" and nc: "n \<noteq> c" and mc: "m \<noteq> c"
    using cf_big unfolding ri_scope_dom_update by auto+
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by auto
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have l: "ri_owner_extract G T c J (RIPNew n K (RIPNew m L P)) (RIPNew n K (RIPNew m L A))"
    by (rule ri_owner_extract.OENew, fact fg, fact ft, fact nf, rule ri_owner_extract.OENew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact at)
  have r: "ri_owner_extract G T c J (RIPNew m L (RIPNew n K P)) (RIPNew m L (RIPNew n K A))"
    by (rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, rule ri_owner_extract.OENew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact nf_big, fact at[unfolded env_at])
  have wf_at: "ri_proc_wf (((G(n := Some K))(m := Some L))(c := Some J)) T A"
    by (rule ri_owner_extract_target, fact at)
  have comm1: "((G(n := Some K))(m := Some L))(c := Some J) = ((G(n := Some K))(c := Some J))(m := Some L)"
    by (rule ri_sc_update_comm, fact mc)
  have comm2: "(G(n := Some K))(c := Some J) = (G(c := Some J))(n := Some K)"
    by (rule ri_sc_update_comm, fact nc)
  have wf_new: "ri_proc_wf (((G(c := Some J))(n := Some K))(m := Some L)) T A"
    by (fact wf_at[unfolded comm1 comm2])
  have nf_new: "n \<notin> dom (G(c := Some J))" using nf nc unfolding ri_scope_dom_update by auto
  have mf_new: "m \<notin> dom (G(c := Some J))" using mf mc unfolding ri_scope_dom_update by auto
  have sc_at: "ri_sc (G(c := Some J)) T (RIPNew n K (RIPNew m L A)) (RIPNew m L (RIPNew n K A))"
    by (rule ri_owner_new_comm_wf, fact nf_new, fact mf_new, fact nm,
        rule ri_ctx_update_finite, fact fg, fact ft, fact wf_new)
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, fact sc_at)
qed

lemma ri_owner_square_extr_crossed:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and p_at: "ri_proc_wf G T P"
    and q_at: "ri_proc_wf (G(m := Some L)) T Q"
  shows "ri_owner_square G T m L
      (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q)) (RIPPar P Q) (RIPPar P Q)"
proof -
  have p_big: "ri_proc_wf (G(m := Some L)) T P" by (rule ri_owner_weaken_one, fact p_at, fact mf)
  note fin_at = ri_proc_wf_finite[OF q_at]
  have both_at: "ri_proc_wf (G(m := Some L)) T (RIPPar P Q)"
    by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact p_big, fact q_at)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OEHere, fact mf, fact both_at,
      rule ri_owner_extract.OERight, fact p_at, rule ri_owner_extract.OEHere, fact mf, fact q_at,
      rule ri_sc.SCRef, fact both_at)
qed

lemma ri_owner_square_extr_left:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and cm: "c \<noteq> m"
    and at: "ri_owner_extract G T c J P A"
    and q_at: "ri_proc_wf (G(m := Some L)) T Q"
  shows "ri_owner_square G T c J
      (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
      (RIPNew m L (RIPPar A Q)) (RIPPar A (RIPNew m L Q))"
proof -
  have p_at: "ri_proc_wf G T P" by (rule ri_owner_extract_source, fact at)
  note fin_at = ri_proc_wf_finite[OF p_at]
  have cf: "c \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  have cf_big: "c \<notin> dom (G(m := Some L))" using cf cm unfolding ri_scope_dom_update by auto
  have mf_big: "m \<notin> dom (G(c := Some J))" using mf cm unfolding ri_scope_dom_update by auto
  have big_at: "ri_owner_extract (G(m := Some L)) T c J P A"
    by (rule ri_owner_extract_weaken, fact at, rule ri_ctx_fresh_extend, fact mf, fact cf_big,
        rule ri_ctx_update_finite, fact fin_at[THEN conjunct1])
  have l: "ri_owner_extract G T c J (RIPNew m L (RIPPar P Q)) (RIPNew m L (RIPPar A Q))"
    by (rule ri_owner_extract.OENew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf,
        rule ri_owner_extract.OELeft, fact big_at, fact q_at)
  have r: "ri_owner_extract G T c J (RIPPar P (RIPNew m L Q)) (RIPPar A (RIPNew m L Q))"
    by (rule ri_owner_extract.OELeft, fact at, rule ri_owner_close_wf, fact mf, fact q_at)
  have a_at: "ri_proc_wf (G(c := Some J)) T A" by (rule ri_owner_extract_target, fact at)
  have unused_at: "m \<notin> ri_proc_names A" using ri_proc_wf_names[OF a_at] mf_big by blast
  have env_at: "(G(c := Some J))(m := Some L) = (G(m := Some L))(c := Some J)"
    by (rule ri_sc_update_comm, fact cm)
  have q_big: "ri_proc_wf ((G(m := Some L))(c := Some J)) T Q"
    by (rule ri_owner_weaken_one, fact q_at, fact cf_big)
  have q_new: "ri_proc_wf ((G(c := Some J))(m := Some L)) T Q" by (simp only: env_at, fact q_big)
  have sc_at: "ri_sc (G(c := Some J)) T (RIPNew m L (RIPPar A Q)) (RIPPar A (RIPNew m L Q))"
    by (rule ri_sc_extrusion, fact mf_big, fact unused_at, rule ri_owner_weaken_one, fact a_at, fact mf_big, fact q_new)
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, fact sc_at)
qed

lemma ri_owner_square_extr_right:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and p_at: "ri_proc_wf G T P"
    and at: "ri_owner_extract (G(m := Some L)) T c J Q B"
  shows "ri_owner_square G T c J
      (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
      (RIPNew m L (RIPPar P B)) (RIPPar P (RIPNew m L B))"
proof -
  note fin_at = ri_proc_wf_finite[OF p_at]
  have cf_big: "c \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact at)
  have cf: "c \<notin> dom G" and mc: "m \<noteq> c" using cf_big unfolding ri_scope_dom_update by auto+
  have mf_big: "m \<notin> dom (G(c := Some J))" using mf mc unfolding ri_scope_dom_update by auto
  have p_big: "ri_proc_wf (G(m := Some L)) T P" by (rule ri_owner_weaken_one, fact p_at, fact mf)
  have l: "ri_owner_extract G T c J (RIPNew m L (RIPPar P Q)) (RIPNew m L (RIPPar P B))"
    by (rule ri_owner_extract.OENew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf,
        rule ri_owner_extract.OERight, fact p_big, fact at)
  have r: "ri_owner_extract G T c J (RIPPar P (RIPNew m L Q)) (RIPPar P (RIPNew m L B))"
    by (rule ri_owner_extract.OERight, fact p_at, rule ri_owner_extract.OENew,
        fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf, fact at)
  have env_at: "(G(m := Some L))(c := Some J) = (G(c := Some J))(m := Some L)"
    by (rule ri_sc_update_comm, fact mc)
  have b_at: "ri_proc_wf ((G(m := Some L))(c := Some J)) T B" by (rule ri_owner_extract_target, fact at)
  have unused_at: "m \<notin> ri_proc_names P" using ri_proc_wf_names[OF p_at] mf by blast
  have sc_at: "ri_sc (G(c := Some J)) T (RIPNew m L (RIPPar P B)) (RIPPar P (RIPNew m L B))"
    by (rule ri_sc_extrusion, fact mf_big, fact unused_at, rule ri_owner_weaken_one, rule ri_owner_weaken_one,
        fact p_at, fact cf, fact mf_big, fact b_at[unfolded env_at])
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, fact sc_at)
qed

text \<open>Recover a selected left extraction under the smaller context
  of Extr, using the actual non-incidence side condition. This is the
  reverse context change, not a new arbitrary-owner selection.\<close>
lemma ri_owner_extr_left_strengthen:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and absent_at: "m \<notin> ri_proc_names P"
    and at: "ri_owner_extract (G(m := Some L)) T c J P A"
  shows "ri_owner_extract G T c J P A"
proof -
  have sub_big: "ri_proc_names P \<subseteq> dom (G(m := Some L))"
    by (rule ri_proc_wf_names, rule ri_owner_extract_source, fact at)
  have sub_at: "ri_proc_names P \<subseteq> dom G" using sub_big absent_at unfolding ri_scope_dom_update by auto
  show ?thesis by (rule ri_owner_extract_strengthen, fact at, rule ri_ctx_fresh_extend, fact mf, fact sub_at)
qed


lemma ri_owner_square_par_left:
  assumes sq: "ri_owner_square G T n K P Q A B" and r_at: "ri_proc_wf G T R"
  shows "ri_owner_square G T n K (RIPPar P R) (RIPPar Q R) (RIPPar A R) (RIPPar B R)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OELeft, fact l, fact r_at,
      rule ri_owner_extract.OELeft, fact r, fact r_at, rule ri_sc_par_left, fact sc_at,
      rule ri_owner_weaken_one, fact r_at, fact nf)
qed

lemma ri_owner_square_par_right:
  assumes sq: "ri_owner_square G T n K P Q A B" and r_at: "ri_proc_wf G T R"
  shows "ri_owner_square G T n K (RIPPar R P) (RIPPar R Q) (RIPPar R A) (RIPPar R B)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OERight, fact r_at, fact l,
      rule ri_owner_extract.OERight, fact r_at, fact r, rule ri_sc_par_right,
      rule ri_owner_weaken_one, fact r_at, fact nf, fact sc_at)
qed

lemma ri_owner_square_new:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and mf: "m \<notin> dom G"
    and sq: "ri_owner_square (G(m := Some L)) T n K P Q A B"
  shows "ri_owner_square G T n K (RIPNew m L P) (RIPNew m L Q) (RIPNew m L A) (RIPNew m L B)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have nf_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact l)
  have mn: "m \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
  have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
    by (rule ri_sc_update_comm, fact mn)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, fact l,
      rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, fact r,
      rule ri_sc.SCNew, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact sc_at[unfolded env_at])
qed

lemma ri_owner_square_active_context:
  assumes ctx_at: "ri_act_wf G T C H U" and sq: "ri_owner_square H U n K P Q A B"
  shows "ri_owner_square G T n K (ri_act_plug C P) (ri_act_plug C Q) (ri_act_plug C A) (ri_act_plug C B)"
  using ctx_at sq
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (fact AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_owner_square_par_left, rule ALeft.IH, fact ALeft.prems, fact ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_owner_square_par_right, rule ARight.IH, fact ARight.prems, fact ARight.hyps(1))
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_owner_square_new, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), rule ANew.IH, fact ANew.prems)
qed

text \<open>Only an unused selected owner may be replaced by a virtual
  vacuous owner. The extracted body is still the literal opened term.
  This is a separate law, not an assertion that physical extraction is
  preserved through deletion of an empty restriction.\<close>
lemma ri_owner_extract_vacuous:
  assumes at: "ri_owner_extract G T n K P A" and unused_at: "n \<notin> ri_proc_names A"
  shows "ri_proc_wf G T A" and "ri_sc G T P A"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  show wf_at: "ri_proc_wf G T A"
    by (rule ri_proc_wf_drop_name, rule ri_owner_extract_target, fact at, fact nf, fact unused_at)
  show "ri_sc G T P A" by (rule ri_sc.SCTrans, rule ri_owner_extract_reclose, fact at,
      rule ri_sc_vacuous_new, fact wf_at, fact nf)
qed

end
