theory RI_Owner_SC_Scope_Transport
  imports RI_Owner_SC_Compatible_Transport
begin

lemma ri_owner_square_refresh:
  assumes sq: "ri_owner_square G T m L P Q A B" and nf: "n \<notin> dom G"
  shows "ri_owner_square G T n L P Q
    ((atom m \<rightleftharpoons> atom n) \<bullet> A)
    ((atom m \<rightleftharpoons> atom n) \<bullet> B)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have mf: "m \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  note fin_at = ri_proc_wf_finite[OF ri_owner_extract_source[OF l]]
  let ?p = "(atom m \<rightleftharpoons> atom n)"
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] mf nf]
  have pm: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env_at: "?p \<bullet> (G(m := Some L)) = G(n := Some L)" by (simp only: ri_ctx_update_perm fixed_at pm)
  have moved: "ri_sc (?p \<bullet> (G(m := Some L))) (?p \<bullet> T) (?p \<bullet> A) (?p \<bullet> B)"
    by (rule ri_sc_perm_forward, fact sc_at)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract_refresh, fact l, fact nf,
      rule ri_owner_extract_refresh, fact r, fact nf, fact moved[unfolded env_at fixed_at(2)])
qed

lemma ri_owner_square_result:
  assumes sq: "ri_owner_square G T n K P Q A B"
  shows "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
proof -
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  show ?thesis by (rule exI[where x=B], rule conjI, fact r, fact sc_at)
qed

text \<open>Full selected extraction transport for NewComm, including
  alpha representatives at either restriction and all deeper positions.\<close>
lemma ri_owner_transfer_new_comm:
  fixes G :: "'d::fs ri_nctx"
  assumes af: "a \<notin> dom G" and bf: "b \<notin> dom G" and ab: "a \<noteq> b"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and pw: "ri_proc_wf ((G(a := Some L))(b := Some M)) T P"
  shows "ri_owner_transfer G T (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P))"
proof (rule ri_owner_transfer_finite_avoidance[where F="{a,b}"])
  show "finite {a,b}" by simp
  show "ri_sc G T (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P))"
    by (rule ri_owner_new_comm_wf, fact af, fact bf, fact ab, fact fg, fact ft, fact pw)
  fix n K A assume outside_at: "n \<notin> {a,b}"
    and ext_at: "ri_owner_extract G T n K (RIPNew a L (RIPNew b M P)) A"
    and live_at: "n \<in> ri_proc_names A"
  have an: "a \<noteq> n" and bn: "b \<noteq> n" using outside_at by auto+
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have bf_big: "b \<notin> dom (G(a := Some L))" using bf ab unfolding ri_scope_dom_update by auto
  from ri_owner_extract_new_inv[OF ext_at af an]
  show "\<exists>B. ri_owner_extract G T n K (RIPNew b M (RIPNew a L P)) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume here_at: "K = L \<and> A = (atom a \<rightleftharpoons> atom n) \<bullet> RIPNew b M P"
    have sq: "ri_owner_square G T a L (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P)) (RIPNew b M P) (RIPNew b M P)"
      by (rule ri_owner_square_new_comm_outer, fact af, fact bf, fact ab, fact fg, fact ft, fact pw)
    have refreshed: "ri_owner_square G T n L (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P))
      ((atom a \<rightleftharpoons> atom n) \<bullet> RIPNew b M P) ((atom a \<rightleftharpoons> atom n) \<bullet> RIPNew b M P)"
      by (rule ri_owner_square_refresh, fact sq, fact nf)
    show ?thesis unfolding here_at[THEN conjunct1] here_at[THEN conjunct2]
      by (rule ri_owner_square_result, fact refreshed)
  next
    assume deep_at: "\<exists>D. A = RIPNew a L D \<and> ri_owner_extract (G(a := Some L)) T n K (RIPNew b M P) D"
    from deep_at obtain D where eq_at: "A = RIPNew a L D"
      and inner_at: "ri_owner_extract (G(a := Some L)) T n K (RIPNew b M P) D" by (elim exE conjE)
    from ri_owner_extract_new_inv[OF inner_at bf_big bn] show ?thesis
    proof (rule disjE)
      assume here_at: "K = M \<and> D = (atom b \<rightleftharpoons> atom n) \<bullet> P"
      let ?p = "(atom b \<rightleftharpoons> atom n)"
      have aa: "atom b \<noteq> atom a" using ab by simp
      have na: "atom n \<noteq> atom a" using an by simp
      have pa: "?p \<bullet> a = a" by (rule ri_swap_fix_atom, fact aa, fact na)
      have a_eq: "A = ?p \<bullet> RIPNew a L P"
        unfolding eq_at here_at[THEN conjunct2] ri_proc.perm_simps permute_pure pa by (rule refl)
      have sq: "ri_owner_square G T b M (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P)) (RIPNew a L P) (RIPNew a L P)"
        by (rule ri_owner_square_new_comm_inner, fact af, fact bf, fact ab, fact fg, fact ft, fact pw)
      have refreshed: "ri_owner_square G T n M (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P))
        (?p \<bullet> RIPNew a L P) (?p \<bullet> RIPNew a L P)"
        by (rule ri_owner_square_refresh, fact sq, fact nf)
      show ?thesis unfolding here_at[THEN conjunct1] a_eq by (rule ri_owner_square_result, fact refreshed)
    next
      assume deepest_at: "\<exists>E. D = RIPNew b M E \<and> ri_owner_extract ((G(a := Some L))(b := Some M)) T n K P E"
      from deepest_at obtain E where d_eq: "D = RIPNew b M E"
        and ee: "ri_owner_extract ((G(a := Some L))(b := Some M)) T n K P E" by (elim exE conjE)
      have sq: "ri_owner_square G T n K (RIPNew a L (RIPNew b M P)) (RIPNew b M (RIPNew a L P))
        (RIPNew a L (RIPNew b M E)) (RIPNew b M (RIPNew a L E))"
        by (rule ri_owner_square_new_comm_deep, fact af, fact bf, fact ab, fact fg, fact ft, fact ee)
      show ?thesis unfolding eq_at d_eq by (rule ri_owner_square_result, fact sq)
    qed
  qed
qed

text \<open>Full selected extraction transport across scope extrusion.
  The lower edge is the existing local square, not a new SC generator.
  In the left-branch case its inner extraction is strengthened first.\<close>
lemma ri_owner_transfer_extr:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and pw: "ri_proc_wf G T P"
    and qw: "ri_proc_wf (G(m := Some L)) T Q"
  shows "ri_owner_transfer G T (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))"
proof (rule ri_owner_transfer_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  have unused_at: "m \<notin> ri_proc_names P" using ri_proc_wf_names[OF pw] mf by blast
  show "ri_sc G T (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))"
    by (rule ri_sc_extrusion, fact mf, fact unused_at, rule ri_owner_weaken_one, fact pw, fact mf, fact qw)
  fix n K A assume outside_at: "n \<notin> {m}"
    and ext_at: "ri_owner_extract G T n K (RIPNew m L (RIPPar P Q)) A"
    and live_at: "n \<in> ri_proc_names A"
  have mn: "m \<noteq> n" using outside_at by simp
  have nm: "n \<noteq> m" using mn by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_new_inv[OF ext_at mf mn]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P (RIPNew m L Q)) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume here_at: "K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> RIPPar P Q"
    have sq: "ri_owner_square G T m L (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q)) (RIPPar P Q) (RIPPar P Q)"
      by (rule ri_owner_square_extr_crossed, fact mf, fact pw, fact qw)
    have refreshed: "ri_owner_square G T n L (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
      ((atom m \<rightleftharpoons> atom n) \<bullet> RIPPar P Q) ((atom m \<rightleftharpoons> atom n) \<bullet> RIPPar P Q)"
      by (rule ri_owner_square_refresh, fact sq, fact nf)
    show ?thesis unfolding here_at[THEN conjunct1] here_at[THEN conjunct2]
      by (rule ri_owner_square_result, fact refreshed)
  next
    assume deep_at: "\<exists>D. A = RIPNew m L D \<and> ri_owner_extract (G(m := Some L)) T n K (RIPPar P Q) D"
    from deep_at obtain D where eq_at: "A = RIPNew m L D"
      and ext_d: "ri_owner_extract (G(m := Some L)) T n K (RIPPar P Q) D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ext_d] show ?thesis
    proof (rule disjE)
      assume left_at: "\<exists>E. D = RIPPar E Q \<and> ri_owner_extract (G(m := Some L)) T n K P E"
      from left_at obtain E where d_eq: "D = RIPPar E Q"
        and ext_e: "ri_owner_extract (G(m := Some L)) T n K P E" by (elim exE conjE)
      have small: "ri_owner_extract G T n K P E"
        by (rule ri_owner_extr_left_strengthen, fact mf, fact unused_at, fact ext_e)
      have sq: "ri_owner_square G T n K (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
        (RIPNew m L (RIPPar E Q)) (RIPPar E (RIPNew m L Q))"
        by (rule ri_owner_square_extr_left, fact mf, fact nm, fact small, fact qw)
      show ?thesis unfolding eq_at d_eq by (rule ri_owner_square_result, fact sq)
    next
      assume right_at: "\<exists>E. D = RIPPar P E \<and> ri_owner_extract (G(m := Some L)) T n K Q E"
      from right_at obtain E where d_eq: "D = RIPPar P E"
        and ext_e: "ri_owner_extract (G(m := Some L)) T n K Q E" by (elim exE conjE)
      have sq: "ri_owner_square G T n K (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
        (RIPNew m L (RIPPar P E)) (RIPPar P (RIPNew m L E))"
        by (rule ri_owner_square_extr_right, fact mf, fact pw, fact ext_e)
      show ?thesis unfolding eq_at d_eq by (rule ri_owner_square_result, fact sq)
    qed
  qed
qed

lemma ri_owner_transfer_extr_reverse:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and pw: "ri_proc_wf G T P"
    and qw: "ri_proc_wf (G(m := Some L)) T Q"
  shows "ri_owner_transfer G T (RIPPar P (RIPNew m L Q)) (RIPNew m L (RIPPar P Q))"
proof (rule ri_owner_transfer_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  have unused_at: "m \<notin> ri_proc_names P" using ri_proc_wf_names[OF pw] mf by blast
  show "ri_sc G T (RIPPar P (RIPNew m L Q)) (RIPNew m L (RIPPar P Q))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact mf, fact unused_at, rule ri_owner_weaken_one, fact pw, fact mf, fact qw)
  fix n K A assume outside_at: "n \<notin> {m}"
    and ext_at: "ri_owner_extract G T n K (RIPPar P (RIPNew m L Q)) A"
    and live_at: "n \<in> ri_proc_names A"
  have mn: "m \<noteq> n" using outside_at by simp
  have nm: "n \<noteq> m" using mn by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPNew m L (RIPPar P Q)) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume left_at: "\<exists>E. A = RIPPar E (RIPNew m L Q) \<and> ri_owner_extract G T n K P E"
    from left_at obtain E where eq_at: "A = RIPPar E (RIPNew m L Q)"
      and ext_e: "ri_owner_extract G T n K P E" by (elim exE conjE)
    have sq: "ri_owner_square G T n K (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
      (RIPNew m L (RIPPar E Q)) (RIPPar E (RIPNew m L Q))"
      by (rule ri_owner_square_extr_left, fact mf, fact nm, fact ext_e, fact qw)
    show ?thesis unfolding eq_at by (rule ri_owner_square_result, rule ri_owner_square_sym, fact sq)
  next
    assume right_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K (RIPNew m L Q) D"
    from right_at obtain D where eq_at: "A = RIPPar P D"
      and ext_d: "ri_owner_extract G T n K (RIPNew m L Q) D" by (elim exE conjE)
    from ri_owner_extract_new_inv[OF ext_d mf mn] show ?thesis
    proof (rule disjE)
      assume here_at: "K = L \<and> D = (atom m \<rightleftharpoons> atom n) \<bullet> Q"
      let ?p = "(atom m \<rightleftharpoons> atom n)"
      have fixed_p: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact pw, fact mf, fact nf)
      have a_eq: "A = ?p \<bullet> RIPPar P Q"
        unfolding eq_at here_at[THEN conjunct2] ri_proc.perm_simps fixed_p by (rule refl)
      have sq: "ri_owner_square G T m L (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q)) (RIPPar P Q) (RIPPar P Q)"
        by (rule ri_owner_square_extr_crossed, fact mf, fact pw, fact qw)
      have refreshed: "ri_owner_square G T n L (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
        (?p \<bullet> RIPPar P Q) (?p \<bullet> RIPPar P Q)"
        by (rule ri_owner_square_refresh, fact sq, fact nf)
      show ?thesis unfolding here_at[THEN conjunct1] a_eq
        by (rule ri_owner_square_result, rule ri_owner_square_sym, fact refreshed)
    next
      assume deep_at: "\<exists>E. D = RIPNew m L E \<and> ri_owner_extract (G(m := Some L)) T n K Q E"
      from deep_at obtain E where d_eq: "D = RIPNew m L E"
        and ext_e: "ri_owner_extract (G(m := Some L)) T n K Q E" by (elim exE conjE)
      have sq: "ri_owner_square G T n K (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
        (RIPNew m L (RIPPar P E)) (RIPPar P (RIPNew m L E))"
        by (rule ri_owner_square_extr_right, fact mf, fact pw, fact ext_e)
      show ?thesis unfolding eq_at d_eq by (rule ri_owner_square_result, rule ri_owner_square_sym, fact sq)
    qed
  qed
qed

end
