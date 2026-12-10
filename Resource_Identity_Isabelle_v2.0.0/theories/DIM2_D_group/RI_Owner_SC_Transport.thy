theory RI_Owner_SC_Transport
  imports RI_Owner_SC_Compatible_Transport
begin

section \<open>Owner SC Scope Transport\<close>

(* Source theory: RI_Owner_SC_Scope_Transport (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Owner SC Transport\<close>

(* Source theory: RI_Owner_SC_Transport (v1.1.0). Original body follows. *)

text \<open>Parallel association preserves each of the three possible
  selected branches. Every lower edge uses the original typed monoid law.\<close>
lemma ri_owner_transfer_par_assoc:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q" and rw: "ri_proc_wf G T R"
  shows "ri_owner_transfer G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) A"
    and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note fin_at = ri_proc_wf_finite[OF pw]
  have pw_big: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_owner_weaken_one, fact pw, fact nf)
  have qw_big: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_owner_weaken_one, fact qw, fact nf)
  have rw_big: "ri_proc_wf (G(n := Some K)) T R" by (rule ri_owner_weaken_one, fact rw, fact nf)
  have pwqw: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact pw, fact qw)
  have qwrw: "ri_proc_wf G T (RIPPar Q R)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact qw, fact rw)
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume left_at: "\<exists>D. A = RIPPar D R \<and> ri_owner_extract G T n K (RIPPar P Q) D"
    from left_at obtain D where eq_at: "A = RIPPar D R" and ext_d: "ri_owner_extract G T n K (RIPPar P Q) D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ext_d] show ?thesis
    proof (rule disjE)
      assume p_at: "\<exists>E. D = RIPPar E Q \<and> ri_owner_extract G T n K P E"
      from p_at obtain E where eq_d: "D = RIPPar E Q" and ext_e: "ri_owner_extract G T n K P E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) (RIPPar E (RIPPar Q R))"
        by (rule ri_owner_extract.OELeft, fact ext_e, fact qwrw)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar E (RIPPar Q R))"
        unfolding eq_at eq_d by (rule ri_sc_par_assoc_wf, rule ri_owner_extract_target, fact ext_e, fact qw_big, fact rw_big)
      show ?thesis by (rule exI[where x="RIPPar E (RIPPar Q R)"], rule conjI, fact out_at, fact lower)
    next
      assume q_at: "\<exists>E. D = RIPPar P E \<and> ri_owner_extract G T n K Q E"
      from q_at obtain E where eq_d: "D = RIPPar P E" and ext_e: "ri_owner_extract G T n K Q E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) (RIPPar P (RIPPar E R))"
        by (rule ri_owner_extract.OERight, fact pw, rule ri_owner_extract.OELeft, fact ext_e, fact rw)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar P (RIPPar E R))"
        unfolding eq_at eq_d by (rule ri_sc_par_assoc_wf, fact pw_big, rule ri_owner_extract_target, fact ext_e, fact rw_big)
      show ?thesis by (rule exI[where x="RIPPar P (RIPPar E R)"], rule conjI, fact out_at, fact lower)
    qed
  next
    assume right_at: "\<exists>E. A = RIPPar (RIPPar P Q) E \<and> ri_owner_extract G T n K R E"
    from right_at obtain E where eq_at: "A = RIPPar (RIPPar P Q) E" and ext_e: "ri_owner_extract G T n K R E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) (RIPPar P (RIPPar Q E))"
      by (rule ri_owner_extract.OERight, fact pw, rule ri_owner_extract.OERight, fact qw, fact ext_e)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar P (RIPPar Q E))"
      unfolding eq_at by (rule ri_sc_par_assoc_wf, fact pw_big, fact qw_big, rule ri_owner_extract_target, fact ext_e)
    show ?thesis by (rule exI[where x="RIPPar P (RIPPar Q E)"], rule conjI, fact out_at, fact lower)
  qed
qed

lemma ri_owner_transfer_par_assoc_reverse:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q" and rw: "ri_proc_wf G T R"
  shows "ri_owner_transfer G T (RIPPar P (RIPPar Q R)) (RIPPar (RIPPar P Q) R)"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) A"
    and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note fin_at = ri_proc_wf_finite[OF pw]
  have pw_big: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_owner_weaken_one, fact pw, fact nf)
  have qw_big: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_owner_weaken_one, fact qw, fact nf)
  have rw_big: "ri_proc_wf (G(n := Some K)) T R" by (rule ri_owner_weaken_one, fact rw, fact nf)
  have pwqw: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact pw, fact qw)
  have qwrw: "ri_proc_wf G T (RIPPar Q R)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact qw, fact rw)
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume left_at: "\<exists>E. A = RIPPar E (RIPPar Q R) \<and> ri_owner_extract G T n K P E"
    from left_at obtain E where eq_at: "A = RIPPar E (RIPPar Q R)" and ext_e: "ri_owner_extract G T n K P E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar E Q) R)"
      by (rule ri_owner_extract.OELeft, rule ri_owner_extract.OELeft, fact ext_e, fact qw, fact rw)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar (RIPPar E Q) R)"
      unfolding eq_at by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule ri_owner_extract_target, fact ext_e, fact qw_big, fact rw_big)
    show ?thesis by (rule exI[where x="RIPPar (RIPPar E Q) R"], rule conjI, fact out_at, fact lower)
  next
    assume right_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K (RIPPar Q R) D"
    from right_at obtain D where eq_at: "A = RIPPar P D" and ext_d: "ri_owner_extract G T n K (RIPPar Q R) D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ext_d] show ?thesis
    proof (rule disjE)
      assume q_at: "\<exists>E. D = RIPPar E R \<and> ri_owner_extract G T n K Q E"
      from q_at obtain E where eq_d: "D = RIPPar E R" and ext_e: "ri_owner_extract G T n K Q E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar P E) R)"
        by (rule ri_owner_extract.OELeft, rule ri_owner_extract.OERight, fact pw, fact ext_e, fact rw)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar (RIPPar P E) R)"
        unfolding eq_at eq_d by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact pw_big, rule ri_owner_extract_target, fact ext_e, fact rw_big)
      show ?thesis by (rule exI[where x="RIPPar (RIPPar P E) R"], rule conjI, fact out_at, fact lower)
    next
      assume r_at: "\<exists>E. D = RIPPar Q E \<and> ri_owner_extract G T n K R E"
      from r_at obtain E where eq_d: "D = RIPPar Q E" and ext_e: "ri_owner_extract G T n K R E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar P Q) E)"
        by (rule ri_owner_extract.OERight, fact pwqw, fact ext_e)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar (RIPPar P Q) E)"
        unfolding eq_at eq_d by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact pw_big, fact qw_big, rule ri_owner_extract_target, fact ext_e)
      show ?thesis by (rule exI[where x="RIPPar (RIPPar P Q) E"], rule conjI, fact out_at, fact lower)
    qed
  qed
qed

text \<open>Original SC induction, proving both directions together.
  Symmetry exchanges the two results; transitivity composes the actual
  intermediate live extraction and retains its lower SC. No route
  totality or general restriction inversion is assumed.\<close>
lemma ri_sc_live_owner_transport:
  assumes sc_at: "ri_sc G T P Q"
  shows "ri_owner_transfer G T P Q \<and> ri_owner_transfer G T Q P"
  using sc_at
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule conjI, rule ri_owner_transfer_refl, rule ri_owner_transfer_refl)
next
  case SCSym
  show ?case by (rule conjI, fact SCSym.IH[THEN conjunct2], fact SCSym.IH[THEN conjunct1])
next
  case SCTrans
  show ?case by (rule conjI, rule ri_owner_transfer_trans, fact SCTrans.IH(1)[THEN conjunct1],
      fact SCTrans.IH(2)[THEN conjunct1], rule ri_owner_transfer_trans,
      fact SCTrans.IH(2)[THEN conjunct2], fact SCTrans.IH(1)[THEN conjunct2])
next
  case SCParUnit
  show ?case by (rule conjI, rule ri_owner_transfer_par_unit, rule ri_owner_transfer_par_unit_reverse)
next
  case SCParComm
  note parts_at = ri_completion_wf_par_components[OF SCParComm.hyps(1)]
  show ?case by (rule conjI, rule ri_owner_transfer_par_comm, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2],
      rule ri_owner_transfer_par_comm, fact parts_at[THEN conjunct2], fact parts_at[THEN conjunct1])
next
  case SCParAssoc
  note parts_at = ri_completion_wf_par_components[OF SCParAssoc.hyps(1)]
  note left_at = ri_completion_wf_par_components[OF parts_at[THEN conjunct1]]
  show ?case by (rule conjI, rule ri_owner_transfer_par_assoc, fact left_at[THEN conjunct1], fact left_at[THEN conjunct2],
      fact parts_at[THEN conjunct2], rule ri_owner_transfer_par_assoc_reverse,
      fact left_at[THEN conjunct1], fact left_at[THEN conjunct2], fact parts_at[THEN conjunct2])
next
  case SCNewUnit
  note fin_at = ri_proc_wf_finite[OF SCNewUnit.hyps(3)]
  show ?case by (rule conjI, rule ri_owner_transfer_new_unit, fact SCNewUnit.hyps(1), fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2],
      rule ri_owner_transfer_zero)
next
  case (SCNewComm a G b T K L P)
  note fin_at = ri_proc_wf_finite[OF SCNewComm.hyps(4)]
  have bf_big: "b \<notin> dom (G(a := Some K))" using SCNewComm.hyps(2,3) unfolding ri_scope_dom_update by auto
  have af_big: "a \<notin> dom (G(b := Some L))" using SCNewComm.hyps(1,3) unfolding ri_scope_dom_update by auto
  have w1: "ri_proc_wf ((G(a := Some K))(b := Some L)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_boundary_wf_new_body, fact SCNewComm.hyps(4), fact SCNewComm.hyps(1), fact bf_big)
  have w2: "ri_proc_wf ((G(b := Some L))(a := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_boundary_wf_new_body, fact SCNewComm.hyps(5), fact SCNewComm.hyps(2), fact af_big)
  have ba: "b \<noteq> a" using SCNewComm.hyps(3) by simp
  show ?case by (rule conjI, rule ri_owner_transfer_new_comm, fact SCNewComm.hyps(1), fact SCNewComm.hyps(2),
      fact SCNewComm.hyps(3), fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact w1,
      rule ri_owner_transfer_new_comm, fact SCNewComm.hyps(2), fact SCNewComm.hyps(1), fact ba,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact w2)
next
  case SCExtr
  note parts_at = ri_completion_wf_par_components[OF SCExtr.hyps(4)]
  show ?case by (rule conjI, rule ri_owner_transfer_extr, fact SCExtr.hyps(1), fact parts_at[THEN conjunct1],
      rule ri_boundary_wf_new_body, fact parts_at[THEN conjunct2], fact SCExtr.hyps(1),
      rule ri_owner_transfer_extr_reverse, fact SCExtr.hyps(1), fact parts_at[THEN conjunct1],
      rule ri_boundary_wf_new_body, fact parts_at[THEN conjunct2], fact SCExtr.hyps(1))
next
  case SCAlgOut
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vout_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vout_impossible, assumption)
next
  case SCAlgNGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption)
next
  case SCAlgVGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption)
next
  case SCPar
  show ?case by (rule conjI, rule ri_owner_transfer_par, fact SCPar.hyps(1), fact SCPar.hyps(2),
      fact SCPar.IH(1)[THEN conjunct1], fact SCPar.IH(2)[THEN conjunct1],
      rule ri_owner_transfer_par, rule ri_sc.SCSym, fact SCPar.hyps(1), rule ri_sc.SCSym, fact SCPar.hyps(2),
      fact SCPar.IH(1)[THEN conjunct2], fact SCPar.IH(2)[THEN conjunct2])
next
  case SCRep
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_rep_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_rep_impossible, assumption)
next
  case SCNew
  show ?case by (rule conjI, rule ri_owner_transfer_new, fact SCNew.hyps(3), fact SCNew.hyps(1),
      fact SCNew.hyps(2), fact SCNew.hyps(4), fact SCNew.IH[THEN conjunct1],
      rule ri_owner_transfer_new, fact SCNew.hyps(3), fact SCNew.hyps(1), fact SCNew.hyps(2),
      rule ri_sc.SCSym, fact SCNew.hyps(4), fact SCNew.IH[THEN conjunct2])
next
  case SCNIn
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_nin_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_nin_impossible, assumption)
next
  case SCVIn
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vin_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vin_impossible, assumption)
next
  case SCNGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption)
next
  case SCVGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption)
qed

lemma ri_owner_extract_sc_transport:
  assumes sc_at: "ri_sc G T P Q" and ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  shows "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  by (rule ri_owner_transfer_at, rule ri_sc_live_owner_transport[THEN conjunct1], fact sc_at, fact ext_at, fact live_at)

end
