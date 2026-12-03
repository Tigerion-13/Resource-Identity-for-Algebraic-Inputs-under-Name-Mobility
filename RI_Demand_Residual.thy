theory RI_Demand_Residual
  imports RI_Demand_Joint_Transport
begin

text \<open>Joint demand/derivative orbit. A witness is not just an
isomorphism of the labels: it also transports the actual derivative.
The outer quotient below is on pairs (semantic demand, configuration
class), exactly the dependent carrier of FV157.\<close>
definition ri_dres_rep :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_dres_rep G H T d c P \<longleftrightarrow> ri_sem_demand_ok G H T d \<and>
    ri_config_rep G H (ri_sem_demand_target G H T d) c P"

definition ri_dres_orbit :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_dres_orbit G H T d c P e b Q \<longleftrightarrow>
    ri_dres_rep G H T d c P \<and> ri_dres_rep G H T e b Q \<and>
    (\<exists>p. ri_demand_joint_move G H T c d b e p \<and>
      ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q)"

lemma ri_dres_rep_parts:
  assumes h: "ri_dres_rep G H T d c P"
  shows "ri_sem_demand_ok G H T d" and "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
proof -
  show "ri_sem_demand_ok G H T d" by (fact h[unfolded ri_dres_rep_def, THEN conjunct1])
  show "ri_config_rep G H (ri_sem_demand_target G H T d) c P" by (fact h[unfolded ri_dres_rep_def, THEN conjunct2])
qed

lemma ri_dres_orbit_parts:
  assumes h: "ri_dres_orbit G H T d c P e b Q"
  shows "ri_dres_rep G H T d c P" and "ri_dres_rep G H T e b Q"
proof -
  show "ri_dres_rep G H T d c P" by (fact h[unfolded ri_dres_orbit_def, THEN conjunct1])
  show "ri_dres_rep G H T e b Q" by (fact h[unfolded ri_dres_orbit_def, THEN conjunct2, THEN conjunct1])
qed

lemma ri_dres_orbitI:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p"
    and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
  shows "ri_dres_orbit G H T d c P e b Q"
  unfolding ri_dres_orbit_def by (rule conjI, fact a, rule conjI, fact b, rule exI[where x=p], rule conjI, fact m, fact sc)

lemma ri_dres_orbit_refl:
  assumes h: "ri_dres_rep G H T d c P"
  shows "ri_dres_orbit G H T d c P d c P"
proof -
  have sc: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) (0 \<bullet> P) P"
    unfolding permute_zero by (rule ri_sc.SCRef, rule ri_config_rep_proc, rule ri_dres_rep_parts(2), fact h)
  show ?thesis by (rule ri_dres_orbitI, fact h, fact h, rule ri_demand_joint_zero, fact sc)
qed

lemma ri_dres_orbit_transport_sc:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p"
    and sc: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) A B"
  shows "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> A) (p \<bullet> B)"
proof -
  have tar: "p \<bullet> ri_sem_demand_target G H T d = ri_sem_demand_target G H T e"
    by (rule ri_demand_joint_target, fact m, rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact a,
        rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact b, rule ri_dres_rep_parts(1), fact a, rule ri_dres_rep_parts(1), fact b)
  have moved: "ri_sc (p \<bullet> ri_chart_env G H c) (p \<bullet> ri_sem_demand_target G H T d) (p \<bullet> A) (p \<bullet> B)"
    by (rule ri_sc_perm_forward, fact sc)
  show ?thesis by (fact moved[unfolded ri_demand_joint_parts(1)[OF m] tar])
qed

lemma ri_dres_orbit_sym:
  assumes h: "ri_dres_orbit G H T d c P e b Q"
  shows "ri_dres_orbit G H T e b Q d c P"
proof -
  from h obtain p where a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p" and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  have mi: "ri_demand_joint_move G H T b e c d (-p)" by (rule ri_demand_joint_inverse, fact m)
  have s: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> Q)"
    by (rule ri_dres_orbit_transport_sc, fact b, fact a, fact mi, fact sc)
  have ss: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) ((-p) \<bullet> Q) P"
    by (rule ri_sc.SCSym, fact s[unfolded permute_minus_cancel])
  show ?thesis by (rule ri_dres_orbitI, fact b, fact a, fact mi, fact ss)
qed

lemma ri_dres_orbit_trans:
  assumes h: "ri_dres_orbit G H T d c P e b Q" and j: "ri_dres_orbit G H T e b Q f a R"
  shows "ri_dres_orbit G H T d c P f a R"
proof -
  from h obtain p where cp: "ri_dres_rep G H T d c P" and bq: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p" and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  from j obtain q where ar: "ri_dres_rep G H T f a R"
    and n: "ri_demand_joint_move G H T b e a f q" and ss: "ri_sc (ri_chart_env G H a) (ri_sem_demand_target G H T f) (q \<bullet> Q) R"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  have mn: "ri_demand_joint_move G H T c d a f (q + p)" by (rule ri_demand_joint_plus, fact m, fact n)
  have s: "ri_sc (ri_chart_env G H a) (ri_sem_demand_target G H T f) (q \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    by (rule ri_dres_orbit_transport_sc, fact bq, fact ar, fact n, fact sc)
  have comp: "ri_sc (ri_chart_env G H a) (ri_sem_demand_target G H T f) ((q + p) \<bullet> P) R"
    unfolding permute_plus by (rule ri_sc.SCTrans, fact s, fact ss)
  show ?thesis by (rule ri_dres_orbitI, fact cp, fact ar, fact mn, fact comp)
qed

lemma ri_dres_orbit_config:
  assumes ok: "ri_sem_demand_ok G H T d"
    and orb: "ri_config_orbit G H (ri_sem_demand_target G H T d) c P b Q"
  shows "ri_dres_orbit G H T d c P d b Q"
proof -
  from orb obtain p where cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and bq: "ri_config_rep G H (ri_sem_demand_target G H T d) b Q"
    and r: "ri_chart_refresh G H (ri_sem_demand_target G H T d) c b p"
    and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T d) (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have a: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact cp)
  have b: "ri_dres_rep G H T d b Q" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact bq)
  have m: "ri_demand_joint_move G H T c d b d p" by (rule ri_demand_joint_chart_refresh, fact r,
      rule ri_config_rep_chart, fact cp, rule ri_config_rep_chart, fact bq)
  show ?thesis by (rule ri_dres_orbitI, fact a, fact b, fact m, fact sc)
qed

lemma ri_dres_orbit_rebase:
  assumes h: "ri_dres_orbit G H T d c P e b Q"
    and l: "ri_config_orbit G H (ri_sem_demand_target G H T d) a A c P"
    and r: "ri_config_orbit G H (ri_sem_demand_target G H T e) b Q j B"
  shows "ri_dres_orbit G H T d a A e j B"
proof -
  have ll: "ri_dres_orbit G H T d a A d c P"
    by (rule ri_dres_orbit_config, rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(1), fact h, fact l)
  have rr: "ri_dres_orbit G H T e b Q e j B"
    by (rule ri_dres_orbit_config, rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(2), fact h, fact r)
  show ?thesis by (rule ri_dres_orbit_trans, rule ri_dres_orbit_trans, fact ll, fact h, fact rr)
qed

text \<open>Dependent pair quotient. Existing configuration equivalence
is absorbed, but binder permutations preserving subjects can identify
more pairs even at a fixed demand. No uniqueness of such a permutation
is asserted.\<close>
definition ri_demand_res_alpha :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_demand_res_alpha G H T d X e Y \<longleftrightarrow>
    (\<exists>c P b Q. ri_dres_orbit G H T d c P e b Q \<and>
      X = ri_config_class G H (ri_sem_demand_target G H T d) c P \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q)"

lemma ri_demand_res_alpha_rep:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
  shows "ri_demand_res_alpha G H T d (ri_config_class G H (ri_sem_demand_target G H T d) c P)
      e (ri_config_class G H (ri_sem_demand_target G H T e) j Q) \<longleftrightarrow> ri_dres_orbit G H T d c P e j Q"
proof (rule iffI)
  assume h: "ri_demand_res_alpha G H T d (ri_config_class G H (ri_sem_demand_target G H T d) c P) e (ri_config_class G H (ri_sem_demand_target G H T e) j Q)"
  from h obtain c' P' j' Q' where orb: "ri_dres_orbit G H T d c' P' e j' Q'"
    and l: "ri_config_class G H (ri_sem_demand_target G H T d) c P = ri_config_class G H (ri_sem_demand_target G H T d) c' P'"
    and r: "ri_config_class G H (ri_sem_demand_target G H T e) j Q = ri_config_class G H (ri_sem_demand_target G H T e) j' Q'"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have ll: "ri_config_orbit G H (ri_sem_demand_target G H T d) c P c' P'"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), fact a, rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(1), fact orb, fact l)
  have rr: "ri_config_orbit G H (ri_sem_demand_target G H T e) j' Q' j Q"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(2), fact orb,
        rule ri_dres_rep_parts(2), fact b, fact r[symmetric])
  show "ri_dres_orbit G H T d c P e j Q" by (rule ri_dres_orbit_rebase, fact orb, fact ll, fact rr)
next
  assume h: "ri_dres_orbit G H T d c P e j Q"
  show "ri_demand_res_alpha G H T d (ri_config_class G H (ri_sem_demand_target G H T d) c P) e (ri_config_class G H (ri_sem_demand_target G H T e) j Q)"
    unfolding ri_demand_res_alpha_def by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=j], rule exI[where x=Q], rule conjI, fact h, simp)
qed

lemma ri_demand_res_alpha_refl:
  assumes d: "ri_sem_demand_ok G H T d" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "ri_demand_res_alpha G H T d X d X"
proof -
  from x obtain c P where cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and eq: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have h: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact d, fact cp)
  show ?thesis unfolding eq by (rule ri_demand_res_alpha_rep[THEN iffD2], fact h, fact h, rule ri_dres_orbit_refl, fact h)
qed

lemma ri_demand_res_alpha_sym:
  assumes h: "ri_demand_res_alpha G H T d X e Y"
  shows "ri_demand_res_alpha G H T e Y d X"
proof -
  from h obtain c P b Q where orb: "ri_dres_orbit G H T d c P e b Q"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  show ?thesis unfolding x y by (rule ri_demand_res_alpha_rep[THEN iffD2], rule ri_dres_orbit_parts(2), fact orb,
      rule ri_dres_orbit_parts(1), fact orb, rule ri_dres_orbit_sym, fact orb)
qed

lemma ri_demand_res_alpha_trans:
  assumes h: "ri_demand_res_alpha G H T d X e Y" and j: "ri_demand_res_alpha G H T e Y f Z"
  shows "ri_demand_res_alpha G H T d X f Z"
proof -
  from h obtain c P b Q where orb: "ri_dres_orbit G H T d c P e b Q"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  from j obtain b' Q' a R where orb': "ri_dres_orbit G H T e b' Q' f a R"
    and y': "Y = ri_config_class G H (ri_sem_demand_target G H T e) b' Q'"
    and z: "Z = ri_config_class G H (ri_sem_demand_target G H T f) a R"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have eq: "ri_config_class G H (ri_sem_demand_target G H T e) b Q = ri_config_class G H (ri_sem_demand_target G H T e) b' Q'"
    by (rule trans, fact y[symmetric], fact y')
  have mid: "ri_config_orbit G H (ri_sem_demand_target G H T e) b Q b' Q'"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(2), fact orb,
        rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(1), fact orb', fact eq)
  have m: "ri_dres_orbit G H T e b Q e b' Q'"
    by (rule ri_dres_orbit_config, rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(2), fact orb, fact mid)
  have comp: "ri_dres_orbit G H T d c P f a R"
    by (rule ri_dres_orbit_trans, rule ri_dres_orbit_trans, fact orb, fact m, fact orb')
  show ?thesis unfolding x z by (rule ri_demand_res_alpha_rep[THEN iffD2], rule ri_dres_orbit_parts(1), fact comp,
      rule ri_dres_orbit_parts(2), fact comp, fact comp)
qed

type_synonym 'd ri_demand_res_class_type = "(ri_sem_demand \<times> 'd ri_conf_class) set"

definition ri_demand_res_class :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_demand_res_class_type" where
  "ri_demand_res_class G H T d X = {(e,Y). ri_demand_res_alpha G H T d X e Y}"

definition ri_demand_res_carrier :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_demand_res_class_type set" where
  "ri_demand_res_carrier G H T = {C. \<exists>d X. ri_sem_demand_ok G H T d \<and>
    X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d) \<and> C = ri_demand_res_class G H T d X}"

lemma ri_demand_res_class_eq:
  fixes G :: "'d::fs ri_nctx"
  assumes d: "ri_sem_demand_ok G H T d" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    and e: "ri_sem_demand_ok G H T e" and y: "Y \<in> ri_config_carrier G H (ri_sem_demand_target G H T e)"
  shows "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y \<longleftrightarrow> ri_demand_res_alpha G H T d X e Y"
proof (rule iffI)
  assume eq: "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y"
  have yy: "ri_demand_res_alpha G H T e Y e Y" by (rule ri_demand_res_alpha_refl, fact e, fact y)
  have mem: "(e,Y) \<in> ri_demand_res_class G H T e Y" unfolding ri_demand_res_class_def by (simp only: mem_Collect_eq split_conv yy)
  have mem2: "(e,Y) \<in> ri_demand_res_class G H T d X" unfolding eq by (fact mem)
  show "ri_demand_res_alpha G H T d X e Y" by (fact mem2[unfolded ri_demand_res_class_def mem_Collect_eq split_conv])
next
  assume xy: "ri_demand_res_alpha G H T d X e Y"
  show "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y"
  proof (rule set_eqI)
    fix z :: "ri_sem_demand \<times> 'd ri_conf_class"
    obtain f Z where z: "z = (f,Z)" by (cases z) auto
    have eq: "ri_demand_res_alpha G H T d X f Z \<longleftrightarrow> ri_demand_res_alpha G H T e Y f Z"
    proof (rule iffI)
      assume xz: "ri_demand_res_alpha G H T d X f Z"
      show "ri_demand_res_alpha G H T e Y f Z" by (rule ri_demand_res_alpha_trans, rule ri_demand_res_alpha_sym, fact xy, fact xz)
    next
      assume yz: "ri_demand_res_alpha G H T e Y f Z"
      show "ri_demand_res_alpha G H T d X f Z" by (rule ri_demand_res_alpha_trans, fact xy, fact yz)
    qed
    show "(z \<in> ri_demand_res_class G H T d X) = (z \<in> ri_demand_res_class G H T e Y)"
      unfolding z ri_demand_res_class_def by (simp only: mem_Collect_eq split_conv eq)
  qed
qed

end
