theory RI_IF9C_R16_Residuals
  imports "DIM2_D_group.RI_NWSS_Tau_Matching"
    "DIM2_D_group.RI_Demand_Residual_Lifting"
begin

section \<open>Fresh name challenge: all common charts, all fresh names\<close>

lemma ri_if9c_common_chart_avoiding:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and fin: "finite F"
    and xs: "Xs \<subseteq> ri_config_carrier G H T"
  shows "\<exists>c. ri_chart_ok G H c \<and> c ` dom H \<inter> F = {} \<and>
    (\<forall>X\<in>Xs. \<exists>P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P)"
proof -
  have fg: "finite (dom G \<union> F)" using ri_world_finite_parts(1)[OF world] fin by simp
  from ri_finite_fresh_chart_names[OF ri_world_finite_parts(2)[OF world] fg]
  obtain c where inj: "inj_on c (dom H)" and dis: "c ` dom H \<inter> (dom G \<union> F) = {}" by blast
  have ok: "ri_chart_ok G H c" unfolding ri_chart_ok_def using inj dis by blast
  have avoid: "c ` dom H \<inter> F = {}" using dis by blast
  have all: "\<forall>X\<in>Xs. \<exists>P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using xs ri_nwss_config_at_chart[OF _ ok] by blast
  show ?thesis using ok avoid all by blast
qed

lemma ri_if9c_fresh_receive_rep_iff:
  assumes carrier: "C \<in> ri_name_res_carrier G H T K"
    and opn: "ri_name_res_open G H T K C d A"
    and rep: "ri_config_rep (G(d := Some K)) H T c P"
    and eq: "A = ri_config_class (G(d := Some K)) H T c P"
  shows "ri_fresh_receive G H T K C Y \<longleftrightarrow>
    Y = ri_config_class G H T c (RIPNew d K P)"
proof
  assume h: "ri_fresh_receive G H T K C Y"
  show "Y = ri_config_class G H T c (RIPNew d K P)"
    by (rule ri_name_close_at_rep[OF ri_fresh_receive_open[OF h opn] rep eq])
next
  assume y: "Y = ri_config_class G H T c (RIPNew d K P)"
  from ri_fresh_receive_exists_unique[OF carrier] obtain Z where h: "ri_fresh_receive G H T K C Z" by blast
  have z: "Z = ri_config_class G H T c (RIPNew d K P)"
    by (rule ri_name_close_at_rep[OF ri_fresh_receive_open[OF h opn] rep eq])
  show "ri_fresh_receive G H T K C Y" using h z y by simp
qed

lemma ri_if9c_nin_step_channel:
  assumes st: "ri_nin_res_step k G H T X u K C"
  shows "ri_ref_kind G H u = Some RINameKind"
proof -
  from st obtain c P m Q where mem: "u \<in> ri_refs G H" and cp: "ri_config_rep G H T c P"
    and raw: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q"
    unfolding ri_nin_res_step_def by blast
  have label: "ri_action_wf (ri_chart_env G H c) T (RIANIn (ri_realize_ref c u) m K)"
    by (rule ri_lts_label[OF raw])
  have kind: "ri_chart_env G H c (ri_realize_ref c u) = Some RINameKind"
    using label by (simp only: ri_action_wf.simps) 
  show ?thesis using ri_chart_ref_at[OF ri_config_rep_chart[OF cp] mem] kind by simp
qed

lemma ri_if9c_known_receive_open_iff:
  assumes carrier: "C \<in> ri_name_res_carrier G H T K" and decl: "ri_ref_kind G H u = Some K"
    and opn: "ri_name_res_open G H T K C a X"
  shows "ri_known_receive_res G H T K u C Y \<longleftrightarrow> ri_known_receive G H T a K u X Y"
proof
  assume h: "ri_known_receive_res G H T K u C Y"
  show "ri_known_receive G H T a K u X Y" by (rule ri_known_receive_res_open[OF h opn])
next
  assume h: "ri_known_receive G H T a K u X Y"
  from ri_known_receive_res_exists_unique[OF carrier decl] obtain Z where z: "ri_known_receive_res G H T K u C Z" by blast
  have z': "ri_known_receive G H T a K u X Z" by (rule ri_known_receive_res_open[OF z opn])
  have eq: "Y = Z" by (rule ri_known_receive_unique[OF h z'])
  show "ri_known_receive_res G H T K u C Y" unfolding eq by (rule z)
qed

lemma ri_if9c_nin_fresh_chart_iff:
  assumes xc: "X \<in> ri_config_carrier G H T" and yc: "Y \<in> ri_config_carrier G H T"
    and chan: "ri_ref_kind G H u = Some RINameKind"
  shows "(\<forall>d. d \<notin> dom G \<longrightarrow>
    (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> R G H T A Z)) \<longleftrightarrow>
    (\<forall>c P Q d. ri_config_rep G H T c P \<longrightarrow> ri_config_rep G H T c Q \<longrightarrow>
      X = ri_config_class G H T c P \<longrightarrow> Y = ri_config_class G H T c Q \<longrightarrow>
      d \<notin> dom (ri_chart_env G H c) \<longrightarrow>
      (\<exists>A Z. ri_fresh_receive G H T K C A \<and>
        ri_sem_tau_star k G H T
          (ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) Q))) Z \<and>
        R G H T A Z))"
proof -
  let ?F = "\<lambda>d. \<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> R G H T A Z"
  note fresh = ri_nwss_fresh_index_iff[OF xc yc, where F="?F"]
  have point: "?F d \<longleftrightarrow>
      (\<exists>A Z. ri_fresh_receive G H T K C A \<and>
        ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) Q))) Z \<and>
        R G H T A Z)"
    if cq: "ri_config_rep G H T c Q" and y: "Y = ri_config_class G H T c Q"
       and cf: "d \<notin> dom (ri_chart_env G H c)" for c Q d
  proof -
    let ?B = "ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) Q))"
    have graph: "ri_fresh_challenge G H T u d K Y ?B" unfolding y
      by (rule ri_fresh_challengeI[OF cq chan cf])
    have unique: "ri_fresh_challenge G H T u d K Y B \<Longrightarrow> B = ?B" for B
      by (rule ri_fresh_challenge_rep[OF _ cq y cf])
    show ?thesis using graph unique by blast
  qed
  show ?thesis unfolding fresh using point by blast
qed

section \<open>Dependent residual: transport all supplies, preserve the actual challenge\<close>

lemma ri_if9c_supply_move_inverse:
  "ri_supply_move p (ri_supply_move (-p) v) = v"
proof (rule ext)
  fix z
  show "ri_supply_move p (ri_supply_move (-p) v) z = v z"
    unfolding ri_supply_move_def by simp
qed

lemma ri_if9c_demand_providers_move:
  assumes rows: "\<And>z. e (p \<bullet> z) = d z"
  shows "ri_demand_providers (ri_realize_demand c e) (ri_supply_move p v)
      (map (\<lambda>z. p \<bullet> z) zs) = ri_demand_providers (ri_realize_demand c d) v zs"
  unfolding ri_demand_providers_def
  by (induction zs) (simp_all add: ri_realize_demand_def rows ri_supply_move_at)

lemma ri_if9c_demand_challenge_alpha:
  assumes ch: "ri_demand_challenge G H T d v Y C"
    and m: "ri_demand_joint_move G H T c d j e p"
    and ok: "ri_sem_demand_ok G H T e"
  shows "ri_demand_challenge G H T e (ri_supply_move p v) Y C"
proof -
  from ch obtain b Q zs where pay: "ri_sem_supply_ok G H T d v" and rep: "ri_config_rep G H T b Q"
    and y: "Y = ri_config_class G H T b Q" and dz: "distinct zs" and sz: "set zs = dom d"
    and cc: "C = ri_config_class G H T b (RIPPar (ri_demand_providers (ri_realize_demand b d) v zs) Q)"
    unfolding ri_demand_challenge_def by blast
  let ?ws = "map (\<lambda>z. p \<bullet> z) zs"
  have inj: "inj_on (\<lambda>z. p \<bullet> z) (set zs)"
    using ri_demand_joint_bijection[OF m] unfolding bij_betw_def sz by blast
  have dw: "distinct ?ws" using dz inj by (simp add: distinct_map)
  have sw: "set ?ws = dom e" by (simp only: set_map sz ri_demand_joint_dom[OF m])
  have row: "e (p \<bullet> z) = d z" for z using ri_demand_joint_parts(4)[OF m] by blast
  have providers: "ri_demand_providers (ri_realize_demand b e) (ri_supply_move p v) ?ws =
    ri_demand_providers (ri_realize_demand b d) v zs"
  proof (rule ri_if9c_demand_providers_move[where e=e and p=p and d=d and c=b and v=v and zs=zs])
    fix z
    show "e (p \<bullet> z) = d z" by (rule row)
  qed
  have h: "ri_demand_challenge G H T e (ri_supply_move p v) (ri_config_class G H T b Q)
     (ri_config_class G H T b (RIPPar (ri_demand_providers (ri_realize_demand b e) (ri_supply_move p v) ?ws) Q))"
    by (rule ri_demand_challengeI[OF rep ok ri_sem_supply_transport[OF pay m] dw sw])
  show ?thesis using h unfolding providers y cc .
qed

abbreviation ri_if9c_vin_match where
  "ri_if9c_vin_match k R G H T Y d A \<equiv>
    (\<forall>v. ri_sem_supply_ok G H T d v \<longrightarrow>
       (\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
          ri_demand_challenge G H T d v Y C \<and> ri_sem_tau_star k G H T C Z \<and> R G H T B Z))"

lemma ri_if9c_vin_match_alpha_forward:
  assumes alpha: "ri_demand_res_alpha G H T d A e E"
    and old: "ri_if9c_vin_match k R G H T Y d A"
  shows "ri_if9c_vin_match k R G H T Y e E"
proof (intro allI impI)
  fix w assume w: "ri_sem_supply_ok G H T e w"
  from alpha obtain c P j Q p where a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and aa: "A = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and ee: "E = ri_config_class G H (ri_sem_demand_target G H T e) j Q"
    unfolding ri_demand_res_alpha_def ri_dres_orbit_def by blast
  let ?v = "ri_supply_move (-p) w"
  have v: "ri_sem_supply_ok G H T d ?v" by (rule ri_sem_supply_transport[OF w ri_demand_joint_inverse[OF m]])
  from old v obtain B C Z where dis: "ri_sem_discharge G H T d ?v A B"
    and ch: "ri_demand_challenge G H T d ?v Y C" and path: "ri_sem_tau_star k G H T C Z" and rel: "R G H T B Z" by blast
  have dis': "ri_sem_discharge G H T e (ri_supply_move p ?v) E B"
    unfolding ee by (rule ri_sem_discharge_alpha[OF dis[unfolded aa] a b m sc])
  have ch': "ri_demand_challenge G H T e (ri_supply_move p ?v) Y C"
    by (rule ri_if9c_demand_challenge_alpha[OF ch m ri_dres_rep_parts(1)[OF b]])
  show "\<exists>B C Z. ri_sem_discharge G H T e w E B \<and> ri_demand_challenge G H T e w Y C \<and>
       ri_sem_tau_star k G H T C Z \<and> R G H T B Z"
    using dis'[unfolded ri_if9c_supply_move_inverse] ch'[unfolded ri_if9c_supply_move_inverse] path rel by blast
qed

lemma ri_if9c_vin_match_alpha_iff:
  assumes "ri_demand_res_alpha G H T d A e E"
  shows "ri_if9c_vin_match k R G H T Y d A \<longleftrightarrow> ri_if9c_vin_match k R G H T Y e E"
proof
  assume h: "ri_if9c_vin_match k R G H T Y d A"
  show "ri_if9c_vin_match k R G H T Y e E" by (rule ri_if9c_vin_match_alpha_forward[where k=k and R=R and G=G and H=H and T=T and Y=Y and d=d and A=A and e=e and E=E], fact assms, fact h)
next
  assume h: "ri_if9c_vin_match k R G H T Y e E"
  have rev: "ri_demand_res_alpha G H T e E d A" by (rule ri_demand_res_alpha_sym, fact assms)
  show "ri_if9c_vin_match k R G H T Y d A"
    by (rule ri_if9c_vin_match_alpha_forward[where k=k and R=R and G=G and H=H and T=T and Y=Y and d=e and A=E and e=d and E=A], fact rev, fact h)
qed

lemma ri_if9c_demand_step_self_member:
  assumes st: "ri_sem_demand_class_step k G H T X d A"
  shows "(d,A) \<in> ri_demand_res_class G H T d A"
proof -
  from st obtain c P Q where ok: "ri_sem_demand_ok G H T d" and rep: "ri_config_rep G H T c P"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and aa: "A = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    unfolding ri_sem_demand_class_step_def by blast
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding aa by (rule ri_config_class_member, rule ri_sem_demand_endpoint[OF rep ok step])
  show ?thesis unfolding ri_demand_res_class_def using ri_demand_res_alpha_refl[OF ok ac] by simp
qed

lemma ri_if9c_vin_all_residual_members:
  "ri_nwss_vin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow>
      (\<forall>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A))"
  unfolding ri_nwss_vin_at_def
proof
  assume h: "\<forall>d A. ri_sem_demand_class_step k G H T X d A \<longrightarrow> ri_if9c_vin_match k R G H T Y d A"
  show "\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow> (\<forall>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A)"
  proof (rule allI, rule impI, rule ballI)
    fix C q
    assume st: "ri_demand_res_step k G H T X C" and mem: "q \<in> C"
    obtain d A where q: "q = (d,A)" by (cases q) auto
    have dm: "(d,A) \<in> C" using mem unfolding q .
    have step: "ri_sem_demand_class_step k G H T X d A"
      by (rule ri_demand_res_step_member, fact st, fact dm)
    have hit: "ri_if9c_vin_match k R G H T Y d A"
      by (rule h[THEN spec, THEN spec, THEN mp], fact step)
    show "(\<lambda>(d,A). ri_if9c_vin_match k R G H T Y d A) q"
      unfolding q split_conv by (fact hit)
  qed
next
  assume h: "\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow> (\<forall>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A)"
  show "\<forall>d A. ri_sem_demand_class_step k G H T X d A \<longrightarrow> ri_if9c_vin_match k R G H T Y d A"
  proof (rule allI, rule allI, rule impI)
    fix d A assume st: "ri_sem_demand_class_step k G H T X d A"
    let ?C = "ri_demand_res_class G H T d A"
    have rs: "ri_demand_res_step k G H T X ?C"
      unfolding ri_demand_res_step_def using st by blast
    have mem: "(d,A) \<in> ?C" by (rule ri_if9c_demand_step_self_member, fact st)
    have all: "\<forall>(e,E)\<in>?C. ri_if9c_vin_match k R G H T Y e E"
      by (rule h[THEN spec, THEN mp], fact rs)
    have hit: "(\<lambda>(e,E). ri_if9c_vin_match k R G H T Y e E) (d,A)"
      by (rule bspec, fact all, fact mem)
    show "ri_if9c_vin_match k R G H T Y d A" by (fact hit[unfolded split_conv])
  qed
qed

text \<open>Choice of a representative is permitted only after the supply
and discharge transport above: the selected member must match ALL supplies.
No existential choice of an easy supply is introduced.\<close>
lemma ri_if9c_vin_one_rep_per_residual:
  "ri_nwss_vin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow>
      (\<exists>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A))"
  unfolding ri_if9c_vin_all_residual_members
proof
  assume h: "\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow> (\<forall>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A)"
  show "\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow> (\<exists>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A)"
  proof (rule allI, rule impI)
    fix C assume st: "ri_demand_res_step k G H T X C"
    from st obtain d A where s: "ri_sem_demand_class_step k G H T X d A" and c: "C = ri_demand_res_class G H T d A"
      unfolding ri_demand_res_step_def by (elim exE conjE)
    have mem: "(d,A) \<in> C" unfolding c by (rule ri_if9c_demand_step_self_member, fact s)
    have all: "\<forall>(e,E)\<in>C. ri_if9c_vin_match k R G H T Y e E"
      by (rule h[THEN spec, THEN mp], fact st)
    have hit: "(\<lambda>(e,E). ri_if9c_vin_match k R G H T Y e E) (d,A)"
      by (rule bspec, fact all, fact mem)
    show "\<exists>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A"
      by (rule bexI[where x="(d,A)"], fact hit, fact mem)
  qed
next
  assume h: "\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow> (\<exists>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A)"
  show "\<forall>C. ri_demand_res_step k G H T X C \<longrightarrow> (\<forall>(d,A)\<in>C. ri_if9c_vin_match k R G H T Y d A)"
  proof (rule allI, rule impI, rule ballI)
    fix C q
    assume st: "ri_demand_res_step k G H T X C" and mm: "q \<in> C"
    from st obtain d A where s: "ri_sem_demand_class_step k G H T X d A" and c: "C = ri_demand_res_class G H T d A"
      unfolding ri_demand_res_step_def by (elim exE conjE)
    have ex: "\<exists>(e,E)\<in>C. ri_if9c_vin_match k R G H T Y e E"
      by (rule h[THEN spec, THEN mp], fact st)
    from ex obtain r where rm: "r \<in> C" and rh: "(\<lambda>(e,E). ri_if9c_vin_match k R G H T Y e E) r"
      by (elim bexE)
    obtain e E where r: "r = (e,E)" by (cases r) auto
    have mem: "(e,E) \<in> C" using rm unfolding r .
    have match: "ri_if9c_vin_match k R G H T Y e E" by (fact rh[unfolded r split_conv])
    obtain f F where q: "q = (f,F)" by (cases q) auto
    have fm: "(f,F) \<in> C" using mm unfolding q .
    have ae: "ri_demand_res_alpha G H T d A e E"
      by (fact mem[unfolded c ri_demand_res_class_def mem_Collect_eq split_conv])
    have af: "ri_demand_res_alpha G H T d A f F"
      by (fact fm[unfolded c ri_demand_res_class_def mem_Collect_eq split_conv])
    have ea: "ri_demand_res_alpha G H T e E d A" by (rule ri_demand_res_alpha_sym, fact ae)
    have ef: "ri_demand_res_alpha G H T e E f F" by (rule ri_demand_res_alpha_trans, fact ea, fact af)
    have hit: "ri_if9c_vin_match k R G H T Y f F"
      by (rule ri_if9c_vin_match_alpha_forward[where k=k and R=R and G=G and H=H and T=T and Y=Y and d=e and A=E and e=f and E=F], fact ef, fact match)
    show "(\<lambda>(d,A). ri_if9c_vin_match k R G H T Y d A) q"
      unfolding q split_conv by (fact hit)
  qed
qed

end
