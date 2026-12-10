theory DIM2_D_Nominal_Replay
  imports DIM2_D_Operational_Replay RI_Demand_Challenge
begin

text \<open>Legacy source: RI_Handle_Worlds.thy, declaration ri_world_wf. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_world_wf :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> bool" where
  "dim2_d_world_wf G H T \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and> finite (dom T)"
lemma dim2_d_world_wf_eq: "dim2_d_world_wf = ri_world_wf"
  unfolding dim2_d_world_wf_def ri_world_wf_def
  by (rule refl)

text \<open>Legacy source: RI_Handle_Worlds.thy, declaration ri_refs. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_refs :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> ri_reference set" where
  "dim2_d_refs G H = RIPublic ` dom G \<union> RIHandle ` dom H"
lemma dim2_d_refs_eq: "dim2_d_refs = ri_refs"
  unfolding dim2_d_refs_def ri_refs_def
  by (rule refl)

text \<open>Legacy source: RI_Handle_Worlds.thy, declaration ri_chart_ok. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_chart_ok :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> ri_chart \<Rightarrow> bool" where
  "dim2_d_chart_ok G H c \<longleftrightarrow> inj_on c (dom H) \<and> c ` dom H \<inter> dom G = {}"
lemma dim2_d_chart_ok_eq: "dim2_d_chart_ok = ri_chart_ok"
  unfolding dim2_d_chart_ok_def ri_chart_ok_def
  by (rule refl)

text \<open>Legacy source: RI_Handle_Worlds.thy, declaration ri_chart_env. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_chart_env :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_nctx" where
  "dim2_d_chart_env G H c a = (if a \<in> dom G then G a
    else if a \<in> c ` dom H then H (inv_into (dom H) c a) else None)"
lemma dim2_d_chart_env_eq: "dim2_d_chart_env = ri_chart_env"
  unfolding dim2_d_chart_env_def ri_chart_env_def
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_name_only_perm. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_name_only_perm where
  "dim2_d_name_only_perm p \<longleftrightarrow>
    (\<forall>x::ri_vvar. p \<bullet> x = x) \<and> (\<forall>h::ri_handle. p \<bullet> h = h)"
lemma dim2_d_name_only_perm_eq: "dim2_d_name_only_perm = ri_name_only_perm"
  unfolding dim2_d_name_only_perm_def ri_name_only_perm_def
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_chart_refresh. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_chart_refresh :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_chart \<Rightarrow> perm \<Rightarrow> bool" where
  "dim2_d_chart_refresh G H T c d p \<longleftrightarrow>
    dim2_d_base_fixes p G T \<and> (\<forall>h\<in>dom H. p \<bullet> c h = d h) \<and> dim2_d_name_only_perm p"
lemma dim2_d_chart_refresh_eq: "dim2_d_chart_refresh = ri_chart_refresh"
  unfolding dim2_d_chart_refresh_def ri_chart_refresh_def dim2_d_base_fixes_eq dim2_d_name_only_perm_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_config_rep. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_config_rep where
  "dim2_d_config_rep G H T c P \<longleftrightarrow>
    dim2_d_world_wf G H T \<and> dim2_d_chart_ok G H c \<and> dim2_d_proc_wf (dim2_d_chart_env G H c) T P"
lemma dim2_d_config_rep_eq: "dim2_d_config_rep = ri_config_rep"
  unfolding dim2_d_config_rep_def ri_config_rep_def dim2_d_proc_wf_eq dim2_d_world_wf_eq dim2_d_chart_env_eq dim2_d_chart_ok_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_config_orbit. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_config_orbit where
  "dim2_d_config_orbit G H T c P d Q \<longleftrightarrow>
    dim2_d_config_rep G H T c P \<and> dim2_d_config_rep G H T d Q \<and>
    (\<exists>p. dim2_d_chart_refresh G H T c d p \<and> dim2_d_sc (dim2_d_chart_env G H d) T (p \<bullet> P) Q)"
lemma dim2_d_config_orbit_eq: "dim2_d_config_orbit = ri_config_orbit"
  unfolding dim2_d_config_orbit_def ri_config_orbit_def dim2_d_chart_env_eq dim2_d_sc_eq dim2_d_chart_refresh_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_config_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_config_class where
  "dim2_d_config_class G H T c P = {(d,Q). dim2_d_config_orbit G H T c P d Q}"
lemma dim2_d_config_class_eq: "dim2_d_config_class = ri_config_class"
  unfolding dim2_d_config_class_def ri_config_class_def dim2_d_config_orbit_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_config_carrier. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_config_carrier where
  "dim2_d_config_carrier G H T = {X. \<exists>c P. dim2_d_config_rep G H T c P \<and> X = dim2_d_config_class G H T c P}"
lemma dim2_d_config_carrier_eq: "dim2_d_config_carrier = ri_config_carrier"
  unfolding dim2_d_config_carrier_def ri_config_carrier_def dim2_d_config_class_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_sem_demand_ok. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_demand_ok :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> bool" where
  "dim2_d_sem_demand_ok G H T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and> dom d \<noteq> {} \<and>
    (\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)))"
lemma dim2_d_sem_demand_ok_eq: "dim2_d_sem_demand_ok = ri_sem_demand_ok"
  unfolding dim2_d_sem_demand_ok_def ri_sem_demand_ok_def
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_realize_demand. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_realize_demand :: "ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_demand" where
  "dim2_d_realize_demand c d z = map_option (ri_realize_ref c) (d z)"
lemma dim2_d_realize_demand_eq: "dim2_d_realize_demand = ri_realize_demand"
  unfolding dim2_d_realize_demand_def ri_realize_demand_def
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_ref_dimension. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_ref_dimension where
  "dim2_d_ref_dimension G H u = (case ri_ref_kind G H u of Some (RIValueKind D) \<Rightarrow> Some D | _ \<Rightarrow> None)"
lemma dim2_d_ref_dimension_eq: "dim2_d_ref_dimension = ri_ref_dimension"
  unfolding dim2_d_ref_dimension_def ri_ref_dimension_def
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_sem_demand_target. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_demand_target :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_free_grade ri_vctx" where
  "dim2_d_sem_demand_target G H T d z = (case d z of None \<Rightarrow> T z | Some u \<Rightarrow> dim2_d_ref_dimension G H u)"
lemma dim2_d_sem_demand_target_eq: "dim2_d_sem_demand_target = ri_sem_demand_target"
  unfolding dim2_d_sem_demand_target_def ri_sem_demand_target_def dim2_d_ref_dimension_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Demand_Orbit.thy, declaration ri_sem_demand_class_step. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_demand_class_step where
  "dim2_d_sem_demand_class_step k G H T X d Y \<longleftrightarrow>
    dim2_d_sem_demand_ok G H T d \<and>
    (\<exists>c P Q. dim2_d_config_rep G H T c P \<and> X = dim2_d_config_class G H T c P \<and>
      dim2_d_lts k (dim2_d_chart_env G H c) T P (RIADemand (dim2_d_realize_demand c d)) Q \<and>
      Y = dim2_d_config_class G H (dim2_d_sem_demand_target G H T d) c Q)"
lemma dim2_d_sem_demand_class_step_eq: "dim2_d_sem_demand_class_step = ri_sem_demand_class_step"
  unfolding dim2_d_sem_demand_class_step_def ri_sem_demand_class_step_def dim2_d_sem_demand_ok_eq dim2_d_sem_demand_target_eq dim2_d_chart_env_eq dim2_d_config_class_eq dim2_d_realize_demand_eq dim2_d_lts_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Handle_Restriction.thy, declaration ri_public_extension. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_public_extension :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_public_extension G H T J X Y \<longleftrightarrow>
    dim2_d_ctx_extends G J \<and> finite (dom J) \<and>
    (\<exists>c P. dim2_d_config_rep G H T c P \<and> dim2_d_chart_ok J H c \<and>
      X = dim2_d_config_class G H T c P \<and> Y = dim2_d_config_class J H T c P)"
lemma dim2_d_public_extension_eq: "dim2_d_public_extension = ri_public_extension"
  unfolding dim2_d_public_extension_def ri_public_extension_def dim2_d_config_class_eq dim2_d_ctx_extends_eq dim2_d_config_rep_eq dim2_d_chart_ok_eq
  by (rule refl)

text \<open>Legacy source: RI_Handle_Restriction.thy, declaration ri_bout_class_step. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_bout_class_step :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow>
    'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_bout_class_step k G H T X u K h Y \<longleftrightarrow>
    u \<in> dim2_d_refs G H \<and> h \<notin> dom H \<and>
    (\<exists>c P m Q. dim2_d_config_rep G H T c P \<and> X = dim2_d_config_class G H T c P \<and>
      dim2_d_lts k (dim2_d_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = dim2_d_config_class G (H(h := Some K)) T (c(h := m)) Q)"
lemma dim2_d_bout_class_step_eq: "dim2_d_bout_class_step = ri_bout_class_step"
  unfolding dim2_d_bout_class_step_def ri_bout_class_step_def dim2_d_refs_eq dim2_d_chart_env_eq dim2_d_config_class_eq dim2_d_lts_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_World_Demand_Action.thy, declaration ri_world_iso. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_world_iso :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> bool" where
  "dim2_d_world_iso G H J L f g \<longleftrightarrow>
    bij_betw f (dom G) (dom J) \<and> bij_betw g (dom H) (dom L) \<and>
    (\<forall>a\<in>dom G. J (f a) = G a) \<and> (\<forall>h\<in>dom H. L (g h) = H h)"
lemma dim2_d_world_iso_eq: "dim2_d_world_iso = ri_world_iso"
  unfolding dim2_d_world_iso_def ri_world_iso_def
  by (rule refl)

text \<open>Legacy source: RI_World_Demand_Action.thy, declaration ri_iso_realizes. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_iso_realizes :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    ri_chart \<Rightarrow> ri_chart \<Rightarrow> perm \<Rightarrow> bool" where
  "dim2_d_iso_realizes G H f g c d p \<longleftrightarrow> dim2_d_name_only_perm p \<and>
    (\<forall>u\<in>dim2_d_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u))"
lemma dim2_d_iso_realizes_eq: "dim2_d_iso_realizes = ri_iso_realizes"
  unfolding dim2_d_iso_realizes_def ri_iso_realizes_def dim2_d_name_only_perm_eq dim2_d_refs_eq
  by (rule refl)

text \<open>Legacy source: RI_World_Demand_Action.thy, declaration ri_world_action. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_world_action :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_world_action G H T J L f g X Y \<longleftrightarrow> dim2_d_world_iso G H J L f g \<and>
    (\<exists>c P d p. dim2_d_config_rep G H T c P \<and> dim2_d_chart_ok J L d \<and> dim2_d_iso_realizes G H f g c d p \<and>
      X = dim2_d_config_class G H T c P \<and> Y = dim2_d_config_class J L T d (p \<bullet> P))"
lemma dim2_d_world_action_eq: "dim2_d_world_action = ri_world_action"
  unfolding dim2_d_world_action_def ri_world_action_def dim2_d_iso_realizes_eq dim2_d_world_iso_eq dim2_d_config_class_eq dim2_d_config_rep_eq dim2_d_chart_ok_eq
  by (rule refl)

text \<open>Legacy source: RI_Residual_Coordinates.thy, declaration ri_nb_ok. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_nb_ok :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> bool" where
  "dim2_d_nb_ok G H T RISNTau = True"
| "dim2_d_nb_ok G H T (RISNVOut u v) = (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> dim2_d_value_adm T v D)"
| "dim2_d_nb_ok G H T (RISNNOut u w) = (ri_ref_kind G H u = Some RINameKind \<and> w \<in> dim2_d_refs G H)"
| "dim2_d_nb_ok G H T (RISNDemand delta) = dim2_d_sem_demand_ok G H T delta"
lemma dim2_d_nb_ok_point: "dim2_d_nb_ok G H T l = ri_nb_ok G H T l"
  by (induction G H T l rule: dim2_d_nb_ok.induct)
     (simp_all only: dim2_d_nb_ok.simps ri_nb_ok.simps dim2_d_sem_demand_ok_eq dim2_d_refs_eq dim2_d_value_adm_eq)
lemma dim2_d_nb_ok_eq: "dim2_d_nb_ok = ri_nb_ok"
  by (intro ext, rule dim2_d_nb_ok_point)

text \<open>Legacy source: RI_Residual_Coordinates.thy, declaration ri_nb_realize. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_nb_realize :: "ri_chart \<Rightarrow> ri_sem_nb \<Rightarrow> 'b dim2_free_grade ri_action" where
  "dim2_d_nb_realize c RISNTau = RITau"
| "dim2_d_nb_realize c (RISNVOut u v) = RIAVOut (ri_realize_ref c u) v"
| "dim2_d_nb_realize c (RISNNOut u w) = RIANOut (ri_realize_ref c u) (ri_realize_ref c w)"
| "dim2_d_nb_realize c (RISNDemand delta) = RIADemand (dim2_d_realize_demand c delta)"
lemma dim2_d_nb_realize_point: "dim2_d_nb_realize c l = ri_nb_realize c l"
  by (induction c l rule: dim2_d_nb_realize.induct)
     (simp_all only: dim2_d_nb_realize.simps ri_nb_realize.simps dim2_d_realize_demand_eq)
lemma dim2_d_nb_realize_eq: "dim2_d_nb_realize = ri_nb_realize"
  by (intro ext, rule dim2_d_nb_realize_point)

text \<open>Legacy source: RI_Residual_Coordinates.thy, declaration ri_nb_target. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_nb_target :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> 'b dim2_free_grade ri_vctx" where
  "dim2_d_nb_target G H T (RISNDemand delta) = dim2_d_sem_demand_target G H T delta"
| "dim2_d_nb_target G H T _ = T"
lemma dim2_d_nb_target_point: "dim2_d_nb_target G H T l = ri_nb_target G H T l"
  by (induction G H T l rule: dim2_d_nb_target.induct)
     (simp_all only: dim2_d_nb_target.simps ri_nb_target.simps dim2_d_sem_demand_target_eq)
lemma dim2_d_nb_target_eq: "dim2_d_nb_target = ri_nb_target"
  by (rule ext, rule ext, rule ext, rule ext,
      rule dim2_d_nb_target_point)

text \<open>Legacy source: RI_Residual_Coordinates.thy, declaration ri_nb_class_step. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nb_class_step :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    (ri_chart \<times> 'b dim2_free_grade ri_proc) set \<Rightarrow> ri_sem_nb \<Rightarrow> (ri_chart \<times> 'b dim2_free_grade ri_proc) set \<Rightarrow> bool" where
  "dim2_d_nb_class_step k G H T X l Y \<longleftrightarrow> dim2_d_nb_ok G H T l \<and>
    (\<exists>c P Q. dim2_d_config_rep G H T c P \<and> X = dim2_d_config_class G H T c P \<and>
      dim2_d_lts k (dim2_d_chart_env G H c) T P (dim2_d_nb_realize c l) Q \<and>
      Y = dim2_d_config_class G H (dim2_d_nb_target G H T l) c Q)"
lemma dim2_d_nb_class_step_eq: "dim2_d_nb_class_step = ri_nb_class_step"
  unfolding dim2_d_nb_class_step_def ri_nb_class_step_def dim2_d_nb_ok_eq dim2_d_chart_env_eq dim2_d_config_class_eq dim2_d_nb_realize_eq dim2_d_nb_target_eq dim2_d_lts_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Residual_Coordinates.thy, declaration ri_single_move. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_single_move :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "dim2_d_single_move a b x = (if x = a then b else x)"
lemma dim2_d_single_move_eq: "dim2_d_single_move = ri_single_move"
  unfolding dim2_d_single_move_def ri_single_move_def
  by (rule refl)

text \<open>Legacy source: RI_Name_Residual.thy, declaration ri_name_res_alpha. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_name_res_alpha :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow>
    ri_name \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> ri_name \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_name_res_alpha G H T K a X b Y \<longleftrightarrow>
    a \<notin> dom G \<and> b \<notin> dom G \<and> dim2_d_world_action (G(a := Some K)) H T (G(b := Some K)) H (dim2_d_single_move a b) id X Y"
lemma dim2_d_name_res_alpha_eq: "dim2_d_name_res_alpha = ri_name_res_alpha"
  unfolding dim2_d_name_res_alpha_def ri_name_res_alpha_def dim2_d_world_action_eq dim2_d_single_move_eq
  by (rule refl)

text \<open>Legacy source: RI_Name_Residual.thy, declaration ri_name_res_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_name_res_class :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_name \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_name_res_class_type" where
  "dim2_d_name_res_class G H T K a X = {(b,Y). dim2_d_name_res_alpha G H T K a X b Y}"
lemma dim2_d_name_res_class_eq: "dim2_d_name_res_class = ri_name_res_class"
  unfolding dim2_d_name_res_class_def ri_name_res_class_def dim2_d_name_res_alpha_eq
  by (rule refl)

text \<open>Legacy source: RI_Name_Residual.thy, declaration ri_name_res_carrier. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_name_res_carrier :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_name_res_class_type set" where
  "dim2_d_name_res_carrier G H T K = {C. \<exists>a X. a \<notin> dom G \<and> X \<in> dim2_d_config_carrier (G(a := Some K)) H T \<and> C = dim2_d_name_res_class G H T K a X}"
lemma dim2_d_name_res_carrier_eq: "dim2_d_name_res_carrier = ri_name_res_carrier"
  unfolding dim2_d_name_res_carrier_def ri_name_res_carrier_def dim2_d_name_res_class_eq dim2_d_config_carrier_eq
  by (rule refl)

text \<open>Legacy source: RI_Name_Residual.thy, declaration ri_name_res_open. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_name_res_open :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_name_res_class_type \<Rightarrow> ri_name \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_name_res_open G H T K C b Y \<longleftrightarrow> (b,Y) \<in> C"
lemma dim2_d_name_res_open_eq: "dim2_d_name_res_open = ri_name_res_open"
  unfolding dim2_d_name_res_open_def ri_name_res_open_def
  by (rule refl)

text \<open>Legacy source: RI_Handle_Residual.thy, declaration ri_handle_res_alpha. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_handle_res_alpha :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_handle_res_alpha G H T K a X b Y \<longleftrightarrow>
    a \<notin> dom H \<and> b \<notin> dom H \<and> dim2_d_world_action G (H(a := Some K)) T G (H(b := Some K)) id (dim2_d_single_move a b) X Y"
lemma dim2_d_handle_res_alpha_eq: "dim2_d_handle_res_alpha = ri_handle_res_alpha"
  unfolding dim2_d_handle_res_alpha_def ri_handle_res_alpha_def dim2_d_world_action_eq dim2_d_single_move_eq
  by (rule refl)

text \<open>Legacy source: RI_Handle_Residual.thy, declaration ri_handle_res_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_handle_res_class :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_handle_res_class_type" where
  "dim2_d_handle_res_class G H T K a X = {(b,Y). dim2_d_handle_res_alpha G H T K a X b Y}"
lemma dim2_d_handle_res_class_eq: "dim2_d_handle_res_class = ri_handle_res_class"
  unfolding dim2_d_handle_res_class_def ri_handle_res_class_def dim2_d_handle_res_alpha_eq
  by (rule refl)

text \<open>Legacy source: RI_Handle_Residual.thy, declaration ri_handle_res_open. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_handle_res_open :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_handle_res_class_type \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_handle_res_open G H T K C b Y \<longleftrightarrow> (b,Y) \<in> C"
lemma dim2_d_handle_res_open_eq: "dim2_d_handle_res_open = ri_handle_res_open"
  unfolding dim2_d_handle_res_open_def ri_handle_res_open_def
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_bout_res_step. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_bout_res_step :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_handle_res_class_type \<Rightarrow> bool" where
  "dim2_d_bout_res_step k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. dim2_d_bout_class_step k G H T X u K a Y \<and> C = dim2_d_handle_res_class G H T K a Y)"
lemma dim2_d_bout_res_step_eq: "dim2_d_bout_res_step = ri_bout_res_step"
  unfolding dim2_d_bout_res_step_def ri_bout_res_step_def dim2_d_handle_res_class_eq dim2_d_bout_class_step_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_nin_res_step. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nin_res_step :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_name_res_class_type \<Rightarrow> bool" where
  "dim2_d_nin_res_step k G H T X u K C \<longleftrightarrow> u \<in> dim2_d_refs G H \<and>
    (\<exists>c P m Q. dim2_d_config_rep G H T c P \<and> X = dim2_d_config_class G H T c P \<and>
      dim2_d_lts k (dim2_d_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
      C = dim2_d_name_res_class G H T K m (dim2_d_config_class (G(m := Some K)) H T c Q))"
lemma dim2_d_nin_res_step_eq: "dim2_d_nin_res_step = ri_nin_res_step"
  unfolding dim2_d_nin_res_step_def ri_nin_res_step_def dim2_d_name_res_class_eq dim2_d_refs_eq dim2_d_chart_env_eq dim2_d_config_class_eq dim2_d_lts_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_demand_joint_move. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_joint_move :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> perm \<Rightarrow> bool" where
  "dim2_d_demand_joint_move G H T c d b e p \<longleftrightarrow>
    p \<bullet> dim2_d_chart_env G H c = dim2_d_chart_env G H b \<and>
    (\<forall>x\<in>dom T. p \<bullet> x = x) \<and>
    (\<forall>u\<in>dim2_d_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u) \<and>
    (\<forall>z. e (p \<bullet> z) = d z)"
lemma dim2_d_demand_joint_move_eq: "dim2_d_demand_joint_move = ri_demand_joint_move"
  unfolding dim2_d_demand_joint_move_def ri_demand_joint_move_def dim2_d_refs_eq dim2_d_chart_env_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_dres_rep. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_dres_rep :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_dres_rep G H T d c P \<longleftrightarrow> dim2_d_sem_demand_ok G H T d \<and>
    dim2_d_config_rep G H (dim2_d_sem_demand_target G H T d) c P"
lemma dim2_d_dres_rep_eq: "dim2_d_dres_rep = ri_dres_rep"
  unfolding dim2_d_dres_rep_def ri_dres_rep_def dim2_d_sem_demand_ok_eq dim2_d_sem_demand_target_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_dres_orbit. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_dres_orbit :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_dres_orbit G H T d c P e b Q \<longleftrightarrow>
    dim2_d_dres_rep G H T d c P \<and> dim2_d_dres_rep G H T e b Q \<and>
    (\<exists>p. dim2_d_demand_joint_move G H T c d b e p \<and>
      dim2_d_sc (dim2_d_chart_env G H b) (dim2_d_sem_demand_target G H T e) (p \<bullet> P) Q)"
lemma dim2_d_dres_orbit_eq: "dim2_d_dres_orbit = ri_dres_orbit"
  unfolding dim2_d_dres_orbit_def ri_dres_orbit_def dim2_d_sem_demand_target_eq dim2_d_chart_env_eq dim2_d_sc_eq dim2_d_demand_joint_move_eq dim2_d_dres_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_demand_res_alpha. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_res_alpha :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_demand_res_alpha G H T d X e Y \<longleftrightarrow>
    (\<exists>c P b Q. dim2_d_dres_orbit G H T d c P e b Q \<and>
      X = dim2_d_config_class G H (dim2_d_sem_demand_target G H T d) c P \<and>
      Y = dim2_d_config_class G H (dim2_d_sem_demand_target G H T e) b Q)"
lemma dim2_d_demand_res_alpha_eq: "dim2_d_demand_res_alpha = ri_demand_res_alpha"
  unfolding dim2_d_demand_res_alpha_def ri_demand_res_alpha_def dim2_d_sem_demand_target_eq dim2_d_dres_orbit_eq dim2_d_config_class_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Alpha_Discharge.thy, declaration ri_demand_res_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_res_class :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_demand_res_class_type" where
  "dim2_d_demand_res_class G H T d X = {(e,Y). dim2_d_demand_res_alpha G H T d X e Y}"
lemma dim2_d_demand_res_class_eq: "dim2_d_demand_res_class = ri_demand_res_class"
  unfolding dim2_d_demand_res_class_def ri_demand_res_class_def dim2_d_demand_res_alpha_eq
  by (rule refl)

text \<open>Legacy source: RI_Config_Graph_Lifting.thy, declaration ri_sem_supply_ok. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_supply_ok :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> bool" where
  "dim2_d_sem_supply_ok G H T d v \<longleftrightarrow>
    (\<forall>z u. d z = Some u \<longrightarrow>
      (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> dim2_d_value_adm T (v z) D))"
lemma dim2_d_sem_supply_ok_eq: "dim2_d_sem_supply_ok = ri_sem_supply_ok"
  unfolding dim2_d_sem_supply_ok_def ri_sem_supply_ok_def dim2_d_value_adm_eq
  by (rule refl)

text \<open>Legacy source: RI_Config_Graph_Lifting.thy, declaration ri_sem_discharge_raw. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_discharge_raw :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_sem_discharge_raw G H T d v c P R \<longleftrightarrow>
    dim2_d_proc_subst (dim2_d_chart_env G H c) (dim2_d_sem_demand_target G H T d)
      (dim2_d_chart_env G H c) T id (dim2_d_demand_subst (dom d) v) P R"
lemma dim2_d_sem_discharge_raw_eq: "dim2_d_sem_discharge_raw = ri_sem_discharge_raw"
  unfolding dim2_d_sem_discharge_raw_def ri_sem_discharge_raw_def dim2_d_proc_subst_eq dim2_d_sem_demand_target_eq dim2_d_chart_env_eq dim2_d_demand_subst_eq
  by (rule refl)

text \<open>Legacy source: RI_Config_Graph_Lifting.thy, declaration ri_sem_discharge. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_discharge :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_sem_discharge G H T d v X Y \<longleftrightarrow>
    dim2_d_world_wf G H T \<and> dim2_d_sem_supply_ok G H T d v \<and>
    (\<exists>c P R. dim2_d_dres_rep G H T d c P \<and> X = dim2_d_config_class G H (dim2_d_sem_demand_target G H T d) c P \<and>
      dim2_d_sem_discharge_raw G H T d v c P R \<and> Y = dim2_d_config_class G H T c R)"
lemma dim2_d_sem_discharge_eq: "dim2_d_sem_discharge = ri_sem_discharge"
  unfolding dim2_d_sem_discharge_def ri_sem_discharge_def dim2_d_sem_discharge_raw_eq dim2_d_sem_demand_target_eq dim2_d_world_wf_eq dim2_d_sem_supply_ok_eq dim2_d_config_class_eq dim2_d_dres_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Config_Graph_Lifting.thy, declaration ri_config_graph. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_config_graph :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    (ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool) \<Rightarrow>
    'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_config_graph G H T J L U F X Y \<longleftrightarrow>
    (\<exists>c P R. dim2_d_config_rep G H T c P \<and> dim2_d_config_rep J L U c R \<and>
      F c P R \<and> X = dim2_d_config_class G H T c P \<and> Y = dim2_d_config_class J L U c R)"
lemma dim2_d_config_graph_eq: "dim2_d_config_graph = ri_config_graph"
  unfolding dim2_d_config_graph_def ri_config_graph_def dim2_d_config_class_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Public_Discharge_Alpha.thy, declaration ri_public_discharge_raw. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_public_discharge_raw :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_name \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_public_discharge_raw G H T n K b c P R \<longleftrightarrow>
    dim2_d_proc_subst ((dim2_d_chart_env G H c)(n := Some K)) T (dim2_d_chart_env G H c) T (id(n := b)) RI_X P R"
lemma dim2_d_public_discharge_raw_eq: "dim2_d_public_discharge_raw = ri_public_discharge_raw"
  unfolding dim2_d_public_discharge_raw_def ri_public_discharge_raw_def dim2_d_proc_subst_eq dim2_d_chart_env_eq
  by (rule refl)

text \<open>Legacy source: RI_Public_Discharge_Alpha.thy, declaration ri_value_discharge_raw. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_value_discharge_raw :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_vvar \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> ri_value_expression \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_value_discharge_raw G H T x D v c P R \<longleftrightarrow>
    dim2_d_proc_subst (dim2_d_chart_env G H c) (T(x := Some D)) (dim2_d_chart_env G H c) T id (RI_X(x := v)) P R"
lemma dim2_d_value_discharge_raw_eq: "dim2_d_value_discharge_raw = ri_value_discharge_raw"
  unfolding dim2_d_value_discharge_raw_def ri_value_discharge_raw_def dim2_d_proc_subst_eq dim2_d_chart_env_eq
  by (rule refl)

text \<open>Legacy source: RI_Public_Discharge_Alpha.thy, declaration ri_public_discharge. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_public_discharge :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_name \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_public_discharge G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> G b = Some K \<and> dim2_d_config_graph (G(n := Some K)) H T G H T (dim2_d_public_discharge_raw G H T n K b) X Y"
lemma dim2_d_public_discharge_eq: "dim2_d_public_discharge = ri_public_discharge"
  unfolding dim2_d_public_discharge_def ri_public_discharge_def dim2_d_public_discharge_raw_eq dim2_d_config_graph_eq
  by (rule refl)

text \<open>Legacy source: RI_Public_Discharge_Alpha.thy, declaration ri_value_discharge. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_value_discharge :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    ri_vvar \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_value_discharge G H T x D v X Y \<longleftrightarrow>
    x \<notin> dom T \<and> dim2_d_value_adm T v D \<and> dim2_d_config_graph G H (T(x := Some D)) G H T (dim2_d_value_discharge_raw G H T x D v) X Y"
lemma dim2_d_value_discharge_eq: "dim2_d_value_discharge = ri_value_discharge"
  unfolding dim2_d_value_discharge_def ri_value_discharge_def dim2_d_value_discharge_raw_eq dim2_d_value_adm_eq dim2_d_config_graph_eq
  by (rule refl)

text \<open>Legacy source: RI_Promotion_NB.thy, declaration ri_handle_seal_raw. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_handle_seal_raw :: "ri_handle \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_handle_seal_raw h K c P R \<longleftrightarrow> R = RIPNew (c h) K P"
lemma dim2_d_handle_seal_raw_eq: "dim2_d_handle_seal_raw = ri_handle_seal_raw"
  unfolding dim2_d_handle_seal_raw_def ri_handle_seal_raw_def
  by (rule refl)

text \<open>Legacy source: RI_Promotion_NB.thy, declaration ri_handle_seal. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_handle_seal :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_handle \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_handle_seal G H T h K X Y \<longleftrightarrow> h \<notin> dom H \<and>
    dim2_d_config_graph G (H(h := Some K)) T G H T (dim2_d_handle_seal_raw h K) X Y"
lemma dim2_d_handle_seal_eq: "dim2_d_handle_seal = ri_handle_seal"
  unfolding dim2_d_handle_seal_def ri_handle_seal_def dim2_d_config_graph_eq dim2_d_handle_seal_raw_eq
  by (rule refl)

text \<open>Legacy source: RI_Promotion_NB.thy, declaration ri_promotion. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_promotion :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_promotion G H T n h K X Y \<longleftrightarrow>
    n \<notin> dom G \<and> h \<notin> dom H \<and>
    (\<exists>c P. c h = n \<and> dim2_d_config_rep (G(n := Some K)) H T c P \<and>
      X = dim2_d_config_class (G(n := Some K)) H T c P \<and>
      Y = dim2_d_config_class G (H(h := Some K)) T c P)"
lemma dim2_d_promotion_eq: "dim2_d_promotion = ri_promotion"
  unfolding dim2_d_promotion_def ri_promotion_def dim2_d_config_class_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Weak_BOut.thy, declaration ri_sem_tau. Shared syntax; free-vector coordinates.\<close>
abbreviation dim2_d_sem_tau where
  "dim2_d_sem_tau k G H T \<equiv> (\<lambda>X Y. dim2_d_nb_class_step k G H T X RISNTau Y)"

text \<open>Legacy source: RI_Semantic_Weak_BOut.thy, declaration ri_sem_tau_star. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_tau_star :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_sem_tau_star k G H T X Y \<longleftrightarrow> X \<in> dim2_d_config_carrier G H T \<and> rtranclp (dim2_d_sem_tau k G H T) X Y"
lemma dim2_d_sem_tau_star_eq: "dim2_d_sem_tau_star = ri_sem_tau_star"
  unfolding dim2_d_sem_tau_star_def ri_sem_tau_star_def dim2_d_config_carrier_eq dim2_d_nb_class_step_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Weak_BOut.thy, declaration ri_sem_weak_out. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_sem_weak_out :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> ri_sem_nb \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_sem_weak_out k G H T X l Y \<longleftrightarrow> ri_sem_output_label l \<and>
    (\<exists>A B. dim2_d_sem_tau_star k G H T X A \<and> dim2_d_nb_class_step k G H T A l B \<and> dim2_d_sem_tau_star k G H T B Y)"
lemma dim2_d_sem_weak_out_eq: "dim2_d_sem_weak_out = ri_sem_weak_out"
  unfolding dim2_d_sem_weak_out_def ri_sem_weak_out_def dim2_d_sem_tau_star_eq dim2_d_nb_class_step_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Weak_BOut.thy, declaration ri_weak_bout_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_weak_bout_at :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_weak_bout_at k G H T X u K a Y \<longleftrightarrow>
    (\<exists>A B. dim2_d_sem_tau_star k G H T X A \<and> dim2_d_bout_class_step k G H T A u K a B \<and>
      dim2_d_sem_tau_star k G (H(a := Some K)) T B Y)"
lemma dim2_d_weak_bout_at_eq: "dim2_d_weak_bout_at = ri_weak_bout_at"
  unfolding dim2_d_weak_bout_at_def ri_weak_bout_at_def dim2_d_bout_class_step_eq dim2_d_sem_tau_star_eq
  by (rule refl)

text \<open>Legacy source: RI_Semantic_Weak_BOut.thy, declaration ri_weak_bout_res. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_weak_bout_res :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    'b dim2_free_grade ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_handle_res_class_type \<Rightarrow> bool" where
  "dim2_d_weak_bout_res k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. dim2_d_weak_bout_at k G H T X u K a Y \<and> C = dim2_d_handle_res_class G H T K a Y)"
lemma dim2_d_weak_bout_res_eq: "dim2_d_weak_bout_res = ri_weak_bout_res"
  unfolding dim2_d_weak_bout_res_def ri_weak_bout_res_def dim2_d_handle_res_class_eq dim2_d_weak_bout_at_eq
  by (rule refl)

text \<open>Legacy source: RI_Fresh_Name_Substitution.thy, declaration ri_known_receive_raw. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_known_receive_raw :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_reference \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_known_receive_raw G H T n K u c P R \<longleftrightarrow>
    dim2_d_proc_subst ((dim2_d_chart_env G H c)(n := Some K)) T (dim2_d_chart_env G H c) T (id(n := ri_realize_ref c u)) RI_X P R"
lemma dim2_d_known_receive_raw_eq: "dim2_d_known_receive_raw = ri_known_receive_raw"
  unfolding dim2_d_known_receive_raw_def ri_known_receive_raw_def dim2_d_proc_subst_eq dim2_d_chart_env_eq
  by (rule refl)

text \<open>Legacy source: RI_Fresh_Name_Substitution.thy, declaration ri_known_receive. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_known_receive :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_known_receive G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> ri_ref_kind G H b = Some K \<and> dim2_d_config_graph (G(n := Some K)) H T G H T (dim2_d_known_receive_raw G H T n K b) X Y"
lemma dim2_d_known_receive_eq: "dim2_d_known_receive = ri_known_receive"
  unfolding dim2_d_known_receive_def ri_known_receive_def dim2_d_known_receive_raw_eq dim2_d_config_graph_eq
  by (rule refl)

text \<open>Legacy source: RI_Fresh_Name_Substitution.thy, declaration ri_name_close_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_name_close_at :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_name_close_at G H T n K X Y \<longleftrightarrow> n \<notin> dom G \<and>
    (\<exists>c P. dim2_d_config_rep (G(n := Some K)) H T c P \<and>
      X = dim2_d_config_class (G(n := Some K)) H T c P \<and> Y = dim2_d_config_class G H T c (RIPNew n K P))"
lemma dim2_d_name_close_at_eq: "dim2_d_name_close_at = ri_name_close_at"
  unfolding dim2_d_name_close_at_def ri_name_close_at_def dim2_d_config_class_eq dim2_d_config_rep_eq
  by (rule refl)

text \<open>Legacy source: RI_Fresh_Name_Substitution.thy, declaration ri_fresh_receive. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_fresh_receive :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_name_res_class_type \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_fresh_receive G H T K C Y \<longleftrightarrow>
    C \<in> dim2_d_name_res_carrier G H T K \<and>
    (\<exists>a X. dim2_d_name_res_open G H T K C a X \<and> dim2_d_name_close_at G H T a K X Y)"
lemma dim2_d_fresh_receive_eq: "dim2_d_fresh_receive = ri_fresh_receive"
  unfolding dim2_d_fresh_receive_def ri_fresh_receive_def dim2_d_name_res_open_eq dim2_d_name_res_carrier_eq dim2_d_name_close_at_eq
  by (rule refl)

text \<open>Legacy source: RI_Fresh_Name_Substitution.thy, declaration ri_known_receive_res. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_known_receive_res :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  'b dim2_free_grade ri_kind \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_name_res_class_type \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_known_receive_res G H T K u C Y \<longleftrightarrow>
    C \<in> dim2_d_name_res_carrier G H T K \<and>
    (\<exists>a X. dim2_d_name_res_open G H T K C a X \<and> dim2_d_known_receive G H T a K u X Y)"
lemma dim2_d_known_receive_res_eq: "dim2_d_known_receive_res = ri_known_receive_res"
  unfolding dim2_d_known_receive_res_def ri_known_receive_res_def dim2_d_name_res_open_eq dim2_d_known_receive_eq dim2_d_name_res_carrier_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Challenge.thy, declaration ri_known_challenge_raw. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_known_challenge_raw :: "ri_reference \<Rightarrow> ri_reference \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_known_challenge_raw u v c P R \<longleftrightarrow> R = RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P"
lemma dim2_d_known_challenge_raw_eq: "dim2_d_known_challenge_raw = ri_known_challenge_raw"
  unfolding dim2_d_known_challenge_raw_def ri_known_challenge_raw_def
  by (rule refl)

text \<open>Legacy source: RI_Demand_Challenge.thy, declaration ri_known_challenge. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_known_challenge :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_known_challenge G H T u v K X Y \<longleftrightarrow> ri_ref_kind G H u = Some RINameKind \<and>
    ri_ref_kind G H v = Some K \<and> dim2_d_config_graph G H T G H T (dim2_d_known_challenge_raw u v) X Y"
lemma dim2_d_known_challenge_eq: "dim2_d_known_challenge = ri_known_challenge"
  unfolding dim2_d_known_challenge_def ri_known_challenge_def dim2_d_known_challenge_raw_eq dim2_d_config_graph_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Challenge.thy, declaration ri_fresh_challenge. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_fresh_challenge :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_name \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_fresh_challenge G H T u d K X Y \<longleftrightarrow>
    d \<notin> dom G \<and> ri_ref_kind G H u = Some RINameKind \<and>
    (\<exists>A B. dim2_d_public_extension G H T (G(d := Some K)) X A \<and>
      dim2_d_known_challenge (G(d := Some K)) H T u (RIPublic d) K A B \<and> dim2_d_name_close_at G H T d K B Y)"
lemma dim2_d_fresh_challenge_eq: "dim2_d_fresh_challenge = ri_fresh_challenge"
  unfolding dim2_d_fresh_challenge_def ri_fresh_challenge_def dim2_d_public_extension_eq dim2_d_known_challenge_eq dim2_d_name_close_at_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Challenge.thy, declaration ri_demand_challenge. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_challenge :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
  ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_demand_challenge G H T d v X Y \<longleftrightarrow>
    dim2_d_sem_demand_ok G H T d \<and> dim2_d_sem_supply_ok G H T d v \<and>
    (\<exists>c P zs. dim2_d_config_rep G H T c P \<and> X = dim2_d_config_class G H T c P \<and>
      distinct zs \<and> set zs = dom d \<and>
      Y = dim2_d_config_class G H T c (RIPPar (dim2_d_demand_providers (dim2_d_realize_demand c d) v zs) P))"
lemma dim2_d_demand_challenge_eq: "dim2_d_demand_challenge = ri_demand_challenge"
  unfolding dim2_d_demand_challenge_def ri_demand_challenge_def dim2_d_sem_demand_ok_eq dim2_d_sem_supply_ok_eq dim2_d_config_class_eq dim2_d_realize_demand_eq dim2_d_demand_providers_eq dim2_d_config_rep_eq
  by (rule refl)

end
