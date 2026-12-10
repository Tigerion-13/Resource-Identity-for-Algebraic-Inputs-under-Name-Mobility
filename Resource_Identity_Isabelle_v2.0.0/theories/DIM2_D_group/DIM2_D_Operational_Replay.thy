theory DIM2_D_Operational_Replay
  imports DIM2_D_Static_Replay RI_Demand_Completion
begin

text \<open>Legacy source: RI_Typed_Aggregation.thy, declaration ri_payload_resources. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_payload_resources where
  "dim2_d_payload_resources G T k e u \<longleftrightarrow>
    (\<forall>r\<in>ri_resources k e. \<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and>
       dim2_d_value_adm T (u r) E)"
lemma dim2_d_payload_resources_eq: "dim2_d_payload_resources = ri_payload_resources"
  unfolding dim2_d_payload_resources_def ri_payload_resources_def dim2_d_value_adm_eq
  by (rule refl)

text \<open>Legacy source: RI_Structural_Congruence.thy, declaration ri_sc. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_sc :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  SCRef: "dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_sc G T P P"
| SCSym: "dim2_d_sc G T P Q \<Longrightarrow> dim2_d_sc G T Q P"
| SCTrans: "dim2_d_sc G T P Q \<Longrightarrow> dim2_d_sc G T Q R \<Longrightarrow> dim2_d_sc G T P R"
| SCParUnit: "dim2_d_proc_wf G T (RIPPar P RIPZero) \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow>
    dim2_d_sc G T (RIPPar P RIPZero) P"
| SCParComm: "dim2_d_proc_wf G T (RIPPar P Q) \<Longrightarrow> dim2_d_proc_wf G T (RIPPar Q P) \<Longrightarrow>
    dim2_d_sc G T (RIPPar P Q) (RIPPar Q P)"
| SCParAssoc: "dim2_d_proc_wf G T (RIPPar (RIPPar P Q) R) \<Longrightarrow>
    dim2_d_proc_wf G T (RIPPar P (RIPPar Q R)) \<Longrightarrow>
    dim2_d_sc G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
| SCNewUnit: "n \<notin> dom G \<Longrightarrow> dim2_d_proc_wf G T (RIPNew n K RIPZero) \<Longrightarrow>
    dim2_d_proc_wf G T RIPZero \<Longrightarrow> dim2_d_sc G T (RIPNew n K RIPZero) RIPZero"
| SCNewComm: "a \<notin> dom G \<Longrightarrow> b \<notin> dom G \<Longrightarrow> a \<noteq> b \<Longrightarrow>
    dim2_d_proc_wf G T (RIPNew a K (RIPNew b L P)) \<Longrightarrow>
    dim2_d_proc_wf G T (RIPNew b L (RIPNew a K P)) \<Longrightarrow>
    dim2_d_sc G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
| SCExtr: "a \<notin> dom G \<Longrightarrow> a \<notin> dim2_d_proc_names P \<Longrightarrow>
    dim2_d_proc_wf G T (RIPNew a K (RIPPar P Q)) \<Longrightarrow>
    dim2_d_proc_wf G T (RIPPar P (RIPNew a K Q)) \<Longrightarrow>
    dim2_d_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
| SCAlgOut: "G a = Some (RIValueKind D) \<Longrightarrow> dim2_d_value_eq T D v w \<Longrightarrow>
    dim2_d_proc_wf G T (RIPVOut a v) \<Longrightarrow> dim2_d_proc_wf G T (RIPVOut a w) \<Longrightarrow>
    dim2_d_sc G T (RIPVOut a v) (RIPVOut a w)"
| SCAlgNGuard: "dim2_d_ncond_eq G c d \<Longrightarrow>
    dim2_d_proc_wf G T (RIPNGuard c P) \<Longrightarrow> dim2_d_proc_wf G T (RIPNGuard d P) \<Longrightarrow>
    dim2_d_sc G T (RIPNGuard c P) (RIPNGuard d P)"
| SCAlgVGuard: "dim2_d_vcond_eq T c d \<Longrightarrow>
    dim2_d_proc_wf G T (RIPVGuard c P) \<Longrightarrow> dim2_d_proc_wf G T (RIPVGuard d P) \<Longrightarrow>
    dim2_d_sc G T (RIPVGuard c P) (RIPVGuard d P)"
| SCPar: "dim2_d_sc G T P P' \<Longrightarrow> dim2_d_sc G T Q Q' \<Longrightarrow>
    dim2_d_sc G T (RIPPar P Q) (RIPPar P' Q')"
| SCRep: "dim2_d_sc G T P Q \<Longrightarrow> dim2_d_sc G T (RIPRep P) (RIPRep Q)"
| SCNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    dim2_d_sc (G(a := Some K)) T P Q \<Longrightarrow> dim2_d_sc G T (RIPNew a K P) (RIPNew a K Q)"
| SCNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> dim2_d_sc (G(n := Some K)) T P Q \<Longrightarrow>
    dim2_d_sc G T (RIPNIn a n K P) (RIPNIn a n K Q)"
| SCVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> dim2_d_sc G (T(x := Some D)) P Q \<Longrightarrow>
    dim2_d_sc G T (RIPVIn e x P) (RIPVIn e x Q)"
| SCNGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_ncond_wf G c \<Longrightarrow>
    dim2_d_sc G T P Q \<Longrightarrow> dim2_d_sc G T (RIPNGuard c P) (RIPNGuard c Q)"
| SCVGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_vcond_wf T c \<Longrightarrow>
    dim2_d_sc G T P Q \<Longrightarrow> dim2_d_sc G T (RIPVGuard c P) (RIPVGuard c Q)"
lemma dim2_d_sc_eq: "dim2_d_sc = ri_sc"
  apply (intro ext iffI)
   apply (erule dim2_d_sc.induct[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq])
  apply (rule ri_sc.SCRef; assumption)
  apply (rule ri_sc.SCSym; assumption)
  apply (rule ri_sc.SCTrans; assumption)
  apply (rule ri_sc.SCParUnit; assumption)
  apply (rule ri_sc.SCParComm; assumption)
  apply (rule ri_sc.SCParAssoc; assumption)
  apply (rule ri_sc.SCNewUnit; assumption)
  apply (rule ri_sc.SCNewComm; assumption)
  apply (rule ri_sc.SCExtr; assumption)
  apply (rule ri_sc.SCAlgOut; assumption)
  apply (rule ri_sc.SCAlgNGuard; assumption)
  apply (rule ri_sc.SCAlgVGuard; assumption)
  apply (rule ri_sc.SCPar; assumption)
  apply (rule ri_sc.SCRep; assumption)
  apply (rule ri_sc.SCNew; assumption)
  apply (rule ri_sc.SCNIn; assumption)
  apply (rule ri_sc.SCVIn; assumption)
  apply (rule ri_sc.SCNGuard; assumption)
  apply (rule ri_sc.SCVGuard; assumption)
  apply (erule ri_sc.induct)
  apply (rule dim2_d_sc.SCRef[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCSym[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCTrans[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCParUnit[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCParComm[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCParAssoc[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCNewUnit[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCNewComm[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCExtr[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCAlgOut[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCAlgNGuard[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCAlgVGuard[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCPar[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCRep[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCNew[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCNIn[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCVIn[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCNGuard[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_sc.SCVGuard[unfolded dim2_d_proc_wf_eq dim2_d_ncond_eq_eq dim2_d_value_eq_eq dim2_d_vcond_eq_eq dim2_d_vcond_wf_eq dim2_d_proc_names_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  done

text \<open>Legacy source: RI_Primitive_Reduction.thy, declaration ri_provider_enum. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_provider_enum :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_role set list \<Rightarrow> bool" where
  "dim2_d_provider_enum k e rs \<longleftrightarrow> distinct rs \<and> set rs = ri_resources k e"
lemma dim2_d_provider_enum_eq: "dim2_d_provider_enum = ri_provider_enum"
  unfolding dim2_d_provider_enum_def ri_provider_enum_def
  by (rule refl)

text \<open>Legacy source: RI_Primitive_Reduction.thy, declaration ri_prim. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_prim :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  NCom: "G a = Some RINameKind \<Longrightarrow> G m = Some K \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_d_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<Longrightarrow>
    dim2_d_prim k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
| Spawn: "dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_prim k G T (RIPRep P) (RIPPar P (RIPRep P))"
| NGTrue: "dim2_d_ncond_wf G c \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_nverdict G c = RITrue \<Longrightarrow>
    dim2_d_prim k G T (RIPNGuard c P) P"
| NGFalse: "dim2_d_ncond_wf G c \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_nverdict G c = RIFalse \<Longrightarrow>
    dim2_d_prim k G T (RIPNGuard c P) RIPZero"
| VGTrue: "dim2_d_vcond_wf T c \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_vverdict T c = RITrue \<Longrightarrow>
    dim2_d_prim k G T (RIPVGuard c P) P"
| VGFalse: "dim2_d_vcond_wf T c \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_vverdict T c = RIFalse \<Longrightarrow>
    dim2_d_prim k G T (RIPVGuard c P) RIPZero"
| VSync: "dim2_d_provider_enum k e rs \<Longrightarrow> dim2_d_payload_resources G T k e u \<Longrightarrow>
    dim2_d_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    dim2_d_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<Longrightarrow>
    dim2_d_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q"
lemma dim2_d_prim_eq: "dim2_d_prim = ri_prim"
  apply (intro ext iffI)
   apply (erule dim2_d_prim.induct[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq])
  apply (rule ri_prim.NCom; assumption)
  apply (rule ri_prim.Spawn; assumption)
  apply (rule ri_prim.NGTrue; assumption)
  apply (rule ri_prim.NGFalse; assumption)
  apply (rule ri_prim.VGTrue; assumption)
  apply (rule ri_prim.VGFalse; assumption)
  apply (rule ri_prim.VSync; assumption)
  apply (erule ri_prim.induct)
  apply (rule dim2_d_prim.NCom[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_prim.Spawn[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_prim.NGTrue[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_prim.NGFalse[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_prim.VGTrue[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_prim.VGFalse[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_prim.VSync[unfolded dim2_d_proc_subst_eq dim2_d_payload_resources_eq dim2_d_proc_wf_eq dim2_d_nverdict_eq dim2_d_vcond_wf_eq dim2_d_vverdict_eq dim2_d_ncond_wf_eq dim2_d_provider_enum_eq dim2_d_input_dim_eq]; assumption)
  done

text \<open>Legacy source: RI_Reduction.thy, declaration ri_red. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_red :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  Prim: "dim2_d_prim k G T P Q \<Longrightarrow> dim2_d_red k G T P Q"
| ActLeft: "dim2_d_red k G T P Q \<Longrightarrow> dim2_d_proc_wf G T R \<Longrightarrow>
    dim2_d_red k G T (RIPPar P R) (RIPPar Q R)"
| ActRight: "dim2_d_proc_wf G T R \<Longrightarrow> dim2_d_red k G T P Q \<Longrightarrow>
    dim2_d_red k G T (RIPPar R P) (RIPPar R Q)"
| ActNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    dim2_d_red k (G(a := Some K)) T P Q \<Longrightarrow>
    dim2_d_red k G T (RIPNew a K P) (RIPNew a K Q)"
| RedCong: "dim2_d_sc G T P P' \<Longrightarrow> dim2_d_red k G T P' Q' \<Longrightarrow> dim2_d_sc G T Q' Q \<Longrightarrow>
    dim2_d_red k G T P Q"
lemma dim2_d_red_eq: "dim2_d_red = ri_red"
  apply (intro ext iffI)
   apply (erule dim2_d_red.induct[unfolded dim2_d_proc_wf_eq dim2_d_sc_eq dim2_d_prim_eq])
  apply (rule ri_red.Prim; assumption)
  apply (rule ri_red.ActLeft; assumption)
  apply (rule ri_red.ActRight; assumption)
  apply (rule ri_red.ActNew; assumption)
  apply (rule ri_red.RedCong; assumption)
  apply (erule ri_red.induct)
  apply (rule dim2_d_red.Prim[unfolded dim2_d_proc_wf_eq dim2_d_sc_eq dim2_d_prim_eq]; assumption)
  apply (rule dim2_d_red.ActLeft[unfolded dim2_d_proc_wf_eq dim2_d_sc_eq dim2_d_prim_eq]; assumption)
  apply (rule dim2_d_red.ActRight[unfolded dim2_d_proc_wf_eq dim2_d_sc_eq dim2_d_prim_eq]; assumption)
  apply (rule dim2_d_red.ActNew[unfolded dim2_d_proc_wf_eq dim2_d_sc_eq dim2_d_prim_eq]; assumption)
  apply (rule dim2_d_red.RedCong[unfolded dim2_d_proc_wf_eq dim2_d_sc_eq dim2_d_prim_eq]; assumption)
  done

text \<open>Legacy source: RI_Reduction.thy, declaration ri_red_star. Shared syntax; free-vector coordinates.\<close>
abbreviation dim2_d_red_star where
  "dim2_d_red_star k G T \<equiv> rtranclp (dim2_d_red k G T)"

text \<open>Legacy source: RI_Reduction_Exposure.thy, declaration ri_act_wf. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_act_wf :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ('b dim2_free_grade ri_proc, 'b dim2_free_grade ri_kind) ri_act_frame list \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> bool" where
  AHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_act_wf G T [] G T"
| ALeft: "dim2_d_act_wf G T A H U \<Longrightarrow> dim2_d_proc_wf G T R \<Longrightarrow> dim2_d_act_wf G T (RIAParL R # A) H U"
| ARight: "dim2_d_proc_wf G T R \<Longrightarrow> dim2_d_act_wf G T A H U \<Longrightarrow> dim2_d_act_wf G T (RIAParR R # A) H U"
| ANew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_d_act_wf (G(n := Some K)) T A H U \<Longrightarrow> dim2_d_act_wf G T (RIANew n K # A) H U"
lemma dim2_d_act_wf_eq: "dim2_d_act_wf = ri_act_wf"
  apply (intro ext iffI)
   apply (erule dim2_d_act_wf.induct[unfolded dim2_d_proc_wf_eq])
  apply (rule ri_act_wf.AHole; assumption)
  apply (rule ri_act_wf.ALeft; assumption)
  apply (rule ri_act_wf.ARight; assumption)
  apply (rule ri_act_wf.ANew; assumption)
  apply (erule ri_act_wf.induct)
  apply (rule dim2_d_act_wf.AHole[unfolded dim2_d_proc_wf_eq]; assumption)
  apply (rule dim2_d_act_wf.ALeft[unfolded dim2_d_proc_wf_eq]; assumption)
  apply (rule dim2_d_act_wf.ARight[unfolded dim2_d_proc_wf_eq]; assumption)
  apply (rule dim2_d_act_wf.ANew[unfolded dim2_d_proc_wf_eq]; assumption)
  done

text \<open>Legacy source: RI_Weak_Contextual_Equivalence.thy, declaration ri_ctx_wf. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_ctx_wf :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ('b dim2_free_grade ri_proc, 'b dim2_free_grade ri_kind) ri_ctx_frame list \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> bool" where
  CHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_ctx_wf G T [] G T"
| CLeft: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_ctx_wf G T C H U \<Longrightarrow> dim2_d_proc_wf G T R \<Longrightarrow> dim2_d_ctx_wf G T (RICLeft R # C) H U"
| CRight: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_proc_wf G T R \<Longrightarrow> dim2_d_ctx_wf G T C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICRight R # C) H U"
| CRep: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_ctx_wf G T C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICRep # C) H U"
| CNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> dim2_d_ctx_wf (G(n := Some K)) T C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICNew n K # C) H U"
| CNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> dim2_d_ctx_wf (G(n := Some K)) T C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICNIn a n K # C) H U"
| CVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> dim2_d_ctx_wf G (T(x := Some D)) C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICVIn e x # C) H U"
| CNG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_ncond_wf G c \<Longrightarrow> dim2_d_ctx_wf G T C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICNG c # C) H U"
| CVG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_vcond_wf T c \<Longrightarrow> dim2_d_ctx_wf G T C H U \<Longrightarrow> dim2_d_ctx_wf G T (RICVG c # C) H U"
lemma dim2_d_ctx_wf_eq: "dim2_d_ctx_wf = ri_ctx_wf"
  apply (intro ext iffI)
   apply (erule dim2_d_ctx_wf.induct[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq])
  apply (rule ri_ctx_wf.CHole; assumption)
  apply (rule ri_ctx_wf.CLeft; assumption)
  apply (rule ri_ctx_wf.CRight; assumption)
  apply (rule ri_ctx_wf.CRep; assumption)
  apply (rule ri_ctx_wf.CNew; assumption)
  apply (rule ri_ctx_wf.CNIn; assumption)
  apply (rule ri_ctx_wf.CVIn; assumption)
  apply (rule ri_ctx_wf.CNG; assumption)
  apply (rule ri_ctx_wf.CVG; assumption)
  apply (erule ri_ctx_wf.induct)
  apply (rule dim2_d_ctx_wf.CHole[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CLeft[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CRight[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CRep[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CNew[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CNIn[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CVIn[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CNG[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_ctx_wf.CVG[unfolded dim2_d_proc_wf_eq dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_input_dim_eq]; assumption)
  done

text \<open>Legacy source: RI_Weak_Contextual_Equivalence.thy, declaration ri_output_on. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_output_on :: "ri_name \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_output_on a L \<longleftrightarrow> (\<exists>m. L = RIPNOut a m) \<or> (\<exists>v. L = RIPVOut a v)"
lemma dim2_d_output_on_eq: "dim2_d_output_on = ri_output_on"
  unfolding dim2_d_output_on_def ri_output_on_def
  by (rule refl)

text \<open>Legacy source: RI_Weak_Contextual_Equivalence.thy, declaration ri_barb. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_barb :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> ri_name \<Rightarrow> bool" where
  "dim2_d_barb G T P a \<longleftrightarrow> a \<in> dom G \<and>
    (\<exists>A H U L. dim2_d_act_wf G T A H U \<and> dim2_d_proc_wf H U L \<and> dim2_d_output_on a L \<and>
       dim2_d_sc G T P (ri_act_plug A L) \<and> a \<in> dim2_d_proc_names (ri_act_plug A L))"
lemma dim2_d_barb_eq: "dim2_d_barb = ri_barb"
  unfolding dim2_d_barb_def ri_barb_def dim2_d_proc_wf_eq dim2_d_output_on_eq dim2_d_sc_eq dim2_d_act_wf_eq dim2_d_proc_names_eq
  by (rule refl)

text \<open>Legacy source: RI_Weak_Contextual_Equivalence.thy, declaration ri_weak_barb. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_weak_barb where
  "dim2_d_weak_barb k G T P a \<longleftrightarrow> (\<exists>Q. dim2_d_red_star k G T P Q \<and> dim2_d_barb G T Q a)"
lemma dim2_d_weak_barb_eq: "dim2_d_weak_barb = ri_weak_barb"
  unfolding dim2_d_weak_barb_def ri_weak_barb_def dim2_d_red_eq dim2_d_barb_eq
  by (rule refl)

text \<open>Legacy source: RI_Weak_Contextual_Equivalence.thy, declaration ri_weak_family. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_weak_family :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'b dim2_free_grade ri_relation_family \<Rightarrow> bool" where
  "dim2_d_weak_family k ext_flag R \<longleftrightarrow>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> dim2_d_proc_wf G T P \<and> dim2_d_proc_wf G T Q) \<and>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P) \<and>
    (\<forall>G T P Q P'. R G T P Q \<longrightarrow> dim2_d_red k G T P P' \<longrightarrow>
        (\<exists>Q'. dim2_d_red_star k G T Q Q' \<and> R G T P' Q')) \<and>
    (\<forall>G T P Q a. R G T P Q \<longrightarrow> dim2_d_barb G T P a \<longrightarrow> dim2_d_weak_barb k G T Q a) \<and>
    (\<forall>G T H U C P Q. R H U P Q \<longrightarrow> dim2_d_ctx_wf G T C H U \<longrightarrow>
        R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)) \<and>
    (ext_flag \<longrightarrow> (\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow> dim2_d_ctx_extends G H \<longrightarrow> R H T P Q))"
lemma dim2_d_weak_family_eq: "dim2_d_weak_family = ri_weak_family"
  unfolding dim2_d_weak_family_def ri_weak_family_def dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_barb_eq dim2_d_ctx_wf_eq dim2_d_ctx_extends_eq dim2_d_weak_barb_eq
  by (rule refl)

text \<open>Legacy source: RI_Weak_Contextual_Equivalence.thy, declaration ri_weak_equiv. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_weak_equiv :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'b dim2_free_grade ri_relation_family" where
  "dim2_d_weak_equiv k ext_flag G T P Q \<longleftrightarrow> (\<exists>R. dim2_d_weak_family k ext_flag R \<and> R G T P Q)"
lemma dim2_d_weak_equiv_eq: "dim2_d_weak_equiv = ri_weak_equiv"
  unfolding dim2_d_weak_equiv_def ri_weak_equiv_def dim2_d_weak_family_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_subjects. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_subjects :: "ri_demand \<Rightarrow> ri_name set" where
  "dim2_d_demand_subjects d = {a. \<exists>z. d z = Some a}"
lemma dim2_d_demand_subjects_eq: "dim2_d_demand_subjects = ri_demand_subjects"
  unfolding dim2_d_demand_subjects_def ri_demand_subjects_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_restrict. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_restrict :: "ri_demand \<Rightarrow> ri_vvar set \<Rightarrow> ri_demand" where
  "dim2_d_demand_restrict d J = (\<lambda>z. if z \<in> J then d z else None)"
lemma dim2_d_demand_restrict_eq: "dim2_d_demand_restrict = ri_demand_restrict"
  unfolding dim2_d_demand_restrict_def ri_demand_restrict_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_value_dim_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_value_dim_at :: "'b dim2_free_grade ri_nctx \<Rightarrow> ri_name \<Rightarrow> 'b dim2_free_grade ri_dim option" where
  "dim2_d_value_dim_at G a = (case G a of Some (RIValueKind D) \<Rightarrow> Some D | _ \<Rightarrow> None)"
lemma dim2_d_value_dim_at_eq: "dim2_d_value_dim_at = ri_value_dim_at"
  unfolding dim2_d_value_dim_at_def ri_value_dim_at_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_ok. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_ok :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_demand \<Rightarrow> bool" where
  "dim2_d_demand_ok G T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and>
    (\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. G a = Some (RIValueKind D)))"
lemma dim2_d_demand_ok_eq: "dim2_d_demand_ok = ri_demand_ok"
  unfolding dim2_d_demand_ok_def ri_demand_ok_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_target. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_target :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> ri_demand \<Rightarrow> 'b dim2_free_grade ri_vctx" where
  "dim2_d_demand_target G T d = (\<lambda>z. case d z of None \<Rightarrow> T z | Some a \<Rightarrow> dim2_d_value_dim_at G a)"
lemma dim2_d_demand_target_eq: "dim2_d_demand_target = ri_demand_target"
  unfolding dim2_d_demand_target_def ri_demand_target_def dim2_d_value_dim_at_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_assignment. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_assignment where
  "dim2_d_demand_assignment G T d u \<longleftrightarrow>
    (\<forall>z a. d z = Some a \<longrightarrow>
      (\<exists>D. G a = Some (RIValueKind D) \<and> dim2_d_value_adm T (u z) D))"
lemma dim2_d_demand_assignment_eq: "dim2_d_demand_assignment = ri_demand_assignment"
  unfolding dim2_d_demand_assignment_def ri_demand_assignment_def dim2_d_value_adm_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_subst. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_subst :: "ri_vvar set \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "dim2_d_demand_subst J u = (\<lambda>z. if z \<in> J then u z else RI_X z)"
lemma dim2_d_demand_subst_eq: "dim2_d_demand_subst = ri_demand_subst"
  unfolding dim2_d_demand_subst_def ri_demand_subst_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_canonical_demand. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_canonical_demand :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> (ri_role set \<Rightarrow> ri_vvar) \<Rightarrow> ri_demand" where
  "dim2_d_canonical_demand k e z = (\<lambda>x. if x \<in> z ` ri_resources k e
    then Some (ri_rho e (inv_into (ri_resources k e) z x)) else None)"
lemma dim2_d_canonical_demand_eq: "dim2_d_canonical_demand = ri_canonical_demand"
  unfolding dim2_d_canonical_demand_def ri_canonical_demand_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_demand_providers. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_providers :: "ri_demand \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar list \<Rightarrow> 'b dim2_free_grade ri_proc" where
  "dim2_d_demand_providers d u zs = ri_test_list (\<lambda>z. RIPVOut (the (d z)) (u z)) zs"
lemma dim2_d_demand_providers_eq: "dim2_d_demand_providers = ri_demand_providers"
  unfolding dim2_d_demand_providers_def ri_demand_providers_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_action_names. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_action_names :: "'b dim2_free_grade ri_action \<Rightarrow> ri_name set" where
  "dim2_d_action_names RITau = {}"
| "dim2_d_action_names (RIANIn a n K) = {a,n}"
| "dim2_d_action_names (RIADemand d) = dim2_d_demand_subjects d"
| "dim2_d_action_names (RIAVOut a v) = {a}"
| "dim2_d_action_names (RIANOut a b) = {a,b}"
| "dim2_d_action_names (RIABOut a b K) = {a,b}"
lemma dim2_d_action_names_point: "dim2_d_action_names l = ri_action_names l"
  by (induction l rule: dim2_d_action_names.induct)
     (simp_all only: dim2_d_action_names.simps ri_action_names.simps dim2_d_demand_subjects_eq)
lemma dim2_d_action_names_eq: "dim2_d_action_names = ri_action_names"
  by (intro ext, rule dim2_d_action_names_point)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_action_vctx. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_action_vctx :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_free_grade ri_vctx" where
  "dim2_d_action_vctx G T (RIADemand d) = dim2_d_demand_target G T d"
| "dim2_d_action_vctx G T _ = T"
lemma dim2_d_action_vctx_point: "dim2_d_action_vctx G T l = ri_action_vctx G T l"
  by (induction G T l rule: dim2_d_action_vctx.induct)
     (simp_all only: dim2_d_action_vctx.simps ri_action_vctx.simps dim2_d_demand_target_eq)
lemma dim2_d_action_vctx_eq: "dim2_d_action_vctx = ri_action_vctx"
  by (rule ext, rule ext, rule ext,
      rule dim2_d_action_vctx_point)

text \<open>Legacy source: RI_Process_Actions.thy, declaration ri_action_wf. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_action_wf :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> bool" where
  "dim2_d_action_wf G T RITau = True"
| "dim2_d_action_wf G T (RIANIn a n K) = (G a = Some RINameKind \<and> n \<notin> dom G)"
| "dim2_d_action_wf G T (RIADemand d) = (dim2_d_demand_ok G T d \<and> dom d \<noteq> {})"
| "dim2_d_action_wf G T (RIAVOut a v) = (\<exists>D. G a = Some (RIValueKind D) \<and> dim2_d_value_adm T v D)"
| "dim2_d_action_wf G T (RIANOut a b) = (G a = Some RINameKind \<and> b \<in> dom G)"
| "dim2_d_action_wf G T (RIABOut a b K) = (G a = Some RINameKind \<and> b \<notin> dom G)"
lemma dim2_d_action_wf_point: "dim2_d_action_wf G T l = ri_action_wf G T l"
  by (induction G T l rule: dim2_d_action_wf.induct)
     (simp_all only: dim2_d_action_wf.simps ri_action_wf.simps dim2_d_demand_ok_eq dim2_d_value_adm_eq)
lemma dim2_d_action_wf_eq: "dim2_d_action_wf = ri_action_wf"
  by (intro ext, rule dim2_d_action_wf_point)

text \<open>Legacy source: RI_Process_LTS.thy, declaration ri_lts_ok. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_lts_ok where
  "dim2_d_lts_ok G T P l Q \<longleftrightarrow>
    dim2_d_proc_wf G T P \<and> dim2_d_action_wf G T l \<and>
    dim2_d_proc_wf (ri_action_nctx G l) (dim2_d_action_vctx G T l) Q"
lemma dim2_d_lts_ok_eq: "dim2_d_lts_ok = ri_lts_ok"
  unfolding dim2_d_lts_ok_def ri_lts_ok_def dim2_d_proc_wf_eq dim2_d_action_wf_eq dim2_d_action_vctx_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_LTS.thy, declaration ri_lts. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_lts :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  LNIn: "G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_d_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<Longrightarrow>
    dim2_d_lts k G T (RIPNIn a n K P) (RIANIn a n K) P"
| LVIn: "dim2_d_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    inj_on z (ri_resources k e) \<Longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<Longrightarrow>
    dim2_d_proc_subst G (T(x := Some D)) G (dim2_d_demand_target G T (dim2_d_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<Longrightarrow>
    dim2_d_lts_ok G T (RIPVIn e x P) (RIADemand (dim2_d_canonical_demand k e z)) Q \<Longrightarrow>
    dim2_d_lts k G T (RIPVIn e x P) (RIADemand (dim2_d_canonical_demand k e z)) Q"
| LVOut: "G a = Some (RIValueKind D) \<Longrightarrow> dim2_d_value_adm T v D \<Longrightarrow>
    dim2_d_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<Longrightarrow>
    dim2_d_lts k G T (RIPVOut a v) (RIAVOut a v) RIPZero"
| LNOut: "G a = Some RINameKind \<Longrightarrow> G b = Some K \<Longrightarrow>
    dim2_d_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<Longrightarrow>
    dim2_d_lts k G T (RIPNOut a b) (RIANOut a b) RIPZero"
| LPar: "dim2_d_lts k G T P l P' \<Longrightarrow> dim2_d_proc_wf G T Q \<Longrightarrow>
    ri_action_bn l \<inter> dim2_d_proc_names Q = {} \<Longrightarrow>
    ri_action_bv l \<inter> dim2_d_proc_vars Q = {} \<Longrightarrow>
    dim2_d_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<Longrightarrow>
    dim2_d_lts k G T (RIPPar P Q) l (RIPPar P' Q)"
| LRes: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_d_lts k (G(n := Some K)) T P l P' \<Longrightarrow> n \<notin> dim2_d_action_names l \<Longrightarrow>
    dim2_d_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<Longrightarrow>
    dim2_d_lts k G T (RIPNew n K P) l (RIPNew n K P')"
| LOpen: "n \<notin> dom G \<Longrightarrow> a \<noteq> n \<Longrightarrow>
    dim2_d_lts k (G(n := Some K)) T P (RIANOut a n) P' \<Longrightarrow>
    dim2_d_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<Longrightarrow>
    dim2_d_lts k G T (RIPNew n K P) (RIABOut a n K) P'"
| LCong: "dim2_d_sc G T P P0 \<Longrightarrow> dim2_d_lts k G T P0 l P1 \<Longrightarrow>
    dim2_d_sc (ri_action_nctx G l) (dim2_d_action_vctx G T l) P1 Q \<Longrightarrow>
    dim2_d_lts_ok G T P l Q \<Longrightarrow> dim2_d_lts k G T P l Q"
| LTau: "dim2_d_red k G T P Q \<Longrightarrow> dim2_d_lts_ok G T P RITau Q \<Longrightarrow> dim2_d_lts k G T P RITau Q"
| LVFill: "dim2_d_lts k G T P (RIADemand d) P' \<Longrightarrow>
    distinct js \<Longrightarrow> set js \<noteq> {} \<Longrightarrow> set js \<subset> dom d \<Longrightarrow>
    dim2_d_demand_assignment G T (dim2_d_demand_restrict d (set js)) u \<Longrightarrow>
    dim2_d_sc G T Q (RIPPar (dim2_d_demand_providers (dim2_d_demand_restrict d (set js)) u js) Q') \<Longrightarrow>
    dim2_d_proc_subst G (dim2_d_demand_target G T d) G
      (dim2_d_demand_target G T (dim2_d_demand_restrict d (dom d - set js))) id (dim2_d_demand_subst (set js) u) P' R \<Longrightarrow>
    dim2_d_lts_ok G T (RIPPar P Q) (RIADemand (dim2_d_demand_restrict d (dom d - set js))) (RIPPar R Q') \<Longrightarrow>
    dim2_d_lts k G T (RIPPar P Q) (RIADemand (dim2_d_demand_restrict d (dom d - set js))) (RIPPar R Q')"
lemma dim2_d_lts_eq: "dim2_d_lts = ri_lts"
  apply (intro ext iffI)
   apply (erule dim2_d_lts.induct[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq])
  apply (rule ri_lts.LNIn; assumption)
  apply (rule ri_lts.LVIn; assumption)
  apply (rule ri_lts.LVOut; assumption)
  apply (rule ri_lts.LNOut; assumption)
  apply (rule ri_lts.LPar; assumption)
  apply (rule ri_lts.LRes; assumption)
  apply (rule ri_lts.LOpen; assumption)
  apply (rule ri_lts.LCong; assumption)
  apply (rule ri_lts.LTau; assumption)
  apply (rule ri_lts.LVFill; assumption)
  apply (erule ri_lts.induct)
  apply (rule dim2_d_lts.LNIn[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LVIn[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LVOut[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LNOut[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LPar[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LRes[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LOpen[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LCong[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LTau[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_lts.LVFill[unfolded dim2_d_proc_subst_eq dim2_d_action_names_eq dim2_d_proc_wf_eq dim2_d_red_eq dim2_d_demand_restrict_eq dim2_d_sc_eq dim2_d_proc_vars_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq dim2_d_action_vctx_eq dim2_d_proc_names_eq dim2_d_value_adm_eq dim2_d_canonical_demand_eq dim2_d_lts_ok_eq dim2_d_input_dim_eq]; assumption)
  done

text \<open>Legacy source: RI_Process_Residual_Alpha.thy, declaration ri_demand_move. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_move :: "perm \<Rightarrow> ri_demand \<Rightarrow> ri_demand" where
  "dim2_d_demand_move p d = (\<lambda>z. map_option (\<lambda>a. p \<bullet> a) (d ((-p) \<bullet> z)))"
lemma dim2_d_demand_move_eq: "dim2_d_demand_move = ri_demand_move"
  unfolding dim2_d_demand_move_def ri_demand_move_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Residual_Alpha.thy, declaration ri_action_move. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_action_move :: "perm \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_free_grade ri_action" where
  "dim2_d_action_move p RITau = RITau"
| "dim2_d_action_move p (RIANIn a n K) = RIANIn (p \<bullet> a) (p \<bullet> n) K"
| "dim2_d_action_move p (RIADemand d) = RIADemand (dim2_d_demand_move p d)"
| "dim2_d_action_move p (RIAVOut a v) = RIAVOut (p \<bullet> a) (p \<bullet> v)"
| "dim2_d_action_move p (RIANOut a b) = RIANOut (p \<bullet> a) (p \<bullet> b)"
| "dim2_d_action_move p (RIABOut a b K) = RIABOut (p \<bullet> a) (p \<bullet> b) K"
lemma dim2_d_action_move_point: "dim2_d_action_move p l = ri_action_move p l"
  by (induction p l rule: dim2_d_action_move.induct)
     (simp_all only: dim2_d_action_move.simps ri_action_move.simps dim2_d_demand_move_eq)
lemma dim2_d_action_move_eq: "dim2_d_action_move = ri_action_move"
  by (intro ext, rule dim2_d_action_move_point)

text \<open>Legacy source: RI_Process_Residual_Alpha.thy, declaration ri_base_fixes. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_base_fixes :: "perm \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> bool" where
  "dim2_d_base_fixes p G T \<longleftrightarrow> (\<forall>a\<in>dom G. p \<bullet> a = a) \<and> (\<forall>x\<in>dom T. p \<bullet> x = x)"
lemma dim2_d_base_fixes_eq: "dim2_d_base_fixes = ri_base_fixes"
  unfolding dim2_d_base_fixes_def ri_base_fixes_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Residual_Alpha.thy, declaration ri_residual_alpha. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_residual_alpha :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_residual_alpha G T l Q m R \<longleftrightarrow> (\<exists>p. dim2_d_base_fixes p G T \<and> m = dim2_d_action_move p l \<and> R = p \<bullet> Q)"
lemma dim2_d_residual_alpha_eq: "dim2_d_residual_alpha = ri_residual_alpha"
  unfolding dim2_d_residual_alpha_def ri_residual_alpha_def dim2_d_base_fixes_eq dim2_d_action_move_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_Residual_Alpha.thy, declaration ri_residual_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_residual_class where
  "dim2_d_residual_class G T l Q = {(m,R). dim2_d_residual_alpha G T l Q m R}"
lemma dim2_d_residual_class_eq: "dim2_d_residual_class = ri_residual_class"
  unfolding dim2_d_residual_class_def ri_residual_class_def dim2_d_residual_alpha_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_Residual_Alpha.thy, declaration ri_lts_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_lts_class where
  "dim2_d_lts_class k G T P C \<longleftrightarrow> (\<exists>l Q. dim2_d_lts k G T P l Q \<and> C = dim2_d_residual_class G T l Q)"
lemma dim2_d_lts_class_eq: "dim2_d_lts_class = ri_lts_class"
  unfolding dim2_d_lts_class_def ri_lts_class_def dim2_d_residual_class_eq dim2_d_lts_eq
  by (rule refl)

text \<open>Legacy source: RI_Demand_Completion.thy, declaration ri_demand_completion. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_demand_completion :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> ri_demand \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  "dim2_d_demand_completion k G T P d Q \<longleftrightarrow>
    (\<forall>u zs. dim2_d_demand_assignment G T d u \<longrightarrow> distinct zs \<longrightarrow> set zs = dom d \<longrightarrow>
      (\<exists>R. dim2_d_proc_subst G (dim2_d_demand_target G T d) G T id (dim2_d_demand_subst (dom d) u) Q R \<and>
      dim2_d_red k G T (RIPPar (dim2_d_demand_providers d u zs) P) R))"
lemma dim2_d_demand_completion_eq: "dim2_d_demand_completion = ri_demand_completion"
  unfolding dim2_d_demand_completion_def ri_demand_completion_def dim2_d_proc_subst_eq dim2_d_red_eq dim2_d_demand_subst_eq dim2_d_demand_target_eq dim2_d_demand_providers_eq dim2_d_demand_assignment_eq
  by (rule refl)

end
