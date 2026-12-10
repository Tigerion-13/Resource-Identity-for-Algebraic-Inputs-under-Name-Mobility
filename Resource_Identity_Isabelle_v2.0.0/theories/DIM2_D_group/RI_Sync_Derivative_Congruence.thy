theory RI_Sync_Derivative_Congruence
  imports RI_Value_Substitution_Congruence
    RI_Fixed_Sync_Transport
begin

text \<open>The fixed synchronization uses exactly the original provider
process. The two receive graphs produce structurally congruent derivatives,
not merely equal scalar evaluations.\<close>

lemma ri_fixed_vsync_derivative_cong:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
    and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and fr: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "\<exists>w Q'.
    ri_provider_enum k f (map h rs) \<and> ri_payload_resources G T k f w \<and>
    (\<forall>r\<in>ri_resources k e. w (h r) = u r) \<and>
    ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc) \<and>
    ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k f w) \<and>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) P Q' \<and>
    ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x P)) Q' \<and>
    ri_sc G T Q Q'"
proof -
  note transport = ri_fixed_vsync_transport[where G=G and T=T and h=h and k=k and e=e and f=f
      and D=D and rs=rs and u=u and x=x and P=P and Q=Q]
  from transport[OF bij inc poly de df en pay fr recv] obtain w Q' where
    en': "ri_provider_enum k f (map h rs)" and pay': "ri_payload_resources G T k f w"
    and val: "\<forall>r\<in>ri_resources k e. w (h r) = u r"
    and same: "ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc)"
    and eq: "ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k f w)"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) P Q'"
    and prim: "ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x P)) Q'"
    by (elim exE conjE)
  have sc: "ri_sc G T Q Q'"
    by (rule ri_value_receive_cong[where G=G and T=T and x=x and D=D and P=P
        and v="ri_aggregate k e u" and w="ri_aggregate k f w"],
        rule recv, rule r, rule eq)
  show ?thesis
    by (rule exI[where x=w], rule exI[where x=Q'], rule conjI, rule en',
        rule conjI, rule pay', rule conjI, rule val, rule conjI, rule same,
        rule conjI, rule eq, rule conjI, rule r, rule conjI, rule prim, rule sc)
qed

text \<open>Lift the matched fixed primitive through the same actual active
context, with an arbitrary original post-SC. The matching step can reach
literally the same final alpha class via RedCong. This is not a general
replacement simulation: no pre-SC transport or changing marked siblings
is claimed here.\<close>
lemma ri_fixed_vsync_act_same_target:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx" and T U :: "'d ri_vctx"
  assumes ctx: "ri_act_wf G T A H U"
    and bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
    and de: "ri_input_dim H e D" and df: "ri_input_dim H f D"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources H U k e u"
    and fr: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e u)) P Q"
    and post: "ri_sc G T (ri_act_plug A Q) Z"
  shows "ri_red k G T (ri_act_plug A (RIPPar (ri_provider_list e u rs) (RIPVIn f x P))) Z"
proof -
  note tr = ri_fixed_vsync_derivative_cong[where G=H and T=U and h=h and k=k and e=e and f=f
    and D=D and rs=rs and u=u and x=x and P=P and Q=Q]
  from tr[OF bij inc poly de df en pay fr recv] obtain w Q' where
    pay': "ri_payload_resources H U k f w"
    and prim: "ri_prim k H U (RIPPar (ri_provider_list e u rs) (RIPVIn f x P)) Q'"
    and sc: "ri_sc H U Q Q'" by (elim exE conjE)
  let ?L = "RIPPar (ri_provider_list e u rs) (RIPVIn f x P)"
  have inner: "ri_red k H U ?L Q'" by (rule ri_red.Prim, rule prim)
  have edge: "ri_red k G T (ri_act_plug A ?L) (ri_act_plug A Q')"
    by (rule ri_act_plug_red, rule ctx, rule inner)
  have mid: "ri_sc G T (ri_act_plug A Q') (ri_act_plug A Q)"
    by (rule ri_act_plug_sc, rule ctx, rule ri_sc.SCSym, rule sc)
  have endsc: "ri_sc G T (ri_act_plug A Q') Z"
    by (rule ri_sc.SCTrans, rule mid, rule post)
  have wf: "ri_proc_wf G T (ri_act_plug A ?L)" by (rule ri_red_source, rule edge)
  show ?thesis
    by (rule ri_red.RedCong, rule ri_sc.SCRef, rule wf, rule edge, rule endsc)
qed

end
