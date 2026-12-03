theory RI_Boundary_Provider_Positions
  imports RI_Boundary_SC_Routes
begin

text \<open>Physical provider slots in the actual enumeration of a V-Sync
  redex. The slot index is a list position, not an equality class of
  process terms. A fixed pre-SC certificate can therefore be used to
  transfer a selection of displayed provider slots into the primitive.
  The covering premise is positional consumption, not yet the theorem
  that a selected occurrence has matching semantic payload.\<close>

primrec ri_provider_address :: "nat \<Rightarrow> ri_boundary_path" where
  "ri_provider_address 0 = [RIBLeft]"
| "ri_provider_address (Suc i) = RIBRight # ri_provider_address i"

lemma ri_provider_address_length:
  "length (ri_provider_address i) = Suc i"
  by (induction i) simp_all

lemma ri_provider_address_inj:
  "ri_provider_address i = ri_provider_address j \<Longrightarrow> i = j"
proof -
  assume eq: "ri_provider_address i = ri_provider_address j"
  have len: "length (ri_provider_address i) = length (ri_provider_address j)"
    by (rule arg_cong[OF eq])
  have suc_eq: "Suc i = Suc j"
    by (fact len[unfolded ri_provider_address_length])
  show "i = j" using suc_eq by (simp only: nat.inject)
qed

lemma ri_provider_index_suc:
  "{i::nat. i < Suc n} = insert 0 (Suc ` {i. i < n})"
proof (rule equalityI)
  show "{i. i < Suc n} \<subseteq> insert 0 (Suc ` {i. i < n})"
  proof (rule subsetI)
    fix i assume m: "i \<in> {i. i < Suc n}"
    show "i \<in> insert 0 (Suc ` {i. i < n})"
    proof (cases i)
      case 0
      then show ?thesis by simp
    next
      case (Suc j)
      have j: "j \<in> {i. i < n}" using m unfolding Suc by simp
      have "Suc j \<in> Suc ` {i. i < n}" by (rule imageI, rule j)
      then show ?thesis unfolding Suc by (rule insertI2)
    qed
  qed
next
  show "insert 0 (Suc ` {i. i < n}) \<subseteq> {i. i < Suc n}" by auto
qed

lemma ri_provider_addresses_suc:
  "ri_provider_address ` {i. i < Suc n} =
    {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < n})"
  by (simp add: ri_provider_index_suc ri_path_prefix_def image_image)

lemma ri_prefix_single_nil:
  "ri_path_prefix [a] {[]} = {[a]}"
  by (simp add: ri_path_prefix_def)

lemma ri_provider_list_positions:
  "ri_output_positions (ri_provider_list e v rs :: 'd::fs ri_proc) =
    ri_provider_address ` {i. i < length rs}"
proof (induction rs)
  case Nil
  show ?case by (simp add: ri_provider_list.simps)
next
  case (Cons r rs)
  have rhs: "ri_provider_address ` {i. i < length (r # rs)} =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length rs})"
  proof -
    have len: "length (r # rs) = Suc (length rs)" by simp
    show ?thesis unfolding len by (rule ri_provider_addresses_suc)
  qed
  have lhs: "ri_output_positions (ri_provider_list e v (r # rs) :: 'd ri_proc) =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length rs})"
    by (simp only: ri_provider_list.simps ri_output_positions_par ri_output_positions_out Cons.IH ri_prefix_single_nil)
  show ?case by (rule trans, rule lhs, rule sym, rule rhs)
qed

lemma ri_test_list_output_positions:
  fixes F :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes at: "\<And>i. i \<in> set zs \<Longrightarrow> ri_output_positions (F i) = {[]}"
  shows "ri_output_positions (ri_test_list F zs) = ri_provider_address ` {i. i < length zs}"
  using at
proof (induction zs)
  case Nil
  show ?case by (simp add: ri_test_list.simps)
next
  case (Cons z zs)
  have hd: "ri_output_positions (F z) = {[]}" by (rule Cons.prems, simp)
  have tl: "ri_output_positions (ri_test_list F zs) = ri_provider_address ` {i. i < length zs}"
  proof (rule Cons.IH)
    fix i assume i: "i \<in> set zs"
    show "ri_output_positions (F i) = {[]}" by (rule Cons.prems, simp add: i)
  qed
  have len: "length (z # zs) = Suc (length zs)" by simp
  have rhs: "ri_provider_address ` {i. i < length (z # zs)} =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length zs})"
    unfolding len by (rule ri_provider_addresses_suc)
  have lhs: "ri_output_positions (ri_test_list F (z # zs)) =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length zs})"
    by (simp only: ri_test_list.simps ri_output_positions_par hd tl ri_prefix_single_nil)
  show ?case by (rule trans, rule lhs, rule sym, rule rhs)
qed

lemma ri_demand_provider_positions:
  "ri_output_positions (ri_demand_providers d u zs :: 'd::fs ri_proc) =
    ri_provider_address ` {i. i < length zs}"
proof (unfold ri_demand_providers_def, rule ri_test_list_output_positions)
  fix i assume "i \<in> set zs"
  show "ri_output_positions (RIPVOut (the (d i)) (u i) :: 'd ri_proc) = {[]}"
    by (rule ri_output_positions_out)
qed

fun ri_active_address :: "('p,'k) ri_act_frame list \<Rightarrow> ri_boundary_path" where
  "ri_active_address [] = []"
| "ri_active_address (RIAParL R # C) = RIBLeft # ri_active_address C"
| "ri_active_address (RIAParR R # C) = RIBRight # ri_active_address C"
| "ri_active_address (RIANew n K # C) = RIBBody # ri_active_address C"

lemma ri_active_address_member:
  assumes m: "i \<in> ri_output_positions P"
  shows "ri_active_address C @ i \<in> ri_output_positions (ri_act_plug C P)"
proof (induction C)
  case Nil
  show ?case by (simp add: m)
next
  case (Cons f C)
  show ?case
    by (cases f) (simp_all add: ri_output_positions_par ri_output_positions_new ri_path_prefix_def Cons.IH)
qed

definition ri_boundary_slot where
  "ri_boundary_slot i = RIBLeft # ri_provider_address i"
definition ri_vsync_slot where
  "ri_vsync_slot C i = ri_active_address C @ ri_boundary_slot i"

lemma ri_boundary_slot_inj:
  "inj_on ri_boundary_slot A"
proof (rule inj_onI)
  fix i j assume "i \<in> A" "j \<in> A" and eq: "ri_boundary_slot i = ri_boundary_slot j"
  have e: "ri_provider_address i = ri_provider_address j" using eq unfolding ri_boundary_slot_def by simp
  show "i = j" by (rule ri_provider_address_inj[OF e])
qed
lemma ri_vsync_slot_inj:
  "inj_on (ri_vsync_slot C) A"
proof (rule inj_onI)
  fix i j assume i: "i \<in> A" and j: "j \<in> A" and eq: "ri_vsync_slot C i = ri_vsync_slot C j"
  have e: "ri_boundary_slot i = ri_boundary_slot j" using eq unfolding ri_vsync_slot_def by simp
  show "i = j" by (rule inj_onD[OF ri_boundary_slot_inj e i j])
qed

lemma ri_external_slot_member:
  fixes P :: "'d::fs ri_proc"
  assumes i: "i < length zs"
  shows "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_demand_providers d u zs) P)"
proof -
  have mem: "i \<in> {i. i < length zs}" using i by simp
  have m: "ri_provider_address i \<in> ri_output_positions (ri_demand_providers d u zs :: 'd ri_proc)"
    unfolding ri_demand_provider_positions by (rule imageI, rule mem)
  have im: "[RIBLeft] @ ri_provider_address i \<in>
      ri_path_prefix [RIBLeft] (ri_output_positions (ri_demand_providers d u zs :: 'd ri_proc))"
    unfolding ri_path_prefix_def by (rule imageI, rule m)
  show ?thesis unfolding ri_output_positions_par ri_boundary_slot_def using im by simp
qed

lemma ri_vsync_slot_member:
  fixes P :: "'d::fs ri_proc"
  assumes i: "i < length rs"
  shows "ri_vsync_slot C i \<in> ri_output_positions
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))"
proof -
  have mem: "i \<in> {i. i < length rs}" using i by simp
  have m: "ri_provider_address i \<in> ri_output_positions (ri_provider_list e v rs :: 'd ri_proc)"
    unfolding ri_provider_list_positions by (rule imageI, rule mem)
  have im: "[RIBLeft] @ ri_provider_address i \<in>
    ri_path_prefix [RIBLeft] (ri_output_positions (ri_provider_list e v rs :: 'd ri_proc))"
    unfolding ri_path_prefix_def by (rule imageI, rule m)
  have b: "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))"
    unfolding ri_boundary_slot_def ri_output_positions_par using im by simp
  show ?thesis unfolding ri_vsync_slot_def by (rule ri_active_address_member, rule b)
qed

text \<open>With the selected primitive slots fixed, covering gives an
  injection from displayed positions into those very slots. The premise
  does not permit replacing the actual route with a convenient one.\<close>
lemma ri_boundary_slot_transfer:
  fixes G :: "'d::fs ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
    (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c m"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at m (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
  shows "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> m)"
proof -
  let ?A = "ri_output_positions (RIPPar (ri_demand_providers delta nu zs) S :: 'd ri_proc)"
  let ?J = "{j. j < length rs}"
  let ?f = "\<lambda>i. inv_into ?J (ri_vsync_slot C) (ri_route_at m (ri_boundary_slot i))"
  note bij = ri_sc_route_bij[OF route]
  have pair: "\<And>i. i < length zs \<Longrightarrow> (ri_boundary_slot i, ri_vsync_slot C (?f i)) \<in> m"
  proof -
    fix i assume i: "i < length zs"
    have src: "ri_boundary_slot i \<in> ?A" by (rule ri_external_slot_member, rule i)
    have raw: "(ri_boundary_slot i, ri_route_at m (ri_boundary_slot i)) \<in> m"
      by (rule ri_route_at_pair, rule bij, rule src)
    have cv: "ri_route_at m (ri_boundary_slot i) \<in> ri_vsync_slot C ` ?J" by (rule cover, rule i)
    have eq: "ri_vsync_slot C (?f i) = ri_route_at m (ri_boundary_slot i)" by (rule f_inv_into_f, rule cv)
    show "(ri_boundary_slot i, ri_vsync_slot C (?f i)) \<in> m" unfolding eq by (rule raw)
  qed
  have im: "\<And>i. i < length zs \<Longrightarrow> ?f i < length rs"
  proof -
    fix i assume i: "i < length zs"
    have cv: "ri_route_at m (ri_boundary_slot i) \<in> ri_vsync_slot C ` ?J" by (rule cover, rule i)
    have "?f i \<in> ?J" by (rule inv_into_into, rule cv)
    then show "?f i < length rs" by simp
  qed
  have inj: "inj_on ?f {i. i < length zs}"
  proof (rule inj_onI)
    fix i j assume i0: "i \<in> {i. i < length zs}" and j0: "j \<in> {i. i < length zs}"
      and eq: "?f i = ?f j"
    have i: "i < length zs" using i0 by simp
    have j: "j < length zs" using j0 by simp
    have l: "ri_boundary_slot i \<in> ?A" by (rule ri_external_slot_member, rule i)
    have r: "ri_boundary_slot j \<in> ?A" by (rule ri_external_slot_member, rule j)
    have lp: "(ri_vsync_slot C (?f i), ri_boundary_slot i) \<in> converse m" by (rule converseI, rule pair, rule i)
    have rp: "(ri_vsync_slot C (?f i), ri_boundary_slot j) \<in> converse m" unfolding eq by (rule converseI, rule pair, rule j)
    have slots: "ri_boundary_slot i = ri_boundary_slot j"
      by (rule ri_route_functional_at[OF ri_route_bij_parts(4)[OF bij] lp rp])
    show "i = j" by (rule inj_onD[OF ri_boundary_slot_inj slots i0 j0])
  qed
  show ?thesis
  proof (rule exI[where x="?f"], rule conjI, rule inj, intro allI impI)
    fix i assume i: "i < length zs"
    show "?f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (?f i)) \<in> m"
      by (rule conjI, rule im, rule i, rule pair, rule i)
  qed
qed

end
