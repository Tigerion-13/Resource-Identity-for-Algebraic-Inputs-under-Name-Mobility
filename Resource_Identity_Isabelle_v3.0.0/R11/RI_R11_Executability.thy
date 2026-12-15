theory RI_R11_Executability
  imports RI_R11_Compatible
begin

text \<open>Use the components of a matching separately; avoid exposing
  inj_on, image membership and all incidence constraints to one search.\<close>

lemma r11_match_inj:
  assumes "ext_match R J rho s t" shows "inj_on t R"
  by (fact assms[unfolded ext_match_def, THEN conjunct1])

lemma r11_match_image:
  assumes "ext_match R J rho s t" shows "t ` R \<subseteq> J"
  by (fact assms[unfolded ext_match_def, THEN conjunct2, THEN conjunct1])

lemma r11_match_at:
  assumes m: "ext_match R J rho s t" and r: "r \<in> R"
  shows "s (t r) = rho r"
  by (rule bspec, fact m[unfolded ext_match_def, THEN conjunct2, THEN conjunct2], fact r)

lemma r11_match_member:
  assumes m: "ext_match R J rho s t" and r: "r \<in> R"
  shows "t r \<in> J"
proof -
  have sub: "t ` R \<subseteq> J" by (rule r11_match_image, fact m)
  show ?thesis by (rule subsetD, fact sub, rule imageI, fact r)
qed

lemma r11_match_intro:
  assumes inj: "inj_on t R" and im: "t ` R \<subseteq> J"
    and at: "\<And>r. r \<in> R \<Longrightarrow> s (t r) = rho r"
  shows "ext_match R J rho s t"
  unfolding ext_match_def
  by (rule conjI, fact inj, rule conjI, fact im, rule ballI, rule at, assumption)

lemma r11_enabled_coarsen:
  assumes en: "ext_enabled R J rho s" and onto: "m ` R = S"
    and inc: "\<And>r. r \<in> R \<Longrightarrow> sig (m r) = rho r"
  shows "ext_enabled S J sig s"
proof -
  have "ext_enabled S J sig (id \<circ> s)"
  proof (rule ext_enabled_quotient[where m=m and g=id])
    show "ext_enabled R J rho s" by (fact en)
    show "m ` R = S" by (fact onto)
    fix r assume "r \<in> R"
    then show "sig (m r) = id (rho r)" by (simp add: inc)
  qed
  then show ?thesis by simp
qed

lemma r11_enabled_reflect_injective:
  assumes en: "ext_enabled S J sig s" and onto: "m ` R = S" and inj: "inj_on m R"
    and inc: "\<And>r. r \<in> R \<Longrightarrow> sig (m r) = rho r"
  shows "ext_enabled R J rho s"
proof -
  obtain t where t: "ext_match S J sig s t" using en unfolding ext_enabled_def by blast
  have mt: "inj_on t S" by (rule r11_match_inj, fact t)
  have match: "ext_match R J rho s (t \<circ> m)"
  proof (rule r11_match_intro)
    show "inj_on (t \<circ> m) R"
    proof (rule inj_onI)
      fix x y assume x: "x \<in> R" and y: "y \<in> R" and eq: "(t \<circ> m) x = (t \<circ> m) y"
      have mx: "m x \<in> S" unfolding onto[symmetric] by (rule imageI, fact x)
      have my: "m y \<in> S" unfolding onto[symmetric] by (rule imageI, fact y)
      have same: "m x = m y" by (rule inj_onD, fact mt, fact eq[unfolded comp_apply], fact mx, fact my)
      show "x = y" by (rule inj_onD, fact inj, fact same, fact x, fact y)
    qed
    have im: "t ` S \<subseteq> J" by (rule r11_match_image[where rho=sig and s=s], fact t)
    show "(t \<circ> m) ` R \<subseteq> J"
      unfolding r11_image_comp onto by (fact im)
    fix r assume r: "r \<in> R"
    have mr: "m r \<in> S" unfolding onto[symmetric] by (rule imageI, fact r)
    have at: "s (t (m r)) = sig (m r)" by (rule r11_match_at, fact t, fact mr)
    show "s ((t \<circ> m) r) = rho r" unfolding comp_apply by (rule trans, fact at, rule inc, fact r)
  qed
  show ?thesis unfolding ext_enabled_def
    by (rule exI[where x="t \<circ> m"], fact match)
qed

lemma r11_fibre_image:
  assumes onto: "m ` R = S" and inc: "\<And>r. r \<in> R \<Longrightarrow> sig (m r) = rho r"
  shows "m ` ext_fibre R rho a = ext_fibre S sig a"
proof (rule equalityI)
  show "m ` ext_fibre R rho a \<subseteq> ext_fibre S sig a"
  proof (rule subsetI)
    fix c assume c: "c \<in> m ` ext_fibre R rho a"
    obtain r where r: "r \<in> ext_fibre R rho a" and eq: "c = m r" using c by auto
    have rr: "r \<in> R" and ra: "rho r = a" using r unfolding ext_fibre_def by simp_all
    have cr: "c \<in> S" unfolding eq onto[symmetric] by (rule imageI, fact rr)
    have ca: "sig c = a" unfolding eq by (rule trans, rule inc, fact rr, fact ra)
    show "c \<in> ext_fibre S sig a" unfolding ext_fibre_def using cr ca by simp
  qed
  show "ext_fibre S sig a \<subseteq> m ` ext_fibre R rho a"
  proof (rule subsetI)
    fix c assume c: "c \<in> ext_fibre S sig a"
    have cr: "c \<in> S" and ca: "sig c = a" using c unfolding ext_fibre_def by simp_all
    have cm: "c \<in> m ` R" unfolding onto by (fact cr)
    obtain r where r: "r \<in> R" and eq: "c = m r" using cm by auto
    have ra: "rho r = a" by (rule trans, rule sym, rule inc, fact r, fact ca[unfolded eq])
    have rf: "r \<in> ext_fibre R rho a" unfolding ext_fibre_def using r ra by simp
    show "c \<in> m ` ext_fibre R rho a" unfolding eq by (rule imageI, fact rf)
  qed
qed

lemma r11_coarsening_fibre_card:
  assumes fin: "finite R" and onto: "m ` R = S" and inc: "\<And>r. r \<in> R \<Longrightarrow> sig (m r) = rho r"
  shows "card (ext_fibre S sig a) \<le> card (ext_fibre R rho a)"
proof -
  have f: "finite (ext_fibre R rho a)" using fin by simp
  have le: "card (m ` ext_fibre R rho a) \<le> card (ext_fibre R rho a)" by (rule card_image_le[OF f])
  have im: "m ` ext_fibre R rho a = ext_fibre S sig a"
    by (rule r11_fibre_image[where m=m and R=R and S=S and sig=sig and rho=rho and a=a],
        fact onto, rule inc, assumption)
  show ?thesis by (fact le[unfolded im])
qed

lemma r11_noninjective_card:
  assumes fin: "finite R" and onto: "m ` R = S" and ni: "\<not> inj_on m R"
  shows "card S < card R"
proof -
  have le: "card S \<le> card R" using card_image_le[OF fin, of m] unfolding onto .
  have ne: "card S \<noteq> card R" using ni eq_card_imp_inj_on[OF fin, of m] unfolding onto by blast
  show ?thesis using le ne by simp
qed

lemma r11_self_enabled: "ext_enabled S S sig sig"
  unfolding ext_enabled_def by (rule exI[where x=id]) (simp add: ext_match_def)

lemma r11_no_match_smaller:
  assumes fin: "finite J" and small: "card J < card R"
  shows "\<not> ext_enabled R J rho s"
proof
  assume en: "ext_enabled R J rho s"
  obtain t where t: "ext_match R J rho s t" using en unfolding ext_enabled_def by blast
  have inj: "inj_on t R" and sub: "t ` R \<subseteq> J" using t unfolding ext_match_def by auto
  have "card (t ` R) \<le> card J" by (rule card_mono[OF fin sub])
  then show False using small card_image[OF inj] by simp
qed

lemma r11_strict_coarsening_witness:
  assumes fin: "finite R" and onto: "m ` R = S" and ni: "\<not> inj_on m R"
  shows "ext_enabled S S sig sig \<and> \<not> ext_enabled R S rho sig"
proof -
  have fm: "finite (m ` R)" by (rule finite_imageI, fact fin)
  have fs: "finite S" by (fact fm[unfolded onto])
  show ?thesis by (rule conjI, rule r11_self_enabled, rule r11_no_match_smaller[OF fs r11_noninjective_card[OF fin onto ni]])
qed

lemma ri_r11_partition_enabling:
  assumes E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subseteq> F"
    and en: "ext_enabled (r11_quot roles E) J (r11_qrho roles l E) s"
  shows "ext_enabled (r11_quot roles F) J (r11_qrho roles l F) s"
proof (rule r11_enabled_coarsen[where m="r11_qmap roles E F" and rho="r11_qrho roles l E" and R="r11_quot roles E"])
  show "ext_enabled (r11_quot roles E) J (r11_qrho roles l E) s" by (fact en)
  show "r11_qmap roles E F ` r11_quot roles E = r11_quot roles F"
    by (rule r11_refinement_onto[where l=l], fact E, fact F, fact sub)
  fix r assume r: "r \<in> r11_quot roles E"
  show "r11_qrho roles l F (r11_qmap roles E F r) = r11_qrho roles l E r"
    by (rule r11_refinement_incidence, fact E, fact F, fact sub, fact r)
qed

lemma ri_r11_partition_fibre_card:
  assumes fin: "finite roles" and E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subseteq> F"
  shows "card (ext_fibre (r11_quot roles F) (r11_qrho roles l F) a) \<le>
         card (ext_fibre (r11_quot roles E) (r11_qrho roles l E) a)"
proof (rule r11_coarsening_fibre_card[where m="r11_qmap roles E F"])
  show "finite (r11_quot roles E)" by (rule finite_imageI, fact fin)
  show "r11_qmap roles E F ` r11_quot roles E = r11_quot roles F"
    by (rule r11_refinement_onto[where l=l], fact E, fact F, fact sub)
  fix r assume r: "r \<in> r11_quot roles E"
  show "r11_qrho roles l F (r11_qmap roles E F r) = r11_qrho roles l E r"
    by (rule r11_refinement_incidence, fact E, fact F, fact sub, fact r)
qed

lemma ri_r11_partition_strict:
  assumes fin: "finite roles" and E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subset> F"
  shows "ext_enabled (r11_quot roles F) (r11_quot roles F) (r11_qrho roles l F) (r11_qrho roles l F) \<and>
    \<not> ext_enabled (r11_quot roles E) (r11_quot roles F) (r11_qrho roles l E) (r11_qrho roles l F)"
proof -
  have ef: "E \<subseteq> F" using sub by blast
  have ni: "\<not> inj_on (r11_qmap roles E F) (r11_quot roles E)" using sub r11_refinement_injective_iff[OF E F ef] by blast
  have f: "finite (r11_quot roles E)" using fin by simp
  show ?thesis by (rule r11_strict_coarsening_witness[OF f r11_refinement_onto[OF E F ef] ni])
qed

text \<open>A direct occurrence-to-sharing map uses actual core carriers, not
  an alternative quotient representation.\<close>
abbreviation r11_collapse_resource where
  "r11_collapse_resource e \<equiv> r11_factor (ri_roles e) (ri_mu Occurrence e) (ri_mu Sharing e)"

lemma r11_collapse_resource_at:
  assumes x: "x \<in> ri_roles e"
  shows "r11_collapse_resource e (ri_mu Occurrence e x) = ri_mu Sharing e x"
proof (rule r11_factor_at[OF x])
  fix u v assume u: "u \<in> ri_roles e" and v: "v \<in> ri_roles e" and eq: "ri_mu Occurrence e u = ri_mu Occurrence e v"
  have "u = v" using eq u v by simp
  then show "ri_mu Sharing e u = ri_mu Sharing e v" by simp
qed

lemma r11_collapse_resource_onto:
  "r11_collapse_resource e ` ri_resources Occurrence e = ri_resources Sharing e"
proof -
  have im: "(r11_collapse_resource e \<circ> ri_mu Occurrence e) ` ri_roles e = ri_mu Sharing e ` ri_roles e"
  proof (rule r11_image_eq_on)
    fix x assume x: "x \<in> ri_roles e"
    show "(r11_collapse_resource e \<circ> ri_mu Occurrence e) x = ri_mu Sharing e x"
      unfolding comp_apply by (rule r11_collapse_resource_at, fact x)
  qed
  show ?thesis by (fact im[unfolded r11_image_comp ri_mu_image])
qed

lemma r11_collapse_resource_inc:
  assumes r: "r \<in> ri_resources Occurrence e"
  shows "ri_rho e (r11_collapse_resource e r) = ri_rho e r"
proof -
  obtain x where x: "x \<in> ri_roles e" and eq: "r = ri_mu Occurrence e x" using r ri_mu_image[of Occurrence e] by blast
  show ?thesis unfolding eq r11_collapse_resource_at[OF x] by (simp only: ri_rho_mu[OF x])
qed

lemma r11_collapse_resource_inj_iff:
  "inj_on (r11_collapse_resource e) (ri_resources Occurrence e) \<longleftrightarrow> inj_on (ri_incidence e) (ri_roles e)"
proof
  assume inj: "inj_on (r11_collapse_resource e) (ri_resources Occurrence e)"
  show "inj_on (ri_incidence e) (ri_roles e)"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ri_roles e" and y: "y \<in> ri_roles e" and eq: "ri_incidence e x = ri_incidence e y"
    have sh: "ri_mu Sharing e x = ri_mu Sharing e y" using eq ri_mu_sharing_eq[OF x y] by blast
    have at: "r11_collapse_resource e (ri_mu Occurrence e x) = r11_collapse_resource e (ri_mu Occurrence e y)"
      by (simp only: r11_collapse_resource_at[OF x] r11_collapse_resource_at[OF y] sh)
    have occ: "ri_mu Occurrence e x = ri_mu Occurrence e y"
      by (rule inj_onD[OF inj at ri_mu_in_resources[OF x] ri_mu_in_resources[OF y]])
    show "x = y" using occ x y by simp
  qed
next
  assume lin: "inj_on (ri_incidence e) (ri_roles e)"
  show "inj_on (r11_collapse_resource e) (ri_resources Occurrence e)"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> ri_resources Occurrence e" and s: "s \<in> ri_resources Occurrence e"
      and eq: "r11_collapse_resource e r = r11_collapse_resource e s"
    obtain x where x: "x \<in> ri_roles e" and rx: "r = ri_mu Occurrence e x" using r ri_mu_image[of Occurrence e] by blast
    obtain y where y: "y \<in> ri_roles e" and sy: "s = ri_mu Occurrence e y" using s ri_mu_image[of Occurrence e] by blast
    have sh: "ri_mu Sharing e x = ri_mu Sharing e y" using eq unfolding rx sy r11_collapse_resource_at[OF x] r11_collapse_resource_at[OF y] .
    have ie: "ri_incidence e x = ri_incidence e y" using sh ri_mu_sharing_eq[OF x y] by blast
    have "x = y" by (rule inj_onD[OF lin ie x y])
    then show "r = s" unfolding rx sy by simp
  qed
qed

lemma ri_r11_enabled_occ_sharing:
  assumes en: "ext_enabled (ri_resources Occurrence e) J (ri_rho e) s"
  shows "ext_enabled (ri_resources Sharing e) J (ri_rho e) s"
  by (rule r11_enabled_coarsen[where m="r11_collapse_resource e" and R="ri_resources Occurrence e" and rho="ri_rho e"],
      fact en, rule r11_collapse_resource_onto, rule r11_collapse_resource_inc, assumption)

lemma ri_r11_executability_separation:
  "(\<exists>(J::ri_role set set) s. finite J \<and> ext_enabled (ri_resources Sharing e) J (ri_rho e) s \<and>
        \<not> ext_enabled (ri_resources Occurrence e) J (ri_rho e) s) \<longleftrightarrow>
    \<not> inj_on (ri_incidence e) (ri_roles e)"
proof
  assume ex: "\<exists>(J::ri_role set set) s. finite J \<and> ext_enabled (ri_resources Sharing e) J (ri_rho e) s \<and>
        \<not> ext_enabled (ri_resources Occurrence e) J (ri_rho e) s"
  show "\<not> inj_on (ri_incidence e) (ri_roles e)"
  proof
    assume lin: "inj_on (ri_incidence e) (ri_roles e)"
    have inj: "inj_on (r11_collapse_resource e) (ri_resources Occurrence e)" using lin r11_collapse_resource_inj_iff by blast
    obtain J :: "ri_role set set" and s :: "ri_role set \<Rightarrow> ri_name" where fj: "finite J"
      and en: "ext_enabled (ri_resources Sharing e) J (ri_rho e) s"
      and no: "\<not> ext_enabled (ri_resources Occurrence e) J (ri_rho e) s"
      using ex by blast
    have occ: "ext_enabled (ri_resources Occurrence e) J (ri_rho e) s"
      by (rule r11_enabled_reflect_injective[where m="r11_collapse_resource e" and S="ri_resources Sharing e" and sig="ri_rho e"],
          fact en, rule r11_collapse_resource_onto, fact inj, rule r11_collapse_resource_inc, assumption)
    show False by (rule notE[where P="ext_enabled (ri_resources Occurrence e) J (ri_rho e) s"], fact no, fact occ)
  qed
next
  assume ni: "\<not> inj_on (ri_incidence e) (ri_roles e)"
  have m: "\<not> inj_on (r11_collapse_resource e) (ri_resources Occurrence e)" using ni r11_collapse_resource_inj_iff by blast
  have w: "ext_enabled (ri_resources Sharing e) (ri_resources Sharing e) (ri_rho e) (ri_rho e) \<and>
    \<not> ext_enabled (ri_resources Occurrence e) (ri_resources Sharing e) (ri_rho e) (ri_rho e)"
    by (rule r11_strict_coarsening_witness[OF ri_resources_finite r11_collapse_resource_onto m])
  show "\<exists>(J::ri_role set set) s. finite J \<and> ext_enabled (ri_resources Sharing e) J (ri_rho e) s \<and>
        \<not> ext_enabled (ri_resources Occurrence e) J (ri_rho e) s"
    using w ri_resources_finite[of Sharing e] by blast
qed

lemma ri_r11_mobility_separation:
  assumes lin: "inj_on (ri_incidence e) (ri_roles e)"
  shows "(\<exists>(J::ri_role set set) s. finite J \<and> ext_enabled (ri_resources Sharing (ri_rename g e)) J (ri_rho (ri_rename g e)) s \<and>
        \<not> ext_enabled (ri_resources Occurrence (ri_rename g e)) J (ri_rho (ri_rename g e)) s) \<longleftrightarrow>
    \<not> inj_on g (ri_input_names e)"
  using ri_r11_mobility_identification[OF lin, of g] ri_r11_occ_sharing_identification[of "ri_rename g e"]
  by (simp only: ri_r11_executability_separation)

lemma r11_zero_packet_adm:
  assumes dim: "ri_input_dim G e D"
  shows "ext_packet_adm G T (ri_resources k e) (ri_rho e) (\<lambda>_. RI_C 0)"
  unfolding ext_packet_adm_def
proof (intro ballI)
  fix r assume r: "r \<in> ri_resources k e"
  obtain x where x: "x \<in> ri_roles e" and eq: "r = ri_mu k e x" using r ri_mu_image[of k e] by blast
  have kind: "\<exists>E. G (ri_incidence e x) = Some (RIValueKind E)" by (rule ri_input_role_kind, fact dim, fact x)
  obtain E where E: "G (ri_incidence e x) = Some (RIValueKind E)" using kind by blast
  have at: "G (ri_rho e r) = Some (RIValueKind E)" using E unfolding eq ri_rho_mu[OF x] .
  have adm: "ri_value_adm T (RI_C 0) E" by (rule ri_value_adm.Lit)
  show "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T ((\<lambda>_. RI_C 0) r) E"
    by (rule exI[where x=E], rule conjI, fact at, fact adm)
qed

lemma ri_r11_typed_separation:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and ft: "finite (dom T)" and fresh: "x \<notin> dom T"
    and wf: "ri_proc_wf G (T(x := Some D)) P" and ni: "\<not> inj_on (ri_incidence e) (ri_roles e)"
  shows "ext_packet_adm G T (ri_resources Sharing e) (ri_rho e) (\<lambda>_. RI_C 0) \<and>
    (\<exists>rs Q. ri_provider_enum Sharing e rs \<and>
     ri_prim Sharing G T (RIPPar (ext_packet (ri_rho e) (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q) \<and>
    \<not> ext_enabled (ri_resources Occurrence e) (ri_resources Sharing e) (ri_rho e) (ri_rho e)"
proof -
  have m: "\<not> inj_on (r11_collapse_resource e) (ri_resources Occurrence e)" using ni r11_collapse_resource_inj_iff by blast
  have sep: "ext_enabled (ri_resources Sharing e) (ri_resources Sharing e) (ri_rho e) (ri_rho e) \<and>
    \<not> ext_enabled (ri_resources Occurrence e) (ri_resources Sharing e) (ri_rho e) (ri_rho e)"
    by (rule r11_strict_coarsening_witness[OF ri_resources_finite r11_collapse_resource_onto m])
  have pay: "ext_packet_adm G T (ri_resources Sharing e) (ri_rho e) (\<lambda>_. RI_C 0)" by (rule r11_zero_packet_adm, fact dim)
  obtain rs where rs: "ri_provider_enum Sharing e rs" using ri_provider_enum_exists[of Sharing e] by blast
  have match: "ext_match (ri_resources Sharing e) (ri_resources Sharing e) (ri_rho e) (ri_rho e) id" by (simp add: ext_match_def)
  have data: "distinct (map id rs) \<and> set (map id rs) \<subseteq> ri_resources Sharing e \<and>
    (\<exists>Q. ri_prim Sharing G T (RIPPar (ext_packet (ri_rho e) (\<lambda>_. RI_C 0) (map id rs)) (RIPVIn e x P)) Q)"
    by (rule ri_ext_selected_vsync, fact rs, fact match, fact pay, fact ft, fact dim, fact fresh, fact wf)
  have red: "\<exists>Q. ri_prim Sharing G T (RIPPar (ext_packet (ri_rho e) (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q"
    using data[THEN conjunct2, THEN conjunct2] by simp
  show ?thesis
  proof (rule conjI, fact pay, rule conjI)
    show "\<exists>rs Q. ri_provider_enum Sharing e rs \<and>
      ri_prim Sharing G T (RIPPar (ext_packet (ri_rho e) (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q"
    proof -
      obtain Q where Q: "ri_prim Sharing G T (RIPPar (ext_packet (ri_rho e) (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q"
        using red by blast
      show ?thesis by (rule exI[where x=rs], rule exI[where x=Q], rule conjI, fact rs, fact Q)
    qed
    show "\<not> ext_enabled (ri_resources Occurrence e) (ri_resources Sharing e) (ri_rho e) (ri_rho e)"
      by (fact sep[THEN conjunct2])
  qed
qed

lemma r11_occ_moved_fibre:
  "ext_fibre (ri_resources Occurrence (ri_rename g e)) (ri_rho (ri_rename g e)) b =
    ext_fibre (ri_resources Occurrence e) (g \<circ> ri_rho e) b"
  unfolding ri_ext_occ_resources ext_fibre_def
  by (auto simp: d6_occ_resource_incidence)

lemma ri_r11_sharing_moved_demand:
  "card (ext_fibre (ri_resources Sharing (ri_rename g e)) (ri_rho (ri_rename g e)) b) =
    (if b \<in> g ` ri_input_names e then 1 else 0)"
  by (simp only: ri_ext_sharing_demand d6_names_image)

end
