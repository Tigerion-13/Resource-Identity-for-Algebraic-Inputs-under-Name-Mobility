theory RI_EXT6_Selected
  imports "RI_EXT4_Preservation.RI_EXT4_Typed_Preservation"
begin

text \<open>Selected internal indices are distinguished from external slots.
A section chooses old resources, not process terms. Only actually supplied
indices can remain in the provider pool. The old external slots are R - I.\<close>

definition ext6_internal where
  "ext6_internal S I j = {c\<in>S. j c \<in> I}"
definition ext6_external where
  "ext6_external S I j = S - ext6_internal S I j"
definition ext6_selected where
  "ext6_selected R I J rho s t \<longleftrightarrow> I \<subseteq> R \<and> ext_match I J rho s t"

lemma ext6_external_mem:
  "c \<in> ext6_external S I j \<longleftrightarrow> c \<in> S \<and> j c \<notin> I"
  unfolding ext6_external_def ext6_internal_def by auto

lemma ext6_partition:
  "ext6_internal S I j \<union> ext6_external S I j = S \<and>
    ext6_internal S I j \<inter> ext6_external S I j = {}"
  unfolding ext6_external_def ext6_internal_def by auto

lemma ext6_section_external:
  assumes j: "j \<in> ext_sections R S m"
  shows "ext6_external S I j = ext6_internal S (R - I) j"
proof (rule set_eqI)
  fix c
  show "(c \<in> ext6_external S I j) = (c \<in> ext6_internal S (R - I) j)"
  proof (cases "c \<in> S")
    case True
    have at_c: "j c \<in> R \<and> m (j c) = c" by (rule ext_section_at, fact j, fact True)
    have jr: "j c \<in> R" by (rule at_c[THEN conjunct1])
    show ?thesis using True jr unfolding ext6_external_mem ext6_internal_def by auto
  next
    case False
    show ?thesis using False unfolding ext6_external_mem ext6_internal_def by auto
  qed
qed

lemma ext6_selected_transport:
  assumes old: "ext6_selected R I J rho s t" and j: "j \<in> ext_sections R S m"
    and inc: "\<And>r. r \<in> R \<Longrightarrow> rho' (m r) = g (rho r)"
  shows "ext6_selected S (ext6_internal S I j) J rho' (g \<circ> s) (t \<circ> j)"
proof -
  let ?K = "ext6_internal S I j"
  have sub: "?K \<subseteq> S" unfolding ext6_internal_def by auto
  have ji: "j ` ?K \<subseteq> I" unfolding ext6_internal_def by auto
  have old_sub: "I \<subseteq> R" using old unfolding ext6_selected_def by (rule conjunct1)
  have mat: "ext_match I J rho s t" using old unfolding ext6_selected_def by (rule conjunct2)
  have ti: "inj_on t I" and pool: "t ` I \<subseteq> J" and labels: "\<forall>r\<in>I. s (t r) = rho r"
    using mat unfolding ext_match_def by auto
  have jiS: "inj_on j S" by (rule ext_section_inj, fact j)
  have new_inj: "inj_on (t \<circ> j) ?K"
  proof (rule inj_onI)
    fix c d assume c: "c \<in> ?K" and d: "d \<in> ?K" and eq: "(t \<circ> j) c = (t \<circ> j) d"
    have jc: "j c \<in> I" and jd: "j d \<in> I" using c d unfolding ext6_internal_def by auto
    have tc: "t (j c) = t (j d)" by (fact eq[unfolded comp_apply])
    have cd: "j c = j d" by (rule inj_onD, fact ti, fact tc, fact jc, fact jd)
    have cs: "c \<in> S" by (rule subsetD, fact sub, fact c)
    have ds: "d \<in> S" by (rule subsetD, fact sub, fact d)
    show "c = d" by (rule inj_onD, fact jiS, fact cd, fact cs, fact ds)
  qed
  have new_pool: "(t \<circ> j) ` ?K \<subseteq> J"
  proof
    fix a assume a: "a \<in> (t \<circ> j) ` ?K"
    from a obtain c where ac: "a = (t \<circ> j) c" and c: "c \<in> ?K" by (elim imageE)
    have jc: "j c \<in> I" using c unfolding ext6_internal_def by auto
    have mem: "t (j c) \<in> t ` I" by (rule imageI, fact jc)
    have "t (j c) \<in> J" by (rule subsetD, fact pool, fact mem)
    then show "a \<in> J" by (simp only: ac comp_apply)
  qed
  have new_labels: "\<forall>c\<in>?K. (g \<circ> s) ((t \<circ> j) c) = rho' c"
  proof (rule ballI)
    fix c assume c: "c \<in> ?K"
    have cs: "c \<in> S" and jc: "j c \<in> I" using c unfolding ext6_internal_def by auto
    have jr: "j c \<in> R" by (rule subsetD, fact old_sub, fact jc)
    have at_c: "j c \<in> R \<and> m (j c) = c" by (rule ext_section_at, fact j, fact cs)
    have mc: "m (j c) = c" by (rule at_c[THEN conjunct2])
    have lab: "s (t (j c)) = rho (j c)" by (rule labels[THEN bspec[where x="j c"]], fact jc)
    have ic: "rho' (m (j c)) = g (rho (j c))" by (rule inc, fact jr)
    show "(g \<circ> s) ((t \<circ> j) c) = rho' c"
      unfolding comp_apply lab by (rule sym, fact ic[unfolded mc])
  qed
  show ?thesis unfolding ext6_selected_def ext_match_def
    by (rule conjI, fact sub, rule conjI, fact new_inj, rule conjI, fact new_pool, fact new_labels)
qed

lemma ext6_retained_internal:
  assumes j: "j \<in> ext_sections R S m" and sub: "I \<subseteq> R"
  shows "j ` ext6_internal S I j = I \<inter> j ` S"
  unfolding ext6_internal_def by auto

lemma ext6_unused_pool:
  assumes old: "ext6_selected R I J rho s t" and j: "j \<in> ext_sections R S m"
  shows "J - (t \<circ> j) ` ext6_internal S I j =
    (J - t ` I) \<union> t ` (I - j ` S)"
proof -
  have sub: "I \<subseteq> R" using old unfolding ext6_selected_def by (rule conjunct1)
  have mat: "ext_match I J rho s t" using old unfolding ext6_selected_def by (rule conjunct2)
  have ti: "inj_on t I" and pool: "t ` I \<subseteq> J" using mat unfolding ext_match_def by auto
  have kept: "j ` ext6_internal S I j = I \<inter> j ` S" by (rule ext6_retained_internal, fact j, fact sub)
  have nested: "t ` (j ` ext6_internal S I j) = (t \<circ> j) ` ext6_internal S I j"
    by (simp only: image_image comp_def)
  have im: "(t \<circ> j) ` ext6_internal S I j = t ` (I \<inter> j ` S)"
    by (rule trans, rule sym, fact nested, simp only: kept)
  show ?thesis unfolding im using ti pool unfolding inj_on_def by auto
qed

lemma ri_ext6_mobility_selected:
  assumes old: "ext6_selected (ri_resources k e) I J (ri_rho e) s t"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
  shows "ext6_selected (ri_resources k (ri_rename g e))
    (ext6_internal (ri_resources k (ri_rename g e)) I j) J
    (ri_rho (ri_rename g e)) (g \<circ> s) (t \<circ> j)"
proof (rule ext6_selected_transport[where m="ri_move k g e"], fact old, fact j)
  fix r assume r: "r \<in> ri_resources k e"
  show "ri_rho (ri_rename g e) (ri_move k g e r) = g (ri_rho e r)"
    by (rule ri_move_incidence, fact r)
qed

end
