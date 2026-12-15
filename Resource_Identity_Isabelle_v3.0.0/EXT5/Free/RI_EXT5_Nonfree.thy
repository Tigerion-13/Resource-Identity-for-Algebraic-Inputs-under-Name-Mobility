theory RI_EXT5_Nonfree
  imports RI_EXT5_Free_Occurrence
begin

text \<open>Any nominal set with the ordinary finite permutation support
supplies fin and card_perm below. The theorem concerns every such carrier
and action, not just the name-linear occurrence carrier.\<close>

locale ri_ext_free_rank_model =
  fixes Z :: "'z set" and S :: "'z \<Rightarrow> ri_name set"
    and P :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> 'z \<Rightarrow> 'z"
  assumes fin: "\<And>z. z \<in> Z \<Longrightarrow> finite (S z)"
    and card_perm: "\<And>z p. z \<in> Z \<Longrightarrow> P p z \<in> Z \<Longrightarrow> ri_ext_perm p \<Longrightarrow> card (S (P p z)) = card (S z)"
begin

lemma rank_class:
  "ri_ext_free_rank S (ri_ext_free_class Z S P (m,z)) = card (S z)"
  by (rule ri_ext_free_rank_class, rule card_perm)

lemma rank_invariant:
  assumes X: "X \<in> ri_ext_free_space Z S P" and g: "d6_finite_change g"
  shows "ri_ext_free_rank S (ri_ext_free_act Z S P g X) = ri_ext_free_rank S X"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Xe: "X = ri_ext_free_class Z S P (m,z)"
    using X by (rule ri_ext_free_spaceE)
  show ?thesis by (simp only: Xe ri_ext_free_act_class[OF g] rank_class)
qed

theorem no_sharing_iso:
  fixes F :: "'z ri_ext_rep set \<Rightarrow> ri_input set"
  assumes bij: "bij_betw F (ri_ext_free_space Z S P) (range (d6_class Sharing))"
    and equiv: "\<And>g X. d6_finite_change g \<Longrightarrow> X \<in> ri_ext_free_space Z S P \<Longrightarrow>
      F (ri_ext_free_act Z S P g X) = d6_act Sharing g (F X)"
  shows False
proof -
  let ?C = "ri_ext_free_space Z S P"
  let ?D = "range (d6_class Sharing)"
  let ?I = "inv_into ?C F"
  have inj: "inj_on F ?C" using bij unfolding bij_betw_def by (rule conjunct1)
  have img: "F ` ?C = ?D" using bij unfolding bij_betw_def by (rule conjunct2)
  have inverse_properties: "?I Y \<in> ?C \<and> F (?I Y) = Y" if Y: "Y \<in> ?D" for Y
  proof -
    have hit: "Y \<in> F ` ?C" unfolding img by (fact Y)
    obtain X where X: "X \<in> ?C" and eq: "Y = F X" using hit by (rule imageE) (rule that, assumption, assumption)
    have inv: "?I (F X) = X" by (rule inv_into_f_f, fact inj, fact X)
    show ?thesis unfolding eq inv by (rule conjI, fact X, rule refl)
  qed
  show False
  proof (rule ri_ext_no_sharing_rank[where rank="\<lambda>Y. ri_ext_free_rank S (?I Y)"])
    fix e
    let ?Y = "d6_class Sharing e"
    have Y: "?Y \<in> ?D" by (rule rangeI)
    have bi: "?I ?Y \<in> ?C \<and> F (?I ?Y) = ?Y" by (rule inverse_properties, fact Y)
    have IX: "?I ?Y \<in> ?C" by (rule bi[THEN conjunct1])
    have FY: "F (?I ?Y) = ?Y" by (rule bi[THEN conjunct2])
    obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Ie: "?I ?Y = ri_ext_free_class Z S P (m,z)"
      using IX by (rule ri_ext_free_spaceE)
    let ?Q = "ri_ext_free_class Z S P (m,z)"
    have Q: "?Q \<in> ?C" by (rule ri_ext_free_spaceI, fact z, fact m)
    have FQ: "F ?Q = ?Y" by (fact FY[unfolded Ie])
    have fS: "finite (S z)" by (rule fin, fact z)
    have fB: "finite (m ` S z)" using fS by simp
    have sup: "d6_support Sharing (m ` S z) ?Y" unfolding d6_support_def
    proof (rule conjI)
      show "finite (m ` S z)" by (fact fB)
      show "\<forall>g h. d6_finite_change g \<longrightarrow> d6_finite_change h \<longrightarrow>
        (\<forall>a\<in>m ` S z. g a = h a) \<longrightarrow> d6_act Sharing g ?Y = d6_act Sharing h ?Y"
      proof (intro allI impI)
        fix g h assume g: "d6_finite_change g" and h: "d6_finite_change h" and ag: "\<forall>a\<in>m ` S z. g a = h a"
        have same: "ri_ext_free_act Z S P g ?Q = ri_ext_free_act Z S P h ?Q"
          by (rule ri_ext_free_agreement, fact z, fact m, fact g, fact h, fact ag)
        have left: "F (ri_ext_free_act Z S P g ?Q) = d6_act Sharing g (F ?Q)" by (rule equiv, fact g, fact Q)
        have right: "F (ri_ext_free_act Z S P h ?Q) = d6_act Sharing h (F ?Q)" by (rule equiv, fact h, fact Q)
        have "d6_act Sharing g ?Y = F (ri_ext_free_act Z S P g ?Q)" by (rule sym, fact left[unfolded FQ])
        also have "... = F (ri_ext_free_act Z S P h ?Q)" by (simp only: same)
        also have "... = d6_act Sharing h ?Y" by (fact right[unfolded FQ])
        finally show "d6_act Sharing g ?Y = d6_act Sharing h ?Y" .
      qed
    qed
    have sub: "ri_input_names e \<subseteq> m ` S z" by (rule d6_support_least, fact sup)
    have "card (ri_input_names e) \<le> card (m ` S z)" by (rule card_mono, fact fB, fact sub)
    also have "... \<le> card (S z)" by (rule card_image_le, fact fS)
    also have "... = ri_ext_free_rank S (?I ?Y)" unfolding Ie rank_class by (rule refl)
    finally show "card (ri_input_names e) \<le> ri_ext_free_rank S (?I ?Y)" .
  next
    fix g e assume g: "d6_finite_change g"
    let ?Y = "d6_class Sharing e"
    let ?V = "d6_act Sharing g ?Y"
    have Y: "?Y \<in> ?D" by (rule rangeI)
    have V: "?V \<in> ?D" by (rule d6_act_closed, fact Y)
    have bi: "?I ?Y \<in> ?C \<and> F (?I ?Y) = ?Y" by (rule inverse_properties, fact Y)
    have bv: "?I ?V \<in> ?C \<and> F (?I ?V) = ?V" by (rule inverse_properties, fact V)
    have IX: "?I ?Y \<in> ?C" by (rule bi[THEN conjunct1])
    have IV: "?I ?V \<in> ?C" by (rule bv[THEN conjunct1])
    have FY: "F (?I ?Y) = ?Y" by (rule bi[THEN conjunct2])
    have FV: "F (?I ?V) = ?V" by (rule bv[THEN conjunct2])
    have closed: "ri_ext_free_act Z S P g (?I ?Y) \<in> ?C" by (rule ri_ext_free_closed, fact IX, fact g)
    have eq: "F (ri_ext_free_act Z S P g (?I ?Y)) = d6_act Sharing g (F (?I ?Y))"
      by (rule equiv, fact g, fact IX)
    have same: "F (?I ?V) = F (ri_ext_free_act Z S P g (?I ?Y))"
      unfolding FV by (rule sym, fact eq[unfolded FY])
    have Ieq: "?I ?V = ri_ext_free_act Z S P g (?I ?Y)" by (rule inj_onD, fact inj, fact same, fact IV, fact closed)
    show "ri_ext_free_rank S (?I ?V) = ri_ext_free_rank S (?I ?Y)" unfolding Ieq
      by (rule rank_invariant, fact IX, fact g)
  qed
qed

end

end
