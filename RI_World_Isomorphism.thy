theory RI_World_Isomorphism
  imports RI_Handle_Restriction
begin

text \<open>FV157 World-Isomorphism: declaration preserving bijections of
public and handle coordinates, with the value context unchanged. Total HOL
maps are compared only on the declared domains. No permutation of handles
or value variables is required to realize an isomorphism on processes.\<close>

definition ri_world_iso :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> bool" where
  "ri_world_iso G H J L f g \<longleftrightarrow>
    bij_betw f (dom G) (dom J) \<and> bij_betw g (dom H) (dom L) \<and>
    (\<forall>a\<in>dom G. J (f a) = G a) \<and> (\<forall>h\<in>dom H. L (g h) = H h)"

fun ri_iso_ref :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> ri_reference \<Rightarrow> ri_reference" where
  "ri_iso_ref f g (RIPublic a) = RIPublic (f a)"
| "ri_iso_ref f g (RIHandle h) = RIHandle (g h)"

lemma ri_world_iso_parts:
  assumes i: "ri_world_iso G H J L f g"
  shows "bij_betw f (dom G) (dom J)" "bij_betw g (dom H) (dom L)"
    "\<forall>a\<in>dom G. J (f a) = G a" "\<forall>h\<in>dom H. L (g h) = H h"
proof -
  note fields = i[unfolded ri_world_iso_def]
  show "bij_betw f (dom G) (dom J)" by (fact fields[THEN conjunct1])
  show "bij_betw g (dom H) (dom L)" by (fact fields[THEN conjunct2, THEN conjunct1])
  show "\<forall>a\<in>dom G. J (f a) = G a" by (fact fields[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<forall>h\<in>dom H. L (g h) = H h" by (fact fields[THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_world_iso_id: "ri_world_iso G H G H id id"
  unfolding ri_world_iso_def bij_betw_def inj_on_def by simp

lemma ri_iso_ref_id: "ri_iso_ref id id u = u"
  by (cases u) simp_all

lemma ri_iso_ref_comp:
  "ri_iso_ref f' g' (ri_iso_ref f g u) = ri_iso_ref (f' \<circ> f) (g' \<circ> g) u"
  by (cases u) (simp_all add: comp_def)

lemma ri_iso_ref_image:
  assumes i: "ri_world_iso G H J L f g"
  shows "ri_iso_ref f g ` ri_refs G H = ri_refs J L"
proof -
  have f: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have g: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have a: "ri_iso_ref f g ` (RIPublic ` dom G) = RIPublic ` (f ` dom G)"
    unfolding image_image comp_def
  proof (rule image_cong, rule refl)
    fix a assume "a \<in> dom G"
    show "ri_iso_ref f g (RIPublic a) = RIPublic (f a)" by (rule ri_iso_ref.simps(1))
  qed
  have b: "ri_iso_ref f g ` (RIHandle ` dom H) = RIHandle ` (g ` dom H)"
    unfolding image_image comp_def
  proof (rule image_cong, rule refl)
    fix h assume "h \<in> dom H"
    show "ri_iso_ref f g (RIHandle h) = RIHandle (g h)" by (rule ri_iso_ref.simps(2))
  qed
  show ?thesis unfolding ri_refs_def by (simp only: image_Un a b f g)
qed

lemma ri_iso_ref_mem:
  assumes i: "ri_world_iso G H J L f g" and u: "u \<in> ri_refs G H"
  shows "ri_iso_ref f g u \<in> ri_refs J L"
proof -
  have m: "ri_iso_ref f g u \<in> ri_iso_ref f g ` ri_refs G H" by (rule imageI, fact u)
  show ?thesis by (fact m[unfolded ri_iso_ref_image[OF i]])
qed

lemma ri_iso_ref_inj:
  assumes i: "ri_world_iso G H J L f g"
  shows "inj_on (ri_iso_ref f g) (ri_refs G H)"
proof (rule inj_onI)
  fix u v assume u: "u \<in> ri_refs G H" and v: "v \<in> ri_refs G H"
    and eq: "ri_iso_ref f g u = ri_iso_ref f g v"
  have f: "inj_on f (dom G)" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct1])
  have g: "inj_on g (dom H)" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct1])
  show "u = v" using u v eq f g unfolding ri_refs_def
    by (cases u; cases v) (auto dest: inj_onD)
qed

lemma ri_iso_ref_bij:
  assumes i: "ri_world_iso G H J L f g"
  shows "bij_betw (ri_iso_ref f g) (ri_refs G H) (ri_refs J L)"
  unfolding bij_betw_def by (rule conjI, rule ri_iso_ref_inj, fact i, rule ri_iso_ref_image, fact i)

lemma ri_iso_ref_kind:
  assumes i: "ri_world_iso G H J L f g" and u: "u \<in> ri_refs G H"
  shows "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u"
proof (cases u)
  case (RIPublic a)
  have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
  note preserves = ri_world_iso_parts(3)[OF i]
  show ?thesis unfolding RIPublic ri_iso_ref.simps ri_ref_kind.simps
    by (rule bspec, fact preserves, fact a)
next
  case (RIHandle h)
  have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
  note preserves = ri_world_iso_parts(4)[OF i]
  show ?thesis unfolding RIHandle ri_iso_ref.simps ri_ref_kind.simps
    by (rule bspec, fact preserves, fact h)
qed

lemma ri_world_iso_world:
  assumes i: "ri_world_iso G H J L f g" and w: "ri_world_wf G H T"
  shows "ri_world_wf J L T"
proof -
  have f: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have g: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have fj: "finite (f ` dom G)" by (rule finite_imageI, rule ri_world_finite_parts(1), fact w)
  have fl: "finite (g ` dom H)" by (rule finite_imageI, rule ri_world_finite_parts(2), fact w)
  show ?thesis unfolding ri_world_wf_def
    by (rule conjI, fact fj[unfolded f], rule conjI, fact fl[unfolded g], rule ri_world_finite_parts(3), fact w)
qed

lemma ri_world_iso_comp:
  assumes i: "ri_world_iso G H J L f g" and j: "ri_world_iso J L B C f' g'"
  shows "ri_world_iso G H B C (f' \<circ> f) (g' \<circ> g)"
proof -
  have fb: "bij_betw (f' \<circ> f) (dom G) (dom B)"
    by (rule bij_betw_trans, rule ri_world_iso_parts(1), fact i, rule ri_world_iso_parts(1), fact j)
  have gb: "bij_betw (g' \<circ> g) (dom H) (dom C)"
    by (rule bij_betw_trans, rule ri_world_iso_parts(2), fact i, rule ri_world_iso_parts(2), fact j)
  have f: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have g: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have n: "\<forall>a\<in>dom G. B ((f' \<circ> f) a) = G a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom G"
    have m: "f a \<in> f ` dom G" by (rule imageI, fact a)
    have at: "B (f' (f a)) = J (f a)" by (rule bspec, rule ri_world_iso_parts(3), fact j, fact m[unfolded f])
    have old: "J (f a) = G a" by (rule bspec, rule ri_world_iso_parts(3), fact i, fact a)
    show "B ((f' \<circ> f) a) = G a" unfolding comp_apply by (rule trans, fact at, fact old)
  qed
  have h: "\<forall>a\<in>dom H. C ((g' \<circ> g) a) = H a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom H"
    have m: "g a \<in> g ` dom H" by (rule imageI, fact a)
    have at: "C (g' (g a)) = L (g a)" by (rule bspec, rule ri_world_iso_parts(4), fact j, fact m[unfolded g])
    have old: "L (g a) = H a" by (rule bspec, rule ri_world_iso_parts(4), fact i, fact a)
    show "C ((g' \<circ> g) a) = H a" unfolding comp_apply by (rule trans, fact at, fact old)
  qed
  show ?thesis unfolding ri_world_iso_def by (rule conjI, fact fb, rule conjI, fact gb, rule conjI, fact n, fact h)
qed


lemma ri_iso_inverse_declaration:
  assumes b: "bij_betw f (dom A) (dom B)"
    and dec: "\<forall>a\<in>dom A. B (f a) = A a"
  shows "\<forall>b\<in>dom B. A (inv_into (dom A) f b) = B b"
proof (rule ballI)
  fix b assume bmem: "b \<in> dom B"
  have image: "f ` dom A = dom B" by (fact b[unfolded bij_betw_def, THEN conjunct2])
  have inj: "inj_on f (dom A)" by (fact b[unfolded bij_betw_def, THEN conjunct1])
  have mem: "b \<in> f ` dom A" by (fact bmem[unfolded image[symmetric]])
  from mem obtain a where a: "a \<in> dom A" and at: "b = f a" by (elim imageE)
  have inv: "inv_into (dom A) f (f a) = a" by (rule inv_into_f_f, fact inj, fact a)
  have k: "B (f a) = A a" by (rule bspec, fact dec, fact a)
  show "A (inv_into (dom A) f b) = B b" unfolding at inv by (rule sym, fact k)
qed

lemma ri_world_iso_inverse:
  assumes i: "ri_world_iso G H J L f g"
  shows "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)"
  unfolding ri_world_iso_def
  by (rule conjI, rule bij_betw_inv_into, fact ri_world_iso_parts(1)[OF i],
      rule conjI, rule bij_betw_inv_into, fact ri_world_iso_parts(2)[OF i],
      rule conjI, rule ri_iso_inverse_declaration, fact ri_world_iso_parts(1)[OF i], fact ri_world_iso_parts(3)[OF i],
      rule ri_iso_inverse_declaration, fact ri_world_iso_parts(2)[OF i], fact ri_world_iso_parts(4)[OF i])

lemma ri_iso_ref_inverse:
  assumes i: "ri_world_iso G H J L f g" and u: "u \<in> ri_refs G H"
  shows "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g u) = u"
proof (cases u)
  case (RIPublic a)
  have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
  have inj: "inj_on f (dom G)" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct1])
  have inv: "inv_into (dom G) f (f a) = a" by (rule inv_into_f_f, fact inj, fact a)
  show ?thesis unfolding RIPublic ri_iso_ref.simps inv by (rule refl)
next
  case (RIHandle h)
  have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
  have inj: "inj_on g (dom H)" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct1])
  have inv: "inv_into (dom H) g (g h) = h" by (rule inv_into_f_f, fact inj, fact h)
  show ?thesis unfolding RIHandle ri_iso_ref.simps inv by (rule refl)
qed

end
