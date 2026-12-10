theory RI_Dimensions
  imports RI_Atoms
  DIM2_Abstract_Grade
begin

datatype 'd ri_kind = RINameKind | RIValueKind "'d ri_dim"
type_synonym 'd ri_nctx = "ri_name \<Rightarrow> 'd ri_kind option"
type_synonym 'd ri_vctx = "ri_vvar \<Rightarrow> 'd ri_dim option"

definition ri_typed_map :: "'d ri_nctx \<Rightarrow> 'd ri_nctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> bool" where
  "ri_typed_map G H g \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and>
     (\<forall>a K. G a = Some K \<longrightarrow> H (g a) = Some K)"

lemma ri_typed_map_kind:
  "ri_typed_map G H g \<Longrightarrow> G a = Some K \<Longrightarrow> H (g a) = Some K"
  unfolding ri_typed_map_def by blast
lemma ri_typed_map_id: "finite (dom G) \<Longrightarrow> ri_typed_map G G id"
  unfolding ri_typed_map_def by simp
lemma ri_typed_map_comp:
  assumes "ri_typed_map G H g" "ri_typed_map H J h"
  shows "ri_typed_map G J (h \<circ> g)"
  using assms unfolding ri_typed_map_def by auto

end
