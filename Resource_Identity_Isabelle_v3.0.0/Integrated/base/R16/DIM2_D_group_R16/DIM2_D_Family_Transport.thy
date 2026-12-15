theory DIM2_D_Family_Transport
  imports DIM2_D_NWSS_Replay DIM2_Free_Grade_Checks
begin

section \<open>Full old-coordinate family quantification on the shared configuration type\<close>

text \<open>This is an actual bijection on all context-indexed families. The
  process and configuration types in this file are deliberately shared with
  the transported presentation. This is not a map from a separately generated
  legacy Nominal2 datatype.\<close>

type_synonym 'b dim2_d_vector_nwss_family =
  "(ri_name \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow>
   (ri_handle \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow>
   (ri_vvar \<Rightarrow> 'b dim2_old_dim option) \<Rightarrow>
   'b dim2_free_grade ri_conf_class \<Rightarrow>
   'b dim2_free_grade ri_conf_class \<Rightarrow> bool"

definition dim2_d_lift_family :: "'b dim2_d_vector_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family" where
  "dim2_d_lift_family R G H T X Y =
    R (dim2_d_decode_kctx G) (dim2_d_decode_kctx H) (dim2_d_decode_vctx T) X Y"
definition dim2_d_unlift_family :: "'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_d_vector_nwss_family" where
  "dim2_d_unlift_family R G H T X Y =
    R (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
lemma dim2_d_lift_unlift [simp]: "dim2_d_lift_family (dim2_d_unlift_family R) = R"
  by (intro ext) (simp only: dim2_d_lift_family_def dim2_d_unlift_family_def
      dim2_d_kctx_encode_decode dim2_d_vctx_encode_decode)
lemma dim2_d_unlift_lift [simp]: "dim2_d_unlift_family (dim2_d_lift_family R) = R"
  by (intro ext) (simp only: dim2_d_lift_family_def dim2_d_unlift_family_def
      dim2_d_kctx_decode_encode dim2_d_vctx_decode_encode)
lemma dim2_d_lift_at [simp]:
  "dim2_d_lift_family R (dim2_d_encode_kctx G) (dim2_d_encode_kctx H)
      (dim2_d_encode_vctx T) X Y = R G H T X Y"
  by (simp only: dim2_d_lift_family_def dim2_d_kctx_decode_encode dim2_d_vctx_decode_encode)
lemma dim2_d_family_bij: "bij (dim2_d_lift_family :: 'b dim2_d_vector_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family)"
proof (rule bijI)
  show "inj (dim2_d_lift_family :: 'b dim2_d_vector_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family)"
  proof (rule injI)
    fix R S :: "'b dim2_d_vector_nwss_family"
    assume eq: "dim2_d_lift_family R = dim2_d_lift_family S"
    have "dim2_d_unlift_family (dim2_d_lift_family R) = dim2_d_unlift_family (dim2_d_lift_family S)"
      by (rule arg_cong[OF eq])
    then show "R = S" by (simp only: dim2_d_unlift_lift)
  qed
  show "surj (dim2_d_lift_family :: 'b dim2_d_vector_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family)"
    unfolding surj_def
  proof (rule allI)
    fix S :: "'b dim2_free_grade ri_nwss_family"
    show "\<exists>R. S = dim2_d_lift_family R"
      by (rule exI[where x="dim2_d_unlift_family S"]) simp
  qed
qed

text \<open>The carrier, symmetry and all nine obligations are quantified over
  the full old vector contexts, not over an image chosen for a particular
  initial process. The independently replayed semantic operations are used
  in the obligations.\<close>
definition dim2_d_vector_nwss :: "ri_discipline \<Rightarrow> 'b dim2_d_vector_nwss_family \<Rightarrow> bool" where
  "dim2_d_vector_nwss k R \<longleftrightarrow>
    (\<forall>G H T X Y. R G H T X Y \<longrightarrow>
      X \<in> dim2_d_config_carrier (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) \<and>
      Y \<in> dim2_d_config_carrier (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) \<and>
      R G H T Y X \<and>
      dim2_d_nwss_obligations k (dim2_d_lift_family R)
        (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y)"

lemma dim2_d_vector_nwss_transport:
  "dim2_d_vector_nwss k R \<longleftrightarrow> dim2_d_nwss k (dim2_d_lift_family R)"
proof (rule iffI)
  assume old: "dim2_d_vector_nwss k R"
  show "dim2_d_nwss k (dim2_d_lift_family R)"
    unfolding dim2_d_nwss_def
  proof (intro allI impI)
    fix G H T X Y
    assume pair: "dim2_d_lift_family R G H T X Y"
    let ?g = "dim2_d_decode_kctx G"
    let ?h = "dim2_d_decode_kctx H"
    let ?t = "dim2_d_decode_vctx T"
    have p: "R ?g ?h ?t X Y" using pair unfolding dim2_d_lift_family_def .
    have at: "X \<in> dim2_d_config_carrier (dim2_d_encode_kctx ?g) (dim2_d_encode_kctx ?h) (dim2_d_encode_vctx ?t) \<and>
      Y \<in> dim2_d_config_carrier (dim2_d_encode_kctx ?g) (dim2_d_encode_kctx ?h) (dim2_d_encode_vctx ?t) \<and>
      R ?g ?h ?t Y X \<and>
      dim2_d_nwss_obligations k (dim2_d_lift_family R)
        (dim2_d_encode_kctx ?g) (dim2_d_encode_kctx ?h) (dim2_d_encode_vctx ?t) X Y"
      by (rule old[unfolded dim2_d_vector_nwss_def, rule_format, OF p])
    show "X \<in> dim2_d_config_carrier G H T \<and> Y \<in> dim2_d_config_carrier G H T \<and>
      dim2_d_lift_family R G H T Y X \<and> dim2_d_nwss_obligations k (dim2_d_lift_family R) G H T X Y"
      using at by (simp only: dim2_d_kctx_encode_decode dim2_d_vctx_encode_decode dim2_d_lift_family_def)
  qed
next
  assume new: "dim2_d_nwss k (dim2_d_lift_family R)"
  show "dim2_d_vector_nwss k R"
    unfolding dim2_d_vector_nwss_def
  proof (intro allI impI)
    fix G H T X Y
    assume pair: "R G H T X Y"
    let ?g = "dim2_d_encode_kctx G"
    let ?h = "dim2_d_encode_kctx H"
    let ?t = "dim2_d_encode_vctx T"
    have p: "dim2_d_lift_family R ?g ?h ?t X Y" using pair by (simp only: dim2_d_lift_at)
    have at: "X \<in> dim2_d_config_carrier ?g ?h ?t \<and> Y \<in> dim2_d_config_carrier ?g ?h ?t \<and>
      dim2_d_lift_family R ?g ?h ?t Y X \<and> dim2_d_nwss_obligations k (dim2_d_lift_family R) ?g ?h ?t X Y"
      by (rule new[unfolded dim2_d_nwss_def, rule_format, OF p])
    show "X \<in> dim2_d_config_carrier ?g ?h ?t \<and> Y \<in> dim2_d_config_carrier ?g ?h ?t \<and>
      R G H T Y X \<and> dim2_d_nwss_obligations k (dim2_d_lift_family R) ?g ?h ?t X Y"
      using at by (simp only: dim2_d_lift_at)
  qed
qed

lemma dim2_d_vector_nwss_current:
  "dim2_d_vector_nwss k R \<longleftrightarrow> ri_nwss k (dim2_d_lift_family R)"
  unfolding dim2_d_vector_nwss_transport dim2_d_nwss_eq by (rule refl)

definition dim2_d_vector_nwss_equiv where
  "dim2_d_vector_nwss_equiv k G H T X Y \<longleftrightarrow>
    (\<exists>R. dim2_d_vector_nwss k R \<and> R G H T X Y)"

lemma dim2_d_vector_nwss_equiv_transport:
  "dim2_d_vector_nwss_equiv k G H T X Y \<longleftrightarrow>
    ri_nwss_equiv k (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
proof (rule iffI)
  assume h: "dim2_d_vector_nwss_equiv k G H T X Y"
  from h obtain R where n: "dim2_d_vector_nwss k R" and r: "R G H T X Y"
    unfolding dim2_d_vector_nwss_equiv_def by (elim exE conjE)
  have nw: "ri_nwss k (dim2_d_lift_family R)" by (rule dim2_d_vector_nwss_current[THEN iffD1, OF n])
  have rel: "dim2_d_lift_family R (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
    using r by (simp only: dim2_d_lift_at)
  show "ri_nwss_equiv k (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
    by (rule ri_nwss_equiv_greatest[OF nw rel])
next
  assume h: "ri_nwss_equiv k (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
  from h obtain S where nw: "ri_nwss k S" and r: "S (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
    unfolding ri_nwss_equiv_iff by (elim exE conjE)
  have n: "dim2_d_vector_nwss k (dim2_d_unlift_family S)"
    by (rule dim2_d_vector_nwss_current[THEN iffD2]) (simp only: dim2_d_lift_unlift nw)
  have rel: "dim2_d_unlift_family S G H T X Y" using r unfolding dim2_d_unlift_family_def .
  show "dim2_d_vector_nwss_equiv k G H T X Y"
    unfolding dim2_d_vector_nwss_equiv_def
    by (rule exI[where x="dim2_d_unlift_family S"], rule conjI[OF n rel])
qed

section \<open>Root full abstraction in the independently replayed presentation\<close>

theorem dim2_d_replayed_root_fa:
  fixes G :: "'b dim2_free_grade ri_nctx"
  shows "dim2_d_weak_equiv k True G T P Q \<longleftrightarrow> dim2_d_root_nwss k G T P Q"
  unfolding dim2_d_weak_equiv_eq dim2_d_root_nwss_eq by (rule ri_root_full_abstraction)

text \<open>The theorem ranges over the entire vector group for a HOL base
  type, and both disciplines. The singleton group result remains a separate
  already-checked specialization. For an arbitrary subset B of a larger
  base type, this is not a claim about observers outside the restricted
  carrier.\<close>

end
