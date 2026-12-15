theory RI_Handle_Worlds
  imports RI_Boundary_Record_Decomposition
begin

text \<open>FV157 Refs and Ref-Realization. Charts are total HOL functions
but all constraints and comparisons are on the declared handle domain.
The handle sort is disjoint from names and value variables. No new
process syntax, SC or reduction rule is introduced.\<close>
type_synonym 'd ri_hctx = "ri_handle \<Rightarrow> 'd ri_kind option"
type_synonym ri_chart = "ri_handle \<Rightarrow> ri_name"
datatype ri_reference = RIPublic ri_name | RIHandle ri_handle

definition ri_world_wf :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
  "ri_world_wf G H T \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and> finite (dom T)"

definition ri_refs :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_reference set" where
  "ri_refs G H = RIPublic ` dom G \<union> RIHandle ` dom H"

fun ri_ref_kind :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind option" where
  "ri_ref_kind G H (RIPublic a) = G a"
| "ri_ref_kind G H (RIHandle h) = H h"

definition ri_refs_kind where
  "ri_refs_kind G H K = {u. ri_ref_kind G H u = Some K}"

fun ri_realize_ref :: "ri_chart \<Rightarrow> ri_reference \<Rightarrow> ri_name" where
  "ri_realize_ref c (RIPublic a) = a"
| "ri_realize_ref c (RIHandle h) = c h"

definition ri_chart_ok :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_chart \<Rightarrow> bool" where
  "ri_chart_ok G H c \<longleftrightarrow> inj_on c (dom H) \<and> c ` dom H \<inter> dom G = {}"

text \<open>Concrete union Gamma,c_*H, with an inverse used only on the
chart image. Outside the public and handle coordinates it is undefined.\<close>
definition ri_chart_env :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_chart \<Rightarrow> 'd ri_nctx" where
  "ri_chart_env G H c a = (if a \<in> dom G then G a
    else if a \<in> c ` dom H then H (inv_into (dom H) c a) else None)"

lemma ri_refs_declared:
  "u \<in> ri_refs G H \<longleftrightarrow> ri_ref_kind G H u \<noteq> None"
  by (cases u) (auto simp: ri_refs_def dom_def)

lemma ri_chart_public_at:
  assumes a: "a \<in> dom G"
  shows "ri_chart_env G H c a = G a"
  using a unfolding ri_chart_env_def by simp

lemma ri_chart_handle_at:
  assumes ok: "ri_chart_ok G H c" and h: "h \<in> dom H"
  shows "ri_chart_env G H c (c h) = H h"
proof -
  have inj: "inj_on c (dom H)" by (fact ok[unfolded ri_chart_ok_def, THEN conjunct1])
  have dis: "c ` dom H \<inter> dom G = {}" by (fact ok[unfolded ri_chart_ok_def, THEN conjunct2])
  have im: "c h \<in> c ` dom H" by (rule imageI, rule h)
  have absent: "c h \<notin> dom G" using dis im by auto
  have inv: "inv_into (dom H) c (c h) = h" by (rule inv_into_f_f, rule inj, rule h)
  show ?thesis unfolding ri_chart_env_def by (simp only: absent im if_True if_False inv)
qed

lemma ri_chart_env_dom:
  "dom (ri_chart_env G H c) = dom G \<union> c ` dom H"
proof (rule set_eqI)
  fix a
  show "(a \<in> dom (ri_chart_env G H c)) = (a \<in> dom G \<union> c ` dom H)"
  proof (cases "a \<in> dom G")
    case True
    then show ?thesis unfolding ri_chart_env_def by (simp add: dom_def)
  next
    case False
    note absent = False
    show ?thesis
    proof (cases "a \<in> c ` dom H")
      case True
      have mem: "inv_into (dom H) c a \<in> dom H" by (rule inv_into_into, rule True)
      show ?thesis using mem True absent unfolding ri_chart_env_def by (simp add: dom_def)
    next
      case False
      then show ?thesis using absent unfolding ri_chart_env_def by (simp add: dom_def)
    qed
  qed
qed

lemma ri_chart_env_finite:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
  shows "finite (dom (ri_chart_env G H c))"
  unfolding ri_chart_env_dom using fg fh by simp

lemma ri_chart_ref_at:
  assumes ok: "ri_chart_ok G H c" and mem: "u \<in> ri_refs G H"
  shows "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
  using mem
proof (cases u)
  case (RIPublic a)
  have a: "a \<in> dom G" using mem unfolding RIPublic ri_refs_def by auto
  show ?thesis unfolding RIPublic ri_realize_ref.simps ri_ref_kind.simps by (rule ri_chart_public_at, rule a)
next
  case (RIHandle h)
  have h: "h \<in> dom H" using mem unfolding RIHandle ri_refs_def by auto
  show ?thesis unfolding RIHandle ri_realize_ref.simps ri_ref_kind.simps by (rule ri_chart_handle_at, rule ok, rule h)
qed

lemma ri_chart_ref_image:
  "ri_realize_ref c ` ri_refs G H = dom (ri_chart_env G H c)"
  unfolding ri_refs_def ri_chart_env_dom by (simp add: image_Un image_image comp_def)

lemma ri_chart_ref_inj:
  assumes ok: "ri_chart_ok G H c"
  shows "inj_on (ri_realize_ref c) (ri_refs G H)"
proof (rule inj_onI)
  fix u v assume u: "u \<in> ri_refs G H" and v: "v \<in> ri_refs G H"
    and eq: "ri_realize_ref c u = ri_realize_ref c v"
  have inj: "inj_on c (dom H)" by (fact ok[unfolded ri_chart_ok_def, THEN conjunct1])
  have dis: "c ` dom H \<inter> dom G = {}" by (fact ok[unfolded ri_chart_ok_def, THEN conjunct2])
  show "u = v" using u v eq dis inj unfolding ri_refs_def
    by (cases u; cases v) (auto dest: inj_onD)
qed

lemma ri_chart_ref_bij:
  assumes ok: "ri_chart_ok G H c"
  shows "bij_betw (ri_realize_ref c) (ri_refs G H) (dom (ri_chart_env G H c))"
  unfolding bij_betw_def by (rule conjI, rule ri_chart_ref_inj, rule ok, rule ri_chart_ref_image)

lemma ri_finite_fresh_chart_names:
  fixes R :: "'r set" and F :: "ri_name set"
  assumes fin: "finite R" and ff: "finite F"
  shows "\<exists>z :: 'r \<Rightarrow> ri_name. inj_on z R \<and> z ` R \<inter> F = {}"
  using fin
proof (induction R rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="\<lambda>_. undefined"], simp add: inj_on_def)
next
  case (insert r R)
  obtain z :: "'r \<Rightarrow> ri_name" where inj: "inj_on z R" and fr: "z ` R \<inter> F = {}"
    using insert.IH by (elim exE conjE)
  have fi: "finite (z ` R)" by (rule finite_imageI, rule insert.hyps(1))
  have forb: "finite (atom ` (F \<union> z ` R))" using ff fi by simp
  obtain y :: ri_name where fresh: "atom y \<notin> atom ` (F \<union> z ` R)"
    by (rule obtain_at_base[OF forb])
  have y: "y \<notin> F" "y \<notin> z ` R" using fresh by auto
  have r: "r \<notin> R" by (rule insert.hyps(2))
  let ?z = "z(r := y)"
  have ij: "inj_on ?z (insert r R)"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> insert r R" and b: "b \<in> insert r R" and eq: "?z a = ?z b"
    show "a = b"
    proof (cases "a = r")
      case True
      show ?thesis
      proof (cases "b = r")
        case True with \<open>a = r\<close> show ?thesis by simp
      next
        case False
        have br: "b \<in> R" using b False by simp
        have ea: "?z a = y" using \<open>a = r\<close> by simp
        have eb: "?z b = z b" using False by simp
        have same: "y = z b" by (rule eq[unfolded ea eb])
        have mem: "z b \<in> z ` R" by (rule imageI, rule br)
        have "y \<in> z ` R" by (subst same, rule mem)
        with y(2) show ?thesis by contradiction
      qed
    next
      case False
      have ar: "a \<in> R" using a False by simp
      have ea: "?z a = z a" using False by simp
      show ?thesis
      proof (cases "b = r")
        case True
        have eb: "?z b = y" using True by simp
        have same: "z a = y" by (rule eq[unfolded ea eb])
        have mem: "z a \<in> z ` R" by (rule imageI, rule ar)
        have "y \<in> z ` R" by (subst same[symmetric], rule mem)
        with y(2) show ?thesis by contradiction
      next
        case False
        have br: "b \<in> R" using b False by simp
        have eb: "?z b = z b" using False by simp
        have same: "z a = z b" by (rule eq[unfolded ea eb])
        show ?thesis by (rule inj_onD, rule inj, rule same, rule ar, rule br)
      qed
    qed
  qed
  have tail: "?z ` R = z ` R"
  proof (rule image_cong, rule refl)
    fix a assume a: "a \<in> R"
    have ne: "a \<noteq> r" using a r by auto
    show "?z a = z a" using ne by simp
  qed
  have im: "?z ` insert r R = insert y (z ` R)"
    by (simp only: image_insert fun_upd_same tail)
  have dis: "?z ` insert r R \<inter> F = {}" unfolding im using fr y(1) by auto
  show ?case by (rule exI[where x="?z"], rule conjI, rule ij, rule dis)
qed

lemma ri_chart_exists:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
  shows "\<exists>c. ri_chart_ok G H c"
  unfolding ri_chart_ok_def by (rule ri_finite_fresh_chart_names, rule fh, rule fg)

lemma ri_chart_fresh_decl:
  assumes ok: "ri_chart_ok G H c" and fr: "m \<notin> dom (ri_chart_env G H c)"
  shows "m \<notin> dom G" and "m \<notin> c ` dom H"
  using fr unfolding ri_chart_env_dom by auto

end
