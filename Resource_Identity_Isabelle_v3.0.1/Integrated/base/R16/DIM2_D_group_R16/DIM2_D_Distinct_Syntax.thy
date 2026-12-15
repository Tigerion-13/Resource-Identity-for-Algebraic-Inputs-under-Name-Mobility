theory DIM2_D_Distinct_Syntax
  imports DIM2_D_Transport_Checks
begin

text \<open>Separate legacy nominal datatype, using the independently restored
  vector Kind. The ten constructors and binder scopes are those of the
  snapshot Calculus/RI_Process_Syntax.thy. No raw representative is chosen.\<close>

instantiation dim2_old_dim :: (type) pt
begin
  definition "p \<bullet> (D :: 'a dim2_old_dim) = D"
  instance by standard (simp_all add: permute_dim2_old_dim_def)
end
instance dim2_old_dim :: (type) pure
  by standard (rule permute_dim2_old_dim_def)

instantiation dim2_d_old_kind :: (type) pt
begin
  definition "p \<bullet> (K :: 'a dim2_d_old_kind) = K"
  instance by standard (simp_all add: permute_dim2_d_old_kind_def)
end
instance dim2_d_old_kind :: (type) pure
  by standard (rule permute_dim2_d_old_kind_def)

nominal_datatype 'b dim2_dx_proc =
    DXZero
  | DXPar "'b dim2_dx_proc" "'b dim2_dx_proc"
  | DXRep "'b dim2_dx_proc"
  | DXNew n::ri_name "'b dim2_d_old_kind" body::"'b dim2_dx_proc" binds n in body
  | DXNIn ri_name n::ri_name "'b dim2_d_old_kind" body::"'b dim2_dx_proc" binds n in body
  | DXNOut ri_name ri_name
  | DXVIn ri_input x::ri_vvar body::"'b dim2_dx_proc" binds x in body
  | DXVOut ri_name ri_value_expression
  | DXNGuard ri_ncond "'b dim2_dx_proc"
  | DXVGuard ri_vcond "'b dim2_dx_proc"

inductive dim2_dx_graph :: "'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  GZero: "dim2_dx_graph DXZero RIPZero"
| GPar: "dim2_dx_graph P A \<Longrightarrow> dim2_dx_graph Q B \<Longrightarrow>
    dim2_dx_graph (DXPar P Q) (RIPPar A B)"
| GRep: "dim2_dx_graph P A \<Longrightarrow> dim2_dx_graph (DXRep P) (RIPRep A)"
| GNew: "dim2_dx_graph P A \<Longrightarrow>
    dim2_dx_graph (DXNew n K P) (RIPNew n (dim2_d_encode_kind K) A)"
| GNIn: "dim2_dx_graph P A \<Longrightarrow>
    dim2_dx_graph (DXNIn a n K P) (RIPNIn a n (dim2_d_encode_kind K) A)"
| GNOut: "dim2_dx_graph (DXNOut a b) (RIPNOut a b)"
| GVIn: "dim2_dx_graph P A \<Longrightarrow> dim2_dx_graph (DXVIn e x P) (RIPVIn e x A)"
| GVOut: "dim2_dx_graph (DXVOut a v) (RIPVOut a v)"
| GNGuard: "dim2_dx_graph P A \<Longrightarrow> dim2_dx_graph (DXNGuard c P) (RIPNGuard c A)"
| GVGuard: "dim2_dx_graph P A \<Longrightarrow> dim2_dx_graph (DXVGuard c P) (RIPVGuard c A)"

lemma dim2_dx_graph_perm:
  assumes r: "dim2_dx_graph P A"
  shows "dim2_dx_graph (p \<bullet> P) (p \<bullet> A)"
  using r by (induction rule: dim2_dx_graph.induct)
    (auto simp: dim2_dx_proc.perm_simps ri_proc.perm_simps permute_pure intro: dim2_dx_graph.intros)

lemma dim2_dx_graph_support:
  assumes r: "dim2_dx_graph P A"
  shows "supp P = supp A"
  using r by (induction rule: dim2_dx_graph.induct)
    (simp_all add: dim2_dx_proc.supp ri_proc.supp pure_supp)

lemma dim2_dx_graph_fresh:
  "dim2_dx_graph P A \<Longrightarrow> a \<sharp> P \<longleftrightarrow> a \<sharp> A"
  by (simp only: fresh_def dim2_dx_graph_support)

lemma dim2_dx_graph_left_total:
  fixes P :: "'b::fs dim2_dx_proc"
  shows "\<exists>A. dim2_dx_graph P A"
  by (nominal_induct P rule: dim2_dx_proc.strong_induct)
    (meson dim2_dx_graph.intros)+

lemma dim2_dx_graph_right_total:
  fixes A :: "'b::fs dim2_free_grade ri_proc"
  shows "\<exists>P. dim2_dx_graph P A"
  by (nominal_induct A rule: ri_proc.strong_induct)
    (metis dim2_dx_graph.intros dim2_d_kind_encode_decode)+

text \<open>Binder alignment uses the actual alpha equality (Abs1_eq_iff),
  not equality of binder names. In the unequal case the same swap is applied
  to both bodies; support preservation transports the freshness premise.\<close>

lemma dim2_dx_align_right:
  fixes a b :: "'n::Nominal2_Base.at"
  assumes u: "\<And>Z. dim2_dx_graph P Z \<Longrightarrow> A = Z"
    and r: "dim2_dx_graph Q B"
    and eq: "(a=b \<and> P=Q) \<or> (a\<noteq>b \<and> P=(atom a \<rightleftharpoons> atom b) \<bullet> Q \<and> atom a \<sharp> Q)"
  shows "(a=b \<and> A=B) \<or> (a\<noteq>b \<and> A=(atom a \<rightleftharpoons> atom b) \<bullet> B \<and> atom a \<sharp> B)"
  using eq
proof (elim disjE conjE)
  assume ab: "a=b" and pq: "P=Q"
  have r': "dim2_dx_graph P B" using r by (simp only: pq)
  have "A=B" by (rule u[OF r'])
  with ab show ?thesis by blast
next
  assume ab: "a\<noteq>b" and pq: "P=(atom a \<rightleftharpoons> atom b) \<bullet> Q" and fr: "atom a \<sharp> Q"
  have moved0: "dim2_dx_graph ((atom a \<rightleftharpoons> atom b) \<bullet> Q)
      ((atom a \<rightleftharpoons> atom b) \<bullet> B)"
    by (rule dim2_dx_graph_perm[OF r])
  have moved: "dim2_dx_graph P ((atom a \<rightleftharpoons> atom b) \<bullet> B)"
    using moved0 by (simp only: pq)
  have aeq: "A=(atom a \<rightleftharpoons> atom b) \<bullet> B" by (rule u[OF moved])
  have f: "atom a \<sharp> B"
    by (rule dim2_dx_graph_fresh[OF r, THEN iffD1], rule fr)
  show ?thesis using ab aeq f by blast
qed

lemma dim2_dx_align_left:
  fixes a b :: "'n::Nominal2_Base.at"
  assumes u: "\<And>Z. dim2_dx_graph Z A \<Longrightarrow> P = Z"
    and r: "dim2_dx_graph Q B"
    and eq: "(a=b \<and> A=B) \<or> (a\<noteq>b \<and> A=(atom a \<rightleftharpoons> atom b) \<bullet> B \<and> atom a \<sharp> B)"
  shows "(a=b \<and> P=Q) \<or> (a\<noteq>b \<and> P=(atom a \<rightleftharpoons> atom b) \<bullet> Q \<and> atom a \<sharp> Q)"
  using eq
proof (elim disjE conjE)
  assume ab: "a=b" and pq: "A=B"
  have r': "dim2_dx_graph Q A" using r by (simp only: pq)
  have "P=Q" by (rule u[OF r'])
  with ab show ?thesis by blast
next
  assume ab: "a\<noteq>b" and pq: "A=(atom a \<rightleftharpoons> atom b) \<bullet> B" and fr: "atom a \<sharp> B"
  have moved0: "dim2_dx_graph ((atom a \<rightleftharpoons> atom b) \<bullet> Q)
      ((atom a \<rightleftharpoons> atom b) \<bullet> B)"
    by (rule dim2_dx_graph_perm[OF r])
  have moved: "dim2_dx_graph ((atom a \<rightleftharpoons> atom b) \<bullet> Q) A"
    using moved0 by (simp only: pq)
  have aeq: "P=(atom a \<rightleftharpoons> atom b) \<bullet> Q" by (rule u[OF moved])
  have f: "atom a \<sharp> Q"
    by (rule dim2_dx_graph_fresh[OF r, THEN iffD2], rule fr)
  show ?thesis using ab aeq f by blast
qed

lemma dim2_dx_kind_encode_inj_iff [simp]:
  "(dim2_d_encode_kind K = dim2_d_encode_kind L) \<longleftrightarrow> K=L"
  using dim2_d_kind_bij unfolding bij_def inj_on_def by blast

lemma dim2_dx_graph_right_unique:
  assumes r: "dim2_dx_graph P A" and t: "dim2_dx_graph P Z"
  shows "A=Z"
  using r t
proof (induction arbitrary: Z rule: dim2_dx_graph.induct)
  case GZero
  from GZero.prems show ?case
    
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GPar
  from GPar.prems show ?case
    using GPar.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GRep
  from GRep.prems show ?case
    using GRep.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case (GNew P A n K)
  from GNew.prems obtain m L Q B where eq: "DXNew n K P = DXNew m L Q"
    and r: "dim2_dx_graph Q B" and z: "Z=RIPNew m (dim2_d_encode_kind L) B"
    by (cases rule: dim2_dx_graph.cases) (auto simp: dim2_dx_proc.eq_iff)
  have alpha: "(n=m \<and> P=Q) \<or> (n\<noteq>m \<and> P=(atom n \<rightleftharpoons> atom m) \<bullet> Q \<and> atom n \<sharp> Q)"
    using eq by (simp add: dim2_dx_proc.eq_iff Abs1_eq_iff flip_def)
  have aligned: "(n=m \<and> A=B) \<or> (n\<noteq>m \<and> A=(atom n \<rightleftharpoons> atom m) \<bullet> B \<and> atom n \<sharp> B)"
    by (rule dim2_dx_align_right[OF GNew.IH r alpha])
  have kind: "K=L" using eq by (simp add: dim2_dx_proc.eq_iff)
  show ?case using aligned unfolding z kind
    by (auto simp: ri_proc.eq_iff Abs1_eq_iff flip_def)
next
  case (GNIn P A a n K)
  from GNIn.prems obtain b m L Q B where eq: "DXNIn a n K P = DXNIn b m L Q"
    and r: "dim2_dx_graph Q B" and z: "Z=RIPNIn b m (dim2_d_encode_kind L) B"
    by (cases rule: dim2_dx_graph.cases) (auto simp: dim2_dx_proc.eq_iff)
  have alpha: "(n=m \<and> P=Q) \<or> (n\<noteq>m \<and> P=(atom n \<rightleftharpoons> atom m) \<bullet> Q \<and> atom n \<sharp> Q)"
    using eq by (simp add: dim2_dx_proc.eq_iff Abs1_eq_iff flip_def)
  have aligned: "(n=m \<and> A=B) \<or> (n\<noteq>m \<and> A=(atom n \<rightleftharpoons> atom m) \<bullet> B \<and> atom n \<sharp> B)"
    by (rule dim2_dx_align_right[OF GNIn.IH r alpha])
  have kind: "K=L" using eq by (simp add: dim2_dx_proc.eq_iff)
  have subject: "a=b" using eq by (simp add: dim2_dx_proc.eq_iff)
  show ?case using aligned unfolding z kind subject
    by (auto simp: ri_proc.eq_iff Abs1_eq_iff flip_def)
next
  case GNOut
  from GNOut.prems show ?case
    
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case (GVIn P A e x)
  from GVIn.prems obtain f y Q B where eq: "DXVIn e x P = DXVIn f y Q"
    and r: "dim2_dx_graph Q B" and z: "Z=RIPVIn f y B"
    by (cases rule: dim2_dx_graph.cases) (auto simp: dim2_dx_proc.eq_iff)
  have alpha: "(x=y \<and> P=Q) \<or> (x\<noteq>y \<and> P=(atom x \<rightleftharpoons> atom y) \<bullet> Q \<and> atom x \<sharp> Q)"
    using eq by (simp add: dim2_dx_proc.eq_iff Abs1_eq_iff flip_def)
  have aligned: "(x=y \<and> A=B) \<or> (x\<noteq>y \<and> A=(atom x \<rightleftharpoons> atom y) \<bullet> B \<and> atom x \<sharp> B)"
    by (rule dim2_dx_align_right[OF GVIn.IH r alpha])
  have subject: "e=f" using eq by (simp add: dim2_dx_proc.eq_iff)
  show ?case using aligned unfolding z subject
    by (auto simp: ri_proc.eq_iff Abs1_eq_iff flip_def)
next
  case GVOut
  from GVOut.prems show ?case
    
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GNGuard
  from GNGuard.prems show ?case
    using GNGuard.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GVGuard
  from GVGuard.prems show ?case
    using GVGuard.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
qed

lemma dim2_dx_graph_left_unique:
  assumes r: "dim2_dx_graph P A" and t: "dim2_dx_graph Z A"
  shows "P=Z"
  using r t
proof (induction arbitrary: Z rule: dim2_dx_graph.induct)
  case GZero
  from GZero.prems show ?case
    
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GPar
  from GPar.prems show ?case
    using GPar.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GRep
  from GRep.prems show ?case
    using GRep.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case (GNew P A n K)
  from GNew.prems obtain m L Q B where eq: "RIPNew n (dim2_d_encode_kind K) A = RIPNew m (dim2_d_encode_kind L) B"
    and r: "dim2_dx_graph Q B" and z: "Z=DXNew m L Q"
    by (cases rule: dim2_dx_graph.cases) (auto simp: ri_proc.eq_iff)
  have alpha: "(n=m \<and> A=B) \<or> (n\<noteq>m \<and> A=(atom n \<rightleftharpoons> atom m) \<bullet> B \<and> atom n \<sharp> B)"
    using eq by (simp add: ri_proc.eq_iff Abs1_eq_iff flip_def)
  have aligned: "(n=m \<and> P=Q) \<or> (n\<noteq>m \<and> P=(atom n \<rightleftharpoons> atom m) \<bullet> Q \<and> atom n \<sharp> Q)"
    by (rule dim2_dx_align_left[OF GNew.IH r alpha])
  have kind: "K=L" using eq by (simp add: ri_proc.eq_iff)
  show ?case using aligned unfolding z kind
    by (auto simp: dim2_dx_proc.eq_iff Abs1_eq_iff flip_def)
next
  case (GNIn P A a n K)
  from GNIn.prems obtain b m L Q B where eq: "RIPNIn a n (dim2_d_encode_kind K) A = RIPNIn b m (dim2_d_encode_kind L) B"
    and r: "dim2_dx_graph Q B" and z: "Z=DXNIn b m L Q"
    by (cases rule: dim2_dx_graph.cases) (auto simp: ri_proc.eq_iff)
  have alpha: "(n=m \<and> A=B) \<or> (n\<noteq>m \<and> A=(atom n \<rightleftharpoons> atom m) \<bullet> B \<and> atom n \<sharp> B)"
    using eq by (simp add: ri_proc.eq_iff Abs1_eq_iff flip_def)
  have aligned: "(n=m \<and> P=Q) \<or> (n\<noteq>m \<and> P=(atom n \<rightleftharpoons> atom m) \<bullet> Q \<and> atom n \<sharp> Q)"
    by (rule dim2_dx_align_left[OF GNIn.IH r alpha])
  have kind: "K=L" using eq by (simp add: ri_proc.eq_iff)
  have subject: "a=b" using eq by (simp add: ri_proc.eq_iff)
  show ?case using aligned unfolding z kind subject
    by (auto simp: dim2_dx_proc.eq_iff Abs1_eq_iff flip_def)
next
  case GNOut
  from GNOut.prems show ?case
    
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case (GVIn P A e x)
  from GVIn.prems obtain f y Q B where eq: "RIPVIn e x A = RIPVIn f y B"
    and r: "dim2_dx_graph Q B" and z: "Z=DXVIn f y Q"
    by (cases rule: dim2_dx_graph.cases) (auto simp: ri_proc.eq_iff)
  have alpha: "(x=y \<and> A=B) \<or> (x\<noteq>y \<and> A=(atom x \<rightleftharpoons> atom y) \<bullet> B \<and> atom x \<sharp> B)"
    using eq by (simp add: ri_proc.eq_iff Abs1_eq_iff flip_def)
  have aligned: "(x=y \<and> P=Q) \<or> (x\<noteq>y \<and> P=(atom x \<rightleftharpoons> atom y) \<bullet> Q \<and> atom x \<sharp> Q)"
    by (rule dim2_dx_align_left[OF GVIn.IH r alpha])
  have subject: "e=f" using eq by (simp add: ri_proc.eq_iff)
  show ?case using aligned unfolding z subject
    by (auto simp: dim2_dx_proc.eq_iff Abs1_eq_iff flip_def)
next
  case GVOut
  from GVOut.prems show ?case
    
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GNGuard
  from GNGuard.prems show ?case
    using GNGuard.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
next
  case GVGuard
  from GVGuard.prems show ?case
    using GVGuard.IH
    by (cases rule: dim2_dx_graph.cases)
      (auto simp: dim2_dx_proc.eq_iff ri_proc.eq_iff)
qed

lemma dim2_dx_graph_bi_total [transfer_rule]: "bi_total (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool)"
  unfolding bi_total_def using dim2_dx_graph_left_total dim2_dx_graph_right_total by blast
lemma dim2_dx_graph_bi_unique [transfer_rule]: "bi_unique (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool)"
  unfolding bi_unique_def using dim2_dx_graph_left_unique dim2_dx_graph_right_unique by blast

definition dim2_dx_encode :: "'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc" where
  "dim2_dx_encode P = (THE A. dim2_dx_graph P A)"
definition dim2_dx_decode :: "'b::fs dim2_free_grade ri_proc \<Rightarrow> 'b dim2_dx_proc" where
  "dim2_dx_decode A = (THE P. dim2_dx_graph P A)"

lemma dim2_dx_encode_graph [simp]: "dim2_dx_graph P (dim2_dx_encode P)"
proof -
  obtain A where r: "dim2_dx_graph P A" using dim2_dx_graph_left_total by blast
  have "dim2_dx_encode P = A" unfolding dim2_dx_encode_def
  proof (rule the_equality)
    show "dim2_dx_graph P A" by (rule r)
  next
    fix Z
    assume z: "dim2_dx_graph P Z"
    show "Z = A" by (rule dim2_dx_graph_right_unique[OF z r])
  qed
  then show ?thesis using r by simp
qed
lemma dim2_dx_decode_graph [simp]: "dim2_dx_graph (dim2_dx_decode A) A"
proof -
  obtain P where r: "dim2_dx_graph P A" using dim2_dx_graph_right_total by blast
  have "dim2_dx_decode A = P" unfolding dim2_dx_decode_def
  proof (rule the_equality)
    show "dim2_dx_graph P A" by (rule r)
  next
    fix Z
    assume z: "dim2_dx_graph Z A"
    show "Z = P" by (rule dim2_dx_graph_left_unique[OF z r])
  qed
  then show ?thesis using r by simp
qed
lemma dim2_dx_graph_iff:
  "dim2_dx_graph P A \<longleftrightarrow> dim2_dx_encode P = A"
  using dim2_dx_graph_right_unique[OF dim2_dx_encode_graph] by auto
lemma dim2_dx_decode_encode [simp]: "dim2_dx_decode (dim2_dx_encode P) = P"
  by (rule dim2_dx_graph_left_unique[OF dim2_dx_decode_graph dim2_dx_encode_graph])
lemma dim2_dx_encode_decode [simp]: "dim2_dx_encode (dim2_dx_decode A) = A"
  by (rule dim2_dx_graph_right_unique[OF dim2_dx_encode_graph dim2_dx_decode_graph])
lemma dim2_dx_encode_bij: "bij (dim2_dx_encode :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc)"
  unfolding bij_def inj_on_def surj_def
  by (metis dim2_dx_decode_encode dim2_dx_encode_decode)
lemma dim2_dx_encode_perm:
  "dim2_dx_encode (p \<bullet> P) = p \<bullet> dim2_dx_encode P"
  by (rule dim2_dx_graph_iff[THEN iffD1], rule dim2_dx_graph_perm[OF dim2_dx_encode_graph])
lemma dim2_dx_encode_supp: "supp (dim2_dx_encode P) = supp P"
  by (rule sym, rule dim2_dx_graph_support[OF dim2_dx_encode_graph])

section \<open>Transfer primitives for the distinct syntax\<close>
definition dim2_dx_dim_rel :: "'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool" where
  "dim2_dx_dim_rel D E \<longleftrightarrow> dim2_to_grade D = E"
definition dim2_dx_kind_rel :: "'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> bool" where
  "dim2_dx_kind_rel K L \<longleftrightarrow> dim2_d_encode_kind K = L"

lemma dim2_dx_dim_total [transfer_rule]: "bi_total (dim2_dx_dim_rel :: 'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool)"
  unfolding bi_total_def dim2_dx_dim_rel_def using dim2_to_from by blast
lemma dim2_dx_dim_unique [transfer_rule]: "bi_unique (dim2_dx_dim_rel :: 'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool)"
  unfolding bi_unique_def dim2_dx_dim_rel_def using dim2_from_to by metis
lemma dim2_dx_kind_total [transfer_rule]: "bi_total (dim2_dx_kind_rel :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> bool)"
  unfolding bi_total_def dim2_dx_kind_rel_def using dim2_d_kind_encode_decode by blast
lemma dim2_dx_kind_unique [transfer_rule]: "bi_unique (dim2_dx_kind_rel :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> bool)"
  unfolding bi_unique_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_one_transfer [transfer_rule]: "dim2_dx_dim_rel dim2_old_dim_one (ri_dim_one :: 'b dim2_free_grade ri_dim)"
  unfolding dim2_dx_dim_rel_def by (rule dim2_to_grade_one)
lemma dim2_dx_mul_transfer [transfer_rule]:
  "rel_fun dim2_dx_dim_rel (rel_fun dim2_dx_dim_rel dim2_dx_dim_rel) dim2_old_dim_mul ri_dim_mul"
  unfolding rel_fun_def dim2_dx_dim_rel_def by (auto simp: dim2_to_grade_mul)
lemma dim2_dx_kind_name_transfer [transfer_rule]: "dim2_dx_kind_rel D2DName RINameKind"
  by (simp add: dim2_dx_kind_rel_def)
lemma dim2_dx_kind_value_transfer [transfer_rule]:
  "rel_fun dim2_dx_dim_rel dim2_dx_kind_rel D2DValue RIValueKind"
  by (auto simp: rel_fun_def dim2_dx_dim_rel_def dim2_dx_kind_rel_def)
lemma dim2_dx_proc_perm_transfer [transfer_rule]:
  "rel_fun (=) (rel_fun dim2_dx_graph dim2_dx_graph) permute permute"
  unfolding rel_fun_def by (auto intro: dim2_dx_graph_perm)
lemma dim2_dx_proc_support_transfer [transfer_rule]:
  "rel_fun dim2_dx_graph (=) supp supp"
  unfolding rel_fun_def by (rule allI, rule allI, rule impI, erule dim2_dx_graph_support)
lemma dim2_dx_proc_fresh_transfer [transfer_rule]:
  "rel_fun (=) (rel_fun dim2_dx_graph (=)) fresh fresh"
  unfolding rel_fun_def by (auto simp: dim2_dx_graph_fresh)

lemma dim2_dx_DXZero_transfer [transfer_rule]: "dim2_dx_graph DXZero RIPZero"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GZero)

lemma dim2_dx_DXPar_transfer [transfer_rule]: "(rel_fun dim2_dx_graph (rel_fun dim2_dx_graph dim2_dx_graph)) DXPar RIPPar"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GPar)

lemma dim2_dx_DXRep_transfer [transfer_rule]: "(rel_fun dim2_dx_graph dim2_dx_graph) DXRep RIPRep"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GRep)

lemma dim2_dx_DXNew_transfer [transfer_rule]: "(rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun dim2_dx_graph dim2_dx_graph))) DXNew RIPNew"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GNew)

lemma dim2_dx_DXNIn_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun dim2_dx_graph dim2_dx_graph)))) DXNIn RIPNIn"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GNIn)

lemma dim2_dx_DXNOut_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) dim2_dx_graph)) DXNOut RIPNOut"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GNOut)

lemma dim2_dx_DXVIn_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph dim2_dx_graph))) DXVIn RIPVIn"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GVIn)

lemma dim2_dx_DXVOut_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) dim2_dx_graph)) DXVOut RIPVOut"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GVOut)

lemma dim2_dx_DXNGuard_transfer [transfer_rule]: "(rel_fun (=) (rel_fun dim2_dx_graph dim2_dx_graph)) DXNGuard RIPNGuard"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GNGuard)

lemma dim2_dx_DXVGuard_transfer [transfer_rule]: "(rel_fun (=) (rel_fun dim2_dx_graph dim2_dx_graph)) DXVGuard RIPVGuard"
  unfolding rel_fun_def dim2_dx_kind_rel_def
  by (auto intro: dim2_dx_graph.GVGuard)

datatype 'b dim2_dx_action = DXATau
  | DXANIn ri_name ri_name "'b dim2_d_old_kind"
  | DXADemand ri_demand
  | DXAVOut ri_name ri_value_expression
  | DXANOut ri_name ri_name
  | DXABOut ri_name ri_name "'b dim2_d_old_kind"
fun dim2_dx_encode_action :: "'b dim2_dx_action \<Rightarrow> 'b dim2_free_grade ri_action" where
  "dim2_dx_encode_action DXATau = RITau"
| "dim2_dx_encode_action (DXANIn a n K) = RIANIn a n (dim2_d_encode_kind K)"
| "dim2_dx_encode_action (DXADemand d) = RIADemand d"
| "dim2_dx_encode_action (DXAVOut a v) = RIAVOut a v"
| "dim2_dx_encode_action (DXANOut a n) = RIANOut a n"
| "dim2_dx_encode_action (DXABOut a n K) = RIABOut a n (dim2_d_encode_kind K)"
fun dim2_dx_decode_action :: "'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_dx_action" where
  "dim2_dx_decode_action RITau = DXATau"
| "dim2_dx_decode_action (RIANIn a n K) = DXANIn a n (dim2_d_decode_kind K)"
| "dim2_dx_decode_action (RIADemand d) = DXADemand d"
| "dim2_dx_decode_action (RIAVOut a v) = DXAVOut a v"
| "dim2_dx_decode_action (RIANOut a n) = DXANOut a n"
| "dim2_dx_decode_action (RIABOut a n K) = DXABOut a n (dim2_d_decode_kind K)"
lemma dim2_dx_action_decode_encode [simp]: "dim2_dx_decode_action (dim2_dx_encode_action l) = l"
  by (cases l) simp_all
lemma dim2_dx_action_encode_decode [simp]: "dim2_dx_encode_action (dim2_dx_decode_action l) = l"
  by (cases l) simp_all
definition dim2_dx_action_rel where
  "dim2_dx_action_rel l m \<longleftrightarrow> dim2_dx_encode_action l = m"
lemma dim2_dx_action_total [transfer_rule]: "bi_total (dim2_dx_action_rel :: 'b dim2_dx_action \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> bool)"
  unfolding bi_total_def dim2_dx_action_rel_def using dim2_dx_action_encode_decode by blast
lemma dim2_dx_action_unique [transfer_rule]: "bi_unique (dim2_dx_action_rel :: 'b dim2_dx_action \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> bool)"
  unfolding bi_unique_def dim2_dx_action_rel_def by (metis dim2_dx_action_decode_encode)

lemma dim2_dx_DXATau_transfer [transfer_rule]: "dim2_dx_action_rel DXATau RITau"
  unfolding rel_fun_def dim2_dx_action_rel_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_DXANIn_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel dim2_dx_action_rel))) DXANIn RIANIn"
  unfolding rel_fun_def dim2_dx_action_rel_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_DXADemand_transfer [transfer_rule]: "(rel_fun (=) dim2_dx_action_rel) DXADemand RIADemand"
  unfolding rel_fun_def dim2_dx_action_rel_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_DXAVOut_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) dim2_dx_action_rel)) DXAVOut RIAVOut"
  unfolding rel_fun_def dim2_dx_action_rel_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_DXANOut_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) dim2_dx_action_rel)) DXANOut RIANOut"
  unfolding rel_fun_def dim2_dx_action_rel_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_DXABOut_transfer [transfer_rule]: "(rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel dim2_dx_action_rel))) DXABOut RIABOut"
  unfolding rel_fun_def dim2_dx_action_rel_def dim2_dx_kind_rel_def by auto

lemma dim2_dx_kind_case_transfer [transfer_rule]:
  fixes R :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  shows "rel_fun R (rel_fun (rel_fun dim2_dx_dim_rel R)
    (rel_fun (dim2_dx_kind_rel :: 'c dim2_d_old_kind \<Rightarrow> 'c dim2_free_grade ri_kind \<Rightarrow> bool) R))
    case_dim2_d_old_kind case_ri_kind"
proof (rule rel_funI, rule rel_funI, rule rel_funI)
  fix x :: 'a and y :: 'b
    and f :: "'c dim2_old_dim \<Rightarrow> 'a"
    and g :: "'c dim2_free_grade ri_dim \<Rightarrow> 'b"
    and K :: "'c dim2_d_old_kind" and L :: "'c dim2_free_grade ri_kind"
  assume xy: "R x y" and fg: "rel_fun dim2_dx_dim_rel R f g"
    and kl: "dim2_dx_kind_rel K L"
  have eq: "L = dim2_d_encode_kind K"
    using kl unfolding dim2_dx_kind_rel_def by (rule sym)
  have core: "R (case_dim2_d_old_kind x f K)
    (case_ri_kind y g (dim2_d_encode_kind K))"
  proof (cases K)
    case D2DName
    with xy show ?thesis by simp
  next
    case (D2DValue D)
    have rel: "dim2_dx_dim_rel D (dim2_to_grade D)"
      unfolding dim2_dx_dim_rel_def by (rule refl)
    have fgD: "R (f D) (g (dim2_to_grade D))"
      using fg rel unfolding rel_fun_def by blast
    from D2DValue fgD show ?thesis by simp
  qed
  show "R (case_dim2_d_old_kind x f K) (case_ri_kind y g L)"
    unfolding eq by (rule core)
qed

lemma dim2_dx_kind_option_encode:
  assumes r: "rel_option dim2_dx_kind_rel X Y"
  shows "Y = map_option dim2_d_encode_kind X"
  using r by (cases X; cases Y) (auto simp: dim2_dx_kind_rel_def)

lemma dim2_dx_kind_option_value_iff:
  assumes r: "rel_option dim2_dx_kind_rel X Y"
  shows "(\<exists>D. X = Some (D2DValue D)) =
    (\<exists>E. Y = Some (RIValueKind E))"
proof -
  have eq: "Y = map_option dim2_d_encode_kind X"
    by (rule dim2_dx_kind_option_encode[OF r])
  have core: "(\<exists>D. X = Some (D2DValue D)) =
    (\<exists>E. map_option dim2_d_encode_kind X = Some (RIValueKind E))"
  proof (cases X)
    case None
    then show ?thesis by simp
  next
    case (Some K)
    have k: "(\<exists>D. Some K = Some (D2DValue D)) =
      (\<exists>E. map_option dim2_d_encode_kind (Some K) = Some (RIValueKind E))"
      by (cases K) simp_all
    show ?thesis unfolding Some by (rule k)
  qed
  show ?thesis unfolding eq by (rule core)
qed

lemma dim2_dx_kind_perm_transfer [transfer_rule]:
  "rel_fun (=) (rel_fun dim2_dx_kind_rel dim2_dx_kind_rel) permute permute"
  by (auto simp: rel_fun_def permute_pure)
lemma dim2_dx_dim_perm_transfer [transfer_rule]:
  "rel_fun (=) (rel_fun dim2_dx_dim_rel dim2_dx_dim_rel) permute permute"
  unfolding rel_fun_def dim2_dx_dim_rel_def
  by (auto simp: permute_pure)


lemma dim2_dx_action_case_transfer [transfer_rule]:
  fixes R :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  shows "rel_fun R
    (rel_fun (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel R)))
      (rel_fun (rel_fun (=) R)
        (rel_fun (rel_fun (=) (rel_fun (=) R))
          (rel_fun (rel_fun (=) (rel_fun (=) R))
            (rel_fun (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel R)))
              (rel_fun (dim2_dx_action_rel :: 'c dim2_dx_action \<Rightarrow> 'c dim2_free_grade ri_action \<Rightarrow> bool) R))))))
    case_dim2_dx_action case_ri_action"
proof (rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI,
       rule rel_funI, rule rel_funI, rule rel_funI)
  fix z :: 'a and z' :: 'b
    and ni bo :: "ri_name \<Rightarrow> ri_name \<Rightarrow> 'c dim2_d_old_kind \<Rightarrow> 'a"
    and ni' bo' :: "ri_name \<Rightarrow> ri_name \<Rightarrow> 'c dim2_free_grade ri_kind \<Rightarrow> 'b"
    and d :: "ri_demand \<Rightarrow> 'a" and d' :: "ri_demand \<Rightarrow> 'b"
    and v :: "ri_name \<Rightarrow> ri_value_expression \<Rightarrow> 'a"
    and v' :: "ri_name \<Rightarrow> ri_value_expression \<Rightarrow> 'b"
    and no :: "ri_name \<Rightarrow> ri_name \<Rightarrow> 'a"
    and no' :: "ri_name \<Rightarrow> ri_name \<Rightarrow> 'b"
    and l :: "'c dim2_dx_action" and m :: "'c dim2_free_grade ri_action"
  assume z: "R z z'"
    and ni: "rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel R)) ni ni'"
    and d: "rel_fun (=) R d d'"
    and v: "rel_fun (=) (rel_fun (=) R) v v'"
    and no: "rel_fun (=) (rel_fun (=) R) no no'"
    and bo: "rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel R)) bo bo'"
    and lm: "dim2_dx_action_rel l m"
  have eq: "m = dim2_dx_encode_action l"
    using lm unfolding dim2_dx_action_rel_def by (rule sym)
  show "R (case_dim2_dx_action z ni d v no bo l) (case_ri_action z' ni' d' v' no' bo' m)"
    unfolding eq
    using z ni d v no bo
    by (cases l) (auto simp: rel_fun_def dim2_dx_kind_rel_def)
qed

lemma dim2_dx_dom_transfer [transfer_rule]:
  "rel_fun (rel_fun (=) (rel_option R)) (=) dom dom"
proof (rule rel_funI)
  fix f g assume r: "rel_fun (=) (rel_option R) f g"
  show "dom f = dom g"
  proof (rule set_eqI)
    fix a
    have at: "rel_option R (f a) (g a)" using r unfolding rel_fun_def by blast
    show "(a \<in> dom f) = (a \<in> dom g)"
      using at by (cases "f a"; cases "g a"; simp add: dom_def)
  qed
qed

lemma dim2_dx_extends_transfer [transfer_rule]:
  assumes [transfer_rule]: "bi_total R" "bi_unique R"
  shows "rel_fun (rel_fun (=) (rel_option R))
    (rel_fun (rel_fun (=) (rel_option R)) (=)) ri_ctx_extends ri_ctx_extends"
  unfolding ri_ctx_extends_def by transfer_prover

lemma dim2_dx_fun_pure_perm_transfer [transfer_rule]:
  "rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel))
    (rel_fun (=) (rel_option dim2_dx_kind_rel))) permute permute"
  by (auto simp: rel_fun_def permute_fun_def permute_pure)

lemma dim2_dx_vctx_perm_transfer [transfer_rule]:
  "rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel))
    (rel_fun (=) (rel_option dim2_dx_dim_rel))) permute permute"
  by (auto simp: rel_fun_def permute_fun_def permute_pure)

lemma dim2_dx_foldr_transfer [transfer_rule]:
  "rel_fun (rel_fun A (rel_fun B B)) (rel_fun (list_all2 A) (rel_fun B B)) foldr foldr"
proof (intro rel_funI)
  fix f g xs ys x y
  assume fg: "rel_fun A (rel_fun B B) f g" and xy: "B x y"
    and ls: "list_all2 A xs ys"
  from ls show "B (foldr f xs x) (foldr g ys y)"
    by (induction rule: list_all2_induct) (auto intro: xy dest: rel_funD[OF fg] rel_funD)
qed

lemma dim2_dx_rtranclp_forward:
  fixes A :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and S :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes total: "bi_total A" and unique: "bi_unique A"
    and edges: "rel_fun A (rel_fun A (=)) R S"
    and path: "rtranclp R a b" and aa: "A a a'" and bb: "A b b'"
  shows "rtranclp S a' b'"
  using path bb
proof (induction arbitrary: b' rule: rtranclp_induct)
  case base
  have "b'=a'" using base.prems aa unique unfolding bi_unique_def by blast
  then show ?case by simp
next
  case (step y z)
  obtain y' where yy: "A y y'" using total unfolding bi_total_def by blast
  have head: "rtranclp S a' y'" by (rule step.IH[OF yy])
  have tail: "S y' b'" using edges yy step.prems step.hyps unfolding rel_fun_def by blast
  show ?case by (rule rtranclp.rtrancl_into_rtrancl[OF head tail])
qed

lemma dim2_dx_rtranclp_transfer [transfer_rule]:
  fixes A :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes [transfer_rule]: "bi_total A" "bi_unique A"
  shows "rel_fun (rel_fun A (rel_fun A (=))) (rel_fun A (rel_fun A (=))) rtranclp rtranclp"
proof (intro rel_funI)
  fix R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and S :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and a b :: 'a and a' b' :: 'b
  assume e: "rel_fun A (rel_fun A (=)) R S" and aa: "A a a'" and bb: "A b b'"
  show "rtranclp R a b = rtranclp S a' b'"
  proof (rule iffI)
    assume r: "rtranclp R a b"
    show "rtranclp S a' b'" by (rule dim2_dx_rtranclp_forward[OF assms e r aa bb])
  next
    assume r: "rtranclp S a' b'"
    let ?C = "\<lambda>y x. A x y"
    have total: "bi_total ?C" using assms unfolding bi_total_def by blast
    have uniq: "bi_unique ?C" using assms unfolding bi_unique_def by blast
    have edges: "rel_fun ?C (rel_fun ?C (=)) S R" using e unfolding rel_fun_def by blast
    show "rtranclp R a b" by (rule dim2_dx_rtranclp_forward[OF total uniq edges r aa bb])
  qed
qed

end
