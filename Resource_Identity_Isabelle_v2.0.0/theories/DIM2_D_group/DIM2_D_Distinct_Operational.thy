theory DIM2_D_Distinct_Operational
  imports DIM2_D_Distinct_Static
begin

text \<open>Legacy source Calculus/RI_Structural_Congruence.thy: ri_sc.\<close>
inductive dim2_dx_sc :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  SCRef: "dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_sc G T P P"
| SCSym: "dim2_dx_sc G T P Q \<Longrightarrow> dim2_dx_sc G T Q P"
| SCTrans: "dim2_dx_sc G T P Q \<Longrightarrow> dim2_dx_sc G T Q R \<Longrightarrow> dim2_dx_sc G T P R"
| SCParUnit: "dim2_dx_proc_wf G T (DXPar P DXZero) \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow>
    dim2_dx_sc G T (DXPar P DXZero) P"
| SCParComm: "dim2_dx_proc_wf G T (DXPar P Q) \<Longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<Longrightarrow>
    dim2_dx_sc G T (DXPar P Q) (DXPar Q P)"
| SCParAssoc: "dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<Longrightarrow>
    dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<Longrightarrow>
    dim2_dx_sc G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))"
| SCNewUnit: "n \<notin> dom G \<Longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<Longrightarrow>
    dim2_dx_proc_wf G T DXZero \<Longrightarrow> dim2_dx_sc G T (DXNew n K DXZero) DXZero"
| SCNewComm: "a \<notin> dom G \<Longrightarrow> b \<notin> dom G \<Longrightarrow> a \<noteq> b \<Longrightarrow>
    dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<Longrightarrow>
    dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<Longrightarrow>
    dim2_dx_sc G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))"
| SCExtr: "a \<notin> dom G \<Longrightarrow> a \<notin> dim2_dx_proc_names P \<Longrightarrow>
    dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<Longrightarrow>
    dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<Longrightarrow>
    dim2_dx_sc G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))"
| SCAlgOut: "G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_eq T D v w \<Longrightarrow>
    dim2_dx_proc_wf G T (DXVOut a v) \<Longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<Longrightarrow>
    dim2_dx_sc G T (DXVOut a v) (DXVOut a w)"
| SCAlgNGuard: "dim2_dx_ncond_eq G c d \<Longrightarrow>
    dim2_dx_proc_wf G T (DXNGuard c P) \<Longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<Longrightarrow>
    dim2_dx_sc G T (DXNGuard c P) (DXNGuard d P)"
| SCAlgVGuard: "dim2_dx_vcond_eq T c d \<Longrightarrow>
    dim2_dx_proc_wf G T (DXVGuard c P) \<Longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<Longrightarrow>
    dim2_dx_sc G T (DXVGuard c P) (DXVGuard d P)"
| SCPar: "dim2_dx_sc G T P P' \<Longrightarrow> dim2_dx_sc G T Q Q' \<Longrightarrow>
    dim2_dx_sc G T (DXPar P Q) (DXPar P' Q')"
| SCRep: "dim2_dx_sc G T P Q \<Longrightarrow> dim2_dx_sc G T (DXRep P) (DXRep Q)"
| SCNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    dim2_dx_sc (G(a := Some K)) T P Q \<Longrightarrow> dim2_dx_sc G T (DXNew a K P) (DXNew a K Q)"
| SCNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some D2DName \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> dim2_dx_sc (G(n := Some K)) T P Q \<Longrightarrow>
    dim2_dx_sc G T (DXNIn a n K P) (DXNIn a n K Q)"
| SCVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> dim2_dx_sc G (T(x := Some D)) P Q \<Longrightarrow>
    dim2_dx_sc G T (DXVIn e x P) (DXVIn e x Q)"
| SCNGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow>
    dim2_dx_sc G T P Q \<Longrightarrow> dim2_dx_sc G T (DXNGuard c P) (DXNGuard c Q)"
| SCVGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow>
    dim2_dx_sc G T P Q \<Longrightarrow> dim2_dx_sc G T (DXVGuard c P) (DXVGuard c Q)"

lemma dim2_dx_old_sc_least_point:
  fixes a0 :: "'b::fs dim2_dx_nctx"
    and a1 :: "'b::fs dim2_dx_vctx"
    and a2 :: "'b::fs dim2_dx_proc"
    and a3 :: "'b::fs dim2_dx_proc"
  shows
  "dim2_dx_sc a0 a1 a2 a3 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T P. dim2_dx_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> RR G T (DXPar P DXZero) P) \<and>
      (\<forall>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<longrightarrow> RR G T (DXPar P Q) (DXPar Q P)) \<and>
      (\<forall>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<longrightarrow> RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<longrightarrow> dim2_dx_proc_wf G T DXZero \<longrightarrow> RR G T (DXNew n K DXZero) DXZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<longrightarrow> RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> dim2_dx_proc_names P \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<longrightarrow> RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_eq T D v w \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<longrightarrow> RR G T (DXVOut a v) (DXVOut a w)) \<and>
      (\<forall>G c d T P. dim2_dx_ncond_eq G c d \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard d P)) \<and>
      (\<forall>T c d G P. dim2_dx_vcond_eq T c d \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (DXRep P) (DXRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (DXNIn a n K P) (DXNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (DXVIn e x P) (DXVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3)"
proof (rule iffI)
  assume step: "dim2_dx_sc a0 a1 a2 a3"
  show "\<forall>RR. ((\<forall>G T P. dim2_dx_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> RR G T (DXPar P DXZero) P) \<and>
      (\<forall>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<longrightarrow> RR G T (DXPar P Q) (DXPar Q P)) \<and>
      (\<forall>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<longrightarrow> RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<longrightarrow> dim2_dx_proc_wf G T DXZero \<longrightarrow> RR G T (DXNew n K DXZero) DXZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<longrightarrow> RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> dim2_dx_proc_names P \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<longrightarrow> RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_eq T D v w \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<longrightarrow> RR G T (DXVOut a v) (DXVOut a w)) \<and>
      (\<forall>G c d T P. dim2_dx_ncond_eq G c d \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard d P)) \<and>
      (\<forall>T c d G P. dim2_dx_vcond_eq T c d \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (DXRep P) (DXRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (DXNIn a n K P) (DXNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (DXVIn e x P) (DXVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3"
  proof (intro allI impI)
    fix RR :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G T P. dim2_dx_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> RR G T (DXPar P DXZero) P) \<and>
      (\<forall>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<longrightarrow> RR G T (DXPar P Q) (DXPar Q P)) \<and>
      (\<forall>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<longrightarrow> RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<longrightarrow> dim2_dx_proc_wf G T DXZero \<longrightarrow> RR G T (DXNew n K DXZero) DXZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<longrightarrow> RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> dim2_dx_proc_names P \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<longrightarrow> RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_eq T D v w \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<longrightarrow> RR G T (DXVOut a v) (DXVOut a w)) \<and>
      (\<forall>G c d T P. dim2_dx_ncond_eq G c d \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard d P)) \<and>
      (\<forall>T c d G P. dim2_dx_vcond_eq T c d \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (DXRep P) (DXRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (DXNIn a n K P) (DXNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (DXVIn e x P) (DXVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard c Q))"
    have rule0: "\<And>G T P. dim2_dx_proc_wf G T P \<Longrightarrow> RR G T P P" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T P Q. RR G T P Q \<Longrightarrow> RR G T Q P" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T P Q R. RR G T P Q \<Longrightarrow> RR G T Q R \<Longrightarrow> RR G T P R" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> RR G T (DXPar P DXZero) P" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<Longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<Longrightarrow> RR G T (DXPar P Q) (DXPar Q P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<Longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<Longrightarrow> RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>n G T K. n \<notin> dom G \<Longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<Longrightarrow> dim2_dx_proc_wf G T DXZero \<Longrightarrow> RR G T (DXNew n K DXZero) DXZero" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>a G b T K L P. a \<notin> dom G \<Longrightarrow> b \<notin> dom G \<Longrightarrow> a \<noteq> b \<Longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<Longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<Longrightarrow> RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>a G P T K Q. a \<notin> dom G \<Longrightarrow> a \<notin> dim2_dx_proc_names P \<Longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<Longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<Longrightarrow> RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule9: "\<And>G a D T v w. G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_eq T D v w \<Longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<Longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<Longrightarrow> RR G T (DXVOut a v) (DXVOut a w)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule10: "\<And>G c d T P. dim2_dx_ncond_eq G c d \<Longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<Longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<Longrightarrow> RR G T (DXNGuard c P) (DXNGuard d P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule11: "\<And>T c d G P. dim2_dx_vcond_eq T c d \<Longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<Longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<Longrightarrow> RR G T (DXVGuard c P) (DXVGuard d P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule12: "\<And>G T P P' Q Q'. RR G T P P' \<Longrightarrow> RR G T Q Q' \<Longrightarrow> RR G T (DXPar P Q) (DXPar P' Q')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule13: "\<And>G T P Q. RR G T P Q \<Longrightarrow> RR G T (DXRep P) (DXRep Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule14: "\<And>G T a K P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow> RR (G(a := Some K)) T P Q \<Longrightarrow> RR G T (DXNew a K P) (DXNew a K Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule15: "\<And>G T a n K P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T P Q \<Longrightarrow> RR G T (DXNIn a n K P) (DXNIn a n K Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule16: "\<And>G T e D x P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> RR G (T(x := Some D)) P Q \<Longrightarrow> RR G T (DXVIn e x P) (DXVIn e x Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule17: "\<And>G T c P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow> RR G T P Q \<Longrightarrow> RR G T (DXNGuard c P) (DXNGuard c Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule18: "\<And>G T c P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow> RR G T P Q \<Longrightarrow> RR G T (DXVGuard c P) (DXVGuard c Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3"
      apply (induction rule: dim2_dx_sc.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      apply (rule rule10; assumption)
      apply (rule rule11; assumption)
      apply (rule rule12; assumption)
      apply (rule rule13; assumption)
      apply (rule rule14; assumption)
      apply (rule rule15; assumption)
      apply (rule rule16; assumption)
      apply (rule rule17; assumption)
      apply (rule rule18; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T P. dim2_dx_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> RR G T (DXPar P DXZero) P) \<and>
      (\<forall>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<longrightarrow> RR G T (DXPar P Q) (DXPar Q P)) \<and>
      (\<forall>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<longrightarrow> RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<longrightarrow> dim2_dx_proc_wf G T DXZero \<longrightarrow> RR G T (DXNew n K DXZero) DXZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<longrightarrow> RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> dim2_dx_proc_names P \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<longrightarrow> RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_eq T D v w \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<longrightarrow> RR G T (DXVOut a v) (DXVOut a w)) \<and>
      (\<forall>G c d T P. dim2_dx_ncond_eq G c d \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard d P)) \<and>
      (\<forall>T c d G P. dim2_dx_vcond_eq T c d \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (DXRep P) (DXRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (DXNIn a n K P) (DXNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (DXVIn e x P) (DXVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3"
  let ?RR = "dim2_dx_sc :: 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
  have closed: "(\<forall>G T P. dim2_dx_proc_wf G T P \<longrightarrow> ?RR G T P P) \<and>
      (\<forall>G T P Q. ?RR G T P Q \<longrightarrow> ?RR G T Q P) \<and>
      (\<forall>G T P Q R. ?RR G T P Q \<longrightarrow> ?RR G T Q R \<longrightarrow> ?RR G T P R) \<and>
      (\<forall>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> ?RR G T (DXPar P DXZero) P) \<and>
      (\<forall>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<longrightarrow> ?RR G T (DXPar P Q) (DXPar Q P)) \<and>
      (\<forall>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<longrightarrow> ?RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<longrightarrow> dim2_dx_proc_wf G T DXZero \<longrightarrow> ?RR G T (DXNew n K DXZero) DXZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<longrightarrow> ?RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> dim2_dx_proc_names P \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<longrightarrow> ?RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_eq T D v w \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<longrightarrow> ?RR G T (DXVOut a v) (DXVOut a w)) \<and>
      (\<forall>G c d T P. dim2_dx_ncond_eq G c d \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<longrightarrow> ?RR G T (DXNGuard c P) (DXNGuard d P)) \<and>
      (\<forall>T c d G P. dim2_dx_vcond_eq T c d \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<longrightarrow> ?RR G T (DXVGuard c P) (DXVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. ?RR G T P P' \<longrightarrow> ?RR G T Q Q' \<longrightarrow> ?RR G T (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T P Q. ?RR G T P Q \<longrightarrow> ?RR G T (DXRep P) (DXRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> ?RR (G(a := Some K)) T P Q \<longrightarrow> ?RR G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T P Q \<longrightarrow> ?RR G T (DXNIn a n K P) (DXNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ?RR G (T(x := Some D)) P Q \<longrightarrow> ?RR G T (DXVIn e x P) (DXVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> ?RR G T P Q \<longrightarrow> ?RR G T (DXNGuard c P) (DXNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> ?RR G T P Q \<longrightarrow> ?RR G T (DXVGuard c P) (DXVGuard c Q))"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_sc.SCRef; assumption)
    apply (rule dim2_dx_sc.SCSym; assumption)
    apply (rule dim2_dx_sc.SCTrans; assumption)
    apply (rule dim2_dx_sc.SCParUnit; assumption)
    apply (rule dim2_dx_sc.SCParComm; assumption)
    apply (rule dim2_dx_sc.SCParAssoc; assumption)
    apply (rule dim2_dx_sc.SCNewUnit; assumption)
    apply (rule dim2_dx_sc.SCNewComm; assumption)
    apply (rule dim2_dx_sc.SCExtr; assumption)
    apply (rule dim2_dx_sc.SCAlgOut; assumption)
    apply (rule dim2_dx_sc.SCAlgNGuard; assumption)
    apply (rule dim2_dx_sc.SCAlgVGuard; assumption)
    apply (rule dim2_dx_sc.SCPar; assumption)
    apply (rule dim2_dx_sc.SCRep; assumption)
    apply (rule dim2_dx_sc.SCNew; assumption)
    apply (rule dim2_dx_sc.SCNIn; assumption)
    apply (rule dim2_dx_sc.SCVIn; assumption)
    apply (rule dim2_dx_sc.SCNGuard; assumption)
    apply (rule dim2_dx_sc.SCVGuard; assumption)
    done
  show "dim2_dx_sc a0 a1 a2 a3"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_sc_least:
  "dim2_dx_sc = (\<lambda>a0 a1 a2 a3. \<forall>RR. ((\<forall>G T P. dim2_dx_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. dim2_dx_proc_wf G T (DXPar P DXZero) \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> RR G T (DXPar P DXZero) P) \<and>
      (\<forall>G T P Q. dim2_dx_proc_wf G T (DXPar P Q) \<longrightarrow> dim2_dx_proc_wf G T (DXPar Q P) \<longrightarrow> RR G T (DXPar P Q) (DXPar Q P)) \<and>
      (\<forall>G T P Q R. dim2_dx_proc_wf G T (DXPar (DXPar P Q) R) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXPar Q R)) \<longrightarrow> RR G T (DXPar (DXPar P Q) R) (DXPar P (DXPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> dim2_dx_proc_wf G T (DXNew n K DXZero) \<longrightarrow> dim2_dx_proc_wf G T DXZero \<longrightarrow> RR G T (DXNew n K DXZero) DXZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXNew b L P)) \<longrightarrow> dim2_dx_proc_wf G T (DXNew b L (DXNew a K P)) \<longrightarrow> RR G T (DXNew a K (DXNew b L P)) (DXNew b L (DXNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> dim2_dx_proc_names P \<longrightarrow> dim2_dx_proc_wf G T (DXNew a K (DXPar P Q)) \<longrightarrow> dim2_dx_proc_wf G T (DXPar P (DXNew a K Q)) \<longrightarrow> RR G T (DXNew a K (DXPar P Q)) (DXPar P (DXNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_eq T D v w \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a v) \<longrightarrow> dim2_dx_proc_wf G T (DXVOut a w) \<longrightarrow> RR G T (DXVOut a v) (DXVOut a w)) \<and>
      (\<forall>G c d T P. dim2_dx_ncond_eq G c d \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXNGuard d P) \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard d P)) \<and>
      (\<forall>T c d G P. dim2_dx_vcond_eq T c d \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P) \<longrightarrow> dim2_dx_proc_wf G T (DXVGuard d P) \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (DXRep P) (DXRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (DXNIn a n K P) (DXNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (DXVIn e x P) (DXVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXNGuard c P) (DXNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (DXVGuard c P) (DXVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3)"
  by (intro ext, rule dim2_dx_old_sc_least_point)

lemma dim2_dx_new_sc_least_point:
  fixes a0 :: "'d::{fs,ab_group_add} ri_nctx"
    and a1 :: "'d::{fs,ab_group_add} ri_vctx"
    and a2 :: "'d::{fs,ab_group_add} ri_proc"
    and a3 :: "'d::{fs,ab_group_add} ri_proc"
  shows
  "ri_sc a0 a1 a2 a3 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T P. ri_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<longrightarrow> ri_proc_wf G T P \<longrightarrow> RR G T (RIPPar P RIPZero) P) \<and>
      (\<forall>G T P Q. ri_proc_wf G T (RIPPar P Q) \<longrightarrow> ri_proc_wf G T (RIPPar Q P) \<longrightarrow> RR G T (RIPPar P Q) (RIPPar Q P)) \<and>
      (\<forall>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<longrightarrow> RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<longrightarrow> ri_proc_wf G T RIPZero \<longrightarrow> RR G T (RIPNew n K RIPZero) RIPZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<longrightarrow> RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> ri_proc_names P \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<longrightarrow> RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D v w \<longrightarrow> ri_proc_wf G T (RIPVOut a v) \<longrightarrow> ri_proc_wf G T (RIPVOut a w) \<longrightarrow> RR G T (RIPVOut a v) (RIPVOut a w)) \<and>
      (\<forall>G c d T P. ri_ncond_eq G c d \<longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard d P)) \<and>
      (\<forall>T c d G P. ri_vcond_eq T c d \<longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (RIPRep P) (RIPRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (RIPNIn a n K P) (RIPNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (RIPVIn e x P) (RIPVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3)"
proof (rule iffI)
  assume step: "ri_sc a0 a1 a2 a3"
  show "\<forall>RR. ((\<forall>G T P. ri_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<longrightarrow> ri_proc_wf G T P \<longrightarrow> RR G T (RIPPar P RIPZero) P) \<and>
      (\<forall>G T P Q. ri_proc_wf G T (RIPPar P Q) \<longrightarrow> ri_proc_wf G T (RIPPar Q P) \<longrightarrow> RR G T (RIPPar P Q) (RIPPar Q P)) \<and>
      (\<forall>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<longrightarrow> RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<longrightarrow> ri_proc_wf G T RIPZero \<longrightarrow> RR G T (RIPNew n K RIPZero) RIPZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<longrightarrow> RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> ri_proc_names P \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<longrightarrow> RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D v w \<longrightarrow> ri_proc_wf G T (RIPVOut a v) \<longrightarrow> ri_proc_wf G T (RIPVOut a w) \<longrightarrow> RR G T (RIPVOut a v) (RIPVOut a w)) \<and>
      (\<forall>G c d T P. ri_ncond_eq G c d \<longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard d P)) \<and>
      (\<forall>T c d G P. ri_vcond_eq T c d \<longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (RIPRep P) (RIPRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (RIPNIn a n K P) (RIPNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (RIPVIn e x P) (RIPVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3"
  proof (intro allI impI)
    fix RR :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G T P. ri_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<longrightarrow> ri_proc_wf G T P \<longrightarrow> RR G T (RIPPar P RIPZero) P) \<and>
      (\<forall>G T P Q. ri_proc_wf G T (RIPPar P Q) \<longrightarrow> ri_proc_wf G T (RIPPar Q P) \<longrightarrow> RR G T (RIPPar P Q) (RIPPar Q P)) \<and>
      (\<forall>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<longrightarrow> RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<longrightarrow> ri_proc_wf G T RIPZero \<longrightarrow> RR G T (RIPNew n K RIPZero) RIPZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<longrightarrow> RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> ri_proc_names P \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<longrightarrow> RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D v w \<longrightarrow> ri_proc_wf G T (RIPVOut a v) \<longrightarrow> ri_proc_wf G T (RIPVOut a w) \<longrightarrow> RR G T (RIPVOut a v) (RIPVOut a w)) \<and>
      (\<forall>G c d T P. ri_ncond_eq G c d \<longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard d P)) \<and>
      (\<forall>T c d G P. ri_vcond_eq T c d \<longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (RIPRep P) (RIPRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (RIPNIn a n K P) (RIPNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (RIPVIn e x P) (RIPVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard c Q))"
    have rule0: "\<And>G T P. ri_proc_wf G T P \<Longrightarrow> RR G T P P" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T P Q. RR G T P Q \<Longrightarrow> RR G T Q P" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T P Q R. RR G T P Q \<Longrightarrow> RR G T Q R \<Longrightarrow> RR G T P R" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> RR G T (RIPPar P RIPZero) P" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T P Q. ri_proc_wf G T (RIPPar P Q) \<Longrightarrow> ri_proc_wf G T (RIPPar Q P) \<Longrightarrow> RR G T (RIPPar P Q) (RIPPar Q P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<Longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<Longrightarrow> RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>n G T K. n \<notin> dom G \<Longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<Longrightarrow> ri_proc_wf G T RIPZero \<Longrightarrow> RR G T (RIPNew n K RIPZero) RIPZero" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>a G b T K L P. a \<notin> dom G \<Longrightarrow> b \<notin> dom G \<Longrightarrow> a \<noteq> b \<Longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<Longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<Longrightarrow> RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>a G P T K Q. a \<notin> dom G \<Longrightarrow> a \<notin> ri_proc_names P \<Longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<Longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<Longrightarrow> RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule9: "\<And>G a D T v w. G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D v w \<Longrightarrow> ri_proc_wf G T (RIPVOut a v) \<Longrightarrow> ri_proc_wf G T (RIPVOut a w) \<Longrightarrow> RR G T (RIPVOut a v) (RIPVOut a w)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule10: "\<And>G c d T P. ri_ncond_eq G c d \<Longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<Longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<Longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard d P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule11: "\<And>T c d G P. ri_vcond_eq T c d \<Longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<Longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<Longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard d P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule12: "\<And>G T P P' Q Q'. RR G T P P' \<Longrightarrow> RR G T Q Q' \<Longrightarrow> RR G T (RIPPar P Q) (RIPPar P' Q')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule13: "\<And>G T P Q. RR G T P Q \<Longrightarrow> RR G T (RIPRep P) (RIPRep Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule14: "\<And>G T a K P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow> RR (G(a := Some K)) T P Q \<Longrightarrow> RR G T (RIPNew a K P) (RIPNew a K Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule15: "\<And>G T a n K P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T P Q \<Longrightarrow> RR G T (RIPNIn a n K P) (RIPNIn a n K Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule16: "\<And>G T e D x P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> RR G (T(x := Some D)) P Q \<Longrightarrow> RR G T (RIPVIn e x P) (RIPVIn e x Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule17: "\<And>G T c P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow> RR G T P Q \<Longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard c Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule18: "\<And>G T c P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow> RR G T P Q \<Longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard c Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3"
      apply (induction rule: ri_sc.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      apply (rule rule10; assumption)
      apply (rule rule11; assumption)
      apply (rule rule12; assumption)
      apply (rule rule13; assumption)
      apply (rule rule14; assumption)
      apply (rule rule15; assumption)
      apply (rule rule16; assumption)
      apply (rule rule17; assumption)
      apply (rule rule18; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T P. ri_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<longrightarrow> ri_proc_wf G T P \<longrightarrow> RR G T (RIPPar P RIPZero) P) \<and>
      (\<forall>G T P Q. ri_proc_wf G T (RIPPar P Q) \<longrightarrow> ri_proc_wf G T (RIPPar Q P) \<longrightarrow> RR G T (RIPPar P Q) (RIPPar Q P)) \<and>
      (\<forall>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<longrightarrow> RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<longrightarrow> ri_proc_wf G T RIPZero \<longrightarrow> RR G T (RIPNew n K RIPZero) RIPZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<longrightarrow> RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> ri_proc_names P \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<longrightarrow> RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D v w \<longrightarrow> ri_proc_wf G T (RIPVOut a v) \<longrightarrow> ri_proc_wf G T (RIPVOut a w) \<longrightarrow> RR G T (RIPVOut a v) (RIPVOut a w)) \<and>
      (\<forall>G c d T P. ri_ncond_eq G c d \<longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard d P)) \<and>
      (\<forall>T c d G P. ri_vcond_eq T c d \<longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (RIPRep P) (RIPRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (RIPNIn a n K P) (RIPNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (RIPVIn e x P) (RIPVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3"
  let ?RR = "ri_sc :: 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
  have closed: "(\<forall>G T P. ri_proc_wf G T P \<longrightarrow> ?RR G T P P) \<and>
      (\<forall>G T P Q. ?RR G T P Q \<longrightarrow> ?RR G T Q P) \<and>
      (\<forall>G T P Q R. ?RR G T P Q \<longrightarrow> ?RR G T Q R \<longrightarrow> ?RR G T P R) \<and>
      (\<forall>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ?RR G T (RIPPar P RIPZero) P) \<and>
      (\<forall>G T P Q. ri_proc_wf G T (RIPPar P Q) \<longrightarrow> ri_proc_wf G T (RIPPar Q P) \<longrightarrow> ?RR G T (RIPPar P Q) (RIPPar Q P)) \<and>
      (\<forall>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<longrightarrow> ?RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<longrightarrow> ri_proc_wf G T RIPZero \<longrightarrow> ?RR G T (RIPNew n K RIPZero) RIPZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<longrightarrow> ?RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> ri_proc_names P \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<longrightarrow> ?RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D v w \<longrightarrow> ri_proc_wf G T (RIPVOut a v) \<longrightarrow> ri_proc_wf G T (RIPVOut a w) \<longrightarrow> ?RR G T (RIPVOut a v) (RIPVOut a w)) \<and>
      (\<forall>G c d T P. ri_ncond_eq G c d \<longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<longrightarrow> ?RR G T (RIPNGuard c P) (RIPNGuard d P)) \<and>
      (\<forall>T c d G P. ri_vcond_eq T c d \<longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<longrightarrow> ?RR G T (RIPVGuard c P) (RIPVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. ?RR G T P P' \<longrightarrow> ?RR G T Q Q' \<longrightarrow> ?RR G T (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T P Q. ?RR G T P Q \<longrightarrow> ?RR G T (RIPRep P) (RIPRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> ?RR (G(a := Some K)) T P Q \<longrightarrow> ?RR G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T P Q \<longrightarrow> ?RR G T (RIPNIn a n K P) (RIPNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ?RR G (T(x := Some D)) P Q \<longrightarrow> ?RR G T (RIPVIn e x P) (RIPVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> ?RR G T P Q \<longrightarrow> ?RR G T (RIPNGuard c P) (RIPNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> ?RR G T P Q \<longrightarrow> ?RR G T (RIPVGuard c P) (RIPVGuard c Q))"
    apply (intro conjI allI impI)
    apply (rule ri_sc.SCRef; assumption)
    apply (rule ri_sc.SCSym; assumption)
    apply (rule ri_sc.SCTrans; assumption)
    apply (rule ri_sc.SCParUnit; assumption)
    apply (rule ri_sc.SCParComm; assumption)
    apply (rule ri_sc.SCParAssoc; assumption)
    apply (rule ri_sc.SCNewUnit; assumption)
    apply (rule ri_sc.SCNewComm; assumption)
    apply (rule ri_sc.SCExtr; assumption)
    apply (rule ri_sc.SCAlgOut; assumption)
    apply (rule ri_sc.SCAlgNGuard; assumption)
    apply (rule ri_sc.SCAlgVGuard; assumption)
    apply (rule ri_sc.SCPar; assumption)
    apply (rule ri_sc.SCRep; assumption)
    apply (rule ri_sc.SCNew; assumption)
    apply (rule ri_sc.SCNIn; assumption)
    apply (rule ri_sc.SCVIn; assumption)
    apply (rule ri_sc.SCNGuard; assumption)
    apply (rule ri_sc.SCVGuard; assumption)
    done
  show "ri_sc a0 a1 a2 a3"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_sc_least:
  "ri_sc = (\<lambda>a0 a1 a2 a3. \<forall>RR. ((\<forall>G T P. ri_proc_wf G T P \<longrightarrow> RR G T P P) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T Q P) \<and>
      (\<forall>G T P Q R. RR G T P Q \<longrightarrow> RR G T Q R \<longrightarrow> RR G T P R) \<and>
      (\<forall>G T P. ri_proc_wf G T (RIPPar P RIPZero) \<longrightarrow> ri_proc_wf G T P \<longrightarrow> RR G T (RIPPar P RIPZero) P) \<and>
      (\<forall>G T P Q. ri_proc_wf G T (RIPPar P Q) \<longrightarrow> ri_proc_wf G T (RIPPar Q P) \<longrightarrow> RR G T (RIPPar P Q) (RIPPar Q P)) \<and>
      (\<forall>G T P Q R. ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<longrightarrow> RR G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))) \<and>
      (\<forall>n G T K. n \<notin> dom G \<longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<longrightarrow> ri_proc_wf G T RIPZero \<longrightarrow> RR G T (RIPNew n K RIPZero) RIPZero) \<and>
      (\<forall>a G b T K L P. a \<notin> dom G \<longrightarrow> b \<notin> dom G \<longrightarrow> a \<noteq> b \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<longrightarrow> ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<longrightarrow> RR G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))) \<and>
      (\<forall>a G P T K Q. a \<notin> dom G \<longrightarrow> a \<notin> ri_proc_names P \<longrightarrow> ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<longrightarrow> ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<longrightarrow> RR G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))) \<and>
      (\<forall>G a D T v w. G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D v w \<longrightarrow> ri_proc_wf G T (RIPVOut a v) \<longrightarrow> ri_proc_wf G T (RIPVOut a w) \<longrightarrow> RR G T (RIPVOut a v) (RIPVOut a w)) \<and>
      (\<forall>G c d T P. ri_ncond_eq G c d \<longrightarrow> ri_proc_wf G T (RIPNGuard c P) \<longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard d P)) \<and>
      (\<forall>T c d G P. ri_vcond_eq T c d \<longrightarrow> ri_proc_wf G T (RIPVGuard c P) \<longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard d P)) \<and>
      (\<forall>G T P P' Q Q'. RR G T P P' \<longrightarrow> RR G T Q Q' \<longrightarrow> RR G T (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T P Q. RR G T P Q \<longrightarrow> RR G T (RIPRep P) (RIPRep Q)) \<and>
      (\<forall>G T a K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR (G(a := Some K)) T P Q \<longrightarrow> RR G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T a n K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P Q \<longrightarrow> RR G T (RIPNIn a n K P) (RIPNIn a n K Q)) \<and>
      (\<forall>G T e D x P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P Q \<longrightarrow> RR G T (RIPVIn e x P) (RIPVIn e x Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPNGuard c P) (RIPNGuard c Q)) \<and>
      (\<forall>G T c P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P Q \<longrightarrow> RR G T (RIPVGuard c P) (RIPVGuard c Q))) \<longrightarrow> RR a0 a1 a2 a3)"
  by (intro ext, rule dim2_dx_new_sc_least_point)

lemma dim2_dx_sc_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=))))) dim2_dx_sc ri_sc"
  unfolding dim2_dx_old_sc_least dim2_dx_new_sc_least by transfer_prover


text \<open>Legacy source Reduction/RI_Reduction_Exposure.thy: ri_act_wf.\<close>
inductive dim2_dx_act_wf :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ('b dim2_dx_proc, 'b dim2_d_old_kind) ri_act_frame list \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> bool" where
  AHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_act_wf G T [] G T"
| ALeft: "dim2_dx_act_wf G T A H U \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> dim2_dx_act_wf G T (RIAParL R # A) H U"
| ARight: "dim2_dx_proc_wf G T R \<Longrightarrow> dim2_dx_act_wf G T A H U \<Longrightarrow> dim2_dx_act_wf G T (RIAParR R # A) H U"
| ANew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_dx_act_wf (G(n := Some K)) T A H U \<Longrightarrow> dim2_dx_act_wf G T (RIANew n K # A) H U"

lemma dim2_dx_old_act_wf_least_point:
  fixes a0 :: "'b::fs dim2_dx_nctx"
    and a1 :: "'b::fs dim2_dx_vctx"
    and a2 :: "('b::fs dim2_dx_proc, 'b::fs dim2_d_old_kind) ri_act_frame list"
    and a3 :: "'b::fs dim2_dx_nctx"
    and a4 :: "'b::fs dim2_dx_vctx"
  shows
  "dim2_dx_act_wf a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. dim2_dx_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "dim2_dx_act_wf a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. dim2_dx_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> ('b::fs dim2_dx_proc, 'b::fs dim2_d_old_kind) ri_act_frame list \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> bool"
    assume closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. dim2_dx_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)"
    have rule0: "\<And>G T. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T [] G T" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T A H U R. RR G T A H U \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> RR G T (RIAParL R # A) H U" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T R A H U. dim2_dx_proc_wf G T R \<Longrightarrow> RR G T A H U \<Longrightarrow> RR G T (RIAParR R # A) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T n K A H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T A H U \<Longrightarrow> RR G T (RIANew n K # A) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: dim2_dx_act_wf.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. dim2_dx_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "dim2_dx_act_wf :: 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> ('b::fs dim2_dx_proc, 'b::fs dim2_d_old_kind) ri_act_frame list \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> bool"
  have closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T [] G T) \<and>
      (\<forall>G T A H U R. ?RR G T A H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> ?RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. dim2_dx_proc_wf G T R \<longrightarrow> ?RR G T A H U \<longrightarrow> ?RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T A H U \<longrightarrow> ?RR G T (RIANew n K # A) H U)"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_act_wf.AHole; assumption)
    apply (rule dim2_dx_act_wf.ALeft; assumption)
    apply (rule dim2_dx_act_wf.ARight; assumption)
    apply (rule dim2_dx_act_wf.ANew; assumption)
    done
  show "dim2_dx_act_wf a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_act_wf_least:
  "dim2_dx_act_wf = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. dim2_dx_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_old_act_wf_least_point)

lemma dim2_dx_new_act_wf_least_point:
  fixes a0 :: "'d::{fs,ab_group_add} ri_nctx"
    and a1 :: "'d::{fs,ab_group_add} ri_vctx"
    and a2 :: "('d::{fs,ab_group_add} ri_proc, 'd::{fs,ab_group_add} ri_kind) ri_act_frame list"
    and a3 :: "'d::{fs,ab_group_add} ri_nctx"
    and a4 :: "'d::{fs,ab_group_add} ri_vctx"
  shows
  "ri_act_wf a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. ri_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "ri_act_wf a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. ri_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> ('d::{fs,ab_group_add} ri_proc, 'd::{fs,ab_group_add} ri_kind) ri_act_frame list \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> bool"
    assume closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. ri_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)"
    have rule0: "\<And>G T. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T [] G T" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T A H U R. RR G T A H U \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> RR G T (RIAParL R # A) H U" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T R A H U. ri_proc_wf G T R \<Longrightarrow> RR G T A H U \<Longrightarrow> RR G T (RIAParR R # A) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T n K A H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T A H U \<Longrightarrow> RR G T (RIANew n K # A) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: ri_act_wf.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. ri_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "ri_act_wf :: 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> ('d::{fs,ab_group_add} ri_proc, 'd::{fs,ab_group_add} ri_kind) ri_act_frame list \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> bool"
  have closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T [] G T) \<and>
      (\<forall>G T A H U R. ?RR G T A H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> ?RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. ri_proc_wf G T R \<longrightarrow> ?RR G T A H U \<longrightarrow> ?RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T A H U \<longrightarrow> ?RR G T (RIANew n K # A) H U)"
    apply (intro conjI allI impI)
    apply (rule ri_act_wf.AHole; assumption)
    apply (rule ri_act_wf.ALeft; assumption)
    apply (rule ri_act_wf.ARight; assumption)
    apply (rule ri_act_wf.ANew; assumption)
    done
  show "ri_act_wf a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_act_wf_least:
  "ri_act_wf = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T A H U R. RR G T A H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RIAParL R # A) H U) \<and>
      (\<forall>G T R A H U. ri_proc_wf G T R \<longrightarrow> RR G T A H U \<longrightarrow> RR G T (RIAParR R # A) H U) \<and>
      (\<forall>G T n K A H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T A H U \<longrightarrow> RR G T (RIANew n K # A) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_new_act_wf_least_point)

lemma dim2_dx_act_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (list_all2 (rel_ri_act_frame dim2_dx_graph dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))))) dim2_dx_act_wf ri_act_wf"
  unfolding dim2_dx_old_act_wf_least dim2_dx_new_act_wf_least by transfer_prover


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_ctx_wf.\<close>
inductive dim2_dx_ctx_wf :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ('b dim2_dx_proc, 'b dim2_d_old_kind) ri_ctx_frame list \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> bool" where
  CHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ctx_wf G T [] G T"
| CLeft: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ctx_wf G T C H U \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> dim2_dx_ctx_wf G T (RICLeft R # C) H U"
| CRight: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> dim2_dx_ctx_wf G T C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICRight R # C) H U"
| CRep: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ctx_wf G T C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICRep # C) H U"
| CNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> dim2_dx_ctx_wf (G(n := Some K)) T C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICNew n K # C) H U"
| CNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow> dim2_dx_ctx_wf (G(n := Some K)) T C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICNIn a n K # C) H U"
| CVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> dim2_dx_ctx_wf G (T(x := Some D)) C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICVIn e x # C) H U"
| CNG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow> dim2_dx_ctx_wf G T C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICNG c # C) H U"
| CVG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow> dim2_dx_ctx_wf G T C H U \<Longrightarrow> dim2_dx_ctx_wf G T (RICVG c # C) H U"

lemma dim2_dx_old_ctx_wf_least_point:
  fixes a0 :: "'b::fs dim2_dx_nctx"
    and a1 :: "'b::fs dim2_dx_vctx"
    and a2 :: "('b::fs dim2_dx_proc, 'b::fs dim2_d_old_kind) ri_ctx_frame list"
    and a3 :: "'b::fs dim2_dx_nctx"
    and a4 :: "'b::fs dim2_dx_vctx"
  shows
  "dim2_dx_ctx_wf a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "dim2_dx_ctx_wf a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> ('b::fs dim2_dx_proc, 'b::fs dim2_d_old_kind) ri_ctx_frame list \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> bool"
    assume closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)"
    have rule0: "\<And>G T. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T [] G T" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T C H U R. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T C H U \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> RR G T (RICLeft R # C) H U" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T R C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICRight R # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICRep # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T n K C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T C H U \<Longrightarrow> RR G T (RICNew n K # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T a n K C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T C H U \<Longrightarrow> RR G T (RICNIn a n K # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>G T e D x C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> RR G (T(x := Some D)) C H U \<Longrightarrow> RR G T (RICVIn e x # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>G T c C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICNG c # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>G T c C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICVG c # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: dim2_dx_ctx_wf.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "dim2_dx_ctx_wf :: 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> ('b::fs dim2_dx_proc, 'b::fs dim2_d_old_kind) ri_ctx_frame list \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> bool"
  have closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T C H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> ?RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T C H U \<longrightarrow> ?RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T C H U \<longrightarrow> ?RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ?RR G (T(x := Some D)) C H U \<longrightarrow> ?RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICVG c # C) H U)"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_ctx_wf.CHole; assumption)
    apply (rule dim2_dx_ctx_wf.CLeft; assumption)
    apply (rule dim2_dx_ctx_wf.CRight; assumption)
    apply (rule dim2_dx_ctx_wf.CRep; assumption)
    apply (rule dim2_dx_ctx_wf.CNew; assumption)
    apply (rule dim2_dx_ctx_wf.CNIn; assumption)
    apply (rule dim2_dx_ctx_wf.CVIn; assumption)
    apply (rule dim2_dx_ctx_wf.CNG; assumption)
    apply (rule dim2_dx_ctx_wf.CVG; assumption)
    done
  show "dim2_dx_ctx_wf a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_ctx_wf_least:
  "dim2_dx_ctx_wf = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_old_ctx_wf_least_point)

lemma dim2_dx_new_ctx_wf_least_point:
  fixes a0 :: "'d::{fs,ab_group_add} ri_nctx"
    and a1 :: "'d::{fs,ab_group_add} ri_vctx"
    and a2 :: "('d::{fs,ab_group_add} ri_proc, 'd::{fs,ab_group_add} ri_kind) ri_ctx_frame list"
    and a3 :: "'d::{fs,ab_group_add} ri_nctx"
    and a4 :: "'d::{fs,ab_group_add} ri_vctx"
  shows
  "ri_ctx_wf a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "ri_ctx_wf a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> ('d::{fs,ab_group_add} ri_proc, 'd::{fs,ab_group_add} ri_kind) ri_ctx_frame list \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> bool"
    assume closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)"
    have rule0: "\<And>G T. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T [] G T" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T C H U R. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T C H U \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> RR G T (RICLeft R # C) H U" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T R C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICRight R # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICRep # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T n K C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T C H U \<Longrightarrow> RR G T (RICNew n K # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T a n K C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T C H U \<Longrightarrow> RR G T (RICNIn a n K # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>G T e D x C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> RR G (T(x := Some D)) C H U \<Longrightarrow> RR G T (RICVIn e x # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>G T c C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICNG c # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>G T c C H U. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow> RR G T C H U \<Longrightarrow> RR G T (RICVG c # C) H U" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: ri_ctx_wf.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "ri_ctx_wf :: 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> ('d::{fs,ab_group_add} ri_proc, 'd::{fs,ab_group_add} ri_kind) ri_ctx_frame list \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> bool"
  have closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T C H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> ?RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_proc_wf G T R \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T C H U \<longrightarrow> ?RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T C H U \<longrightarrow> ?RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ?RR G (T(x := Some D)) C H U \<longrightarrow> ?RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> ?RR G T C H U \<longrightarrow> ?RR G T (RICVG c # C) H U)"
    apply (intro conjI allI impI)
    apply (rule ri_ctx_wf.CHole; assumption)
    apply (rule ri_ctx_wf.CLeft; assumption)
    apply (rule ri_ctx_wf.CRight; assumption)
    apply (rule ri_ctx_wf.CRep; assumption)
    apply (rule ri_ctx_wf.CNew; assumption)
    apply (rule ri_ctx_wf.CNIn; assumption)
    apply (rule ri_ctx_wf.CVIn; assumption)
    apply (rule ri_ctx_wf.CNG; assumption)
    apply (rule ri_ctx_wf.CVG; assumption)
    done
  show "ri_ctx_wf a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_ctx_wf_least:
  "ri_ctx_wf = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T [] G T) \<and>
      (\<forall>G T C H U R. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T (RICLeft R # C) H U) \<and>
      (\<forall>G T R C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRight R # C) H U) \<and>
      (\<forall>G T C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICRep # C) H U) \<and>
      (\<forall>G T n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNew n K # C) H U) \<and>
      (\<forall>G T a n K C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T C H U \<longrightarrow> RR G T (RICNIn a n K # C) H U) \<and>
      (\<forall>G T e D x C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) C H U \<longrightarrow> RR G T (RICVIn e x # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICNG c # C) H U) \<and>
      (\<forall>G T c C H U. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T C H U \<longrightarrow> RR G T (RICVG c # C) H U)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_new_ctx_wf_least_point)

lemma dim2_dx_ctx_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (list_all2 (rel_ri_ctx_frame dim2_dx_graph dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))))) dim2_dx_ctx_wf ri_ctx_wf"
  unfolding dim2_dx_old_ctx_wf_least dim2_dx_new_ctx_wf_least by transfer_prover


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_barb.\<close>
definition dim2_dx_barb :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ri_name \<Rightarrow> bool" where
  "dim2_dx_barb G T P a \<longleftrightarrow> a \<in> dom G \<and>
    (\<exists>A H U L. dim2_dx_act_wf G T A H U \<and> dim2_dx_proc_wf H U L \<and> dim2_dx_output_on a L \<and>
       dim2_dx_sc G T P (dim2_dx_act_plug A L) \<and> a \<in> dim2_dx_proc_names (dim2_dx_act_plug A L))"

lemma dim2_dx_barb_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) dim2_dx_barb ri_barb"
  unfolding dim2_dx_barb_def ri_barb_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_LTS.thy: ri_lts_ok.\<close>
definition dim2_dx_lts_ok :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_lts_ok G T P l Q \<longleftrightarrow>
    dim2_dx_proc_wf G T P \<and> dim2_dx_action_wf G T l \<and>
    dim2_dx_proc_wf (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) Q"

lemma dim2_dx_lts_ok_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool) (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=)))))) dim2_dx_lts_ok ri_lts_ok"
proof (rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI)
  fix G :: "'b::fs dim2_dx_nctx" and G' :: "'b dim2_free_grade ri_nctx"
    and T :: "'b dim2_dx_vctx" and T' :: "'b dim2_free_grade ri_vctx"
    and P Q :: "'b dim2_dx_proc" and P' Q' :: "'b dim2_free_grade ri_proc"
    and l :: "'b dim2_dx_action" and l' :: "'b dim2_free_grade ri_action"
  assume gg: "rel_fun (=) (rel_option dim2_dx_kind_rel) G G'"
    and tt: "rel_fun (=) (rel_option dim2_dx_dim_rel) T T'"
    and pp: "dim2_dx_graph P P'" and qq: "dim2_dx_graph Q Q'"
    and ll: "dim2_dx_action_rel l l'"
  note pw_0 = dim2_dx_proc_wf_transfer[THEN rel_funD, of "G" "G'", OF gg]
  note pw_1 = pw_0[THEN rel_funD, of "T" "T'", OF tt]
  note pw_2 = pw_1[THEN rel_funD, of "P" "P'", OF pp]
  have p: "dim2_dx_proc_wf G T P = ri_proc_wf G' T' P'"
    by (rule pw_2)
  note aw_0 = dim2_dx_action_wf_transfer[THEN rel_funD, of "G" "G'", OF gg]
  note aw_1 = aw_0[THEN rel_funD, of "T" "T'", OF tt]
  note aw_2 = aw_1[THEN rel_funD, of "l" "l'", OF ll]
  have a: "dim2_dx_action_wf G T l = ri_action_wf G' T' l'"
    by (rule aw_2)
  note ng_0 = dim2_dx_action_nctx_transfer[THEN rel_funD, of "G" "G'", OF gg]
  note ng_1 = ng_0[THEN rel_funD, of "l" "l'", OF ll]
  have ng: "rel_fun (=) (rel_option dim2_dx_kind_rel)
    (dim2_dx_action_nctx G l) (ri_action_nctx G' l')"
    by (rule ng_1)
  note vt_0 = dim2_dx_action_vctx_transfer[THEN rel_funD, of "G" "G'", OF gg]
  note vt_1 = vt_0[THEN rel_funD, of "T" "T'", OF tt]
  note vt_2 = vt_1[THEN rel_funD, of "l" "l'", OF ll]
  have vt: "rel_fun (=) (rel_option dim2_dx_dim_rel)
    (dim2_dx_action_vctx G T l) (ri_action_vctx G' T' l')"
    by (rule vt_2)
  note qw_0 = dim2_dx_proc_wf_transfer[THEN rel_funD, of "dim2_dx_action_nctx G l" "ri_action_nctx G' l'", OF ng]
  note qw_1 = qw_0[THEN rel_funD, of "dim2_dx_action_vctx G T l" "ri_action_vctx G' T' l'", OF vt]
  note qw_2 = qw_1[THEN rel_funD, of "Q" "Q'", OF qq]
  have q: "dim2_dx_proc_wf (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) Q =
    ri_proc_wf (ri_action_nctx G' l') (ri_action_vctx G' T' l') Q'"
    by (rule qw_2)
  show "dim2_dx_lts_ok G T P l Q = ri_lts_ok G' T' P' l' Q'"
    unfolding dim2_dx_lts_ok_def ri_lts_ok_def
    by (simp only: p a q)
qed


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_config_rep.\<close>
definition dim2_dx_config_rep :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_config_rep G H T c P \<longleftrightarrow>
    dim2_dx_world_wf G H T \<and> dim2_dx_chart_ok G H c \<and> dim2_dx_proc_wf (dim2_dx_chart_env G H c) T P"

lemma dim2_dx_config_rep_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_graph (=)))))) dim2_dx_config_rep ri_config_rep"
  unfolding dim2_dx_config_rep_def ri_config_rep_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_config_orbit.\<close>
definition dim2_dx_config_orbit :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_config_orbit G H T c P d Q \<longleftrightarrow>
    dim2_dx_config_rep G H T c P \<and> dim2_dx_config_rep G H T d Q \<and>
    (\<exists>p. dim2_dx_chart_refresh G H T c d p \<and> dim2_dx_sc (dim2_dx_chart_env G H d) T (p \<bullet> P) Q)"

lemma dim2_dx_config_orbit_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun (=) (rel_fun dim2_dx_graph (=)))))))) dim2_dx_config_orbit ri_config_orbit"
  unfolding dim2_dx_config_orbit_def ri_config_orbit_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_config_class.\<close>
definition dim2_dx_config_class :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_conf_class" where
  "dim2_dx_config_class G H T c P = {(d,Q). dim2_dx_config_orbit G H T c P d Q}"

lemma dim2_dx_config_class_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_graph (rel_set (rel_prod (=) dim2_dx_graph))))))) dim2_dx_config_class ri_config_class"
  unfolding dim2_dx_config_class_def ri_config_class_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_config_carrier.\<close>
definition dim2_dx_config_carrier :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class set" where
  "dim2_dx_config_carrier G H T = {X. \<exists>c P. dim2_dx_config_rep G H T c P \<and> X = dim2_dx_config_class G H T c P}"

lemma dim2_dx_config_carrier_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_set (rel_set (rel_prod (=) dim2_dx_graph)))))) dim2_dx_config_carrier ri_config_carrier"
  unfolding dim2_dx_config_carrier_def ri_config_carrier_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Restriction.thy: ri_public_extension.\<close>
definition dim2_dx_public_extension :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_public_extension G H T J X Y \<longleftrightarrow>
    ri_ctx_extends G J \<and> finite (dom J) \<and>
    (\<exists>c P. dim2_dx_config_rep G H T c P \<and> dim2_dx_chart_ok J H c \<and>
      X = dim2_dx_config_class G H T c P \<and> Y = dim2_dx_config_class J H T c P)"

lemma dim2_dx_public_extension_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_public_extension ri_public_extension"
  unfolding dim2_dx_public_extension_def ri_public_extension_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_World_Demand_Action.thy: ri_world_action.\<close>
definition dim2_dx_world_action :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_world_action G H T J L f g X Y \<longleftrightarrow> dim2_dx_world_iso G H J L f g \<and>
    (\<exists>c P d p. dim2_dx_config_rep G H T c P \<and> dim2_dx_chart_ok J L d \<and> dim2_dx_iso_realizes G H f g c d p \<and>
      X = dim2_dx_config_class G H T c P \<and> Y = dim2_dx_config_class J L T d (p \<bullet> P))"

lemma dim2_dx_world_action_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (=) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))))) dim2_dx_world_action ri_world_action"
  unfolding dim2_dx_world_action_def ri_world_action_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Name_Residual.thy: ri_name_res_alpha.\<close>
definition dim2_dx_name_res_alpha :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow>
    ri_name \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> ri_name \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_name_res_alpha G H T K a X b Y \<longleftrightarrow>
    a \<notin> dom G \<and> b \<notin> dom G \<and> dim2_dx_world_action (G(a := Some K)) H T (G(b := Some K)) H (ri_single_move a b) id X Y"

lemma dim2_dx_name_res_alpha_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_name_res_alpha ri_name_res_alpha"
  unfolding dim2_dx_name_res_alpha_def ri_name_res_alpha_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Name_Residual.thy: ri_name_res_class.\<close>
definition dim2_dx_name_res_class :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_name \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_name_res_class_type" where
  "dim2_dx_name_res_class G H T K a X = {(b,Y). dim2_dx_name_res_alpha G H T K a X b Y}"

lemma dim2_dx_name_res_class_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))))))))) dim2_dx_name_res_class ri_name_res_class"
  unfolding dim2_dx_name_res_class_def ri_name_res_class_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Name_Residual.thy: ri_name_res_carrier.\<close>
definition dim2_dx_name_res_carrier :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_name_res_class_type set" where
  "dim2_dx_name_res_carrier G H T K = {C. \<exists>a X. a \<notin> dom G \<and> X \<in> dim2_dx_config_carrier (G(a := Some K)) H T \<and> C = dim2_dx_name_res_class G H T K a X}"

lemma dim2_dx_name_res_carrier_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_set (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph))))))))) dim2_dx_name_res_carrier ri_name_res_carrier"
  unfolding dim2_dx_name_res_carrier_def ri_name_res_carrier_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Residual.thy: ri_handle_res_alpha.\<close>
definition dim2_dx_handle_res_alpha :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_handle_res_alpha G H T K a X b Y \<longleftrightarrow>
    a \<notin> dom H \<and> b \<notin> dom H \<and> dim2_dx_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y"

lemma dim2_dx_handle_res_alpha_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_handle_res_alpha ri_handle_res_alpha"
  unfolding dim2_dx_handle_res_alpha_def ri_handle_res_alpha_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Residual.thy: ri_handle_res_class.\<close>
definition dim2_dx_handle_res_class :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_handle_res_class_type" where
  "dim2_dx_handle_res_class G H T K a X = {(b,Y). dim2_dx_handle_res_alpha G H T K a X b Y}"

lemma dim2_dx_handle_res_class_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))))))))) dim2_dx_handle_res_class ri_handle_res_class"
  unfolding dim2_dx_handle_res_class_def ri_handle_res_class_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Config_Graph_Lifting.thy: ri_config_graph.\<close>
definition dim2_dx_config_graph :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    (ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool) \<Rightarrow>
    'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_config_graph G H T J L U F X Y \<longleftrightarrow>
    (\<exists>c P R. dim2_dx_config_rep G H T c P \<and> dim2_dx_config_rep J L U c R \<and>
      F c P R \<and> X = dim2_dx_config_class G H T c P \<and> Y = dim2_dx_config_class J L U c R)"

lemma dim2_dx_config_graph_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))))) dim2_dx_config_graph ri_config_graph"
  unfolding dim2_dx_config_graph_def ri_config_graph_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Public_Discharge_Alpha.thy: ri_public_discharge_raw.\<close>
definition dim2_dx_public_discharge_raw :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_name \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_public_discharge_raw G H T n K b c P R \<longleftrightarrow>
    dim2_dx_proc_subst ((dim2_dx_chart_env G H c)(n := Some K)) T (dim2_dx_chart_env G H c) T (id(n := b)) RI_X P R"

lemma dim2_dx_public_discharge_raw_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))))))) dim2_dx_public_discharge_raw ri_public_discharge_raw"
  unfolding dim2_dx_public_discharge_raw_def ri_public_discharge_raw_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Public_Discharge_Alpha.thy: ri_value_discharge_raw.\<close>
definition dim2_dx_value_discharge_raw :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_vvar \<Rightarrow> 'b dim2_old_dim \<Rightarrow> ri_value_expression \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_value_discharge_raw G H T x D v c P R \<longleftrightarrow>
    dim2_dx_proc_subst (dim2_dx_chart_env G H c) (T(x := Some D)) (dim2_dx_chart_env G H c) T id (RI_X(x := v)) P R"

lemma dim2_dx_value_discharge_raw_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_dim_rel (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))))))) dim2_dx_value_discharge_raw ri_value_discharge_raw"
  unfolding dim2_dx_value_discharge_raw_def ri_value_discharge_raw_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Public_Discharge_Alpha.thy: ri_public_discharge.\<close>
definition dim2_dx_public_discharge :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_name \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_public_discharge G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> G b = Some K \<and> dim2_dx_config_graph (G(n := Some K)) H T G H T (dim2_dx_public_discharge_raw G H T n K b) X Y"

lemma dim2_dx_public_discharge_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_public_discharge ri_public_discharge"
  unfolding dim2_dx_public_discharge_def ri_public_discharge_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Public_Discharge_Alpha.thy: ri_value_discharge.\<close>
definition dim2_dx_value_discharge :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    ri_vvar \<Rightarrow> 'b dim2_old_dim \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_value_discharge G H T x D v X Y \<longleftrightarrow>
    x \<notin> dom T \<and> dim2_dx_value_adm T v D \<and> dim2_dx_config_graph G H (T(x := Some D)) G H T (dim2_dx_value_discharge_raw G H T x D v) X Y"

lemma dim2_dx_value_discharge_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_dim_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_value_discharge ri_value_discharge"
  unfolding dim2_dx_value_discharge_def ri_value_discharge_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Promotion_NB.thy: ri_handle_seal.\<close>
definition dim2_dx_handle_seal :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_handle \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_handle_seal G H T h K X Y \<longleftrightarrow> h \<notin> dom H \<and>
    dim2_dx_config_graph G (H(h := Some K)) T G H T (dim2_dx_handle_seal_raw h K) X Y"

lemma dim2_dx_handle_seal_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_handle_seal ri_handle_seal"
  unfolding dim2_dx_handle_seal_def ri_handle_seal_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Promotion_NB.thy: ri_promotion.\<close>
definition dim2_dx_promotion :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_name \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_promotion G H T n h K X Y \<longleftrightarrow>
    n \<notin> dom G \<and> h \<notin> dom H \<and>
    (\<exists>c P. c h = n \<and> dim2_dx_config_rep (G(n := Some K)) H T c P \<and>
      X = dim2_dx_config_class (G(n := Some K)) H T c P \<and>
      Y = dim2_dx_config_class G (H(h := Some K)) T c P)"

lemma dim2_dx_promotion_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_promotion ri_promotion"
  unfolding dim2_dx_promotion_def ri_promotion_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Fresh_Name_Substitution.thy: ri_known_receive_raw.\<close>
definition dim2_dx_known_receive_raw :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_reference \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_known_receive_raw G H T n K u c P R \<longleftrightarrow>
    dim2_dx_proc_subst ((dim2_dx_chart_env G H c)(n := Some K)) T (dim2_dx_chart_env G H c) T (id(n := ri_realize_ref c u)) RI_X P R"

lemma dim2_dx_known_receive_raw_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))))))) dim2_dx_known_receive_raw ri_known_receive_raw"
  unfolding dim2_dx_known_receive_raw_def ri_known_receive_raw_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Fresh_Name_Substitution.thy: ri_name_close_at.\<close>
definition dim2_dx_name_close_at :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_name_close_at G H T n K X Y \<longleftrightarrow> n \<notin> dom G \<and>
    (\<exists>c P. dim2_dx_config_rep (G(n := Some K)) H T c P \<and>
      X = dim2_dx_config_class (G(n := Some K)) H T c P \<and> Y = dim2_dx_config_class G H T c (DXNew n K P))"

lemma dim2_dx_name_close_at_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_name_close_at ri_name_close_at"
  unfolding dim2_dx_name_close_at_def ri_name_close_at_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Fresh_Name_Substitution.thy: ri_fresh_receive.\<close>
definition dim2_dx_fresh_receive :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_name_res_class_type \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_fresh_receive G H T K C Y \<longleftrightarrow>
    C \<in> dim2_dx_name_res_carrier G H T K \<and>
    (\<exists>a X. dim2_dx_name_res_open G H T K C a X \<and> dim2_dx_name_close_at G H T a K X Y)"

lemma dim2_dx_fresh_receive_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_fresh_receive ri_fresh_receive"
  unfolding dim2_dx_fresh_receive_def ri_fresh_receive_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_pdis_at.\<close>
definition dim2_dx_nwss_pdis_at :: "'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_pdis_at R G H T X Y \<longleftrightarrow>
    (\<forall>J n K b A B. G = J(n := Some K) \<longrightarrow>
      dim2_dx_public_discharge J H T n K b X A \<longrightarrow> dim2_dx_public_discharge J H T n K b Y B \<longrightarrow>
      R J H T A B)"

lemma dim2_dx_nwss_pdis_at_transfer [transfer_rule]:
  "(rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_nwss_pdis_at ri_nwss_pdis_at"
  unfolding dim2_dx_nwss_pdis_at_def ri_nwss_pdis_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_vdis_at.\<close>
definition dim2_dx_nwss_vdis_at :: "'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_vdis_at R G H T X Y \<longleftrightarrow>
    (\<forall>U x D v A B. T = U(x := Some D) \<longrightarrow>
      dim2_dx_value_discharge G H U x D v X A \<longrightarrow> dim2_dx_value_discharge G H U x D v Y B \<longrightarrow>
      R G H U A B)"

lemma dim2_dx_nwss_vdis_at_transfer [transfer_rule]:
  "(rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_nwss_vdis_at ri_nwss_vdis_at"
  unfolding dim2_dx_nwss_vdis_at_def ri_nwss_vdis_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_mon_at.\<close>
definition dim2_dx_nwss_mon_at :: "'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_mon_at R G H T X Y \<longleftrightarrow>
    (\<forall>J A B. dim2_dx_public_extension G H T J X A \<longrightarrow>
      dim2_dx_public_extension G H T J Y B \<longrightarrow> R J H T A B)"

lemma dim2_dx_nwss_mon_at_transfer [transfer_rule]:
  "(rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_nwss_mon_at ri_nwss_mon_at"
  unfolding dim2_dx_nwss_mon_at_def ri_nwss_mon_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_world_at.\<close>
definition dim2_dx_nwss_world_at :: "'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_world_at R G H T X Y \<longleftrightarrow>
    (\<forall>J L f g A B. dim2_dx_world_action G H T J L f g X A \<longrightarrow>
      dim2_dx_world_action G H T J L f g Y B \<longrightarrow> R J L T A B)"

lemma dim2_dx_nwss_world_at_transfer [transfer_rule]:
  "(rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_nwss_world_at ri_nwss_world_at"
  unfolding dim2_dx_nwss_world_at_def ri_nwss_world_at_def by transfer_prover


text \<open>Legacy source Soundness/RI_Root_NWSS.thy: ri_root_class.\<close>
definition dim2_dx_root_class :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_conf_class" where
  "dim2_dx_root_class G T P = dim2_dx_config_class G Map.empty T ri_root_chart P"

lemma dim2_dx_root_class_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_set (rel_prod (=) dim2_dx_graph))))) dim2_dx_root_class ri_root_class"
  unfolding dim2_dx_root_class_def ri_root_class_def by transfer_prover


text \<open>Legacy source Reduction/RI_Primitive_Reduction.thy: ri_provider_list.\<close>
fun dim2_dx_provider_list :: "ri_input \<Rightarrow> (ri_role set \<Rightarrow> ri_value_expression) \<Rightarrow> ri_role set list \<Rightarrow> 'b::fs dim2_dx_proc" where
  "dim2_dx_provider_list e u [] = DXZero"
| "dim2_dx_provider_list e u (r # rs) = DXPar (DXVOut (ri_rho e r) (u r)) (dim2_dx_provider_list e u rs)"

lemma dim2_dx_old_provider_list_point: "dim2_dx_provider_list e u xs = foldr (\<lambda>r P. DXPar (DXVOut (ri_rho e r) (u r)) P) xs DXZero"
  by (induction xs) simp_all
lemma dim2_dx_old_provider_list_normal: "dim2_dx_provider_list = (\<lambda>e u xs. foldr (\<lambda>r P. DXPar (DXVOut (ri_rho e r) (u r)) P) xs DXZero)"
  by (rule ext, rule ext, rule ext, rule dim2_dx_old_provider_list_point)

lemma dim2_dx_new_provider_list_point: "ri_provider_list e u xs = foldr (\<lambda>r P. RIPPar (RIPVOut (ri_rho e r) (u r)) P) xs RIPZero"
  by (induction xs) simp_all
lemma dim2_dx_new_provider_list_normal: "ri_provider_list = (\<lambda>e u xs. foldr (\<lambda>r P. RIPPar (RIPVOut (ri_rho e r) (u r)) P) xs RIPZero)"
  by (rule ext, rule ext, rule ext, rule dim2_dx_new_provider_list_point)

lemma dim2_dx_provider_list_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (=) (rel_fun (=) dim2_dx_graph))) dim2_dx_provider_list ri_provider_list"
  unfolding dim2_dx_old_provider_list_normal dim2_dx_new_provider_list_normal by transfer_prover


text \<open>Legacy source Reduction/RI_Primitive_Reduction.thy: ri_prim.\<close>
inductive dim2_dx_prim :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  NCom: "G a = Some D2DName \<Longrightarrow> G m = Some K \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<Longrightarrow>
    dim2_dx_prim k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q"
| Spawn: "dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_prim k G T (DXRep P) (DXPar P (DXRep P))"
| NGTrue: "dim2_dx_ncond_wf G c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_nverdict G c = RITrue \<Longrightarrow>
    dim2_dx_prim k G T (DXNGuard c P) P"
| NGFalse: "dim2_dx_ncond_wf G c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_nverdict G c = RIFalse \<Longrightarrow>
    dim2_dx_prim k G T (DXNGuard c P) DXZero"
| VGTrue: "dim2_dx_vcond_wf T c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_vverdict T c = RITrue \<Longrightarrow>
    dim2_dx_prim k G T (DXVGuard c P) P"
| VGFalse: "dim2_dx_vcond_wf T c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_vverdict T c = RIFalse \<Longrightarrow>
    dim2_dx_prim k G T (DXVGuard c P) DXZero"
| VSync: "ri_provider_enum k e rs \<Longrightarrow> dim2_dx_payload_resources G T k e u \<Longrightarrow>
    dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<Longrightarrow>
    dim2_dx_prim k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q"

lemma dim2_dx_old_prim_least_point:
  fixes a0 :: "ri_discipline"
    and a1 :: "'b::fs dim2_dx_nctx"
    and a2 :: "'b::fs dim2_dx_vctx"
    and a3 :: "'b::fs dim2_dx_proc"
    and a4 :: "'b::fs dim2_dx_proc"
  shows
  "dim2_dx_prim a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some D2DName \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q) \<and>
      (\<forall>G T P k. dim2_dx_proc_wf G T P \<longrightarrow> RR k G T (DXRep P) (DXPar P (DXRep P))) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RITrue \<longrightarrow> RR k G T (DXNGuard c P) P) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RIFalse \<longrightarrow> RR k G T (DXNGuard c P) DXZero) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RITrue \<longrightarrow> RR k G T (DXVGuard c P) P) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RIFalse \<longrightarrow> RR k G T (DXVGuard c P) DXZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> dim2_dx_payload_resources G T k e u \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "dim2_dx_prim a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some D2DName \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q) \<and>
      (\<forall>G T P k. dim2_dx_proc_wf G T P \<longrightarrow> RR k G T (DXRep P) (DXPar P (DXRep P))) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RITrue \<longrightarrow> RR k G T (DXNGuard c P) P) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RIFalse \<longrightarrow> RR k G T (DXNGuard c P) DXZero) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RITrue \<longrightarrow> RR k G T (DXVGuard c P) P) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RIFalse \<longrightarrow> RR k G T (DXVGuard c P) DXZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> dim2_dx_payload_resources G T k e u \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G a m K n T P Q k. G a = Some D2DName \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q) \<and>
      (\<forall>G T P k. dim2_dx_proc_wf G T P \<longrightarrow> RR k G T (DXRep P) (DXPar P (DXRep P))) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RITrue \<longrightarrow> RR k G T (DXNGuard c P) P) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RIFalse \<longrightarrow> RR k G T (DXNGuard c P) DXZero) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RITrue \<longrightarrow> RR k G T (DXVGuard c P) P) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RIFalse \<longrightarrow> RR k G T (DXVGuard c P) DXZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> dim2_dx_payload_resources G T k e u \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q)"
    have rule0: "\<And>G a m K n T P Q k. G a = Some D2DName \<Longrightarrow> G m = Some K \<Longrightarrow> n \<notin> dom G \<Longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<Longrightarrow> RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T P k. dim2_dx_proc_wf G T P \<Longrightarrow> RR k G T (DXRep P) (DXPar P (DXRep P))" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G c T P k. dim2_dx_ncond_wf G c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_nverdict G c = RITrue \<Longrightarrow> RR k G T (DXNGuard c P) P" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G c T P k. dim2_dx_ncond_wf G c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_nverdict G c = RIFalse \<Longrightarrow> RR k G T (DXNGuard c P) DXZero" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>T c G P k. dim2_dx_vcond_wf T c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_vverdict T c = RITrue \<Longrightarrow> RR k G T (DXVGuard c P) P" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>T c G P k. dim2_dx_vcond_wf T c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_vverdict T c = RIFalse \<Longrightarrow> RR k G T (DXVGuard c P) DXZero" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>k e rs G T u D x P Q. ri_provider_enum k e rs \<Longrightarrow> dim2_dx_payload_resources G T k e u \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<Longrightarrow> RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: dim2_dx_prim.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some D2DName \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q) \<and>
      (\<forall>G T P k. dim2_dx_proc_wf G T P \<longrightarrow> RR k G T (DXRep P) (DXPar P (DXRep P))) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RITrue \<longrightarrow> RR k G T (DXNGuard c P) P) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RIFalse \<longrightarrow> RR k G T (DXNGuard c P) DXZero) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RITrue \<longrightarrow> RR k G T (DXVGuard c P) P) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RIFalse \<longrightarrow> RR k G T (DXVGuard c P) DXZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> dim2_dx_payload_resources G T k e u \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "dim2_dx_prim :: ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
  have closed: "(\<forall>G a m K n T P Q k. G a = Some D2DName \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> ?RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q) \<and>
      (\<forall>G T P k. dim2_dx_proc_wf G T P \<longrightarrow> ?RR k G T (DXRep P) (DXPar P (DXRep P))) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RITrue \<longrightarrow> ?RR k G T (DXNGuard c P) P) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RIFalse \<longrightarrow> ?RR k G T (DXNGuard c P) DXZero) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RITrue \<longrightarrow> ?RR k G T (DXVGuard c P) P) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RIFalse \<longrightarrow> ?RR k G T (DXVGuard c P) DXZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> dim2_dx_payload_resources G T k e u \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> ?RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q)"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_prim.NCom; assumption)
    apply (rule dim2_dx_prim.Spawn; assumption)
    apply (rule dim2_dx_prim.NGTrue; assumption)
    apply (rule dim2_dx_prim.NGFalse; assumption)
    apply (rule dim2_dx_prim.VGTrue; assumption)
    apply (rule dim2_dx_prim.VGFalse; assumption)
    apply (rule dim2_dx_prim.VSync; assumption)
    done
  show "dim2_dx_prim a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_prim_least:
  "dim2_dx_prim = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some D2DName \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (DXPar (DXNOut a m) (DXNIn a n K P)) Q) \<and>
      (\<forall>G T P k. dim2_dx_proc_wf G T P \<longrightarrow> RR k G T (DXRep P) (DXPar P (DXRep P))) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RITrue \<longrightarrow> RR k G T (DXNGuard c P) P) \<and>
      (\<forall>G c T P k. dim2_dx_ncond_wf G c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_nverdict G c = RIFalse \<longrightarrow> RR k G T (DXNGuard c P) DXZero) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RITrue \<longrightarrow> RR k G T (DXVGuard c P) P) \<and>
      (\<forall>T c G P k. dim2_dx_vcond_wf T c \<longrightarrow> dim2_dx_proc_wf G T P \<longrightarrow> dim2_dx_vverdict T c = RIFalse \<longrightarrow> RR k G T (DXVGuard c P) DXZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> dim2_dx_payload_resources G T k e u \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (DXPar (dim2_dx_provider_list e u rs) (DXVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_old_prim_least_point)

lemma dim2_dx_new_prim_least_point:
  fixes a0 :: "ri_discipline"
    and a1 :: "'d::{fs,ab_group_add} ri_nctx"
    and a2 :: "'d::{fs,ab_group_add} ri_vctx"
    and a3 :: "'d::{fs,ab_group_add} ri_proc"
    and a4 :: "'d::{fs,ab_group_add} ri_proc"
  shows
  "ri_prim a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some RINameKind \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q) \<and>
      (\<forall>G T P k. ri_proc_wf G T P \<longrightarrow> RR k G T (RIPRep P) (RIPPar P (RIPRep P))) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RITrue \<longrightarrow> RR k G T (RIPNGuard c P) P) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RIFalse \<longrightarrow> RR k G T (RIPNGuard c P) RIPZero) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RITrue \<longrightarrow> RR k G T (RIPVGuard c P) P) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RIFalse \<longrightarrow> RR k G T (RIPVGuard c P) RIPZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> ri_payload_resources G T k e u \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "ri_prim a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some RINameKind \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q) \<and>
      (\<forall>G T P k. ri_proc_wf G T P \<longrightarrow> RR k G T (RIPRep P) (RIPPar P (RIPRep P))) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RITrue \<longrightarrow> RR k G T (RIPNGuard c P) P) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RIFalse \<longrightarrow> RR k G T (RIPNGuard c P) RIPZero) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RITrue \<longrightarrow> RR k G T (RIPVGuard c P) P) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RIFalse \<longrightarrow> RR k G T (RIPVGuard c P) RIPZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> ri_payload_resources G T k e u \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G a m K n T P Q k. G a = Some RINameKind \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q) \<and>
      (\<forall>G T P k. ri_proc_wf G T P \<longrightarrow> RR k G T (RIPRep P) (RIPPar P (RIPRep P))) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RITrue \<longrightarrow> RR k G T (RIPNGuard c P) P) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RIFalse \<longrightarrow> RR k G T (RIPNGuard c P) RIPZero) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RITrue \<longrightarrow> RR k G T (RIPVGuard c P) P) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RIFalse \<longrightarrow> RR k G T (RIPVGuard c P) RIPZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> ri_payload_resources G T k e u \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q)"
    have rule0: "\<And>G a m K n T P Q k. G a = Some RINameKind \<Longrightarrow> G m = Some K \<Longrightarrow> n \<notin> dom G \<Longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<Longrightarrow> RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T P k. ri_proc_wf G T P \<Longrightarrow> RR k G T (RIPRep P) (RIPPar P (RIPRep P))" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G c T P k. ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_nverdict G c = RITrue \<Longrightarrow> RR k G T (RIPNGuard c P) P" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G c T P k. ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_nverdict G c = RIFalse \<Longrightarrow> RR k G T (RIPNGuard c P) RIPZero" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>T c G P k. ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_vverdict T c = RITrue \<Longrightarrow> RR k G T (RIPVGuard c P) P" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>T c G P k. ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_vverdict T c = RIFalse \<Longrightarrow> RR k G T (RIPVGuard c P) RIPZero" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>k e rs G T u D x P Q. ri_provider_enum k e rs \<Longrightarrow> ri_payload_resources G T k e u \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<Longrightarrow> RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: ri_prim.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some RINameKind \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q) \<and>
      (\<forall>G T P k. ri_proc_wf G T P \<longrightarrow> RR k G T (RIPRep P) (RIPPar P (RIPRep P))) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RITrue \<longrightarrow> RR k G T (RIPNGuard c P) P) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RIFalse \<longrightarrow> RR k G T (RIPNGuard c P) RIPZero) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RITrue \<longrightarrow> RR k G T (RIPVGuard c P) P) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RIFalse \<longrightarrow> RR k G T (RIPVGuard c P) RIPZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> ri_payload_resources G T k e u \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "ri_prim :: ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
  have closed: "(\<forall>G a m K n T P Q k. G a = Some RINameKind \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> ?RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q) \<and>
      (\<forall>G T P k. ri_proc_wf G T P \<longrightarrow> ?RR k G T (RIPRep P) (RIPPar P (RIPRep P))) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RITrue \<longrightarrow> ?RR k G T (RIPNGuard c P) P) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RIFalse \<longrightarrow> ?RR k G T (RIPNGuard c P) RIPZero) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RITrue \<longrightarrow> ?RR k G T (RIPVGuard c P) P) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RIFalse \<longrightarrow> ?RR k G T (RIPVGuard c P) RIPZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> ri_payload_resources G T k e u \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> ?RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q)"
    apply (intro conjI allI impI)
    apply (rule ri_prim.NCom; assumption)
    apply (rule ri_prim.Spawn; assumption)
    apply (rule ri_prim.NGTrue; assumption)
    apply (rule ri_prim.NGFalse; assumption)
    apply (rule ri_prim.VGTrue; assumption)
    apply (rule ri_prim.VGFalse; assumption)
    apply (rule ri_prim.VSync; assumption)
    done
  show "ri_prim a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_prim_least:
  "ri_prim = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>G a m K n T P Q k. G a = Some RINameKind \<longrightarrow> G m = Some K \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<longrightarrow> RR k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q) \<and>
      (\<forall>G T P k. ri_proc_wf G T P \<longrightarrow> RR k G T (RIPRep P) (RIPPar P (RIPRep P))) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RITrue \<longrightarrow> RR k G T (RIPNGuard c P) P) \<and>
      (\<forall>G c T P k. ri_ncond_wf G c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_nverdict G c = RIFalse \<longrightarrow> RR k G T (RIPNGuard c P) RIPZero) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RITrue \<longrightarrow> RR k G T (RIPVGuard c P) P) \<and>
      (\<forall>T c G P k. ri_vcond_wf T c \<longrightarrow> ri_proc_wf G T P \<longrightarrow> ri_vverdict T c = RIFalse \<longrightarrow> RR k G T (RIPVGuard c P) RIPZero) \<and>
      (\<forall>k e rs G T u D x P Q. ri_provider_enum k e rs \<longrightarrow> ri_payload_resources G T k e u \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<longrightarrow> RR k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_new_prim_least_point)

lemma dim2_dx_prim_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))) dim2_dx_prim ri_prim"
  unfolding dim2_dx_old_prim_least dim2_dx_new_prim_least by transfer_prover


text \<open>Legacy source Reduction/RI_Reduction.thy: ri_red.\<close>
inductive dim2_dx_red :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  Prim: "dim2_dx_prim k G T P Q \<Longrightarrow> dim2_dx_red k G T P Q"
| ActLeft: "dim2_dx_red k G T P Q \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow>
    dim2_dx_red k G T (DXPar P R) (DXPar Q R)"
| ActRight: "dim2_dx_proc_wf G T R \<Longrightarrow> dim2_dx_red k G T P Q \<Longrightarrow>
    dim2_dx_red k G T (DXPar R P) (DXPar R Q)"
| ActNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    dim2_dx_red k (G(a := Some K)) T P Q \<Longrightarrow>
    dim2_dx_red k G T (DXNew a K P) (DXNew a K Q)"
| RedCong: "dim2_dx_sc G T P P' \<Longrightarrow> dim2_dx_red k G T P' Q' \<Longrightarrow> dim2_dx_sc G T Q' Q \<Longrightarrow>
    dim2_dx_red k G T P Q"

lemma dim2_dx_old_red_least_point:
  fixes a0 :: "ri_discipline"
    and a1 :: "'b::fs dim2_dx_nctx"
    and a2 :: "'b::fs dim2_dx_vctx"
    and a3 :: "'b::fs dim2_dx_proc"
    and a4 :: "'b::fs dim2_dx_proc"
  shows
  "dim2_dx_red a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>k G T P Q. dim2_dx_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR k G T (DXPar P R) (DXPar Q R)) \<and>
      (\<forall>G T R k P Q. dim2_dx_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (DXPar R P) (DXPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. dim2_dx_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> dim2_dx_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "dim2_dx_red a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>k G T P Q. dim2_dx_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR k G T (DXPar P R) (DXPar Q R)) \<and>
      (\<forall>G T R k P Q. dim2_dx_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (DXPar R P) (DXPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. dim2_dx_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> dim2_dx_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    assume closed: "(\<forall>k G T P Q. dim2_dx_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR k G T (DXPar P R) (DXPar Q R)) \<and>
      (\<forall>G T R k P Q. dim2_dx_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (DXPar R P) (DXPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. dim2_dx_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> dim2_dx_sc G T Q' Q \<longrightarrow> RR k G T P Q)"
    have rule0: "\<And>k G T P Q. dim2_dx_prim k G T P Q \<Longrightarrow> RR k G T P Q" using closed[THEN conjunct1] by blast
    have rule1: "\<And>k G T P Q R. RR k G T P Q \<Longrightarrow> dim2_dx_proc_wf G T R \<Longrightarrow> RR k G T (DXPar P R) (DXPar Q R)" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T R k P Q. dim2_dx_proc_wf G T R \<Longrightarrow> RR k G T P Q \<Longrightarrow> RR k G T (DXPar R P) (DXPar R Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T a k K P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow> RR k (G(a := Some K)) T P Q \<Longrightarrow> RR k G T (DXNew a K P) (DXNew a K Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T P P' k Q' Q. dim2_dx_sc G T P P' \<Longrightarrow> RR k G T P' Q' \<Longrightarrow> dim2_dx_sc G T Q' Q \<Longrightarrow> RR k G T P Q" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: dim2_dx_red.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>k G T P Q. dim2_dx_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR k G T (DXPar P R) (DXPar Q R)) \<and>
      (\<forall>G T R k P Q. dim2_dx_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (DXPar R P) (DXPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. dim2_dx_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> dim2_dx_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "dim2_dx_red :: ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
  have closed: "(\<forall>k G T P Q. dim2_dx_prim k G T P Q \<longrightarrow> ?RR k G T P Q) \<and>
      (\<forall>k G T P Q R. ?RR k G T P Q \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> ?RR k G T (DXPar P R) (DXPar Q R)) \<and>
      (\<forall>G T R k P Q. dim2_dx_proc_wf G T R \<longrightarrow> ?RR k G T P Q \<longrightarrow> ?RR k G T (DXPar R P) (DXPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> ?RR k (G(a := Some K)) T P Q \<longrightarrow> ?RR k G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. dim2_dx_sc G T P P' \<longrightarrow> ?RR k G T P' Q' \<longrightarrow> dim2_dx_sc G T Q' Q \<longrightarrow> ?RR k G T P Q)"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_red.Prim; assumption)
    apply (rule dim2_dx_red.ActLeft; assumption)
    apply (rule dim2_dx_red.ActRight; assumption)
    apply (rule dim2_dx_red.ActNew; assumption)
    apply (rule dim2_dx_red.RedCong; assumption)
    done
  show "dim2_dx_red a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_red_least:
  "dim2_dx_red = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>k G T P Q. dim2_dx_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> dim2_dx_proc_wf G T R \<longrightarrow> RR k G T (DXPar P R) (DXPar Q R)) \<and>
      (\<forall>G T R k P Q. dim2_dx_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (DXPar R P) (DXPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (DXNew a K P) (DXNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. dim2_dx_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> dim2_dx_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_old_red_least_point)

lemma dim2_dx_new_red_least_point:
  fixes a0 :: "ri_discipline"
    and a1 :: "'d::{fs,ab_group_add} ri_nctx"
    and a2 :: "'d::{fs,ab_group_add} ri_vctx"
    and a3 :: "'d::{fs,ab_group_add} ri_proc"
    and a4 :: "'d::{fs,ab_group_add} ri_proc"
  shows
  "ri_red a0 a1 a2 a3 a4 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>k G T P Q. ri_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR k G T (RIPPar P R) (RIPPar Q R)) \<and>
      (\<forall>G T R k P Q. ri_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (RIPPar R P) (RIPPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. ri_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> ri_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
proof (rule iffI)
  assume step: "ri_red a0 a1 a2 a3 a4"
  show "\<forall>RR. ((\<forall>k G T P Q. ri_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR k G T (RIPPar P R) (RIPPar Q R)) \<and>
      (\<forall>G T R k P Q. ri_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (RIPPar R P) (RIPPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. ri_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> ri_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  proof (intro allI impI)
    fix RR :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
    assume closed: "(\<forall>k G T P Q. ri_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR k G T (RIPPar P R) (RIPPar Q R)) \<and>
      (\<forall>G T R k P Q. ri_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (RIPPar R P) (RIPPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. ri_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> ri_sc G T Q' Q \<longrightarrow> RR k G T P Q)"
    have rule0: "\<And>k G T P Q. ri_prim k G T P Q \<Longrightarrow> RR k G T P Q" using closed[THEN conjunct1] by blast
    have rule1: "\<And>k G T P Q R. RR k G T P Q \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> RR k G T (RIPPar P R) (RIPPar Q R)" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T R k P Q. ri_proc_wf G T R \<Longrightarrow> RR k G T P Q \<Longrightarrow> RR k G T (RIPPar R P) (RIPPar R Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T a k K P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow> RR k (G(a := Some K)) T P Q \<Longrightarrow> RR k G T (RIPNew a K P) (RIPNew a K Q)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T P P' k Q' Q. ri_sc G T P P' \<Longrightarrow> RR k G T P' Q' \<Longrightarrow> ri_sc G T Q' Q \<Longrightarrow> RR k G T P Q" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4"
      apply (induction rule: ri_red.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>k G T P Q. ri_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR k G T (RIPPar P R) (RIPPar Q R)) \<and>
      (\<forall>G T R k P Q. ri_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (RIPPar R P) (RIPPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. ri_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> ri_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4"
  let ?RR = "ri_red :: ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
  have closed: "(\<forall>k G T P Q. ri_prim k G T P Q \<longrightarrow> ?RR k G T P Q) \<and>
      (\<forall>k G T P Q R. ?RR k G T P Q \<longrightarrow> ri_proc_wf G T R \<longrightarrow> ?RR k G T (RIPPar P R) (RIPPar Q R)) \<and>
      (\<forall>G T R k P Q. ri_proc_wf G T R \<longrightarrow> ?RR k G T P Q \<longrightarrow> ?RR k G T (RIPPar R P) (RIPPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> ?RR k (G(a := Some K)) T P Q \<longrightarrow> ?RR k G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. ri_sc G T P P' \<longrightarrow> ?RR k G T P' Q' \<longrightarrow> ri_sc G T Q' Q \<longrightarrow> ?RR k G T P Q)"
    apply (intro conjI allI impI)
    apply (rule ri_red.Prim; assumption)
    apply (rule ri_red.ActLeft; assumption)
    apply (rule ri_red.ActRight; assumption)
    apply (rule ri_red.ActNew; assumption)
    apply (rule ri_red.RedCong; assumption)
    done
  show "ri_red a0 a1 a2 a3 a4"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_red_least:
  "ri_red = (\<lambda>a0 a1 a2 a3 a4. \<forall>RR. ((\<forall>k G T P Q. ri_prim k G T P Q \<longrightarrow> RR k G T P Q) \<and>
      (\<forall>k G T P Q R. RR k G T P Q \<longrightarrow> ri_proc_wf G T R \<longrightarrow> RR k G T (RIPPar P R) (RIPPar Q R)) \<and>
      (\<forall>G T R k P Q. ri_proc_wf G T R \<longrightarrow> RR k G T P Q \<longrightarrow> RR k G T (RIPPar R P) (RIPPar R Q)) \<and>
      (\<forall>G T a k K P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> a \<notin> dom G \<longrightarrow> RR k (G(a := Some K)) T P Q \<longrightarrow> RR k G T (RIPNew a K P) (RIPNew a K Q)) \<and>
      (\<forall>G T P P' k Q' Q. ri_sc G T P P' \<longrightarrow> RR k G T P' Q' \<longrightarrow> ri_sc G T Q' Q \<longrightarrow> RR k G T P Q)) \<longrightarrow> RR a0 a1 a2 a3 a4)"
  by (intro ext, rule dim2_dx_new_red_least_point)

lemma dim2_dx_red_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))) dim2_dx_red ri_red"
  unfolding dim2_dx_old_red_least dim2_dx_new_red_least by transfer_prover


text \<open>Legacy source Reduction/RI_Reduction.thy: ri_red_star.\<close>
abbreviation dim2_dx_red_star where
  "dim2_dx_red_star k G T \<equiv> rtranclp (dim2_dx_red k G T)"


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_weak_barb.\<close>
definition dim2_dx_weak_barb :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ri_name \<Rightarrow> bool" where
  "dim2_dx_weak_barb k G T P a \<longleftrightarrow> (\<exists>Q. dim2_dx_red_star k G T P Q \<and> dim2_dx_barb G T Q a)"

lemma dim2_dx_weak_barb_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=))))) dim2_dx_weak_barb ri_weak_barb"
  unfolding dim2_dx_weak_barb_def ri_weak_barb_def by transfer_prover


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_weak_family.\<close>
definition dim2_dx_weak_family :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'b::fs dim2_dx_relation_family \<Rightarrow> bool" where
  "dim2_dx_weak_family k ext_flag R \<longleftrightarrow>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> dim2_dx_proc_wf G T P \<and> dim2_dx_proc_wf G T Q) \<and>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P) \<and>
    (\<forall>G T P Q P'. R G T P Q \<longrightarrow> dim2_dx_red k G T P P' \<longrightarrow>
        (\<exists>Q'. dim2_dx_red_star k G T Q Q' \<and> R G T P' Q')) \<and>
    (\<forall>G T P Q a. R G T P Q \<longrightarrow> dim2_dx_barb G T P a \<longrightarrow> dim2_dx_weak_barb k G T Q a) \<and>
    (\<forall>G T H U C P Q. R H U P Q \<longrightarrow> dim2_dx_ctx_wf G T C H U \<longrightarrow>
        R G T (dim2_dx_ctx_plug C P) (dim2_dx_ctx_plug C Q)) \<and>
    (ext_flag \<longrightarrow> (\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow> ri_ctx_extends G H \<longrightarrow> R H T P Q))"

lemma dim2_dx_weak_family_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=))))) (=)))) dim2_dx_weak_family ri_weak_family"
  unfolding dim2_dx_weak_family_def ri_weak_family_def by transfer_prover


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_weak_equiv.\<close>
definition dim2_dx_weak_equiv :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'b::fs dim2_dx_relation_family" where
  "dim2_dx_weak_equiv k ext_flag G T P Q \<longleftrightarrow> (\<exists>R. dim2_dx_weak_family k ext_flag R \<and> R G T P Q)"

lemma dim2_dx_weak_equiv_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=))))))) dim2_dx_weak_equiv ri_weak_equiv"
  unfolding dim2_dx_weak_equiv_def ri_weak_equiv_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Worlds.thy: ri_ref_kind.\<close>
fun dim2_dx_ref_kind :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind option" where
  "dim2_dx_ref_kind G H (RIPublic a) = G a"
| "dim2_dx_ref_kind G H (RIHandle h) = H h"

lemma dim2_dx_old_ref_kind_point: "dim2_dx_ref_kind G H zz = (case zz of RIPublic a \<Rightarrow> G a | RIHandle h \<Rightarrow> H h)"
  by (cases zz) simp_all
lemma dim2_dx_old_ref_kind_normal: "dim2_dx_ref_kind = (\<lambda>G H zz. (case zz of RIPublic a \<Rightarrow> G a | RIHandle h \<Rightarrow> H h))"
  by (rule ext, rule ext, rule ext, rule dim2_dx_old_ref_kind_point)

lemma dim2_dx_new_ref_kind_point: "ri_ref_kind G H zz = (case zz of RIPublic a \<Rightarrow> G a | RIHandle h \<Rightarrow> H h)"
  by (cases zz) simp_all
lemma dim2_dx_new_ref_kind_normal: "ri_ref_kind = (\<lambda>G H zz. (case zz of RIPublic a \<Rightarrow> G a | RIHandle h \<Rightarrow> H h))"
  by (rule ext, rule ext, rule ext, rule dim2_dx_new_ref_kind_point)

lemma dim2_dx_ref_kind_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option (dim2_dx_kind_rel :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> bool))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (=) (rel_option dim2_dx_kind_rel)))) dim2_dx_ref_kind ri_ref_kind"
proof (rule rel_funI, rule rel_funI, rule rel_funI)
  fix G :: "'b dim2_dx_nctx" and G' :: "'b dim2_free_grade ri_nctx"
    and H :: "'b dim2_dx_hctx" and H' :: "'b dim2_free_grade ri_hctx"
    and u u' :: ri_reference
  assume gg: "rel_fun (=) (rel_option dim2_dx_kind_rel) G G'"
    and hh: "rel_fun (=) (rel_option dim2_dx_kind_rel) H H'"
    and uu: "u = u'"
  have g: "\<And>a. rel_option dim2_dx_kind_rel (G a) (G' a)"
    using gg unfolding rel_fun_def by blast
  have h: "\<And>i. rel_option dim2_dx_kind_rel (H i) (H' i)"
    using hh unfolding rel_fun_def by blast
  show "rel_option dim2_dx_kind_rel (dim2_dx_ref_kind G H u) (ri_ref_kind G' H' u')"
    unfolding uu by (cases u') (simp_all add: g h)
qed


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_sem_demand_ok.\<close>
definition dim2_dx_sem_demand_ok :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> bool" where
  "dim2_dx_sem_demand_ok G H T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and> dom d \<noteq> {} \<and>
    (\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D)))"

lemma dim2_dx_sem_demand_ok_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option (dim2_dx_dim_rel :: 'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool))) (=)))) dim2_dx_sem_demand_ok ri_sem_demand_ok"
proof (rule rel_funI, rule rel_funI, rule rel_funI, rule ext)
  fix G :: "'b dim2_dx_nctx" and G' :: "'b dim2_free_grade ri_nctx"
    and H :: "'b dim2_dx_hctx" and H' :: "'b dim2_free_grade ri_hctx"
    and T :: "'b dim2_dx_vctx" and T' :: "'b dim2_free_grade ri_vctx"
    and d :: ri_sem_demand
  assume gg: "rel_fun (=) (rel_option dim2_dx_kind_rel) G G'"
    and hh: "rel_fun (=) (rel_option dim2_dx_kind_rel) H H'"
    and tt: "rel_fun (=) (rel_option dim2_dx_dim_rel) T T'"
  have dom: "dom T = dom T'"
  proof (rule set_eqI)
    fix z :: ri_vvar
    have at: "rel_option dim2_dx_dim_rel (T z) (T' z)"
      using tt unfolding rel_fun_def by blast
    show "(z \<in> dom T) = (z \<in> dom T')"
      using at
      by (cases "T z"; cases "T' z"; simp add: dom_def)
  qed
  have val: "\<And>u. (\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D)) =
    (\<exists>E. ri_ref_kind G' H' u = Some (RIValueKind E))"
  proof -
    fix u :: ri_reference
    note rk_0 = dim2_dx_ref_kind_transfer[THEN rel_funD, of "G" "G'", OF gg]
    note rk_1 = rk_0[THEN rel_funD, of "H" "H'", OF hh]
    note rk_2 = rk_1[THEN rel_funD, of "u" "u", OF refl]
    have r: "rel_option dim2_dx_kind_rel (dim2_dx_ref_kind G H u) (ri_ref_kind G' H' u)"
      by (rule rk_2)
    show "(\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D)) =
      (\<exists>E. ri_ref_kind G' H' u = Some (RIValueKind E))"
      by (rule dim2_dx_kind_option_value_iff[OF r])
  qed
  show "dim2_dx_sem_demand_ok G H T d = ri_sem_demand_ok G' H' T' d"
    unfolding dim2_dx_sem_demand_ok_def ri_sem_demand_ok_def
    by (simp only: dom val)
qed


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_ref_dimension.\<close>
definition dim2_dx_ref_dimension :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_old_dim option" where
  "dim2_dx_ref_dimension G H u = (case dim2_dx_ref_kind G H u of Some (D2DValue D) \<Rightarrow> Some D | _ \<Rightarrow> None)"

lemma dim2_dx_ref_dimension_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (=) (rel_option dim2_dx_dim_rel)))) dim2_dx_ref_dimension ri_ref_dimension"
  unfolding dim2_dx_ref_dimension_def ri_ref_dimension_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_sem_demand_target.\<close>
definition dim2_dx_sem_demand_target :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_dx_vctx" where
  "dim2_dx_sem_demand_target G H T d z = (case d z of None \<Rightarrow> T z | Some u \<Rightarrow> dim2_dx_ref_dimension G H u)"

lemma dim2_dx_sem_demand_target_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_option dim2_dx_dim_rel)))))) dim2_dx_sem_demand_target ri_sem_demand_target"
  unfolding dim2_dx_sem_demand_target_def ri_sem_demand_target_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Residual_Coordinates.thy: ri_nb_ok.\<close>
fun dim2_dx_nb_ok :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> bool" where
  "dim2_dx_nb_ok G H T RISNTau = True"
| "dim2_dx_nb_ok G H T (RISNVOut u v) = (\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D) \<and> dim2_dx_value_adm T v D)"
| "dim2_dx_nb_ok G H T (RISNNOut u w) = (dim2_dx_ref_kind G H u = Some D2DName \<and> w \<in> dim2_dx_refs G H)"
| "dim2_dx_nb_ok G H T (RISNDemand delta) = dim2_dx_sem_demand_ok G H T delta"

lemma dim2_dx_old_nb_ok_point: "dim2_dx_nb_ok G H T zz = (case zz of RISNTau \<Rightarrow> True | RISNVOut u v \<Rightarrow> (\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D) \<and> dim2_dx_value_adm T v D) | RISNNOut u w \<Rightarrow> (dim2_dx_ref_kind G H u = Some D2DName \<and> w \<in> dim2_dx_refs G H) | RISNDemand delta \<Rightarrow> dim2_dx_sem_demand_ok G H T delta)"
  by (cases zz) simp_all
lemma dim2_dx_old_nb_ok_normal: "dim2_dx_nb_ok = (\<lambda>G H T zz. (case zz of RISNTau \<Rightarrow> True | RISNVOut u v \<Rightarrow> (\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D) \<and> dim2_dx_value_adm T v D) | RISNNOut u w \<Rightarrow> (dim2_dx_ref_kind G H u = Some D2DName \<and> w \<in> dim2_dx_refs G H) | RISNDemand delta \<Rightarrow> dim2_dx_sem_demand_ok G H T delta))"
  by (rule ext, rule ext, rule ext, rule ext, rule dim2_dx_old_nb_ok_point)

lemma dim2_dx_new_nb_ok_point: "ri_nb_ok G H T zz = (case zz of RISNTau \<Rightarrow> True | RISNVOut u v \<Rightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T v D) | RISNNOut u w \<Rightarrow> (ri_ref_kind G H u = Some RINameKind \<and> w \<in> ri_refs G H) | RISNDemand delta \<Rightarrow> ri_sem_demand_ok G H T delta)"
  by (cases zz) simp_all
lemma dim2_dx_new_nb_ok_normal: "ri_nb_ok = (\<lambda>G H T zz. (case zz of RISNTau \<Rightarrow> True | RISNVOut u v \<Rightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T v D) | RISNNOut u w \<Rightarrow> (ri_ref_kind G H u = Some RINameKind \<and> w \<in> ri_refs G H) | RISNDemand delta \<Rightarrow> ri_sem_demand_ok G H T delta))"
  by (rule ext, rule ext, rule ext, rule ext, rule dim2_dx_new_nb_ok_point)

lemma dim2_dx_nb_ok_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))) dim2_dx_nb_ok ri_nb_ok"
  unfolding dim2_dx_old_nb_ok_normal dim2_dx_new_nb_ok_normal by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Residual_Coordinates.thy: ri_nb_target.\<close>
fun dim2_dx_nb_target :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> 'b dim2_dx_vctx" where
  "dim2_dx_nb_target G H T (RISNDemand delta) = dim2_dx_sem_demand_target G H T delta"
| "dim2_dx_nb_target G H T _ = T"

lemma dim2_dx_old_nb_target_point: "dim2_dx_nb_target G H T zz = (case zz of RISNDemand delta \<Rightarrow> dim2_dx_sem_demand_target G H T delta | _ \<Rightarrow> T)"
  by (cases zz) simp_all
lemma dim2_dx_old_nb_target_normal: "dim2_dx_nb_target = (\<lambda>G H T zz. (case zz of RISNDemand delta \<Rightarrow> dim2_dx_sem_demand_target G H T delta | _ \<Rightarrow> T))"
  by (rule ext, rule ext, rule ext, rule ext, rule dim2_dx_old_nb_target_point)

lemma dim2_dx_new_nb_target_point: "ri_nb_target G H T zz = (case zz of RISNDemand delta \<Rightarrow> ri_sem_demand_target G H T delta | _ \<Rightarrow> T)"
  by (cases zz) simp_all
lemma dim2_dx_new_nb_target_normal: "ri_nb_target = (\<lambda>G H T zz. (case zz of RISNDemand delta \<Rightarrow> ri_sem_demand_target G H T delta | _ \<Rightarrow> T))"
  by (rule ext, rule ext, rule ext, rule ext, rule dim2_dx_new_nb_target_point)

lemma dim2_dx_nb_target_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option (dim2_dx_dim_rel :: 'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool))) (rel_fun (=) (rel_fun (=) (rel_option dim2_dx_dim_rel)))))) dim2_dx_nb_target ri_nb_target"
proof (rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI)
  fix G :: "'b dim2_dx_nctx" and G' :: "'b dim2_free_grade ri_nctx"
    and H :: "'b dim2_dx_hctx" and H' :: "'b dim2_free_grade ri_hctx"
    and T :: "'b dim2_dx_vctx" and T' :: "'b dim2_free_grade ri_vctx"
    and l l' :: ri_sem_nb
  assume gg: "rel_fun (=) (rel_option dim2_dx_kind_rel) G G'"
    and hh: "rel_fun (=) (rel_option dim2_dx_kind_rel) H H'"
    and tt: "rel_fun (=) (rel_option dim2_dx_dim_rel) T T'"
    and ll: "l = l'"
  have dt: "\<And>d :: ri_sem_demand. rel_fun (=) (rel_option dim2_dx_dim_rel)
      (dim2_dx_sem_demand_target G H T d) (ri_sem_demand_target G' H' T' d)"
  proof -
    fix d :: ri_sem_demand
    note dt_0 = dim2_dx_sem_demand_target_transfer[THEN rel_funD, of "G" "G'", OF gg]
    note dt_1 = dt_0[THEN rel_funD, of "H" "H'", OF hh]
    note dt_2 = dt_1[THEN rel_funD, of "T" "T'", OF tt]
    note dt_3 = dt_2[THEN rel_funD, of "d" "d", OF refl]
    show "rel_fun (=) (rel_option dim2_dx_dim_rel)
      (dim2_dx_sem_demand_target G H T d) (ri_sem_demand_target G' H' T' d)"
      by (rule dt_3)
  qed
  have core: "rel_fun (=) (rel_option dim2_dx_dim_rel)
    (dim2_dx_nb_target G H T l') (ri_nb_target G' H' T' l')"
    by (cases l') (simp_all only: dim2_dx_nb_target.simps ri_nb_target.simps tt dt)
  show "rel_fun (=) (rel_option dim2_dx_dim_rel)
    (dim2_dx_nb_target G H T l) (ri_nb_target G' H' T' l')"
    unfolding ll by (rule core)
qed


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_dres_rep.\<close>
definition dim2_dx_dres_rep :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_dres_rep G H T d c P \<longleftrightarrow> dim2_dx_sem_demand_ok G H T d \<and>
    dim2_dx_config_rep G H (dim2_dx_sem_demand_target G H T d) c P"

lemma dim2_dx_dres_rep_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (=))))))) dim2_dx_dres_rep ri_dres_rep"
  unfolding dim2_dx_dres_rep_def ri_dres_rep_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_dres_orbit.\<close>
definition dim2_dx_dres_orbit :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_dres_orbit G H T d c P e b Q \<longleftrightarrow>
    dim2_dx_dres_rep G H T d c P \<and> dim2_dx_dres_rep G H T e b Q \<and>
    (\<exists>p. dim2_dx_demand_joint_move G H T c d b e p \<and>
      dim2_dx_sc (dim2_dx_chart_env G H b) (dim2_dx_sem_demand_target G H T e) (p \<bullet> P) Q)"

lemma dim2_dx_dres_orbit_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (=)))))))))) dim2_dx_dres_orbit ri_dres_orbit"
  unfolding dim2_dx_dres_orbit_def ri_dres_orbit_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_demand_res_alpha.\<close>
definition dim2_dx_demand_res_alpha :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_demand_res_alpha G H T d X e Y \<longleftrightarrow>
    (\<exists>c P b Q. dim2_dx_dres_orbit G H T d c P e b Q \<and>
      X = dim2_dx_config_class G H (dim2_dx_sem_demand_target G H T d) c P \<and>
      Y = dim2_dx_config_class G H (dim2_dx_sem_demand_target G H T e) b Q)"

lemma dim2_dx_demand_res_alpha_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_demand_res_alpha ri_demand_res_alpha"
  unfolding dim2_dx_demand_res_alpha_def ri_demand_res_alpha_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_demand_res_class.\<close>
definition dim2_dx_demand_res_class :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_demand_res_class_type" where
  "dim2_dx_demand_res_class G H T d X = {(e,Y). dim2_dx_demand_res_alpha G H T d X e Y}"

lemma dim2_dx_demand_res_class_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph))))))))) dim2_dx_demand_res_class ri_demand_res_class"
  unfolding dim2_dx_demand_res_class_def ri_demand_res_class_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Config_Graph_Lifting.thy: ri_sem_supply_ok.\<close>
definition dim2_dx_sem_supply_ok :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> bool" where
  "dim2_dx_sem_supply_ok G H T d v \<longleftrightarrow>
    (\<forall>z u. d z = Some u \<longrightarrow>
      (\<exists>D. dim2_dx_ref_kind G H u = Some (D2DValue D) \<and> dim2_dx_value_adm T (v z) D))"

lemma dim2_dx_sem_supply_ok_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))) dim2_dx_sem_supply_ok ri_sem_supply_ok"
  unfolding dim2_dx_sem_supply_ok_def ri_sem_supply_ok_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Config_Graph_Lifting.thy: ri_sem_discharge_raw.\<close>
definition dim2_dx_sem_discharge_raw :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_sem_discharge_raw G H T d v c P R \<longleftrightarrow>
    dim2_dx_proc_subst (dim2_dx_chart_env G H c) (dim2_dx_sem_demand_target G H T d)
      (dim2_dx_chart_env G H c) T id (ri_demand_subst (dom d) v) P R"

lemma dim2_dx_sem_discharge_raw_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=))))))))) dim2_dx_sem_discharge_raw ri_sem_discharge_raw"
  unfolding dim2_dx_sem_discharge_raw_def ri_sem_discharge_raw_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Config_Graph_Lifting.thy: ri_sem_discharge.\<close>
definition dim2_dx_sem_discharge :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_sem_discharge G H T d v X Y \<longleftrightarrow>
    dim2_dx_world_wf G H T \<and> dim2_dx_sem_supply_ok G H T d v \<and>
    (\<exists>c P R. dim2_dx_dres_rep G H T d c P \<and> X = dim2_dx_config_class G H (dim2_dx_sem_demand_target G H T d) c P \<and>
      dim2_dx_sem_discharge_raw G H T d v c P R \<and> Y = dim2_dx_config_class G H T c R)"

lemma dim2_dx_sem_discharge_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_sem_discharge ri_sem_discharge"
  unfolding dim2_dx_sem_discharge_def ri_sem_discharge_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Fresh_Name_Substitution.thy: ri_known_receive.\<close>
definition dim2_dx_known_receive :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_known_receive G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> dim2_dx_ref_kind G H b = Some K \<and> dim2_dx_config_graph (G(n := Some K)) H T G H T (dim2_dx_known_receive_raw G H T n K b) X Y"

lemma dim2_dx_known_receive_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_known_receive ri_known_receive"
  unfolding dim2_dx_known_receive_def ri_known_receive_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Fresh_Name_Substitution.thy: ri_known_receive_res.\<close>
definition dim2_dx_known_receive_res :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  'b dim2_d_old_kind \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_dx_name_res_class_type \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_known_receive_res G H T K u C Y \<longleftrightarrow>
    C \<in> dim2_dx_name_res_carrier G H T K \<and>
    (\<exists>a X. dim2_dx_name_res_open G H T K C a X \<and> dim2_dx_known_receive G H T a K u X Y)"

lemma dim2_dx_known_receive_res_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_known_receive_res ri_known_receive_res"
  unfolding dim2_dx_known_receive_res_def ri_known_receive_res_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Challenge.thy: ri_known_challenge.\<close>
definition dim2_dx_known_challenge :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_known_challenge G H T u v K X Y \<longleftrightarrow> dim2_dx_ref_kind G H u = Some D2DName \<and>
    dim2_dx_ref_kind G H v = Some K \<and> dim2_dx_config_graph G H T G H T (dim2_dx_known_challenge_raw u v) X Y"

lemma dim2_dx_known_challenge_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_known_challenge ri_known_challenge"
  unfolding dim2_dx_known_challenge_def ri_known_challenge_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Challenge.thy: ri_fresh_challenge.\<close>
definition dim2_dx_fresh_challenge :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_name \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_fresh_challenge G H T u d K X Y \<longleftrightarrow>
    d \<notin> dom G \<and> dim2_dx_ref_kind G H u = Some D2DName \<and>
    (\<exists>A B. dim2_dx_public_extension G H T (G(d := Some K)) X A \<and>
      dim2_dx_known_challenge (G(d := Some K)) H T u (RIPublic d) K A B \<and> dim2_dx_name_close_at G H T d K B Y)"

lemma dim2_dx_fresh_challenge_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))))) dim2_dx_fresh_challenge ri_fresh_challenge"
  unfolding dim2_dx_fresh_challenge_def ri_fresh_challenge_def by transfer_prover


text \<open>Legacy source Input_Equivalence/RI_One_Shot_Test_Matching.thy: ri_test_list.\<close>
fun dim2_dx_test_list :: "('idx \<Rightarrow> 'b::fs dim2_dx_proc) \<Rightarrow> 'idx list \<Rightarrow> 'b dim2_dx_proc" where
  "dim2_dx_test_list F [] = DXZero"
| "dim2_dx_test_list F (r # rs) = DXPar (F r) (dim2_dx_test_list F rs)"

lemma dim2_dx_old_test_list_point: "dim2_dx_test_list F xs = foldr (\<lambda>r P. DXPar (F r) P) xs DXZero"
  by (induction xs) simp_all
lemma dim2_dx_old_test_list_normal: "dim2_dx_test_list = (\<lambda>F xs. foldr (\<lambda>r P. DXPar (F r) P) xs DXZero)"
  by (rule ext, rule ext, rule dim2_dx_old_test_list_point)

lemma dim2_dx_new_test_list_point: "ri_test_list F xs = foldr (\<lambda>r P. RIPPar (F r) P) xs RIPZero"
  by (induction xs) simp_all
lemma dim2_dx_new_test_list_normal: "ri_test_list = (\<lambda>F xs. foldr (\<lambda>r P. RIPPar (F r) P) xs RIPZero)"
  by (rule ext, rule ext, rule dim2_dx_new_test_list_point)

lemma dim2_dx_test_list_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) dim2_dx_graph) (rel_fun (=) dim2_dx_graph)) dim2_dx_test_list ri_test_list"
  unfolding dim2_dx_old_test_list_normal dim2_dx_new_test_list_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_demand_providers.\<close>
definition dim2_dx_demand_providers :: "ri_demand \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar list \<Rightarrow> 'b::fs dim2_dx_proc" where
  "dim2_dx_demand_providers d u zs = dim2_dx_test_list (\<lambda>z. DXVOut (the (d z)) (u z)) zs"

lemma dim2_dx_demand_providers_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (=) (rel_fun (=) dim2_dx_graph))) dim2_dx_demand_providers ri_demand_providers"
  unfolding dim2_dx_demand_providers_def ri_demand_providers_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_LTS.thy: ri_lts.\<close>
inductive dim2_dx_lts :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  LNIn: "G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<Longrightarrow>
    dim2_dx_lts k G T (DXNIn a n K P) (DXANIn a n K) P"
| LVIn: "dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    inj_on z (ri_resources k e) \<Longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<Longrightarrow>
    dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<Longrightarrow>
    dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<Longrightarrow>
    dim2_dx_lts k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q"
| LVOut: "G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_adm T v D \<Longrightarrow>
    dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<Longrightarrow>
    dim2_dx_lts k G T (DXVOut a v) (DXAVOut a v) DXZero"
| LNOut: "G a = Some D2DName \<Longrightarrow> G b = Some K \<Longrightarrow>
    dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<Longrightarrow>
    dim2_dx_lts k G T (DXNOut a b) (DXANOut a b) DXZero"
| LPar: "dim2_dx_lts k G T P l P' \<Longrightarrow> dim2_dx_proc_wf G T Q \<Longrightarrow>
    dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<Longrightarrow>
    dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<Longrightarrow>
    dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<Longrightarrow>
    dim2_dx_lts k G T (DXPar P Q) l (DXPar P' Q)"
| LRes: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_dx_lts k (G(n := Some K)) T P l P' \<Longrightarrow> n \<notin> dim2_dx_action_names l \<Longrightarrow>
    dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<Longrightarrow>
    dim2_dx_lts k G T (DXNew n K P) l (DXNew n K P')"
| LOpen: "n \<notin> dom G \<Longrightarrow> a \<noteq> n \<Longrightarrow>
    dim2_dx_lts k (G(n := Some K)) T P (DXANOut a n) P' \<Longrightarrow>
    dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<Longrightarrow>
    dim2_dx_lts k G T (DXNew n K P) (DXABOut a n K) P'"
| LCong: "dim2_dx_sc G T P P0 \<Longrightarrow> dim2_dx_lts k G T P0 l P1 \<Longrightarrow>
    dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<Longrightarrow>
    dim2_dx_lts_ok G T P l Q \<Longrightarrow> dim2_dx_lts k G T P l Q"
| LTau: "dim2_dx_red k G T P Q \<Longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<Longrightarrow> dim2_dx_lts k G T P DXATau Q"
| LVFill: "dim2_dx_lts k G T P (DXADemand d) P' \<Longrightarrow>
    distinct js \<Longrightarrow> set js \<noteq> {} \<Longrightarrow> set js \<subset> dom d \<Longrightarrow>
    dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<Longrightarrow>
    dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<Longrightarrow>
    dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G
      (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<Longrightarrow>
    dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<Longrightarrow>
    dim2_dx_lts k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q')"

lemma dim2_dx_old_lts_least_point:
  fixes a0 :: "ri_discipline"
    and a1 :: "'b::fs dim2_dx_nctx"
    and a2 :: "'b::fs dim2_dx_vctx"
    and a3 :: "'b::fs dim2_dx_proc"
    and a4 :: "'b::fs dim2_dx_action"
    and a5 :: "'b::fs dim2_dx_proc"
  shows
  "dim2_dx_lts a0 a1 a2 a3 a4 a5 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5)"
proof (rule iffI)
  assume step: "dim2_dx_lts a0 a1 a2 a3 a4 a5"
  show "\<forall>RR. ((\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5"
  proof (intro allI impI)
    fix RR :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_action \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))"
    have rule0: "\<And>G a n T K P k. G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<Longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P"
      by (rule closed[THEN conjunct1, rule_format]; assumption)
    have rule1: "\<And>G e D x T z k P Q. dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> inj_on z (ri_resources k e) \<Longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<Longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<Longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<Longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q"
      by (rule closed[THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule2: "\<And>G a D T v k. G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_adm T v D \<Longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<Longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule3: "\<And>G a b K T k. G a = Some D2DName \<Longrightarrow> G b = Some K \<Longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<Longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule4: "\<And>k G T P l P' Q. RR k G T P l P' \<Longrightarrow> dim2_dx_proc_wf G T Q \<Longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<Longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<Longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<Longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule5: "\<And>G T n k K P l P'. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR k (G(n := Some K)) T P l P' \<Longrightarrow> n \<notin> dim2_dx_action_names l \<Longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<Longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule6: "\<And>n G a k K T P P'. n \<notin> dom G \<Longrightarrow> a \<noteq> n \<Longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<Longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<Longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P'"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule7: "\<And>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<Longrightarrow> RR k G T P0 l P1 \<Longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<Longrightarrow> dim2_dx_lts_ok G T P l Q \<Longrightarrow> RR k G T P l Q"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule8: "\<And>k G T P Q. dim2_dx_red k G T P Q \<Longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<Longrightarrow> RR k G T P DXATau Q"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule9: "\<And>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<Longrightarrow> distinct js \<Longrightarrow> set js \<noteq> {} \<Longrightarrow> set js \<subset> dom d \<Longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<Longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<Longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<Longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<Longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q')"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]; assumption)
    from step show "RR a0 a1 a2 a3 a4 a5"
      apply (induction rule: dim2_dx_lts.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5"
  let ?RR = "dim2_dx_lts :: ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_action \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
  have closed: "(\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> ?RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> ?RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> ?RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> ?RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. ?RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> ?RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> ?RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> ?RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> ?RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> ?RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> ?RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> ?RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. ?RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> ?RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_lts.LNIn; assumption)
    apply (rule dim2_dx_lts.LVIn; assumption)
    apply (rule dim2_dx_lts.LVOut; assumption)
    apply (rule dim2_dx_lts.LNOut; assumption)
    apply (rule dim2_dx_lts.LPar; assumption)
    apply (rule dim2_dx_lts.LRes; assumption)
    apply (rule dim2_dx_lts.LOpen; assumption)
    apply (rule dim2_dx_lts.LCong; assumption)
    apply (rule dim2_dx_lts.LTau; assumption)
    apply (rule dim2_dx_lts.LVFill; assumption)
    done
  show "dim2_dx_lts a0 a1 a2 a3 a4 a5"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_lts_least:
  "dim2_dx_lts = (\<lambda>a0 a1 a2 a3 a4 a5. \<forall>RR. ((\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5)"
  by (intro ext, rule dim2_dx_old_lts_least_point)

lemma dim2_dx_new_lts_least_point:
  fixes a0 :: "ri_discipline"
    and a1 :: "'d::{fs,ab_group_add} ri_nctx"
    and a2 :: "'d::{fs,ab_group_add} ri_vctx"
    and a3 :: "'d::{fs,ab_group_add} ri_proc"
    and a4 :: "'d::{fs,ab_group_add} ri_action"
    and a5 :: "'d::{fs,ab_group_add} ri_proc"
  shows
  "ri_lts a0 a1 a2 a3 a4 a5 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5)"
proof (rule iffI)
  assume step: "ri_lts a0 a1 a2 a3 a4 a5"
  show "\<forall>RR. ((\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5"
  proof (intro allI impI)
    fix RR :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_action \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))"
    have rule0: "\<And>G a n T K P k. G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<Longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P"
      by (rule closed[THEN conjunct1, rule_format]; assumption)
    have rule1: "\<And>G e D x T z k P Q. ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> inj_on z (ri_resources k e) \<Longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<Longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<Longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<Longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
      by (rule closed[THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule2: "\<And>G a D T v k. G a = Some (RIValueKind D) \<Longrightarrow> ri_value_adm T v D \<Longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<Longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule3: "\<And>G a b K T k. G a = Some RINameKind \<Longrightarrow> G b = Some K \<Longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<Longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule4: "\<And>k G T P l P' Q. RR k G T P l P' \<Longrightarrow> ri_proc_wf G T Q \<Longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<Longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<Longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<Longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule5: "\<And>G T n k K P l P'. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR k (G(n := Some K)) T P l P' \<Longrightarrow> n \<notin> ri_action_names l \<Longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<Longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule6: "\<And>n G a k K T P P'. n \<notin> dom G \<Longrightarrow> a \<noteq> n \<Longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<Longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<Longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P'"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule7: "\<And>G T P P0 k l P1 Q. ri_sc G T P P0 \<Longrightarrow> RR k G T P0 l P1 \<Longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<Longrightarrow> ri_lts_ok G T P l Q \<Longrightarrow> RR k G T P l Q"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule8: "\<And>k G T P Q. ri_red k G T P Q \<Longrightarrow> ri_lts_ok G T P RITau Q \<Longrightarrow> RR k G T P RITau Q"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)
    have rule9: "\<And>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<Longrightarrow> distinct js \<Longrightarrow> set js \<noteq> {} \<Longrightarrow> set js \<subset> dom d \<Longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<Longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<Longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<Longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<Longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
      by (rule closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]; assumption)
    from step show "RR a0 a1 a2 a3 a4 a5"
      apply (induction rule: ri_lts.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5"
  let ?RR = "ri_lts :: ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_action \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
  have closed: "(\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> ?RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> ?RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> ?RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> ?RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. ?RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> ?RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> ?RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> ?RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> ?RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> ?RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> ?RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> ?RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. ?RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> ?RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))"
    apply (intro conjI allI impI)
    apply (rule ri_lts.LNIn; assumption)
    apply (rule ri_lts.LVIn; assumption)
    apply (rule ri_lts.LVOut; assumption)
    apply (rule ri_lts.LNOut; assumption)
    apply (rule ri_lts.LPar; assumption)
    apply (rule ri_lts.LRes; assumption)
    apply (rule ri_lts.LOpen; assumption)
    apply (rule ri_lts.LCong; assumption)
    apply (rule ri_lts.LTau; assumption)
    apply (rule ri_lts.LVFill; assumption)
    done
  show "ri_lts a0 a1 a2 a3 a4 a5"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_lts_least:
  "ri_lts = (\<lambda>a0 a1 a2 a3 a4 a5. \<forall>RR. ((\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5)"
  by (intro ext, rule dim2_dx_new_lts_least_point)

definition dim2_dx_lts_old_closed :: "(ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_action \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool) \<Rightarrow> bool" where
  "dim2_dx_lts_old_closed RR \<longleftrightarrow> (\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero) \<and>
      (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q'))"

lemma dim2_dx_lts_old_least_closed:
  "dim2_dx_lts = (\<lambda>a0 a1 a2 a3 a4 a5. \<forall>RR. dim2_dx_lts_old_closed RR \<longrightarrow> RR a0 a1 a2 a3 a4 a5)"
  unfolding dim2_dx_lts_old_closed_def by (rule dim2_dx_old_lts_least)

definition dim2_dx_lts_new_closed :: "(ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_action \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool) \<Rightarrow> bool" where
  "dim2_dx_lts_new_closed RR \<longleftrightarrow> (\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P) \<and>
      (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q) \<and>
      (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero) \<and>
      (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero) \<and>
      (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)) \<and>
      (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')) \<and>
      (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P') \<and>
      (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q) \<and>
      (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q) \<and>
      (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))"

lemma dim2_dx_lts_new_least_closed:
  "ri_lts = (\<lambda>a0 a1 a2 a3 a4 a5. \<forall>RR. dim2_dx_lts_new_closed RR \<longrightarrow> RR a0 a1 a2 a3 a4 a5)"
  unfolding dim2_dx_lts_new_closed_def by (rule dim2_dx_new_lts_least)

lemma dim2_dx_lts_rule0_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> RR k G T (DXNIn a n K P) (DXANIn a n K) P))
    (\<lambda>RR. (\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> RR k G T (RIPNIn a n K P) (RIANIn a n K) P))"
  by transfer_prover

lemma dim2_dx_lts_rule1_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q))
    (\<lambda>RR. (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> RR k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q))"
  by transfer_prover

lemma dim2_dx_lts_rule2_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> RR k G T (DXVOut a v) (DXAVOut a v) DXZero))
    (\<lambda>RR. (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> RR k G T (RIPVOut a v) (RIAVOut a v) RIPZero))"
  by transfer_prover

lemma dim2_dx_lts_rule3_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> RR k G T (DXNOut a b) (DXANOut a b) DXZero))
    (\<lambda>RR. (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> RR k G T (RIPNOut a b) (RIANOut a b) RIPZero))"
  by transfer_prover

lemma dim2_dx_lts_rule4_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> RR k G T (DXPar P Q) l (DXPar P' Q)))
    (\<lambda>RR. (\<forall>k G T P l P' Q. RR k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> RR k G T (RIPPar P Q) l (RIPPar P' Q)))"
  by transfer_prover

lemma dim2_dx_lts_rule5_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> RR k G T (DXNew n K P) l (DXNew n K P')))
    (\<lambda>RR. (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> RR k G T (RIPNew n K P) l (RIPNew n K P')))"
  by transfer_prover

lemma dim2_dx_lts_rule6_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> RR k G T (DXNew n K P) (DXABOut a n K) P'))
    (\<lambda>RR. (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> RR k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> RR k G T (RIPNew n K P) (RIABOut a n K) P'))"
  by transfer_prover

lemma dim2_dx_lts_rule7_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q))
    (\<lambda>RR. (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> RR k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> RR k G T P l Q))"
  by transfer_prover

lemma dim2_dx_lts_rule8_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> RR k G T P DXATau Q))
    (\<lambda>RR. (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> RR k G T P RITau Q))"
  by transfer_prover

lemma dim2_dx_lts_rule9_transfer:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=)
    (\<lambda>RR. (\<forall>k G T P d P' js u Q Q' R. RR k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> RR k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q')))
    (\<lambda>RR. (\<forall>k G T P d P' js u Q Q' R. RR k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> RR k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')))"
  by transfer_prover

lemma dim2_dx_lts_closed_transfer [transfer_rule]:
  "rel_fun (rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) (=) dim2_dx_lts_old_closed dim2_dx_lts_new_closed"
proof (rule rel_funI)
  fix F :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_action \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    and J :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool"
  assume fj: "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) F J"

  have r0: "(\<forall>G a n T K P k. G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> dim2_dx_lts_ok G T (DXNIn a n K P) (DXANIn a n K) P \<longrightarrow> F k G T (DXNIn a n K P) (DXANIn a n K) P) = (\<forall>G a n T K P k. G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<longrightarrow> J k G T (RIPNIn a n K P) (RIANIn a n K) P)"
    by (rule dim2_dx_lts_rule0_transfer[THEN rel_funD, of F J], rule fj)
  have r1: "(\<forall>G e D x T z k P Q. dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> dim2_dx_proc_subst G (T(x := Some D)) G (dim2_dx_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> dim2_dx_lts_ok G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q \<longrightarrow> F k G T (DXVIn e x P) (DXADemand (ri_canonical_demand k e z)) Q) = (\<forall>G e D x T z k P Q. ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> inj_on z (ri_resources k e) \<longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<longrightarrow> ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<longrightarrow> ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<longrightarrow> J k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q)"
    by (rule dim2_dx_lts_rule1_transfer[THEN rel_funD, of F J], rule fj)
  have r2: "(\<forall>G a D T v k. G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> dim2_dx_lts_ok G T (DXVOut a v) (DXAVOut a v) DXZero \<longrightarrow> F k G T (DXVOut a v) (DXAVOut a v) DXZero) = (\<forall>G a D T v k. G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<longrightarrow> J k G T (RIPVOut a v) (RIAVOut a v) RIPZero)"
    by (rule dim2_dx_lts_rule2_transfer[THEN rel_funD, of F J], rule fj)
  have r3: "(\<forall>G a b K T k. G a = Some D2DName \<longrightarrow> G b = Some K \<longrightarrow> dim2_dx_lts_ok G T (DXNOut a b) (DXANOut a b) DXZero \<longrightarrow> F k G T (DXNOut a b) (DXANOut a b) DXZero) = (\<forall>G a b K T k. G a = Some RINameKind \<longrightarrow> G b = Some K \<longrightarrow> ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<longrightarrow> J k G T (RIPNOut a b) (RIANOut a b) RIPZero)"
    by (rule dim2_dx_lts_rule3_transfer[THEN rel_funD, of F J], rule fj)
  have r4: "(\<forall>k G T P l P' Q. F k G T P l P' \<longrightarrow> dim2_dx_proc_wf G T Q \<longrightarrow> dim2_dx_action_bn l \<inter> dim2_dx_proc_names Q = {} \<longrightarrow> dim2_dx_action_bv l \<inter> dim2_dx_proc_vars Q = {} \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) l (DXPar P' Q) \<longrightarrow> F k G T (DXPar P Q) l (DXPar P' Q)) = (\<forall>k G T P l P' Q. J k G T P l P' \<longrightarrow> ri_proc_wf G T Q \<longrightarrow> ri_action_bn l \<inter> ri_proc_names Q = {} \<longrightarrow> ri_action_bv l \<inter> ri_proc_vars Q = {} \<longrightarrow> ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<longrightarrow> J k G T (RIPPar P Q) l (RIPPar P' Q))"
    by (rule dim2_dx_lts_rule4_transfer[THEN rel_funD, of F J], rule fj)
  have r5: "(\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> F k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> dim2_dx_action_names l \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) l (DXNew n K P') \<longrightarrow> F k G T (DXNew n K P) l (DXNew n K P')) = (\<forall>G T n k K P l P'. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> J k (G(n := Some K)) T P l P' \<longrightarrow> n \<notin> ri_action_names l \<longrightarrow> ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<longrightarrow> J k G T (RIPNew n K P) l (RIPNew n K P'))"
    by (rule dim2_dx_lts_rule5_transfer[THEN rel_funD, of F J], rule fj)
  have r6: "(\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> F k (G(n := Some K)) T P (DXANOut a n) P' \<longrightarrow> dim2_dx_lts_ok G T (DXNew n K P) (DXABOut a n K) P' \<longrightarrow> F k G T (DXNew n K P) (DXABOut a n K) P') = (\<forall>n G a k K T P P'. n \<notin> dom G \<longrightarrow> a \<noteq> n \<longrightarrow> J k (G(n := Some K)) T P (RIANOut a n) P' \<longrightarrow> ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<longrightarrow> J k G T (RIPNew n K P) (RIABOut a n K) P')"
    by (rule dim2_dx_lts_rule6_transfer[THEN rel_funD, of F J], rule fj)
  have r7: "(\<forall>G T P P0 k l P1 Q. dim2_dx_sc G T P P0 \<longrightarrow> F k G T P0 l P1 \<longrightarrow> dim2_dx_sc (dim2_dx_action_nctx G l) (dim2_dx_action_vctx G T l) P1 Q \<longrightarrow> dim2_dx_lts_ok G T P l Q \<longrightarrow> F k G T P l Q) = (\<forall>G T P P0 k l P1 Q. ri_sc G T P P0 \<longrightarrow> J k G T P0 l P1 \<longrightarrow> ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<longrightarrow> ri_lts_ok G T P l Q \<longrightarrow> J k G T P l Q)"
    by (rule dim2_dx_lts_rule7_transfer[THEN rel_funD, of F J], rule fj)
  have r8: "(\<forall>k G T P Q. dim2_dx_red k G T P Q \<longrightarrow> dim2_dx_lts_ok G T P DXATau Q \<longrightarrow> F k G T P DXATau Q) = (\<forall>k G T P Q. ri_red k G T P Q \<longrightarrow> ri_lts_ok G T P RITau Q \<longrightarrow> J k G T P RITau Q)"
    by (rule dim2_dx_lts_rule8_transfer[THEN rel_funD, of F J], rule fj)
  have r9: "(\<forall>k G T P d P' js u Q Q' R. F k G T P (DXADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> dim2_dx_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> dim2_dx_sc G T Q (DXPar (dim2_dx_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G (dim2_dx_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> dim2_dx_lts_ok G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q') \<longrightarrow> F k G T (DXPar P Q) (DXADemand (ri_demand_restrict d (dom d - set js))) (DXPar R Q')) = (\<forall>k G T P d P' js u Q Q' R. J k G T P (RIADemand d) P' \<longrightarrow> distinct js \<longrightarrow> set js \<noteq> {} \<longrightarrow> set js \<subset> dom d \<longrightarrow> ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<longrightarrow> ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<longrightarrow> ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<longrightarrow> ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<longrightarrow> J k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q'))"
    by (rule dim2_dx_lts_rule9_transfer[THEN rel_funD, of F J], rule fj)
  show "dim2_dx_lts_old_closed F = dim2_dx_lts_new_closed J"
    unfolding dim2_dx_lts_old_closed_def dim2_dx_lts_new_closed_def
    by (simp only: r0 r1 r2 r3 r4 r5 r6 r7 r8 r9)
qed

lemma dim2_dx_lts_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) dim2_dx_lts ri_lts"
  unfolding dim2_dx_lts_old_least_closed dim2_dx_lts_new_least_closed by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Residual_Alpha.thy: ri_lts_class.\<close>
definition dim2_dx_lts_class :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ('b dim2_dx_action \<times> 'b dim2_dx_proc) set \<Rightarrow> bool" where
  "dim2_dx_lts_class k G T P C \<longleftrightarrow> (\<exists>l Q. dim2_dx_lts k G T P l Q \<and> C = dim2_dx_residual_class G T l Q)"

lemma dim2_dx_lts_class_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun (rel_set (rel_prod dim2_dx_action_rel dim2_dx_graph)) (=)))))) dim2_dx_lts_class ri_lts_class"
  unfolding dim2_dx_lts_class_def ri_lts_class_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Demand_Completion.thy: ri_demand_completion.\<close>
definition dim2_dx_demand_completion :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ri_demand \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_demand_completion k G T P d Q \<longleftrightarrow>
    (\<forall>u zs. dim2_dx_demand_assignment G T d u \<longrightarrow> distinct zs \<longrightarrow> set zs = dom d \<longrightarrow>
      (\<exists>R. dim2_dx_proc_subst G (dim2_dx_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      dim2_dx_red k G T (DXPar (dim2_dx_demand_providers d u zs) P) R))"

lemma dim2_dx_demand_completion_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun (=) (rel_fun dim2_dx_graph (=))))))) dim2_dx_demand_completion ri_demand_completion"
  unfolding dim2_dx_demand_completion_def ri_demand_completion_def by transfer_prover


end
