theory RI_Seal_Raw_NIn_Inversion
  imports RI_Owner_NIn_Restriction
begin

lemma ri_owner_nin_prefix_empty:
  "ri_owner_nin_transport k G T (RIPNIn a m M P) c b L Q"
proof (rule ri_owner_nin_transportI)
  fix n K A assume nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K (RIPNIn a m M P) A"
  from ri_owner_extract_nin_impossible ext_at
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn c b L) B \<and>
    ri_sc (G(b := Some L)) T Q (RIPNew n K B)" by (rule notE)
qed

lemma ri_owner_nin_transport_aux:
  assumes st: "ri_lts k G T P l Q" and eq_at: "l = RIANIn a b L"
  shows "ri_owner_nin_transport k G T P a b L Q"
  using st eq_at
proof (induction arbitrary: a b L rule: ri_lts.induct)
  case LNIn
  show ?case by (rule ri_owner_nin_prefix_empty)
next
  case LVIn then show ?case by simp
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_owner_nin_par, fact LPar.hyps(1)[unfolded LPar.prems],
      rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case LRes
  show ?case by (rule ri_owner_nin_new, fact LRes.hyps(3), fact LRes.hyps(1), fact LRes.hyps(2),
      fact LRes.hyps(4)[unfolded LRes.prems], rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_owner_nin_cong, fact LCong.hyps(1), fact LCong.hyps(2)[unfolded LCong.prems],
      rule LCong.IH, fact LCong.prems,
      fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps])
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_owner_nin_transport_all:
  assumes st: "ri_lts k G T P (RIANIn a b L) Q"
  shows "ri_owner_nin_transport k G T P a b L Q"
  by (rule ri_owner_nin_transport_aux, fact st, rule refl)

lemma ri_seal_raw_nin_inversion:
  assumes nf: "n \<notin> dom G" and nb: "n \<noteq> b"
    and outer_at: "ri_lts k G T (RIPNew n K P) (RIANIn a b L) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIANIn a b L) S \<and>
    ri_sc (G(b := Some L)) T Q (RIPNew n K S)"
proof -
  have body_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_lts_source, fact outer_at, fact nf)
  have ext_at: "ri_owner_extract G T n K (RIPNew n K P) P"
    by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  note tr = ri_owner_nin_transport_all[OF outer_at]
  show ?thesis by (fact ri_owner_nin_transport_at[OF tr nb ext_at])
qed

end
