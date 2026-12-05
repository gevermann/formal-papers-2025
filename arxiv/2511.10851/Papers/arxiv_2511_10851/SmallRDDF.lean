module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.SmoothDegreeDDF

/-!
# Deterministic Small-`|R|` Distinct-Degree Factorization (Lemma 4.6)

This module completes the deterministic worklist distinct-degree factorization algorithm
`ddfSmallRProg` for Lemma 4.6 (`\label{lem:small-R}`, `distinct_degree_factor.tex` lines 280–336)
of Chris Umans and Siki Wang, `arXiv:2511.10851`, proved under standard Lean axioms:

* `Papers.arxiv_2511_10851.ddfSmallRProg`, `Papers.arxiv_2511_10851.ddfSmallRProg_eval`:
  repaired Algorithm 1 worklist distinct-degree factorization program and exact evaluation.
* `Papers.arxiv_2511_10851.ddfSmallRProg_bitCost_of_highQPower_le`,
  `Papers.arxiv_2511_10851.ddfSmallRProg_bitCost_quasiLinear_le`,
  `Papers.arxiv_2511_10851.ddfSmallRProg_bitCost_ku_le`: bit-cost bounds under general,
  quasi-linear, and Kedlaya–Umans modular composition.
* `Papers.arxiv_2511_10851.ddfSmallRProg_twoVarRecurrence_le`: specialization of Lemma 4.5.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

section SmallRDDFOuter

private lemma evalExpr_listEraseIdx {F : Type u} [Field F] {a}
    (xs : List (Computability.ValTy.Sem F a)) (i : ULift.{u} ℕ) :
    Computability.evalExpr F (.listEraseIdx xs i) = xs.eraseIdx i.down := rfl

private lemma bitCostExpr_listEraseIdx {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ) {a}
    (xs : List (Computability.ValTy.Sem F a)) (i : ULift.{u} ℕ) :
    Computability.bitCostExpr F mc (.listEraseIdx xs i) = xs.length + 1 := rfl

private def smallROuterStepExpr {V : Computability.ValTy → Type u}
    (st : V SmallRStateTy) : Computability.AlgExpr V SmallRStateTy :=
  .letBind (.fst st) fun act ↦
  .letBind (.snd st) fun lvs ↦
  .letBind (.listLength act) fun actLen ↦
  .letBind (.natLit 0) fun z ↦
  .letBind (.natEq actLen z) fun isEmpty ↦
  .ite isEmpty (.var st)
    (.letBind .polyOne fun oneP ↦
     .letBind .nil fun empN ↦
     .letBind (.pair oneP empN) fun defNode ↦
     .letBind (.listGetD act z defNode) fun hd ↦
     .letBind (.natLit 1) fun oneN ↦
     .letBind (.listDrop oneN act) fun actTail ↦
     .letBind (.fst hd) fun u ↦
     .letBind (.snd hd) fun S ↦
     .letBind (balancedNatProdProg.expr S) fun P_S ↦
     .letBind (.listLength S) fun sLen ↦
     .letBind (.pair z oneP) fun initBp ↦
     .letBind (.pair u initBp) fun initIn ↦
     .letBind (.natIter sLen initIn fun j cur ↦ smallRInnerStepExpr u S P_S j cur) fun finIn ↦
     .letBind (.fst finIn) fun w1 ↦
     .letBind (.snd finIn) fun bp ↦
     .letBind (.fst bp) fun bestIdx ↦
     .letBind (.snd bp) fun bestWr ↦
     .letBind (.polyDeg w1) fun dw1 ↦
     .letBind (.polyDeg bestWr) fun dwr ↦
     .letBind (.natLe dwr dw1) fun useW1 ↦
     .ite useW1
       (.letBind (.pair w1 P_S) fun lf ↦
        .letBind (.cons lf lvs) fun lvs1 ↦
        .letBind (.pair actTail lvs1) fun st1 ↦
        .letBind (.polyDivByMonic u w1) fun q ↦
        smallRPushNodeExpr q S st1)
       (.letBind (.listEraseIdx S bestIdx) fun S' ↦
        .letBind (.pair actTail lvs) fun st0 ↦
        .letBind (smallRPushNodeExpr bestWr S' st0) fun st1 ↦
        .letBind (.polyDivByMonic u bestWr) fun q ↦
        smallRPushNodeExpr q S st1))

private def smallRLeafToDdfStepExpr {V : Computability.ValTy → Type u}
    (oneP : V .poly) (oneN : V .nat)
    (acc : V (.list (.list .poly))) (lf : V SmallRLeafTy) :
    Computability.AlgExpr V (.list (.list .poly)) :=
  .letBind (.fst lf) fun g ↦
  .letBind (.snd lf) fun deg ↦
  .letBind (.polyDeg g) fun dg ↦
  .letBind (.listReplicate dg oneP) fun rep ↦
  .letBind (.natSub deg oneN) fun idx ↦
  .letBind (.listSet rep idx g) fun fs ↦
  .cons fs acc

/-- Deterministic small-`|R|` distinct-degree factorization program (Lemma 4.6): iteratively
splits `(w, R)` via repaired Algorithm 1
until all active nodes reach degree `≤ 1`, converts single-degree leaves into degree-bucketed
lists, and merges them via `bucketGroupProg`. -/
def ddfSmallRProg :
    Computability.AlgProg.{u} (.prod .poly (.list .nat)) (.list .poly) where
  expr inp :=
    .letBind (.fst inp) fun w ↦
    .letBind (.snd inp) fun R ↦
    .letBind (.polyDeg w) fun dw ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natEq dw z) fun isDeg0 ↦
    .ite isDeg0 .nil
      (.letBind .nil fun empAct ↦
       .letBind .nil fun empLvs ↦
       .letBind (.pair empAct empLvs) fun empSt ↦
       .letBind (smallRPushNodeExpr w R empSt) fun initSt ↦
       .letBind (.listLength R) fun rLen ↦
       .letBind (.natLit 1) fun oneN ↦
       .letBind (.natAdd rLen oneN) fun rLen1 ↦
       .letBind (.natMul dw rLen1) fun maxSteps ↦
       .letBind (.natIter maxSteps initSt fun _ st ↦ smallROuterStepExpr st) fun finSt ↦
       .letBind (.snd finSt) fun finLvs ↦
       .letBind .polyOne fun oneP ↦
       .letBind .nil fun empDdfs ↦
       .letBind (.listFoldl finLvs empDdfs (smallRLeafToDdfStepExpr oneP oneN)) fun leafDdfs ↦
       .letBind (.pair leafDdfs dw) fun bgInp ↦
       bucketGroupProg.expr bgInp)

private lemma subperm_prod_dvd {xs ys : List ℕ} (h : xs.Subperm ys) : xs.prod ∣ ys.prod := by
  rcases h with ⟨zs, hp, hsub⟩
  rw [← hp.prod_eq]
  clear hp
  induction hsub with
  | slnil => simp
  | cons a _ ih => rw [List.prod_cons]; exact ih.trans (dvd_mul_left _ _)
  | cons_cons a _ ih => rw [List.prod_cons, List.prod_cons]; exact mul_dvd_mul_left a ih

private lemma exists_irreducible_dvd_of_pos_deg {F : Type u} [Field F] {f : F[X]}
    (hf_mon : f.Monic) (hd : 1 ≤ f.natDegree) :
    ∃ p : F[X], Irreducible p ∧ p ∣ f := by
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  exact WfDvdMonoid.exists_irreducible_factor hnu hf_mon.ne_zero

private lemma length_le_sum_of_one_le {α : Type*} (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, 1 ≤ f x) → xs.length ≤ (xs.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := h x List.mem_cons_self
      have h2 := length_le_sum_of_one_le f xs (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
      omega

private lemma smallROuterStepExpr_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (_hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg)
    {st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)}
    (hst : SmallRStateValid w R st) :
    let st' := Computability.evalExpr F (smallROuterStepExpr st)
    let Z_unit := H_deg +
      32 * (Computability.bitLen (2 * w.natDegree + 2)) ^ 2 *
        (Computability.bitLen (Fintype.card F)) ^ 2 +
      64 * (Computability.bitLen (R.length + 2)) ^ 3 *
        Computability.bitLen (P + 2) *
        (Computability.bitLen (Computability.bitLen (P + 2))) ^ 2 + 64
    SmallRStateValid w R st' ∧
      (st.1 = [] → st' = st ∧ Computability.bitCostExpr F mc (smallROuterStepExpr st) ≤ 10) ∧
      (st.1 ≠ [] →
        smallRPhi st'.1 + 1 ≤ smallRPhi st.1 ∧
        Computability.bitCostExpr F mc (smallROuterStepExpr st) ≤
          (R.length + 1) * (smallRPhi st.1 - smallRPhi st'.1) * ((R.length + 1) * Z_unit)) := by
  intro st' Z_unit
  have hst'_def : Computability.evalExpr F (smallROuterStepExpr st) = st' := rfl
  clear_value st'
  set U_step := (R.length + 1) * Z_unit
  rcases st with ⟨act, lvs⟩
  cases act with
  | nil =>
    have hev : st' = ([], lvs) := by
      rw [← hst'_def]; simp [smallROuterStepExpr]
    have hc : Computability.bitCostExpr F mc (smallROuterStepExpr ([], lvs)) ≤ 10 := by
      simp [smallROuterStepExpr]
    exact ⟨hev ▸ hst, fun _ ↦ ⟨hev, hc⟩, fun hne ↦ absurd rfl hne⟩
  | cons hd actTail =>
    rcases hd with ⟨u, S_u⟩
    have hnd_valid : SmallRNodeValid R (u, S_u) := hst.1 (u, S_u) List.mem_cons_self
    obtain ⟨hu_mon, hu_sq, hd2, hS_len1, hS_sub, hu_dvd⟩ := hnd_valid
    dsimp only at hu_mon hu_sq hd2 hS_len1 hS_sub hu_dvd
    have hu_le_w : u.natDegree ≤ w.natDegree :=
      (stateValid_deg_bounds hst).2 (u, S_u) List.mem_cons_self
    have hact_len_le : actTail.length + 1 ≤ w.natDegree := by
      have hsum_d := (stateValid_deg_bounds hst).1
      have hlen_sum : ((u, S_u) :: actTail).length ≤
          (((u, S_u) :: actTail).map (fun ns ↦ ns.1.natDegree)).sum :=
        length_le_sum_of_one_le _ _ (fun ns hns ↦ Nat.le_of_succ_le (hst.1 ns hns).2.2.1)
      rw [List.map_map] at hsum_d
      change (((u, S_u) :: actTail).map (fun ns ↦ ns.1.natDegree)).sum + _ = w.natDegree at hsum_d
      rw [List.length_cons] at hlen_sum
      exact hlen_sum.trans (Nat.le_of_add_right_le hsum_d.le)
    set S : List ℕ := S_u.map ULift.down
    have hSu_eq : S_u = S.map ULift.up := by simp [S, Function.comp_def]
    have hS_len_eq : S.length = S_u.length := List.length_map _
    have hS_le_R : S.length ≤ R.length := hS_sub.length_le
    have hS_prime : ∀ r ∈ S, r.Prime := fun r hr ↦ hR_prime r (hS_sub.subset hr)
    have hS_pos : ∀ r ∈ S, 1 ≤ r := fun r hr ↦ (hS_prime r hr).one_le
    have hR_pos : ∀ r ∈ R, 1 ≤ r := fun r hr ↦ (hR_prime r hr).one_le
    have hPS_le_P : S.prod ≤ P :=
      (Nat.le_of_dvd (List.one_le_prod_of_one_le hR_pos) (subperm_prod_dvd hS_sub)).trans hP
    have hbp_ev : Computability.evalExpr F (balancedNatProdProg.expr S_u) = ULift.up S.prod := by
      rw [hSu_eq]
      have h := evalExpr_prog balancedNatProdProg (R := F) (β := ℕ) S
      change Computability.evalExpr F (balancedNatProdProg.expr (S.map ULift.up)) =
        ULift.up (balancedNatProdProg.eval F S) at h
      rw [(balancedNatProdProg_spec (F := F) mc S hS_pos).1] at h
      exact h
    have hbp_c : Computability.bitCostExpr F mc (balancedNatProdProg.expr S_u) =
        balancedNatProdProg.bitCost F mc S := by
      rw [hSu_eq]; exact bitCostExpr_prog mc balancedNatProdProg (R := F) S
    have hin := smallRInner_spec mc hu_mon hd2 hS_prime hPS_le_P
      (fun e he ↦ hHQ u hu_mon (Nat.le_of_succ_le hd2) hu_le_w e he)
    dsimp only at hin
    generalize hfinIn_def : Computability.evalExpr F
      (.natIter (ULift.up S.length) (u, (ULift.up 0, (1 : F[X])))
        fun j cur ↦ smallRInnerStepExpr u (S.map ULift.up) (ULift.up S.prod) j cur) = finIn
      at hin
    obtain ⟨hfin_w1, hfin_max, hfin_case, hfin_c⟩ := hin
    generalize hc_inner_def : Computability.bitCostExpr F mc
      (.natIter (ULift.up S.length) (u, (ULift.up 0, (1 : F[X])))
        fun j cur ↦ smallRInnerStepExpr u (S.map ULift.up) (ULift.up S.prod) j cur) = c_inner
      at hfin_c
    have hw1_ddf := alg1W1_eq_distinctDegreeFactor hu_mon hu_sq hS_prime hu_dvd
    obtain ⟨_, _, hcand_props, w_opt, hw_opt_mem, hw_opt_pos, hw_opt_deg⟩ :=
      alg1_pigeonhole_split hu_mon hu_sq (Nat.le_of_succ_le hd2) hS_prime hu_dvd
    have htail_act : ∀ ns ∈ actTail, SmallRNodeValid R ns := fun ns hns ↦
      hst.1 ns (List.mem_cons_of_mem _ hns)
    have hlvs_val : ∀ lf ∈ lvs, SmallRLeafValid lf := hst.2.1
    have hprod_base : u * ((actTail.map Prod.fst).prod * (lvs.map Prod.fst).prod) = w := by
      have hp := hst.2.2; simp only [List.map_cons, List.prod_cons] at hp
      linear_combination hp
    have hphi_head : smallRPhi ((u, S_u) :: actTail) =
        u.natDegree * (S.length + 1) + smallRPhi actTail := by
      simp [hS_len_eq]
    have hlen_ne0 : decide (actTail.length + 1 = 0) = false := by simp
    -- Evaluate `st'` cleanly into the `if` over `finIn.2.2.natDegree ≤ finIn.1.natDegree`
    have hst'_eq : st' =
        if finIn.2.2.natDegree ≤ finIn.1.natDegree then
          smallRPushNodeSem (u /ₘ finIn.1) (S.map ULift.up)
            (actTail, (finIn.1, ULift.up S.prod) :: lvs)
        else
          smallRPushNodeSem (u /ₘ finIn.2.2) (S.map ULift.up)
            (smallRPushNodeSem finIn.2.2 ((S.map ULift.up).eraseIdx finIn.2.1.down)
              (actTail, lvs)) := by
      rw [← hst'_def]; dsimp only [smallROuterStepExpr]
      rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
        evalExpr_letBind, evalExpr_listLength, List.length_cons,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
      simp only [hlen_ne0, Bool.false_eq_true, ↓reduceIte]
      rw [evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind, evalExpr_nil,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind, evalExpr_listGetD,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_listDrop,
        evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        evalExpr_letBind, hbp_ev, evalExpr_letBind, evalExpr_listLength,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind, evalExpr_pair, evalExpr_letBind]
      rw [hSu_eq, show (S.map (ULift.up : ℕ → ULift.{u} ℕ)).length = S.length from
        List.length_map _, hfinIn_def]
      simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_natLe,
        evalExpr_ite, decide_eq_true_eq]
      split_ifs with huse
      · simp only [evalExpr_pair, evalExpr_cons, evalExpr_polyDivByMonic]
        exact (smallRPushNodeExpr_spec (F := F) mc _ _ _).1
      · simp only [evalExpr_listEraseIdx, evalExpr_pair, evalExpr_polyDivByMonic]
        rw [(smallRPushNodeExpr_spec (F := F) mc finIn.2.2 _ (actTail, lvs)).1,
          (smallRPushNodeExpr_spec (F := F) mc (u /ₘ finIn.2.2) _ _).1]
    -- Prove validity and potential drop in both branches
    have hvalid_and_phi : SmallRStateValid w R st' ∧
        smallRPhi st'.1 + 1 ≤ smallRPhi ((u, S_u) :: actTail) ∧
        u.natDegree ≤ (R.length + 1) * (smallRPhi ((u, S_u) :: actTail) - smallRPhi st'.1) := by
      rw [hst'_eq]
      split_ifs with huse
      · -- Case `useW1`: `w1` achieves the maximum candidate degree
        have hw_opt_le : w_opt.natDegree ≤ finIn.1.natDegree := by
          rw [hfin_w1] at huse ⊢
          rcases List.mem_cons.mp hw_opt_mem with rfl | hmem
          · exact le_rfl
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
            exact (hfin_max r hr).trans huse
        have hw1_pos : 1 ≤ finIn.1.natDegree := hw_opt_pos.trans hw_opt_le
        have hu_le_w1 : u.natDegree ≤ (S.length + 1) * finIn.1.natDegree :=
          hw_opt_deg.trans (Nat.mul_le_mul_left _ hw_opt_le)
        obtain ⟨hw1_mon, hw1_sq, hw1_dvd⟩ := hcand_props finIn.1 (hfin_w1 ▸ List.mem_cons_self)
        have hw1_le_u : finIn.1.natDegree ≤ u.natDegree :=
          Polynomial.natDegree_le_of_dvd hw1_dvd hu_mon.ne_zero
        obtain ⟨p0, hp0_irr, hp0_dvd⟩ := exists_irreducible_dvd_of_pos_deg hw1_mon hw1_pos
        have hp0_deg : p0.natDegree = S.prod := by
          rw [hfin_w1, hw1_ddf] at hp0_dvd
          exact ((irreducible_dvd_distinctDegreeFactor_iff hu_mon.ne_zero hp0_irr).mp hp0_dvd).2
        have hPS_pos : 1 ≤ S.prod := hp0_deg ▸ hp0_irr.natDegree_pos
        have hPS_le_w1 : S.prod ≤ finIn.1.natDegree :=
          hp0_deg ▸ Polynomial.natDegree_le_of_dvd hp0_dvd hw1_mon.ne_zero
        have hlf_w1 : SmallRLeafValid (finIn.1, ULift.up S.prod) := by
          refine ⟨hw1_mon, hw1_sq, hw1_pos, hPS_pos, hPS_le_w1, fun p hp hp_d ↦ ?_⟩
          rw [hfin_w1, hw1_ddf] at hp_d
          exact ((irreducible_dvd_distinctDegreeFactor_iff hu_mon.ne_zero hp).mp hp_d).2
        obtain ⟨hmul_q, hq_mon, hq_sq, hq_dvd, hq_deg⟩ :=
          monic_divByMonic_of_dvd hu_mon hu_sq hw1_mon hw1_dvd
        have hpush := pushNodeSem_preserves (R := R) (S := S.map ULift.up.{u})
          (st := (actTail, (finIn.1, ULift.up S.prod) :: lvs)) hq_mon hq_sq
          (by simpa [Function.comp_def] using hS_sub)
          (fun p hp hpd ↦ by simpa [Function.comp_def] using hu_dvd p hp (hpd.trans hq_dvd))
          htail_act
          (fun lf hmem ↦ (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hlf_w1) (hlvs_val lf))
        obtain ⟨hact', hlvs', hprod', hphi'⟩ := hpush
        rw [List.length_map] at hphi'
        have hprod_tot : ((smallRPushNodeSem (u /ₘ finIn.1) (S.map ULift.up)
              (actTail, (finIn.1, ULift.up S.prod) :: lvs)).1.map Prod.fst).prod *
            ((smallRPushNodeSem (u /ₘ finIn.1) (S.map ULift.up)
              (actTail, (finIn.1, ULift.up S.prod) :: lvs)).2.map Prod.fst).prod = w := by
          rw [hprod', List.map_cons, List.prod_cons]
          calc (u /ₘ finIn.1) * ((actTail.map Prod.fst).prod *
                (finIn.1 * (lvs.map Prod.fst).prod))
              = (finIn.1 * (u /ₘ finIn.1)) *
                  ((actTail.map Prod.fst).prod * (lvs.map Prod.fst).prod) := by ring
            _ = w := by rw [hmul_q, hprod_base]
        have hphi_drop : smallRPhi (smallRPushNodeSem (u /ₘ finIn.1) (S.map ULift.up)
              (actTail, (finIn.1, ULift.up S.prod) :: lvs)).1 +
            finIn.1.natDegree * (S.length + 1) ≤ smallRPhi ((u, S_u) :: actTail) := by
          rw [hq_deg] at hphi'; dsimp only at hphi'; rw [hphi_head]
          have hsub_eq : (u.natDegree - finIn.1.natDegree) * (S.length + 1) +
              finIn.1.natDegree * (S.length + 1) = u.natDegree * (S.length + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hw1_le_u]
          linarith only [hphi', hsub_eq]
        have hw1_S1 : 1 ≤ finIn.1.natDegree * (S.length + 1) :=
          Nat.mul_pos hw1_pos (Nat.succ_pos _)
        refine ⟨⟨hact', hlvs', hprod_tot⟩, by linarith only [hphi_drop, hw1_S1], ?_⟩
        have hdiff : finIn.1.natDegree * (S.length + 1) ≤
            smallRPhi ((u, S_u) :: actTail) - smallRPhi (smallRPushNodeSem (u /ₘ finIn.1)
              (S.map ULift.up) (actTail, (finIn.1, ULift.up S.prod) :: lvs)).1 :=
          Nat.le_sub_of_add_le' hphi_drop
        calc u.natDegree ≤ (S.length + 1) * finIn.1.natDegree := hu_le_w1
          _ = finIn.1.natDegree * (S.length + 1) := mul_comm _ _
          _ ≤ smallRPhi ((u, S_u) :: actTail) - _ := hdiff
          _ ≤ (R.length + 1) * (smallRPhi ((u, S_u) :: actTail) - _) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      · -- Case `¬ useW1`: `bestWr` achieves strictly larger degree than `w1`
        have hlt_deg : finIn.1.natDegree < finIn.2.2.natDegree := Nat.lt_of_not_ge huse
        have hw_opt_le : w_opt.natDegree ≤ finIn.2.2.natDegree := by
          rcases List.mem_cons.mp hw_opt_mem with rfl | hmem
          · rw [← hfin_w1]; exact hlt_deg.le
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
            exact hfin_max r hr
        have hbwr_pos : 1 ≤ finIn.2.2.natDegree := hw_opt_pos.trans hw_opt_le
        have hu_le_bwr : u.natDegree ≤ (S.length + 1) * finIn.2.2.natDegree :=
          hw_opt_deg.trans (Nat.mul_le_mul_left _ hw_opt_le)
        have hidx_spec : ∃ (hj : finIn.2.1.down < S.length),
            finIn.2.2 = alg1Wr u S.prod (S[finIn.2.1.down]'hj) := by
          rcases hfin_case with h1 | hok
          · rw [h1, Polynomial.natDegree_one] at hbwr_pos
            exact absurd hbwr_pos (by decide)
          · exact hok
        obtain ⟨hidx_lt, hbwr_eq⟩ := hidx_spec
        have hbwr_mem : finIn.2.2 ∈ alg1W1 u S :: S.map (alg1Wr u S.prod) :=
          List.mem_cons_of_mem _ (hbwr_eq ▸ List.mem_map_of_mem (List.getElem_mem hidx_lt))
        obtain ⟨hbwr_mon, hbwr_sq, hbwr_dvd⟩ := hcand_props finIn.2.2 hbwr_mem
        have hbwr_le_u : finIn.2.2.natDegree ≤ u.natDegree :=
          Polynomial.natDegree_le_of_dvd hbwr_dvd hu_mon.ne_zero
        set idx := finIn.2.1.down
        have hS'_map : ((S.map (ULift.up : ℕ → ULift.{u} ℕ)).eraseIdx idx).map ULift.down =
            S.eraseIdx idx := by
          rw [← List.eraseIdx_map, List.map_map]; simp [Function.comp_def]
        have hS'_sub : (S.eraseIdx idx).Subperm R :=
          (List.eraseIdx_sublist S idx).subperm.trans hS_sub
        have hS'_prod : S.prod / S[idx] = (S.eraseIdx idx).prod := by
          rw [list_prod_eraseIdx S hidx_lt,
            Nat.mul_div_right _ (hS_prime S[idx] (List.getElem_mem hidx_lt)).pos]
        have hbwr_irr_dvd : ∀ p : F[X], Irreducible p → p ∣ finIn.2.2 →
            p.natDegree ∣ (S.eraseIdx idx).prod := by
          intro p hp hpd
          rw [hbwr_eq, alg1Wr_eq] at hpd
          rw [monicGcd_X_pow_card_pow_sub_X hu_mon hu_sq,
            irreducible_dvd_dvdDegFactor_iff hu_mon.ne_zero hp, hS'_prod] at hpd
          exact hpd.2
        have hpush1 := pushNodeSem_preserves (R := R)
          (S := (S.map ULift.up.{u}).eraseIdx idx) (st := (actTail, lvs)) hbwr_mon hbwr_sq
          (hS'_map ▸ hS'_sub) (fun p hp hpd ↦ hS'_map ▸ hbwr_irr_dvd p hp hpd)
          htail_act hlvs_val
        set st1 := smallRPushNodeSem finIn.2.2
          ((S.map (ULift.up : ℕ → ULift.{u} ℕ)).eraseIdx idx) (actTail, lvs)
        obtain ⟨hmul_q, hq_mon, hq_sq, hq_dvd, hq_deg⟩ :=
          monic_divByMonic_of_dvd hu_mon hu_sq hbwr_mon hbwr_dvd
        have hpush2 := pushNodeSem_preserves (R := R) (S := S.map ULift.up.{u}) (st := st1)
          hq_mon hq_sq
          (by simpa [Function.comp_def] using hS_sub)
          (fun p hp hpd ↦ by simpa [Function.comp_def] using hu_dvd p hp (hpd.trans hq_dvd))
          hpush1.1 hpush1.2.1
        set st2 := smallRPushNodeSem (u /ₘ finIn.2.2) (S.map ULift.up) st1
        have hprod_tot : (st2.1.map Prod.fst).prod * (st2.2.map Prod.fst).prod = w := by
          rw [hpush2.2.2.1, hpush1.2.2.1]
          calc (u /ₘ finIn.2.2) * (finIn.2.2 *
                ((actTail.map Prod.fst).prod * (lvs.map Prod.fst).prod))
              = (finIn.2.2 * (u /ₘ finIn.2.2)) *
                  ((actTail.map Prod.fst).prod * (lvs.map Prod.fst).prod) := by ring
            _ = w := by rw [hmul_q, hprod_base]
        have hlen_er : ((S.map (ULift.up : ℕ → ULift.{u} ℕ)).eraseIdx idx).length + 1 =
            S.length := by
          rw [List.length_eraseIdx_of_lt (by simpa using hidx_lt), List.length_map]
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hidx_lt))
        have hphi_drop : smallRPhi st2.1 + finIn.2.2.natDegree ≤
            smallRPhi ((u, S_u) :: actTail) := by
          have hp1 := hpush1.2.2.2; rw [hlen_er] at hp1; dsimp only at hp1
          have hp2 := hpush2.2.2.2; rw [List.length_map, hq_deg] at hp2
          rw [hphi_head]
          have hident : (u.natDegree - finIn.2.2.natDegree) * (S.length + 1) +
              finIn.2.2.natDegree * S.length + finIn.2.2.natDegree =
              u.natDegree * (S.length + 1) := by
            have hmul_s : finIn.2.2.natDegree * S.length + finIn.2.2.natDegree =
                finIn.2.2.natDegree * (S.length + 1) := by ring
            rw [add_assoc, hmul_s, ← Nat.add_mul, Nat.sub_add_cancel hbwr_le_u]
          linarith only [hp1, hp2, hident]
        refine ⟨⟨hpush2.1, hpush2.2.1, hprod_tot⟩, by linarith only [hphi_drop, hbwr_pos], ?_⟩
        have hdiff : finIn.2.2.natDegree ≤ smallRPhi ((u, S_u) :: actTail) - smallRPhi st2.1 :=
          Nat.le_sub_of_add_le' hphi_drop
        calc u.natDegree ≤ (S.length + 1) * finIn.2.2.natDegree := hu_le_bwr
          _ ≤ (R.length + 1) * (smallRPhi ((u, S_u) :: actTail) - smallRPhi st2.1) :=
              Nat.mul_le_mul (Nat.add_le_add_right hS_le_R 1) hdiff
    -- Bound the dynamic bit cost of the active step by `u.natDegree * U_step`
    have hcost_active : Computability.bitCostExpr F mc
        (smallROuterStepExpr ((u, S_u) :: actTail, lvs)) ≤ u.natDegree * U_step := by
      have hw1_deg_le : finIn.1.natDegree ≤ u.natDegree := by
        rw [hfin_w1]
        exact Polynomial.natDegree_le_of_dvd (alg1W1_fold_props hu_mon hu_sq S.prod S).2.2.1
          hu_mon.ne_zero
      have hbwr_deg_le : finIn.2.2.natDegree ≤ u.natDegree := by
        rcases hfin_case with h1 | ⟨_, heq⟩
        · rw [h1, Polynomial.natDegree_one]; exact Nat.zero_le _
        · rw [heq]
          exact Polynomial.natDegree_le_of_dvd (Computability.monicGcd_dvd_right _ _)
            hu_mon.ne_zero
      dsimp only [smallROuterStepExpr]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_listLength, evalExpr_listLength, List.length_cons,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
      simp only [hlen_ne0, Bool.false_eq_true, ↓reduceIte]
      rw [bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
        bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_listGetD, evalExpr_listGetD,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_listDrop, evalExpr_listDrop,
        List.length_cons, Nat.min_eq_left (Nat.succ_pos actTail.length),
        bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        bitCostExpr_letBind, hbp_c, hbp_ev,
        bitCostExpr_letBind, bitCostExpr_listLength, evalExpr_listLength,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind]
      rw [hSu_eq, show (S.map (ULift.up : ℕ → ULift.{u} ℕ)).length = S.length from
        List.length_map _, hc_inner_def, hfinIn_def]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
        bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
        bitCostExpr_letBind, bitCostExpr_natLe, evalExpr_natLe, bitCostExpr_ite]
      set qB := Computability.bitLen (Fintype.card F)
      have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
      have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
      set bW := Computability.bitLen (2 * w.natDegree + 2)
      have hbW1 : 1 ≤ bW := Computability.bitLen_pos _
      set bR := Computability.bitLen (R.length + 2)
      have hbR1 : 1 ≤ bR := Computability.bitLen_pos _
      set bP := Computability.bitLen (P + 2)
      have hbP1 : 1 ≤ bP := Computability.bitLen_pos _
      set bbP := Computability.bitLen bP
      have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
      have hbW_le : bW ≤ bW ^ 2 * qB ^ 2 :=
        (Nat.le_self_pow (by decide) bW).trans (Nat.le_mul_of_pos_right _ (pow_pos hqB1 2))
      have hqB_le : qB ≤ bW ^ 2 * qB ^ 2 :=
        (Nat.le_self_pow (by decide) qB).trans (Nat.le_mul_of_pos_left _ (pow_pos hbW1 2))
      have hbR_le3 : bR ≤ bR ^ 3 * bP * bbP ^ 2 :=
        (Nat.le_self_pow (by decide) bR).trans
          ((Nat.le_mul_of_pos_right _ hbP1).trans (Nat.le_mul_of_pos_right _ (pow_pos hbbP1 2)))
      have hbp_ub : balancedNatProdProg.bitCost F mc S ≤
          u.natDegree * (R.length + 1) * (48 * bR ^ 3 * bP * bbP ^ 2) := by
        have hsp_b := (balancedNatProdProg_spec (F := F) mc S hS_pos).2
        have hc_bP : S.length + Computability.bitLen (S.prod + 2) + 1 ≤
            2 * (R.length + 1) * bP := by
          have hb_le : Computability.bitLen (S.prod + 2) ≤ bP :=
            Computability.bitLen_mono (Nat.add_le_add_right hPS_le_P 2)
          nlinarith only [hS_le_R, hb_le, hbP1]
        have hbR_le : (Computability.bitLen (S.length + 2)) ^ 3 ≤ bR ^ 3 :=
          Nat.pow_le_pow_left (Computability.bitLen_mono (Nat.add_le_add_right hS_le_R 2)) 3
        have hbbP_le : (Computability.bitLen (Computability.bitLen (S.prod + 2))) ^ 2 ≤ bbP ^ 2 :=
          Nat.pow_le_pow_left (Computability.bitLen_mono
            (Computability.bitLen_mono (Nat.add_le_add_right hPS_le_P 2))) 2
        calc balancedNatProdProg.bitCost F mc S
            ≤ 48 * (2 * (R.length + 1) * bP) * bR ^ 3 * bbP ^ 2 :=
              hsp_b.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 48 hc_bP) hbR_le)
                hbbP_le)
          _ = 2 * ((R.length + 1) * (48 * bR ^ 3 * bP * bbP ^ 2)) := by ring
          _ ≤ u.natDegree * ((R.length + 1) * (48 * bR ^ 3 * bP * bbP ^ 2)) :=
              Nat.mul_le_mul_right _ hd2
          _ = u.natDegree * (R.length + 1) * (48 * bR ^ 3 * bP * bbP ^ 2) := by ring
      have hfp_u : Computability.fastPolyOpCost (u.natDegree + 1) qB ≤
          2 * u.natDegree * bW ^ 2 * qB ^ 2 := by
        rw [Computability.fastPolyOpCost_def]
        have hd_le : u.natDegree + 1 ≤ 2 * u.natDegree := by linarith only [hd2]
        have hb_le : Computability.bitLen (u.natDegree + 1) ≤ bW :=
          Computability.bitLen_mono (by linarith only [hu_le_w])
        calc (u.natDegree + 1) * (Computability.bitLen (u.natDegree + 1)) ^ 2 * qB ^ 2
            ≤ (2 * u.natDegree) * bW ^ 2 * qB ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hd_le (Nat.pow_le_pow_left hb_le 2))
          _ = 2 * u.natDegree * bW ^ 2 * qB ^ 2 := by ring
      have hfi_P : Computability.fastIntOpCost (P + 2) (P + 2) ≤ bP * bbP ^ 2 := by
        simp [Computability.fastIntOpCost_def, bP, bbP]
      have hin_ub : c_inner ≤
          1 + u.natDegree * (R.length + 1) *
            (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15) := by
        have hper : 1 + u.natDegree * H_deg +
            3 * Computability.fastPolyOpCost (u.natDegree + 1) qB +
            Computability.fastIntOpCost (P + 2) (P + 2) +
            5 * (u.natDegree + 1) * qB + 28 ≤
            u.natDegree * (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15) := by
          have h5q : 5 * (u.natDegree + 1) * qB ≤ 8 * u.natDegree * (bW ^ 2 * qB ^ 2) :=
            (Nat.mul_le_mul (by linarith only [hd2] : 5 * (u.natDegree + 1) ≤ 8 * u.natDegree)
              hqB_le).trans_eq (by ring)
          have hfi_u : Computability.fastIntOpCost (P + 2) (P + 2) ≤
              u.natDegree * (bR ^ 3 * bP * bbP ^ 2) := by
            have h1 : bP * bbP ^ 2 ≤ bR ^ 3 * bP * bbP ^ 2 := by
              calc bP * bbP ^ 2 = 1 * bP * bbP ^ 2 := by ring
                _ ≤ bR ^ 3 * bP * bbP ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (one_le_pow₀ hbR1))
            exact (hfi_P.trans h1).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hd2))
          nlinarith only [hd2, hfp_u, h5q, hfi_u]
        calc c_inner ≤ 1 + S.length * (u.natDegree *
              (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15)) :=
              hfin_c.trans (Nat.add_le_add_left (Nat.mul_le_mul_left S.length hper) 1)
          _ ≤ 1 + (R.length + 1) * (u.natDegree *
              (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (hS_le_R.trans (Nat.le_succ _))) 1
          _ = 1 + u.natDegree * (R.length + 1) *
              (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15) := by ring
      set A_u := u.natDegree * (bW ^ 2 * qB ^ 2)
      set B_u := u.natDegree * (bR ^ 3 * bP * bbP ^ 2)
      have hpush_ub : ∀ (p : F[X]) (xs : List (ULift.{u} ℕ))
          (s0 : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)),
          p.natDegree ≤ u.natDegree → xs.length ≤ R.length →
          Computability.bitCostExpr F mc (smallRPushNodeExpr p xs s0) ≤
            4 * A_u + 2 * B_u + 10 * u.natDegree := by
        intro p xs s0 hp_deg hxs_len
        have hp_c := (smallRPushNodeExpr_spec (F := F) mc p xs s0).2; rw [hcard_q] at hp_c
        have h1 : (p.natDegree + 1) * qB ≤ 2 * A_u :=
          (Nat.mul_le_mul (show p.natDegree + 1 ≤ 2 * u.natDegree by linarith only [hp_deg, hd2])
            hqB_le).trans_eq (by dsimp only [A_u]; ring)
        have hb_add : Computability.bitLen (p.natDegree + xs.length + 2) ≤ bW + bR :=
          (Computability.bitLen_mono (by linarith only [hp_deg, hu_le_w, hxs_len] :
            p.natDegree + xs.length + 2 ≤ (2 * w.natDegree + 2) + (R.length + 2))).trans
            (bitLen_add_le (2 * w.natDegree + 2) (R.length + 2))
        have hbw_u : 3 * bW ≤ 2 * A_u :=
          (Nat.mul_le_mul (show 3 ≤ 2 * u.natDegree by linarith only [hd2]) hbW_le).trans_eq
            (by dsimp only [A_u]; ring)
        have hbr_u : 3 * bR ≤ 2 * B_u :=
          (Nat.mul_le_mul (show 3 ≤ 2 * u.natDegree by linarith only [hd2]) hbR_le3).trans_eq
            (by dsimp only [B_u]; ring)
        linarith only [hp_c, h1, hb_add, hbw_u, hbr_u, hd2, Nat.zero_le A_u, Nat.zero_le B_u]
      have hbranch_c : (if decide (finIn.2.2.natDegree ≤ finIn.1.natDegree) = true then
            Computability.bitCostExpr F mc
              (.letBind (.pair (a := .poly) (b := .nat) finIn.1 (ULift.up S.prod)) fun lf ↦
               .letBind (.cons (a := SmallRLeafTy) lf lvs) fun lvs1 ↦
               .letBind (.pair (a := .list SmallRNodeTy) (b := .list SmallRLeafTy)
                 actTail lvs1) fun st1 ↦
               .letBind (.polyDivByMonic u finIn.1) fun q ↦
               smallRPushNodeExpr q (S.map ULift.up) st1)
          else
            Computability.bitCostExpr F mc
              (.letBind (.listEraseIdx (a := .nat) (S.map ULift.up) finIn.2.1) fun S' ↦
               .letBind (.pair (a := .list SmallRNodeTy) (b := .list SmallRLeafTy)
                 actTail lvs) fun st0 ↦
               .letBind (smallRPushNodeExpr finIn.2.2 S' st0) fun st1 ↦
               .letBind (.polyDivByMonic u finIn.2.2) fun q ↦
               smallRPushNodeExpr q (S.map ULift.up) st1)) ≤
          u.natDegree * (R.length + 1) * (10 * bW ^ 2 * qB ^ 2 + 5 * bR ^ 3 * bP * bbP ^ 2 +
            25) := by
        have hR1 : 1 ≤ R.length + 1 := Nat.succ_pos _
        split_ifs with huse
        · simp only [bitCostExpr_letBind, bitCostExpr_pair, bitCostExpr_cons,
            bitCostExpr_polyDivByMonic, evalExpr_pair, evalExpr_cons, evalExpr_polyDivByMonic,
            hcard_q]
          have hw1_pr := hcand_props finIn.1 (hfin_w1 ▸ List.mem_cons_self)
          have hq1_deg : (u /ₘ finIn.1).natDegree ≤ u.natDegree :=
            (monic_divByMonic_of_dvd hu_mon hu_sq hw1_pr.1 hw1_pr.2.2).2.2.2.2.trans_le
              (Nat.sub_le _ _)
          have hfp_div : Computability.fastPolyOpCost
              (max (Computability.degSize u) (Computability.degSize finIn.1)) qB ≤ 2 * A_u :=
            ((fastPolyOpCost_le_of_le (by rw [Computability.degSize_def, Computability.degSize_def]
                                          exact max_le le_rfl (Nat.add_le_add_right hw1_deg_le 1))
              le_rfl).trans hfp_u).trans_eq (by dsimp only [A_u]; ring)
          have hp1 := hpush_ub (u /ₘ finIn.1) (S.map ULift.up)
            (actTail, (finIn.1, ULift.up S.prod) :: lvs) hq1_deg (by simp [hS_le_R])
          have hsum1 : 1 + (1 + (1 + (Computability.fastPolyOpCost
              (max (Computability.degSize u) (Computability.degSize finIn.1)) qB +
              Computability.bitCostExpr F mc (smallRPushNodeExpr (u /ₘ finIn.1) (S.map ULift.up)
                (actTail, (finIn.1, ULift.up S.prod) :: lvs))))) ≤
              10 * A_u + 5 * B_u + 25 * u.natDegree := by
            linarith only [hfp_div, hp1, hd2, Nat.zero_le A_u, Nat.zero_le B_u]
          exact (hsum1.trans_eq (show 10 * A_u + 5 * B_u + 25 * u.natDegree =
            u.natDegree * (10 * bW ^ 2 * qB ^ 2 + 5 * bR ^ 3 * bP * bbP ^ 2 + 25) by
              dsimp only [A_u, B_u]; ring)).trans
            ((Nat.le_mul_of_pos_right _ hR1).trans_eq (by ring))
        · simp only [bitCostExpr_letBind, bitCostExpr_listEraseIdx, bitCostExpr_pair,
            bitCostExpr_polyDivByMonic, evalExpr_listEraseIdx, evalExpr_pair,
            evalExpr_polyDivByMonic, hcard_q, List.length_map]
          have hq2_deg : (u /ₘ finIn.2.2).natDegree ≤ u.natDegree := by
            rcases hfin_case with h1 | ⟨hj, heq⟩
            · rw [h1, Polynomial.divByMonic_one]
            · have hbwr_pr := hcand_props finIn.2.2
                (List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem (List.getElem_mem hj)))
              exact (monic_divByMonic_of_dvd hu_mon hu_sq hbwr_pr.1 hbwr_pr.2.2).2.2.2.2.trans_le
                (Nat.sub_le _ _)
          have hfp_div : Computability.fastPolyOpCost
              (max (Computability.degSize u) (Computability.degSize finIn.2.2)) qB ≤ 2 * A_u :=
            ((fastPolyOpCost_le_of_le (by rw [Computability.degSize_def, Computability.degSize_def]
                                          exact max_le le_rfl (Nat.add_le_add_right hbwr_deg_le 1))
              le_rfl).trans hfp_u).trans_eq (by dsimp only [A_u]; ring)
          have hp1 := hpush_ub finIn.2.2 ((S.map ULift.up).eraseIdx finIn.2.1.down)
            (actTail, lvs) hbwr_deg_le ((List.length_eraseIdx_le _ _).trans (by simp [hS_le_R]))
          have hp2 := hpush_ub (u /ₘ finIn.2.2) (S.map ULift.up)
            (smallRPushNodeSem finIn.2.2 ((S.map ULift.up).eraseIdx finIn.2.1.down) (actTail, lvs))
            hq2_deg (by simp [hS_le_R])
          have her_le : S.length + 1 ≤ u.natDegree * (R.length + 1) :=
            (Nat.add_le_add_right hS_le_R 1).trans
              (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hd2))
          have hsub : 1 + 2 * A_u + (4 * A_u + 2 * B_u + 10 * u.natDegree) +
              (4 * A_u + 2 * B_u + 10 * u.natDegree) ≤
              u.natDegree * (R.length + 1) *
                (10 * bW ^ 2 * qB ^ 2 + 4 * bR ^ 3 * bP * bbP ^ 2 + 22) :=
            ((by linarith only [hd2] : _ ≤ 10 * A_u + 4 * B_u + 22 * u.natDegree).trans_eq
              (show 10 * A_u + 4 * B_u + 22 * u.natDegree =
                u.natDegree * (10 * bW ^ 2 * qB ^ 2 + 4 * bR ^ 3 * bP * bbP ^ 2 + 22) by
                dsimp only [A_u, B_u]; ring)).trans
              ((Nat.le_mul_of_pos_right _ hR1).trans_eq (by ring))
          have hrhs_b : u.natDegree * (R.length + 1) *
              (10 * bW ^ 2 * qB ^ 2 + 5 * bR ^ 3 * bP * bbP ^ 2 + 25) =
              u.natDegree * (R.length + 1) *
                (10 * bW ^ 2 * qB ^ 2 + 4 * bR ^ 3 * bP * bbP ^ 2 + 22) +
              u.natDegree * (R.length + 1) * (bR ^ 3 * bP * bbP ^ 2) +
              3 * (u.natDegree * (R.length + 1)) := by ring
          rw [(smallRPushNodeExpr_spec (F := F) mc finIn.2.2 _ (actTail, lvs)).1, hrhs_b]
          linarith only [hfp_div, hp1, hp2, her_le, hsub,
            Nat.zero_le (u.natDegree * (R.length + 1) * (bR ^ 3 * bP * bbP ^ 2))]
      have hbl_act : max (Computability.bitLen (actTail.length + 1)) 1 ≤
          u.natDegree * (bW ^ 2 * qB ^ 2) := by
        have h1 : max (Computability.bitLen (actTail.length + 1)) 1 ≤ bW :=
          max_le (Computability.bitLen_mono (by linarith only [hact_len_le])) hbW1
        exact (h1.trans hbW_le).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hd2))
      have hpdeg_both : Computability.degSize finIn.1 * qB +
          Computability.degSize finIn.2.2 * qB +
          max (Computability.bitLen finIn.2.2.natDegree) (Computability.bitLen finIn.1.natDegree) ≤
          5 * u.natDegree * (bW ^ 2 * qB ^ 2) := by
        rw [Computability.degSize_def, Computability.degSize_def]
        have h1 : (finIn.1.natDegree + 1) * qB ≤ 2 * u.natDegree * (bW ^ 2 * qB ^ 2) :=
          (Nat.mul_le_mul (show finIn.1.natDegree + 1 ≤ 2 * u.natDegree by
            linarith only [hw1_deg_le, hd2]) hqB_le).trans_eq (by ring)
        have h2 : (finIn.2.2.natDegree + 1) * qB ≤ 2 * u.natDegree * (bW ^ 2 * qB ^ 2) :=
          (Nat.mul_le_mul (show finIn.2.2.natDegree + 1 ≤ 2 * u.natDegree by
            linarith only [hbwr_deg_le, hd2]) hqB_le).trans_eq (by ring)
        have h3 : max (Computability.bitLen finIn.2.2.natDegree)
            (Computability.bitLen finIn.1.natDegree) ≤ u.natDegree * (bW ^ 2 * qB ^ 2) := by
          have hm : max (Computability.bitLen finIn.2.2.natDegree)
              (Computability.bitLen finIn.1.natDegree) ≤ bW :=
            max_le (Computability.bitLen_mono (by linarith only [hbwr_deg_le, hu_le_w]))
              (Computability.bitLen_mono (by linarith only [hw1_deg_le, hu_le_w]))
          exact (hm.trans hbW_le).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hd2))
        linarith only [h1, h2, h3]
      have hq_simple : qB ≤ u.natDegree * (bW ^ 2 * qB ^ 2) :=
        hqB_le.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hd2))
      have hbl01 : Computability.bitLen 0 = 1 ∧ Computability.bitLen 1 = 1 := by decide
      rw [hcard_q, hbl01.1, hbl01.2]
      have hR1 : 1 ≤ R.length + 1 := Nat.succ_pos _
      have hoverhead : 25 + 7 * u.natDegree * (bW ^ 2 * qB ^ 2) ≤
          u.natDegree * (R.length + 1) * (7 * bW ^ 2 * qB ^ 2 + 15) := by
        calc 25 + 7 * u.natDegree * (bW ^ 2 * qB ^ 2)
            ≤ u.natDegree * (7 * bW ^ 2 * qB ^ 2 + 15) := by nlinarith only [hd2]
          _ ≤ u.natDegree * (7 * bW ^ 2 * qB ^ 2 + 15) * (R.length + 1) :=
              Nat.le_mul_of_pos_right _ hR1
          _ = u.natDegree * (R.length + 1) * (7 * bW ^ 2 * qB ^ 2 + 15) := by ring
      have htot_sum : u.natDegree * (R.length + 1) * (48 * bR ^ 3 * bP * bbP ^ 2) +
          u.natDegree * (R.length + 1) *
            (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15) +
          u.natDegree * (R.length + 1) *
            (10 * bW ^ 2 * qB ^ 2 + 5 * bR ^ 3 * bP * bbP ^ 2 + 25) +
          u.natDegree * (R.length + 1) * (7 * bW ^ 2 * qB ^ 2 + 15) ≤ u.natDegree * U_step := by
        dsimp only [U_step, Z_unit]
        rw [show u.natDegree * (R.length + 1) * (48 * bR ^ 3 * bP * bbP ^ 2) +
            u.natDegree * (R.length + 1) *
              (H_deg + 14 * bW ^ 2 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 + 15) +
            u.natDegree * (R.length + 1) *
              (10 * bW ^ 2 * qB ^ 2 + 5 * bR ^ 3 * bP * bbP ^ 2 + 25) +
            u.natDegree * (R.length + 1) * (7 * bW ^ 2 * qB ^ 2 + 15) =
            u.natDegree * (R.length + 1) *
              (H_deg + 31 * bW ^ 2 * qB ^ 2 + 54 * bR ^ 3 * bP * bbP ^ 2 + 55) by ring,
          show u.natDegree * ((R.length + 1) * (H_deg + 32 * bW ^ 2 * qB ^ 2 +
            64 * bR ^ 3 * bP * bbP ^ 2 + 64)) = u.natDegree * (R.length + 1) *
            (H_deg + 32 * bW ^ 2 * qB ^ 2 + 64 * bR ^ 3 * bP * bbP ^ 2 + 64) by ring]
        exact Nat.mul_le_mul_left _
          (by linarith only [Nat.zero_le (bW ^ 2 * qB ^ 2), Nat.zero_le (bR ^ 3 * bP * bbP ^ 2)])
      linarith only [hbp_ub, hin_ub, hbranch_c, hbl_act, hpdeg_both, hq_simple,
        hoverhead, htot_sum]
    refine ⟨hvalid_and_phi.1, fun hnil ↦ absurd hnil (List.cons_ne_nil _ _), fun _ ↦ ?_⟩
    refine ⟨hvalid_and_phi.2.1, ?_⟩
    exact hcost_active.trans (Nat.mul_le_mul_right U_step hvalid_and_phi.2.2)

private lemma telescoping_sub_sum {Φ : ℕ → ℕ} (hmono : ∀ k, Φ (k + 1) ≤ Φ k) (N : ℕ) :
    (∑ k ∈ Finset.range N, (Φ k - Φ (k + 1))) + Φ N = Φ 0 ∧
      ∀ k, Φ k ≤ Φ 0 := by
  have hle0 : ∀ k, Φ k ≤ Φ 0 := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hmono k).trans ih
  refine ⟨?_, hle0⟩
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm := hmono m
    omega

private lemma smallRLeaves_to_ddf_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} (hw_sq : Squarefree w) (hd1 : 1 ≤ w.natDegree) {R : List ℕ}
    {st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)}
    (hst : SmallRStateValid w R st) (hnil : st.1 = []) :
    let leaves := st.2.reverse.map Prod.fst
    Computability.evalExpr F
      (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) st.2 []
        (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))) =
        leaves.map distinctDegreeFactors ∧
    Computability.evalExpr F
      (bucketGroupProg.expr (leaves.map distinctDegreeFactors, ULift.up w.natDegree)) =
        distinctDegreeFactors w ∧
    Computability.bitCostExpr F mc
      (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) st.2 []
        (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))) ≤
        1 + 16 * w.natDegree * Computability.bitLen (Fintype.card F) ∧
    Computability.bitCostExpr F mc
      (bucketGroupProg.expr (leaves.map distinctDegreeFactors, ULift.up w.natDegree)) ≤
        2050 * w.natDegree * (Computability.bitLen (2 * w.natDegree + 1)) ^ 3 *
          (Computability.bitLen (Fintype.card F)) ^ 2 := by
  intro leaves
  set qB := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hfold_ev : Computability.evalExpr F
      (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) st.2 []
        (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))) =
      leaves.map distinctDegreeFactors := by
    have haux : ∀ (xs : List (F[X] × ULift.{u} ℕ)) (acc : List (List F[X])),
        (∀ lf ∈ xs, SmallRLeafValid lf) →
        Computability.evalExpr F
          (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) xs acc
            (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))) =
          (xs.reverse.map Prod.fst).map distinctDegreeFactors ++ acc := by
      intro xs; induction xs with
      | nil => intro acc _; simp
      | cons lf tl ih =>
        intro acc hall
        obtain ⟨hm, hsq, _, hd1_lf, hd_le_lf, hirr⟩ := hall lf List.mem_cons_self
        have hs : Computability.evalExpr F
            (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1) acc lf) =
            distinctDegreeFactors lf.1 :: acc := by
          dsimp only [smallRLeafToDdfStepExpr]
          simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg,
            evalExpr_listReplicate, evalExpr_natSub, evalExpr_listSet, evalExpr_cons]
          rw [← leafPair_eq_distinctDegreeFactors hm hsq hd1_lf hd_le_lf hirr]
        rw [evalExpr_listFoldl, List.foldl_cons, hs, ← evalExpr_listFoldl,
          ih _ (fun x hx ↦ hall x (List.mem_cons_of_mem lf hx))]
        simp [List.append_assoc]
    simpa [leaves] using haux st.2 [] hst.2.1
  have hleaves_mon : ∀ g ∈ leaves, g.Monic := fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨lf, hlf, rfl⟩; exact (hst.2.1 lf (List.mem_reverse.mp hlf)).1
  have hleaves_sq : ∀ g ∈ leaves, Squarefree g := fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨lf, hlf, rfl⟩; exact (hst.2.1 lf (List.mem_reverse.mp hlf)).2.1
  have hleaves_prod : leaves.prod = w := by
    dsimp only [leaves]; rw [List.map_reverse, List.prod_reverse]
    have hp := hst.2.2; rw [hnil] at hp; simpa using hp
  have hsum_deg_lvs : (st.2.map (fun lf ↦ lf.1.natDegree)).sum = w.natDegree := by
    have hd := (stateValid_deg_bounds hst).1
    rw [hnil] at hd; simpa [List.map_map, Function.comp_def] using hd
  have hsum_deg : (leaves.map Polynomial.natDegree).sum = w.natDegree := by
    have hd := (natDegree_list_prod_of_monic hleaves_mon).2
    rw [hleaves_prod] at hd; exact hd.symm
  have hlvs_len : st.2.length ≤ w.natDegree := by
    rw [← hsum_deg_lvs]
    exact length_le_sum_of_one_le (fun lf ↦ lf.1.natDegree) st.2
      (fun lf hlf ↦ (hst.2.1 lf hlf).2.2.1)
  have hcnt : (leaves.map distinctDegreeFactors).length ≤ w.natDegree := by simp [leaves, hlvs_len]
  have hlen_s : ((leaves.map distinctDegreeFactors).map List.length).sum ≤ w.natDegree := by
    rw [List.map_map, show (leaves.map (List.length ∘ distinctDegreeFactors)).sum =
      (leaves.map Polynomial.natDegree).sum from
        congrArg List.sum (List.map_congr_left fun g _ ↦ length_distinctDegreeFactors g), hsum_deg]
  have hdeg_s : ((leaves.map distinctDegreeFactors).map
      (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤ w.natDegree := by
    have hdeg_ddf : ∀ g ∈ leaves, ((distinctDegreeFactors g).map Polynomial.natDegree).sum =
        g.natDegree := fun g hg ↦ by
      obtain ⟨_, hddf_i, hddf_prod⟩ := isDistinctDegreeFactorization_iff.mp
        (isDistinctDegreeFactorization_distinctDegreeFactors (hleaves_mon g hg) (hleaves_sq g hg))
      have hmon_fs : ∀ p ∈ distinctDegreeFactors g, p.Monic := fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact (hddf_i i hi).1
      have hpr := (natDegree_list_prod_of_monic hmon_fs).2
      rw [hddf_prod] at hpr; exact hpr.symm
    rw [List.map_map, show (leaves.map ((fun fs : List F[X] ↦ (fs.map Polynomial.natDegree).sum) ∘
        distinctDegreeFactors)).sum = (leaves.map Polynomial.natDegree).sum from
      congrArg List.sum (List.map_congr_left hdeg_ddf), hsum_deg]
  obtain ⟨hbg_sp_ev, hbg_sp_c⟩ :=
    bucketGroupProg_spec mc (leaves.map distinctDegreeFactors) hd1 hcnt hlen_s hdeg_s
  have hto_bg : Computability.AlgType.toSem (R := F) (t := .prod (.list (.list .poly)) .nat)
      (leaves.map distinctDegreeFactors, w.natDegree) =
      (leaves.map distinctDegreeFactors, ULift.up w.natDegree) := by
    rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_list_poly _).1, Computability.AlgType.toSem_nat]; rfl
  have hbg_ev : Computability.evalExpr F
      (bucketGroupProg.expr (leaves.map distinctDegreeFactors, ULift.up w.natDegree)) =
      distinctDegreeFactors w := by
    have hev := evalExpr_prog bucketGroupProg (R := F) (β := List F[X])
      (leaves.map distinctDegreeFactors, w.natDegree)
    rw [hto_bg, (toSem_list_poly _).1] at hev
    exact hev.trans (hbg_sp_ev.trans (bucketGroup_scatter_ddf hw_sq hleaves_mon hleaves_prod))
  have hbg_c : Computability.bitCostExpr F mc
      (bucketGroupProg.expr (leaves.map distinctDegreeFactors, ULift.up w.natDegree)) ≤
      2050 * w.natDegree * (Computability.bitLen (2 * w.natDegree + 1)) ^ 3 * qB ^ 2 := by
    have hc := bitCostExpr_prog mc bucketGroupProg (R := F)
      (leaves.map distinctDegreeFactors, w.natDegree)
    rw [hto_bg] at hc
    exact hc.trans_le hbg_sp_c
  let leafStepC : F[X] × ULift.{u} ℕ → ℕ := fun lf ↦
    (lf.1.natDegree + 1) * qB + lf.1.natDegree + Computability.bitLen lf.2.down + 10
  have hfold_spec := listFoldl_invariant_sum_cost (R := F) (a := SmallRLeafTy)
    (s := .list (.list .poly)) mc st.2 leafStepC
    ([] : List (List F[X])) (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))
    (fun _ ↦ True) trivial (fun lf _ acc _ ↦ by
      refine ⟨trivial, ?_⟩
      dsimp only [smallRLeafToDdfStepExpr, leafStepC]
      simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
        bitCostExpr_listReplicate, bitCostExpr_natSub, bitCostExpr_listSet, bitCostExpr_cons,
        evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, hcard_q, Computability.degSize_def,
        Computability.bitLen_one,
        max_eq_left (show 1 ≤ Computability.bitLen lf.2.down from Computability.bitLen_pos _)]
      linarith only [Nat.zero_le lf.1.natDegree])
  have hfold_c : Computability.bitCostExpr F mc
      (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) st.2 []
        (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))) ≤
      1 + 16 * w.natDegree * qB := by
    have hper : ∀ lf ∈ st.2, 1 + leafStepC lf ≤ 16 * lf.1.natDegree * qB := fun lf hlf ↦ by
      obtain ⟨_, _, hg1, hlf2_pos, hdeg_le, _⟩ := hst.2.1 lf hlf
      have hbl_d : Computability.bitLen lf.2.down ≤ lf.1.natDegree + 1 :=
        (bitLen_le_self hlf2_pos).trans (hdeg_le.trans (Nat.le_succ _))
      dsimp only [leafStepC]
      nlinarith only [hg1, hqB1, hbl_d]
    have hsum_le : (st.2.map fun lf ↦ 1 + leafStepC lf).sum ≤ 16 * w.natDegree * qB := by
      calc (st.2.map fun lf ↦ 1 + leafStepC lf).sum
          ≤ (st.2.map fun lf ↦ 16 * lf.1.natDegree * qB).sum := List.sum_le_sum hper
        _ = 16 * (st.2.map fun lf ↦ lf.1.natDegree).sum * qB := by
            clear * -; induction st.2 with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        _ = 16 * w.natDegree * qB := by rw [hsum_deg_lvs]
    exact hfold_spec.2.trans (Nat.add_le_add_left hsum_le 1)
  exact ⟨hfold_ev, hbg_ev, hfold_c, hbg_c⟩

private lemma highQPower_quasiLinear_deg_bound (F : Type u) [Field F] [Fintype F] (d P : ℕ) :
    let qB := Computability.bitLen (Fintype.card F)
    let bW := Computability.bitLen (2 * d + 2)
    let bP := Computability.bitLen (P + 2)
    let H_deg := 1400 * bW ^ 2 * qB ^ 2 * (qB + bP) + 320 * bP * (Computability.bitLen bP) ^ 3
    1 ≤ H_deg ∧ ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ d →
      ∀ e ≤ P, highQPowerProg.bitCost F Computability.quasiLinearMcCost (u, e) ≤
        u.natDegree * H_deg := by
  intro qB bW bP H_deg
  have hp1 : 1 ≤ bP * (Computability.bitLen bP) ^ 3 :=
    Nat.mul_pos (Computability.bitLen_pos _) (pow_pos (Computability.bitLen_pos _) 3)
  have hp320 : 1 ≤ 320 * bP * (Computability.bitLen bP) ^ 3 := by nlinarith only [hp1]
  refine ⟨hp320.trans (Nat.le_add_left _ _), fun u hu hd1 hdu e he ↦ ?_⟩
  have hp := highQPowerProg_bitCost_quasiLinear_le (F := F) hu hd1 e
  have hbw : (Computability.bitLen u.natDegree) ^ 2 ≤ bW ^ 2 :=
    Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 2
  have hbe : Computability.bitLen e ≤ bP := Computability.bitLen_mono (by omega)
  have hbbe : (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤
      (Computability.bitLen bP) ^ 3 :=
    Nat.pow_le_pow_left (Computability.bitLen_mono hbe) 3
  calc highQPowerProg.bitCost F Computability.quasiLinearMcCost (u, e)
      ≤ 1400 * u.natDegree * bW ^ 2 * qB ^ 2 * (qB + bP) +
          320 * bP * (Computability.bitLen bP) ^ 3 :=
        hp.trans (Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbw))
            (Nat.add_le_add_left hbe qB))
          (Nat.mul_le_mul (Nat.mul_le_mul_left 320 hbe) hbbe))
    _ ≤ u.natDegree * H_deg := by
        dsimp only [H_deg]
        have : 320 * bP * (Computability.bitLen bP) ^ 3 ≤
            u.natDegree * (320 * bP * (Computability.bitLen bP) ^ 3) :=
          Nat.le_mul_of_pos_left _ hd1
        nlinarith

/-- Exact algebraic correctness of `ddfSmallRProg` (Lemma 4.6). -/
theorem ddfSmallRProg_eval {F : Type u} [Field F] [Finite F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod) :
    ddfSmallRProg.eval F (w, R) = distinctDegreeFactors w := by
  cases nonempty_fintype F
  rw [algProg_eval_eq]
  have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly (.list .nat)) (w, R) =
      (w, R.map ULift.up) := rfl
  rw [hto, (toSem_list_poly _).2]
  dsimp only [ddfSmallRProg]
  simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_natLit,
    evalExpr_natEq, evalExpr_ite, decide_eq_true_eq]
  by_cases hd0 : w.natDegree = 0
  · simp only [hd0, ↓reduceIte, evalExpr_nil]
    exact (List.length_eq_zero_iff.mp (by rw [length_distinctDegreeFactors, hd0])).symm
  · simp only [hd0, ↓reduceIte, evalExpr_nil, evalExpr_pair, evalExpr_listLength,
      List.length_map, evalExpr_natAdd, evalExpr_natMul, evalExpr_polyOne]
    have hd1 : 1 ≤ w.natDegree := Nat.pos_of_ne_zero hd0
    rw [(smallRPushNodeExpr_spec (F := F) Computability.quasiLinearMcCost w (R.map ULift.up)
      ([], [])).1]
    set initSt := smallRPushNodeSem w (R.map ULift.up) ([], [])
    have hinit_p := pushNodeSem_preserves (R := R) (S := R.map ULift.up.{u}) (st := ([], []))
      hw_mon hw_sq
      (by simpa [Function.comp_def] using List.Subperm.refl R)
      (fun p hp hpd ↦ by simpa [Function.comp_def] using hw_dvd p hp hpd)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    have hinit_val : SmallRStateValid w R initSt :=
      ⟨hinit_p.1, hinit_p.2.1, by simpa using hinit_p.2.2.1⟩
    have hinit_phi : smallRPhi initSt.1 ≤ w.natDegree * (R.length + 1) := by
      simpa using hinit_p.2.2.2
    obtain ⟨hH1_ev, hHQ_ev⟩ := highQPower_quasiLinear_deg_bound F w.natDegree R.prod
    set N := w.natDegree * (R.length + 1)
    let stSeq : ℕ → List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ) := fun k ↦
      Computability.natIterVal k initSt
        (fun _ st ↦ Computability.evalExpr F (smallROuterStepExpr st))
    have hseq : ∀ k, SmallRStateValid w R (stSeq k) ∧
        (stSeq k).1 = [] ∨ (SmallRStateValid w R (stSeq k) ∧ smallRPhi (stSeq k).1 + k ≤ N) := by
      intro k; induction k with
      | zero => exact Or.inr ⟨hinit_val, hinit_phi⟩
      | succ k ih =>
        have hstep_eq : stSeq (k + 1) =
            Computability.evalExpr F (smallROuterStepExpr (stSeq k)) := rfl
        have hv : SmallRStateValid w R (stSeq k) := by
          rcases ih with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        obtain ⟨hv', hnil, hact⟩ := smallROuterStepExpr_spec Computability.quasiLinearMcCost
          hR_prime le_rfl hH1_ev hHQ_ev hv
        rw [hstep_eq]
        by_cases he : (stSeq k).1 = []
        · rw [(hnil he).1]; exact Or.inl ⟨hv, he⟩
        · rcases ih with ⟨_, h0⟩ | ⟨_, hphi_k⟩
          · exact absurd h0 he
          · exact Or.inr ⟨hv', by have hd := (hact he).1; linarith only [hd, hphi_k]⟩
    have hfin_val : SmallRStateValid w R (stSeq N) := by
      rcases hseq N with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hfin_nil : (stSeq N).1 = [] := by
      rcases hseq N with ⟨_, h0⟩ | ⟨hv, hphi_N⟩
      · exact h0
      · have h0_phi : smallRPhi (stSeq N).1 = 0 := by linarith only [hphi_N]
        cases hN : (stSeq N).1 with
        | nil => rfl
        | cons ns tl =>
          have hd_ns := (hv.1 ns (hN ▸ List.mem_cons_self)).2.2.1
          rw [hN, smallRPhi_cons] at h0_phi
          have hns_pos : 0 < ns.1.natDegree * (ns.2.length + 1) :=
            Nat.mul_pos (Nat.zero_lt_of_lt hd_ns) (Nat.succ_pos _)
          exact absurd (Nat.add_eq_zero_iff.mp h0_phi).1 hns_pos.ne'
    obtain ⟨hf_ev, hbg_ev, _, _⟩ :=
      smallRLeaves_to_ddf_spec Computability.quasiLinearMcCost hw_sq hd1 hfin_val hfin_nil
    change Computability.evalExpr F
      (.letBind (.snd (a := .list SmallRNodeTy) (b := .list SmallRLeafTy) (stSeq N)) fun finLvs ↦
       .letBind .polyOne fun oneP ↦
       .letBind .nil fun empDdfs ↦
       .letBind (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) finLvs empDdfs
         (smallRLeafToDdfStepExpr oneP (ULift.up 1))) fun leafDdfs ↦
       .letBind (.pair (a := .list (.list .poly)) (b := .nat) leafDdfs (ULift.up w.natDegree))
         fun bgInp ↦
       bucketGroupProg.expr bgInp) = distinctDegreeFactors w
    simp only [evalExpr_letBind, evalExpr_snd, evalExpr_polyOne, evalExpr_nil, evalExpr_pair]
    rw [hf_ev, hbg_ev]

/-- Modular-composition-parametric dynamic bit-cost bound for `ddfSmallRProg` (Lemma 4.6). -/
theorem ddfSmallRProg_bitCost_of_highQPower_le {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg) :
    ddfSmallRProg.bitCost F mc (w, R) ≤
      2500 * (w.natDegree + 1) * (R.length + 1) ^ 3 *
        (H_deg +
          (Computability.bitLen (2 * w.natDegree + 2)) ^ 3 *
            (Computability.bitLen (Fintype.card F)) ^ 2 +
          (Computability.bitLen (R.length + 2)) ^ 3 *
            Computability.bitLen (P + 2) *
            (Computability.bitLen (Computability.bitLen (P + 2))) ^ 2) := by
  set qB := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  set bW := Computability.bitLen (2 * w.natDegree + 2)
  have hbW2 : 2 ≤ bW :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  set bR := Computability.bitLen (R.length + 2)
  have hbR2 : 2 ≤ bR :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  set bP := Computability.bitLen (P + 2)
  have hbP1 : 1 ≤ bP := Computability.bitLen_pos _
  set bbP := Computability.bitLen bP
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  set Core := H_deg + bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2
  have hCore_mid : bW ^ 3 * qB ^ 2 ≤ Core :=
    (Nat.le_add_left _ H_deg).trans (Nat.le_add_right _ _)
  have hCore_right : bR ^ 3 * bP * bbP ^ 2 ≤ Core := Nat.le_add_left _ _
  have hCore_both : bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 ≤ Core := by
    dsimp only [Core]; rw [add_assoc]; exact Nat.le_add_left _ H_deg
  have hbW3_qB2 : 8 ≤ bW ^ 3 * qB ^ 2 :=
    (show 8 = 8 * 1 by ring).trans_le
      (Nat.mul_le_mul (Nat.pow_le_pow_left hbW2 3) (Nat.one_le_pow 2 qB hqB1))
  have hCore_ge : 17 ≤ Core := by
    have h2 : 8 ≤ bR ^ 3 * bP * bbP ^ 2 :=
      (show 8 = 8 * 1 * 1 by ring).trans_le (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hbR2 3) hbP1) (Nat.one_le_pow 2 bbP hbbP1))
    dsimp only [Core]; linarith only [hH1, hbW3_qB2, h2]
  have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly (.list .nat)) (w, R) =
      (w, R.map ULift.up) := rfl
  rw [algProg_bitCost_eq, hto]; dsimp only [ddfSmallRProg]
  simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
    bitCostExpr_natLit, bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd,
    evalExpr_polyDeg, evalExpr_natLit, evalExpr_natEq, hcard_q, Computability.degSize_def,
    Computability.bitLen_zero]
  by_cases hd0 : w.natDegree = 0
  · simp only [hd0, decide_true, ↓reduceIte, bitCostExpr_nil, Computability.bitLen_zero, max_self]
    have h1 : qB ≤ Core :=
      ((Nat.le_self_pow (by decide) qB).trans
        (Nat.le_mul_of_pos_left _ (pow_pos (Nat.le_of_succ_le hbW2) 3))).trans hCore_mid
    have hR3 : 1 ≤ (R.length + 1) ^ 3 := one_le_pow₀ (Nat.succ_pos R.length)
    have h2500 : 8 * Core ≤ 2500 * (0 + 1) * (R.length + 1) ^ 3 * Core := by
      nlinarith only [hR3, hCore_ge]
    linarith only [h1, hCore_ge, h2500]
  · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte,
      bitCostExpr_nil, bitCostExpr_pair, bitCostExpr_listLength,
      bitCostExpr_natAdd, bitCostExpr_natMul, bitCostExpr_polyOne,
      evalExpr_nil, evalExpr_pair, evalExpr_listLength, List.length_map,
      evalExpr_natAdd, evalExpr_natMul, evalExpr_polyOne,
      hcard_q, Computability.bitLen_one]
    have hd1 : 1 ≤ w.natDegree := Nat.pos_of_ne_zero hd0
    have hpush0 := smallRPushNodeExpr_spec (F := F) mc w (R.map ULift.up) ([], [])
    rw [hpush0.1]
    set initSt := smallRPushNodeSem w (R.map ULift.up) ([], [])
    have hinit_p := pushNodeSem_preserves (R := R) (S := R.map ULift.up.{u}) (st := ([], []))
      hw_mon hw_sq
      (by simpa [Function.comp_def] using List.Subperm.refl R)
      (fun p hp hpd ↦ by simpa [Function.comp_def] using hw_dvd p hp hpd)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    have hinit_val : SmallRStateValid w R initSt :=
      ⟨hinit_p.1, hinit_p.2.1, by simpa using hinit_p.2.2.1⟩
    have hinit_phi : smallRPhi initSt.1 ≤ w.natDegree * (R.length + 1) := by
      simpa using hinit_p.2.2.2
    set N := w.natDegree * (R.length + 1)
    set Z_unit := H_deg + 32 * bW ^ 2 * qB ^ 2 + 64 * bR ^ 3 * bP * bbP ^ 2 + 64
    have hZ_le_Core : Z_unit ≤ 64 * Core := by
      have hbw_3 : 32 * bW ^ 2 * qB ^ 2 ≤ 16 * (bW ^ 3 * qB ^ 2) := by
        have h23 : 2 * bW ^ 2 ≤ bW ^ 3 :=
          (Nat.mul_le_mul_right (bW ^ 2) hbW2).trans_eq (by ring)
        calc 32 * bW ^ 2 * qB ^ 2 = 16 * (2 * bW ^ 2) * qB ^ 2 := by ring
          _ ≤ 16 * bW ^ 3 * qB ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h23)
          _ = 16 * (bW ^ 3 * qB ^ 2) := by ring
      have hbr_64 : 64 * bR ^ 3 * bP * bbP ^ 2 = 64 * (bR ^ 3 * bP * bbP ^ 2) := by ring
      dsimp only [Z_unit, Core]
      linarith only [hbw_3, hbr_64, hH1, hbW3_qB2, Nat.zero_le (bR ^ 3 * bP * bbP ^ 2)]
    let stSeq : ℕ → List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ) := fun k ↦
      Computability.natIterVal k initSt
        (fun _ st ↦ Computability.evalExpr F (smallROuterStepExpr st))
    let stepC : ℕ → ℕ := fun k ↦
      10 + (R.length + 1) * (smallRPhi (stSeq k).1 - smallRPhi (stSeq (k + 1)).1) *
        ((R.length + 1) * Z_unit)
    have hiter_c := natIter_invariant_sum_cost (R := F) mc N stepC initSt
      (fun _ st ↦ smallROuterStepExpr st)
      (fun k st ↦ st = stSeq k ∧ SmallRStateValid w R st ∧
        (st.1 = [] ∨ smallRPhi st.1 + k ≤ N))
      ⟨rfl, hinit_val, Or.inr (by simpa using hinit_phi)⟩
      (fun k _ st ⟨hst_k, hv, hterm⟩ ↦ by
        subst hst_k
        obtain ⟨hv', hnil, hact⟩ := smallROuterStepExpr_spec mc hR_prime hP hH1 hHQ hv
        have hstep_eq : Computability.evalExpr F (smallROuterStepExpr (stSeq k)) =
            stSeq (k + 1) := rfl
        by_cases he : (stSeq k).1 = []
        · obtain ⟨hev0, hc0⟩ := hnil he
          refine ⟨⟨hstep_eq, hv', ?_⟩, ?_⟩
          · rw [hev0]; exact Or.inl he
          · dsimp only [stepC]; exact hc0.trans (Nat.le_add_right 10 _)
        · obtain ⟨hdrop, hc_a⟩ := hact he
          refine ⟨⟨hstep_eq, hv', ?_⟩, ?_⟩
          · rcases hterm with h0 | hphi_k
            · exact absurd h0 he
            · rw [hstep_eq] at hdrop ⊢; exact Or.inr (by linarith only [hdrop, hphi_k])
          · dsimp only [stepC]; rw [← hstep_eq]; exact hc_a.trans (Nat.le_add_left _ 10))
    obtain ⟨⟨hfin_eq, hfin_val, hfin_term⟩, hloop_c⟩ := hiter_c
    rw [hfin_eq] at hfin_val hfin_term ⊢
    have hfin_nil : (stSeq N).1 = [] := by
      rcases hfin_term with h0 | hphi_N
      · exact h0
      · have h0_phi : smallRPhi (stSeq N).1 = 0 := by linarith only [hphi_N]
        cases hN : (stSeq N).1 with
        | nil => rfl
        | cons ns tl =>
          have hd_ns := (hfin_val.1 ns (hN ▸ List.mem_cons_self)).2.2.1
          rw [hN, smallRPhi_cons] at h0_phi
          have hns_pos : 0 < ns.1.natDegree * (ns.2.length + 1) :=
            Nat.mul_pos (Nat.zero_lt_of_lt hd_ns) (Nat.succ_pos _)
          exact absurd (Nat.add_eq_zero_iff.mp h0_phi).1 hns_pos.ne'
    have hphi_mono : ∀ k, smallRPhi (stSeq (k + 1)).1 ≤ smallRPhi (stSeq k).1 := by
      intro k
      have hvk : SmallRStateValid w R (stSeq k) := by
        clear * - hinit_val hR_prime hP hH1 hHQ
        induction k with
        | zero => exact hinit_val
        | succ m ih => exact (smallROuterStepExpr_spec mc hR_prime hP hH1 hHQ ih).1
      obtain ⟨_, hnil, hact⟩ := smallROuterStepExpr_spec mc hR_prime hP hH1 hHQ hvk
      by_cases he : (stSeq k).1 = []
      · change smallRPhi (Computability.evalExpr F (smallROuterStepExpr (stSeq k))).1 ≤ _
        rw [(hnil he).1]
      · exact Nat.le_of_succ_le (hact he).1
    have htele := (telescoping_sub_sum (Φ := fun k ↦ smallRPhi (stSeq k).1) hphi_mono N).1
    have hsum_stepC : ∑ k ∈ Finset.range N, (1 + stepC k) ≤
        11 * N + w.natDegree * (R.length + 1) ^ 3 * Z_unit := by
      have h0_eq : smallRPhi (stSeq 0).1 = smallRPhi initSt.1 := rfl
      have hsum_diff : ∑ k ∈ Finset.range N,
          (smallRPhi (stSeq k).1 - smallRPhi (stSeq (k + 1)).1) ≤ N := by
        linarith only [htele, h0_eq, hinit_phi]
      rw [show ∑ k ∈ Finset.range N, (1 + stepC k) =
          11 * N + (∑ k ∈ Finset.range N,
            (smallRPhi (stSeq k).1 - smallRPhi (stSeq (k + 1)).1)) *
            ((R.length + 1) ^ 2 * Z_unit) by
          simp only [stepC, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring]
      calc _ ≤ 11 * N + N * ((R.length + 1) ^ 2 * Z_unit) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum_diff) _
        _ = 11 * N + w.natDegree * (R.length + 1) ^ 3 * Z_unit := by dsimp only [N]; ring
    obtain ⟨hfold_ev, _, hfold_qB, hbg_raw⟩ :=
      smallRLeaves_to_ddf_spec mc hw_sq hd1 hfin_val hfin_nil
    rw [hfold_ev]
    set leaves := (stSeq N).2.reverse.map Prod.fst
    have hbW1 : 1 ≤ bW := Nat.le_of_succ_le hbW2
    have hbR1 : 1 ≤ bR := Nat.le_of_succ_le hbR2
    have hqC : qB ≤ Core :=
      ((Nat.le_self_pow (by decide) qB).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hbW1 3))).trans hCore_mid
    have hbW_m : bW ≤ bW ^ 3 * qB ^ 2 :=
      (Nat.le_self_pow (by decide) bW).trans (Nat.le_mul_of_pos_right _ (pow_pos hqB1 2))
    have hbR_m2 : bR ≤ bR ^ 3 * bP * bbP ^ 2 :=
      (Nat.le_self_pow (by decide) bR).trans
        ((Nat.le_mul_of_pos_right _ hbP1).trans (Nat.le_mul_of_pos_right _ (pow_pos hbbP1 2)))
    have hbW_C : bW ≤ Core := hbW_m.trans hCore_mid
    have hbR_C : bR ≤ Core := hbR_m2.trans hCore_right
    have hbWR_C : bW + bR ≤ Core := (Nat.add_le_add hbW_m hbR_m2).trans hCore_both
    have hfold_ub : Computability.bitCostExpr F mc
        (.listFoldl (a := SmallRLeafTy) (s := .list (.list .poly)) (stSeq N).2 []
          (smallRLeafToDdfStepExpr (1 : F[X]) (ULift.up 1))) ≤
        1 + 16 * w.natDegree * Core :=
      hfold_qB.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hqC) 1)
    have hbg_c : Computability.bitCostExpr F mc (bucketGroupProg.expr
        (leaves.map distinctDegreeFactors, ULift.up w.natDegree)) ≤
        2050 * w.natDegree * Core := by
      have hb_le : (Computability.bitLen (2 * w.natDegree + 1)) ^ 3 * qB ^ 2 ≤ Core :=
        (Nat.mul_le_mul_right (qB ^ 2) (Nat.pow_le_pow_left
          (Computability.bitLen_mono (Nat.le_succ _)) 3)).trans hCore_mid
      calc Computability.bitCostExpr F mc (bucketGroupProg.expr
            (leaves.map distinctDegreeFactors, ULift.up w.natDegree))
          ≤ 2050 * w.natDegree *
              ((Computability.bitLen (2 * w.natDegree + 1)) ^ 3 * qB ^ 2) := by
            simpa only [mul_assoc] using hbg_raw
        _ ≤ 2050 * w.natDegree * Core := Nat.mul_le_mul_left _ hb_le
    have hpush0_ub : Computability.bitCostExpr F mc
        (smallRPushNodeExpr w (R.map ULift.up) ([], [])) ≤ 8 * w.natDegree * Core := by
      have hp0 := hpush0.2; rw [hcard_q, List.length_map] at hp0
      have hb_add : Computability.bitLen (w.natDegree + R.length + 2) ≤ bW + bR :=
        (Computability.bitLen_mono (by linarith only [Nat.zero_le w.natDegree] :
          w.natDegree + R.length + 2 ≤ (2 * w.natDegree + 2) + (R.length + 2))).trans
          (bitLen_add_le (2 * w.natDegree + 2) (R.length + 2))
      have h1 : (w.natDegree + 1) * qB ≤ 2 * w.natDegree * Core :=
        (Nat.mul_le_mul (show w.natDegree + 1 ≤ 2 * w.natDegree by linarith only [hd1])
          hqC).trans_eq (by ring)
      nlinarith only [hp0, hb_add, hbWR_C, h1, hd1, hCore_ge]
    have hmul_fi : max (Computability.bitLen R.length) 1 +
        Computability.fastIntOpCost w.natDegree (R.length + 1) ≤ 10 * Core := by
      rw [Computability.fastIntOpCost_def]
      set mL := max (Computability.bitLen w.natDegree) (Computability.bitLen (R.length + 1))
      have hmL1 : 1 ≤ mL := le_trans (Computability.bitLen_pos w.natDegree) (le_max_left _ _)
      have hmL_le : mL ≤ max bW bR :=
        max_le_max (Computability.bitLen_mono (by linarith only [Nat.zero_le w.natDegree]))
          (Computability.bitLen_mono (Nat.le_succ _))
      have hsq_mL : mL * (Computability.bitLen mL) ^ 2 ≤ 4 * (max bW bR) ^ 2 := by
        calc mL * (Computability.bitLen mL) ^ 2
            ≤ mL * (4 * mL) :=
              Nat.mul_le_mul_left mL (sq_bitLen_le_four_mul hmL1)
          _ = 4 * mL ^ 2 := by ring
          _ ≤ 4 * (max bW bR) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hmL_le 2)
      have hmax_core : (max bW bR) ^ 2 ≤ Core := by
        rcases le_total bW bR with h | h
        · rw [max_eq_right h]
          exact ((Nat.pow_le_pow_right hbR1 (by decide : 2 ≤ 3)).trans
            ((Nat.le_mul_of_pos_right _ hbP1).trans
              (Nat.le_mul_of_pos_right _ (pow_pos hbbP1 2)))).trans hCore_right
        · rw [max_eq_left h]
          exact ((Nat.pow_le_pow_right hbW1 (by decide : 2 ≤ 3)).trans
            (Nat.le_mul_of_pos_right _ (pow_pos hqB1 2))).trans hCore_mid
      have hbR_m : max (Computability.bitLen R.length) 1 ≤ Core :=
        (max_le (Computability.bitLen_mono (Nat.le_add_right _ 2)) hbR1).trans hbR_C
      linarith only [hsq_mL, hmax_core, hbR_m]
    have hloop_core : Computability.bitCostExpr F mc
        (.natIter (ULift.up N) initSt fun _ st ↦ smallROuterStepExpr st) ≤
        76 * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := by
      have h1 : w.natDegree * (R.length + 1) ^ 3 * Z_unit ≤
          64 * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := by
        calc w.natDegree * (R.length + 1) ^ 3 * Z_unit
            ≤ (w.natDegree + 1) * (R.length + 1) ^ 3 * (64 * Core) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) hZ_le_Core
          _ = 64 * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := by ring
      have h2 : 1 + 11 * N ≤ 12 * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := by
        have hP_pos : 1 ≤ (w.natDegree + 1) * (R.length + 1) ^ 3 :=
          Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 3)
        have hN_le : N ≤ (w.natDegree + 1) * (R.length + 1) ^ 3 :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.le_self_pow (by decide) (R.length + 1))
        calc 1 + 11 * N ≤ 12 * ((w.natDegree + 1) * (R.length + 1) ^ 3) * 1 := by
              linarith only [hP_pos, hN_le]
          _ ≤ 12 * ((w.natDegree + 1) * (R.length + 1) ^ 3) * Core :=
              Nat.mul_le_mul_left _ (by omega : 1 ≤ Core)
          _ = 12 * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := by ring
      have h3 : 1 + (11 * N + w.natDegree * (R.length + 1) ^ 3 * Z_unit) ≤
          76 * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := by linarith only [h1, h2]
      exact hloop_c.trans ((Nat.add_le_add_left hsum_stepC 1).trans h3)
    have hR3 : 1 ≤ (R.length + 1) ^ 3 := one_le_pow₀ (Nat.succ_pos _)
    have hb_dw : max (Computability.bitLen w.natDegree) 1 ≤ Core :=
      (max_le (Computability.bitLen_mono (by linarith only [Nat.zero_le w.natDegree])) hbW1).trans
        hbW_C
    have hw_mul : ∀ k : ℕ, k * w.natDegree * Core ≤
        k * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core := fun k ↦ by
      calc k * w.natDegree * Core ≤ k * (w.natDegree + 1) * 1 * Core := by
            simpa using Nat.mul_le_mul_right Core (Nat.mul_le_mul_left k (Nat.le_succ _))
        _ ≤ k * (w.natDegree + 1) * (R.length + 1) ^ 3 * Core :=
            Nat.mul_le_mul_right Core (Nat.mul_le_mul_left _ hR3)
    have h1_mul : Core ≤ (w.natDegree + 1) * (R.length + 1) ^ 3 * Core :=
      Nat.le_mul_of_pos_left Core (Nat.mul_pos (Nat.succ_pos _) hR3)
    have hd_qB : (w.natDegree + 1) * qB ≤ 2 * w.natDegree * Core :=
      (Nat.mul_le_mul (show w.natDegree + 1 ≤ 2 * w.natDegree by linarith only [hd1])
        hqC).trans_eq (by ring)
    have hw8 := hw_mul 8; have hw16 := hw_mul 16; have hw2050 := hw_mul 2050; have hw2 := hw_mul 2
    have h2500_eq : 2500 * (w.natDegree + 1) * (R.length + 1) ^ 3 *
        (H_deg + (Computability.bitLen (2 * w.natDegree + 2)) ^ 3 *
          (Computability.bitLen (Fintype.card F)) ^ 2 +
        (Computability.bitLen (R.length + 2)) ^ 3 * Computability.bitLen (P + 2) *
          (Computability.bitLen (Computability.bitLen (P + 2))) ^ 2) =
        2500 * ((w.natDegree + 1) * (R.length + 1) ^ 3 * Core) := by
      dsimp only [Core, bW, qB, bR, bP, bbP]; ring
    rw [h2500_eq]
    linarith only [hpush0_ub, hmul_fi, hloop_core, hfold_ub, hbg_c, hqC, hb_dw, hd_qB,
      hw8, hw16, hw2050, hw2, h1_mul, hCore_ge]

private lemma smallRCore_le_Z {K bW bR bP bbP qB : ℕ} (hK : 1 ≤ K) (hbW : 1 ≤ bW)
    (hbP : 1 ≤ bP) (hbbP : 1 ≤ bbP) (hqB : 1 ≤ qB) :
    (1400 * K * bW ^ 2 * qB ^ 2 * (qB + bP) + 320 * K * bP * bbP ^ 3) +
        bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 ≤
      3200 * (K * ((bW ^ 3 + bR ^ 3) * bP * bbP ^ 3 * qB ^ 3)) := by
  set Z := (bW ^ 3 + bR ^ 3) * bP * bbP ^ 3 * qB ^ 3
  have hbw_sum : bW ^ 2 ≤ bW ^ 3 + bR ^ 3 :=
    (Nat.pow_le_pow_right hbW (by decide : 2 ≤ 3)).trans (Nat.le_add_right _ _)
  have hq_part : bW ^ 2 * qB ^ 3 ≤ Z :=
    (show bW ^ 2 * qB ^ 3 = bW ^ 2 * 1 * qB ^ 3 by ring).trans_le
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hbw_sum
        (Nat.mul_pos hbP (pow_pos hbbP 3)))).trans_eq (by dsimp only [Z]; ring))
  have hp_part : bW ^ 2 * bP * qB ^ 2 ≤ Z :=
    (show bW ^ 2 * bP * qB ^ 2 = bW ^ 2 * bP * 1 * qB ^ 2 by ring).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right bP hbw_sum) (one_le_pow₀ hbbP))
        (Nat.pow_le_pow_right hqB (by decide)))
  have ht1 : 1400 * K * bW ^ 2 * qB ^ 2 * (qB + bP) ≤ 2800 * (K * Z) := by
    have hs : bW ^ 2 * qB ^ 2 * (qB + bP) ≤ 2 * Z := by
      rw [show bW ^ 2 * qB ^ 2 * (qB + bP) = bW ^ 2 * qB ^ 3 + bW ^ 2 * bP * qB ^ 2 by ring]
      linarith only [hq_part, hp_part]
    calc 1400 * K * bW ^ 2 * qB ^ 2 * (qB + bP)
        = 1400 * K * (bW ^ 2 * qB ^ 2 * (qB + bP)) := by ring
      _ ≤ 1400 * K * (2 * Z) := Nat.mul_le_mul_left _ hs
      _ = 2800 * (K * Z) := by ring
  have ht2 : 320 * K * bP * bbP ^ 3 ≤ 320 * (K * Z) := by
    have h2 : bP * bbP ^ 3 ≤ Z :=
      (show bP * bbP ^ 3 = 1 * bP * bbP ^ 3 * 1 by ring).trans_le
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.add_pos_left (pow_pos hbW 3) _))) (one_le_pow₀ hqB))
    calc 320 * K * bP * bbP ^ 3 = 320 * K * (bP * bbP ^ 3) := by ring
      _ ≤ 320 * K * Z := Nat.mul_le_mul_left _ h2
      _ = 320 * (K * Z) := by ring
  have ht3 : bW ^ 3 * qB ^ 2 ≤ K * Z :=
    ((show bW ^ 3 * qB ^ 2 = bW ^ 3 * 1 * 1 * qB ^ 2 by ring).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right _ _) hbP)
        (one_le_pow₀ hbbP)) (Nat.pow_le_pow_right hqB (by decide)))).trans
      (Nat.le_mul_of_pos_left Z hK)
  have ht4 : bR ^ 3 * bP * bbP ^ 2 ≤ K * Z :=
    ((show bR ^ 3 * bP * bbP ^ 2 = bR ^ 3 * bP * bbP ^ 2 * 1 by ring).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
        (Nat.pow_le_pow_right hbbP (by decide))) (one_le_pow₀ hqB))).trans
      (Nat.le_mul_of_pos_left Z hK)
  linarith only [ht1, ht2, ht3, ht4, Nat.zero_le (K * Z)]

/-- Lemma 4.6 (`\label{lem:small-R}`, quasi-linear modular composition): bit-cost bound for
`ddfSmallRProg` under `Computability.quasiLinearMcCost`. -/
theorem ddfSmallRProg_bitCost_quasiLinear_le {F : Type u} [Field F] [Fintype F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    {P : ℕ} (hP : R.prod ≤ P) :
    ddfSmallRProg.bitCost F Computability.quasiLinearMcCost (w, R) ≤
      8000000 * (w.natDegree + 1) * (R.length + 1) ^ 3 *
        ((Computability.bitLen (2 * w.natDegree + 2)) ^ 3 +
          (Computability.bitLen (R.length + 2)) ^ 3) *
        Computability.bitLen (P + 2) *
        (Computability.bitLen (Computability.bitLen (P + 2))) ^ 3 *
        (Computability.bitLen (Fintype.card F)) ^ 3 := by
  set qB := Computability.bitLen (Fintype.card F)
  set bW := Computability.bitLen (2 * w.natDegree + 2)
  set bR := Computability.bitLen (R.length + 2)
  set bP := Computability.bitLen (P + 2)
  set bbP := Computability.bitLen bP
  obtain ⟨hH1, hHQ⟩ := highQPower_quasiLinear_deg_bound F w.natDegree P
  have hbase := ddfSmallRProg_bitCost_of_highQPower_le Computability.quasiLinearMcCost
    hw_mon hw_sq hR_prime hw_dvd hP hH1 hHQ
  set Z := (bW ^ 3 + bR ^ 3) * bP * bbP ^ 3 * qB ^ 3
  have hcore_Z : (1400 * bW ^ 2 * qB ^ 2 * (qB + bP) + 320 * bP * bbP ^ 3) +
      bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 ≤ 3200 * Z := by
    simpa [Z] using smallRCore_le_Z (bR := bR) le_rfl (Computability.bitLen_pos _)
      (Computability.bitLen_pos _) (Computability.bitLen_pos _) (Computability.bitLen_pos _)
  exact (hbase.trans (Nat.mul_le_mul_left _ hcore_Z)).trans_eq (by dsimp only [Z]; ring)

/-- Lemma 4.6 (`\label{lem:small-R}`, Kedlaya–Umans `kuMcCost ε`, `0 ≤ ε ≤ 1`): bit-cost bound for
`ddfSmallRProg` under `Computability.kuMcCost ε`. -/
theorem ddfSmallRProg_bitCost_ku_le {F : Type u} [Field F] [Fintype F]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {n : ℕ} (hn1 : 1 ≤ n) (hdn : w.natDegree ≤ n)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    {P : ℕ} (hP : R.prod ≤ P) :
    (ddfSmallRProg.bitCost F (Computability.kuMcCost ε) (w, R) : ℝ) ≤
      50000000 * ((w.natDegree + 1 : ℕ) : ℝ) * (n : ℝ) ^ ε * ((R.length + 1 : ℕ) : ℝ) ^ 3 *
        (((Computability.bitLen (2 * w.natDegree + 2)) ^ 3 +
          (Computability.bitLen (R.length + 2)) ^ 3 : ℕ) : ℝ) *
        (Computability.bitLen (P + 2) : ℝ) *
        (Computability.bitLen (Computability.bitLen (P + 2)) : ℝ) ^ 3 *
        (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by
  set qB := Computability.bitLen (Fintype.card F)
  set bW := Computability.bitLen (2 * w.natDegree + 2)
  set bR := Computability.bitLen (R.length + 2)
  set bP := Computability.bitLen (P + 2)
  set bbP := Computability.bitLen bP
  set K_n := ⌈5 * (n : ℝ) ^ ε⌉₊
  have hn_r1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnε1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_r1 hε0
  have hKn_pos : 1 ≤ K_n := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ 5 * (n : ℝ) ^ ε).trans (Nat.le_ceil _)
  have hKn_le : (K_n : ℝ) ≤ 6 * (n : ℝ) ^ ε := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * (n : ℝ) ^ ε)]
  set H_deg := 1400 * K_n * bW ^ 2 * qB ^ 2 * (qB + bP) + 320 * K_n * bP * bbP ^ 3
  have hH1 : 1 ≤ H_deg := by
    have hp1 : 1 ≤ K_n * bP * bbP ^ 3 :=
      Nat.mul_pos (Nat.mul_pos hKn_pos (Computability.bitLen_pos _))
        (pow_pos (Computability.bitLen_pos _) 3)
    have hp320 : 1 ≤ 320 * K_n * bP * bbP ^ 3 := by nlinarith only [hp1]
    exact hp320.trans (Nat.le_add_left _ _)
  have hbase := ddfSmallRProg_bitCost_of_highQPower_le (Computability.kuMcCost ε)
    hw_mon hw_sq hR_prime hw_dvd hP hH1
    (fun u hu hd1 hdu e he ↦ by
      have hp := highQPowerProg_bitCost_ku_le (F := F) hε0 hu hd1 e
      have hceil_u : ⌈((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ ≤ u.natDegree * K_n := by
        have hu_r1 : (1 : ℝ) ≤ (u.natDegree : ℝ) := by exact_mod_cast hd1
        have hu_le_n : (u.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hdu.trans hdn)
        have hd1_2 : ((u.natDegree + 1 : ℕ) : ℝ) ≤ 2 * (u.natDegree : ℝ) := by push_cast; linarith
        have hpow : ((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε) ≤
            4 * (u.natDegree : ℝ) * (n : ℝ) ^ ε := by
          calc ((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ (2 * (u.natDegree : ℝ)) ^ (1 + ε) :=
                Real.rpow_le_rpow (by positivity) hd1_2 (by linarith)
            _ = (2 : ℝ) ^ (1 + ε) * ((u.natDegree : ℝ) ^ (1 : ℝ) * (u.natDegree : ℝ) ^ ε) := by
                rw [Real.mul_rpow (by norm_num) (by positivity),
                  Real.rpow_add (by positivity : (0 : ℝ) < u.natDegree)]
            _ ≤ (2 : ℝ) ^ (2 : ℝ) * ((u.natDegree : ℝ) * (n : ℝ) ^ ε) := by
                rw [Real.rpow_one]
                exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu_le_n hε0)
                    (by positivity)) (by positivity) (by positivity)
            _ = 4 * (u.natDegree : ℝ) * (n : ℝ) ^ ε := by
                rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
        refine Nat.ceil_le.mpr (hpow.trans ?_)
        calc 4 * (u.natDegree : ℝ) * (n : ℝ) ^ ε ≤ (u.natDegree : ℝ) * (5 * (n : ℝ) ^ ε) := by
              nlinarith
          _ ≤ (u.natDegree : ℝ) * (K_n : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
          _ = ((u.natDegree * K_n : ℕ) : ℝ) := by push_cast; rfl
      have hbw : (Computability.bitLen u.natDegree) ^ 2 ≤ bW ^ 2 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 2
      have hbe : Computability.bitLen e ≤ bP := Computability.bitLen_mono (by omega)
      have hbbe : (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤ bbP ^ 3 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono hbe) 3
      calc highQPowerProg.bitCost F (Computability.kuMcCost ε) (u, e)
          ≤ 1400 * (u.natDegree * K_n) * bW ^ 2 * qB ^ 2 * (qB + bP) +
              320 * bP * bbP ^ 3 :=
            hp.trans (Nat.add_le_add
              (Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 1400 hceil_u) hbw))
                (Nat.add_le_add_left hbe qB))
              (Nat.mul_le_mul (Nat.mul_le_mul_left 320 hbe) hbbe))
        _ ≤ u.natDegree * H_deg := by
            dsimp only [H_deg]
            have : 320 * bP * bbP ^ 3 ≤ u.natDegree * (320 * K_n * bP * bbP ^ 3) := by
              calc 320 * bP * bbP ^ 3 ≤ K_n * (320 * bP * bbP ^ 3) :=
                    Nat.le_mul_of_pos_left _ hKn_pos
                _ = 320 * K_n * bP * bbP ^ 3 := by ring
                _ ≤ u.natDegree * (320 * K_n * bP * bbP ^ 3) := Nat.le_mul_of_pos_left _ hd1
            nlinarith)
  set Z := (bW ^ 3 + bR ^ 3) * bP * bbP ^ 3 * qB ^ 3
  have hcore_Z : H_deg + bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 ≤ 3200 * (K_n * Z) :=
    smallRCore_le_Z hKn_pos (Computability.bitLen_pos _) (Computability.bitLen_pos _)
      (Computability.bitLen_pos _) (Computability.bitLen_pos _)
  have hnat : ddfSmallRProg.bitCost F (Computability.kuMcCost ε) (w, R) ≤
      8000000 * (w.natDegree + 1) * K_n * (R.length + 1) ^ 3 * Z := by
    calc ddfSmallRProg.bitCost F (Computability.kuMcCost ε) (w, R)
        ≤ 2500 * (w.natDegree + 1) * (R.length + 1) ^ 3 * (3200 * (K_n * Z)) :=
          hbase.trans (Nat.mul_le_mul_left _ hcore_Z)
      _ = 8000000 * (w.natDegree + 1) * K_n * (R.length + 1) ^ 3 * Z := by ring
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast [Z]
  set Tail : ℝ := ((R.length : ℝ) + 1) ^ 3 *
    (((bW : ℝ) ^ 3 + (bR : ℝ) ^ 3) * (bP : ℝ) * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3)
  have hT_nn : 0 ≤ Tail := by positivity
  calc 8000000 * ((w.natDegree : ℝ) + 1) * (K_n : ℝ) *
        ((R.length : ℝ) + 1) ^ 3 *
        (((bW : ℝ) ^ 3 + (bR : ℝ) ^ 3) * (bP : ℝ) * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3)
      = 8000000 * ((w.natDegree : ℝ) + 1) * (K_n : ℝ) * Tail := by dsimp only [Tail]; ring
    _ ≤ 8000000 * ((w.natDegree : ℝ) + 1) * (6 * (n : ℝ) ^ ε) * Tail :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKn_le (by positivity)) hT_nn
    _ ≤ 50000000 * ((w.natDegree : ℝ) + 1) * (n : ℝ) ^ ε * Tail := by
        have : 0 ≤ ((w.natDegree : ℝ) + 1) * (n : ℝ) ^ ε * Tail := by positivity
        linarith
    _ = _ := by dsimp only [Tail]; ring

/-- Explicit specialization of Lemma 4.5 (`twoVarRecurrence_le`) to the small-`|R|` recurrence
parameters (`ε = 1 / (c_max + 1)` for `2 ≤ c_max`, `A = 1`, `B = 1`, `f x = C_f * x`,
`g b = C_g * b`) matching `distinct_degree_factor.tex` lines 331–335:
`T(d, c) ≤ 2 * C_f * C_g * d * c ^ 2 * ((c_max + 1) * log d + 1)`. -/
theorem ddfSmallRProg_twoVarRecurrence_le {C_f C_g : ℝ} (hCf : 1 ≤ C_f) (hCg : 1 ≤ C_g)
    {c_max d c : ℕ} (hc_max : 2 ≤ c_max) (hd : 1 ≤ d) (hc : 1 ≤ c) :
    twoVarRecurrence (fun x ↦ C_f * x) (fun b ↦ C_g * (b : ℝ))
        (1 / ((c_max : ℝ) + 1)) 1 1 d c ≤
      2 * C_f * C_g * (d : ℝ) * (c : ℝ) ^ 2 * (((c_max : ℝ) + 1) * Real.log (d : ℝ) + 1) := by
  set ε : ℝ := 1 / ((c_max : ℝ) + 1)
  have hc_ge2 : (2 : ℝ) ≤ (c_max : ℝ) := by exact_mod_cast hc_max
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrec := twoVarRecurrence_le (f := fun x ↦ C_f * x) (g := fun b ↦ C_g * (b : ℝ))
    (A := 1) (B := 1) hε0 hε1 le_rfl
    (fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left hxy (by linarith))
    (fun x _ y _ ↦ by linarith)
    (by linarith)
    (fun b₁ b₂ _ hb12 ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hb12) (by linarith))
    (by push_cast; linarith) hd hc
  have hlog := logb_one_div_one_sub_le hε0 (by linarith) hd
  have hinv_ε : 1 / ε = (c_max : ℝ) + 1 := by dsimp [ε]; rw [one_div_one_div]
  rw [hinv_ε] at hlog
  refine hrec.trans ?_
  calc (C_f * (2 * (d : ℝ))) * (C_g * (c : ℝ)) *
        (Real.logb (1 / (1 - ε)) (d : ℝ) + 1) * (c : ℝ)
      ≤ (C_f * (2 * (d : ℝ))) * (C_g * (c : ℝ)) *
          (((c_max : ℝ) + 1) * Real.log (d : ℝ) + 1) * (c : ℝ) := by
        gcongr
    _ = 2 * C_f * C_g * (d : ℝ) * (c : ℝ) ^ 2 *
          (((c_max : ℝ) + 1) * Real.log (d : ℝ) + 1) := by ring

end SmallRDDFOuter

end Papers.arxiv_2511_10851
