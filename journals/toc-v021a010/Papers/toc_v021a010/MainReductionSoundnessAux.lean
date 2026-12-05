module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.MainReductionSoundnessCore

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2a): Auxiliary Distribution & Posterior Lemmas

This module proves the distribution decomposition (`smoothAdviceGame_pow_questions_eq`), linear
independence sampling laws (`prob_linearIndependent_subspace_ge`, `prob_linearIndependent_span_eq`),
and exact posterior identity (`coveringDistCond'_eq_posterior`) needed for the soundness proof of
the main reduction in `MainReductionSoundness.lean`.

## Main results

* `Papers.«toc-v021a010».smoothAdviceGame_pow_questions_eq`: exact decomposition of
  `(smoothAdviceGame ...).pow k`'s question distribution into independent `(U, mask, adv)`.
* `Papers.«toc-v021a010».prob_linearIndependent_span_eq`: exact uniform subspace law of `q` random
  advice vectors in `maskSubspace mask`.
* `Papers.«toc-v021a010».coveringDistCond'_eq_posterior`: exact posterior representation of
  `coveringDistCond' Q` in terms of `mask | Q`.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Cslib.Probability.PMF (iid pi uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Exact decomposition of `G_{β, q}^{⊗ k}` questions into `(U, mask, adv)` -/

/-- Prover 1's `k`-tuple question assembled from equation tuple `U` and advice vectors
`adv : Fin q → maskSubspace mask`. -/
@[expose] def xOfMaskAdv {F : CSP Bool ℕ} {k q : ℕ} (U : Fin k → Fin F.length)
    {mask : Fin k → Option (Fin 3)} (adv : Fin q → maskSubspace mask) :
    Fin k → OuterLargeQ F q :=
  fun i => (U i, fun t r => (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))))

/-- Prover 2's `k`-tuple question assembled from `(U, mask, adv)`. -/
@[expose] def yOfMaskAdv {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (U : Fin k → Fin F.length) (mask : Fin k → Option (Fin 3))
    (adv : Fin q → maskSubspace mask) : Fin k → OuterSmallQ F q :=
  fun i => match mask i with
    | none =>
      Sum.inl (U i, fun t r => (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))))
    | some r =>
      Sum.inr (eqVar h3 (U i) r,
        fun t => (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))))

/-- Coordinate formula for `yOfMaskAdv`. -/
theorem yOfMaskAdv_apply {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (U : Fin k → Fin F.length) (mask : Fin k → Option (Fin 3))
    (adv : Fin q → maskSubspace mask) (i : Fin k) :
    yOfMaskAdv h3 U mask adv i = match mask i with
      | none =>
        Sum.inl (U i, fun t r => (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))))
      | some r =>
        Sum.inr (eqVar h3 (U i) r,
          fun t => (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r)))) := rfl

theorem compatibleSmallU_yOfMaskAdv {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (mask : Fin k → Option (Fin 3)) (adv : Fin q → maskSubspace mask) :
    CompatibleSmallU h3 (yOfMaskAdv h3 U mask adv) U := by
  refine ⟨hU, fun i => ?_⟩
  simp only [yOfMaskAdv]
  cases hm : mask i with
  | none => rfl
  | some r => exact ⟨r, rfl⟩

theorem maskOfCompat_yOfMaskAdv {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (mask : Fin k → Option (Fin 3)) (adv : Fin q → maskSubspace mask) :
    maskOfCompat h3 (compatibleSmallU_yOfMaskAdv h3 hU mask adv) = mask := by
  funext i
  cases hm : mask i with
  | none =>
    have hy : yOfMaskAdv h3 U mask adv i =
        Sum.inl (U i, fun t r =>
          (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r)))) := by
      simp [yOfMaskAdv, hm]
    exact maskOfCompat_eq_none h3 _ hy
  | some r =>
    have hy : yOfMaskAdv h3 U mask adv i =
        Sum.inr (eqVar h3 (U i) r,
          fun t => (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r)))) := by
      simp [yOfMaskAdv, hm]
    obtain ⟨r₀, hmk, hr₀⟩ := maskOfCompat_eq_some h3 _ hy
    rw [hmk, eqVar_injective h3 (U i) hr₀]

theorem smallAmbAdv_yOfMaskAdv {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    {U : Fin k → Fin F.length} (mask : Fin k → Option (Fin 3))
    (adv : Fin q → maskSubspace mask) (t : Fin q) :
    smallAmbAdv h3 (yOfMaskAdv h3 U mask adv) t = embedU h3 U (adv t).1 := by
  funext v
  simp only [smallAmbAdv_apply, yOfMaskAdv, embedU_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hm : mask i with
  | none => rfl
  | some r₀ =>
    rw [Finset.sum_eq_single r₀]
    · intro r _ hne
      have hfalse : maskKeeps mask (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))) = false :=
        by simp [maskKeeps_eq, hm, hne]
      have h0 : (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))) = 0 :=
        (adv t).2 _ hfalse
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Local advice vectors extracted from Prover 1's question `x : Fin k → OuterLargeQ F q`. -/
def localAdvOfX {F : CSP Bool ℕ} {k q : ℕ} (x : Fin k → OuterLargeQ F q) (t : Fin q) :
    F2Vec (3 * k) :=
  fun idx =>
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
    (x p.1).2 t p.2

theorem localAdvOfX_xOfMaskAdv {F : CSP Bool ℕ} {k q : ℕ} (U : Fin k → Fin F.length)
    {mask : Fin k → Option (Fin 3)} (adv : Fin q → maskSubspace mask) (t : Fin q) :
    localAdvOfX (xOfMaskAdv U adv) t = (adv t).1 := by
  funext idx
  simp only [localAdvOfX, xOfMaskAdv, Prod.mk.eta, Equiv.apply_symm_apply, Fin.cast_cast,
    Fin.cast_eq_self]

/-- Exact coordinatewise decomposition of `G_{β, q}^{⊗ k}`'s question distribution as independent
`U ~ Unif(Fin k → Fin F.length)`, `mask ~ coveringMaskDist k β`, and
`adv ~ Unif(Fin q → maskSubspace mask)`. -/
theorem smoothAdviceGame_pow_questions_eq {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q k : ℕ)
    [∀ mask : Fin k → Option (Fin 3), Fintype (maskSubspace mask)] :
    let _ : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
    ((smoothAdviceGame F hF h3 β hβ0 hβ1 q).pow k).questions =
      (uniformOfFintype (Fin k → Fin F.length)).bind fun U =>
        (coveringMaskDist k β hβ0 hβ1).bind fun mask =>
          (uniformOfFintype (Fin q → maskSubspace mask)).map fun adv =>
            (xOfMaskAdv U adv, yOfMaskAdv h3 U mask adv) := by
  classical
  intro _
  let _ : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  ext ⟨x, y⟩
  -- Compute LHS: `∏ i : Fin k, (smoothAdviceGame ...).questions (x i, y i)`.
  have hlhs : ((smoothAdviceGame F hF h3 β hβ0 hβ1 q).pow k).questions (x, y) =
      ∏ i : Fin k, (smoothAdviceGame F hF h3 β hβ0 hβ1 q).questions (x i, y i) := by
    simp only [TwoProverGame.pow, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single (fun i => (x i, y i))]
    · simp [Cslib.Probability.PMF.pi_apply]
    · intro r _ hne; rw [ite_eq_right]; intro h; apply hne
      funext i; exact Prod.ext (congrFun (congrArg Prod.fst h).symm i)
        (congrFun (congrArg Prod.snd h).symm i)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  -- Evaluate single-coordinate factor `G.questions (xi, yi)` explicitly.
  have hsingle (xi : OuterLargeQ F q) (yi : OuterSmallQ F q) :
      (smoothAdviceGame F hF h3 β hβ0 hβ1 q).questions (xi, yi) =
        (F.length : ℝ≥0∞)⁻¹ *
          match yi with
          | Sum.inl (e', a') =>
            if e' = xi.1 ∧ a' = xi.2 then
              coveringMaskSingle β hβ0 hβ1 none * ((2 : ℝ≥0∞) ^ (3 * q))⁻¹
            else 0
          | Sum.inr (v, a') =>
            ∑ r : Fin 3,
              if eqVar h3 xi.1 r = v ∧ padAdvice r a' = xi.2 then
                coveringMaskSingle β hβ0 hβ1 (some r) * ((2 : ℝ≥0∞) ^ q)⁻¹
              else 0 := by
    simp only [smoothAdviceGame_questions, PMF.bind_apply, tsum_fintype, uniformOfFintype_apply,
      Fintype.card_fin]
    rw [Finset.sum_eq_single xi.1]
    · congr 1
      rw [Fintype.sum_bool]
      simp only [bernoulliPMFOuter_apply, ite_true, Bool.false_eq_true, ite_false, PMF.map_apply,
        tsum_fintype, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      cases yi with
      | inl ea =>
        dsimp only
        have h0 : ∑ ra : Fin 3 × (Fin q → ZMod 2),
            (if (xi, Sum.inl ea) = ((xi.1, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 xi.1 ra.1, ra.2))
              then (3 * 2 ^ q : ℝ≥0∞)⁻¹ else 0) = 0 := by simp
        rw [h0, mul_zero, zero_add]
        rw [coveringMaskSingle_none_eq hβ0 hβ1]
        by_cases hcond : ea.1 = xi.1 ∧ ea.2 = xi.2
        · rw [ite_eq_left hcond]
          rw [Finset.sum_eq_single xi.2]
          · have hpair : (xi, (Sum.inl ea : OuterSmallQ F q)) =
                ((xi.1, xi.2), Sum.inl (xi.1, xi.2)) :=
              Prod.ext (Prod.ext rfl rfl) (congrArg Sum.inl (Prod.ext hcond.1 hcond.2))
            rw [ite_eq_left hpair, ← pow_mul]
          · intro a _ hne; rw [ite_eq_right]; intro h
            exact hne (congrArg (fun z : OuterLargeQ F q × OuterSmallQ F q => z.1.2) h).symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hcond]
          have hz : ∑ a : Fin q → Fin 3 → ZMod 2,
              (if (xi, (Sum.inl ea : OuterSmallQ F q)) = ((xi.1, a), Sum.inl (xi.1, a)) then
                ((2 ^ 3) ^ q : ℝ≥0∞)⁻¹ else 0) = 0 := by
            apply Finset.sum_eq_zero; intro a _; rw [ite_eq_right]; intro h
            have h1 := Prod.mk.inj (Sum.inl.inj (congrArg Prod.snd h))
            have h2 := congrArg (fun z : OuterLargeQ F q × OuterSmallQ F q => z.1.2) h
            exact hcond ⟨h1.1, h1.2.trans h2.symm⟩
          rw [hz, mul_zero]
      | inr va =>
        dsimp only
        have h0 : ∑ a : Fin q → Fin 3 → ZMod 2,
            (if (xi, Sum.inr va) = ((xi.1, a), Sum.inl (xi.1, a)) then ((2 ^ 3) ^ q : ℝ≥0∞)⁻¹ else
            0) = 0 := by
          simp
        rw [h0, mul_zero, add_zero, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [coveringMaskSingle_some_eq hβ0 hβ1 r, Finset.mul_sum]
        by_cases hcond : eqVar h3 xi.1 r = va.1 ∧ padAdvice r va.2 = xi.2
        · rw [ite_eq_left hcond, Finset.sum_eq_single va.2]
          · have hpair : (xi, (Sum.inr va : OuterSmallQ F q)) =
                ((xi.1, padAdvice r va.2), Sum.inr (eqVar h3 xi.1 r, va.2)) :=
              Prod.ext (Prod.ext rfl hcond.2.symm) (congrArg Sum.inr (Prod.ext hcond.1.symm rfl))
            rw [ite_eq_left hpair, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            ring
          · intro a _ hne
            rw [ite_eq_right]
            · exact mul_zero _
            · intro h
              exact hne (Prod.mk.inj (Sum.inr.inj (congrArg Prod.snd h))).2.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hcond]
          apply Finset.sum_eq_zero; intro a _
          rw [ite_eq_right]
          · exact mul_zero _
          · intro h
            have h1 := Prod.mk.inj (Sum.inr.inj (congrArg Prod.snd h))
            have h2 := congrArg (fun z : OuterLargeQ F q × OuterSmallQ F q => z.1.2) h
            exact hcond ⟨h1.1.symm, h1.2.symm ▸ h2.symm⟩
    · intro e _ hne
      have hz : (∑ a : Bool, (bernoulliPMFOuter β hβ0 hβ1) a *
          (if a = true then
            (uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
              ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))
          else
            (uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
              ((e, a), Sum.inl (e, a))) (xi, yi)) = 0 := by
        rw [Fintype.sum_bool]
        have h1 : ∀ a : Fin 3 × (Fin q → ZMod 2),
            (xi, yi) ≠ ((e, padAdvice a.1 a.2), Sum.inr (eqVar h3 e a.1, a.2)) :=
          fun a h => hne (congrArg (fun z : OuterLargeQ F q × OuterSmallQ F q => z.1.1) h).symm
        have h2 : ∀ a : Fin q → Fin 3 → ZMod 2,
            (xi, yi) ≠ ((e, a), Sum.inl (e, a)) :=
          fun a h => hne (congrArg (fun z : OuterLargeQ F q × OuterSmallQ F q => z.1.1) h).symm
        simp [PMF.map_apply, h1, h2]
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute RHS by collapsing `U = fun i => (x i).1`, summing over `mask`, and collapsing `adv`.
  symm
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin]
  rw [Finset.sum_eq_single (fun i => (x i).1)]
  · rw [Finset.mul_sum, Nat.cast_pow, ENNReal.inv_pow]
    have hprod_rhs :
        ∑ mask : Fin k → Option (Fin 3),
          ((F.length : ℝ≥0∞)⁻¹) ^ k *
            (coveringMaskDist k β hβ0 hβ1 mask *
              ((uniformOfFintype (Fin q → maskSubspace mask)).map fun adv =>
                (xOfMaskAdv (fun i => (x i).1) adv,
                  yOfMaskAdv h3 (fun i => (x i).1) mask adv)) (x, y)) =
        ∏ i : Fin k, (F.length : ℝ≥0∞)⁻¹ *
          ∑ m : Option (Fin 3), coveringMaskSingle β hβ0 hβ1 m *
            match m, y i with
            | none, Sum.inl (e', a') =>
              if e' = (x i).1 ∧ a' = (x i).2 then ((2 : ℝ≥0∞) ^ (3 * q))⁻¹ else 0
            | some r, Sum.inr (v, a') =>
              if eqVar h3 (x i).1 r = v ∧ padAdvice r a' = (x i).2 then ((2 : ℝ≥0∞) ^ q)⁻¹ else 0
            | _, _ => 0 := by
      -- Factor RHS product using `Fintype.prod_sum`!
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mask _ => ?_
      rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply, Finset.prod_mul_distrib,
        ← mul_assoc, ← mul_assoc]
      congr 1
      -- Show `((Unif (Fin q → maskSubspace mask)).map ...) (x, y) = ∏ i, ...`!
      rw [PMF.map_apply, tsum_fintype]
      have hcard_mask : (Fintype.card (Fin q → maskSubspace mask) : ℝ≥0∞)⁻¹ =
          ∏ i : Fin k, match mask i with
            | none => ((2 : ℝ≥0∞) ^ (3 * q))⁻¹
            | some _ => ((2 : ℝ≥0∞) ^ q)⁻¹ := by
        rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod 2),
          ZMod.card, finrank_maskSubspace]
        have hkept : (Finset.univ.filter fun idx : Fin (3 * k) => maskKeeps mask idx = true).card =
            ∑ i : Fin k, match mask i with | none => 3 | some _ => 1 := by
          let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
            finProdFinEquiv.trans (finCongr (Nat.mul_comm k 3))
          have hbij : (Finset.univ.filter fun idx : Fin (3 * k) => maskKeeps mask idx = true).card =
              (Finset.univ.filter fun p : Fin k × Fin 3 => maskKeeps mask (e p) = true).card := by
            refine Finset.card_bij (fun idx _ => e.symm idx) ?_ (fun _ _ _ _ h => e.symm.injective
              h) ?_
            · intro idx hidx
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.1 hidx).2
            · intro p hp
              exact ⟨e p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩,
                e.symm_apply_apply p⟩
          rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases hm : mask i with
          | none => simp [e, maskKeeps_eq, hm]
          | some r => simp [e, maskKeeps_eq, hm]
        rw [hkept, ← pow_mul, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
        push_cast
        rw [ENNReal.prod_inv_distrib
          (fun _ _ _ _ _ => Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases mask i <;> simp [Nat.mul_comm]
      -- Match condition: `∃ adv` matching `(x, y)` iff every coordinate `i` matches!
      let coordOk (i : Fin k) : Prop :=
        match mask i, y i with
        | none, Sum.inl (e', a') => e' = (x i).1 ∧ a' = (x i).2
        | some r, Sum.inr (v, a') => eqVar h3 (x i).1 r = v ∧ padAdvice r a' = (x i).2
        | _, _ => False
      by_cases hall : ∀ i : Fin k, coordOk i
      · have hmem_mask (t : Fin q) : localAdvOfX x t ∈ maskSubspace mask := by
          intro idx hfalse
          set p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
          have hci := hall p.1
          simp only [coordOk] at hci
          simp only [maskKeeps_eq] at hfalse
          cases hm : mask p.1 with
          | none => rw [hm] at hfalse; cases hfalse
          | some r₀ =>
            rw [hm] at hci hfalse
            cases hyi : y p.1 with
            | inl _ => rw [hyi] at hci; exact hci.elim
            | inr va =>
              rw [hyi] at hci
              dsimp only at hci
              simp only [decide_eq_false_iff_not] at hfalse
              change (x p.1).2 t p.2 = 0
              rw [← hci.2, padAdvice_apply, ite_eq_right hfalse]
        let adv₀ : Fin q → maskSubspace mask := fun t => ⟨localAdvOfX x t, hmem_mask t⟩
        have hmatch₀ : (x, y) = (xOfMaskAdv (fun i => (x i).1) adv₀,
            yOfMaskAdv h3 (fun i => (x i).1) mask adv₀) := by
          refine Prod.ext (funext fun i => Prod.ext rfl (funext fun t => funext fun r => ?_))
            (funext fun i => ?_)
          · simp [xOfMaskAdv, adv₀, localAdvOfX]
          · have hci := hall i
            simp only [coordOk, yOfMaskAdv] at hci ⊢
            cases hm : mask i with
            | none =>
              rw [hm] at hci
              cases hyi : y i with
              | inl ea =>
                rw [hyi] at hci; congr 1
                exact Prod.ext hci.1 (funext fun t => funext fun r => by
                  simp [adv₀, localAdvOfX, hci.2])
              | inr _ => rw [hyi] at hci; exact hci.elim
            | some r₀ =>
              rw [hm] at hci
              cases hyi : y i with
              | inl _ => rw [hyi] at hci; exact hci.elim
              | inr va =>
                rw [hyi] at hci; congr 1
                exact Prod.ext hci.1.symm (funext fun t => by
                  simp [adv₀, localAdvOfX, ← hci.2, padAdvice_apply])
        rw [Finset.sum_eq_single adv₀]
        · rw [ite_eq_left hmatch₀, uniformOfFintype_apply, hcard_mask]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hci := hall i
          simp only [coordOk] at hci
          cases hm : mask i with
          | none =>
            rw [hm] at hci
            cases hyi : y i with
            | inl ea => rw [hyi] at hci; simp [hci]
            | inr _ => rw [hyi] at hci; exact hci.elim
          | some r₀ =>
            rw [hm] at hci
            cases hyi : y i with
            | inl _ => rw [hyi] at hci; exact hci.elim
            | inr va => rw [hyi] at hci; simp [hci]
        · intro adv _ hne; rw [ite_eq_right]; intro h; apply hne
          funext t; apply Subtype.ext
          have hx : x = xOfMaskAdv (fun i => (x i).1) adv := congrArg Prod.fst h
          rw [← localAdvOfX_xOfMaskAdv (fun i => (x i).1) adv t, ← hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hlhs0 : (∑ adv : Fin q → maskSubspace mask,
            if (x, y) = (xOfMaskAdv (fun i => (x i).1) adv,
                yOfMaskAdv h3 (fun i => (x i).1) mask adv)
              then uniformOfFintype (Fin q → maskSubspace mask) adv else 0) = 0 := by
          apply Finset.sum_eq_zero; intro adv _; rw [ite_eq_right]; intro h
          apply hi₀
          have hx := congrFun (congrArg Prod.fst h) i₀
          have hy := congrFun (congrArg Prod.snd h) i₀
          simp only [coordOk]
          cases hm : mask i₀ with
          | none =>
            simp only [yOfMaskAdv, hm] at hy
            rw [hy]
            exact ⟨rfl, (congrArg Prod.snd hx).symm⟩
          | some r₀ =>
            simp only [yOfMaskAdv, hm] at hy
            rw [hy]
            refine ⟨rfl, funext fun t => funext fun r => ?_⟩
            have hxr := congrFun (congrFun (congrArg Prod.snd hx) t) r
            simp only [xOfMaskAdv] at hxr
            rw [hxr, padAdvice_apply]
            by_cases hr : r = r₀
            · subst hr; simp
            · rw [ite_eq_right hr]
              have hfalse : maskKeeps mask (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i₀, r))) =
                  false := by simp [maskKeeps_eq, hm, hr]
              exact ((adv t).2 _ hfalse).symm
        rw [hlhs0]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        cases hm : mask i₀ <;> cases hyi : y i₀
        · simp only [coordOk, hm, hyi] at hi₀; simp [hi₀]
        · rfl
        · rfl
        · simp only [coordOk, hm, hyi] at hi₀; simp [hi₀]
    rw [hprod_rhs]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hsingle (x i) (y i)]
    congr 1
    cases hyi : y i with
    | inl ea =>
      rw [Fintype.sum_option]
      have h0 : ∑ r : Fin 3, coveringMaskSingle β hβ0 hβ1 (some r) * (0 : ℝ≥0∞) = 0 := by simp
      rw [h0, add_zero]
      by_cases h : ea.1 = (x i).1 ∧ ea.2 = (x i).2 <;> simp [h]
    | inr va =>
      rw [Fintype.sum_option, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : eqVar h3 (x i).1 r = va.1 ∧ padAdvice r va.2 = (x i).2 <;> simp [h]
  · intro U _ hne
    have hz : ∑ mask : Fin k → Option (Fin 3),
        coveringMaskDist k β hβ0 hβ1 mask *
          ((uniformOfFintype (Fin q → maskSubspace mask)).map fun adv =>
            (xOfMaskAdv U adv, yOfMaskAdv h3 U mask adv)) (x, y) = 0 := by
      apply Finset.sum_eq_zero; intro mask _
      have hz2 : ((uniformOfFintype (Fin q → maskSubspace mask)).map fun adv =>
          (xOfMaskAdv U adv, yOfMaskAdv h3 U mask adv)) (x, y) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        apply Finset.sum_eq_zero; intro adv _; rw [ite_eq_right]; intro h
        apply hne; funext i
        exact (congrArg Prod.fst (congrFun (congrArg Prod.fst h) i)).symm
      rw [hz2, mul_zero]
    rw [hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Linear independence probability and exact uniform subspace law of `q` random vectors -/

/-- For any subspace `W ≤ 𝔽₂^{3k}` with `k ≤ finrank W`, at least a `1 - 2 ^ (q - k)` fraction of
`q`-tuples in `W` are linearly independent. -/
theorem prob_linearIndependent_subspace_ge {k q : ℕ} {W : Submodule (ZMod 2) (F2Vec (3 * k))}
    (hdim : k ≤ Module.finrank (ZMod 2) W)
    [Fintype W] [DecidablePred fun adv : Fin q → W => LinearIndependent (ZMod 2) adv] :
    1 - (2 : ℝ) ^ ((q : ℤ) - (k : ℤ)) ≤
      ((Finset.univ.filter fun adv : Fin q → W => LinearIndependent (ZMod 2) adv).card : ℝ) /
        (Fintype.card (Fin q → W) : ℝ) := by
  classical
  set d := Module.finrank (ZMod 2) W
  have hWcard : Fintype.card W = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have htot : Fintype.card (Fin q → W) = (2 ^ d) ^ q := by
    rw [Fintype.card_fun, Fintype.card_fin, hWcard]
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin q → W) : ℝ) := by
    rw [htot]; positivity
  -- Count linearly dependent tuples via union bound over nonzero `c : Fin q → ZMod 2`!
  let depOf (c : Fin q → ZMod 2) : Finset (Fin q → W) :=
    Finset.univ.filter fun adv => ∑ t : Fin q, c t • adv t = 0
  have hcov : (Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv) ⊆
      (Finset.univ.filter fun c : Fin q → ZMod 2 => c ≠ 0).biUnion depOf := by
    intro adv hadv
    have hnot := (Finset.mem_filter.1 hadv).2
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨c, hsum, t₀, ht₀⟩ := hnot
    refine Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hc0 => ht₀ (by
      simp [hc0])⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsum⟩⟩
  have hdep_card (c : Fin q → ZMod 2) (hc : c ≠ 0) :
      (depOf c).card * 2 ^ d ≤ (2 ^ d) ^ q := by
    have hex : ∃ t₀ : Fin q, c t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc (funext hall)
    obtain ⟨t₀, ht₀⟩ := hex
    have hc1 : c t₀ = 1 := by
      have hfin := ZMod.val_lt (c t₀)
      rcases (by omega : (c t₀).val = 0 ∨ (c t₀).val = 1) with h0 | h1
      · exact absurd (by rw [← ZMod.natCast_zmod_val (c t₀), h0]; rfl) ht₀
      · rw [← ZMod.natCast_zmod_val (c t₀), h1]; rfl
    have hcard_le : (depOf c).card ≤ Fintype.card ({t : Fin q // t ≠ t₀} → W) := by
      refine Finset.card_le_card_of_injOn (fun adv (t : {t : Fin q // t ≠ t₀}) => adv t.1)
        (fun _ _ => Finset.mem_univ _) ?_
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.1 ha₁).2
      have h2 := (Finset.mem_filter.1 ha₂).2
      funext t
      by_cases ht : t = t₀
      · subst t
        have hs1 := Finset.add_sum_erase Finset.univ (fun i => c i • a₁ i) (Finset.mem_univ t₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun i => c i • a₂ i) (Finset.mem_univ t₀)
        rw [h1, hc1, one_smul] at hs1
        rw [h2, hc1, one_smul] at hs2
        have herase : ∑ x ∈ Finset.univ.erase t₀, c x • a₁ x =
            ∑ x ∈ Finset.univ.erase t₀, c x • a₂ x :=
          Finset.sum_congr rfl fun i hi => by
            have hi' : a₁ i = a₂ i := congrFun heq ⟨i, (Finset.mem_erase.1 hi).1⟩
            rw [hi']
        rw [herase] at hs1
        exact add_right_cancel (hs1.trans hs2.symm)
      · exact congrFun heq ⟨t, ht⟩
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ t₀))
    have hrhs : Fintype.card ({t : Fin q // t ≠ t₀} → W) * 2 ^ d = (2 ^ d) ^ q := by
      rw [Fintype.card_fun, hWcard, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique, ← pow_succ, Nat.sub_add_cancel hq_pos]
    exact (Nat.mul_le_mul_right (2 ^ d) hcard_le).trans hrhs.le
  have hbad_mul :
      ((Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv).card : ℝ) *
        (2 : ℝ) ^ d ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ d) ^ q := by
    have hnat : (Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv).card *
        2 ^ d ≤ 2 ^ q * (2 ^ d) ^ q := by
      calc _ ≤ ((Finset.univ.filter fun c : Fin q → ZMod 2 => c ≠ 0).biUnion depOf).card * 2 ^ d :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hcov)
        _ ≤ (∑ c ∈ Finset.univ.filter fun c : Fin q → ZMod 2 => c ≠ 0, (depOf c).card) * 2 ^ d :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ c ∈ Finset.univ.filter fun c : Fin q → ZMod 2 => c ≠ 0, (depOf c).card * 2 ^ d :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _c ∈ Finset.univ.filter fun c : Fin q → ZMod 2 => c ≠ 0, (2 ^ d) ^ q :=
            Finset.sum_le_sum fun c hc => hdep_card c (Finset.mem_filter.1 hc).2
        _ ≤ (Finset.univ : Finset (Fin q → ZMod 2)).card * (2 ^ d) ^ q := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = 2 ^ q * (2 ^ d) ^ q := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hnat
  have hbad_div :
      ((Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv).card : ℝ) /
        (Fintype.card (Fin q → W) : ℝ) ≤ (2 : ℝ) ^ ((q : ℤ) - (k : ℤ)) := by
    rw [htot, div_le_iff₀ (by positivity)]
    have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hdim
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h1 : ((Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv).card :
    ℝ) ≤
        ((2 : ℝ) ^ q / (2 : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2d_pos]
      simpa [Nat.cast_pow, Nat.cast_ofNat] using hbad_mul
    have h2 : (2 : ℝ) ^ q / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ ((q : ℤ) - (k : ℤ)) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    calc _ ≤ ((2 : ℝ) ^ q / (2 : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ q := h1
      _ ≤ (2 : ℝ) ^ ((q : ℤ) - (k : ℤ)) * (((2 ^ d) ^ q : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hsum : ((Finset.univ.filter fun adv : Fin q → W => LinearIndependent (ZMod 2) adv).card : ℝ)
  +
      ((Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv).card : ℝ) =
      (Fintype.card (Fin q → W) : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q → W)))
      (p := fun adv => LinearIndependent (ZMod 2) adv)
    rw [Finset.card_univ] at this
    exact_mod_cast this
  have hdiv_sum :
      ((Finset.univ.filter fun adv : Fin q → W => LinearIndependent (ZMod 2) adv).card : ℝ) /
        (Fintype.card (Fin q → W) : ℝ) +
      ((Finset.univ.filter fun adv : Fin q → W => ¬ LinearIndependent (ZMod 2) adv).card : ℝ) /
        (Fintype.card (Fin q → W) : ℝ) = 1 := by
    rw [← add_div, hsum, div_self htot_pos.ne']
  linarith

/-- Exact uniformity of the spanned `q`-subspace: conditioned on linear independence, `q` uniform
vectors in `W` span every `q`-subspace `Q₀ ≤ W` with exact equal probability! -/
theorem prob_linearIndependent_span_eq {k q : ℕ} {W : Submodule (ZMod 2) (F2Vec (3 * k))}
    (Q₀ : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) (hQ₀ : Q₀.1 ≤ W)
    [Fintype W]
    [Fintype {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W}]
    [DecidablePred fun adv : Fin q → W =>
      LinearIndependent (ZMod 2) adv ∧
        Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q₀.1]
    [DecidablePred fun adv : Fin q → W => LinearIndependent (ZMod 2) adv] :
    ((Finset.univ.filter fun adv : Fin q → W =>
        LinearIndependent (ZMod 2) adv ∧
          Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q₀.1).card : ℝ) /
      (Fintype.card (Fin q → W) : ℝ) =
    (((Finset.univ.filter fun adv : Fin q → W => LinearIndependent (ZMod 2) adv).card : ℝ) /
        (Fintype.card (Fin q → W) : ℝ)) /
      (Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W} : ℝ) := by
  classical
  let fib (Q : {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W}) :
      Finset (Fin q → W) :=
    Finset.univ.filter fun adv =>
      LinearIndependent (ZMod 2) adv ∧
        Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q.1.1
  -- Every fiber has the exact same cardinality `Fintype.card {v : Fin q → F2Vec q // LI v}`!
  have hfib_eq (Q : {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W}) :
      (fib Q).card =
        (Finset.univ.filter fun v : Fin q → F2Vec q => LinearIndependent (ZMod 2) v).card := by
    let eQ : Q.1.1 ≃ₗ[ZMod 2] F2Vec q :=
      (Module.finBasis (ZMod 2) Q.1.1).equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (finCongr Q.1.2.symm))
    refine Finset.card_bij
      (fun adv hadv => fun t => eQ ⟨(adv t).1, by
        rw [← (Finset.mem_filter.1 hadv).2.2]; exact Submodule.subset_span ⟨t, rfl⟩⟩) ?_ ?_ ?_
    · intro adv hadv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hli := (Finset.mem_filter.1 hadv).2.1
      have hli_Q : LinearIndependent (ZMod 2) (fun t : Fin q =>
          (⟨(adv t).1, by rw [← (Finset.mem_filter.1 hadv).2.2]; exact Submodule.subset_span ⟨t,
          rfl⟩⟩ :
            Q.1.1)) := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro g hg
        apply hli g
        apply Subtype.ext
        have hval := congrArg Subtype.val hg
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
      exact hli_Q.map' eQ.toLinearMap (LinearEquiv.ker eQ)
    · intro a₁ _ a₂ _ h
      funext t; apply Subtype.ext
      exact congrArg (fun z : Q.1.1 => z.1) (eQ.injective (congrFun h t))
    · intro v hv
      have hli_v := (Finset.mem_filter.1 hv).2
      let adv : Fin q → W := fun t => ⟨(eQ.symm (v t)).1, Q.2 (eQ.symm (v t)).2⟩
      have hli_adv : LinearIndependent (ZMod 2) adv := by
        have h1 : LinearIndependent (ZMod 2) (fun t => eQ.symm (v t)) :=
          hli_v.map' eQ.symm.toLinearMap (LinearEquiv.ker eQ.symm)
        rw [Fintype.linearIndependent_iff] at h1 ⊢
        intro g hg
        apply h1 g
        apply Subtype.ext
        have hval := congrArg Subtype.val hg
        simpa [adv, Submodule.coe_sum, Submodule.coe_smul] using hval
      have hspan : Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q.1.1 := by
        have hle : Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) ≤ Q.1.1 := by
          rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact (eQ.symm (v t)).2
        have hli_val : LinearIndependent (ZMod 2) (fun t => (adv t).1) := by
          rw [Fintype.linearIndependent_iff] at hli_adv ⊢
          intro g hg; apply hli_adv g; apply Subtype.ext
          simpa [Submodule.coe_sum, Submodule.coe_smul] using hg
        exact Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_eq_card hli_val, Fintype.card_fin, Q.1.2])
      refine ⟨adv, Finset.mem_filter.2 ⟨Finset.mem_univ _, hli_adv, hspan⟩, funext fun t => ?_⟩
      simp [adv]
  have hpart : (Finset.univ.filter fun adv : Fin q → W => LinearIndependent (ZMod 2) adv) =
      Finset.univ.biUnion fib := by
    ext adv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib]
    constructor
    · intro hli
      have hli_val : LinearIndependent (ZMod 2) (fun t => (adv t).1) := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro g hg; apply hli g; apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hg
      let Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q :=
        ⟨Submodule.span (ZMod 2) (Set.range fun t => (adv t).1),
          by rw [finrank_span_eq_card hli_val, Fintype.card_fin]⟩
      have hQW : Q.1 ≤ W := by
        rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact (adv t).2
      exact ⟨⟨Q, hQW⟩, hli, rfl⟩
    · rintro ⟨_, hli, _⟩; exact hli
  have hdisj : (Set.univ : Set {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤
      W}).PairwiseDisjoint fib := by
    intro Q₁ _ Q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro adv h1 h2
    exact hne (Subtype.ext (Subtype.ext ((Finset.mem_filter.1 h1).2.2.symm.trans
      (Finset.mem_filter.1 h2).2.2)))
  have htot_li : (Finset.univ.filter fun adv : Fin q → W => LinearIndependent (ZMod 2) adv).card =
      Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W} *
        (fib ⟨Q₀, hQ₀⟩).card := by
    rw [hpart, Finset.card_biUnion (fun a _ b _ h => hdisj (Set.mem_univ a) (Set.mem_univ b) h)]
    calc ∑ Q, (fib Q).card = ∑ _Q, (fib ⟨Q₀, hQ₀⟩).card :=
          Finset.sum_congr rfl fun Q _ => (hfib_eq Q).trans (hfib_eq ⟨Q₀, hQ₀⟩).symm
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hQcard_pos : (0 : ℝ) <
      (Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W} : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨⟨Q₀, hQ₀⟩⟩)
  rw [htot_li, Nat.cast_mul]
  field_simp [hQcard_pos.ne']
  congr 2; ext adv; simp [fib]

/-! ### Exact posterior identity for `coveringDistCond'` -/

/-- Exact posterior identity connecting `coveringDistCond' Q` to conditional expectations over
`mask | Q`: for any `Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q` and predicate `P` on
`ℓ`-subspaces, `(𝒬' Q) * Pr_{L ~ ℒ'_Q}[P L]` equals the sum over `mask` with `Q ≤ maskSubspace mask`
of `P(mask) / #{Q' ≤ maskSubspace mask} * Pr_{L ~ Unif({Q ≤ L ≤ maskSubspace mask})}[P L]`. -/
theorem coveringDistCond'_eq_posterior {k ℓ q : ℕ} (hℓ : ℓ ≤ k) (hqℓ : q ≤ ℓ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt1 : β < 1)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (P : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ → Prop)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ)]
    [∀ mask : Fin k → Option (Fin 3),
      Fintype {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ maskSubspace mask}]
    [∀ mask : Fin k → Option (Fin 3), Decidable (Q.1 ≤ maskSubspace mask)]
    [∀ mask : Fin k → Option (Fin 3),
      DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
        Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧ P L]
    [∀ mask : Fin k → Option (Fin 3),
      DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
        Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask] :
    (coveringDist' k q (hqℓ.trans hℓ) β hβ0 hβlt1.le Q).toReal *
      ((coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q).toOuterMeasure {L | P L}).toReal =
    ∑ mask : Fin k → Option (Fin 3),
      (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
        if Q.1 ≤ maskSubspace mask then
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
              Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧ P L).card : ℝ) /
            ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
              Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask).card : ℝ) /
            (Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
              Q'.1 ≤ maskSubspace mask} : ℝ)
        else 0 := by
  classical
  set ℒ' := coveringDist' k ℓ hℓ β hβ0 hβlt1.le
  set 𝒬' := coveringDist' k q (hqℓ.trans hℓ) β hβ0 hβlt1.le
  set Cqℓ : ℝ := qBinom 2 ℓ q
  have hCqℓ_pos : 0 < Cqℓ := by
    dsimp only [Cqℓ]
    rw [qBinom_eq_prod]
    simp only [Nat.cast_ofNat]
    refine Finset.prod_pos fun i hi => div_pos ?_ ?_
    · have : (2 : ℝ) ^ i < (2 : ℝ) ^ ℓ :=
        pow_lt_pow_right₀ (by norm_num) (lt_of_lt_of_le (Finset.mem_range.1 hi) hqℓ)
      linarith
    · have : (2 : ℝ) ^ i < (2 : ℝ) ^ q := pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.1 hi)
      linarith
  -- Double-counting inside any `W` with `Q.1 ≤ W`: `#{L ≤ W} * Cqℓ = #{Q ≤ L ≤ W} * #{Q' ≤ W}`!
  have hdouble (mask : Fin k → Option (Fin 3)) (hQW : Q.1 ≤ maskSubspace mask) :
      (Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L'.1 ≤ maskSubspace mask} :
      ℝ) *
        Cqℓ =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
          Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask).card : ℝ) *
        (Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
          Q'.1 ≤ maskSubspace mask} : ℝ) := by
    set W := maskSubspace mask
    have hℓW : ℓ ≤ Module.finrank (ZMod 2) W := hℓ.trans (le_finrank_maskSubspace mask)
    have hcard_L : (Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L'.1 ≤ W} : ℝ)
    =
        qBinom 2 (Module.finrank (ZMod 2) W) ℓ := by
      let e : {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L'.1 ≤ W} ≃
          GrassmannVertex (ZMod 2) W ℓ :=
        { toFun := fun L => ⟨L.1.1.comap W.subtype, by
            rw [← finrank_map_of_injective (Submodule.injective_subtype W),
              map_comap_subtype_eq_self L.2, L.1.2]⟩
          invFun := fun M => ⟨⟨M.1.map W.subtype, by
            rw [finrank_map_of_injective (Submodule.injective_subtype W), M.2]⟩,
            Submodule.map_subtype_le W M.1⟩
          left_inv := fun L => Subtype.ext (Subtype.ext (map_comap_subtype_eq_self L.2))
          right_inv := fun M => Subtype.ext (Submodule.comap_map_eq_of_injective
            (Submodule.injective_subtype W) M.1) }
      rw [Fintype.card_congr e, card_grassmannVertex hℓW, ZMod.card]
    have hcard_Q : (Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W} : ℝ)
    =
        qBinom 2 (Module.finrank (ZMod 2) W) q := by
      let e : {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W} ≃
          GrassmannVertex (ZMod 2) W q :=
        { toFun := fun M => ⟨M.1.1.comap W.subtype, by
            rw [← finrank_map_of_injective (Submodule.injective_subtype W),
              map_comap_subtype_eq_self M.2, M.1.2]⟩
          invFun := fun M => ⟨⟨M.1.map W.subtype, by
            rw [finrank_map_of_injective (Submodule.injective_subtype W), M.2]⟩,
            Submodule.map_subtype_le W M.1⟩
          left_inv := fun M => Subtype.ext (Subtype.ext (map_comap_subtype_eq_self M.2))
          right_inv := fun M => Subtype.ext (Submodule.comap_map_eq_of_injective
            (Submodule.injective_subtype W) M.1) }
      rw [Fintype.card_congr e, card_grassmannVertex (hqℓ.trans hℓW), ZMod.card]
    have hcard_QL : ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
          Q.1 ≤ L.1 ∧ L.1 ≤ W).card : ℝ) =
        qBinom 2 (Module.finrank (ZMod 2) W - q) (ℓ - q) := by
      let Qw : Submodule (ZMod 2) W := Q.1.comap W.subtype
      have hQw_dim : Module.finrank (ZMod 2) Qw = q := by
        rw [← finrank_map_of_injective (Submodule.injective_subtype W),
          map_comap_subtype_eq_self hQW, Q.2]
      have hbij : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
            Q.1 ≤ L.1 ∧ L.1 ≤ W).card =
          (Finset.univ.filter fun M : GrassmannVertex (ZMod 2) W ℓ => Qw ≤ M.1).card := by
        refine Finset.card_bij (fun L hL => ⟨L.1.comap W.subtype, by
            rw [← finrank_map_of_injective (Submodule.injective_subtype W),
              map_comap_subtype_eq_self (Finset.mem_filter.1 hL).2.2, L.2]⟩) ?_ ?_ ?_
        · intro L hL
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Submodule.comap_mono (Finset.mem_filter.1 hL).2.1⟩
        · intro L₁ hL₁ L₂ hL₂ h
          apply Subtype.ext
          rw [← map_comap_subtype_eq_self (Finset.mem_filter.1 hL₁).2.2,
            ← map_comap_subtype_eq_self (Finset.mem_filter.1 hL₂).2.2]
          exact congrArg (fun M : GrassmannVertex (ZMod 2) W ℓ => M.1.map W.subtype) h
        · intro M hM
          refine ⟨⟨M.1.map W.subtype, by
            rw [finrank_map_of_injective (Submodule.injective_subtype W), M.2]⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Submodule.map_subtype_le W M.1⟩,
            Subtype.ext (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype W) M.1)⟩
          rw [← map_comap_subtype_eq_self hQW]
          exact Submodule.map_mono (Finset.mem_filter.1 hM).2
      rw [hbij, card_zoomSet Qw hQw_dim hqℓ, card_grassmannVertex (by
          have := Submodule.finrank_quotient_add_finrank Qw; omega), ZMod.card]
      have hqdim : Module.finrank (ZMod 2) (W ⧸ Qw) = Module.finrank (ZMod 2) W - q := by
        have := Submodule.finrank_quotient_add_finrank Qw; omega
      rw [hqdim]
    rw [hcard_L, hcard_Q, hcard_QL]
    -- Gaussian binomial absorption identity:
    -- `[d choose ℓ]_2 [ℓ choose q]_2 = [d choose q]_2 [d-q choose ℓ-q]_2`.
    have hsum_eq : ∑ Q' : GrassmannVertex (ZMod 2) W q,
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) W ℓ => Q'.1 ≤ L.1).card : ℝ) =
        ∑ L : GrassmannVertex (ZMod 2) W ℓ,
          ((Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) W q => Q'.1 ≤ L.1).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    have hl (Q' : GrassmannVertex (ZMod 2) W q) :
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) W ℓ => Q'.1 ≤ L.1).card : ℝ) =
          qBinom 2 (Module.finrank (ZMod 2) W - q) (ℓ - q) := by
      rw [card_zoomSet Q'.1 Q'.2 hqℓ, card_grassmannVertex (by
          have := Submodule.finrank_quotient_add_finrank Q'.1; omega), ZMod.card]
      have hqdim : Module.finrank (ZMod 2) (W ⧸ Q'.1) = Module.finrank (ZMod 2) W - q := by
        have := Submodule.finrank_quotient_add_finrank Q'.1; omega
      rw [hqdim]
    have hr (L : GrassmannVertex (ZMod 2) W ℓ) :
        ((Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) W q => Q'.1 ≤ L.1).card : ℝ) = Cqℓ :=
        by
      let e : {Q' : GrassmannVertex (ZMod 2) W q // Q'.1 ≤ L.1} ≃ GrassmannVertex (ZMod 2) L.1 q :=
        { toFun := fun Q' => ⟨Q'.1.1.comap L.1.subtype, by
            rw [← finrank_map_of_injective (Submodule.injective_subtype L.1),
              map_comap_subtype_eq_self Q'.2, Q'.1.2]⟩
          invFun := fun M => ⟨⟨M.1.map L.1.subtype, by
            rw [finrank_map_of_injective (Submodule.injective_subtype L.1), M.2]⟩,
            Submodule.map_subtype_le L.1 M.1⟩
          left_inv := fun Q' => Subtype.ext (Subtype.ext (map_comap_subtype_eq_self Q'.2))
          right_inv := fun M => Subtype.ext (Submodule.comap_map_eq_of_injective
            (Submodule.injective_subtype L.1) M.1) }
      have hcard_in : (Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) W q => Q'.1 ≤ L.1).card
      =
          Fintype.card (GrassmannVertex (ZMod 2) L.1 q) := by
        rw [← Fintype.card_congr e, Fintype.card_subtype]
      rw [hcard_in, card_grassmannVertex (L.2.symm ▸ hqℓ), ZMod.card, L.2]
    simp_rw [hl, hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_grassmannVertex hℓW, card_grassmannVertex (hqℓ.trans hℓW), ZMod.card] at hsum_eq
    linarith
  -- Compute `(ℒ'.toOuterMeasure {L' | Q.1 ≤ L'.1}).toReal = Cqℓ * (𝒬' Q).toReal`!
  have hQ'_pos : 0 < (𝒬' Q).toReal := by
    dsimp only [𝒬']
    rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
    refine ⟨fun _ => none, Finset.mem_univ _, mul_pos ?_ ?_⟩
    · rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
      exact Finset.prod_pos fun _ _ => by rw [coveringMaskSingle_none hβ0 hβlt1.le]; linarith
    · have htop0 : maskSubspace (fun _ : Fin k => (none : Option (Fin 3))) = ⊤ := by
        rw [eq_top_iff]; intro x _ idx hf; simp [maskKeeps_eq] at hf
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ⟨Q, by rw [htop0]; exact le_top⟩]
      · simp [uniformOfFintype_apply,
          Fintype.card_pos_iff.2 (nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) _)]
      · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
  have hmarg_eq : (ℒ'.toOuterMeasure {L' | Q.1 ≤ L'.1}).toReal = Cqℓ * (𝒬' Q).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq]
    have hL_eval (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
        (ℒ' L).toReal = ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
            if L.1 ≤ maskSubspace mask then
              ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
            else 0 := by
      dsimp only [ℒ']
      rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
      refine Finset.sum_congr rfl fun mask _ => ?_
      congr 1
      have : Nonempty {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
          L'.1 ≤ maskSubspace mask} := nonempty_subspace_le_maskSubspace hℓ mask
      rw [PMF.map_apply, tsum_fintype]
      by_cases hLW : L.1 ≤ maskSubspace mask
      · rw [ite_eq_left hLW, Finset.sum_eq_single ⟨L, hLW⟩]
        · simp [uniformOfFintype_apply]
        · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hLW,
          Finset.sum_eq_zero (fun a _ => ite_eq_right fun (h : L = a.1) => hLW (h ▸ a.2)),
          ENNReal.toReal_zero]
    have hQ_eval :
        (𝒬' Q).toReal = ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
            if Q.1 ≤ maskSubspace mask then
              ((Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
                Q'.1 ≤ maskSubspace mask} : ℝ))⁻¹
            else 0 := by
      dsimp only [𝒬']
      rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
      refine Finset.sum_congr rfl fun mask _ => ?_
      congr 1
      have : Nonempty {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
          Q'.1 ≤ maskSubspace mask} := nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) mask
      rw [PMF.map_apply, tsum_fintype]
      by_cases hQW : Q.1 ≤ maskSubspace mask
      · rw [ite_eq_left hQW, Finset.sum_eq_single ⟨Q, hQW⟩]
        · simp [uniformOfFintype_apply]
        · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hQW,
          Finset.sum_eq_zero (fun a _ => ite_eq_right fun (h : Q = a.1) => hQW (h ▸ a.2)),
          ENNReal.toReal_zero]
    simp_rw [hL_eval]
    have hswap : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
          (if Q.1 ≤ L.1 then ∑ mask : Fin k → Option (Fin 3),
              (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
                if L.1 ≤ maskSubspace mask then
                  ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                    L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
                else 0
            else 0) =
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
            ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
              if Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask then
                ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                  L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0 := by
      have h1 (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
          (if Q.1 ≤ L.1 then ∑ mask : Fin k → Option (Fin 3),
              (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
                if L.1 ≤ maskSubspace mask then
                  ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                    L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
                else 0
            else 0) =
          ∑ mask : Fin k → Option (Fin 3),
            (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
              if Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask then
                ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                  L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0 := by
        split_ifs with hQL
        · refine Finset.sum_congr rfl fun mask _ => by simp [hQL]
        · symm; apply Finset.sum_eq_zero; intro mask _; simp [hQL]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mask _ => by rw [← Finset.mul_sum]
    rw [hswap, hQ_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mask _ => ?_
    by_cases hQW : Q.1 ≤ maskSubspace mask
    · rw [ite_eq_left hQW, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      have hd := hdouble mask hQW
      have hLpos : (0 : ℝ) < Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
          L'.1 ≤ maskSubspace mask} :=
        Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_subspace_le_maskSubspace hℓ mask))
      have hQpos : (0 : ℝ) < Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
          Q'.1 ≤ maskSubspace mask} :=
        Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ)
        mask))
      field_simp [hLpos.ne', hQpos.ne']
      rw [mul_assoc, mul_assoc, ← hd]
    · rw [ite_eq_right hQW, mul_zero, mul_zero]
      have hz : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
          (if Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask then
            ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
              L'.1 ≤ maskSubspace mask} : ℝ))⁻¹ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro L _; rw [ite_eq_right]; rintro ⟨h1, h2⟩
        exact hQW (h1.trans h2)
      rw [hz, mul_zero]
  -- Now evaluate LHS = `∑ L with Q ≤ L ∧ P L, (ℒ' L).toReal / Cqℓ` and swap sums!
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
  simp only [Set.mem_ofPred_eq]
  have hne_cond : ∃ L ∈ {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1 ≤ L.1},
      L ∈ (coveringDist' k ℓ hℓ β hβ0 hβlt1.le).support := by
    by_contra hall; push Not at hall
    have h0 : ℒ'.toOuterMeasure {L' | Q.1 ≤ L'.1} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_zero]
      intro L' _; by_cases hQL : Q.1 ≤ L'.1
      · simp only [Set.indicator_of_mem (show L' ∈ {L' | Q.1 ≤ L'.1} from hQL)]
        exact Classical.not_not.1 (mt (PMF.mem_support_iff ℒ' L').2 (hall L' hQL))
      · exact Set.indicator_of_notMem hQL _
    rw [h0, ENNReal.toReal_zero] at hmarg_eq
    nlinarith [mul_pos hCqℓ_pos hQ'_pos]
  have hterm (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
      (𝒬' Q).toReal * (if P L then (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal else 0) =
        if Q.1 ≤ L.1 ∧ P L then (ℒ' L).toReal / Cqℓ else 0 := by
    rw [coveringDistCond'_eq_filter hℓ hqℓ hβ0 hβlt1 Q hne_cond,
      Cslib.Probability.PMF.filter_apply_toReal, hmarg_eq]
    simp only [Set.mem_ofPred_eq]
    by_cases hP : P L <;> by_cases hQL : Q.1 ≤ L.1
    · rw [ite_eq_left hP, ite_eq_left hQL, ite_eq_left ⟨hQL, hP⟩]
      field_simp [hQ'_pos.ne', hCqℓ_pos.ne']
      rfl
    · simp [hP, hQL]
    · simp [hP, hQL]
    · simp [hP, hQL]
  simp_rw [hterm]
  have hL_eval (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
      (ℒ' L).toReal = ∑ mask : Fin k → Option (Fin 3),
        (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
          if L.1 ≤ maskSubspace mask then
            ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
              L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
          else 0 := by
    dsimp only [ℒ']
    rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun mask _ => ?_
    congr 1
    have : Nonempty {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
        L'.1 ≤ maskSubspace mask} := nonempty_subspace_le_maskSubspace hℓ mask
    rw [PMF.map_apply, tsum_fintype]
    by_cases hLW : L.1 ≤ maskSubspace mask
    · rw [ite_eq_left hLW, Finset.sum_eq_single ⟨L, hLW⟩]
      · simp [uniformOfFintype_apply]
      · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hLW,
        Finset.sum_eq_zero (fun a _ => ite_eq_right fun (h : L = a.1) => hLW (h ▸ a.2)),
        ENNReal.toReal_zero]
  simp_rw [hL_eval]
  have hswap : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
        (if Q.1 ≤ L.1 ∧ P L then
          (∑ mask : Fin k → Option (Fin 3),
            (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
              if L.1 ≤ maskSubspace mask then
                ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                  L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0) / Cqℓ
        else 0) =
      ∑ mask : Fin k → Option (Fin 3),
        (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
          ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
            if Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧ P L then
              ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ maskSubspace mask} : ℝ) * Cqℓ)⁻¹
            else 0 := by
    have h1 (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
        (if Q.1 ≤ L.1 ∧ P L then
          (∑ mask : Fin k → Option (Fin 3),
            (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
              if L.1 ≤ maskSubspace mask then
                ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                  L'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0) / Cqℓ
        else 0) =
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
            if Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧ P L then
              ((Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ maskSubspace mask} : ℝ) * Cqℓ)⁻¹
            else 0 := by
      split_ifs with hQP
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun mask _ => ?_
        by_cases hLW : L.1 ≤ maskSubspace mask
        · simp only [hQP.1, hQP.2, hLW, and_self, ite_true, div_eq_mul_inv, mul_inv_rev]
          ring
        · simp [hLW]
      · symm; apply Finset.sum_eq_zero; intro mask _
        have hnot : ¬ (Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧ P L) := fun h => hQP ⟨h.1, h.2.2⟩
        simp [hnot]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mask _ => by rw [← Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun mask _ => ?_
  congr 1
  by_cases hQW : Q.1 ≤ maskSubspace mask
  · rw [ite_eq_left hQW, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, hdouble mask hQW, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · rw [ite_eq_right hQW]
    apply Finset.sum_eq_zero; intro L _; rw [ite_eq_right]; rintro ⟨h1, h2, _⟩
    exact hQW (h1.trans h2)


end Papers.toc_v021a010
