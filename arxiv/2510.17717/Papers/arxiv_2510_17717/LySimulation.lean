module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.BernoulliEncoding
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Probe-to-One-Way Communication Simulation (`thm:ly_simulation`, `main.tex:374, 605-611`)

Proves the static-cache cell-probe to one-way communication simulation theorem
(`thm:ly_simulation`) unconditionally under standard Lean axioms, combining the dyadic Chebyshev
zero-indicator polynomial (`ChebyshevApprox.lean`), Bernoulli snapshot encoding and Chernoff
truncation (`BernoulliEncoding.lean`), and a pruned recursive `ProbeTree` polynomial estimator.

## Main results

* `Papers.arxiv_2510_17717.thm_ly_simulation`: quantitative simulation lower bound on
  `oneWayDiscBound` from a `StaticCacheDS` (`thm:ly_simulation`, `main.tex:374, 605-611`).
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Pruned Recursive `ProbeTree` Polynomial Estimator -/

/-- Alice's recursive `ProbeTree` polynomial estimator using only `preMem`, the revealed `cacheMap`,
and the revealed `sampMap` (without knowing `t` or unsampled cells!). -/
private noncomputable def treeEst {cells w : ℕ} (preMem : Mem cells w)
    (cacheMap sampMap : Fin cells → Option (Fin (2 ^ w))) (p : ℝ) :
    ProbeTree cells w Bool → (ℕ → ℝ) → (Fin cells → Option (Fin (2 ^ w))) → ℕ → ℕ → ℝ
  | .pure b, h, _, _, _ => boolSign b * h 0
  | .liftBind (.write c v) cont, h, localMem, remD, remK =>
      match remD with
      | 0 => 0
      | remD' + 1 => treeEst preMem cacheMap sampMap p (cont PUnit.unit) h
          (Function.update localMem c (some v)) remD' remK
  | .liftBind (.read c) cont, h, localMem, remD, remK =>
      match remD with
      | 0 => 0
      | remD' + 1 =>
        match localMem c with
        | some v => treeEst preMem cacheMap sampMap p (cont v) h localMem remD' remK
        | none =>
          match cacheMap c with
          | some v => treeEst preMem cacheMap sampMap p (cont v) h
              (Function.update localMem c (some v)) remD' remK
          | none =>
            match sampMap c with
            | none => treeEst preMem cacheMap sampMap p (cont (preMem c)) h
                (Function.update localMem c (some (preMem c))) remD' remK
            | some v =>
                treeEst preMem cacheMap sampMap p (cont (preMem c)) (fun y => h (y + 1))
                  (Function.update localMem c (some (preMem c))) remD' remK +
                match remK with
                | 0 => 0
                | remK' + 1 =>
                    p⁻¹ * treeEst preMem cacheMap sampMap p (cont v) h
                      (Function.update localMem c (some v)) remD' remK'

/-- Linearity of `treeEst` in the weight sequence `h`. -/
private theorem treeEst_linear {cells w : ℕ} (preMem : Mem cells w)
    (cacheMap sampMap : Fin cells → Option (Fin (2 ^ w))) (p a b : ℝ)
    (h₁ h₂ : ℕ → ℝ) (tr : ProbeTree cells w Bool)
    (localMem : Fin cells → Option (Fin (2 ^ w))) (remD remK : ℕ) :
    treeEst preMem cacheMap sampMap p tr (fun y => a * h₁ y + b * h₂ y) localMem remD remK =
      a * treeEst preMem cacheMap sampMap p tr h₁ localMem remD remK +
      b * treeEst preMem cacheMap sampMap p tr h₂ localMem remD remK := by
  induction tr generalizing h₁ h₂ localMem remD remK with
  | pure out => dsimp only [treeEst]; ring
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      cases remD with
      | zero => simp [treeEst]
      | succ remD' => exact ih PUnit.unit h₁ h₂ (Function.update localMem c (some v)) remD' remK
    | read c =>
      cases remD with
      | zero => simp [treeEst]
      | succ remD' =>
        unfold treeEst
        dsimp only
        cases hloc : localMem c with
        | some v => exact ih v h₁ h₂ localMem remD' remK
        | none =>
          cases hcac : cacheMap c with
          | some v => exact ih v h₁ h₂ (Function.update localMem c (some v)) remD' remK
          | none =>
            cases hsamp : sampMap c with
            | none =>
              exact ih (preMem c) h₁ h₂ (Function.update localMem c (some (preMem c))) remD' remK
            | some v =>
              have hleft := ih (preMem c) (fun y => h₁ (y + 1)) (fun y => h₂ (y + 1))
                (Function.update localMem c (some (preMem c))) remD' remK
              cases remK with
              | zero => simpa using hleft
              | succ remK' =>
                dsimp only
                have hright := ih v h₁ h₂ (Function.update localMem c (some v)) remD' remK'
                rw [hleft, hright]; ring

/-- If `localMem c` is already `some _`, then `treeEst` does not depend on `sampMap c`. -/
private theorem treeEst_congr_sampMap {cells w : ℕ} (preMem : Mem cells w)
    (cacheMap samp₁ samp₂ : Fin cells → Option (Fin (2 ^ w))) (p : ℝ)
    (tr : ProbeTree cells w Bool) (h : ℕ → ℝ)
    (localMem : Fin cells → Option (Fin (2 ^ w))) (remD remK : ℕ)
    (hagree : ∀ c, localMem c = none → samp₁ c = samp₂ c) :
    treeEst preMem cacheMap samp₁ p tr h localMem remD remK =
      treeEst preMem cacheMap samp₂ p tr h localMem remD remK := by
  induction tr generalizing h localMem remD remK with
  | pure out => rfl
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      cases remD with
      | zero => rfl
      | succ remD' =>
        refine ih PUnit.unit h (Function.update localMem c (some v)) remD' remK fun c' hc' => ?_
        have hne : c' ≠ c := by intro heq; subst heq; simp at hc'
        rw [Function.update_of_ne hne] at hc'
        exact hagree c' hc'
    | read c =>
      cases remD with
      | zero => rfl
      | succ remD' =>
        unfold treeEst
        dsimp only
        cases hloc : localMem c with
        | some v => exact ih v h localMem remD' remK hagree
        | none =>
          cases hcac : cacheMap c with
          | some v =>
            refine ih v h (Function.update localMem c (some v)) remD' remK fun c' hc' => ?_
            have hne : c' ≠ c := by intro heq; subst heq; simp at hc'
            rw [Function.update_of_ne hne] at hc'
            exact hagree c' hc'
          | none =>
            rw [hagree c hloc]
            cases hsamp : samp₂ c with
            | none =>
              refine ih (preMem c) h (Function.update localMem c (some (preMem c))) remD' remK
                fun c' hc' => ?_
              have hne : c' ≠ c := by intro heq; subst heq; simp at hc'
              rw [Function.update_of_ne hne] at hc'
              exact hagree c' hc'
            | some v =>
              dsimp only
              have hupd : ∀ w' : Fin (2 ^ w), ∀ c',
                  Function.update localMem c (some w') c' = none → samp₁ c' = samp₂ c' := by
                intro w' c' hc'
                have hne : c' ≠ c := by intro heq; subst heq; simp at hc'
                rw [Function.update_of_ne hne] at hc'
                exact hagree c' hc'
              rw [ih (preMem c) (fun y => h (y + 1)) (Function.update localMem c (some (preMem c)))
                remD' remK (hupd _)]
              cases remK with
              | zero => rfl
              | succ remK' =>
                dsimp only
                rw [ih v h (Function.update localMem c (some v)) remD' remK' (hupd _)]

/-- Deterministic expectation of `treeEst` over `R ~ Ber(p)^cells` for a fixed `finalMem` and
`diffSet`. -/
private def detEst {cells w : ℕ} (preMem finalMem : Mem cells w)
    (cacheSet diffSet : Finset (Fin cells)) (p : ℝ) :
    ProbeTree cells w Bool → (ℕ → ℝ) → (Fin cells → Option (Fin (2 ^ w))) → ℕ → ℕ → ℝ
  | .pure b, h, _, _, _ => boolSign b * h 0
  | .liftBind (.write c v) cont, h, localMem, remD, remK =>
      match remD with
      | 0 => 0
      | remD' + 1 => detEst preMem finalMem cacheSet diffSet p (cont PUnit.unit) h
          (Function.update localMem c (some v)) remD' remK
  | .liftBind (.read c) cont, h, localMem, remD, remK =>
      match remD with
      | 0 => 0
      | remD' + 1 =>
        match localMem c with
        | some v => detEst preMem finalMem cacheSet diffSet p (cont v) h localMem remD' remK
        | none =>
          if c ∈ cacheSet then
            detEst preMem finalMem cacheSet diffSet p (cont (finalMem c)) h
              (Function.update localMem c (some (finalMem c))) remD' remK
          else if c ∈ diffSet then
            detEst preMem finalMem cacheSet diffSet p (cont (preMem c)) (stepPre p h)
              (Function.update localMem c (some (preMem c))) remD' remK +
            match remK with
            | 0 => 0
            | remK' + 1 =>
                detEst preMem finalMem cacheSet diffSet p (cont (finalMem c)) h
                  (Function.update localMem c (some (finalMem c))) remD' remK'
          else
            detEst preMem finalMem cacheSet diffSet p (cont (preMem c)) h
              (Function.update localMem c (some (preMem c))) remD' remK

/-- **Exact expectation identity**: averaging `treeEst` over `R ~ Ber(p)^cells` equals `detEst`. -/
private theorem expect_treeEst_eq_detEst {cells w : ℕ} (preMem finalMem : Mem cells w)
    (cacheSet diffSet : Finset (Fin cells))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (tr : ProbeTree cells w Bool) (h : ℕ → ℝ)
    (localMem : Fin cells → Option (Fin (2 ^ w))) (remD remK : ℕ) :
    let cacheMap : Fin cells → Option (Fin (2 ^ w)) :=
      fun c => if c ∈ cacheSet then some (finalMem c) else none
    let sampMap (R : Fin cells → Bool) : Fin cells → Option (Fin (2 ^ w)) :=
      fun c => if c ∈ diffSet ∧ R c = true then some (finalMem c) else none
    ∑ R : Fin cells → Bool,
        (iidBernoulli cells p hp0.le hp1 R).toReal *
          treeEst preMem cacheMap (sampMap R) p tr h localMem remD remK =
      detEst preMem finalMem cacheSet diffSet p tr h localMem remD remK := by
  intro cacheMap sampMap
  induction tr generalizing h localMem remD remK with
  | pure out =>
    dsimp only [treeEst, detEst]
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      cases remD with
      | zero => simp [treeEst, detEst]
      | succ remD' => exact ih PUnit.unit h (Function.update localMem c (some v)) remD' remK
    | read c =>
      cases remD with
      | zero => simp [treeEst, detEst]
      | succ remD' =>
        unfold treeEst detEst
        cases hloc : localMem c with
        | some v => exact ih v h localMem remD' remK
        | none =>
          by_cases hcac : c ∈ cacheSet
          · have hcm : cacheMap c = some (finalMem c) := by simp [cacheMap, hcac]
            simp only [hcm, hcac, ↓reduceIte]
            exact ih (finalMem c) h (Function.update localMem c (some (finalMem c))) remD' remK
          · have hcm : cacheMap c = none := by simp [cacheMap, hcac]
            simp only [hcm, hcac, ↓reduceIte]
            by_cases hdiff : c ∈ diffSet
            · simp only [hdiff, ↓reduceIte]
              let g₀ : (Fin cells → Bool) → ℝ := fun R =>
                treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) h
                  (Function.update localMem c (some (preMem c))) remD' remK
              let g₁ : (Fin cells → Bool) → ℝ := fun R =>
                treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) (fun y => h (y + 1))
                  (Function.update localMem c (some (preMem c))) remD' remK +
                match remK with
                | 0 => 0
                | remK' + 1 =>
                    p⁻¹ * treeEst preMem cacheMap (sampMap R) p (cont (finalMem c)) h
                      (Function.update localMem c (some (finalMem c))) remD' remK'
              have hbody (R : Fin cells → Bool) :
                  (match sampMap R c with
                    | none => treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) h
                        (Function.update localMem c (some (preMem c))) remD' remK
                    | some v =>
                        treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) (fun y => h (y + 1))
                          (Function.update localMem c (some (preMem c))) remD' remK +
                        match remK with
                        | 0 => 0
                        | remK' + 1 => p⁻¹ * treeEst preMem cacheMap (sampMap R) p (cont v) h
                            (Function.update localMem c (some v)) remD' remK') =
                  if R c then g₁ R else g₀ R := by
                by_cases hR : R c = true
                · have hs : sampMap R c = some (finalMem c) := by simp [sampMap, hdiff, hR]
                  simp [hs, hR, g₁]
                · have hs : sampMap R c = none := by simp [sampMap, hdiff, hR]
                  simp [hs, hR, g₀]
              simp_rw [hbody]
              have hagree_upd (R : Fin cells → Bool) (b : Bool) (w' : Fin (2 ^ w)) :
                  ∀ c', Function.update localMem c (some w') c' = none →
                    sampMap (Function.update R c b) c' = sampMap R c' := by
                intro c' hc'
                have hne : c' ≠ c := by intro heq; subst heq; simp at hc'
                simp [sampMap, hne]
              have hg₀ : ∀ R b, g₀ (Function.update R c b) = g₀ R := fun R b =>
                treeEst_congr_sampMap preMem cacheMap _ _ p _ _ _ _ _ (hagree_upd R b _)
              have hg₁ : ∀ R b, g₁ (Function.update R c b) = g₁ R := fun R b => by
                dsimp only [g₁]
                rw [treeEst_congr_sampMap preMem cacheMap _ _ p _ _ _ _ _ (hagree_upd R b _)]
                cases remK with
                | zero => rfl
                | succ remK' =>
                  dsimp only
                  rw [treeEst_congr_sampMap preMem cacheMap _ _ p _ _ _ _ _ (hagree_upd R b _)]
              rw [expect_iidBernoulli_split p hp0.le hp1 c g₀ g₁ hg₀ hg₁]
              have hpre_comb :
                  p * (∑ R, (iidBernoulli cells p hp0.le hp1 R).toReal *
                    treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) (fun y => h (y + 1))
                      (Function.update localMem c (some (preMem c))) remD' remK) +
                  (1 - p) * (∑ R, (iidBernoulli cells p hp0.le hp1 R).toReal *
                    treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) h
                      (Function.update localMem c (some (preMem c))) remD' remK) =
                  detEst preMem finalMem cacheSet diffSet p (cont (preMem c)) (stepPre p h)
                    (Function.update localMem c (some (preMem c))) remD' remK := by
                rw [← ih (preMem c) (stepPre p h)
                  (Function.update localMem c (some (preMem c))) remD' remK,
                  Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun R _ => ?_
                have hlin := treeEst_linear preMem cacheMap (sampMap R) p (1 - p) p h
                  (fun y => h (y + 1)) (cont (preMem c))
                  (Function.update localMem c (some (preMem c))) remD' remK
                change _ = (iidBernoulli cells p hp0.le hp1 R).toReal *
                  treeEst preMem cacheMap (sampMap R) p (cont (preMem c))
                    (fun y => (1 - p) * h y + p * h (y + 1))
                    (Function.update localMem c (some (preMem c))) remD' remK
                rw [hlin]; ring
              cases remK with
              | zero =>
                simp only [g₁, g₀, add_zero]
                simpa using hpre_comb
              | succ remK' =>
                have hsplit1 :
                    ∑ R, (iidBernoulli cells p hp0.le hp1 R).toReal * g₁ R =
                      (∑ R, (iidBernoulli cells p hp0.le hp1 R).toReal *
                        treeEst preMem cacheMap (sampMap R) p (cont (preMem c)) (fun y => h (y + 1))
                          (Function.update localMem c (some (preMem c))) remD' (remK' + 1)) +
                      p⁻¹ * (∑ R, (iidBernoulli cells p hp0.le hp1 R).toReal *
                        treeEst preMem cacheMap (sampMap R) p (cont (finalMem c)) h
                          (Function.update localMem c (some (finalMem c))) remD' remK') := by
                  dsimp only [g₁]
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun R _ => by ring
                rw [hsplit1, mul_add, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul,
                  ih (finalMem c) h (Function.update localMem c (some (finalMem c))) remD' remK']
                linarith
            · have hs (R : Fin cells → Bool) : sampMap R c = none := by simp [sampMap, hdiff]
              simp only [hdiff, ↓reduceIte, hs]
              exact ih (preMem c) h (Function.update localMem c (some (preMem c))) remD' remK

/-- Error bound on `detEst` for every wrong branch `r ≥ 1`:
`|detEst ((stepPre p)^[r] (polyWeight P p))| ≤ exp(-k) * (1 - p)^r * (1 / p)^remK`. -/
private theorem abs_detEst_wrong_le {cells w : ℕ} (preMem finalMem : Mem cells w)
    (cacheSet diffSet : Finset (Fin cells)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {P : Polynomial ℝ} {D_lim k : ℕ}
    (hP_bd : ∀ t ∈ Finset.Icc 1 D_lim, |P.eval (t : ℝ)| ≤ Real.exp (-(k : ℝ)))
    (tr : ProbeTree cells w Bool) (localMem : Fin cells → Option (Fin (2 ^ w)))
    (r remD remK : ℕ) (hr1 : 1 ≤ r) (hrD : r + remD ≤ D_lim) :
    |detEst preMem finalMem cacheSet diffSet p tr ((stepPre p)^[r] (polyWeight P p))
        localMem remD remK| ≤
      Real.exp (-(k : ℝ)) * (1 - p) ^ r * (p⁻¹) ^ remK := by
  induction tr generalizing localMem r remD remK with
  | pure out =>
    dsimp only [detEst]
    rw [stepPre_iterate_polyWeight_zero P hp0.ne' r, abs_mul, abs_boolSign, one_mul, abs_mul,
      abs_pow, abs_of_nonneg (show 0 ≤ 1 - p by linarith)]
    have h1 : |P.eval (r : ℝ)| ≤ Real.exp (-(k : ℝ)) :=
      hP_bd r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    have hpinv : (1 : ℝ) ≤ (p⁻¹) ^ remK := one_le_pow₀ ((one_le_inv₀ hp0).mpr hp1.le)
    calc (1 - p) ^ r * |P.eval (r : ℝ)|
        ≤ (1 - p) ^ r * Real.exp (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
      _ = Real.exp (-(k : ℝ)) * (1 - p) ^ r * 1 := by ring
      _ ≤ Real.exp (-(k : ℝ)) * (1 - p) ^ r * (p⁻¹) ^ remK :=
          mul_le_mul_of_nonneg_left hpinv (by positivity)
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      cases remD with
      | zero => simp only [detEst, abs_zero]; positivity
      | succ remD' =>
        exact ih PUnit.unit (Function.update localMem c (some v)) r remD' remK hr1 (by omega)
    | read c =>
      cases remD with
      | zero => simp only [detEst, abs_zero]; positivity
      | succ remD' =>
        unfold detEst
        dsimp only
        cases hloc : localMem c with
        | some v => exact ih v localMem r remD' remK hr1 (by omega)
        | none =>
          dsimp only
          split_ifs with hcac hdiff
          · exact ih (finalMem c) (Function.update localMem c (some (finalMem c))) r remD' remK
              hr1 (by omega)
          · have hleft := ih (preMem c) (Function.update localMem c (some (preMem c)))
              (r + 1) remD' remK (by omega) (by omega)
            rw [Function.iterate_succ_apply'] at hleft
            cases remK with
            | zero =>
              dsimp only
              rw [add_zero]
              calc _ ≤ Real.exp (-(k : ℝ)) * (1 - p) ^ (r + 1) * (p⁻¹) ^ 0 := hleft
                _ ≤ Real.exp (-(k : ℝ)) * (1 - p) ^ r * (p⁻¹) ^ 0 := by
                    simp only [pow_zero, mul_one, pow_succ]
                    have h1p : (1 - p) ^ r * (1 - p) ≤ (1 - p) ^ r * 1 :=
                      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
                    nlinarith [Real.exp_pos (-(k : ℝ))]
            | succ remK' =>
              have hright := ih (finalMem c) (Function.update localMem c (some (finalMem c)))
                r remD' remK' hr1 (by omega)
              calc |detEst preMem finalMem cacheSet diffSet p (cont (preMem c))
                      (stepPre p ((stepPre p)^[r] (polyWeight P p)))
                      (Function.update localMem c (some (preMem c))) remD' (remK' + 1) +
                    detEst preMem finalMem cacheSet diffSet p (cont (finalMem c))
                      ((stepPre p)^[r] (polyWeight P p))
                      (Function.update localMem c (some (finalMem c))) remD' remK'|
                  ≤ _ + _ := abs_add_le _ _
                _ ≤ Real.exp (-(k : ℝ)) * (1 - p) ^ (r + 1) * (p⁻¹) ^ (remK' + 1) +
                    Real.exp (-(k : ℝ)) * (1 - p) ^ r * (p⁻¹) ^ remK' := add_le_add hleft hright
                _ = Real.exp (-(k : ℝ)) * (1 - p) ^ r * (p⁻¹) ^ (remK' + 1) := by
                    rw [pow_succ (1 - p) r, pow_succ (p⁻¹) remK']
                    field_simp; ring
          · exact ih (preMem c) (Function.update localMem c (some (preMem c))) r remD' remK
              hr1 (by omega)

/-- Number of distinct `diffSet` cells read (while absent from `localMem`) along the true path. -/
private def diffReadSet {cells w : ℕ} (cacheSet diffSet : Finset (Fin cells)) :
    ProbeTree cells w Bool → Mem cells w → (Fin cells → Option (Fin (2 ^ w))) → Finset (Fin cells)
  | .pure _, _, _ => ∅
  | .liftBind (.write c v) cont, curMem, localMem =>
      diffReadSet cacheSet diffSet (cont PUnit.unit) (Function.update curMem c v)
        (Function.update localMem c (some v))
  | .liftBind (.read c) cont, curMem, localMem =>
      match localMem c with
      | some _ => diffReadSet cacheSet diffSet (cont (curMem c)) curMem localMem
      | none =>
          let rest := diffReadSet cacheSet diffSet (cont (curMem c)) curMem
            (Function.update localMem c (some (curMem c)))
          if c ∉ cacheSet ∧ c ∈ diffSet then insert c rest else rest

private theorem diffReadSet_notMem_of_isSome {cells w : ℕ} (cacheSet diffSet : Finset (Fin cells))
    (tr : ProbeTree cells w Bool) (curMem : Mem cells w)
    (localMem : Fin cells → Option (Fin (2 ^ w))) {c : Fin cells} (hc : (localMem c).isSome) :
    c ∉ diffReadSet cacheSet diffSet tr curMem localMem := by
  induction tr generalizing curMem localMem with
  | pure _ => simp [diffReadSet]
  | liftBind q cont ih =>
    cases q with
    | write c' v =>
      refine ih PUnit.unit (Function.update curMem c' v) (Function.update localMem c' (some v)) ?_
      by_cases h : c = c' <;> simp [h, hc]
    | read c' =>
      dsimp only [diffReadSet]
      cases hloc : localMem c' with
      | some _ => exact ih (curMem c') curMem localMem hc
      | none =>
        have hne : c ≠ c' := by intro heq; subst heq; simp [hloc] at hc
        have hsub := ih (curMem c') curMem (Function.update localMem c' (some (curMem c')))
          (by simp [hne, hc])
        split_ifs
        · intro hm
          rcases Finset.mem_insert.mp hm with rfl | hrest
          · exact hne rfl
          · exact hsub hrest
        · exact hsub

private theorem diffReadSet_subset_probedCells_inter {cells w : ℕ}
    (cacheSet diffSet : Finset (Fin cells)) (tr : ProbeTree cells w Bool)
    (curMem : Mem cells w) (localMem : Fin cells → Option (Fin (2 ^ w))) :
    diffReadSet cacheSet diffSet tr curMem localMem ⊆ tr.probedCells curMem ∩ diffSet := by
  induction tr generalizing curMem localMem with
  | pure _ => simp [diffReadSet]
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      have h := ih PUnit.unit (Function.update curMem c v) (Function.update localMem c (some v))
      intro x hx
      obtain ⟨hp, hd⟩ := Finset.mem_inter.mp (h hx)
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp, hd⟩
    | read c =>
      dsimp only [diffReadSet]
      cases hloc : localMem c with
      | some _ =>
        have h := ih (curMem c) curMem localMem
        intro x hx
        obtain ⟨hp, hd⟩ := Finset.mem_inter.mp (h hx)
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp, hd⟩
      | none =>
        have h := ih (curMem c) curMem (Function.update localMem c (some (curMem c)))
        split_ifs with hc
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hrest
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hc.2⟩
          · obtain ⟨hp, hd⟩ := Finset.mem_inter.mp (h hrest)
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp, hd⟩
        · intro x hx
          obtain ⟨hp, hd⟩ := Finset.mem_inter.mp (h hx)
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp, hd⟩

/-- Approximation accuracy of `detEst` at `r = 0` for every path (good or truncated):
on good paths (`probes ≤ remD` and `|diffReadSet| ≤ remK`), `detEst` approximates `boolSign (eval)`;
on truncated paths, `detEst` approximates `0`, in both cases up to `exp(-k) * (p⁻¹)^(remK + 1)`. -/
private theorem abs_detEst_zero_sub_goodEval_le {cells w : ℕ} (preMem finalMem : Mem cells w)
    (cacheSet diffSet : Finset (Fin cells))
    (hagree_out : ∀ c, c ∉ cacheSet → c ∉ diffSet → finalMem c = preMem c)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {P : Polynomial ℝ} {D_lim k : ℕ}
    (hP0 : P.eval 0 = 1)
    (hP_bd : ∀ t ∈ Finset.Icc 1 D_lim, |P.eval (t : ℝ)| ≤ Real.exp (-(k : ℝ)))
    (tr : ProbeTree cells w Bool) (curMem : Mem cells w)
    (localMem : Fin cells → Option (Fin (2 ^ w)))
    (hmem : ∀ c, match localMem c with | some v => curMem c = v | none => curMem c = finalMem c)
    (remD remK : ℕ) (hremD : remD ≤ D_lim) :
    |detEst preMem finalMem cacheSet diffSet p tr (polyWeight P p) localMem remD remK -
        if tr.probes curMem ≤ remD ∧
            (diffReadSet cacheSet diffSet tr curMem localMem).card ≤ remK
        then boolSign (tr.eval curMem) else 0| ≤
      Real.exp (-(k : ℝ)) * (p⁻¹) ^ (remK + 1) := by
  suffices hsharp :
      |detEst preMem finalMem cacheSet diffSet p tr (polyWeight P p) localMem remD remK -
          if tr.probes curMem ≤ remD ∧
              (diffReadSet cacheSet diffSet tr curMem localMem).card ≤ remK
          then boolSign (tr.eval curMem) else 0| ≤
        Real.exp (-(k : ℝ)) * (1 - p) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j by
    refine hsharp.trans ?_
    have hgeom : (1 - p) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j ≤ (p⁻¹) ^ (remK + 1) := by
      have h1 : (p⁻¹ - 1) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j = (p⁻¹) ^ (remK + 1) - 1 := by
        have := geom_sum_mul (p⁻¹) (remK + 1); linarith
      have hle : 1 - p ≤ p⁻¹ - 1 := by
        have hsq : 0 ≤ (1 - p) ^ 2 := sq_nonneg (1 - p)
        have hdiv := (le_div_iff₀ hp0).mpr (by nlinarith : (2 - p) * p ≤ 1)
        rw [one_div] at hdiv; linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc (1 - p) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j
          ≤ (p⁻¹ - 1) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j :=
            mul_le_mul_of_nonneg_right hle hsum_nn
        _ = (p⁻¹) ^ (remK + 1) - 1 := h1
        _ ≤ (p⁻¹) ^ (remK + 1) := by linarith
    calc Real.exp (-(k : ℝ)) * (1 - p) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j
        = Real.exp (-(k : ℝ)) * ((1 - p) * ∑ j ∈ Finset.range (remK + 1), (p⁻¹) ^ j) := by ring
      _ ≤ Real.exp (-(k : ℝ)) * (p⁻¹) ^ (remK + 1) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
  induction tr generalizing curMem localMem remD remK with
  | pure out =>
    have hpw0 : polyWeight P p 0 = 1 := by
      have h0 := stepPre_iterate_polyWeight_zero P hp0.ne' 0
      simpa [hP0] using h0
    simp only [detEst, hpw0, mul_one, ProbeTree.probes, diffReadSet, Finset.card_empty,
      Nat.zero_le, and_self, ↓reduceIte, ProbeTree.eval, ProbeTree.run, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (Finset.sum_nonneg fun _ _ => by positivity)
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      cases remD with
      | zero =>
        have hnot : ¬ (ProbeTree.probes (.liftBind (.write c v) cont) curMem ≤ 0 ∧
            (diffReadSet cacheSet diffSet (.liftBind (.write c v) cont) curMem localMem).card ≤
              remK) := by
          simp only [ProbeTree.probes]; omega
        rw [ite_eq_right hnot]
        simp only [detEst, sub_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (Finset.sum_nonneg fun _ _ => by positivity)
      | succ remD' =>
        have hmem' : ∀ c', match Function.update localMem c (some v) c' with
            | some w' => Function.update curMem c v c' = w'
            | none => Function.update curMem c v c' = finalMem c' := by
          intro c'
          by_cases h : c' = c
          · subst h; simp
          · simp only [Function.update_of_ne h]; exact hmem c'
        have hih := ih PUnit.unit (Function.update curMem c v)
          (Function.update localMem c (some v)) hmem' remD' remK (by omega)
        have hcond :
            (ProbeTree.probes (.liftBind (.write c v) cont) curMem ≤ remD' + 1 ∧
              (diffReadSet cacheSet diffSet (.liftBind (.write c v) cont) curMem localMem).card ≤
                remK) ↔
            (ProbeTree.probes (cont PUnit.unit) (Function.update curMem c v) ≤ remD' ∧
              (diffReadSet cacheSet diffSet (cont PUnit.unit) (Function.update curMem c v)
                (Function.update localMem c (some v))).card ≤ remK) := by
          simp only [ProbeTree.probes, diffReadSet]; omega
        rw [if_congr hcond rfl rfl]
        simpa only [detEst, ProbeTree.eval, ProbeTree.run] using hih
    | read c =>
      cases remD with
      | zero =>
        have hnot : ¬ (ProbeTree.probes (.liftBind (.read c) cont) curMem ≤ 0 ∧
            (diffReadSet cacheSet diffSet (.liftBind (.read c) cont) curMem localMem).card ≤
              remK) := by
          simp only [ProbeTree.probes]; omega
        rw [ite_eq_right hnot]
        simp only [detEst, sub_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (Finset.sum_nonneg fun _ _ => by positivity)
      | succ remD' =>
        have hmem_c := hmem c
        cases hloc : localMem c with
        | some v =>
          rw [hloc] at hmem_c
          have hih := ih v curMem localMem hmem remD' remK (by omega)
          have hcond :
              (1 + ProbeTree.probes (cont v) curMem ≤ remD' + 1 ∧
                (diffReadSet cacheSet diffSet (cont v) curMem localMem).card ≤ remK) ↔
              (ProbeTree.probes (cont v) curMem ≤ remD' ∧
                (diffReadSet cacheSet diffSet (cont v) curMem localMem).card ≤ remK) := by omega
          unfold detEst
          simp only [hloc, ProbeTree.probes, diffReadSet, ProbeTree.eval, ProbeTree.run, hmem_c]
          rw [if_congr hcond rfl rfl]
          exact hih
        | none =>
          rw [hloc] at hmem_c
          have hmem' : ∀ c', match Function.update localMem c (some (finalMem c)) c' with
              | some w' => curMem c' = w'
              | none => curMem c' = finalMem c' := by
            intro c'
            by_cases h : c' = c
            · subst h; simp [hmem_c]
            · simp only [Function.update_of_ne h]; exact hmem c'
          by_cases hcac : c ∈ cacheSet
          · have hih := ih (finalMem c) curMem (Function.update localMem c (some (finalMem c)))
              hmem' remD' remK (by omega)
            have hcond :
                (1 + ProbeTree.probes (cont (finalMem c)) curMem ≤ remD' + 1 ∧
                  (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                    (Function.update localMem c (some (finalMem c)))).card ≤ remK) ↔
                (ProbeTree.probes (cont (finalMem c)) curMem ≤ remD' ∧
                  (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                    (Function.update localMem c (some (finalMem c)))).card ≤ remK) := by omega
            unfold detEst
            simp only [hloc, hcac, ↓reduceIte, not_true_eq_false, false_and,
              ProbeTree.probes, diffReadSet, ProbeTree.eval, ProbeTree.run, hmem_c]
            rw [if_congr hcond rfl rfl]
            exact hih
          · by_cases hdiff : c ∈ diffSet
            · have hnotmem : c ∉ diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                  (Function.update localMem c (some (finalMem c))) :=
                diffReadSet_notMem_of_isSome cacheSet diffSet _ _ _ (by simp)
              have hcard_ins :
                  (insert c (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                    (Function.update localMem c (some (finalMem c))))).card =
                  (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                    (Function.update localMem c (some (finalMem c)))).card + 1 :=
                Finset.card_insert_of_notMem hnotmem
              have hleft := abs_detEst_wrong_le preMem finalMem cacheSet diffSet hp0 hp1 hP_bd
                (cont (preMem c)) (Function.update localMem c (some (preMem c))) 1 remD' remK
                le_rfl (by omega)
              simp only [Function.iterate_one, pow_one] at hleft
              cases remK with
              | zero =>
                have hnot : ¬ (1 + ProbeTree.probes (cont (finalMem c)) curMem ≤ remD' + 1 ∧
                    (insert c (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                      (Function.update localMem c (some (finalMem c))))).card ≤ 0) := by
                  rw [hcard_ins]; omega
                unfold detEst
                simp only [hloc, hcac, hdiff, ↓reduceIte, not_false_eq_true, and_self,
                  add_zero, ProbeTree.probes, diffReadSet, hmem_c, ite_eq_right hnot, sub_zero]
                simpa using hleft
              | succ remK' =>
                have hih := ih (finalMem c) curMem
                  (Function.update localMem c (some (finalMem c))) hmem' remD' remK' (by omega)
                have hcond :
                    (1 + ProbeTree.probes (cont (finalMem c)) curMem ≤ remD' + 1 ∧
                      (insert c (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                        (Function.update localMem c (some (finalMem c))))).card ≤ remK' + 1) ↔
                    (ProbeTree.probes (cont (finalMem c)) curMem ≤ remD' ∧
                      (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                        (Function.update localMem c (some (finalMem c)))).card ≤ remK') := by
                  rw [hcard_ins]; omega
                unfold detEst
                simp only [hloc, hcac, hdiff, ↓reduceIte, not_false_eq_true, and_self,
                  ProbeTree.probes, diffReadSet, ProbeTree.eval, ProbeTree.run, hmem_c]
                rw [if_congr hcond rfl rfl]
                set A := detEst preMem finalMem cacheSet diffSet p (cont (preMem c))
                  (stepPre p (polyWeight P p))
                  (Function.update localMem c (some (preMem c))) remD' (remK' + 1)
                set B := detEst preMem finalMem cacheSet diffSet p (cont (finalMem c))
                  (polyWeight P p) (Function.update localMem c (some (finalMem c))) remD' remK'
                set Tgt := if ProbeTree.probes (cont (finalMem c)) curMem ≤ remD' ∧
                    (diffReadSet cacheSet diffSet (cont (finalMem c)) curMem
                      (Function.update localMem c (some (finalMem c)))).card ≤ remK'
                  then boolSign (ProbeTree.eval (cont (finalMem c)) curMem) else 0
                have hsub : A + B - Tgt = A + (B - Tgt) := by ring
                change |A + B - Tgt| ≤ _
                rw [hsub]
                calc |A + (B - Tgt)| ≤ |A| + |B - Tgt| := abs_add_le _ _
                  _ ≤ Real.exp (-(k : ℝ)) * (1 - p) * (p⁻¹) ^ (remK' + 1) +
                      Real.exp (-(k : ℝ)) * (1 - p) *
                        ∑ j ∈ Finset.range (remK' + 1), (p⁻¹) ^ j := add_le_add hleft hih
                  _ = Real.exp (-(k : ℝ)) * (1 - p) *
                        ∑ j ∈ Finset.range (remK' + 1 + 1), (p⁻¹) ^ j := by
                      conv_rhs => rw [Finset.sum_range_succ]
                      ring
            · have hfp : finalMem c = preMem c := hagree_out c hcac hdiff
              have hih := ih (preMem c) curMem (Function.update localMem c (some (preMem c)))
                (hfp ▸ hmem') remD' remK (by omega)
              have hcond :
                  (1 + ProbeTree.probes (cont (preMem c)) curMem ≤ remD' + 1 ∧
                    (diffReadSet cacheSet diffSet (cont (preMem c)) curMem
                      (Function.update localMem c (some (preMem c)))).card ≤ remK) ↔
                  (ProbeTree.probes (cont (preMem c)) curMem ≤ remD' ∧
                    (diffReadSet cacheSet diffSet (cont (preMem c)) curMem
                      (Function.update localMem c (some (preMem c)))).card ≤ remK) := by omega
              unfold detEst
              simp only [hloc, hcac, hdiff, ↓reduceIte, not_false_eq_true, and_false,
                ProbeTree.probes, diffReadSet, ProbeTree.eval, ProbeTree.run, hmem_c, hfp]
              rw [if_congr hcond rfl rfl]
              exact hih

/-- **Pointwise bound on `|treeEst|`**: for EVERY `(q, R, msg)`,
`|treeEst (polyWeight P p) tr ...| ≤ (4 / p)^deg(P) * (2 / p)^K_lim`. -/
private theorem abs_treeEst_polyWeight_le {cells w : ℕ} (preMem : Mem cells w)
    (cacheMap sampMap : Fin cells → Option (Fin (2 ^ w)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Polynomial ℝ}
    (hnewt : ∀ y ≤ P.natDegree, |newtonCoeff P y| ≤ (2 : ℝ) ^ y)
    (tr : ProbeTree cells w Bool) (localMem : Fin cells → Option (Fin (2 ^ w)))
    (y remD remK : ℕ) :
    |treeEst preMem cacheMap sampMap p tr (fun u => polyWeight P p (y + u)) localMem remD remK| ≤
      if y ≤ P.natDegree then
        (2 / p) ^ P.natDegree * (2 / p) ^ remK * (2 : ℝ) ^ (P.natDegree - y)
      else 0 := by
  induction tr generalizing localMem y remD remK with
  | pure out =>
    dsimp only [treeEst]
    rw [add_zero, abs_mul, abs_boolSign, one_mul, polyWeight_apply]
    split_ifs with hy
    · rw [abs_mul, abs_pow, abs_of_nonneg (div_nonneg (by linarith) hp0.le)]
      have h1 : |newtonCoeff P y| ≤ (2 : ℝ) ^ y := hnewt y hy
      have h2 : ((1 - p) / p) ^ y ≤ (1 / p) ^ y :=
        pow_le_pow_left₀ (div_nonneg (by linarith) hp0.le)
          (div_le_div_of_nonneg_right (by linarith) hp0.le) y
      have h2p_ge1 : (1 : ℝ) ≤ 2 / p := by rw [one_le_div hp0]; linarith
      calc |newtonCoeff P y| * ((1 - p) / p) ^ y
          ≤ (2 : ℝ) ^ y * (1 / p) ^ y := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 / p) ^ y := by rw [← mul_pow]; congr 1; ring
        _ ≤ (2 / p) ^ P.natDegree := pow_le_pow_right₀ h2p_ge1 hy
        _ = (2 / p) ^ P.natDegree * 1 * 1 := by ring
        _ ≤ (2 / p) ^ P.natDegree * (2 / p) ^ remK * (2 : ℝ) ^ (P.natDegree - y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ h2p_ge1) (by positivity))
              (one_le_pow₀ (by norm_num)) (by norm_num) (by positivity)
    · simp
  | liftBind q cont ih =>
    cases q with
    | write c v =>
      cases remD with
      | zero => simp only [treeEst, abs_zero]; split_ifs <;> positivity
      | succ remD' =>
        exact ih PUnit.unit (Function.update localMem c (some v)) y remD' remK
    | read c =>
      cases remD with
      | zero => simp only [treeEst, abs_zero]; split_ifs <;> positivity
      | succ remD' =>
        unfold treeEst
        dsimp only
        cases hloc : localMem c with
        | some v => exact ih v localMem y remD' remK
        | none =>
          dsimp only
          cases hcac : cacheMap c with
          | some v => exact ih v (Function.update localMem c (some v)) y remD' remK
          | none =>
            dsimp only
            cases hsamp : sampMap c with
            | none =>
              exact ih (preMem c) (Function.update localMem c (some (preMem c))) y remD' remK
            | some v =>
              dsimp only
              have hshift : (fun u => polyWeight P p (y + (u + 1))) =
                  fun u => polyWeight P p ((y + 1) + u) := by
                funext u; congr 1; omega
              have hleft := ih (preMem c) (Function.update localMem c (some (preMem c)))
                (y + 1) remD' remK
              rw [← hshift] at hleft
              by_cases hy : y ≤ P.natDegree
              · rw [ite_eq_left hy]
                have hleft_le :
                    |treeEst preMem cacheMap sampMap p (cont (preMem c))
                      (fun u => polyWeight P p (y + (u + 1)))
                      (Function.update localMem c (some (preMem c))) remD' remK| ≤
                    (1 / 2 : ℝ) *
                      ((2 / p) ^ P.natDegree * (2 / p) ^ remK * (2 : ℝ) ^ (P.natDegree - y)) := by
                  by_cases hy1 : y + 1 ≤ P.natDegree
                  · rw [ite_eq_left hy1] at hleft
                    refine hleft.trans_eq ?_
                    have hsub : P.natDegree - y = (P.natDegree - (y + 1)) + 1 := by omega
                    rw [hsub, pow_succ]; ring
                  · rw [ite_eq_right hy1] at hleft
                    exact hleft.trans (by positivity)
                cases remK with
                | zero =>
                  dsimp only
                  rw [add_zero]
                  exact hleft_le.trans (by
                    have hnn : 0 ≤ (2 / p) ^ P.natDegree * (2 / p) ^ 0 *
                        (2 : ℝ) ^ (P.natDegree - y) := by positivity
                    linarith)
                | succ remK' =>
                  dsimp only
                  have hright := ih v (Function.update localMem c (some v)) y remD' remK'
                  rw [ite_eq_left hy] at hright
                  have hright_le :
                      |p⁻¹ * treeEst preMem cacheMap sampMap p (cont v)
                        (fun u => polyWeight P p (y + u))
                        (Function.update localMem c (some v)) remD' remK'| ≤
                      (1 / 2 : ℝ) *
                        ((2 / p) ^ P.natDegree * (2 / p) ^ (remK' + 1) *
                          (2 : ℝ) ^ (P.natDegree - y)) := by
                    rw [abs_mul, abs_of_pos (inv_pos.mpr hp0)]
                    calc p⁻¹ * _ ≤ p⁻¹ * ((2 / p) ^ P.natDegree * (2 / p) ^ remK' *
                            (2 : ℝ) ^ (P.natDegree - y)) :=
                          mul_le_mul_of_nonneg_left hright (inv_nonneg.mpr hp0.le)
                      _ = (1 / 2 : ℝ) * ((2 / p) ^ P.natDegree * (2 / p) ^ (remK' + 1) *
                            (2 : ℝ) ^ (P.natDegree - y)) := by
                          rw [pow_succ (2 / p) remK']; field_simp
                  calc |treeEst preMem cacheMap sampMap p (cont (preMem c))
                          (fun u => polyWeight P p (y + (u + 1)))
                          (Function.update localMem c (some (preMem c))) remD' (remK' + 1) +
                        p⁻¹ * treeEst preMem cacheMap sampMap p (cont v)
                          (fun u => polyWeight P p (y + u))
                          (Function.update localMem c (some v)) remD' remK'|
                      ≤ _ + _ := abs_add_le _ _
                    _ ≤ _ + _ := add_le_add hleft_le hright_le
                    _ = _ := by ring
              · rw [ite_eq_right hy]
                have hy1 : ¬ y + 1 ≤ P.natDegree := by omega
                rw [ite_eq_right hy1] at hleft
                have hl0 : treeEst preMem cacheMap sampMap p (cont (preMem c))
                    (fun u => polyWeight P p (y + (u + 1)))
                    (Function.update localMem c (some (preMem c))) remD' remK = 0 :=
                  abs_nonpos_iff.mp hleft
                cases remK with
                | zero => simp [hl0]
                | succ remK' =>
                  have hright := ih v (Function.update localMem c (some v)) y remD' remK'
                  rw [ite_eq_right hy] at hright
                  have hr0 : treeEst preMem cacheMap sampMap p (cont v)
                      (fun u => polyWeight P p (y + u))
                      (Function.update localMem c (some v)) remD' remK' = 0 :=
                    abs_nonpos_iff.mp hright
                  simp [hl0, hr0]

/-! ### Main Static-Cache Simulation Theorem (`thm:ly_simulation`) -/

/-- **Theorem (`thm:ly_simulation`, `main.tex:374, 605-611`)**:
Given a weighted data structure problem `P : Q → T → ℝ` with `|P(q, t)| ≤ 1` and
`boolSign (f q t) * P q t ≥ β > 0`, together with a `StaticCacheDS` `D` solving `f` with at most
`S` updated cells, `S_cac` cache cells, expected total probes `≤ t_tot`, and expected updated-cell
probes `≤ t_q`, for every `p ∈ (0, 1)` there exists a one-way communication protocol of bit length
`lyMsgBits cells w (⌊8 p S⌋ + S_cac)` achieving advantage at least
`exp(-3000 * (log(1/p) * ((t_q + 1) + √((t_tot + 1) * ((t_q + 1) * log(1/p) + log(1/β) + 3)))`
`  + log(1/β) + 3)) - exp(-6 * p * S)`
for `p ≤ 1 / 2`, and at least `β` for `p > 1 / 2`. -/
theorem thm_ly_simulation {Q T : Type} [Fintype Q] [Fintype T]
    {cells w : ℕ} (D : StaticCacheDS Q T cells w)
    (f : Q → T → Bool) (P : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsolves : D.Solves f)
    (hP_bd : ∀ q t, |P q t| ≤ 1)
    (hP_ge : ∀ q t, β ≤ boolSign (f q t) * P q t)
    {S S_cac : ℕ} {t_tot t_q p : ℝ}
    (hS : ∀ t, (D.updatedCells t).card ≤ S)
    (hScac : ∀ t, (D.cacheCells t).card ≤ S_cac)
    (ht_tot : D.expectedTotalProbes μQ μT ≤ t_tot)
    (ht_q : D.expectedUpdatedProbes μQ μT ≤ t_q)
    (ht_tot_nn : 0 ≤ t_tot) (ht_q_nn : 0 ≤ t_q)
    (hp0 : 0 < p) (hp1 : p < 1) :
    let L := Nat.floor (8 * p * (S : ℝ)) + S_cac
    let C := lyMsgBits cells w L
    (p ≤ 1 / 2 →
      Real.exp (-((3000 : ℝ) *
        (Real.log p⁻¹ *
          ((t_q + 1) +
            Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
          Real.log β⁻¹ + 3))) -
        Real.exp (-(6 * p * (S : ℝ))) ≤
      oneWayDiscBound P μQ μT C) ∧
    (1 / 2 < p → β ≤ oneWayDiscBound P μQ μT C) := by
  classical
  intro L C
  let Msg := Option (Fin L → Option (Fin cells × Fin (2 ^ w)))
  have hcard_msg : Fintype.card Msg ≤ 2 ^ C := card_cellSnapshotMsg_le cells w L
  constructor
  · -- Case 1: `0 < p ≤ 1 / 2` — dyadic Chebyshev polynomial simulation.
    intro hp_half
    set D_lim : ℕ := Nat.ceil (4 * t_tot) + 1
    set K_lim : ℕ := Nat.ceil (4 * t_q) + 1
    set k : ℕ := Nat.ceil ((K_lim + 1 : ℝ) * Real.log p⁻¹ + Real.log (4 / β)) + 1
    have hD1 : 1 ≤ D_lim := Nat.succ_le_succ (Nat.zero_le _)
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨Poly, hdeg_D, hdeg_sqrt, hPoly0, hPoly_bd, hPoly_newt⟩ :=
      exists_chebyshev_zero_approx hD1 hk1
    set d := Poly.natDegree
    set M_max : ℝ := (4 / p) ^ d * (2 / p) ^ K_lim
    have hM_pos : 0 < M_max := by positivity
    let diffCells (t : T) : Finset (Fin cells) :=
      (D.updatedCells t).filter fun c => c ∉ D.cacheCells t ∧ D.finalMem t c ≠ D.preMem c
    let msgOf (R : Fin cells → Bool) (t : T) : Msg :=
      if (D.updatedCells t |>.filter fun c => R c = true).card ≤ Nat.floor (8 * p * (S : ℝ)) then
        let cEnc := encodeSubset S_cac (D.cacheCells t) (D.finalMem t)
        let sEnc := encodeSubset (Nat.floor (8 * p * (S : ℝ)))
          ((diffCells t).filter fun c => R c = true) (D.finalMem t)
        some fun i : Fin L =>
          if h : i.1 < S_cac then cEnc ⟨i.1, h⟩
          else sEnc ⟨i.1 - S_cac, by dsimp only [L] at i ⊢; omega⟩
      else none
    let decCache (enc : Fin L → Option (Fin cells × Fin (2 ^ w))) :
        Fin cells → Option (Fin (2 ^ w)) :=
      lookupEncoded (fun i : Fin S_cac => enc ⟨i.1, by dsimp only [L]; omega⟩)
    let decSamp (enc : Fin L → Option (Fin cells × Fin (2 ^ w))) :
        Fin cells → Option (Fin (2 ^ w)) :=
      lookupEncoded (fun i : Fin (Nat.floor (8 * p * (S : ℝ))) =>
        enc ⟨S_cac + i.1, by dsimp only [L]; omega⟩)
    let W (R : Fin cells → Bool) (q : Q) (m : Msg) : ℝ :=
      match m with
      | none => 0
      | some enc =>
          treeEst D.preMem (decCache enc) (decSamp enc) p (D.query q) (polyWeight Poly p)
            (fun _ => none) D_lim K_lim / M_max
    have hW_bd (R : Fin cells → Bool) (q : Q) (m : Msg) : |W R q m| ≤ 1 := by
      cases m with
      | none => simp [W]
      | some enc =>
        dsimp only [W]
        rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
        have h1 := abs_treeEst_polyWeight_le D.preMem (decCache enc) (decSamp enc) hp0 hp1
          hPoly_newt (D.query q) (fun _ => none) 0 D_lim K_lim
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add] at h1
        refine h1.trans_eq ?_
        dsimp only [M_max, d]
        rw [mul_right_comm, ← mul_pow]
        congr 2; ring
    let cacheMapTrue (t : T) : Fin cells → Option (Fin (2 ^ w)) :=
      fun c => if c ∈ D.cacheCells t then some (D.finalMem t c) else none
    let sampMapTrue (t : T) (R : Fin cells → Bool) : Fin cells → Option (Fin (2 ^ w)) :=
      fun c => if c ∈ diffCells t ∧ R c = true then some (D.finalMem t c) else none
    have hW_goodR (R : Fin cells → Bool) (q : Q) (t : T)
        (hR : (D.updatedCells t |>.filter fun c => R c = true).card ≤
          Nat.floor (8 * p * (S : ℝ))) :
        W R q (msgOf R t) =
          treeEst D.preMem (cacheMapTrue t) (sampMapTrue t R) p (D.query q) (polyWeight Poly p)
            (fun _ => none) D_lim K_lim / M_max := by
      dsimp only [W, msgOf]
      rw [ite_eq_left hR]
      dsimp only
      congr 1
      have hdc : decCache (fun i : Fin L =>
            if h : i.1 < S_cac then encodeSubset S_cac (D.cacheCells t) (D.finalMem t) ⟨i.1, h⟩
            else encodeSubset (Nat.floor (8 * p * (S : ℝ)))
              ((diffCells t).filter fun c => R c = true) (D.finalMem t)
              ⟨i.1 - S_cac, by omega⟩) = cacheMapTrue t := by
        funext c
        dsimp only [decCache, cacheMapTrue]
        have heq_fn : (fun i : Fin S_cac =>
            if h : (⟨i.1, by omega⟩ : Fin L).1 < S_cac then
              encodeSubset S_cac (D.cacheCells t) (D.finalMem t) ⟨i.1, h⟩
            else encodeSubset (Nat.floor (8 * p * (S : ℝ)))
              ((diffCells t).filter fun c => R c = true) (D.finalMem t)
              ⟨i.1 - S_cac, by omega⟩) =
            encodeSubset S_cac (D.cacheCells t) (D.finalMem t) := by
          funext i; simp [i.2]
        rw [heq_fn, lookupEncoded_encodeSubset (hScac t)]
      have hds : decSamp (fun i : Fin L =>
            if h : i.1 < S_cac then encodeSubset S_cac (D.cacheCells t) (D.finalMem t) ⟨i.1, h⟩
            else encodeSubset (Nat.floor (8 * p * (S : ℝ)))
              ((diffCells t).filter fun c => R c = true) (D.finalMem t)
              ⟨i.1 - S_cac, by omega⟩) = sampMapTrue t R := by
        funext c
        dsimp only [decSamp, sampMapTrue]
        have hcard_diff : ((diffCells t).filter fun c => R c = true).card ≤
            Nat.floor (8 * p * (S : ℝ)) := by
          refine (Finset.card_le_card ?_).trans hR
          intro x hx
          obtain ⟨hxd, hxR⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxd).1, hxR⟩
        have heq_fn : (fun i : Fin (Nat.floor (8 * p * (S : ℝ))) =>
            if h : (⟨S_cac + i.1, by omega⟩ : Fin L).1 < S_cac then
              encodeSubset S_cac (D.cacheCells t) (D.finalMem t) ⟨S_cac + i.1, h⟩
            else encodeSubset (Nat.floor (8 * p * (S : ℝ)))
              ((diffCells t).filter fun c => R c = true) (D.finalMem t)
              ⟨S_cac + i.1 - S_cac, by omega⟩) =
            encodeSubset (Nat.floor (8 * p * (S : ℝ)))
              ((diffCells t).filter fun c => R c = true) (D.finalMem t) := by
          funext i
          have hnot : ¬ S_cac + i.1 < S_cac := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [heq_fn, lookupEncoded_encodeSubset hcard_diff]
        by_cases h : c ∈ diffCells t ∧ R c = true <;> simp [h]
      rw [hdc, hds]
    let Wfull (R : Fin cells → Bool) (q : Q) (t : T) : ℝ :=
      treeEst D.preMem (cacheMapTrue t) (sampMapTrue t R) p (D.query q) (polyWeight Poly p)
        (fun _ => none) D_lim K_lim / M_max
    have hWfull_bd (R : Fin cells → Bool) (q : Q) (t : T) : |Wfull R q t| ≤ 1 := by
      dsimp only [Wfull]
      rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
      have h1 := abs_treeEst_polyWeight_le D.preMem (cacheMapTrue t) (sampMapTrue t R) hp0 hp1
        hPoly_newt (D.query q) (fun _ => none) 0 D_lim K_lim
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add] at h1
      refine h1.trans_eq ?_
      dsimp only [M_max, d]
      rw [mul_right_comm, ← mul_pow]; congr 2; ring
    have hperR (R : Fin cells → Bool) :
        ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t * W R q (msgOf R t) ≤
          oneWayDiscBound P μQ μT C := by
      have hcomm :
          ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t * W R q (msgOf R t) =
          ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * W R q (msgOf R t) * P q t :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hcomm]
      have h1 := abs_expect_mul_le_oneWayProtocolAdv P μQ μT (msgOf R) (W R) (hW_bd R)
      rw [one_mul] at h1
      have h2 := oneWayProtocolAdv_le_oneWayDiscBound P μQ μT (msgOf R) hcard_msg
      exact (le_abs_self _).trans (h1.trans h2)
    have havg_le :
        ∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal *
            (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t * W R q (msgOf R t)) ≤
          oneWayDiscBound P μQ μT C := by
      calc _ ≤ ∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal *
              oneWayDiscBound P μQ μT C :=
            Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hperR R) ENNReal.toReal_nonneg
        _ = oneWayDiscBound P μQ μT C := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    have htrunc_diff :
        (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t *
          (∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t)) -
        Real.exp (-(6 * p * (S : ℝ))) ≤
        ∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal *
          (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t * W R q (msgOf R t)) := by
      have hswap :
          ∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal *
            (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t * W R q (msgOf R t)) =
          ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t *
            (∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal *
              W R q (msgOf R t)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun R _ => by ring
      rw [hswap]
      have hdiff_le :
          (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t *
            (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t)) -
          (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t *
            (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * W R q (msgOf R t))) ≤
          Real.exp (-(6 * p * (S : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        have hinner (q : Q) :
            (∑ t, (μQ q).toReal * (μT t).toReal * P q t *
              (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t)) -
            (∑ t, (μQ q).toReal * (μT t).toReal * P q t *
              (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * W R q (msgOf R t))) ≤
            (μQ q).toReal * Real.exp (-(6 * p * (S : ℝ))) := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ t, ((μQ q).toReal * (μT t).toReal * P q t *
                (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t) -
                (μQ q).toReal * (μT t).toReal * P q t *
                (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * W R q (msgOf R t)))
              ≤ ∑ t, (μQ q).toReal * (μT t).toReal * Real.exp (-(6 * p * (S : ℝ))) := by
                refine Finset.sum_le_sum fun t _ => ?_
                have hpt : (μQ q).toReal * (μT t).toReal * P q t *
                      (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t) -
                    (μQ q).toReal * (μT t).toReal * P q t *
                      (∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal * W R q (msgOf R t)) =
                    (μQ q).toReal * (μT t).toReal * P q t *
                      ∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                        (Wfull R q t - W R q (msgOf R t)) := by
                  rw [← mul_sub, ← Finset.sum_sub_distrib]
                  congr 1; refine Finset.sum_congr rfl fun R _ => by ring
                rw [hpt]
                have habs_diff : |∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                    (Wfull R q t - W R q (msgOf R t))| ≤ Real.exp (-(6 * p * (S : ℝ))) := by
                  calc |∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                          (Wfull R q t - W R q (msgOf R t))|
                      ≤ ∑ R, |(iidBernoulli cells p hp0.le hp1.le R).toReal *
                          (Wfull R q t - W R q (msgOf R t))| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                          (if Nat.floor (8 * p * (S : ℝ)) <
                              ((D.updatedCells t).filter fun c => R c = true).card
                            then (1 : ℝ) else 0) := by
                        refine Finset.sum_le_sum fun R _ => ?_
                        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                        by_cases hgt : Nat.floor (8 * p * (S : ℝ)) <
                            ((D.updatedCells t).filter fun c => R c = true).card
                        · rw [ite_eq_left hgt]
                          have hW0 : W R q (msgOf R t) = 0 := by
                            dsimp only [W, msgOf]; rw [ite_eq_right (not_le.mpr hgt)]
                          rw [hW0, sub_zero]; exact hWfull_bd R q t
                        · rw [ite_eq_right hgt, hW_goodR R q t (not_lt.mp hgt), sub_self, abs_zero]
                    _ ≤ Real.exp (-(6 * p * (S : ℝ))) :=
                        chernoff_bernoulli_gt_eight hp0.le hp1.le (D.updatedCells t) (hS t)
                calc (μQ q).toReal * (μT t).toReal * P q t *
                      ∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                        (Wfull R q t - W R q (msgOf R t))
                    ≤ |(μQ q).toReal * (μT t).toReal * P q t *
                        ∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                          (Wfull R q t - W R q (msgOf R t))| := le_abs_self _
                  _ = (μQ q).toReal * (μT t).toReal * |P q t| *
                        |∑ R, (iidBernoulli cells p hp0.le hp1.le R).toReal *
                          (Wfull R q t - W R q (msgOf R t))| := by
                      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
                        abs_of_nonneg ENNReal.toReal_nonneg]
                  _ ≤ (μQ q).toReal * (μT t).toReal * 1 * Real.exp (-(6 * p * (S : ℝ))) :=
                      mul_le_mul
                        (mul_le_mul_of_nonneg_left (hP_bd q t)
                          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
                        habs_diff (abs_nonneg _)
                        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                          zero_le_one)
                  _ = (μQ q).toReal * (μT t).toReal * Real.exp (-(6 * p * (S : ℝ))) := by ring
            _ = (μQ q).toReal * Real.exp (-(6 * p * (S : ℝ))) := by
                have hpull : ∑ t, (μQ q).toReal * (μT t).toReal * Real.exp (-(6 * p * (S : ℝ))) =
                    ((μQ q).toReal * Real.exp (-(6 * p * (S : ℝ)))) * ∑ t, (μT t).toReal := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
                rw [hpull, sum_toReal, mul_one]
        calc _ ≤ ∑ q, (μQ q).toReal * Real.exp (-(6 * p * (S : ℝ))) :=
              Finset.sum_le_sum fun q _ => hinner q
          _ = Real.exp (-(6 * p * (S : ℝ))) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
      linarith
    have hmain_lb :
        (β / 4) / M_max ≤
        ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t *
          (∑ R : Fin cells → Bool,
            (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t) := by
      have herr_le : Real.exp (-(k : ℝ)) * (p⁻¹) ^ (K_lim + 1) ≤ β / 4 := by
        have hk_ge : ((K_lim + 1 : ℕ) : ℝ) * Real.log p⁻¹ + Real.log (4 / β) ≤ (k : ℝ) := by
          have hceil := Nat.le_ceil (((K_lim : ℝ) + 1) * Real.log p⁻¹ + Real.log (4 / β))
          have hk_eq : (k : ℝ) =
              (Nat.ceil (((K_lim : ℝ) + 1) * Real.log p⁻¹ + Real.log (4 / β)) : ℝ) + 1 := by
            dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]
          push_cast; linarith
        have hexp_le : Real.exp (-(k : ℝ)) ≤
            Real.exp (-(((K_lim + 1 : ℕ) : ℝ) * Real.log p⁻¹ + Real.log (4 / β))) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpow_exp : (p⁻¹) ^ (K_lim + 1) =
            Real.exp (((K_lim + 1 : ℕ) : ℝ) * Real.log p⁻¹) := by
          rw [Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hp0)]
        rw [hpow_exp]
        calc Real.exp (-(k : ℝ)) * Real.exp (((K_lim + 1 : ℕ) : ℝ) * Real.log p⁻¹)
            ≤ Real.exp (-(((K_lim + 1 : ℕ) : ℝ) * Real.log p⁻¹ + Real.log (4 / β))) *
                Real.exp (((K_lim + 1 : ℕ) : ℝ) * Real.log p⁻¹) :=
              mul_le_mul_of_nonneg_right hexp_le (by positivity)
          _ = Real.exp (-Real.log (4 / β)) := by rw [← Real.exp_add]; congr 1; ring
          _ = (4 / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = β / 4 := by field_simp
      have hexpR (q : Q) (t : T) :
          ∑ R : Fin cells → Bool, (iidBernoulli cells p hp0.le hp1.le R).toReal * Wfull R q t =
            detEst D.preMem (D.finalMem t) (D.cacheCells t) (diffCells t) p (D.query q)
              (polyWeight Poly p) (fun _ => none) D_lim K_lim / M_max := by
        dsimp only [Wfull]
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        congr 1
        exact expect_treeEst_eq_detEst D.preMem (D.finalMem t) (D.cacheCells t) (diffCells t)
          hp0 hp1.le (D.query q) (polyWeight Poly p) (fun _ => none) D_lim K_lim
      simp_rw [hexpR, ← mul_div_assoc, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hM_pos.le
      let isGood (q : Q) (t : T) : Prop :=
        (D.query q).probes (D.finalMem t) ≤ D_lim ∧
          (diffReadSet (D.cacheCells t) (diffCells t) (D.query q) (D.finalMem t)
            (fun _ => none)).card ≤ K_lim
      have hpt (q : Q) (t : T) :
          (if isGood q t then β else 0) - β / 4 ≤
            P q t * detEst D.preMem (D.finalMem t) (D.cacheCells t) (diffCells t) p (D.query q)
              (polyWeight Poly p) (fun _ => none) D_lim K_lim := by
        have hagree_t :
            ∀ c, c ∉ D.cacheCells t → c ∉ diffCells t → D.finalMem t c = D.preMem c := by
          intro c hc hnd
          by_cases hu : c ∈ D.updatedCells t
          · by_contra hne
            exact hnd (Finset.mem_filter.mpr ⟨hu, hc, hne⟩)
          · exact D.agree_outside t c hu hc
        have hacc := abs_detEst_zero_sub_goodEval_le D.preMem (D.finalMem t)
          (D.cacheCells t) (diffCells t) hagree_t hp0 hp1 hPoly0 hPoly_bd (D.query q)
          (D.finalMem t) (fun _ => none) (fun _ => rfl) D_lim K_lim le_rfl
        have hacc' : |detEst D.preMem (D.finalMem t) (D.cacheCells t) (diffCells t) p (D.query q)
              (polyWeight Poly p) (fun _ => none) D_lim K_lim -
              if isGood q t then boolSign (f q t) else 0| ≤ β / 4 := by
          have heval : (D.query q).eval (D.finalMem t) = f q t := hsolves q t
          rw [heval] at hacc
          exact hacc.trans herr_le
        have herr_mul : |P q t * (detEst D.preMem (D.finalMem t) (D.cacheCells t) (diffCells t) p
              (D.query q) (polyWeight Poly p) (fun _ => none) D_lim K_lim -
              if isGood q t then boolSign (f q t) else 0)| ≤ β / 4 := by
          rw [abs_mul]
          calc |P q t| * _ ≤ 1 * (β / 4) :=
                mul_le_mul (hP_bd q t) hacc' (abs_nonneg _) zero_le_one
            _ = β / 4 := one_mul _
        have hlead : (if isGood q t then β else 0) ≤
            P q t * (if isGood q t then boolSign (f q t) else 0) := by
          split_ifs
          · rw [mul_comm]; exact hP_ge q t
          · simp
        have hlo := (abs_le.mp herr_mul).1
        linarith
      have hmarkov_good : (1 / 2 : ℝ) ≤
          ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (1 : ℝ) else 0) := by
        have hbad_le :
            ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (0 : ℝ) else 1) ≤
              1 / 2 := by
          have hbad_pt (q : Q) (t : T) :
              (if isGood q t then (0 : ℝ) else 1) ≤
                ((D.query q).probes (D.finalMem t) : ℝ) / (D_lim : ℝ) +
                (D.updatedProbes q t : ℝ) / (K_lim : ℝ) := by
            split_ifs with hg
            · positivity
            · have hdiff_le :
                  (diffReadSet (D.cacheCells t) (diffCells t) (D.query q) (D.finalMem t)
                    (fun _ => none)).card ≤ D.updatedProbes q t := by
                refine Finset.card_le_card
                  ((diffReadSet_subset_probedCells_inter _ _ _ _ _).trans ?_)
                intro c hc
                obtain ⟨hp, hd⟩ := Finset.mem_inter.mp hc
                exact Finset.mem_inter.mpr ⟨hp, (Finset.mem_filter.mp hd).1⟩
              dsimp only [isGood] at hg
              rw [not_and_or, not_le, not_le] at hg
              rcases hg with h1 | h2
              · have hdiv1 : (1 : ℝ) ≤ ((D.query q).probes (D.finalMem t) : ℝ) / (D_lim : ℝ) := by
                  rw [one_le_div (by positivity)]; exact_mod_cast h1.le
                have hnn : (0 : ℝ) ≤ (D.updatedProbes q t : ℝ) / (K_lim : ℝ) := by positivity
                linarith
              · have hdiv2 : (1 : ℝ) ≤ (D.updatedProbes q t : ℝ) / (K_lim : ℝ) := by
                  rw [one_le_div (by positivity)]; exact_mod_cast (lt_of_lt_of_le h2 hdiff_le).le
                have hnn : (0 : ℝ) ≤ ((D.query q).probes (D.finalMem t) : ℝ) / (D_lim : ℝ) := by
                  positivity
                linarith
          have hsum_bad :
              ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (0 : ℝ) else 1) ≤
                D.expectedTotalProbes μQ μT / (D_lim : ℝ) +
                  D.expectedUpdatedProbes μQ μT / (K_lim : ℝ) := by
            rw [StaticCacheDS.expectedTotalProbes_eq_sum,
              StaticCacheDS.expectedUpdatedProbes_eq_sum,
              Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun q _ => ?_
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun t _ => ?_
            have hmul := mul_le_mul_of_nonneg_left (hbad_pt q t)
              (mul_nonneg (ENNReal.toReal_nonneg (a := μQ q)) (ENNReal.toReal_nonneg (a := μT t)))
            refine hmul.trans_eq ?_; ring
          have hD_ge : 4 * t_tot ≤ (D_lim : ℝ) := by
            have h1 := Nat.le_ceil (4 * t_tot)
            have h2 : (D_lim : ℝ) = (Nat.ceil (4 * t_tot) : ℝ) + 1 := by
              dsimp only [D_lim]; rw [Nat.cast_add, Nat.cast_one]
            linarith
          have hK_ge : 4 * t_q ≤ (K_lim : ℝ) := by
            have h1 := Nat.le_ceil (4 * t_q)
            have h2 : (K_lim : ℝ) = (Nat.ceil (4 * t_q) : ℝ) + 1 := by
              dsimp only [K_lim]; rw [Nat.cast_add, Nat.cast_one]
            linarith
          have h1 : D.expectedTotalProbes μQ μT / (D_lim : ℝ) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          have h2 : D.expectedUpdatedProbes μQ μT / (K_lim : ℝ) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        have hsum1 :
            (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (1 : ℝ) else 0)) +
            (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (0 : ℝ) else 1)) =
              1 := by
          rw [← Finset.sum_add_distrib]
          have hq (q : Q) :
              (∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (1 : ℝ) else 0)) +
              (∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (0 : ℝ) else 1)) =
              (μQ q).toReal := by
            rw [← Finset.sum_add_distrib]
            have ht (t : T) :
                (μQ q).toReal * (μT t).toReal * (if isGood q t then (1 : ℝ) else 0) +
                (μQ q).toReal * (μT t).toReal * (if isGood q t then (0 : ℝ) else 1) =
                (μQ q).toReal * (μT t).toReal := by split_ifs <;> ring
            simp_rw [ht, ← Finset.mul_sum, sum_toReal, mul_one]
          simp_rw [hq, sum_toReal]
        linarith
      calc β / 4 = β * (1 / 2) - β / 4 := by ring
        _ ≤ β * (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then (1 : ℝ) else 0)) -
              β / 4 := by linarith [mul_le_mul_of_nonneg_left hmarkov_good hβ0.le]
        _ = ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * ((if isGood q t then β else 0) - β / 4) := by
            have h1 : β * (∑ q, ∑ t, (μQ q).toReal * (μT t).toReal *
                  (if isGood q t then (1 : ℝ) else 0)) =
                ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (if isGood q t then β else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
            have h2 : β / 4 = ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (β / 4) := by
              have hq : ∀ q : Q, ∑ t, (μQ q).toReal * (μT t).toReal * (β / 4) =
                  (μQ q).toReal * (β / 4) := fun q => by
                have hp : ∑ t, (μQ q).toReal * (μT t).toReal * (β / 4) =
                    ((μQ q).toReal * (β / 4)) * ∑ t, (μT t).toReal := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
                rw [hp, sum_toReal, mul_one]
              simp_rw [hq, ← Finset.sum_mul, sum_toReal, one_mul]
            conv_lhs => rw [h1, h2]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * P q t *
              detEst D.preMem (D.finalMem t) (D.cacheCells t) (diffCells t) p (D.query q)
                (polyWeight Poly p) (fun _ => none) D_lim K_lim := by
            refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun t _ => ?_
            rw [mul_assoc ((μQ q).toReal * (μT t).toReal)]
            exact mul_le_mul_of_nonneg_left (hpt q t)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hexp_simp :
        Real.exp (-((3000 : ℝ) *
          (Real.log p⁻¹ *
            ((t_q + 1) +
              Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
            Real.log β⁻¹ + 3))) ≤
        (β / 4) / M_max := by
      have hpinv_ge2 : (2 : ℝ) ≤ p⁻¹ := (le_inv_comm₀ (by norm_num) hp0).mpr (by linarith)
      have hlogp_pos : 0 < Real.log p⁻¹ := Real.log_pos (by linarith)
      have hlog2_le : Real.log 2 ≤ Real.log p⁻¹ := Real.log_le_log (by norm_num) hpinv_ge2
      have hlogβ_nn : 0 ≤ Real.log β⁻¹ := Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)
      have hlog4p : Real.log (4 / p) ≤ 3 * Real.log p⁻¹ := by
        rw [show (4 : ℝ) / p = (2 : ℝ) ^ (2 : ℕ) * p⁻¹ by ring,
          Real.log_mul (by positivity) (inv_ne_zero hp0.ne'), Real.log_pow]
        push_cast; linarith
      have hlog2p : Real.log (2 / p) ≤ 2 * Real.log p⁻¹ := by
        rw [show (2 : ℝ) / p = 2 * p⁻¹ by ring,
          Real.log_mul (by norm_num) (inv_ne_zero hp0.ne')]
        linarith
      have hlog4β : Real.log (4 / β) ≤ Real.log β⁻¹ + 2 := by
        rw [show (4 : ℝ) / β = 4 * β⁻¹ by ring,
          Real.log_mul (by norm_num) (inv_ne_zero hβ0.ne')]
        have hlog4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          push_cast; linarith
        linarith
      have hK_le : (K_lim : ℝ) ≤ 4 * t_q + 2 := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * t_q by positivity)
        have h2 : (K_lim : ℝ) = (Nat.ceil (4 * t_q) : ℝ) + 1 := by
          dsimp only [K_lim]; rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hD_le : (D_lim : ℝ) ≤ 4 * t_tot + 2 := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * t_tot by positivity)
        have h2 : (D_lim : ℝ) = (Nat.ceil (4 * t_tot) : ℝ) + 1 := by
          dsimp only [D_lim]; rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hk_le : (k : ℝ) ≤ 4 * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3) := by
        have harg_nn : 0 ≤ ((K_lim : ℝ) + 1) * Real.log p⁻¹ + Real.log (4 / β) := by
          have : 0 ≤ Real.log (4 / β) := Real.log_nonneg (by rw [one_le_div hβ0]; linarith)
          positivity
        have h1 := Nat.ceil_lt_add_one harg_nn
        have h2 : (k : ℝ) =
            (Nat.ceil (((K_lim : ℝ) + 1) * Real.log p⁻¹ + Real.log (4 / β)) : ℝ) + 1 := by
          dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]
        have hK1 : (K_lim : ℝ) + 1 ≤ 4 * (t_q + 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hK1 hlogp_pos.le
        linarith
      have hd_le : (d : ℝ) ≤ 141 * (4 *
          Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) + 1) := by
        have h1 : (d : ℝ) ≤ 141 * (Nat.ceil (Real.sqrt ((D_lim : ℝ) * (k : ℝ))) : ℝ) := by
          exact_mod_cast hdeg_sqrt
        have h2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((D_lim : ℝ) * (k : ℝ)))
        have hDk : (D_lim : ℝ) * (k : ℝ) ≤
            16 * ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) := by
          have hD4 : (D_lim : ℝ) ≤ 4 * (t_tot + 1) := by linarith
          calc (D_lim : ℝ) * (k : ℝ)
              ≤ (4 * (t_tot + 1)) * (4 * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) :=
                mul_le_mul hD4 hk_le (Nat.cast_nonneg k) (by positivity)
            _ = _ := by ring
        have hsq : Real.sqrt ((D_lim : ℝ) * (k : ℝ)) ≤
            4 * Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) := by
          calc Real.sqrt ((D_lim : ℝ) * (k : ℝ))
              ≤ Real.sqrt (16 * ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) :=
                Real.sqrt_le_sqrt hDk
            _ = 4 * Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) := by
                rw [Real.sqrt_mul (by norm_num),
                  show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
                    Real.sqrt_sq (by norm_num)]]
        linarith
      have hlog_lhs : Real.log (4 / β) + (d : ℝ) * Real.log (4 / p) +
            (K_lim : ℝ) * Real.log (2 / p) ≤
          3000 * (Real.log p⁻¹ *
            ((t_q + 1) +
              Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
            Real.log β⁻¹ + 3) := by
        have ht1 : (d : ℝ) * Real.log (4 / p) ≤
            3 * 141 * (4 * Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) +
              1) * Real.log p⁻¹ := by
          calc (d : ℝ) * Real.log (4 / p)
              ≤ (141 * (4 * Real.sqrt ((t_tot + 1) *
                    ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) + 1)) *
                  (3 * Real.log p⁻¹) :=
                mul_le_mul hd_le hlog4p (Real.log_nonneg (by rw [one_le_div hp0]; linarith))
                  (by positivity)
            _ = _ := by ring
        have ht2 : (K_lim : ℝ) * Real.log (2 / p) ≤ 8 * (t_q + 1) * Real.log p⁻¹ := by
          calc (K_lim : ℝ) * Real.log (2 / p)
              ≤ (4 * (t_q + 1)) * (2 * Real.log p⁻¹) :=
                mul_le_mul (by linarith) hlog2p
                  (Real.log_nonneg (by rw [one_le_div hp0]; linarith)) (by positivity)
            _ = _ := by ring
        have hsq_nn : 0 ≤ Real.sqrt ((t_tot + 1) * ((t_q + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3)) :=
          Real.sqrt_nonneg _
        nlinarith
      have hM_exp : (β / 4) / M_max =
          Real.exp (-(Real.log (4 / β) + (d : ℝ) * Real.log (4 / p) +
            (K_lim : ℝ) * Real.log (2 / p))) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by positivity : (0 : ℝ) < 4 / β),
          Real.exp_log (by positivity : (0 : ℝ) < 4 / p),
          Real.exp_log (by positivity : (0 : ℝ) < 2 / p)]
        dsimp only [M_max]
        field_simp
      rw [hM_exp]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  · -- Case 2: `1 / 2 < p` — `⌊8 p S⌋ ≥ S`, so Bob sends ALL `updatedCells ∪ cacheCells` directly.
    intro hp_gt
    have hS_le : S ≤ Nat.floor (8 * p * (S : ℝ)) := by
      have h1 : (S : ℝ) ≤ 8 * p * (S : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) S]
      exact (Nat.le_floor_iff (by positivity)).mpr h1
    let M : T → Msg := fun t =>
      some (encodeSubset L (D.updatedCells t ∪ D.cacheCells t) (D.finalMem t))
    let decMem (m : Msg) : Mem cells w := fun c =>
      match m with
      | none => D.preMem c
      | some enc => (lookupEncoded enc c).getD (D.preMem c)
    have hdec (t : T) : decMem (M t) = D.finalMem t := by
      funext c
      dsimp only [decMem, M]
      have hcard_u : (D.updatedCells t ∪ D.cacheCells t).card ≤ L := by
        calc (D.updatedCells t ∪ D.cacheCells t).card
            ≤ (D.updatedCells t).card + (D.cacheCells t).card := Finset.card_union_le _ _
          _ ≤ S + S_cac := Nat.add_le_add (hS t) (hScac t)
          _ ≤ L := Nat.add_le_add_right hS_le S_cac
      rw [lookupEncoded_encodeSubset hcard_u]
      by_cases hc : c ∈ D.updatedCells t ∪ D.cacheCells t
      · simp [hc]
      · simp only [hc, ↓reduceIte, Option.getD_none]
        rw [Finset.mem_union, not_or] at hc
        exact (D.agree_outside t c hc.1 hc.2).symm
    let W (q : Q) (m : Msg) : ℝ := boolSign ((D.query q).eval (decMem m))
    have hW_bd (q : Q) (m : Msg) : |W q m| ≤ 1 := by dsimp only [W]; rw [abs_boolSign]
    have hge : β ≤ ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * W q (M t) * P q t := by
      calc β = ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * β := by
            have hq : ∀ q : Q, ∑ t, (μQ q).toReal * (μT t).toReal * β = (μQ q).toReal * β :=
              fun q => by
                have hp : ∑ t, (μQ q).toReal * (μT t).toReal * β =
                    ((μQ q).toReal * β) * ∑ t, (μT t).toReal := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
                rw [hp, sum_toReal, mul_one]
            simp_rw [hq, ← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * W q (M t) * P q t := by
            refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun t _ => ?_
            rw [mul_assoc ((μQ q).toReal * (μT t).toReal)]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            dsimp only [W]
            rw [hdec t, hsolves q t]
            exact hP_ge q t
    have h1 := abs_expect_mul_le_oneWayProtocolAdv P μQ μT M W hW_bd
    rw [one_mul] at h1
    exact hge.trans ((le_abs_self _).trans
      (h1.trans (oneWayProtocolAdv_le_oneWayDiscBound P μQ μT M hcard_msg)))

end Papers.arxiv_2510_17717
