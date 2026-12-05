module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.FreeSpaceBFS
public import Papers.arxiv_2508_10537.ExponentialApprox
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $(1+\varepsilon)$-Approximation Algorithms for Fréchet Distance (Section 4)

This module formalizes Section 4 of Conradi, van der Hoog, van der Horst, and Ophelders
(`arXiv:2508.10537`, `main.tex` lines 437–732):

- **Algorithm 1 (`alg:polynomial`)**: `approxDeciderM`, `approxFrechetPolynomialM`, and
  **Lemma 7 (`lemm_with_polynomial_estimate`, `lemm:with_polynomial_estimate`)** — a
  packedness-oblivious `(1 + ε)`-approximation given an over-estimate `Δ⁺ ≥ d_F(P, Q)`.
- **Theorem 3 (`thm_weaker_main_of_linearApprox`, `thm_weaker_main`, `thm:weaker_main`)**:
  combining Algorithm 1 with a linear/polynomial over-estimator (and unconditionally via
  Algorithm 2).
- **Algorithm 2 (`alg:approximation`)**:
  - `fallibleDeciderM` and **Lemma 8 (`lem_fallible_decider`, `lem:fallible_decider`)**.
  - `refineUpperBoundM` and **Lemma 9 (`lem_refineUpperBound`, `main.tex` L600–604)**.
  - `approxFrechetDistanceM` and **Theorem 1 (`thm_main`, `thm:main`, `main.tex` L208–215 & L656)**
    — packedness-oblivious `(1 + ε)`-approximation running in
    `O(d * c * ((n + m) / ε) * log ((n + m) / ε))` Real-RAM operations for all curves `P, Q`
    whenever either `P` or `Q` is `c`-packed (`c ≥ 1`).
-/

public section

namespace Papers.arxiv_2508_10537

open Cslib.Algorithms.Lean
open scoped BigOperators

/-! ### Universal Packedness Bound and Reusable Timed Search Combinators -/

/-- Every polygonal curve `P` is `(2 * P.numEdges + 1)`-packed (so the packedness-oblivious
doubling search terminates unconditionally for all inputs without knowing `c`). -/
theorem PolygonalCurve.isPacked_self {d : ℕ} (P : PolygonalCurve d) :
    IsPacked P (2 * (P.numEdges : ℝ) + 1) := by
  rw [isPacked_iff]
  intro p r hr
  rw [PolygonalCurve.lengthInBall_eq_sum]
  calc
    ∑ i : Fin P.numEdges, (P.edge i).lengthInBall p r
        ≤ ∑ _i : Fin P.numEdges, (2 * r) :=
      Finset.sum_le_sum fun i _ => (P.edge i).lengthInBall_le_two_mul p hr.le
    _ = (P.numEdges : ℝ) * (2 * r) := by simp
    _ ≤ (2 * (P.numEdges : ℝ) + 1) * r := by linarith

private noncomputable def searchLoopM {α : Type*} (step : ℕ → TimeM ℕ (Option α))
    (kMax : ℕ) (hkMax : (step kMax).ret.isSome) (k : ℕ) (hk : k ≤ kMax) :
    TimeM ℕ (ℕ × α) :=
  match hres : (step k).ret with
  | some a => ⟨(k, a), (step k).time⟩
  | none =>
      have hlt : k < kMax := lt_of_le_of_ne hk fun hEq => by
        subst hEq
        rw [hres] at hkMax
        simp at hkMax
      let next := searchLoopM step kMax hkMax (k + 1) hlt
      ⟨next.ret, (step k).time + next.time⟩
termination_by kMax - k

private theorem searchLoopM_spec {α : Type*} (step : ℕ → TimeM ℕ (Option α))
    (kMax : ℕ) (hkMax : (step kMax).ret.isSome) :
    ∀ (m k : ℕ), m = kMax - k → (hk : k ≤ kMax) →
      let r := searchLoopM step kMax hkMax k hk
      k ≤ r.ret.1 ∧ r.ret.1 ≤ kMax ∧
        (step r.ret.1).ret = some r.ret.2 ∧
        (∀ j, k ≤ j → j < r.ret.1 → (step j).ret = none) ∧
        r.time = ∑ j ∈ Finset.Ico k (r.ret.1 + 1), (step j).time
  | m, k, _hm, hk => by
      rw [searchLoopM]
      split
      next a hres =>
        dsimp only
        refine ⟨le_rfl, hk, hres, fun j hj1 hj2 => by omega, ?_⟩
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      next hres =>
        dsimp only
        have hlt : k < kMax := lt_of_le_of_ne hk fun hEq => by
          subst hEq; rw [hres] at hkMax; simp at hkMax
        have hm' : kMax - (k + 1) < m := by omega
        have hih := searchLoopM_spec step kMax hkMax (kMax - (k + 1)) (k + 1) rfl hlt
        dsimp only at hih
        refine ⟨by omega, hih.2.1, hih.2.2.1, fun j hj1 hj2 => ?_, ?_⟩
        · by_cases hjk : j = k
          · subst hjk; exact hres
          · exact hih.2.2.2.1 j (by omega) hj2
        · rw [hih.2.2.2.2,
            ← Finset.sum_eq_sum_Ico_succ_bot (f := fun j => (step j).time) (by omega : k < _)]

/-- Linearly scans `k = 0, 1, ...` until `step k` returns `some a`, accumulating exact step times
without inspecting the termination witness. -/
private noncomputable def searchUntilSomeM {α : Type*} (step : ℕ → TimeM ℕ (Option α))
    (hex : ∃ k, (step k).ret.isSome) : TimeM ℕ (ℕ × α) := by
  classical
  exact searchLoopM step (Nat.find hex) (Nat.find_spec hex) 0 (Nat.zero_le _)

private theorem searchUntilSomeM_spec {α : Type*} (step : ℕ → TimeM ℕ (Option α))
    (hex : ∃ k, (step k).ret.isSome) :
    let r := searchUntilSomeM step hex
    (step r.ret.1).ret = some r.ret.2 ∧
      (∀ j < r.ret.1, (step j).ret = none) ∧
      r.time = ∑ j ∈ Finset.range (r.ret.1 + 1), (step j).time := by
  classical
  unfold searchUntilSomeM
  have h := searchLoopM_spec step (Nat.find hex) (Nat.find_spec hex)
    (Nat.find hex) 0 (by omega) (Nat.zero_le _)
  dsimp only at h
  refine ⟨h.2.2.1, fun j hj => h.2.2.2.1 j (Nat.zero_le j) hj, ?_⟩
  rw [h.2.2.2.2, Nat.Ico_zero_eq_range]

/-- Power-of-two binary search on `[lo, lo + 2 ^ k]` maintaining `pred lo = true` and
`pred (lo + 2 ^ k) = false`, finding an adjacent index `i = lo* + 1` in exactly `k` calls. -/
private noncomputable def binSearchPow2M (pred : ℕ → TimeM ℕ Bool) :
    ℕ → ℕ → TimeM ℕ ℕ
  | 0, lo => pure lo
  | k + 1, lo => do
      let mid := lo + 2 ^ k
      let ok ← pred mid
      if ok then
        binSearchPow2M pred k mid
      else
        binSearchPow2M pred k lo

private theorem binSearchPow2M_correct (pred : ℕ → TimeM ℕ Bool) :
    ∀ (k lo : ℕ),
      (pred lo).ret = true →
      (pred (lo + 2 ^ k)).ret = false →
      let r := binSearchPow2M pred k lo
      lo ≤ r.ret ∧ r.ret + 1 ≤ lo + 2 ^ k ∧
        (pred r.ret).ret = true ∧ (pred (r.ret + 1)).ret = false
  | 0, lo, hlo, hhi => by
      simp only [binSearchPow2M, TimeM.ret_pure, pow_zero] at hhi ⊢
      exact ⟨le_rfl, le_rfl, hlo, hhi⟩
  | k + 1, lo, hlo, hhi => by
      let mid := lo + 2 ^ k
      have hmid_hi : mid + 2 ^ k = lo + 2 ^ (k + 1) := by dsimp [mid]; rw [pow_succ]; omega
      simp only [binSearchPow2M, TimeM.ret_bind]
      cases hok : (pred mid).ret with
      | true =>
        simp only [↓reduceIte]
        have hih := binSearchPow2M_correct pred k mid hok (hmid_hi ▸ hhi)
        dsimp only [mid] at hih ⊢
        exact ⟨by omega, by omega, hih.2.2.1, hih.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hih := binSearchPow2M_correct pred k lo hlo hok
        dsimp only at hih
        exact ⟨hih.1, by omega, hih.2.2.1, hih.2.2.2⟩

private theorem binSearchPow2M_spec (pred : ℕ → TimeM ℕ Bool) (T : ℕ) :
    ∀ (k lo : ℕ),
      (pred lo).ret = true →
      (pred (lo + 2 ^ k)).ret = false →
      (∀ i, lo ≤ i → i ≤ lo + 2 ^ k → (pred i).time ≤ T) →
      let r := binSearchPow2M pred k lo
      lo ≤ r.ret ∧ r.ret + 1 ≤ lo + 2 ^ k ∧
        (pred r.ret).ret = true ∧ (pred (r.ret + 1)).ret = false ∧
        r.time ≤ k * T
  | 0, lo, hlo, hhi, _ => by
      simp only [binSearchPow2M, TimeM.ret_pure, TimeM.time_pure, pow_zero, zero_mul] at hhi ⊢
      exact ⟨le_rfl, le_rfl, hlo, hhi, le_rfl⟩
  | k + 1, lo, hlo, hhi, hT => by
      let mid := lo + 2 ^ k
      have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hmid_hi : mid + 2 ^ k = lo + 2 ^ (k + 1) := by dsimp [mid]; rw [pow_succ]; omega
      simp only [binSearchPow2M, TimeM.ret_bind, TimeM.time_bind]
      have hTmid : (pred mid).time ≤ T := hT mid (by dsimp [mid]; omega) (by omega)
      cases hok : (pred mid).ret with
      | true =>
        simp only [↓reduceIte]
        have hih := binSearchPow2M_spec pred T k mid hok (hmid_hi ▸ hhi)
          (fun i hi1 hi2 => hT i (by dsimp [mid] at hi1; omega) (by omega))
        dsimp only [mid] at hih ⊢
        exact ⟨by omega, by omega, hih.2.2.1, hih.2.2.2.1, by nlinarith⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hih := binSearchPow2M_spec pred T k lo hlo hok
          (fun i hi1 hi2 => hT i hi1 (by omega))
        dsimp only at hih
        exact ⟨hih.1, by omega, hih.2.2.1, hih.2.2.2.1, by nlinarith⟩

/-! ### Elementary Logarithm Bounds -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem half_mul_le_log_one_add {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos h1
  have hfrac : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    have hEq : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp [ne_of_gt h1]; ring
    rw [hEq]
    exact div_le_div_of_nonneg_left hε0.le h1 (by linarith)
  exact le_trans hfrac hlog

private theorem one_add_div_three_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 + ε / 3) ^ 2 ≤ 1 + ε := by
  nlinarith

private theorem log_five_le_three : Real.log 5 ≤ 3 := by
  have h1 : Real.log 5 ≤ Real.log ((2 : ℝ) ^ 3) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [log_two_le_one]

private theorem log_ten_le_four : Real.log 10 ≤ 4 := by
  have h1 : Real.log 10 ≤ Real.log ((2 : ℝ) ^ 4) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [log_two_le_one]

/-! ### Section 4.1: Algorithm 1 (`ApproxDecider`, `ApproxFréchetDistance`, Lemma 7) -/

/-- Exact fuzzy decision procedure `ApproxDecider(P, Q, Δ, ε')` from Algorithm 1 (`main.tex`
lines 507–511), computing greedy `(ε'/4)Δ`-simplifications and running exact diagonal-wave BFS
at radius `(1 + ε'/2)Δ`. -/
noncomputable def approxDeciderM {d : ℕ} (P Q : PolygonalCurve d) (Δ ε' : ℝ) : TimeM ℕ Bool := do
  let S_P ← greedySimplificationM P ((ε' / 4) * Δ)
  let S_Q ← greedySimplificationM Q ((ε' / 4) * Δ)
  let out ← exploreReachableM S_P S_Q ((1 + ε' / 2) * Δ) none
  pure (out == DeciderOutcome.yes)

/-- Soundness of `approxDeciderM`: `true` implies `d_F(P, Q) ≤ (1 + ε') * Δ`, and `false` implies
`Δ < d_F(P, Q)`. -/
theorem approxDeciderM_sound {d : ℕ} (P Q : PolygonalCurve d) {Δ ε' : ℝ}
    (hΔ : 0 < Δ) (hε' : 0 < ε') :
    ((approxDeciderM P Q Δ ε').ret = true → frechetDist P Q ≤ (1 + ε') * Δ) ∧
    ((approxDeciderM P Q Δ ε').ret = false → Δ < frechetDist P Q) := by
  set μ := (ε' / 4) * Δ
  set δ := (1 + ε' / 2) * Δ
  have hμ : 0 < μ := by positivity
  have hδ : 0 ≤ δ := by positivity
  set S_P := greedySimplification P μ
  set S_Q := greedySimplification Q μ
  have hP_close : frechetDist P S_P ≤ μ := greedySimplification_frechetDist_le P hμ
  have hQ_close : frechetDist Q S_Q ≤ μ := greedySimplification_frechetDist_le Q hμ
  have hsound := exploreReachableM_sound S_P S_Q hδ none
  have hne := exploreReachableM_none_ne_timeout S_P S_Q hδ
  simp only [approxDeciderM, TimeM.ret_bind, TimeM.ret_pure, greedySimplificationM_ret]
  cases hout : (exploreReachableM S_P S_Q δ none).ret with
  | yes =>
    rw [hout] at hsound
    simp only [beq_self_eq_true, forall_const, Bool.true_eq_false, IsEmpty.forall_iff, and_true]
    calc
      frechetDist P Q ≤ frechetDist P S_P + frechetDist S_P Q := frechetDist_triangle P S_P Q
      _ ≤ frechetDist P S_P + (frechetDist S_P S_Q + frechetDist S_Q Q) :=
        add_le_add le_rfl (frechetDist_triangle S_P S_Q Q)
      _ ≤ μ + (δ + μ) := by rw [frechetDist_symm S_Q Q]; linarith
      _ = (1 + ε') * Δ := by dsimp [μ, δ]; ring
  | no =>
    rw [hout] at hsound
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have htri : frechetDist S_P S_Q ≤ frechetDist P Q + 2 * μ := by
      calc
        frechetDist S_P S_Q ≤ frechetDist S_P P + frechetDist P S_Q :=
          frechetDist_triangle S_P P S_Q
        _ ≤ frechetDist S_P P + (frechetDist P Q + frechetDist Q S_Q) :=
          add_le_add le_rfl (frechetDist_triangle P Q S_Q)
        _ ≤ μ + (frechetDist P Q + μ) := by rw [frechetDist_symm S_P P]; linarith
        _ = frechetDist P Q + 2 * μ := by ring
    dsimp [μ, δ] at hsound htri
    linarith [show (1 + ε' / 2) * Δ = Δ + 2 * (ε' / 4 * Δ) by ring]
  | timeout =>
    exact absurd hout hne

/-- Running time of `approxDeciderM`: `O(d * c * ((1 + α) / ε') * (n + m))`. -/
theorem approxDeciderM_time_le {d : ℕ} (hd : 1 ≤ d) {P Q : PolygonalCurve d} {c Δ ε' : ℝ}
    (hc : 1 ≤ c) (hPQ : IsPacked P c ∨ IsPacked Q c)
    (hΔ : 0 < Δ) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) :
    ((approxDeciderM P Q Δ ε').time : ℝ) ≤
      10000 * (d : ℝ) * c * ((1 + frechetDist P Q / Δ) / ε') *
        ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  set μ := (ε' / 4) * Δ
  set δ := (1 + ε' / 2) * Δ
  have hμ : 0 < μ := by positivity
  have hδ : 0 ≤ δ := by positivity
  set S_P := greedySimplification P μ
  set S_Q := greedySimplification Q μ
  have hsimpP := greedySimplificationM_time_le P μ
  have hsimpQ := greedySimplificationM_time_le Q μ
  have hbfs := exploreReachableM_time_le_freeCells hd S_P S_Q hδ none
  have hSP_le : S_P.numVertices ≤ P.numVertices := greedySimplification_numVertices_le P μ
  have hSQ_le : S_Q.numVertices ≤ Q.numVertices := greedySimplification_numVertices_le Q μ
  have htime_nat : (approxDeciderM P Q Δ ε').time ≤
      120 * d * (freeCells S_P S_Q δ).card + 130 * d * (P.numVertices + Q.numVertices) := by
    simp only [approxDeciderM, TimeM.time_bind, TimeM.time_pure,
      greedySimplificationM_ret, add_zero]
    have hPpos : 1 ≤ P.numVertices := P.numVertices_pos
    have hQpos : 1 ≤ Q.numVertices := Q.numVertices_pos
    nlinarith
  have hcells := symmetric_complexity_free_space hPQ hΔ hε'0 hε'1
  dsimp only at hcells
  set α := frechetDist P Q / Δ
  have hα : 0 ≤ α := div_nonneg (frechetDist_nonneg P Q) hΔ.le
  have hratio : 1 ≤ (1 + α) / ε' := by
    rw [one_le_div hε'0]; linarith
  have hnm : (0 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by positivity
  have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hcast : ((approxDeciderM P Q Δ ε').time : ℝ) ≤
      120 * (d : ℝ) * ((freeCells S_P S_Q δ).card : ℝ) +
        130 * (d : ℝ) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
    exact_mod_cast htime_nat
  have hcells' : ((freeCells S_P S_Q δ).card : ℝ) ≤
      75 * c * ((1 + α) / ε') * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
    have h27 : 27 * c ≤ 27 * c * ((1 + α) / ε') := by nlinarith
    have h75 : 27 * c + 48 * c * ((1 + α) / ε') ≤ 75 * c * ((1 + α) / ε') := by linarith
    exact le_trans hcells (mul_le_mul_of_nonneg_right h75 hnm)
  have hlin : (P.numVertices : ℝ) + (Q.numVertices : ℝ) ≤
      c * ((1 + α) / ε') * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
    have h1 : 1 ≤ c * ((1 + α) / ε') := by nlinarith
    nlinarith
  nlinarith

private theorem exists_halving_stop {d : ℕ} (P Q : PolygonalCurve d) {Δplus ε' : ℝ}
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus) (hε' : 0 < ε') :
    ∃ b : ℕ, (approxDeciderM P Q (Δplus / (2 : ℝ) ^ b) ε').ret = false := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  obtain ⟨b, hb⟩ := exists_nat_gt ((1 + ε') * Δplus / frechetDist P Q)
  refine ⟨b, ?_⟩
  cases h : (approxDeciderM P Q (Δplus / (2 : ℝ) ^ b) ε').ret with
  | false => rfl
  | true =>
    exfalso
    have hsound := (approxDeciderM_sound P Q (div_pos hΔp (by positivity)) hε').1 h
    have h2b : (b : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
    have hlt : (1 + ε') * Δplus / frechetDist P Q < (2 : ℝ) ^ b := lt_trans hb h2b
    have h1 : (1 + ε') * Δplus < (2 : ℝ) ^ b * frechetDist P Q :=
      (div_lt_iff₀ hpos).mp hlt
    have h2 : (1 + ε') * (Δplus / (2 : ℝ) ^ b) = (1 + ε') * Δplus / (2 : ℝ) ^ b := by ring
    rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)] at hsound
    linarith

/-- Algorithm 1 (`alg:polynomial`, `main.tex` lines 498–505): given an over-estimate
`Δ⁺ ≥ d_F(P, Q) > 0` and `ε > 0`, halves `Δ⁺` until `ApproxDecider` returns `false`, then
binary-searches the resulting factor-2 bracket to output a `(1 + ε)`-approximation. -/
noncomputable def approxFrechetPolynomialM {d : ℕ} (P Q : PolygonalCurve d)
    (Δplus ε : ℝ) (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) : TimeM ℕ ℝ := do
  let ε' := ε / 3
  let hε' : 0 < ε' := by dsimp [ε']; linarith
  let scanStep : ℕ → TimeM ℕ (Option PUnit) := fun b => do
    let ok ← approxDeciderM P Q (Δplus / (2 : ℝ) ^ b) ε'
    pure (if ok then none else some PUnit.unit)
  have hex : ∃ b, (scanStep b).ret.isSome := by
    obtain ⟨b, hb⟩ := exists_halving_stop P Q hpos hle hε'
    refine ⟨b, ?_⟩
    simp [scanStep, hb]
  let ⟨b, _⟩ ← searchUntilSomeM scanStep hex
  let Δ₀ := Δplus / (2 : ℝ) ^ (b - 1)
  let M := Nat.ceil (Real.log 2 / Real.log (1 + ε')) + 2
  let k := Nat.clog 2 M
  let lo ← binSearchPow2M (fun i => approxDeciderM P Q (Δ₀ / (1 + ε') ^ i) ε') k 0
  pure ((1 + ε') * (Δ₀ / (1 + ε') ^ lo))

private theorem poly_grid_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' := ε / 3
    let M := Nat.ceil (Real.log 2 / Real.log (1 + ε')) + 2
    let k := Nat.clog 2 M
    (1 + ε') * 2 ≤ (1 + ε') ^ (2 ^ k) ∧
    (1 + ε') ^ (2 ^ k) ≤ 2 ^ 10 ∧
    (k : ℝ) ≤ 10 + 2 * Real.log (1 / ε) := by
  intro ε' M k
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' ≤ 1 := by dsimp [ε']; linarith
  have hlog_pos : 0 < Real.log (1 + ε') := Real.log_pos (by linarith)
  have hM_ge : Real.log 2 / Real.log (1 + ε') + 2 ≤ (M : ℝ) := by
    dsimp [M]; push_cast; linarith [Nat.le_ceil (Real.log 2 / Real.log (1 + ε'))]
  have h2k_ge_M : M ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) M
  have h2k_ge_real : Real.log 2 / Real.log (1 + ε') + 2 ≤ (2 : ℝ) ^ k := by
    have hcast : (M : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_ge_M
    push_cast at hcast; linarith
  have hpow_hi : (1 + ε') * 2 ≤ (1 + ε') ^ (2 ^ k) := by
    have hlog_le : Real.log ((1 + ε') * 2) ≤ Real.log ((1 + ε') ^ (2 ^ k)) := by
      rw [Real.log_mul (by linarith) (by norm_num), Real.log_pow]
      have h1 : Real.log 2 + Real.log (1 + ε') ≤ ((2 ^ k : ℕ) : ℝ) * Real.log (1 + ε') := by
        have h2 : Real.log 2 / Real.log (1 + ε') + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by
          push_cast; linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hlog_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hlog_pos)] at h3
        exact h3
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (M : ℝ) := by
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; dsimp [M]; push_cast; linarith
    · have hkpred : 2 ^ (k - 1) < M := by
        by_contra hge
        push Not at hge
        have : k ≤ k - 1 := Nat.clog_le_of_le_pow hge
        omega
      have h2k_nat : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have : 2 ^ k ≤ 2 * M := by omega
      exact_mod_cast this
  have hM_le : (M : ℝ) ≤ Real.log 2 / Real.log (1 + ε') + 3 := by
    dsimp [M]; push_cast
    have hnn : 0 ≤ Real.log 2 / Real.log (1 + ε') :=
      div_nonneg (Real.log_nonneg (by norm_num)) hlog_pos.le
    linarith [Nat.ceil_lt_add_one hnn]
  have hpow_up : (1 + ε') ^ (2 ^ k) ≤ 2 ^ 10 := by
    have hlog_le : Real.log ((1 + ε') ^ (2 ^ k)) ≤ Real.log ((2 : ℝ) ^ 10) := by
      rw [Real.log_pow, Real.log_pow]
      have h1 : ((2 ^ k : ℕ) : ℝ) * Real.log (1 + ε') ≤
          (2 * (Real.log 2 / Real.log (1 + ε') + 3)) * Real.log (1 + ε') := by
        have h2 : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (Real.log 2 / Real.log (1 + ε') + 3) := by
          push_cast; linarith
        exact mul_le_mul_of_nonneg_right h2 hlog_pos.le
      have h2 : (2 * (Real.log 2 / Real.log (1 + ε') + 3)) * Real.log (1 + ε') =
          2 * Real.log 2 + 6 * Real.log (1 + ε') := by
        field_simp [ne_of_gt hlog_pos]; ring
      have hlogε' : Real.log (1 + ε') ≤ Real.log 2 :=
        Real.log_le_log (by linarith) (by linarith)
      push_cast at h1 ⊢
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hk_bound : (k : ℝ) ≤ 10 + 2 * Real.log (1 / ε) := by
    have hM_up : (M : ℝ) ≤ 10 / ε := by
      have h1 : Real.log (1 + ε') ≥ ε' / 2 := half_mul_le_log_one_add hε'0 hε'1
      have h2 : Real.log 2 / Real.log (1 + ε') ≤ 1 / (ε' / 2) := by
        calc
          Real.log 2 / Real.log (1 + ε') ≤ 1 / Real.log (1 + ε') :=
            div_le_div_of_nonneg_right log_two_le_one hlog_pos.le
          _ ≤ 1 / (ε' / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      have h3 : 1 / (ε' / 2) = 6 / ε := by dsimp [ε']; field_simp [ne_of_gt hε0]; ring
      have h4 : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε0]; nlinarith
      have h5 : 6 / ε + 3 / ε ≤ 10 / ε := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hε0.le
      linarith [hM_le]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.cast_zero]
      have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
      linarith
    · have hkpred : 2 ^ (k - 1) < M := by
        by_contra hge; push Not at hge
        have : k ≤ k - 1 := Nat.clog_le_of_le_pow hge; omega
      have hltR : (2 : ℝ) ^ (k - 1) ≤ 10 / ε :=
        le_trans (by exact_mod_cast hkpred.le) hM_up
      have hlog := Real.log_le_log (by positivity) hltR
      rw [Real.log_pow, show (10 : ℝ) / ε = 10 * (1 / ε) by ring,
        Real.log_mul (by norm_num) (by positivity)] at hlog
      have hkm1 : ((k - 1 : ℕ) : ℝ) * (1 / 2) ≤ 4 + Real.log (1 / ε) := by
        have := half_le_log_two
        have hnn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [log_ten_le_four]
      have hkcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have : k = (k - 1) + 1 := by omega
        exact_mod_cast this
      linarith
  exact ⟨hpow_hi, hpow_up, hk_bound⟩

private theorem poly_halving_steps_bound {dF Δplus ε' : ℝ} {b : ℕ}
    (hpos : 0 < dF) (hle : dF ≤ Δplus) (hε'1 : ε' ≤ 1) (hb_pos : 1 ≤ b)
    (hΔ₀_up : dF ≤ (1 + ε') * (Δplus / (2 : ℝ) ^ (b - 1))) :
    ((b + 1 : ℕ) : ℝ) ≤ 4 + 2 * Real.log (Δplus / dF) := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  have h2b1 : (2 : ℝ) ^ (b - 1) ≤ 2 * (Δplus / dF) := by
    have h1 := hΔ₀_up
    rw [show (1 + ε') * (Δplus / (2 : ℝ) ^ (b - 1)) =
      (1 + ε') * Δplus / (2 : ℝ) ^ (b - 1) by ring,
      le_div_iff₀ (by positivity)] at h1
    have h2 : (2 : ℝ) ^ (b - 1) * dF ≤ 2 * Δplus := by nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    exact h2
  have hlog := Real.log_le_log (by positivity) h2b1
  rw [Real.log_pow, Real.log_mul (by norm_num) (div_pos hΔp hpos).ne'] at hlog
  have hbm1 : ((b - 1 : ℕ) : ℝ) * (1 / 2) ≤ Real.log 2 + Real.log (Δplus / dF) := by
    have := half_le_log_two
    have hnn : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hbcast : ((b + 1 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) + 2 := by
    have : b + 1 = (b - 1) + 2 := by omega
    exact_mod_cast this
  linarith [log_two_le_one]

private theorem poly_combine_time {d : ℕ} (hd : 1 ≤ d) {c nm Δplus dF ε scanT binT : ℝ}
    {b k : ℕ} (hc : 1 ≤ c) (hnm : 2 ≤ nm) (hpos : 0 < dF) (hle : dF ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ 4 + 2 * Real.log (Δplus / dF))
    (hk : (k : ℝ) ≤ 10 + 2 * Real.log (1 / ε))
    (hscan : scanT ≤ ((b + 1 : ℕ) : ℝ) * (5 * (10000 * (d : ℝ) * c * (nm / (ε / 3)))))
    (hbin : binT ≤ (k : ℝ) * (Nat.ceil ((10000 * (d : ℝ) * c * (nm / (ε / 3))) * (1 + 2 ^ 11)) :
      ℝ)) :
    scanT + binT ≤ (10 : ℝ) ^ 9 * (d : ℝ) * c * (nm / ε) * (1 + Real.log (Δplus / (ε * dF))) := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  set ε' := ε / 3
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' ≤ 1 := by dsimp [ε']; linarith
  set unitCost : ℝ := 10000 * (d : ℝ) * c * (nm / ε')
  have hu_nn : 0 ≤ unitCost := by dsimp [unitCost]; positivity
  have hu1 : 1 ≤ unitCost := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h3 : (1 : ℝ) ≤ nm / ε' := (one_le_div hε'0).mpr (by linarith)
    have h4 : (1 : ℝ) ≤ (d : ℝ) * c := by nlinarith
    have h5 : (1 : ℝ) ≤ (d : ℝ) * c * (nm / ε') := by nlinarith
    dsimp only [unitCost]; linarith
  have hTbin_le : (Nat.ceil (unitCost * (1 + 2 ^ 11)) : ℝ) ≤ 3000 * unitCost := by
    have hnn : 0 ≤ unitCost * (1 + 2 ^ 11) := by linarith
    have hceil := (Nat.ceil_lt_add_one hnn).le
    linarith
  have hbin_time : binT ≤ (k : ℝ) * (3000 * unitCost) :=
    le_trans hbin (mul_le_mul_of_nonneg_left hTbin_le (Nat.cast_nonneg k))
  have hlog_split : Real.log (Δplus / (ε * dF)) = Real.log (Δplus / dF) + Real.log (1 / ε) := by
    have hEq : Δplus / (ε * dF) = (Δplus / dF) * (1 / ε) := by
      field_simp [ne_of_gt hε0, ne_of_gt hpos]
    rw [hEq, Real.log_mul (div_pos hΔp hpos).ne' (by positivity)]
  have hlog1_nn : 0 ≤ Real.log (Δplus / dF) := Real.log_nonneg ((one_le_div hpos).mpr hle)
  have hlog2_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hunit_eq : unitCost = 30000 * (d : ℝ) * c * (nm / ε) := by dsimp [unitCost, ε']; ring
  rw [hlog_split]
  have htot : scanT + binT ≤
      (30020 + 6010 * (Real.log (Δplus / dF) + Real.log (1 / ε))) * unitCost := by
    nlinarith
  have hfinal : (30020 + 6010 * (Real.log (Δplus / dF) + Real.log (1 / ε))) * unitCost ≤
      (10 : ℝ) ^ 9 * (d : ℝ) * c * (nm / ε) * (1 + (Real.log (Δplus / dF) + Real.log (1 / ε))) := by
    rw [hunit_eq]
    have hbase : 0 ≤ (d : ℝ) * c * (nm / ε) := by positivity
    nlinarith
  exact le_trans htot hfinal

/-- **Lemma 7 (`lemm:with_polynomial_estimate`, `main.tex` L516–537)**: Algorithm 1 computes a value
`Δ` with `d_F(P, Q) ≤ Δ < (1 + ε) * d_F(P, Q) < (1 + ε)^2 * d_F(P, Q)` in
`O(d * c * ((n + m) / ε) * (1 + log (Δ⁺ / (ε * d_F(P, Q)))))` Real-RAM operations whenever either
`P` or `Q` is `c`-packed (`c ≥ 1`). -/
theorem lemm_with_polynomial_estimate {d : ℕ} (hd : 1 ≤ d) {P Q : PolygonalCurve d}
    {c Δplus ε : ℝ} (hc : 1 ≤ c) (hPQ : IsPacked P c ∨ IsPacked Q c)
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := approxFrechetPolynomialM P Q Δplus ε hpos hle hε0
    frechetDist P Q ≤ res.ret ∧
      res.ret < (1 + ε) * frechetDist P Q ∧
      res.ret < (1 + ε) ^ 2 * frechetDist P Q ∧
      (res.time : ℝ) ≤
        (10 : ℝ) ^ 9 * (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
          (1 + Real.log (Δplus / (ε * frechetDist P Q))) := by
  intro res
  set ε' := ε / 3
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' ≤ 1 := by dsimp [ε']; linarith
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  set scanStep : ℕ → TimeM ℕ (Option PUnit) := fun b => do
    let ok ← approxDeciderM P Q (Δplus / (2 : ℝ) ^ b) ε'
    pure (if ok then none else some PUnit.unit)
  have hex : ∃ b, (scanStep b).ret.isSome := by
    obtain ⟨b, hb⟩ := exists_halving_stop P Q hpos hle hε'0
    exact ⟨b, by simp [scanStep, hb]⟩
  set scanRes := searchUntilSomeM scanStep hex
  have hscan := searchUntilSomeM_spec scanStep hex
  dsimp only at hscan
  set b := scanRes.ret.1
  have hb_false : (approxDeciderM P Q (Δplus / (2 : ℝ) ^ b) ε').ret = false := by
    have h1 := hscan.1
    simp only [scanStep, TimeM.ret_bind, TimeM.ret_pure] at h1
    cases hok : (approxDeciderM P Q (Δplus / (2 : ℝ) ^ b) ε').ret
    · rfl
    · rw [hok] at h1; simp at h1
  have hprev_true : ∀ j < b, (approxDeciderM P Q (Δplus / (2 : ℝ) ^ j) ε').ret = true := by
    intro j hj
    have h1 := hscan.2.1 j hj
    simp only [scanStep, TimeM.ret_bind, TimeM.ret_pure] at h1
    cases hok : (approxDeciderM P Q (Δplus / (2 : ℝ) ^ j) ε').ret
    · rw [hok] at h1; simp at h1
    · rfl
  have hb_pos : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero, div_one] at hb_false
    have hlt := (approxDeciderM_sound P Q hΔp hε'0).2 hb_false
    linarith
  set Δ₀ := Δplus / (2 : ℝ) ^ (b - 1)
  have hΔ₀_pos : 0 < Δ₀ := div_pos hΔp (by positivity)
  have hΔ₀_true : (approxDeciderM P Q Δ₀ ε').ret = true := hprev_true (b - 1) (by omega)
  have hΔ₀_up : frechetDist P Q ≤ (1 + ε') * Δ₀ :=
    (approxDeciderM_sound P Q hΔ₀_pos hε'0).1 hΔ₀_true
  have hΔ₀_half : Δ₀ / 2 < frechetDist P Q := by
    have hEq : Δ₀ / 2 = Δplus / (2 : ℝ) ^ b := by
      dsimp [Δ₀]
      have hbEq : b = (b - 1) + 1 := by omega
      conv_rhs => rw [hbEq, pow_succ]
      ring
    rw [hEq]
    exact (approxDeciderM_sound P Q (div_pos hΔp (by positivity)) hε'0).2 hb_false
  set M := Nat.ceil (Real.log 2 / Real.log (1 + ε')) + 2
  set k := Nat.clog 2 M
  have hgrid := poly_grid_bounds hε0 hε1
  dsimp only at hgrid
  have hpow_hi : (1 + ε') * 2 ≤ (1 + ε') ^ (2 ^ k) := hgrid.1
  have hpow_up : (1 + ε') ^ (2 ^ k) ≤ 2 ^ 10 := hgrid.2.1
  have hk_bound : (k : ℝ) ≤ 10 + 2 * Real.log (1 / ε) := hgrid.2.2
  have hhi_false : (approxDeciderM P Q (Δ₀ / (1 + ε') ^ (2 ^ k)) ε').ret = false := by
    cases h : (approxDeciderM P Q (Δ₀ / (1 + ε') ^ (2 ^ k)) ε').ret with
    | false => rfl
    | true =>
      exfalso
      have hs := (approxDeciderM_sound P Q (div_pos hΔ₀_pos (by positivity)) hε'0).1 h
      have hle2 : (1 + ε') * (Δ₀ / (1 + ε') ^ (2 ^ k)) ≤ Δ₀ / 2 := by
        rw [show (1 + ε') * (Δ₀ / (1 + ε') ^ (2 ^ k)) =
          ((1 + ε') * Δ₀) / (1 + ε') ^ (2 ^ k) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  set unitCost : ℝ :=
    10000 * (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε')
  set Tbin : ℕ := Nat.ceil (unitCost * (1 + 2 ^ 11))
  have hbin := binSearchPow2M_spec (fun i => approxDeciderM P Q (Δ₀ / (1 + ε') ^ i) ε') Tbin k 0
    (by simpa [pow_zero, div_one] using hΔ₀_true)
    (by simpa [zero_add] using hhi_false)
    (fun i _ hi => by
      have hΔi_pos : 0 < Δ₀ / (1 + ε') ^ i := div_pos hΔ₀_pos (by positivity)
      have ht := approxDeciderM_time_le hd hc hPQ hΔi_pos hε'0 hε'1
      have hpow_i : (1 + ε') ^ i ≤ 2 ^ 10 :=
        le_trans (pow_le_pow_right₀ (by linarith) (by omega : i ≤ 2 ^ k)) hpow_up
      have hα_i : frechetDist P Q / (Δ₀ / (1 + ε') ^ i) ≤ 2 ^ 11 := by
        rw [div_div_eq_mul_div, div_le_iff₀ hΔ₀_pos]
        nlinarith [hΔ₀_up, hpow_i]
      have ht2 : ((approxDeciderM P Q (Δ₀ / (1 + ε') ^ i) ε').time : ℝ) ≤
          unitCost * (1 + 2 ^ 11) := by
        have hEq : 10000 * (d : ℝ) * c * ((1 + frechetDist P Q / (Δ₀ / (1 + ε') ^ i)) / ε') *
            ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) =
            unitCost * (1 + frechetDist P Q / (Δ₀ / (1 + ε') ^ i)) := by
          dsimp [unitCost]; ring
        rw [hEq] at ht
        have hu_nn : 0 ≤ unitCost := by dsimp [unitCost]; positivity
        nlinarith
      exact Nat.cast_le.mp (le_trans ht2 (Nat.le_ceil _)))
  dsimp only at hbin
  set lo := (binSearchPow2M (fun i => approxDeciderM P Q (Δ₀ / (1 + ε') ^ i) ε') k 0).ret
  have hres_ret : res.ret = (1 + ε') * (Δ₀ / (1 + ε') ^ lo) := by
    simp only [res, approxFrechetPolynomialM, TimeM.ret_bind, TimeM.ret_pure]
    rfl
  have hlo_low : frechetDist P Q ≤ (1 + ε') * (Δ₀ / (1 + ε') ^ lo) :=
    (approxDeciderM_sound P Q (div_pos hΔ₀_pos (by positivity)) hε'0).1 hbin.2.2.1
  have hlo_hi : Δ₀ / (1 + ε') ^ (lo + 1) < frechetDist P Q :=
    (approxDeciderM_sound P Q (div_pos hΔ₀_pos (by positivity)) hε'0).2 hbin.2.2.2.1
  have happrox1 : (1 + ε') * (Δ₀ / (1 + ε') ^ lo) < (1 + ε) * frechetDist P Q := by
    have hEq : (1 + ε') * (Δ₀ / (1 + ε') ^ lo) =
        (1 + ε') ^ 2 * (Δ₀ / (1 + ε') ^ (lo + 1)) := by
      rw [pow_succ]; field_simp [ne_of_gt (by linarith : 0 < 1 + ε')]; ring
    rw [hEq]
    have hsq := one_add_div_three_sq_le hε0 hε1
    have h1 : (1 + ε') ^ 2 * (Δ₀ / (1 + ε') ^ (lo + 1)) < (1 + ε') ^ 2 * frechetDist P Q :=
      mul_lt_mul_of_pos_left hlo_hi (by positivity)
    have h2 : (1 + ε') ^ 2 * frechetDist P Q ≤ (1 + ε) * frechetDist P Q :=
      mul_le_mul_of_nonneg_right hsq hpos.le
    exact lt_of_lt_of_le h1 h2
  have happrox2 : (1 + ε') * (Δ₀ / (1 + ε') ^ lo) < (1 + ε) ^ 2 * frechetDist P Q := by
    have : (1 + ε) * frechetDist P Q ≤ (1 + ε) ^ 2 * frechetDist P Q := by nlinarith
    exact lt_of_lt_of_le happrox1 this
  refine ⟨hres_ret ▸ hlo_low, hres_ret ▸ happrox1, hres_ret ▸ happrox2, ?_⟩
  have hres_time : res.time = scanRes.time +
      (binSearchPow2M (fun i => approxDeciderM P Q (Δ₀ / (1 + ε') ^ i) ε') k 0).time := by
    simp only [res, approxFrechetPolynomialM, TimeM.time_bind, TimeM.time_pure, add_zero]
    rfl
  have hscan_time : (scanRes.time : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * (5 * unitCost) := by
    rw [hscan.2.2, Nat.cast_sum]
    calc
      ∑ j ∈ Finset.range (b + 1), ((scanStep j).time : ℝ)
          ≤ ∑ _j ∈ Finset.range (b + 1), (5 * unitCost) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [scanStep, TimeM.time_bind, TimeM.time_pure, add_zero]
            have ht := approxDeciderM_time_le hd hc hPQ
              (Δ := Δplus / (2 : ℝ) ^ j) (div_pos hΔp (by positivity)) hε'0 hε'1
            have hEq : 10000 * (d : ℝ) * c *
                ((1 + frechetDist P Q / (Δplus / (2 : ℝ) ^ j)) / ε') *
                ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) =
                unitCost * (1 + frechetDist P Q / (Δplus / (2 : ℝ) ^ j)) := by
              dsimp [unitCost]; ring
            rw [hEq] at ht
            have hαj : frechetDist P Q / (Δplus / (2 : ℝ) ^ j) ≤ 4 := by
              have hpow : (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ (b - 1) := by
                have h1 : j ≤ (b - 1) + 1 := by omega
                calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((b - 1) + 1) :=
                      pow_le_pow_right₀ (by norm_num) h1
                  _ = 2 * (2 : ℝ) ^ (b - 1) := by rw [pow_succ]; ring
              rw [div_div_eq_mul_div, div_le_iff₀ hΔp]
              have h1 : frechetDist P Q ≤ (1 + ε') * (Δplus / (2 : ℝ) ^ (b - 1)) := hΔ₀_up
              rw [show (1 + ε') * (Δplus / (2 : ℝ) ^ (b - 1)) =
                (1 + ε') * Δplus / (2 : ℝ) ^ (b - 1) by ring,
                le_div_iff₀ (by positivity)] at h1
              nlinarith [hpow]
            have hu_nn : 0 ≤ unitCost := by dsimp [unitCost]; positivity
            nlinarith
      _ = ((b + 1 : ℕ) : ℝ) * (5 * unitCost) := by simp
  have hb_bound := poly_halving_steps_bound hpos hle hε'1 hb_pos hΔ₀_up
  have hnm2 : (2 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by
    have hP := P.numVertices_pos; have hQ := Q.numVertices_pos
    exact_mod_cast Nat.add_le_add hP hQ
  have hbin_cast :
      ((binSearchPow2M (fun i => approxDeciderM P Q (Δ₀ / (1 + ε') ^ i) ε') k 0).time : ℝ) ≤
        (k : ℝ) * (Tbin : ℝ) := by exact_mod_cast hbin.2.2.2.2
  rw [hres_time, Nat.cast_add]
  exact poly_combine_time hd hc hnm2 hpos hle hε0 hε1 hb_bound hk_bound hscan_time hbin_cast

/-! ### Section 4.2: Fallible Decider (Lemma 8), `RefineUpperBound` (Lemma 9), Theorem 1 & 3 -/

/-- Cell-exploration budget `K_{c'} = ⌈(1 + ε)^2 (27c' + 96c'/ε)(n + m)⌉` (`main.tex` L562/L697). -/
noncomputable def fallibleDeciderBudget {d : ℕ} (P Q : PolygonalCurve d) (ε c' : ℝ) : ℕ :=
  Nat.ceil ((1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)))

/-- Budgeted fuzzy decision oracle `FallibleDecider(P, Q, Δ, ε, c')` from Algorithm 2 (`main.tex`
lines 690–708). -/
noncomputable def fallibleDeciderM {d : ℕ} (P Q : PolygonalCurve d) (Δ ε c' : ℝ) :
    TimeM ℕ DeciderOutcome := do
  let S_P ← greedySimplificationM P ((ε / 4) * Δ)
  let S_Q ← greedySimplificationM Q ((ε / 4) * Δ)
  let B := fallibleDeciderBudget P Q ε c'
  exploreReachableM S_P S_Q ((1 + ε / 2) * Δ) (some B)

private theorem isPacked_mono {d : ℕ} {P : PolygonalCurve d} {c₁ c₂ : ℝ}
    (hle : c₁ ≤ c₂) (hP : IsPacked P c₁) : IsPacked P c₂ := by
  rw [isPacked_iff] at hP ⊢
  intro p r hr
  exact le_trans (hP p r hr) (mul_le_mul_of_nonneg_right hle hr.le)

private theorem fallibleDeciderM_sound {d : ℕ} (P Q : PolygonalCurve d) {Δ ε c' : ℝ}
    (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := fallibleDeciderM P Q Δ ε c'
    (res.ret = DeciderOutcome.yes → frechetDist P Q ≤ (1 + ε) * Δ) ∧
    (res.ret = DeciderOutcome.no → Δ < frechetDist P Q) ∧
    (res.ret = DeciderOutcome.timeout →
      (¬ IsPacked P c' ∧ ¬ IsPacked Q c') ∨ Δ < frechetDist P Q) := by
  intro res
  set μ := (ε / 4) * Δ
  set δ := (1 + ε / 2) * Δ
  have hμ : 0 < μ := by positivity
  have hδ : 0 ≤ δ := by positivity
  set S_P := greedySimplification P μ
  set S_Q := greedySimplification Q μ
  set B := fallibleDeciderBudget P Q ε c'
  have hP_close : frechetDist P S_P ≤ μ := greedySimplification_frechetDist_le P hμ
  have hQ_close : frechetDist Q S_Q ≤ μ := greedySimplification_frechetDist_le Q hμ
  have hsound := exploreReachableM_sound S_P S_Q hδ (some B)
  have hret_eq : res.ret = (exploreReachableM S_P S_Q δ (some B)).ret := by
    simp [res, fallibleDeciderM, greedySimplificationM_ret, S_P, S_Q, μ, δ, B]
  refine ⟨?_, ?_, ?_⟩
  · intro hyes
    rw [hret_eq] at hyes
    rw [hyes] at hsound
    calc
      frechetDist P Q ≤ frechetDist P S_P + frechetDist S_P Q := frechetDist_triangle P S_P Q
      _ ≤ frechetDist P S_P + (frechetDist S_P S_Q + frechetDist S_Q Q) :=
        add_le_add le_rfl (frechetDist_triangle S_P S_Q Q)
      _ ≤ μ + (δ + μ) := by rw [frechetDist_symm S_Q Q]; linarith
      _ = (1 + ε) * Δ := by dsimp [μ, δ]; ring
  · intro hno
    rw [hret_eq] at hno
    rw [hno] at hsound
    have htri : frechetDist S_P S_Q ≤ frechetDist P Q + 2 * μ := by
      calc
        frechetDist S_P S_Q ≤ frechetDist S_P P + frechetDist P S_Q :=
          frechetDist_triangle S_P P S_Q
        _ ≤ frechetDist S_P P + (frechetDist P Q + frechetDist Q S_Q) :=
          add_le_add le_rfl (frechetDist_triangle P Q S_Q)
        _ ≤ μ + (frechetDist P Q + μ) := by rw [frechetDist_symm S_P P]; linarith
        _ = frechetDist P Q + 2 * μ := by ring
    dsimp [μ, δ] at hsound htri
    linarith [show (1 + ε / 2) * Δ = Δ + 2 * (ε / 4 * Δ) by ring]
  · intro hto
    rw [hret_eq] at hto
    rw [hto] at hsound
    obtain ⟨B', hB', hlt⟩ := hsound
    cases hB'
    by_contra hnot
    push Not at hnot
    obtain ⟨hPQ, hle⟩ := hnot
    have hPQ' : IsPacked P c' ∨ IsPacked Q c' := by
      by_cases hP : IsPacked P c'
      · exact Or.inl hP
      · exact Or.inr (hPQ hP)
    have hc'nn : 0 ≤ c' := hPQ'.elim IsPacked.nonneg IsPacked.nonneg
    have hcells := symmetric_complexity_free_space hPQ' hΔ hε0 hε1
    dsimp only at hcells
    have hα : frechetDist P Q / Δ ≤ 1 := (div_le_one hΔ).mpr hle
    have hcoef : 27 * c' + 48 * c' * ((1 + frechetDist P Q / Δ) / ε) ≤
        (1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) := by
      have h1 : 48 * c' * ((1 + frechetDist P Q / Δ) / ε) ≤ 96 * c' / ε := by
        rw [show 96 * c' / ε = 48 * c' * (2 / ε) by ring]
        have hdiv : (1 + frechetDist P Q / Δ) / ε ≤ 2 / ε :=
          div_le_div_of_nonneg_right (by linarith) hε0.le
        exact mul_le_mul_of_nonneg_left hdiv (by linarith)
      have hsq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
      have hpos : 0 ≤ 27 * c' + 96 * c' / ε := by positivity
      nlinarith
    have hB_ge : (1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) *
        ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) ≤ (B : ℝ) := Nat.le_ceil _
    have hltR : (B : ℝ) < ((freeCells S_P S_Q δ).card : ℝ) := by exact_mod_cast hlt
    have hnm : (0 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by positivity
    nlinarith

/-- **Lemma 8 (`lem:fallible_decider`, `main.tex` L567–589)**: `FallibleDecider(P, Q, Δ, ε, c')`
runs in `O(d * c' * (n + m) / ε)` time; `.yes` implies `d_F(P, Q) ≤ (1 + ε)Δ`, `.no` implies
`d_F(P, Q) > Δ`, and `.timeout` implies neither `P` nor `Q` is `c'`-packed or `d_F(P, Q) > Δ`. -/
theorem lem_fallible_decider {d : ℕ} (hd : 1 ≤ d) (P Q : PolygonalCurve d) {Δ ε c' : ℝ}
    (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc' : 1 ≤ c') :
    let res := fallibleDeciderM P Q Δ ε c'
    (res.time : ℝ) ≤
      65000 * (d : ℝ) * c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) ∧
    (res.ret = DeciderOutcome.yes → frechetDist P Q ≤ (1 + ε) * Δ) ∧
    (res.ret = DeciderOutcome.no → Δ < frechetDist P Q) ∧
    (res.ret = DeciderOutcome.timeout →
      (¬ IsPacked P c' ∧ ¬ IsPacked Q c') ∨ Δ < frechetDist P Q) := by
  intro res
  have hs := fallibleDeciderM_sound P Q (c' := c') hΔ hε0 hε1
  refine ⟨?_, hs.1, hs.2.1, hs.2.2⟩
  set μ := (ε / 4) * Δ
  set δ := (1 + ε / 2) * Δ
  have hδ : 0 ≤ δ := by positivity
  set S_P := greedySimplification P μ
  set S_Q := greedySimplification Q μ
  set B := fallibleDeciderBudget P Q ε c'
  have hsimpP := greedySimplificationM_time_le P μ
  have hsimpQ := greedySimplificationM_time_le Q μ
  have hbfs := exploreReachableM_time_le_budget hd S_P S_Q hδ B
  have hSP_le : S_P.numVertices ≤ P.numVertices := greedySimplification_numVertices_le P μ
  have hSQ_le : S_Q.numVertices ≤ Q.numVertices := greedySimplification_numVertices_le Q μ
  have htime_nat : res.time ≤ 120 * d * B + 130 * d * (P.numVertices + Q.numVertices) := by
    simp only [res, fallibleDeciderM, TimeM.time_bind, greedySimplificationM_ret]
    have hPpos : 1 ≤ P.numVertices := P.numVertices_pos
    have hQpos : 1 ≤ Q.numVertices := Q.numVertices_pos
    nlinarith
  have hB_le : (B : ℝ) ≤ 493 * c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) := by
    have harg_nn : 0 ≤ (1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) *
        ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by positivity
    have hceil := (Nat.ceil_lt_add_one harg_nn).le
    have h27 : 27 * c' ≤ 27 * (c' / ε) := by
      rw [show 27 * (c' / ε) = 27 * c' / ε by ring, le_div_iff₀ hε0]; nlinarith
    have h123 : 27 * c' + 96 * c' / ε ≤ 123 * (c' / ε) := by
      rw [show 96 * c' / ε = 96 * (c' / ε) by ring]; linarith
    have h4 : (1 + ε) ^ 2 ≤ 4 := by nlinarith
    have h1_le : (1 : ℝ) ≤ c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) := by
      have h2 : (2 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by
        exact_mod_cast Nat.add_le_add P.numVertices_pos Q.numVertices_pos
      have h3 : (1 : ℝ) ≤ ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε := by
        rw [one_le_div hε0]; linarith
      nlinarith
    have hnm : (0 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by positivity
    have hEq : c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) =
        (c' / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by ring
    have hprod : (1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) ≤ 492 * (c' / ε) := by
      have hc'div : 0 ≤ c' / ε := by positivity
      have hsq : 0 ≤ (1 + ε) ^ 2 := by positivity
      nlinarith
    dsimp [B, fallibleDeciderBudget]
    nlinarith
  have hcast : (res.time : ℝ) ≤ 120 * (d : ℝ) * (B : ℝ) +
      130 * (d : ℝ) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
    exact_mod_cast htime_nat
  have hnm_le : (P.numVertices : ℝ) + (Q.numVertices : ℝ) ≤
      c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) := by
    have h1 : (1 : ℝ) ≤ c' / ε := by rw [one_le_div hε0]; linarith
    have hEq : c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) =
        (c' / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by ring
    rw [hEq]; nlinarith [Nat.cast_nonneg (α := ℝ) P.numVertices,
      Nat.cast_nonneg (α := ℝ) Q.numVertices]
  have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- Key non-timeout lemma for `RefineUpperBound` (`main.tex` L614–628): if `P` or `Q` is
`c'`-packed and `d_F(P, Q) ≤ (1 + ε)^2 * Δ`, then `FallibleDecider(P, Q, Δ, ε, c')` does not
report `.timeout`. -/
private theorem fallibleDeciderM_ne_timeout_of_sq {d : ℕ} (P Q : PolygonalCurve d) {Δ ε c' : ℝ}
    (hPQ : IsPacked P c' ∨ IsPacked Q c') (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hle : frechetDist P Q ≤ (1 + ε) ^ 2 * Δ) :
    (fallibleDeciderM P Q Δ ε c').ret ≠ DeciderOutcome.timeout := by
  intro hto
  set μ := (ε / 4) * Δ
  set δ := (1 + ε / 2) * Δ
  have hμ : 0 < μ := by positivity
  have hδ : 0 ≤ δ := by positivity
  set S_P := greedySimplification P μ
  set S_Q := greedySimplification Q μ
  set B := fallibleDeciderBudget P Q ε c'
  have hsound := exploreReachableM_sound S_P S_Q hδ (some B)
  have hret_eq : (fallibleDeciderM P Q Δ ε c').ret =
      (exploreReachableM S_P S_Q δ (some B)).ret := by
    simp [fallibleDeciderM, greedySimplificationM_ret, S_P, S_Q, μ, δ, B]
  rw [hret_eq] at hto
  rw [hto] at hsound
  obtain ⟨B', hB', hlt⟩ := hsound
  cases hB'
  have hcells := symmetric_complexity_free_space hPQ hΔ hε0 hε1
  dsimp only at hcells
  have hc'nn : 0 ≤ c' := hPQ.elim IsPacked.nonneg IsPacked.nonneg
  have hα : frechetDist P Q / Δ ≤ (1 + ε) ^ 2 := (div_le_iff₀ hΔ).mpr hle
  have h1sq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
  have hcoef : 27 * c' + 48 * c' * ((1 + frechetDist P Q / Δ) / ε) ≤
      (1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) := by
    have hdiv : (1 + frechetDist P Q / Δ) / ε ≤ (2 * (1 + ε) ^ 2) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε0.le
    have hmul : 48 * c' * ((1 + frechetDist P Q / Δ) / ε) ≤
        (1 + ε) ^ 2 * (96 * c' / ε) := by
      rw [show (1 + ε) ^ 2 * (96 * c' / ε) = 48 * c' * ((2 * (1 + ε) ^ 2) / ε) by ring]
      exact mul_le_mul_of_nonneg_left hdiv (by linarith)
    nlinarith
  have hB_ge : (1 + ε) ^ 2 * (27 * c' + 96 * c' / ε) *
      ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) ≤ (B : ℝ) := Nat.le_ceil _
  have hltR : (B : ℝ) < ((freeCells S_P S_Q δ).card : ℝ) := by exact_mod_cast hlt
  have hnm : (0 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by positivity
  nlinarith

private theorem exists_exp_scan_stop {d : ℕ} (P Q : PolygonalCurve d) {Δplus ε c' : ℝ}
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ b : ℕ, (fallibleDeciderM P Q (Δplus / (1 + ε) ^ (2 ^ b)) ε c').ret ≠
      DeciderOutcome.yes := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  obtain ⟨b, hb⟩ := exists_nat_gt (1 + Real.log (Δplus / frechetDist P Q) / Real.log (1 + ε))
  refine ⟨b, fun hyes => ?_⟩
  have h2b : (b : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
  have hgt : 1 + Real.log (Δplus / frechetDist P Q) / Real.log (1 + ε) < ((2 ^ b : ℕ) : ℝ) := by
    push_cast; exact lt_trans hb h2b
  have hlog_lt : Real.log ((1 + ε) * Δplus / frechetDist P Q) <
      Real.log ((1 + ε) ^ (2 ^ b)) := by
    rw [show (1 + ε) * Δplus / frechetDist P Q = (1 + ε) * (Δplus / frechetDist P Q) by ring,
      Real.log_mul (by linarith) (div_pos hΔp hpos).ne', Real.log_pow]
    have h1 := mul_lt_mul_of_pos_right hgt hlog_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hlog_pos)] at h1
    exact h1
  have hpow_gt : (1 + ε) * Δplus / frechetDist P Q < (1 + ε) ^ (2 ^ b) :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  have h1 : (1 + ε) * (Δplus / (1 + ε) ^ (2 ^ b)) < frechetDist P Q := by
    rw [show (1 + ε) * (Δplus / (1 + ε) ^ (2 ^ b)) =
      ((1 + ε) * Δplus) / (1 + ε) ^ (2 ^ b) by ring,
      div_lt_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hpos).mp hpow_gt
    linarith
  have hle_yes := (fallibleDeciderM_sound P Q (c' := c')
    (div_pos hΔp (by positivity)) hε0 hε1).1 hyes
  linarith

private noncomputable def refineScanStep {d : ℕ} (P Q : PolygonalCurve d)
    (Δplus ε c' : ℝ) (b : ℕ) : TimeM ℕ (Option PUnit) := do
  let out ← fallibleDeciderM P Q (Δplus / (1 + ε) ^ (2 ^ b)) ε c'
  pure (if out == DeciderOutcome.yes then none else some PUnit.unit)

private noncomputable def refinePred {d : ℕ} (P Q : PolygonalCurve d)
    (Δplus ε c' : ℝ) (i : ℕ) : TimeM ℕ Bool := do
  let out ← fallibleDeciderM P Q (Δplus / (1 + ε) ^ i) ε c'
  pure (out == DeciderOutcome.yes)

private theorem refineScanStep_exists {d : ℕ} (P Q : PolygonalCurve d) {Δplus ε c' : ℝ}
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ b, (refineScanStep P Q Δplus ε c' b).ret.isSome := by
  obtain ⟨b, hb⟩ := exists_exp_scan_stop P Q (c' := c') hpos hle hε0 hε1
  exact ⟨b, by simp [refineScanStep, hb]⟩

private theorem refinePred_stop_false {d : ℕ} (P Q : PolygonalCurve d)
    {Δplus ε c' : ℝ} (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (refinePred P Q Δplus ε c'
      (0 + 2 ^ (searchUntilSomeM (refineScanStep P Q Δplus ε c')
        (refineScanStep_exists P Q hpos hle hε0 hε1)).ret.1)).ret = false := by
  have h1 := (searchUntilSomeM_spec (refineScanStep P Q Δplus ε c')
    (refineScanStep_exists P Q hpos hle hε0 hε1)).1
  simp only [refineScanStep, TimeM.ret_bind, TimeM.ret_pure] at h1
  simp only [refinePred, TimeM.ret_bind, TimeM.ret_pure, zero_add, beq_eq_false_iff_ne]
  intro hyes
  rw [hyes] at h1
  simp at h1

/-- Single trial of `RefineUpperBound` for packedness guess `c'` (`main.tex` lines 677–684). -/
private noncomputable def refineTrialM {d : ℕ} (P Q : PolygonalCurve d)
    (Δplus ε c' : ℝ) (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : TimeM ℕ (Option ℝ) := do
  let r0 ← fallibleDeciderM P Q Δplus ε c'
  if r0 == DeciderOutcome.yes then
    let ⟨b, _⟩ ← searchUntilSomeM (refineScanStep P Q Δplus ε c')
      (refineScanStep_exists P Q hpos hle hε0 hε1)
    let lo ← binSearchPow2M (refinePred P Q Δplus ε c') b 0
    let rEnd ← fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c'
    if rEnd == DeciderOutcome.no then
      pure (some ((1 + ε) * (Δplus / (1 + ε) ^ lo)))
    else
      pure none
  else
    pure none

private theorem refineTrialM_correct {d : ℕ} (P Q : PolygonalCurve d)
    {Δplus ε c' Δout : ℝ} (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hret : (refineTrialM P Q Δplus ε c' hpos hle hε0 hε1).ret = some Δout) :
    frechetDist P Q ≤ Δout ∧ Δout < (1 + ε) ^ 2 * frechetDist P Q := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  unfold refineTrialM at hret
  simp only [TimeM.ret_bind] at hret
  split_ifs at hret with hr0
  · set b := (searchUntilSomeM (refineScanStep P Q Δplus ε c')
      (refineScanStep_exists P Q hpos hle hε0 hε1)).ret.1
    have hbin := binSearchPow2M_correct (refinePred P Q Δplus ε c') b 0
      (by simpa [refinePred, beq_iff_eq] using hr0)
      (refinePred_stop_false P Q (c' := c') hpos hle hε0 hε1)
    dsimp only at hbin
    set lo := (binSearchPow2M (refinePred P Q Δplus ε c') b 0).ret
    have hlo_yes : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ lo) ε c').ret = DeciderOutcome.yes := by
      have h1 := hbin.2.2.1
      simpa [refinePred, beq_iff_eq] using h1
    simp only [TimeM.ret_bind] at hret
    change ((if ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret ==
        DeciderOutcome.no) = true then
        pure (some ((1 + ε) * (Δplus / (1 + ε) ^ lo))) else pure none) :
        TimeM ℕ (Option ℝ)).ret = some Δout at hret
    split_ifs at hret with hrEnd
    · simp only [TimeM.ret_pure, Option.some.injEq] at hret
      subst hret
      have hno : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret =
          DeciderOutcome.no := by simpa [beq_iff_eq] using hrEnd
      have hlo_bound := (fallibleDeciderM_sound P Q (c' := c')
        (div_pos hΔp (by positivity)) hε0 hε1).1 hlo_yes
      have hhi_bound := (fallibleDeciderM_sound P Q (c' := c')
        (div_pos hΔp (by positivity)) hε0 hε1).2.1 hno
      refine ⟨hlo_bound, ?_⟩
      have hEq : (1 + ε) * (Δplus / (1 + ε) ^ lo) =
          (1 + ε) ^ 2 * (Δplus / (1 + ε) ^ (lo + 1)) := by
        rw [pow_succ]; field_simp [ne_of_gt (by linarith : 0 < 1 + ε)]; ring
      rw [hEq]
      exact mul_lt_mul_of_pos_left hhi_bound (by positivity)
    · simp at hret
  · simp at hret

private theorem refineTrialM_isSome_of_packed {d : ℕ} (P Q : PolygonalCurve d)
    {Δplus ε c' : ℝ} (hPQ : IsPacked P c' ∨ IsPacked Q c')
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (refineTrialM P Q Δplus ε c' hpos hle hε0 hε1).ret.isSome := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  have hr0_yes : (fallibleDeciderM P Q Δplus ε c').ret = DeciderOutcome.yes := by
    have hs := fallibleDeciderM_sound P Q (c' := c') hΔp hε0 hε1
    cases hr0 : (fallibleDeciderM P Q Δplus ε c').ret with
    | yes => rfl
    | no => linarith [hs.2.1 hr0]
    | timeout =>
      rcases hs.2.2 hr0 with ⟨hnP, hnQ⟩ | hgt
      · exact absurd hPQ (by tauto)
      · linarith
  unfold refineTrialM
  simp only [TimeM.ret_bind, hr0_yes, beq_self_eq_true, ↓reduceIte]
  set b := (searchUntilSomeM (refineScanStep P Q Δplus ε c')
    (refineScanStep_exists P Q hpos hle hε0 hε1)).ret.1
  have hbin := binSearchPow2M_correct (refinePred P Q Δplus ε c') b 0
    (by simp [refinePred, hr0_yes]) (refinePred_stop_false P Q (c' := c') hpos hle hε0 hε1)
  dsimp only at hbin
  set lo := (binSearchPow2M (refinePred P Q Δplus ε c') b 0).ret
  have hlo_yes : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ lo) ε c').ret = DeciderOutcome.yes := by
    simpa [refinePred, beq_iff_eq] using hbin.2.2.1
  have hlo1_neyes : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret ≠
      DeciderOutcome.yes := by
    have h1 := hbin.2.2.2
    simp only [refinePred, TimeM.ret_bind, TimeM.ret_pure, beq_eq_false_iff_ne] at h1
    exact h1
  have hlo_bound := (fallibleDeciderM_sound P Q (c' := c')
    (div_pos hΔp (by positivity)) hε0 hε1).1 hlo_yes
  have hsq_bound : frechetDist P Q ≤ (1 + ε) ^ 2 * (Δplus / (1 + ε) ^ (lo + 1)) := by
    have hEq : (1 + ε) * (Δplus / (1 + ε) ^ lo) =
        (1 + ε) ^ 2 * (Δplus / (1 + ε) ^ (lo + 1)) := by
      rw [pow_succ]; field_simp [ne_of_gt (by linarith : 0 < 1 + ε)]; ring
    linarith
  have hlo1_neto := fallibleDeciderM_ne_timeout_of_sq P Q hPQ
    (div_pos hΔp (by positivity)) hε0 hε1 hsq_bound
  have hlo1_no : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret =
      DeciderOutcome.no := by
    cases h : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret with
    | yes => exact absurd h hlo1_neyes
    | no => rfl
    | timeout => exact absurd h hlo1_neto
  simp [hlo1_no]

private theorem refineTrialM_time_le {d : ℕ} (hd : 1 ≤ d) (P Q : PolygonalCurve d)
    {Δplus ε c' : ℝ} (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc' : 1 ≤ c') :
    ((refineTrialM P Q Δplus ε c' hpos hle hε0 hε1).time : ℝ) ≤
      585000 * (d : ℝ) * c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
        (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q))) := by
  have hΔp : 0 < Δplus := lt_of_lt_of_le hpos hle
  set Tdec : ℝ := 65000 * (d : ℝ) * c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε)
  have hTdec_nn : 0 ≤ Tdec := by dsimp [Tdec]; positivity
  set Tnat : ℕ := Nat.floor Tdec
  have hTnat_le : (Tnat : ℝ) ≤ Tdec := Nat.floor_le hTdec_nn
  have hcall_le : ∀ {Δ : ℝ}, 0 < Δ → (fallibleDeciderM P Q Δ ε c').time ≤ Tnat := fun hΔ =>
    Nat.le_floor ((lem_fallible_decider hd P Q hΔ hε0 hε1 hc').1)
  have hlog_rat_nn : 0 ≤ Real.log (Δplus / frechetDist P Q) :=
    Real.log_nonneg ((one_le_div hpos).mpr hle)
  set L : ℝ := 1 + (1 / ε) * Real.log (Δplus / frechetDist P Q)
  have hL_ge : 1 ≤ L := by
    have hnn : 0 ≤ (1 / ε) * Real.log (Δplus / frechetDist P Q) := by positivity
    dsimp [L]; linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge
  unfold refineTrialM
  simp only [TimeM.time_bind]
  split_ifs with hr0
  · simp only [TimeM.time_bind]
    have hscan := searchUntilSomeM_spec (refineScanStep P Q Δplus ε c')
      (refineScanStep_exists P Q hpos hle hε0 hε1)
    dsimp only at hscan
    set b := (searchUntilSomeM (refineScanStep P Q Δplus ε c')
      (refineScanStep_exists P Q hpos hle hε0 hε1)).ret.1
    have hpred_time : ∀ i, 0 ≤ i → i ≤ 0 + 2 ^ b →
        (refinePred P Q Δplus ε c' i).time ≤ Tnat := fun i _ _ => by
      simp only [refinePred, TimeM.time_bind, TimeM.time_pure, add_zero]
      exact hcall_le (div_pos hΔp (by positivity))
    have hbin := binSearchPow2M_spec (refinePred P Q Δplus ε c') Tnat b 0
      (by simpa [refinePred, beq_iff_eq] using hr0)
      (refinePred_stop_false P Q (c' := c') hpos hle hε0 hε1) hpred_time
    dsimp only at hbin
    have hscan_time : (searchUntilSomeM (refineScanStep P Q Δplus ε c')
        (refineScanStep_exists P Q hpos hle hε0 hε1)).time ≤ (b + 1) * Tnat := by
      rw [hscan.2.2]
      calc
        ∑ j ∈ Finset.range (b + 1), (refineScanStep P Q Δplus ε c' j).time
            ≤ ∑ _j ∈ Finset.range (b + 1), Tnat := by
              refine Finset.sum_le_sum fun j _ => ?_
              simp only [refineScanStep, TimeM.time_bind, TimeM.time_pure, add_zero]
              exact hcall_le (div_pos hΔp (by positivity))
        _ = (b + 1) * Tnat := by simp
    set lo := (binSearchPow2M (refinePred P Q Δplus ε c') b 0).ret
    have htot_nat : (fallibleDeciderM P Q Δplus ε c').time +
        ((searchUntilSomeM (refineScanStep P Q Δplus ε c')
            (refineScanStep_exists P Q hpos hle hε0 hε1)).time +
          ((binSearchPow2M (refinePred P Q Δplus ε c') b 0).time +
            ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').time +
              (if ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret ==
                DeciderOutcome.no) = true then
                (pure (some ((1 + ε) * (Δplus / (1 + ε) ^ lo))) : TimeM ℕ (Option ℝ))
              else pure none).time))) ≤ (2 * b + 3) * Tnat := by
      have ht0 := hcall_le hΔp
      have htEnd := hcall_le (div_pos hΔp (by positivity : 0 < (1 + ε) ^ (lo + 1)))
      have htRet : (if ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret ==
          DeciderOutcome.no) = true then
          (pure (some ((1 + ε) * (Δplus / (1 + ε) ^ lo))) : TimeM ℕ (Option ℝ))
        else pure none).time = 0 := by split_ifs <;> simp
      have htBin := hbin.2.2.2.2
      nlinarith
    have hb_bound : (2 * (b : ℝ) + 3) ≤ 9 * (1 + Real.log L) := by
      by_cases hb0 : b = 0
      · rw [hb0, Nat.cast_zero]; linarith
      · have hprev := hscan.2.1 (b - 1) (by omega)
        simp only [refineScanStep, TimeM.ret_bind, TimeM.ret_pure] at hprev
        have hprev_yes : (fallibleDeciderM P Q (Δplus / (1 + ε) ^ (2 ^ (b - 1))) ε c').ret =
            DeciderOutcome.yes := by
          by_contra hne
          rw [beq_eq_false_iff_ne.mpr hne] at hprev
          simp at hprev
        have hprev_le := (fallibleDeciderM_sound P Q (c' := c')
          (div_pos hΔp (by positivity)) hε0 hε1).1 hprev_yes
        have hpow_le : (1 + ε) ^ (2 ^ (b - 1)) ≤ (1 + ε) * (Δplus / frechetDist P Q) := by
          have h1 : frechetDist P Q * (1 + ε) ^ (2 ^ (b - 1)) ≤ (1 + ε) * Δplus := by
            have := (le_div_iff₀ (by positivity : 0 < (1 + ε) ^ (2 ^ (b - 1)))).mp
              (by linarith [show (1 + ε) * (Δplus / (1 + ε) ^ (2 ^ (b - 1))) =
                ((1 + ε) * Δplus) / (1 + ε) ^ (2 ^ (b - 1)) by ring] :
                frechetDist P Q ≤ ((1 + ε) * Δplus) / (1 + ε) ^ (2 ^ (b - 1)))
            exact this
          rw [show (1 + ε) * (Δplus / frechetDist P Q) = ((1 + ε) * Δplus) / frechetDist P Q
            by ring, le_div_iff₀ hpos]
          linarith
        have hlog1 := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Real.log_mul (by linarith) (div_pos hΔp hpos).ne'] at hlog1
        have hlogε_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
        have h2b_le : (2 : ℝ) ^ (b - 1) ≤ 2 * L := by
          have h1 : ((2 ^ (b - 1) : ℕ) : ℝ) ≤
              1 + Real.log (Δplus / frechetDist P Q) / Real.log (1 + ε) := by
            have := (le_div_iff₀ hlogε_pos).mpr hlog1
            rw [add_div, div_self hlogε_pos.ne'] at this
            exact this
          have h2 : Real.log (Δplus / frechetDist P Q) / Real.log (1 + ε) ≤
              Real.log (Δplus / frechetDist P Q) / (ε / 2) :=
            div_le_div_of_nonneg_left hlog_rat_nn (by positivity) (half_mul_le_log_one_add hε0 hε1)
          have h3 : Real.log (Δplus / frechetDist P Q) / (ε / 2) =
              2 * ((1 / ε) * Real.log (Δplus / frechetDist P Q)) := by
            field_simp [ne_of_gt hε0]
          push_cast at h1
          dsimp [L]
          linarith
        have hlog2 := Real.log_le_log (by positivity) h2b_le
        rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog2
        have hbm1 : ((b - 1 : ℕ) : ℝ) * (1 / 2) ≤ 1 + Real.log L := by
          have := half_le_log_two
          have hnn : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [log_two_le_one]
        have hbcast : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by
          have : b = (b - 1) + 1 := by omega
          exact_mod_cast this
        linarith
    have hcast : (((fallibleDeciderM P Q Δplus ε c').time +
        ((searchUntilSomeM (refineScanStep P Q Δplus ε c')
            (refineScanStep_exists P Q hpos hle hε0 hε1)).time +
          ((binSearchPow2M (refinePred P Q Δplus ε c') b 0).time +
            ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').time +
              (if ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret ==
                DeciderOutcome.no) = true then
                (pure (some ((1 + ε) * (Δplus / (1 + ε) ^ lo))) : TimeM ℕ (Option ℝ))
              else pure none).time)))) : ℝ) ≤ (2 * (b : ℝ) + 3) * (Tnat : ℝ) := by
      exact_mod_cast htot_nat
    have hEq : 585000 * (d : ℝ) * c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) =
        9 * Tdec := by dsimp [Tdec]; ring
    rw [hEq]
    have hgoal_le : (((fallibleDeciderM P Q Δplus ε c').time +
        ((searchUntilSomeM (refineScanStep P Q Δplus ε c')
            (refineScanStep_exists P Q hpos hle hε0 hε1)).time +
          ((binSearchPow2M (refinePred P Q Δplus ε c') b 0).time +
            ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').time +
              (if ((fallibleDeciderM P Q (Δplus / (1 + ε) ^ (lo + 1)) ε c').ret ==
                DeciderOutcome.no) = true then
                (pure (some ((1 + ε) * (Δplus / (1 + ε) ^ lo))) : TimeM ℕ (Option ℝ))
              else pure none).time)))) : ℝ) ≤ 9 * Tdec * (1 + Real.log L) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Tnat]
    push_cast
    exact hgoal_le
  · simp only [TimeM.time_pure, add_zero]
    have h1 := (lem_fallible_decider hd P Q hΔp hε0 hε1 hc').1
    have hEq : 585000 * (d : ℝ) * c' * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) =
        9 * Tdec := by dsimp [Tdec]; ring
    rw [hEq]
    dsimp [Tdec] at h1 ⊢
    nlinarith

private theorem sum_two_pow_range (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => simp; norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Packedness-oblivious search procedure `RefineUpperBound(P, Q, Δ⁺, ε)` from Algorithm 2
(`main.tex` lines 673–687): doubles the packedness guess `c' = 2^k` starting at `1` without
receiving `c` as input, terminating unconditionally because every polygonal curve is
`(2 * numEdges + 1)`-packed (`PolygonalCurve.isPacked_self`). -/
noncomputable def refineUpperBoundM {d : ℕ} (P Q : PolygonalCurve d)
    (Δplus ε : ℝ) (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : TimeM ℕ ℝ := do
  let trialStep : ℕ → TimeM ℕ (Option ℝ) := fun k =>
    refineTrialM P Q Δplus ε ((2 : ℝ) ^ k) hpos hle hε0 hε1
  have hex : ∃ k, (trialStep k).ret.isSome := by
    refine ⟨2 * P.numEdges + 1, ?_⟩
    have hpacked : IsPacked P ((2 : ℝ) ^ (2 * P.numEdges + 1)) := by
      refine isPacked_mono ?_ (PolygonalCurve.isPacked_self P)
      have hlt : (2 * P.numEdges + 1 : ℕ) < 2 ^ (2 * P.numEdges + 1) := Nat.lt_two_pow_self
      have hle' : ((2 * P.numEdges + 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * P.numEdges + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt.le
      push_cast at hle'
      exact hle'
    exact refineTrialM_isSome_of_packed P Q (Or.inl hpacked) hpos hle hε0 hε1
  let ⟨_, Δout⟩ ← searchUntilSomeM trialStep hex
  pure Δout

/-- **Lemma 9 (`main.tex` L600–604)**: For polygonal curves `P, Q` (one of which is `c`-packed
for some unknown `c ≥ 1`), an upper bound `Δ⁺ ≥ d_F(P, Q) > 0`, and `ε ∈ (0, 1]`,
`RefineUpperBound(P, Q, Δ⁺, ε)` computes `Δ` with `d_F(P, Q) ≤ Δ < (1 + ε)^2 * d_F(P, Q)` in
`O(d * c * ((n + m) / ε) * (1 + log(1 + (1 / ε) * log(Δ⁺ / d_F(P, Q)))))` time. -/
theorem lem_refineUpperBound {d : ℕ} (hd : 1 ≤ d) {P Q : PolygonalCurve d} {c Δplus ε : ℝ}
    (hc : 1 ≤ c) (hPQ : IsPacked P c ∨ IsPacked Q c)
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := refineUpperBoundM P Q Δplus ε hpos hle hε0 hε1
    frechetDist P Q ≤ res.ret ∧
    res.ret < (1 + ε) ^ 2 * frechetDist P Q ∧
    (res.time : ℝ) ≤
      2400000 * (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
        (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q))) := by
  intro res
  set trialStep : ℕ → TimeM ℕ (Option ℝ) := fun k =>
    refineTrialM P Q Δplus ε ((2 : ℝ) ^ k) hpos hle hε0 hε1
  have hex : ∃ k, (trialStep k).ret.isSome := by
    refine ⟨2 * P.numEdges + 1, ?_⟩
    have hpacked : IsPacked P ((2 : ℝ) ^ (2 * P.numEdges + 1)) := by
      refine isPacked_mono ?_ (PolygonalCurve.isPacked_self P)
      have hlt : (2 * P.numEdges + 1 : ℕ) < 2 ^ (2 * P.numEdges + 1) := Nat.lt_two_pow_self
      have hle' : ((2 * P.numEdges + 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * P.numEdges + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt.le
      push_cast at hle'
      exact hle'
    exact refineTrialM_isSome_of_packed P Q (Or.inl hpacked) hpos hle hε0 hε1
  have hspec := searchUntilSomeM_spec trialStep hex
  dsimp only at hspec
  set kStar := (searchUntilSomeM trialStep hex).ret.1
  set Δout := (searchUntilSomeM trialStep hex).ret.2
  have hret_eq : res.ret = Δout := by
    simp [res, refineUpperBoundM, trialStep, Δout]
  have htime_eq : res.time = (searchUntilSomeM trialStep hex).time := by
    simp [res, refineUpperBoundM, trialStep]
  have hcorr := refineTrialM_correct P Q hpos hle hε0 hε1 hspec.1
  refine ⟨hret_eq ▸ hcorr.1, hret_eq ▸ hcorr.2, ?_⟩
  rw [htime_eq, hspec.2.2, Nat.cast_sum]
  set factor : ℝ := 585000 * (d : ℝ) * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
    (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q)))
  have hlog_rat_nn : 0 ≤ Real.log (Δplus / frechetDist P Q) :=
    Real.log_nonneg ((one_le_div hpos).mpr hle)
  have hL_ge : 1 ≤ 1 + (1 / ε) * Real.log (Δplus / frechetDist P Q) := by
    have hnn : 0 ≤ (1 / ε) * Real.log (Δplus / frechetDist P Q) := by positivity
    linarith
  have hfactor_nn : 0 ≤ factor := by
    have hlog_nn : 0 ≤ Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q)) :=
      Real.log_nonneg hL_ge
    dsimp [factor]; positivity
  have hsum_le : ∑ j ∈ Finset.range (kStar + 1), ((trialStep j).time : ℝ) ≤
      (∑ j ∈ Finset.range (kStar + 1), (2 : ℝ) ^ j) * factor := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc' : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have ht := refineTrialM_time_le hd P Q hpos hle hε0 hε1 hc'
    calc
      ((trialStep j).time : ℝ) ≤ 585000 * (d : ℝ) * (2 : ℝ) ^ j *
          (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
          (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q))) := ht
      _ = (2 : ℝ) ^ j * factor := by dsimp [factor]; ring
  have hgeom : ∑ j ∈ Finset.range (kStar + 1), (2 : ℝ) ^ j ≤ 4 * c := by
    rw [sum_two_pow_range]
    by_cases hk0 : kStar = 0
    · rw [hk0]; norm_num; linarith
    · have hprev_none := hspec.2.1 (kStar - 1) (by omega)
      have hpow_lt : (2 : ℝ) ^ (kStar - 1) < c := by
        by_contra hge
        push Not at hge
        have hPQ' : IsPacked P ((2 : ℝ) ^ (kStar - 1)) ∨ IsPacked Q ((2 : ℝ) ^ (kStar - 1)) :=
          hPQ.elim (fun hP => Or.inl (isPacked_mono hge hP))
            (fun hQ => Or.inr (isPacked_mono hge hQ))
        have hsome := refineTrialM_isSome_of_packed P Q hPQ' hpos hle hε0 hε1
        rw [show (trialStep (kStar - 1)).ret = none from hprev_none] at hsome
        simp at hsome
      have hpow_eq : (2 : ℝ) ^ (kStar + 1) = 4 * (2 : ℝ) ^ (kStar - 1) := by
        have hk : kStar + 1 = (kStar - 1) + 2 := by omega
        rw [hk, pow_add]; ring
      linarith
  calc
    ∑ j ∈ Finset.range (kStar + 1), ((trialStep j).time : ℝ)
        ≤ (∑ j ∈ Finset.range (kStar + 1), (2 : ℝ) ^ j) * factor := hsum_le
    _ ≤ (4 * c) * factor := mul_le_mul_of_nonneg_right hgeom hfactor_nn
    _ ≤ 2400000 * (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
          (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q))) := by
        have h4 : (4 * c) * factor =
            2340000 * (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
              (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q))) := by
          dsimp [factor]; ring
        rw [h4]
        have hbase_nn : 0 ≤ (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
            (1 + Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q))) := by
          have hlog_nn : 0 ≤ Real.log (1 + (1 / ε) * Real.log (Δplus / frechetDist P Q)) :=
            Real.log_nonneg hL_ge
          positivity
        nlinarith

end Papers.arxiv_2508_10537
