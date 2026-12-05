module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05372.NonAdaptiveUpper
public import Papers.arxiv_2511_05372.AdaptiveUpper
public import Papers.arxiv_2511_05372.PhaseEstimation
public import Papers.arxiv_2511_05372.FarkasTrig
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Non-Adaptive Query Lower Bounds via Farkas's Lemma and Main Separations

This module completes the formalization of Sections 2.3 and 3.3 and assembles the headline
adaptive-vs-non-adaptive separation theorems of Noah Linden and Ronald de Wolf,
*Adaptive quantum phase estimation can be better than non-adaptive* (`arXiv:2511.05372`):

- `nonAdaptive_generalPhase_lower_bound`: via `Matrix.not_exists_nonneg_mulVec_eq_iff`
  (Farkas's lemma from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`) and
  `exists_farkas_dual_general`, every `NonAdaptiveAlgorithm (generalPhaseSet ℓ k) N W` achieving
  sufficiently small error `κ₀ > 0` requires `γ · 2^k < N` for any `γ < 2^ℓ / (2^ℓ + 1)`.
- `nonAdaptive_fourPhase_lower_bound`: specialized to `fourPhaseSet k` (`γ < 2 / 3`, Section 2.3).
- `nonAdaptive_generalPhase_lower_bound_tendsto` and `nonAdaptive_fourPhase_lower_bound_tendsto`:
  asymptotic `κ(k) → 0` formulations matching the `error probability o(1)` statements of
  Sections 2.3 and 3.3.
- `fourPhase_adaptive_vs_nonAdaptive_separation`,
  `generalPhase_adaptive_vs_nonAdaptive_separation`, and `separation_ratio_tendsto_two`: headline
  theorems showing adaptive factor `4/3` separation on `F_1` and factor `2 · 2^ℓ / (2^ℓ + 1) → 2`
  separation on `F_ℓ`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder BigOperators
open Cslib.Quantum Filter Topology

section NonAdaptiveLowerBounds

/-- **Section 3.3 (general non-adaptive query lower bound via Farkas's lemma)**: for every
`1 ≤ ℓ` and every `γ < 2^ℓ / (2^ℓ + 1)`, there exists an error threshold `κ₀ > 0` such that for
every `k ≥ 2ℓ + 1`, every finite workspace `W`, and every non-adaptive algorithm
`alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) N W` with worst-case error at most `κ₀`,
we have `γ · 2^k < N`. -/
theorem nonAdaptive_generalPhase_lower_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {γ : ℝ}
    (hγ : γ < (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {k N : ℕ} {W : Type*} [Fintype W] [DecidableEq W],
      2 * ℓ + 1 ≤ k →
      ∀ (alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) N W),
        alg.HasErrorAtMost κ₀ → γ * (2 : ℝ) ^ k < (N : ℝ) := by
  obtain ⟨κ₀, hκ₀, hdual⟩ := exists_farkas_dual_general hℓ hγ
  refine ⟨κ₀, hκ₀, ?_⟩
  intro k N W _ _ hk alg herr
  by_contra hle
  push Not at hle
  -- Primal nonnegative Hamming-weight distribution `b : Fin (N + 1) → ℝ`
  let b : Fin (N + 1) → ℝ := alg.hammingWeights
  have hb0 : 0 ≤ b := fun j ↦ alg.hammingWeights_nonneg j
  -- Cosine and sine inner product sums `εc r`, `εs r` for each phase pair
  -- `(r / 2^ℓ, r / 2^ℓ + (r + 1) / 2^k)`
  let εc : Fin (2 ^ ℓ) → ℝ := fun r ↦
    ∑ j : Fin (N + 1),
      Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (2 : ℝ) ^ k)) * b j
  let εs : Fin (2 ^ ℓ) → ℝ := fun r ↦
    ∑ j : Fin (N + 1),
      Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (2 : ℝ) ^ k)) * b j
  -- Bound `|εc r|, |εs r| ≤ 2 √κ₀` from POVM error on each phase pair
  have hε : ∀ r : Fin (2 ^ ℓ), |εc r| ≤ 2 * Real.sqrt κ₀ ∧ |εs r| ≤ 2 * Real.sqrt κ₀ := by
    intro r
    let φ₁ : generalPhaseSet ℓ k := ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩
    let φ₂ : generalPhaseSet ℓ k :=
      ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k, mem_generalPhaseSet_right r.2⟩
    have hne : φ₁ ≠ φ₂ := by
      intro h
      have hv := congr_arg Subtype.val h
      have hpos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
      dsimp [φ₁, φ₂] at hv
      linarith
    have hnorm_le : ‖inner ℂ (alg.finalState φ₁.1) (alg.finalState φ₂.1)‖ ≤ 2 * Real.sqrt κ₀ :=
      norm_inner_le_two_sqrt_of_povm_error alg.measurement (alg.norm_finalState φ₁.1)
        (alg.norm_finalState φ₂.1) hne
        (alg.prob_ge_of_hasErrorAtMost herr φ₁) (alg.prob_ge_of_hasErrorAtMost herr φ₂)
    have hinner := nonAdaptive_reduced_inner_eq alg φ₁.1 φ₂.1
    have hdiff : φ₂.1 - φ₁.1 = ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      dsimp [φ₁, φ₂]; ring
    rw [hdiff] at hinner
    have hre : (inner ℂ (alg.finalState φ₁.1) (alg.finalState φ₂.1)).re = εc r := by
      rw [hinner, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        phaseExp_re]
      rw [mul_comm]
      congr 2; ring
    have him : (inner ℂ (alg.finalState φ₁.1) (alg.finalState φ₂.1)).im = εs r := by
      rw [hinner, Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [b, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        phaseExp_im]
      rw [mul_comm]
      congr 2; ring
    refine ⟨?_, ?_⟩
    · rw [← hre]
      exact (Complex.abs_re_le_norm _).trans hnorm_le
    · rw [← him]
      exact (Complex.abs_im_le_norm _).trans hnorm_le
  -- Linear system matrix `A : Matrix (Option (Fin (2^ℓ) × Bool)) (Fin (N + 1)) ℝ` (eq. (18))
  let A : Matrix (Option (Fin (2 ^ ℓ) × Bool)) (Fin (N + 1)) ℝ :=
    Matrix.of fun row j ↦
      match row with
      | none => 1
      | some (r, false) =>
          Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (2 : ℝ) ^ k))
      | some (r, true) =>
          Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (2 : ℝ) ^ k))
  let E : Option (Fin (2 ^ ℓ) × Bool) → ℝ := fun row ↦
    match row with
    | none => 1
    | some (r, false) => εc r
    | some (r, true) => εs r
  have hAb : A *ᵥ b = E := by
    ext row
    cases row with
    | none =>
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, one_mul, E]
      exact alg.sum_hammingWeights
    | some p =>
      rcases p with ⟨r, s⟩
      cases s <;> simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, E, εc, εs]
  -- Exhibit Farkas dual vector `y` satisfying `0 ≤ y ᵥ* A` and `y ⬝ᵥ E < 0` (eq. (19))
  obtain ⟨y0, yc, ys, hnonneg, hneg⟩ := hdual εc εs hε
  let y : Option (Fin (2 ^ ℓ) × Bool) → ℝ := fun row ↦
    match row with
    | none => y0
    | some (r, false) => yc r
    | some (r, true) => ys r
  have hyA : 0 ≤ y ᵥ* A := by
    intro j
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx_Icc : (j.1 : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) γ := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ h2k_pos]
      have hj_le : (j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
      linarith
    have hval : (y ᵥ* A) j =
        y0 + ∑ r : Fin (2 ^ ℓ),
          (yc r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (2 : ℝ) ^ k)) +
            ys r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (2 : ℝ) ^ k))) := by
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_option, Fintype.sum_prod_type,
        Fintype.sum_bool, y, A, Matrix.of_apply, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hval]
    exact hnonneg _ hx_Icc
  have hyE : y ⬝ᵥ E < 0 := by
    have hval : y ⬝ᵥ E = y0 + ∑ r : Fin (2 ^ ℓ), (yc r * εc r + ys r * εs r) := by
      simp only [dotProduct, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, y, E,
        mul_one]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hval]
    exact hneg
  -- Apply Farkas's lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`)
  have hunsat : ¬ ∃ x : Fin (N + 1) → ℝ, 0 ≤ x ∧ A *ᵥ x = E :=
    (Matrix.not_exists_nonneg_mulVec_eq_iff A E).mpr ⟨y, hyA, hyE⟩
  exact hunsat ⟨b, hb0, hAb⟩

/-- **Section 2.3 (4-phase non-adaptive query lower bound)**: for every `γ < 2 / 3`, there exists
`κ₀ > 0` such that every non-adaptive algorithm identifying `fourPhaseSet k` (`3 ≤ k`) with
worst-case error at most `κ₀` uses strictly more than `γ · 2^k` parallel applications of `U_φ`. -/
theorem nonAdaptive_fourPhase_lower_bound {γ : ℝ} (hγ : γ < 2 / 3) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {k N : ℕ} {W : Type*} [Fintype W] [DecidableEq W],
      3 ≤ k →
      ∀ (alg : NonAdaptiveAlgorithm (fourPhaseSet k) N W),
        alg.HasErrorAtMost κ₀ → γ * (2 : ℝ) ^ k < (N : ℝ) := by
  have hγ' : γ < (2 : ℝ) ^ 1 / ((2 : ℝ) ^ 1 + 1) := by norm_num; exact hγ
  obtain ⟨κ₀, hκ₀, hlb⟩ := nonAdaptive_generalPhase_lower_bound (ℓ := 1) le_rfl hγ'
  refine ⟨κ₀, hκ₀, ?_⟩
  intro k N W _ _ hk alg herr
  have hF : fourPhaseSet k = generalPhaseSet 1 k := (generalPhaseSet_one_eq_fourPhaseSet k).symm
  have htr : ∀ {F₁ F₂ : Finset ℝ} (h : F₁ = F₂) (A : NonAdaptiveAlgorithm F₁ N W),
      A.HasErrorAtMost κ₀ → ∃ A' : NonAdaptiveAlgorithm F₂ N W, A'.HasErrorAtMost κ₀ := by
    rintro _ _ rfl A hA; exact ⟨A, hA⟩
  obtain ⟨alg', herr'⟩ := htr hF alg herr
  exact hlb (by omega) alg' herr'

/-- **Section 3.3 (asymptotic `o(1)` error lower bound for `F_ℓ`)**: for any family of non-adaptive
algorithms on `generalPhaseSet ℓ k` using `N k` queries with worst-case error `κ k → 0`, for every
`γ < 2^ℓ / (2^ℓ + 1)` we eventually have `γ · 2^k < N k`. -/
theorem nonAdaptive_generalPhase_lower_bound_tendsto.{u} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {N : ℕ → ℕ} {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (nhds 0))
    (halg : ∀ k : ℕ, 2 * ℓ + 1 ≤ k →
      ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
        (alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) (N k) W), alg.HasErrorAtMost (κ k))
    {γ : ℝ} (hγ : γ < (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)) :
    ∀ᶠ k in atTop, γ * (2 : ℝ) ^ k < (N k : ℝ) := by
  obtain ⟨κ₀, hκ₀, hlb⟩ := nonAdaptive_generalPhase_lower_bound hℓ hγ
  have hev1 : ∀ᶠ k in atTop, κ k < κ₀ := hκ.eventually (gt_mem_nhds hκ₀)
  have hev2 : ∀ᶠ k in atTop, 2 * ℓ + 1 ≤ k := eventually_ge_atTop (2 * ℓ + 1)
  filter_upwards [hev1, hev2] with k hkκ hk
  obtain ⟨W, instF, instD, alg, herr⟩ := halg k hk
  have herr' : alg.HasErrorAtMost κ₀ := by
    rw [NonAdaptiveAlgorithm.hasErrorAtMost_iff] at herr ⊢
    intro φ; exact le_trans (herr φ) (le_of_lt hkκ)
  exact hlb hk alg herr'

/-- **Section 2.3 (asymptotic `o(1)` error lower bound for `F_1`)**: any family of non-adaptive
algorithms distinguishing `fourPhaseSet k` with error `κ k → 0` eventually requires strictly more
than `γ · 2^k` queries for every `γ < 2 / 3`. -/
theorem nonAdaptive_fourPhase_lower_bound_tendsto.{u}
    {N : ℕ → ℕ} {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (nhds 0))
    (halg : ∀ k : ℕ, 3 ≤ k →
      ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
        (alg : NonAdaptiveAlgorithm (fourPhaseSet k) (N k) W), alg.HasErrorAtMost (κ k))
    {γ : ℝ} (hγ : γ < 2 / 3) :
    ∀ᶠ k in atTop, γ * (2 : ℝ) ^ k < (N k : ℝ) := by
  obtain ⟨κ₀, hκ₀, hlb⟩ := nonAdaptive_fourPhase_lower_bound hγ
  have hev1 : ∀ᶠ k in atTop, κ k < κ₀ := hκ.eventually (gt_mem_nhds hκ₀)
  have hev2 : ∀ᶠ k in atTop, 3 ≤ k := eventually_ge_atTop 3
  filter_upwards [hev1, hev2] with k hkκ hk
  obtain ⟨W, instF, instD, alg, herr⟩ := halg k hk
  have herr' : alg.HasErrorAtMost κ₀ := by
    rw [NonAdaptiveAlgorithm.hasErrorAtMost_iff] at herr ⊢
    intro φ; exact le_trans (herr φ) (le_of_lt hkκ)
  exact hlb hk alg herr'

end NonAdaptiveLowerBounds

section MainSeparationTheorems

/-- **Main Theorem 1 (Sections 1.3 & 2 — Factor `4/3` Separation on 4 Phases `F_1`)**:
for `fourPhaseSet k = {0, 2^{-k}, 1/2, 1/2 + 2^{-k+1}}` (`k ≥ 3`):
1. *Adaptive upper bound*: `1 + 2^{k-1}` queries suffice with error `≤ 64π² / 4^k`.
2. *Adaptive lower bound*: every adaptive protocol with error `κ ∈ [0, 1/2]` needs at least
   `(1/2 - (2/π) arcsin √κ) · 2^k` queries.
3. *Non-adaptive upper bound*: `nearestMultiple 1 k + 1` queries (with `|N - (2/3) 2^k| < 2`)
   suffice with error `≤ 512π² / 4^k`.
4. *Non-adaptive lower bound*: for every `γ < 2 / 3`, there exists `κ₀ > 0` such that every
   non-adaptive algorithm with error `≤ κ₀` requires strictly more than `γ · 2^k` queries. -/
theorem fourPhase_adaptive_vs_nonAdaptive_separation.{u} :
    (∀ {k : ℕ}, 3 ≤ k →
      ∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin 2)) (_ : ‖ψ₀‖ = 1)
        (P : AdaptiveProtocol (fourPhaseSet k) (Fin 2) (1 + 2 ^ (k - 1))),
        P.HasErrorAtMost ψ₀ (64 * Real.pi ^ 2 / (4 : ℝ) ^ k)) ∧
    (∀ {k N : ℕ} {W : Type u} [Fintype W] [DecidableEq W], 3 ≤ k →
      ∀ (P : AdaptiveProtocol (fourPhaseSet k) W N)
        {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (_ : ‖ψ₀‖ = 1)
        {κ : ℝ} (_ : 0 ≤ κ) (_ : κ ≤ 1 / 2) (_ : P.HasErrorAtMost ψ₀ κ),
        (1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ)) * (2 : ℝ) ^ k ≤ (N : ℝ)) ∧
    (∀ {k : ℕ}, 3 ≤ k →
      let N := nearestMultiple 1 k
      4 ∣ N ∧ |(N : ℝ) - (2 / 3 : ℝ) * (2 : ℝ) ^ k| < 2 ∧
      ∃ alg : NonAdaptiveAlgorithm (fourPhaseSet k) (N + 1) Unit,
        alg.HasErrorAtMost (512 * Real.pi ^ 2 / (4 : ℝ) ^ k)) ∧
    (∀ {γ : ℝ}, γ < 2 / 3 →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {k N : ℕ} {W : Type u} [Fintype W] [DecidableEq W], 3 ≤ k →
        ∀ (alg : NonAdaptiveAlgorithm (fourPhaseSet k) N W),
          alg.HasErrorAtMost κ₀ → γ * (2 : ℝ) ^ k < (N : ℝ)) := by
  refine ⟨fun hk ↦ adaptive_fourPhase_upper_bound hk, ?_,
    fun hk ↦ nonAdaptive_fourPhase_upper_bound hk, ?_⟩
  · intro k N W _ _ hk P ψ₀ hψ₀ κ hκ0 hκhalf herr
    have htr : ∀ {F₁ F₂ : Finset ℝ} (h : F₁ = F₂) (Q : AdaptiveProtocol F₁ W N),
        Q.HasErrorAtMost ψ₀ κ → ∃ Q' : AdaptiveProtocol F₂ W N, Q'.HasErrorAtMost ψ₀ κ := by
      rintro _ _ rfl Q hQ; exact ⟨Q, hQ⟩
    obtain ⟨P', herr'⟩ := htr (generalPhaseSet_one_eq_fourPhaseSet k).symm P herr
    exact adaptive_generalPhase_lower_bound (ℓ := 1) le_rfl (by omega) P' hψ₀ hκ0 hκhalf herr'
  · intro γ hγ
    obtain ⟨κ₀, hκ₀, hlb⟩ := nonAdaptive_fourPhase_lower_bound hγ
    exact ⟨κ₀, hκ₀, fun hk alg herr ↦ hlb hk alg herr⟩

/-- **Main Theorem 2 (Abstract, Sections 1.3 & 3 — Factor `2 · 2^ℓ / (2^ℓ + 1) → 2` Separation
on `F_ℓ`)**: for every `1 ≤ ℓ` and `2ℓ + 1 ≤ k`, the `2^{ℓ+1}`-phase set `generalPhaseSet ℓ k`
satisfies tight adaptive and non-adaptive query complexity bounds:
1. *Adaptive upper bound*: `(2^ℓ - 1) + 2^{k-1}` queries suffice with error `≤ 4π² · 2^{4ℓ} / 4^k`.
2. *Adaptive lower bound*: every adaptive protocol with error `κ ∈ [0, 1/2]` needs at least
   `(1/2 - (2/π) arcsin √κ) · 2^k` queries.
3. *Non-adaptive upper bound*: `(2^ℓ - 1) + nearestMultiple ℓ k` queries
   (with `|nearestMultiple ℓ k - (2^ℓ / (2^ℓ + 1)) 2^k| < 2^{2ℓ - 1}`) suffice with error
   `≤ 8π² · 2^{6ℓ} / 4^k`.
4. *Non-adaptive lower bound*: for every `γ < 2^ℓ / (2^ℓ + 1)`, there exists `κ₀ > 0` such that
   every non-adaptive algorithm with error `≤ κ₀` requires strictly more than `γ · 2^k` queries. -/
theorem generalPhase_adaptive_vs_nonAdaptive_separation.{u} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ {k : ℕ}, 2 * ℓ + 1 ≤ k →
      ∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin (2 ^ ℓ))) (_ : ‖ψ₀‖ = 1)
        (P : AdaptiveProtocol (generalPhaseSet ℓ k) (Fin (2 ^ ℓ)) ((2 ^ ℓ - 1) + 2 ^ (k - 1))),
        P.HasErrorAtMost ψ₀ (4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k)) ∧
    (∀ {k N : ℕ} {W : Type u} [Fintype W] [DecidableEq W], 2 * ℓ + 1 ≤ k →
      ∀ (P : AdaptiveProtocol (generalPhaseSet ℓ k) W N)
        {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (_ : ‖ψ₀‖ = 1)
        {κ : ℝ} (_ : 0 ≤ κ) (_ : κ ≤ 1 / 2) (_ : P.HasErrorAtMost ψ₀ κ),
        (1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ)) * (2 : ℝ) ^ k ≤ (N : ℝ)) ∧
    (∀ {k : ℕ}, 2 * ℓ + 1 ≤ k →
      ∃ alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) ((2 ^ ℓ - 1) + nearestMultiple ℓ k) Unit,
        alg.HasErrorAtMost (8 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k)) ∧
    (∀ {γ : ℝ}, γ < (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {k N : ℕ} {W : Type u} [Fintype W] [DecidableEq W], 2 * ℓ + 1 ≤ k →
        ∀ (alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) N W),
          alg.HasErrorAtMost κ₀ → γ * (2 : ℝ) ^ k < (N : ℝ)) := by
  refine ⟨fun hk ↦ adaptive_generalPhase_upper_bound hℓ hk, ?_,
    fun hk ↦ nonAdaptive_generalPhase_upper_bound hℓ hk, ?_⟩
  · intro k N W _ _ hk P ψ₀ hψ₀ κ hκ0 hκhalf herr
    exact adaptive_generalPhase_lower_bound hℓ hk P hψ₀ hκ0 hκhalf herr
  · intro γ hγ
    obtain ⟨κ₀, hκ₀, hlb⟩ := nonAdaptive_generalPhase_lower_bound hℓ hγ
    exact ⟨κ₀, hκ₀, fun hk alg herr ↦ hlb hk alg herr⟩

/-- The asymptotic separation ratio `((2^ℓ / (2^ℓ + 1)) / (1 / 2))` approaches `2` as `ℓ → ∞`
(Abstract & Section 1.3). -/
theorem separation_ratio_tendsto_two :
    Tendsto (fun ℓ : ℕ ↦ ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)) / (1 / 2 : ℝ)) atTop (nhds 2) := by
  have hrew : (fun ℓ : ℕ ↦ ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)) / (1 / 2 : ℝ)) =
      fun ℓ : ℕ ↦ 2 / (1 + ((2 : ℝ) ^ ℓ)⁻¹) := by
    funext ℓ
    have h1 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ ℓ + 1 ≠ 0 := by positivity
    field_simp
  rw [hrew]
  have hpow : Tendsto (fun ℓ : ℕ ↦ ((2 : ℝ) ^ ℓ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hden : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) + ((2 : ℝ) ^ ℓ)⁻¹) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hpow
  have hdiv : Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) / ((1 : ℝ) + ((2 : ℝ) ^ ℓ)⁻¹))
      atTop (nhds (2 / (1 + 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simpa using hdiv

end MainSeparationTheorems

section ConcreteNonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness on `F_1` (`k = 5`): `fourPhaseSet 5` has `4`
distinct exact 5-bit phases with `minPhaseGap = 1 / 32`, admits an explicit `17`-query adaptive
protocol, an explicit `21`-query non-adaptive algorithm, and a coherent adaptive circuit simulation
matching the adaptive protocol's outcome distribution. -/
theorem concrete_fourPhase_witness :
    (fourPhaseSet 5).card = 4 ∧
    minPhaseGap (fourPhaseSet 5) = 1 / 32 ∧
    (∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin 2)) (_ : ‖ψ₀‖ = 1)
      (P : AdaptiveProtocol (fourPhaseSet 5) (Fin 2) 17),
      P.HasErrorAtMost ψ₀ (64 * Real.pi ^ 2 / 1024) ∧
      ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W')
        (C : AdaptiveCircuit (fourPhaseSet 5) 17 W'),
        ∀ (φ : ℝ) (f : fourPhaseSet 5), C.outcomeProb φ f = P.outcomeProb φ ψ₀ f) ∧
    (∃ alg : NonAdaptiveAlgorithm (fourPhaseSet 5) (nearestMultiple 1 5 + 1) Unit,
      alg.HasErrorAtMost (512 * Real.pi ^ 2 / 1024)) := by
  have hF : generalPhaseSet 1 5 = fourPhaseSet 5 := generalPhaseSet_one_eq_fourPhaseSet 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hF, card_generalPhaseSet (by omega)]; norm_num
  · rw [← hF, minPhaseGap_generalPhaseSet le_rfl (by omega)]; norm_num
  · obtain ⟨ψ₀, hψ₀, P, herr⟩ := adaptive_fourPhase_upper_bound (k := 5) (by omega)
    obtain ⟨W', instF, instD, C, hC⟩ := P.exists_equivalent_circuit hψ₀
    refine ⟨ψ₀, hψ₀, P, ?_, W', instF, instD, C, hC⟩
    simpa [show (4 : ℝ) ^ 5 = 1024 by norm_num] using herr
  · obtain ⟨_, _, alg, herr⟩ := nonAdaptive_fourPhase_upper_bound (k := 5) (by omega)
    refine ⟨alg, ?_⟩
    simpa [show (4 : ℝ) ^ 5 = 1024 by norm_num] using herr

end ConcreteNonVacuityWitnesses

end Papers.arxiv_2511_05372
