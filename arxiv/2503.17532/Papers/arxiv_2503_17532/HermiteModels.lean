module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modeling of
   stochastic processes in $L_p(T)$ using orthogonal polynomials", arXiv:2503.17532,
   https://arxiv.org/abs/2503.17532, DOI: https://doi.org/10.13189/ujam.2014.020304. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17532.HermiteDecay

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis

/-!
# Hermite Exponential-Decay $L_p(0, T)$ Modeling Bounds and Errata Counterexamples

Formalizes the Parseval + Cauchy–Schwarz exponential-decay $L_p(0, T)$ modeling-error theorem
(Theorem 4) from Section 1.1 of Oleksandr Mokliachuk, *"Modeling of stochastic processes in
$L_p(T)$ using orthogonal polynomials"* (`arXiv:2503.17532v1`), together with compiling
counterexamples to all Section 1.1 source discrepancies and infinite-dimensional joint non-vacuity
witnesses for both repaired theorems, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17532.abs_tsum_pow_mul_basisCoeff_le`,
  `Papers.arxiv_2503_17532.hermiteCoeff_decay_bound`,
  `Papers.arxiv_2503_17532.sqrt_head_add_tail_le_corrected_base`,
  `Papers.arxiv_2503_17532.hermite_modelingError_decay_bound`: Parseval + Cauchy–Schwarz
  exponential-decay bound and repaired Theorem 4 $L_p(0, T)$ modeling-error inequality.
* `Papers.arxiv_2503_17532.paperHermiteFnEq176`,
  `Papers.arxiv_2503_17532.paperHermiteFnProof205`,
  `Papers.arxiv_2503_17532.paperHermiteFnEq176_norm_sq_ne_one`,
  `Papers.arxiv_2503_17532.paperHermiteFnEq176_inner_zero_two_ne_zero`,
  `Papers.arxiv_2503_17532.paperHermiteFnProof205_norm_sq_ne_one`,
  `Papers.arxiv_2503_17532.line235_bounded_mul_counterexample`,
  `Papers.arxiv_2503_17532.theorem3_missing_k0_counterexample`,
  `Papers.arxiv_2503_17532.theorem4_orthonormal_subPhi_decay_inconsistent`,
  `Papers.arxiv_2503_17532.line309_gfH2_counterexample`,
  `Papers.arxiv_2503_17532.theorem4_sub_aHat_counterexample`: compiling counterexamples for the
  Section 1.1 source discrepancies.
* `Papers.arxiv_2503_17532.theorem3_repaired_nonvacuous`,
  `Papers.arxiv_2503_17532.theorem4_repaired_nonvacuous`: infinite-dimensional joint
  non-vacuity witnesses for the repaired Theorems 3 and 4.

## Source correspondence

From `main.tex` (`arXiv:2503.17532v1`), Section 1.1: eq. (4)
(line 176), Theorem 3 (lines 186–235), and Theorem 4 (lines 285–338).

## Formalization Notes

* Eq. `\label{hermite_func}` (line 176) writes $\exp\{-\lambda^2/2\}$ instead of
  $\exp\{-\lambda^2/4\}$ alongside probabilists' Hermite polynomials; line 205 writes
  $1/\sqrt[4]{\pi}$ instead of $1/\sqrt[4]{2\pi}$; line 235 claims boundedness of $f$ implies
  boundedness of $\lambda \mapsto \lambda f(\lambda)$.
* Theorem 3 (lines 192–196) omits $k = 0$ from the finite sum in $c_N$, writes $\delta$ instead
  of $\delta^p$ in accuracy thresholds, and assumes $Z_f \in L^1(\mathbb{R})$ while using
  $Z_f \in L^2(\mathbb{R})$.
* Theorem 4 (lines 291–336) combines unit-variance orthonormal $\xi_k$ with $\tau_\varphi(\xi_k) =
  \tau\omega^k$ ($|\omega|<1$), states an incorrect generating-function formula $GF_{H^2}$ at line
  309, subtracts $\sum_{k=0}^N \tau\omega^k\hat{a}_k(t)$ inside $c_N$, and writes $\delta$
  instead of $\delta^p$.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_17532

/-! ### Parseval + Cauchy–Schwarz Decay Bound and Repaired Exponential-Decay Theorem -/

section ExponentialDecayBound

/-- Hilbert-space Cauchy–Schwarz + Parseval bound for exponentially weighted basis coefficients:
for $0 \le \omega < 1$, $\sum_{k=0}^\infty \omega^k |\langle g_k, v \rangle| \le
(1 - \omega^2)^{-1/2} \|v\|$. -/
theorem abs_tsum_pow_mul_basisCoeff_le {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1)
    (v : Lp ℝ 2 μ) :
    Summable (fun k : ℕ ↦ ω ^ k * |inner ℝ (g k) v|) ∧
      ∑' k : ℕ, ω ^ k * |inner ℝ (g k) v| ≤ (Real.sqrt (1 - ω ^ 2))⁻¹ * ‖v‖ := by
  have hω2_lt : ω ^ 2 < 1 := by nlinarith
  have h1w : 0 < 1 - ω ^ 2 := sub_pos.mpr hω2_lt
  have hgeom : HasSum (fun k : ℕ ↦ (ω ^ 2) ^ k) (1 - ω ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg ω) hω2_lt
  have hpars := g.hasSum_norm_sq_inner v
  have hfin_bound : ∀ s : Finset ℕ,
      ∑ k ∈ s, ω ^ k * |inner ℝ (g k) v| ≤ (Real.sqrt (1 - ω ^ 2))⁻¹ * ‖v‖ := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ ω ^ k) (fun k ↦ |inner ℝ (g k) v|)
    have hs1 : ∑ k ∈ s, (ω ^ k) ^ 2 ≤ (1 - ω ^ 2)⁻¹ := by
      simp_rw [fun k : ℕ ↦ show (ω ^ k) ^ 2 = (ω ^ 2) ^ k by rw [← pow_mul, mul_comm, pow_mul]]
      exact (hgeom.summable.sum_le_tsum s (fun _ _ ↦ by positivity)).trans_eq hgeom.tsum_eq
    have hs2 : ∑ k ∈ s, |inner ℝ (g k) v| ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using
        (hpars.summable.sum_le_tsum s (fun _ _ ↦ by positivity)).trans_eq hpars.tsum_eq
    have hprod : (∑ k ∈ s, ω ^ k * |inner ℝ (g k) v|) ^ 2 ≤
        ((Real.sqrt (1 - ω ^ 2))⁻¹ * ‖v‖) ^ 2 := by
      calc (∑ k ∈ s, ω ^ k * |inner ℝ (g k) v|) ^ 2
          ≤ (∑ k ∈ s, (ω ^ k) ^ 2) * ∑ k ∈ s, |inner ℝ (g k) v| ^ 2 := hcs
        _ ≤ (1 - ω ^ 2)⁻¹ * ‖v‖ ^ 2 :=
            mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = ((Real.sqrt (1 - ω ^ 2))⁻¹ * ‖v‖) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt h1w.le]
    exact (Real.le_sqrt_of_sq_le hprod).trans_eq
      (Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg v)))
  have hsum : Summable (fun k : ℕ ↦ ω ^ k * |inner ℝ (g k) v|) :=
    summable_of_sum_range_le (fun k ↦ by positivity) fun n ↦ hfin_bound (Finset.range n)
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

/-- Specialization of `abs_tsum_pow_mul_basisCoeff_le` to `hermiteCoeff`:
$\sum_{k=0}^\infty \omega^k |a_k(t)| \le (1 - \omega^2)^{-1/2} \sqrt{\int f(t, x)^2 dx}$. -/
theorem hermiteCoeff_decay_bound {f : ℝ → ℝ → ℝ} {t : ℝ} (ht : MemLp (f t) 2 volume)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) :
    Summable (fun k : ℕ ↦ ω ^ k * |hermiteCoeff f k t|) ∧
      ∑' k : ℕ, ω ^ k * |hermiteCoeff f k t| ≤
        (Real.sqrt (1 - ω ^ 2))⁻¹ * Real.sqrt (∫ x : ℝ, f t x ^ 2) := by
  obtain ⟨hsum, hle⟩ := abs_tsum_pow_mul_basisCoeff_le mokliachukHermiteHilbertBasis hω0 hω1
    (ht.toLp (f t))
  have hcon : (fun k : ℕ ↦ ω ^ k * |inner ℝ (mokliachukHermiteHilbertBasis k) (ht.toLp (f t))|) =
      fun k : ℕ ↦ ω ^ k * |hermiteCoeff f k t| := by
    ext k
    rw [coe_mokliachukHermiteHilbertBasis, ← hermiteCoeff_eq_inner ht k]
  have hnorm : ‖ht.toLp (f t)‖ = Real.sqrt (∫ x : ℝ, f t x ^ 2) := by
    have hsq : ‖ht.toLp (f t)‖ ^ 2 = ∫ x : ℝ, f t x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ht.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, pow_two]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hcon] at hsum hle
  rw [hnorm] at hle
  exact ⟨hsum, hle⟩

private lemma finset_sum_sq_le_sq_sum {s : Finset ℕ} {z : ℕ → ℝ} (hz : ∀ k ∈ s, 0 ≤ z k) :
    ∑ k ∈ s, z k ^ 2 ≤ (∑ k ∈ s, z k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ z a := hz a (Finset.mem_insert_self _ _)
    have hs0 : ∀ k ∈ s, 0 ≤ z k := fun k hk ↦ hz k (Finset.mem_insert_of_mem hk)
    have hsum0 : 0 ≤ ∑ k ∈ s, z k := Finset.sum_nonneg hs0
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih hs0]

/-- Nonnegativity and $\ell^2$-over-$\ell^1$ upper bound for the corrected integrand base in the
exponential-decay modeling theorem. -/
theorem sqrt_head_add_tail_le_corrected_base {f : ℝ → ℝ → ℝ} {aHat : ℕ → ℝ → ℝ} {t : ℝ}
    (ht : MemLp (f t) 2 volume) (N : ℕ) (τ : ℝ≥0) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) :
    let B : ℝ := (τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
      ∑ k ∈ Finset.range (N + 1),
        (τ : ℝ) * ω ^ k * (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)
    Summable (fun k : ℕ ↦ ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 *
        hermiteCoeff f (k + N + 1) t ^ 2) ∧
      0 ≤ B ∧
      Real.sqrt
        (∑ k ∈ Finset.range (N + 1),
            ((τ : ℝ) * ω ^ k) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
          ∑' k : ℕ, ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 *
            hermiteCoeff f (k + N + 1) t ^ 2) ≤ B := by
  intro B
  obtain ⟨hsum_abs, hle_abs⟩ := hermiteCoeff_decay_bound ht hω0 hω1
  let z : ℕ → ℝ := fun k ↦ (τ : ℝ) * ω ^ k *
    (if k ≤ N then approxError (hermiteCoeff f) aHat k t else |hermiteCoeff f k t|)
  have hz_nn : ∀ k : ℕ, 0 ≤ z k := fun k ↦ by
    dsimp only [z]
    split_ifs
    · exact mul_nonneg (by positivity) (approxError_nonneg _ _ _ _)
    · positivity
  have hsum_τ : Summable (fun k : ℕ ↦ (τ : ℝ) * ω ^ k * |hermiteCoeff f k t|) := by
    simpa only [mul_assoc] using hsum_abs.mul_left (τ : ℝ)
  have hsum_z : Summable z := by
    rw [← summable_nat_add_iff (N + 1)] at hsum_τ ⊢
    exact hsum_τ.congr fun k ↦ by
      have hnot : ¬ (k + (N + 1) ≤ N) := by omega
      simp [z, hnot]
  have hsum_z_sq : Summable (fun k : ℕ ↦ z k ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun M ↦
      (finset_sum_sq_le_sq_sum fun k _ ↦ hz_nn k).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hz_nn k)
          (hsum_z.sum_le_tsum (Finset.range M) fun k _ ↦ hz_nn k) 2)
  have hsum_tail_sq : Summable (fun k : ℕ ↦
      ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2) :=
    ((summable_nat_add_iff (N + 1)).2 hsum_z_sq).congr fun k ↦ by
      have hnot : ¬ (k + (N + 1) ≤ N) := by omega
      simp [z, hnot, mul_pow, sq_abs, add_assoc]
  have hsplit_z : ∑' k : ℕ, z k =
      ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * approxError (hermiteCoeff f) aHat k t +
        ∑' k : ℕ, (τ : ℝ) * ω ^ (k + N + 1) * |hermiteCoeff f (k + N + 1) t| := by
    rw [← hsum_z.sum_add_tsum_nat_add (N + 1)]
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp [z, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    · exact tsum_congr fun k ↦ by
        have hnot : ¬ (k + (N + 1) ≤ N) := by omega
        simp [z, hnot, add_assoc]
  have hsplit_abs : ∑' k : ℕ, (τ : ℝ) * ω ^ k * |hermiteCoeff f k t| =
      ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * |hermiteCoeff f k t| +
        ∑' k : ℕ, (τ : ℝ) * ω ^ (k + N + 1) * |hermiteCoeff f (k + N + 1) t| := by
    rw [← hsum_τ.sum_add_tsum_nat_add (N + 1)]
    congr 1
  have htsum_z_le_B : ∑' k : ℕ, z k ≤ B := by
    have h1 : ∑' k : ℕ, z k = ∑' k : ℕ, (τ : ℝ) * ω ^ k * |hermiteCoeff f k t| +
        ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|) := by
      rw [hsplit_z, hsplit_abs]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have h2 : ∑' k : ℕ, (τ : ℝ) * ω ^ k * |hermiteCoeff f k t| ≤
        (τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) := by
      rw [show (∑' k : ℕ, (τ : ℝ) * ω ^ k * |hermiteCoeff f k t|) =
        (τ : ℝ) * ∑' k : ℕ, ω ^ k * |hermiteCoeff f k t| by simp_rw [mul_assoc, tsum_mul_left],
        div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hle_abs τ.coe_nonneg
    rw [h1]
    exact add_le_add h2 le_rfl
  have hsplit_z_sq : ∑' k : ℕ, z k ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
          ((τ : ℝ) * ω ^ k) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
        ∑' k : ℕ, ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2 := by
    rw [← hsum_z_sq.sum_add_tsum_nat_add (N + 1)]
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp [z, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), mul_pow, approxError_sq, sq_abs]
    · exact tsum_congr fun k ↦ by
        have hnot : ¬ (k + (N + 1) ≤ N) := by omega
        simp [z, hnot, mul_pow, sq_abs, add_assoc]
  have h_l2_le_l1 : ∑' k : ℕ, z k ^ 2 ≤ (∑' k : ℕ, z k) ^ 2 :=
    hsum_z_sq.tsum_le_of_sum_le fun s ↦
      (finset_sum_sq_le_sq_sum fun k _ ↦ hz_nn k).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hz_nn k)
          (hsum_z.sum_le_tsum s fun k _ ↦ hz_nn k) 2)
  refine ⟨hsum_tail_sq, (tsum_nonneg hz_nn).trans htsum_z_le_B, ?_⟩
  rw [← hsplit_z_sq]
  exact ((Real.sqrt_le_sqrt h_l2_le_l1).trans_eq
    (Real.sqrt_sq (tsum_nonneg hz_nn))).trans htsum_z_le_B

/-- Repaired exponential-decay $L_p(0, T)$ modeling-error theorem for Hermite expansions:
replaces the inconsistent unit-variance-plus-decay assumptions by $0 \le \omega < 1$ and
`subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ ↑(τ * Real.toNNReal (ω ^ k))`, uses the nonnegative
corrected base in $c_N$, and scales accuracy thresholds by $\delta^p$. -/
theorem hermite_modelingError_decay_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (N : ℕ)
    {τ : ℝ≥0} {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) {X : ℝ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_sub : ∀ k : ℕ,
      subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞))
    {f : ℝ → ℝ → ℝ} {aHat : ℕ → ℝ → ℝ}
    (hexp : HasBasisExpansion P X (hermiteCoeff f) ξ)
    (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod volume))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 volume)
    (h_cN_int : IntegrableOn (fun t ↦
      ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
        ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ p)
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T,
      ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
        ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ p) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T,
      ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
        ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ p) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω' | δ < (∫ t in Set.Icc 0 T,
      |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  have hp0 : 0 < p := by linarith
  let τξ : ℕ → ℝ≥0 := fun k ↦ τ * Real.toNNReal (ω ^ k)
  have hτξ_coe : ∀ k : ℕ, (τξ k : ℝ) = (τ : ℝ) * ω ^ k := fun k ↦ by
    simp only [τξ, NNReal.coe_mul, Real.coe_toNNReal _ (pow_nonneg hω0 k)]
  refine hermite_modelingError_of_bound hp hγ hγβ hα0 hα1 hδ N hX hξ_indep τξ hξ_sub hexp haHat
    hf_meas (fun t ht ↦ by
      simpa only [hτξ_coe] using
        (sqrt_head_add_tail_le_corrected_base (aHat := aHat) (hf_mem t ht) N τ hω0 hω1).1)
    _ (fun t ht ↦ ?_) h_cN_int hc1 hc2
  obtain ⟨_, _, hsqrt_le⟩ :=
    sqrt_head_add_tail_le_corrected_base (aHat := aHat) (hf_mem t ht) N τ hω0 hω1
  simp_rw [hτξ_coe]
  have hV_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1),
      ((τ : ℝ) * ω ^ k) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
      ∑' k : ℕ, ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)
  rw [show (∑ k ∈ Finset.range (N + 1),
        ((τ : ℝ) * ω ^ k) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
        ∑' k : ℕ, ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2) ^ (p / 2) =
      (Real.sqrt (∑ k ∈ Finset.range (N + 1),
          ((τ : ℝ) * ω ^ k) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
          ∑' k : ℕ, ((τ : ℝ) * ω ^ (k + N + 1)) ^ 2 *
            hermiteCoeff f (k + N + 1) t ^ 2)) ^ p by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV_nn]; congr 1; ring]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hp0.le

end ExponentialDecayBound

/-! ### Source Discrepancy Counterexamples and Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Hermite function variant with Gaussian weight `exp (-x^2/2)` alongside probabilists' Hermite
polynomials (`exp (-x^2/2)` instead of `exp (-x^2/4)`). -/
@[expose] def paperHermiteFnEq176 (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) /
    Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `paperHermiteFnEq176`. -/
theorem paperHermiteFnEq176_def (k : ℕ) (x : ℝ) :
    paperHermiteFnEq176 k x =
      Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) :=
  rfl

/-- Hermite function variant with normalization constant `1 / π^{1/4}` (`1 / (2π)^{1/4}` missing
the factor `2`). -/
@[expose] def paperHermiteFnProof205 (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 4)) /
    Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi)

/-- Definitional unfolding of `paperHermiteFnProof205`. -/
theorem paperHermiteFnProof205_def (k : ℕ) (x : ℝ) :
    paperHermiteFnProof205 k x =
      Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 4)) /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) :=
  rfl

/-- Counterexample showing `paperHermiteFnEq176 0` does not have unit $L^2(\mathbb{R})$ norm
(its squared $L^2$ norm is $1/\sqrt{2} \ne 1$). -/
theorem paperHermiteFnEq176_norm_sq_ne_one :
    ∫ x : ℝ, paperHermiteFnEq176 0 x * paperHermiteFnEq176 0 x = (Real.sqrt 2)⁻¹ ∧
      ∫ x : ℝ, paperHermiteFnEq176 0 x * paperHermiteFnEq176 0 x ≠ 1 := by
  have hpt : (fun x : ℝ ↦ paperHermiteFnEq176 0 x * paperHermiteFnEq176 0 x) = fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 * x ^ 2) := by
    ext x
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-1 * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [paperHermiteFnEq176_def, Polynomial.hermite_zero, Polynomial.aeval_C, eq_intCast,
      Int.cast_one, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul, div_mul_div_comm, hexp,
      Real.mul_self_sqrt (Real.sqrt_nonneg _), div_eq_inv_mul]
  have hval : ∫ x : ℝ, paperHermiteFnEq176 0 x * paperHermiteFnEq176 0 x = (Real.sqrt 2)⁻¹ := by
    rw [hpt, integral_const_mul, integral_gaussian 1, div_one,
      Real.sqrt_mul two_pos.le Real.pi, mul_inv]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h1
  have hsq : (Real.sqrt 2) ^ 2 = 1 := by rw [inv_eq_one.mp h1, one_pow]
  rw [Real.sq_sqrt two_pos.le] at hsq
  norm_num at hsq

/-- Counterexample showing `paperHermiteFnEq176` is not orthogonal in $L^2(\mathbb{R})$:
$\int \hat{H}^{\mathrm{p}}_0(x) \hat{H}^{\mathrm{p}}_2(x)\,dx = -1/4 \ne 0$. -/
theorem paperHermiteFnEq176_inner_zero_two_ne_zero :
    ∫ x : ℝ, paperHermiteFnEq176 0 x * paperHermiteFnEq176 2 x = -(1 / 4 : ℝ) ∧
      ∫ x : ℝ, paperHermiteFnEq176 0 x * paperHermiteFnEq176 2 x ≠ 0 := by
  have h2_ae : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := fun x ↦ by
    rw [Polynomial.hermite_add_two 0, Polynomial.hermite_one, Polynomial.hermite_zero]
    simp [pow_two]
  let F : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2)
  let F' : ℝ → ℝ := fun x ↦ (x ^ 2 - 1 / 2) * Real.exp (-x ^ 2)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
      simpa [mul_comm] using
        ((hasDerivAt_pow 2 x).neg.congr_deriv (show -(2 * x ^ (2 - 1)) = -2 * x by ring)).exp
    exact (((hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))).mul hexp).congr_deriv
      (by dsimp [F']; ring)
  have hF_int : Integrable F volume := by
    simpa [F, mul_assoc] using (TauCeti.integrable_eval_mul_exp_neg_sq Polynomial.X).const_mul
      (-(1 / 2 : ℝ))
  have hF'_int : Integrable F' volume := by
    refine (TauCeti.integrable_eval_mul_exp_neg_sq
      (Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [F']
    simp only [eval_sub, eval_pow, eval_X, eval_C]
  have hF'_zero : ∫ x : ℝ, F' x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv hF'_int hF_int
  have hgauss_int : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x ^ 2)) volume := by
    simpa using (TauCeti.integrable_eval_mul_exp_neg_sq 1).const_mul (1 / 2 : ℝ)
  have hint_prod : ∫ x : ℝ, (x ^ 2 - 1) * Real.exp (-x ^ 2) = -(Real.sqrt Real.pi / 2) := by
    have hsplit : (fun x : ℝ ↦ (x ^ 2 - 1) * Real.exp (-x ^ 2)) = fun x : ℝ ↦
        F' x - (1 / 2 : ℝ) * Real.exp (-x ^ 2) := by
      ext x; dsimp only [F']; ring
    rw [hsplit, integral_sub hF'_int hgauss_int, hF'_zero, zero_sub, integral_const_mul,
      show (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x : ℝ ↦ Real.exp (-1 * x ^ 2) from
        funext fun x ↦ by ring_nf,
      integral_gaussian 1, div_one]
    ring
  have hden : Real.sqrt ((0 : ℕ).factorial * Real.sqrt (2 * Real.pi)) *
      Real.sqrt (((2 : ℕ).factorial : ℝ) * Real.sqrt (2 * Real.pi)) = 2 * Real.sqrt Real.pi := by
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, show (2 : ℕ).factorial = 2 by rfl, Nat.cast_two,
      Real.sqrt_mul two_pos.le (Real.sqrt (2 * Real.pi)), mul_left_comm,
      Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul two_pos.le Real.pi, ← mul_assoc,
      Real.mul_self_sqrt two_pos.le]
  have hpt : (fun x : ℝ ↦ paperHermiteFnEq176 0 x * paperHermiteFnEq176 2 x) = fun x : ℝ ↦
      ((x ^ 2 - 1) * Real.exp (-x ^ 2)) / (2 * Real.sqrt Real.pi) := by
    ext x
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [paperHermiteFnEq176_def, paperHermiteFnEq176_def, Polynomial.hermite_zero,
      Polynomial.aeval_C, eq_intCast, Int.cast_one, one_mul, div_mul_div_comm, hden, h2_ae x]
    calc Real.exp (-(x ^ 2 / 2)) * ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) /
          (2 * Real.sqrt Real.pi)
        = (x ^ 2 - 1) * (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2))) /
            (2 * Real.sqrt Real.pi) := by ring
      _ = (x ^ 2 - 1) * Real.exp (-x ^ 2) / (2 * Real.sqrt Real.pi) := by rw [hexp]
  have hval : ∫ x : ℝ, paperHermiteFnEq176 0 x * paperHermiteFnEq176 2 x = -(1 / 4 : ℝ) := by
    rw [hpt, integral_div, hint_prod]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample showing `paperHermiteFnProof205 0` fails unit normalization: its squared $L^2$
norm is $\sqrt{2} \ne 1$. -/
theorem paperHermiteFnProof205_norm_sq_ne_one :
    ∫ x : ℝ, paperHermiteFnProof205 0 x * paperHermiteFnProof205 0 x = Real.sqrt 2 ∧
      ∫ x : ℝ, paperHermiteFnProof205 0 x * paperHermiteFnProof205 0 x ≠ 1 := by
  have hpt : (fun x : ℝ ↦ paperHermiteFnProof205 0 x * paperHermiteFnProof205 0 x) = fun x : ℝ ↦
      Real.sqrt 2 * (mokliachukHermiteFn 0 x * mokliachukHermiteFn 0 x) := by
    ext x
    have hsqrt_2pi : Real.sqrt (Real.sqrt (2 * Real.pi)) =
        Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt Real.pi) := by
      rw [Real.sqrt_mul two_pos.le Real.pi, Real.sqrt_mul (Real.sqrt_nonneg 2)]
    rw [paperHermiteFnProof205_def, mokliachukHermiteFn_def, Nat.factorial_zero, Nat.cast_one,
      one_mul, one_mul, hsqrt_2pi]
    have hne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    have hne2 : Real.sqrt (Real.sqrt 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr two_pos)).ne'
    field_simp
    rw [Real.sq_sqrt (Real.sqrt_nonneg 2)]
  have hval : ∫ x : ℝ, paperHermiteFnProof205 0 x * paperHermiteFnProof205 0 x = Real.sqrt 2 := by
    rw [hpt, integral_const_mul, integral_mokliachukHermiteFn_mul 0 0, ite_eq_left rfl, mul_one]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h1
  have hsq : (Real.sqrt 2) ^ 2 = 1 := by rw [h1, one_pow]
  rw [Real.sq_sqrt two_pos.le] at hsq
  norm_num at hsq

/-- Counterexample showing that boundedness of $f$ in $L^2(\mathbb{R})$ does not imply
boundedness of $\lambda \mapsto \lambda f(\lambda)$: the smooth function
$f(\lambda) = (1 + \lambda^2)^{-3/8}$ is bounded and belongs to $L^2(\mathbb{R})$, yet
$\lambda \mapsto \lambda f(\lambda)$ is unbounded. -/
theorem line235_bounded_mul_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ (-(3 / 8 : ℝ))
    ContDiff ℝ ⊤ f ∧
      (∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) ∧
      MemLp f 2 volume ∧
      ¬ ∃ B : ℝ, ∀ x : ℝ, |x * f x| ≤ B := by
  intro f
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hcd : ContDiff ℝ ⊤ f := contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_rpow_of_ne (1 + x ^ 2, -(3 / 8 : ℝ)) (hpos x).ne').comp x
      ((contDiffAt_const.add (contDiffAt_id.pow 2)).prodMk contDiffAt_const)
  have hbd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B := ⟨1, fun x ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hpos x) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) (by norm_num)⟩
  have hmem : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq hcd.continuous.aestronglyMeasurable]
    have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have h_right : IntegrableOn (fun x : ℝ ↦ f x ^ 2) (Ioi 1) := by
      refine hIoi.mono' (hcd.continuous.pow 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      have hf_sq : f x ^ 2 = (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [f]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x).le]; norm_num
      rw [hf_sq, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos x) _)]
      have hx1 : 1 < x := mem_Ioi.mp hx
      have h_eq : x ^ (-(3 / 2 : ℝ)) = (x ^ 2) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h_eq]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h_left : IntegrableOn (fun x : ℝ ↦ f x ^ 2) (Iio (-1)) := by
      have hsym : (fun x : ℝ ↦ f (-x) ^ 2) = fun x : ℝ ↦ f x ^ 2 := by ext x; simp [f]
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ f x ^ 2) (s := Ioi 1)
      have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Ioi (1 : ℝ)) = Iio (-1) := by ext x; simp [lt_neg]
      rw [hpre] at h
      exact (h.mpr (by simpa [Function.comp_def, hsym] using h_right)).congr_fun
        (fun x _ ↦ by simp [f]) measurableSet_Iio
    have h_mid : IntegrableOn (fun x : ℝ ↦ f x ^ 2) (Icc (-1) 1) :=
      (hcd.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hunion : (univ : Set ℝ) = Iio (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) := by
      ext x
      simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      rcases lt_or_ge x (-1) with h | h
      · exact Or.inl h
      · rcases le_or_gt x 1 with h1 | h1
        · exact Or.inr (Or.inl ⟨h, h1⟩)
        · exact Or.inr (Or.inr h1)
    rw [← integrableOn_univ, hunion]
    exact h_left.union (h_mid.union h_right)
  have hunb : ¬ ∃ B : ℝ, ∀ x : ℝ, |x * f x| ≤ B := by
    rintro ⟨B, hB⟩
    set k : ℕ := Nat.ceil (max (2 * B) 1) + 1
    set n : ℕ := k ^ 4
    have hk_pos : (0 : ℝ) < k := by positivity
    have hBk : max (2 * B) 1 < k := by
      have hlt : (Nat.ceil (max (2 * B) 1) : ℝ) < k := by exact_mod_cast Nat.lt_succ_self _
      linarith [Nat.le_ceil (max (2 * B) 1)]
    have hn_cast : (n : ℝ) = (k : ℝ) ^ 4 := by push_cast [n]; rfl
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ n := by
      have hk1 : 1 ≤ k := by omega
      exact_mod_cast one_le_pow₀ hk1
    have hge : (2 * (n : ℝ) ^ 2) ^ (-(3 / 8 : ℝ)) ≤ (1 + (n : ℝ) ^ 2) ^ (-(3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hn1]) (by norm_num)
    have hpow2 : (2 : ℝ) ^ (-(3 / 8 : ℝ)) * (n : ℝ) ^ (-(3 / 4 : ℝ)) =
        (2 * (n : ℝ) ^ 2) ^ (-(3 / 8 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; norm_num
    have h2_bound : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 8),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h14 : (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) = (k : ℝ) := by
      have hpow : (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [hpow, hn_cast, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      norm_num
    have h_mul_lb : (1 / 2 : ℝ) * (k : ℝ) ≤ (n : ℝ) * f n := by
      calc (1 / 2 : ℝ) * (k : ℝ)
          = (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))) := by rw [← h14]; ring
        _ ≤ (n : ℝ) * ((2 : ℝ) ^ (-(3 / 8 : ℝ)) * (n : ℝ) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2_bound (by positivity)) hn_pos.le
        _ = (n : ℝ) * (2 * (n : ℝ) ^ 2) ^ (-(3 / 8 : ℝ)) := by rw [hpow2]
        _ ≤ (n : ℝ) * f n := mul_le_mul_of_nonneg_left hge hn_pos.le
    have h_le_B : (n : ℝ) * f n ≤ B := (le_abs_self _).trans (hB n)
    linarith [le_max_left (2 * B) 1]
  exact ⟨hcd, hbd, hmem, hunb⟩

private lemma hasDerivAt_exp_quarter (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4)))
      (-(y / 2) * Real.exp (-(y ^ 2 / 4))) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 4)) (-(y / 2)) y :=
    (((hasDerivAt_pow 2 y).div_const 4).neg).congr_deriv (by simp; ring)
  exact h1.exp.congr_deriv (by ring)

private lemma differentiable_mokliachukHermiteFn (k : ℕ) :
    Differentiable ℝ (mokliachukHermiteFn k) ∧
      Differentiable ℝ (deriv (mokliachukHermiteFn k)) := by
  let c : ℝ := Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))
  have hpoly : ∀ n : ℕ, Differentiable ℝ (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite n)) :=
    fun n x ↦ ((Polynomial.hermite n).hasDerivAt_aeval x).differentiableAt
  have hrec : ∀ y : ℝ, Polynomial.aeval y (Polynomial.derivative (Polynomial.hermite k)) =
      y * Polynomial.aeval y (Polynomial.hermite k) -
        Polynomial.aeval y (Polynomial.hermite (k + 1)) := fun y ↦ by
    have h : Polynomial.derivative (Polynomial.hermite k) =
        Polynomial.X * Polynomial.hermite k - Polynomial.hermite (k + 1) := by
      rw [Polynomial.hermite_succ k]; ring
    rw [h, map_sub, map_mul, Polynomial.aeval_X]
  have hderiv : ∀ y : ℝ, HasDerivAt (mokliachukHermiteFn k)
      ((((y / 2) * Polynomial.aeval y (Polynomial.hermite k) -
        Polynomial.aeval y (Polynomial.hermite (k + 1))) * Real.exp (-(y ^ 2 / 4))) / c) y :=
    fun y ↦ by
      rw [show mokliachukHermiteFn k = fun x ↦
        (Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 4))) / c from
        funext (mokliachukHermiteFn_def k)]
      exact ((((Polynomial.hermite k).hasDerivAt_aeval y).mul
        (hasDerivAt_exp_quarter y)).div_const c).congr_deriv (by rw [hrec y]; ring)
  have hdeq : deriv (mokliachukHermiteFn k) = fun y ↦
      (((y / 2) * Polynomial.aeval y (Polynomial.hermite k) -
        Polynomial.aeval y (Polynomial.hermite (k + 1))) * Real.exp (-(y ^ 2 / 4))) / c :=
    funext fun y ↦ (hderiv y).deriv
  refine ⟨fun y ↦ (hderiv y).differentiableAt, ?_⟩
  rw [hdeq]
  exact ((((differentiable_id.div_const 2).mul (hpoly k)).sub (hpoly (k + 1))).mul
    (fun y ↦ (hasDerivAt_exp_quarter y).differentiableAt)).div_const c

private lemma integrable_mokliachukHermiteFn (k : ℕ) :
    Integrable (mokliachukHermiteFn k) volume := by
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 (TauCeti.hermiteℝ k) (w := 2)
    (by norm_num)
  have heq : mokliachukHermiteFn k = fun x ↦
      ((TauCeti.hermiteℝ k).eval x * Real.exp (-(x - 0) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)))) /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) := by
    ext x; rw [mokliachukHermiteFn_def, TauCeti.eval_hermiteℝ]; congr 2; push_cast; ring_nf
  rw [heq]; exact h.div_const _

private lemma bounded_mokliachukHermiteFn (k : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, |mokliachukHermiteFn k x| ≤ B := by
  let q : ℝ[X] := TauCeti.hermiteℝ k
  let q' : ℝ[X] := Polynomial.derivative q - Polynomial.C (1 / 2) * Polynomial.X * q
  have h_int : ∀ p : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * Real.exp (-(x ^ 2 / 4))) volume :=
    fun p ↦ (TauCeti.integrable_eval_mul_gaussianEnvelope 0 p (w := 2) (by norm_num)).congr
      (ae_of_all _ fun x ↦ by push_cast; ring_nf)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ q.eval y * Real.exp (-(y ^ 2 / 4)))
      (q'.eval x * Real.exp (-(x ^ 2 / 4))) x := fun x ↦
    ((q.hasDerivAt x).mul (hasDerivAt_exp_quarter x)).congr_deriv
      (by simp only [q', eval_sub, eval_mul, eval_C, eval_X]; ring)
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ hderiv x)
    (h_int q').integrableOn (h_int q).integrableOn
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ ↦ hderiv x)
    (h_int q').integrableOn (h_int q).integrableOn
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (htop (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (hbot (Metric.ball_mem_nhds 0 one_pos))
  let M : ℝ := max (max M₁ (-M₂)) 1
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (continuous_mokliachukHermiteFn k).continuousOn
  let c : ℝ := Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))
  have hc : 0 < c := by positivity
  refine ⟨max K c⁻¹, fun x ↦ ?_⟩
  rcases le_total M x with hx | hx
  · have hmem := hM₁ x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have hq : mokliachukHermiteFn k x = (q.eval x * Real.exp (-(x ^ 2 / 4))) / c := by
      simp [mokliachukHermiteFn_def, q, TauCeti.eval_hermiteℝ, c]
    rw [hq, abs_div, abs_of_pos hc, div_eq_mul_inv]
    exact ((mul_le_mul_of_nonneg_right hmem.le (inv_nonneg.mpr hc.le)).trans
      (by rw [one_mul])).trans (le_max_right K c⁻¹)
  · rcases le_total x (-M) with hx2 | hx2
    · have hmem := hM₂ x (by linarith [le_max_right M₁ (-M₂), le_max_left (max M₁ (-M₂)) 1])
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
      have hq : mokliachukHermiteFn k x = (q.eval x * Real.exp (-(x ^ 2 / 4))) / c := by
        simp [mokliachukHermiteFn_def, q, TauCeti.eval_hermiteℝ, c]
      rw [hq, abs_div, abs_of_pos hc, div_eq_mul_inv]
      exact ((mul_le_mul_of_nonneg_right hmem.le (inv_nonneg.mpr hc.le)).trans
        (by rw [one_mul])).trans (le_max_right K c⁻¹)
    · exact (Real.norm_eq_abs (mokliachukHermiteFn k x) ▸ hK x ⟨hx2, hx⟩).trans
        (le_max_left K c⁻¹)

private lemma radScaled_properties (c : ℝ) (hc : 0 ≤ c) :
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ c ^ k * u k
    iIndepFun ξ radPiMeasure ∧ (∀ k, MemLp (ξ k) 2 radPiMeasure) ∧
      (∀ k, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) radPiMeasure ≤
        ((Real.toNNReal √2 * Real.toNNReal (c ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ᵐ u ∂radPiMeasure, |ξ 0 u| = 1) := by
  intro ξ
  have h_law (k : ℕ) : HasLaw (fun u : ℕ → ℝ ↦ u k) TauCeti.Probability.rademacherMeasure
      radPiMeasure :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k).hasLaw
  refine ⟨iIndepFun_infinitePi (X := fun k (x : ℝ) ↦ c ^ k * x)
      (fun _ ↦ measurable_const.mul measurable_id),
    fun k ↦ (isCenteredOrthonormalRV_radCoord.memLp k).const_mul (c ^ k), fun k ↦ ?_, ?_⟩
  · have hsg : HasSubgaussianMGF (fun u : ℕ → ℝ ↦ u k) 1 radPiMeasure :=
      ⟨fun t ↦ (h_law k).integrable_fun_comp
          (TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t),
       fun t ↦ by
         have hmgf : mgf (fun u : ℕ → ℝ ↦ u k) radPiMeasure t =
             mgf id TauCeti.Probability.rademacherMeasure t := by
           rw [← mgf_id_map (h_law k).aemeasurable, (h_law k).map_eq]
         rw [hmgf, TauCeti.Probability.mgf_id_rademacherMeasure]
         simpa using Real.cosh_le_exp_half_sq t⟩
    have h1 := subPhiENorm_le_of_hasSubPhiMGF
      (hasSubPhiMGF_mokliachukPhi_four_of_hasSubgaussianMGF hsg)
    have hcm := subPhiENorm_const_mul (μ := radPiMeasure) (X := fun u ↦ u k) (lam₀ := ⊤)
      (fun x _ ↦ even_mokliachukPhi 4 x) (c ^ k)
    change subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) radPiMeasure = _ at hcm
    rw [hcm, abs_of_nonneg (pow_nonneg hc k), ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hc k)]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.coe_mul, mul_comm]; congr 2; ext
    exact (Real.coe_toNNReal (c ^ k) (pow_nonneg hc k)).symm
  · filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (h_law 0).map_eq] with u hu
    rcases hu with h1 | h1 <;> simp [ξ, h1]

private lemma hermite_two_mode_properties (c b₀ b₂ T : ℝ) (hc : 0 ≤ c) :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ b₀ * mokliachukHermiteFn 0 x + b₂ * mokliachukHermiteFn 2 x
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ c ^ k * u k
    let X : ℝ → (ℕ → ℝ) → ℝ := fun _ u ↦ b₀ * ξ 0 u + b₂ * ξ 2 u
    AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Set.Icc 0 T)).prod volume) ∧
      (∀ t, MemLp (f t) 2 volume) ∧
      AEStronglyMeasurable (Function.uncurry X)
        ((volume.restrict (Set.Icc 0 T)).prod radPiMeasure) ∧
      (∀ k t, hermiteCoeff f k t = if k = 0 then b₀ else if k = 2 then b₂ else 0) ∧
      (∀ t, ∫ x : ℝ, f t x ^ 2 = b₀ ^ 2 + b₂ ^ 2) ∧
      HasBasisExpansion radPiMeasure X (hermiteCoeff f) ξ ∧
      (∀ t, MemLp (hermiteRemainder f t) 2 volume) ∧
      (∀ t, Integrable (hermiteRemainder f t) volume) ∧
      (∀ t, ∫ x : ℝ, hermiteRemainder f t x ^ 2 = 2 * b₀ ^ 2 + 12 * b₂ ^ 2) ∧
      (∀ t, ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B) ∧
      (∀ t, Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t))) := by
  intro f ξ X
  have hξ_mem := (radScaled_properties c hc).2.1
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod volume) :=
    (((((continuous_mokliachukHermiteFn 0).measurable.const_mul b₀).add
      ((continuous_mokliachukHermiteFn 2).measurable.const_mul b₂)).comp
      measurable_snd)).aestronglyMeasurable
  have hf_mem (t : ℝ) : MemLp (f t) 2 volume :=
    ((memLp_two_mokliachukHermiteFn 0).const_mul b₀).add
      ((memLp_two_mokliachukHermiteFn 2).const_mul b₂)
  have hXm : Measurable (Function.uncurry X) := by
    change Measurable (fun z : ℝ × (ℕ → ℝ) ↦ b₀ * (c ^ 0 * z.2 0) + b₂ * (c ^ 2 * z.2 2))
    fun_prop
  have hf_lp (t : ℝ) : (hf_mem t).toLp (f t) =
      b₀ • mokliachukHermiteFnLp 0 + b₂ • mokliachukHermiteFnLp 2 := by
    refine Lp.ext ?_
    filter_upwards [(hf_mem t).coeFn_toLp,
      Lp.coeFn_add (b₀ • mokliachukHermiteFnLp 0) (b₂ • mokliachukHermiteFnLp 2),
      Lp.coeFn_smul b₀ (mokliachukHermiteFnLp 0), Lp.coeFn_smul b₂ (mokliachukHermiteFnLp 2),
      coeFn_mokliachukHermiteFnLp 0, coeFn_mokliachukHermiteFnLp 2] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      h5, h6]
  have ha_val (k : ℕ) (t : ℝ) :
      hermiteCoeff f k t = if k = 0 then b₀ else if k = 2 then b₂ else 0 := by
    rw [hermiteCoeff_eq_inner (hf_mem t) k, hf_lp t, inner_add_right, inner_smul_right,
      inner_smul_right, inner_mokliachukHermiteFnLp k 0, inner_mokliachukHermiteFnLp k 2]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h2 : k = 2
      · subst h2; simp [h0]
      · simp [h0, h2]
  have hnorm_sq (t : ℝ) : ∫ x : ℝ, f t x ^ 2 = b₀ ^ 2 + b₂ ^ 2 := by
    have hsq : ‖(hf_mem t).toLp (f t)‖ ^ 2 = ∫ x : ℝ, f t x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hf_mem t).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, pow_two]
    rw [← hsq, ← real_inner_self_eq_norm_sq, hf_lp t]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_mokliachukHermiteFnLp]
    simp [pow_two]
  have hX_mem (t : ℝ) : MemLp (X t) 2 radPiMeasure :=
    ((hξ_mem 0).const_mul b₀).add ((hξ_mem 2).const_mul b₂)
  have hexp : HasBasisExpansion radPiMeasure X (hermiteCoeff f) ξ := by
    rw [hasBasisExpansion_iff_of_memLp hX_mem hξ_mem]
    intro t
    have hX_lp : (hX_mem t).toLp (X t) =
        b₀ • (hξ_mem 0).toLp (ξ 0) + b₂ • (hξ_mem 2).toLp (ξ 2) := by
      refine Lp.ext ?_
      filter_upwards [(hX_mem t).coeFn_toLp,
        Lp.coeFn_add (b₀ • (hξ_mem 0).toLp (ξ 0)) (b₂ • (hξ_mem 2).toLp (ξ 2)),
        Lp.coeFn_smul b₀ ((hξ_mem 0).toLp (ξ 0)), Lp.coeFn_smul b₂ ((hξ_mem 2).toLp (ξ 2)),
        (hξ_mem 0).coeFn_toLp, (hξ_mem 2).coeFn_toLp] with u h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        h5, h6]
    have hs0 : HasSum (fun k : ℕ ↦ if k = 0 then b₀ • (hξ_mem 0).toLp (ξ 0) else 0)
        (b₀ • (hξ_mem 0).toLp (ξ 0)) := by
      simpa only [eq_comm] using hasSum_ite_eq 0 (b₀ • (hξ_mem 0).toLp (ξ 0))
    have hs2 : HasSum (fun k : ℕ ↦ if k = 2 then b₂ • (hξ_mem 2).toLp (ξ 2) else 0)
        (b₂ • (hξ_mem 2).toLp (ξ 2)) := by
      simpa only [eq_comm] using hasSum_ite_eq 2 (b₂ • (hξ_mem 2).toLp (ξ 2))
    rw [hX_lp]
    refine (hs0.add hs2).congr_fun fun k ↦ ?_
    rw [ha_val k t]
    by_cases h0 : k = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : ¬(0 : ℕ) = 2), add_zero]
    · by_cases h2 : k = 2
      · subst h2
        rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h0, zero_add]
      · rw [ite_eq_right h0, ite_eq_right h2, ite_eq_right h0, ite_eq_right h2,
          zero_smul, add_zero]
  obtain ⟨hd0_1, hd0_2⟩ := differentiable_mokliachukHermiteFn 0
  obtain ⟨hd2_1, hd2_2⟩ := differentiable_mokliachukHermiteFn 2
  have hdiff (t : ℝ) : Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t)) := by
    have h1 : Differentiable ℝ (f t) := (hd0_1.const_mul b₀).add (hd2_1.const_mul b₂)
    have hdeq : deriv (f t) = fun y ↦
        b₀ * deriv (mokliachukHermiteFn 0) y + b₂ * deriv (mokliachukHermiteFn 2) y := by
      ext y
      exact (HasDerivAt.add ((hd0_1 y).hasDerivAt.const_mul b₀)
        ((hd2_1 y).hasDerivAt.const_mul b₂)).deriv
    exact ⟨h1, by rw [hdeq]; exact (hd0_2.const_mul b₀).add (hd2_2.const_mul b₂)⟩
  have hrem_eq (t x : ℝ) : hermiteRemainder f t x =
      |(b₀ * Real.sqrt 2) * mokliachukHermiteFn 2 x +
        (b₂ * Real.sqrt 12) * mokliachukHermiteFn 4 x| := by
    rw [hermiteRemainder_def]
    have hop : hermiteOperator (f t) x =
        (b₀ * Real.sqrt 2) * mokliachukHermiteFn 2 x +
          (b₂ * Real.sqrt 12) * mokliachukHermiteFn 4 x := by
      have ha := hermiteOperator_add (hd0_1.const_mul b₀) (hd2_1.const_mul b₂)
        (by simpa [funext fun y ↦ deriv_const_mul b₀ (hd0_1 y)] using hd0_2.const_mul b₀)
        (by simpa [funext fun y ↦ deriv_const_mul b₂ (hd2_1 y)] using hd2_2.const_mul b₂) x
      rw [show f t = fun y ↦ b₀ * mokliachukHermiteFn 0 y + b₂ * mokliachukHermiteFn 2 y from rfl,
        ha, hermiteOperator_const_mul hd0_1 hd0_2, hermiteOperator_const_mul hd2_1 hd2_2,
        hermiteOperator_mokliachukHermiteFn 0, hermiteOperator_mokliachukHermiteFn 2]
      norm_num; ring
    rw [hop]
  have hrem_mem (t : ℝ) : MemLp (hermiteRemainder f t) 2 volume := by
    have hm := ((memLp_two_mokliachukHermiteFn 2).const_mul (b₀ * Real.sqrt 2)).add
      ((memLp_two_mokliachukHermiteFn 4).const_mul (b₂ * Real.sqrt 12))
    refine hm.mono (continuous_abs.comp (((continuous_mokliachukHermiteFn 2).const_mul _).add
      ((continuous_mokliachukHermiteFn 4).const_mul _)) |>.aestronglyMeasurable.congr
      (ae_of_all _ fun x ↦ (hrem_eq t x).symm)) ?_
    exact ae_of_all _ fun x ↦ by rw [hrem_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; rfl
  have hrem_int (t : ℝ) : Integrable (hermiteRemainder f t) volume := by
    have hi := (((integrable_mokliachukHermiteFn 2).const_mul (b₀ * Real.sqrt 2)).add
      ((integrable_mokliachukHermiteFn 4).const_mul (b₂ * Real.sqrt 12))).abs
    exact hi.congr (ae_of_all _ fun x ↦ (hrem_eq t x).symm)
  have hrem_sq (t : ℝ) : ∫ x : ℝ, hermiteRemainder f t x ^ 2 = 2 * b₀ ^ 2 + 12 * b₂ ^ 2 := by
    let g : ℝ → ℝ := fun x ↦
      (b₀ * Real.sqrt 2) * mokliachukHermiteFn 2 x + (b₂ * Real.sqrt 12) * mokliachukHermiteFn 4 x
    have hg_mem : MemLp g 2 volume :=
      ((memLp_two_mokliachukHermiteFn 2).const_mul _).add
        ((memLp_two_mokliachukHermiteFn 4).const_mul _)
    have hg_lp : hg_mem.toLp g =
        (b₀ * Real.sqrt 2) • mokliachukHermiteFnLp 2 +
          (b₂ * Real.sqrt 12) • mokliachukHermiteFnLp 4 := by
      refine Lp.ext ?_
      filter_upwards [hg_mem.coeFn_toLp,
        Lp.coeFn_add ((b₀ * Real.sqrt 2) • mokliachukHermiteFnLp 2)
          ((b₂ * Real.sqrt 12) • mokliachukHermiteFnLp 4),
        Lp.coeFn_smul (b₀ * Real.sqrt 2) (mokliachukHermiteFnLp 2),
        Lp.coeFn_smul (b₂ * Real.sqrt 12) (mokliachukHermiteFnLp 4),
        coeFn_mokliachukHermiteFnLp 2, coeFn_mokliachukHermiteFnLp 4] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        h5, h6]
    have hsq_eq : (fun x : ℝ ↦ hermiteRemainder f t x ^ 2) = fun x : ℝ ↦ g x ^ 2 := by
      ext x; rw [hrem_eq, sq_abs]
    have hsq : ‖hg_mem.toLp g‖ ^ 2 = ∫ x : ℝ, g x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, pow_two]
    rw [hsq_eq, ← hsq, ← real_inner_self_eq_norm_sq, hg_lp]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_mokliachukHermiteFnLp]
    norm_num
    rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt zero_le_two, mul_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hbd (t : ℝ) : ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B := by
    obtain ⟨B₀, hB₀⟩ := bounded_mokliachukHermiteFn 0
    obtain ⟨B₂, hB₂⟩ := bounded_mokliachukHermiteFn 2
    refine ⟨|b₀| * B₀ + |b₂| * B₂, fun x ↦ ?_⟩
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB₀ x) (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB₂ x) (abs_nonneg _)))
  exact ⟨hf_meas, hf_mem, hXm.aestronglyMeasurable, ha_val, hnorm_sq, hexp, hrem_mem, hrem_int,
    hrem_sq, hbd, hdiff⟩

private lemma probReal_single_mode_error_eq_one {c b₀ a₀ δ p : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (hδ : δ < |b₀ - a₀|) :
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ c ^ k * u k
    let X : ℝ → (ℕ → ℝ) → ℝ := fun _ u ↦ b₀ * ξ 0 u + 0 * ξ 2 u
    let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ a₀
    radPiMeasure.real {ω' | δ < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ p) ^ (1 / p)} = 1 := by
  intro ξ X aHat
  let S : Set (ℕ → ℝ) := {u | |ξ 0 u| = 1}
  have hSm : MeasurableSet S := (continuous_abs.measurable.comp
    (measurable_const.mul (measurable_pi_apply 0))) (measurableSet_singleton 1)
  have hSE : S ⊆ {ω' | δ < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ p) ^ (1 / p)} := fun u hu ↦ by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have heq_t : (fun t : ℝ ↦ |X t u - processModel₀ ξ aHat 0 t u| ^ p) =
        fun _ ↦ |b₀ - a₀| ^ p := by
      ext t; simp only [X, zero_mul, add_zero, processModel₀_zero, aHat]
      rw [show b₀ * ξ 0 u - a₀ * ξ 0 u = (b₀ - a₀) * ξ 0 u by ring, abs_mul, hu, mul_one]
    rw [heq_t, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), sub_zero, one_mul,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    exact hδ
  have hSc : radPiMeasure.real Sᶜ = 0 := by
    have hae : radPiMeasure {a | ¬|ξ 0 a| = 1} = 0 :=
      ae_iff.mp (radScaled_properties c hc).2.2.2
    rw [Measure.real_def]; change (radPiMeasure {a | ¬|ξ 0 a| = 1}).toReal = 0
    rw [hae, ENNReal.toReal_zero]
  have hS1 : radPiMeasure.real S = 1 := by
    have h := measureReal_compl (μ := radPiMeasure) hSm
    rw [hSc, probReal_univ] at h; linarith
  exact le_antisymm measureReal_le_one (le_trans hS1.symm.le (measureReal_mono hSE))

private lemma neg_const_cube_thresholds {G : ℝ → ℝ} {B : ℝ}
    (hG : ∀ t, G t ^ (3 : ℝ) = B ^ 3) (hB : B < 0) :
    IntegrableOn (fun t ↦ G t ^ (3 : ℝ)) (Set.Icc 0 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (3 : ℝ)) ≤
        (1 : ℝ) ^ (3 : ℝ) / ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((3 : ℝ) / (4 / 3)) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (3 : ℝ)) <
        (1 : ℝ) ^ (3 : ℝ) / (3 : ℝ) ^ ((3 : ℝ) * (1 - 1 / 4)) := by
  have hB3 : B ^ 3 < 0 := by
    rw [show B ^ 3 = B ^ 2 * B by ring]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hB.ne) hB
  have hc_eq : ∫ t in Set.Icc (0 : ℝ) 1, G t ^ (3 : ℝ) = B ^ 3 := by
    simp_rw [hG, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]; norm_num
  have hlog_pos : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  exact ⟨by simp_rw [hG]; exact integrableOn_const (hs := by simp [Real.volume_Icc]),
    hc_eq ▸ hB3.le.trans (by positivity), hc_eq ▸ hB3.trans (by positivity)⟩

private lemma nonneg_const_sq_thresholds {δ G₁ : ℝ} (hδ : 0 < δ) {G : ℝ → ℝ}
    (hG : ∀ t, G t ^ (2 : ℝ) = G₁ ^ 2) (hG1_le : G₁ ^ 2 ≤ δ ^ 2 / 5) :
    IntegrableOn (fun t ↦ G t ^ (2 : ℝ)) (Set.Icc 0 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (2 : ℝ)) ≤
        δ ^ (2 : ℝ) / ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (2 : ℝ)) <
        δ ^ (2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) := by
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      have hsq := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2)) 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have hsq := pow_lt_pow_left₀ (by linarith : (2 : ℝ) < Real.exp 1) (by norm_num) two_ne_zero
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]; exact h2
  have hlog_pos : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have hδ2 : δ ^ (2 : ℝ) = δ ^ 2 := by norm_cast
  have ht1 : δ ^ 2 / 5 < δ ^ (2 : ℝ) /
      ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) := by
    have hpow : ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) < 5 := by
      rw [show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num]
      refine (Real.rpow_lt_rpow (by positivity)
        (show (4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ)) < 8 / 3 by linarith) (by norm_num)).trans ?_
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hδ2]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hδ) (Real.rpow_pos_of_pos (by positivity) _) hpow
  have ht2 : δ ^ 2 / 3 < δ ^ (2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) := by
    have hpow : (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) < 3 := by
      rw [show (2 : ℝ) * (1 - 1 / 4) = 3 / 2 by norm_num,
        ← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hδ2]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hδ) (Real.rpow_pos_of_pos two_pos _) hpow
  have hc_le : ∫ t in Set.Icc (0 : ℝ) 1, G t ^ (2 : ℝ) ≤ δ ^ 2 / 5 := by
    simp_rw [hG, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    simpa using hG1_le
  have h5_3 : δ ^ 2 / 5 < δ ^ 2 / 3 :=
    div_lt_div_of_pos_left (sq_pos_of_pos hδ) (by norm_num) (by norm_num)
  exact ⟨by simp_rw [hG]; exact integrableOn_const (hs := by simp [Real.volume_Icc]),
    hc_le.trans ht1.le, (hc_le.trans_lt h5_3).trans ht2⟩

private lemma two_mul_inv_tail_sum (N : ℕ) :
    Summable (fun k : ℕ ↦ ((Real.toNNReal √2 : ℝ) ^ 2 /
        ((k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2))) ∧
      ∑' k : ℕ, ((Real.toNNReal √2 : ℝ) ^ 2 /
          ((k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2)) =
        (2 : ℝ) * ((N : ℝ) + 2)⁻¹ := by
  have hpart : ∀ k : ℕ, ((k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2)⁻¹ =
      ((k + (N : ℝ)) + 2)⁻¹ - ((k + 1 + (N : ℝ)) + 2)⁻¹ := fun k ↦ by
    have h1 : (k + (N : ℝ)) + 2 ≠ 0 := by positivity
    have h2 : (k + 1 + (N : ℝ)) + 2 ≠ 0 := by positivity
    rw [show (k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2 =
      ((k + (N : ℝ)) + 2) * ((k + 1 + (N : ℝ)) + 2) by ring]
    field_simp; ring
  have hsum : HasSum (fun k : ℕ ↦ ((k + (N : ℝ)) + 2)⁻¹ - ((k + 1 + (N : ℝ)) + 2)⁻¹)
      ((N : ℝ) + 2)⁻¹ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by rw [← hpart k]; positivity)]
    have hteles : ∀ M : ℕ, ∑ k ∈ Finset.range M,
        (((k + (N : ℝ)) + 2)⁻¹ - ((k + 1 + (N : ℝ)) + 2)⁻¹) =
        ((N : ℝ) + 2)⁻¹ - ((M + (N : ℝ)) + 2)⁻¹ := fun M ↦ by
      simpa [Nat.cast_add, add_assoc] using
        Finset.sum_range_sub' (fun k : ℕ ↦ ((k + (N : ℝ)) + 2)⁻¹) M
    simp_rw [hteles]
    have hinv : Tendsto (fun M : ℕ ↦ ((M + (N : ℝ)) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hs : Summable (fun k : ℕ ↦ ((k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2)⁻¹) :=
    hsum.summable.congr fun k ↦ (hpart k).symm
  have hcon : (fun k : ℕ ↦ ((Real.toNNReal √2 : ℝ) ^ 2 /
      ((k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2))) =
      fun k : ℕ ↦ (2 : ℝ) * ((k + (N : ℝ) + 1) ^ 2 + 3 * (k + (N : ℝ) + 1) + 2)⁻¹ := by
    ext k; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two, div_eq_mul_inv]
  rw [hcon]
  refine ⟨hs.mul_left 2, ?_⟩
  rw [tsum_mul_left, tsum_congr hpart, hsum.tsum_eq]

private lemma nonneg_rpow_two_div_two {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 2) = (Real.sqrt x) ^ (2 : ℝ) := by
  rw [div_self two_ne_zero, Real.rpow_one, Real.rpow_two, Real.sq_sqrt hx]

private lemma two_mode_cast {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ → ℝ} {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume))
    (hX : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod P))
    (hex : HasBasisExpansion P X (hermiteCoeff f) ξ) :
    AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) ∧
      AEStronglyMeasurable (Function.uncurry X)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod P) ∧
      HasBasisExpansion P X (hermiteCoeff f) ξ :=
  ⟨hf, hX, hex⟩

/-- Counterexample showing that omitting the $k = 0$ term in the finite sum (`Finset.Icc 1 N`
and `processModel`) invalidates the Hermite $L_p(0, T)$ error bound even when
$Z_f(t, \cdot) \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and $\delta^p$ scaling is used. -/
theorem theorem3_missing_k0_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ : ℝ) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ) (τξ : ℕ → ℝ≥0)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧
      iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (hermiteCoeff f) ξ ∧
      (∀ k ∈ Finset.Icc 1 N, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc 0 T)).prod volume) ∧
      (∀ t ∈ Set.Icc 0 T, Integrable (hermiteRemainder f t) volume) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (hermiteRemainder f t) 2 volume) ∧
      (∀ t ∈ Set.Icc 0 T, ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B) ∧
      (∀ t ∈ Set.Icc 0 T, Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t))) ∧
      Summable (fun k : ℕ ↦
        (τξ (k + N + 1) : ℝ) ^ 2 / ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ∧
      IntegrableOn (fun t ↦
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
          (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
            ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
              ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2))
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
          (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
            ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
              ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2)) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
          (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
            ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
              ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2)) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      α < P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel ξ aHat N t ω'| ^ p) ^ (1 / p)} := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure
  let τ : ℝ≥0 := Real.toNNReal √2; let τξ : ℕ → ℝ≥0 := fun _ ↦ τ
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦ 1 * mokliachukHermiteFn 0 x + 0 * mokliachukHermiteFn 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ 1 * ξ 0 u + 0 * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  have hξ_props := radScaled_properties 1 zero_le_one
  have hξ_sub : ∀ k : ℕ, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞) := fun k ↦ by
    have h1k : Real.toNNReal ((1 : ℝ) ^ k) = 1 := by simp
    have hk := hξ_props.2.2.1 k; dsimp only at hk; rwa [h1k, mul_one] at hk
  obtain ⟨hf_meas, _, hX_meas, ha_val, _, hexp, hrem_mem, hrem_int, hrem_sq, hbd, hdiff⟩ :=
    hermite_two_mode_properties 1 1 0 1 zero_le_one
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨hτ_sum, hτ_eq⟩ := two_mul_inv_tail_sum 100
  let G : ℝ → ℝ := fun t ↦ Real.sqrt
    (∑ k ∈ Finset.Icc 1 100, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
      (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
        ∑' k : ℕ, (τξ (k + 100 + 1) : ℝ) ^ 2 /
          ((k + ((100 : ℕ) : ℝ) + 1) ^ 2 + 3 * (k + ((100 : ℕ) : ℝ) + 1) + 2))
  have hG_val (t : ℝ) : G t ^ (2 : ℝ) = (Real.sqrt (2 / 51)) ^ 2 := by
    have hsum1 : ∑ k ∈ Finset.Icc 1 100,
        (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        rw [approxError_def, ha_val k t, ite_eq_right hk0]
        split_ifs <;> simp [aHat]
    have hrem_t : ∫ x : ℝ, hermiteRemainder f t x ^ 2 = 2 := by rw [hrem_sq t]; norm_num
    dsimp only [G]
    rw [hsum1, zero_add, hrem_t, hτ_eq, Real.rpow_two]; norm_num
  have hG_pow_eq (t : ℝ) :
      (∑ k ∈ Finset.Icc 1 100, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
          ∑' k : ℕ, (τξ (k + 100 + 1) : ℝ) ^ 2 /
            ((k + ((100 : ℕ) : ℝ) + 1) ^ 2 + 3 * (k + ((100 : ℕ) : ℝ) + 1) + 2)) ^
          ((2 : ℝ) / 2) = G t ^ (2 : ℝ) :=
    nonneg_rpow_two_div_two (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity)))
  obtain ⟨h_int, hc1, hc2⟩ := nonneg_const_sq_thresholds (by norm_num : (0 : ℝ) < 1 / 2) hG_val
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  simp_rw [← hG_pow_eq] at h_int hc1 hc2
  have h_fail : (1 / 2 : ℝ) < P.real {ω' | (1 / 2 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel ξ aHat 100 t ω'| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))} := by
    have hp1 := probReal_single_mode_error_eq_one (c := 1) (b₀ := 1) (a₀ := 0) (δ := 1 / 2)
      (p := 2) zero_le_one two_pos (by norm_num)
    have hset : {ω' | (1 / 2 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
        |X t ω' - processModel ξ aHat 100 t ω'| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))} =
        {ω' | (1 / 2 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
          |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, processModel_def, processModel₀_zero, aHat, zero_mul,
        Finset.sum_const_zero]
    dsimp only at hp1; rw [hset, hp1]; norm_num
  have hrem_int' : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (hermiteRemainder f t) volume :=
    fun t _ ↦ hrem_int t
  have hrem_mem' : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLp (hermiteRemainder f t) 2 volume :=
    fun t _ ↦ hrem_mem t
  have hbd' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B := fun t _ ↦ hbd t
  have hdiff' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t)) := fun t _ ↦ hdiff t
  have hξ_indep : iIndepFun ξ P := hξ_props.1
  obtain ⟨hf_meas', hX_meas', hexp'⟩ := two_mode_cast hf_meas hX_meas hexp
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 2, 4, 4 / 3, 1 / 2, 1 / 2, 100, f, ξ, τξ, aHat,
    X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, by norm_num, hξ_indep,
    hξ_sub, hX_meas', hexp', fun _ _ ↦ aestronglyMeasurable_const, hf_meas', hrem_int',
    hrem_mem', hbd', hdiff', hτ_sum, h_int, hc1, hc2, h_fail⟩

/-- Incompatibility of unit variance $\mathbb{E}[\xi_k^2] = 1$ with geometrically decaying
$B(\varphi)$ norms $\tau_\varphi(\xi_k) \le \tau \omega^k$ ($0 \le \omega < 1$). -/
theorem theorem4_orthonormal_subPhi_decay_inconsistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ β ω : ℝ} {τ : ℝ≥0} (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hω0 : 0 ≤ ω) (hω1 : ω < 1) {ξ : ℕ → Ω → ℝ}
    (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) :
    ¬ (∀ k, ∫ ω', ξ k ω' ^ 2 ∂P = 1) := by
  intro hvar
  have hbound (k : ℕ) : 1 ≤ 2 * (2 / Real.exp 1) ^ (2 / β) * ((τ : ℝ) * ω ^ k) ^ 2 := by
    have h2 := (integral_abs_rpow_le_of_subPhiENorm_mokliachukPhi (P := P) hγ hγβ
      (by norm_num : (1 : ℝ) ≤ 2) (τ := τ * Real.toNNReal (ω ^ k)) (hξ_sub k)).2
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (pow_nonneg hω0 k),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] at h2
    rwa [hvar k] at h2
  have htend : Tendsto (fun k : ℕ ↦ 2 * (2 / Real.exp 1) ^ (2 / β) * ((τ : ℝ) * ω ^ k) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hω0 hω1)).pow 2))
  linarith [ge_of_tendsto htend (Eventually.of_forall hbound)]

/-- Counterexample showing that the Hermite-squared generating-function formula `GF_{H^2}` fails
both when indexed from $k = 1$ (giving $0 \ne 1$ at $\lambda = 0, \omega = 0$) and when indexed
from $k = 0$ with probabilists' Hermite polynomials (at $\lambda = 0, \omega = 1 / 2$). -/
theorem line309_gfH2_counterexample :
    (∑' k : ℕ, (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (k + 1))) ^ 2 /
        (((k + 1).factorial : ℝ) * 2 ^ (k + 1)) * (0 : ℝ) ^ (k + 1) = 0 ∧
      (Real.sqrt (1 - (0 : ℝ) ^ 2))⁻¹ * Real.exp (2 * 0 ^ 2 * 0 / (1 + 0)) = 1) ∧
      Summable (fun k : ℕ ↦ (Polynomial.aeval (0 : ℝ) (Polynomial.hermite k)) ^ 2 /
        ((k.factorial : ℝ) * 2 ^ k) * (1 / 2 : ℝ) ^ k) ∧
      ∑' k : ℕ, (Polynomial.aeval (0 : ℝ) (Polynomial.hermite k)) ^ 2 /
          ((k.factorial : ℝ) * 2 ^ k) * (1 / 2 : ℝ) ^ k ≠
        (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
          Real.exp (2 * 0 ^ 2 * (1 / 2) / (1 + 1 / 2)) := by
  have h_zero : ∑' k : ℕ, (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (k + 1))) ^ 2 /
      (((k + 1).factorial : ℝ) * 2 ^ (k + 1)) * (0 : ℝ) ^ (k + 1) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  have h_rhs0 : (Real.sqrt (1 - (0 : ℝ) ^ 2))⁻¹ * Real.exp (2 * 0 ^ 2 * 0 / (1 + 0)) = 1 := by
    norm_num
  have h_bd : ∀ k : ℕ, (Polynomial.aeval (0 : ℝ) (Polynomial.hermite k)) ^ 2 ≤
      (k.factorial : ℝ) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp
      · simp
      · have hrec := congrArg (Polynomial.aeval (0 : ℝ)) (Polynomial.hermite_add_two m)
        simp only [map_sub, map_mul, Polynomial.aeval_X, nsmul_eq_mul, map_natCast, zero_mul,
          zero_sub] at hrec
        have hih : (Polynomial.aeval (0 : ℝ) (Polynomial.hermite m)) ^ 2 ≤ (m.factorial : ℝ) :=
          ih m (by omega)
        have hfac : (((m + 2).factorial : ℝ)) =
            ((m : ℝ) + 1) * ((m : ℝ) + 2) * (m.factorial : ℝ) := by
          rw [show m + 2 = (m + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        rw [hrec, neg_sq, mul_pow, hfac]; push_cast
        have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
  let u : ℕ → ℝ := fun k ↦ (Polynomial.aeval (0 : ℝ) (Polynomial.hermite k)) ^ 2 /
    ((k.factorial : ℝ) * 2 ^ k) * (1 / 2 : ℝ) ^ k
  have hu_le : ∀ k : ℕ, 0 ≤ u k ∧ u k ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    refine ⟨by positivity, ?_⟩
    have hk : 0 < (k.factorial : ℝ) * 2 ^ k := by positivity
    dsimp only [u]
    calc (Polynomial.aeval (0 : ℝ) (Polynomial.hermite k)) ^ 2 /
          ((k.factorial : ℝ) * 2 ^ k) * (1 / 2 : ℝ) ^ k
        ≤ (k.factorial : ℝ) / ((k.factorial : ℝ) * 2 ^ k) * (1 / 2 : ℝ) ^ k := by
          gcongr; exact h_bd k
      _ = (1 / 4 : ℝ) ^ k := by
          have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
          rw [div_mul_cancel_left₀ hfac, ← inv_pow, ← mul_pow]; norm_num
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) (1 - 1 / 4 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hu_sum : Summable u :=
    Summable.of_nonneg_of_le (fun k ↦ (hu_le k).1) (fun k ↦ (hu_le k).2) hgeom.summable
  have hu_tail : ∑' k : ℕ, u (k + 2) ≤ 1 / 12 := by
    have hshift : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 2)) :=
      (summable_nat_add_iff 2).2 hgeom.summable
    have htail_le := ((summable_nat_add_iff 2).2 hu_sum).tsum_le_tsum
      (fun k ↦ (hu_le (k + 2)).2) hshift
    have htail_eq : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2) = 1 / 12 := by
      rw [show (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 2)) = fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k
        from funext fun k ↦ by ring, tsum_mul_left, hgeom.tsum_eq]
      norm_num
    exact htail_le.trans_eq htail_eq
  have hu_total : ∑' k : ℕ, u k ≤ 13 / 12 := by
    rw [← hu_sum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have hu0 : u 0 = 1 := by simp [u]
    have hu1 : u 1 = 0 := by simp [u]
    linarith
  have h_ne : ∑' k : ℕ, u k ≠ (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
      Real.exp (2 * 0 ^ 2 * (1 / 2) / (1 + 1 / 2)) := by
    have hrhs : (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
        Real.exp (2 * 0 ^ 2 * (1 / 2) / (1 + 1 / 2)) = 2 / Real.sqrt 3 := by
      rw [show (2 : ℝ) * 0 ^ 2 * (1 / 2) / (1 + 1 / 2) = 0 by norm_num, Real.exp_zero, mul_one,
        show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, inv_div]
    have hlt : (13 / 12 : ℝ) < 2 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
        ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
        mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hrhs]
    exact (hu_total.trans_lt hlt).ne
  exact ⟨⟨h_zero, h_rhs0⟩, hu_sum, h_ne⟩

/-- Counterexample showing that replacing `+ ∑ τ ω^k (δ_k - |a_k|)` by `- ∑ τ ω^k \hat{a}_k`
invalidates the exponential-decay probability bound for odd $p = 3$ on a Hermite-expanded
process. -/
theorem theorem4_sub_aHat_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ)
      (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧
      0 ≤ ω ∧ ω < 1 ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Set.Icc 0 T)).prod volume) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 volume) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (hermiteCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      IntegrableOn (fun t ↦
        ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) -
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * aHat k t) ^ p)
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) -
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * aHat k t) ^ p) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) -
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * aHat k t) ^ p) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      α < P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (1 / 10 : ℝ) * mokliachukHermiteFn 0 x + 0 * mokliachukHermiteFn 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (1 / 10 : ℝ) * ξ 0 u + 0 * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 2
  have hξ_props := radScaled_properties (1 / 2) (by norm_num)
  have hξ_indep : iIndepFun ξ P := hξ_props.1
  have hξ_sub : ∀ k, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal ((1 / 2 : ℝ) ^ k) : ℝ≥0) : ℝ≥0∞) := hξ_props.2.2.1
  obtain ⟨hf_meas, hf_mem, hX_meas, _, hnorm_sq, hexp, _, _, _, _, _⟩ :=
    hermite_two_mode_properties (1 / 2) (1 / 10) 0 1 (by norm_num)
  have hf_mem' : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLp (f t) 2 volume := fun t _ ↦ hf_mem t
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let B : ℝ := Real.sqrt 2 * (1 / (5 * Real.sqrt 3) - 2)
  have hB_neg : B < 0 := by
    have hsqrt3 : 1 < Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hfrac : 1 / (5 * Real.sqrt 3) < 1 / 5 :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (by linarith)
  have h_val (t : ℝ) :
      ((τ : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) -
        ∑ k ∈ Finset.range 1, (τ : ℝ) * (1 / 2 : ℝ) ^ k * aHat k t) ^ (3 : ℝ) = B ^ 3 := by
    have hnorm : ∫ x : ℝ, f t x ^ 2 = (1 / 10 : ℝ) ^ 2 := by rw [hnorm_sq t]; ring
    have h34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hpow3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x ↦ by norm_cast
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, aHat,
      τ, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), hnorm,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10), h34, hpow3]
    dsimp only [B]; field_simp; ring
  obtain ⟨h_int, hc1, hc2⟩ := neg_const_cube_thresholds h_val hB_neg
  have h_fail : (1 / 2 : ℝ) < P.real {ω' | (1 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ (3 : ℝ)) ^ (1 / (3 : ℝ))} := by
    have hp1 := probReal_single_mode_error_eq_one (c := 1 / 2) (b₀ := 1 / 10) (a₀ := 2)
      (δ := 1) (p := 3) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hp1; rw [hp1]; norm_num
  obtain ⟨hf_meas', hX_meas', hexp'⟩ := two_mode_cast hf_meas hX_meas hexp
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 3, 4, 4 / 3, 1 / 2, 1, 1 / 2, τ, 0, f, ξ,
    aHat, X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hξ_indep, hξ_sub, hf_meas', hf_mem', hX_meas', hexp',
    fun _ _ ↦ aestronglyMeasurable_const, h_int, hc1, hc2, h_fail⟩

/-- Joint non-vacuity witness for `hermite_modelingError_lp_bound` on an infinite-dimensional
Rademacher series with strictly nonzero finite coefficient error (`k = 0`) and strictly nonzero
tail (`k = 2`). -/
theorem theorem3_repaired_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ : ℝ) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ) (τξ : ℕ → ℝ≥0)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧
      iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (hermiteCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Set.Icc 0 T)).prod volume) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (hermiteRemainder f t) 2 volume) ∧
      (∀ t ∈ Set.Icc 0 T, ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B) ∧
      (∀ t ∈ Set.Icc 0 T, Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t))) ∧
      approxError (hermiteCoeff f) aHat 0 0 ≠ 0 ∧ hermiteCoeff f 2 0 ≠ 0 ∧
      Summable (fun k : ℕ ↦
        (τξ (k + N + 1) : ℝ) ^ 2 / ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ∧
      IntegrableOn (fun t ↦
        (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
          (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
            ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
              ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2))
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
          (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
            ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
              ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2)) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
          (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
            ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
              ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2)) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure
  let τ : ℝ≥0 := Real.toNNReal √2; let τξ : ℕ → ℝ≥0 := fun _ ↦ τ
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (1 / 20 : ℝ) * mokliachukHermiteFn 0 x + (1 / 40 : ℝ) * mokliachukHermiteFn 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (1 / 20 : ℝ) * ξ 0 u + (1 / 40 : ℝ) * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun k _ ↦ if k = 0 then (1 / 40 : ℝ) else 0
  have hξ_props := radScaled_properties 1 zero_le_one
  have hξ_sub : ∀ k : ℕ, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞) := fun k ↦ by
    have h1k : Real.toNNReal ((1 : ℝ) ^ k) = 1 := by simp
    have hk := hξ_props.2.2.1 k; dsimp only at hk; rwa [h1k, mul_one] at hk
  obtain ⟨hf_meas, _, hX_meas, ha_val, _, hexp, hrem_mem, _, hrem_sq, hbd, hdiff⟩ :=
    hermite_two_mode_properties 1 (1 / 20) (1 / 40) 1 zero_le_one
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨hτ_sum, hτ_eq⟩ := two_mul_inv_tail_sum 1
  let G : ℝ → ℝ := fun t ↦ Real.sqrt
    (∑ k ∈ Finset.range 2, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
      (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
        ∑' k : ℕ, (τξ (k + 1 + 1) : ℝ) ^ 2 /
          ((k + ((1 : ℕ) : ℝ) + 1) ^ 2 + 3 * (k + ((1 : ℕ) : ℝ) + 1) + 2))
  have hG_val (t : ℝ) : G t ^ (2 : ℝ) = (Real.sqrt (23 / 2400)) ^ 2 := by
    have ha0 := ha_val 0 t; have ha1 := ha_val 1 t
    change hermiteCoeff f 0 t = 1 / 20 at ha0; change hermiteCoeff f 1 t = 0 at ha1
    have hsum1 : ∑ k ∈ Finset.range 2,
        (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 = 1 / 800 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [τξ, τ, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two,
        approxError_def, ha0, ha1, aHat, ↓reduceIte, Nat.one_ne_zero]
      norm_num
    have hrem_t : ∫ x : ℝ, hermiteRemainder f t x ^ 2 = 1 / 80 := by rw [hrem_sq t]; norm_num
    dsimp only [G]
    rw [hsum1, hrem_t, hτ_eq, Real.rpow_two]; norm_num
  have hG_pow_eq (t : ℝ) :
      (∑ k ∈ Finset.range 2, (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
          ∑' k : ℕ, (τξ (k + 1 + 1) : ℝ) ^ 2 /
            ((k + ((1 : ℕ) : ℝ) + 1) ^ 2 + 3 * (k + ((1 : ℕ) : ℝ) + 1) + 2)) ^ ((2 : ℝ) / 2) =
        G t ^ (2 : ℝ) :=
    nonneg_rpow_two_div_two (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity)))
  obtain ⟨h_int, hc1, hc2⟩ := nonneg_const_sq_thresholds one_pos hG_val
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  simp_rw [← hG_pow_eq] at h_int hc1 hc2
  have hrem_mem' : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLp (hermiteRemainder f t) 2 volume :=
    fun t _ ↦ hrem_mem t
  have hbd' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B := fun t _ ↦ hbd t
  have hdiff' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t)) := fun t _ ↦ hdiff t
  have hξ_indep : iIndepFun ξ P := hξ_props.1
  obtain ⟨hf_meas', hX_meas', hexp'⟩ := two_mode_cast hf_meas hX_meas hexp
  have hbound := hermite_modelingError_lp_bound (P := P) (T := 1) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) hγβ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) one_pos 1 hX_meas' hξ_indep hξ_sub hexp'
    (fun _ _ ↦ aestronglyMeasurable_const) hf_meas' hrem_mem' hbd' hdiff' hτ_sum h_int hc1 hc2
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 2, 4, 4 / 3, 1 / 2, 1, 1, f, ξ, τξ, aHat, X,
    one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos, hξ_indep,
    hξ_sub, hX_meas', hexp', fun _ _ ↦ aestronglyMeasurable_const, hf_meas', hrem_mem',
    hbd', hdiff', by rw [approxError_def, ha_val 0 0]; simp [aHat]; norm_num,
    by rw [ha_val 2 0]; norm_num, hτ_sum, h_int, hc1, hc2, hbound⟩

/-- Joint non-vacuity witness for `hermite_modelingError_decay_bound` on an infinite-dimensional
scaled Rademacher series with strictly nonzero finite coefficient error (`k = 0`) and strictly
nonzero tail (`k = 2`). -/
theorem theorem4_repaired_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ)
      (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧
      0 ≤ ω ∧ ω < 1 ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Set.Icc 0 T)).prod volume) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 volume) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (hermiteCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      approxError (hermiteCoeff f) aHat 0 0 ≠ 0 ∧ hermiteCoeff f 2 0 ≠ 0 ∧
      IntegrableOn (fun t ↦
        ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
            (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ p)
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
            (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ p) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
            (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ p) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (1 / 20 : ℝ) * mokliachukHermiteFn 0 x + (1 / 40 : ℝ) * mokliachukHermiteFn 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (1 / 20 : ℝ) * ξ 0 u + (1 / 40 : ℝ) * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun k _ ↦ if k = 0 then (1 / 40 : ℝ) else 0
  have hξ_props := radScaled_properties (1 / 2) (by norm_num)
  have hξ_indep : iIndepFun ξ P := hξ_props.1
  have hξ_sub : ∀ k, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal ((1 / 2 : ℝ) ^ k) : ℝ≥0) : ℝ≥0∞) := hξ_props.2.2.1
  obtain ⟨hf_meas, hf_mem, hX_meas, ha_val, hnorm_sq, hexp, _, _, _, _, _⟩ :=
    hermite_two_mode_properties (1 / 2) (1 / 20) (1 / 40) 1 (by norm_num)
  obtain ⟨hf_meas', hX_meas', hexp'⟩ := two_mode_cast hf_meas hX_meas hexp
  have hf_mem' : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLp (f t) 2 volume := fun t _ ↦ hf_mem t
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let G₁ : ℝ := (τ : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 / 320) - (τ : ℝ) / 40
  have h_val (t : ℝ) :
      ((τ : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (∫ x : ℝ, f t x ^ 2) +
        ∑ k ∈ Finset.range 2, (τ : ℝ) * (1 / 2 : ℝ) ^ k *
          (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|)) ^ (2 : ℝ) =
        G₁ ^ 2 := by
    have hnorm : ∫ x : ℝ, f t x ^ 2 = 1 / 320 := by rw [hnorm_sq t]; norm_num
    have ha0 := ha_val 0 t
    have ha1 := ha_val 1 t
    change hermiteCoeff f 0 t = 1 / 20 at ha0
    change hermiteCoeff f 1 t = 0 at ha1
    have hsum : ∑ k ∈ Finset.range 2, (τ : ℝ) * (1 / 2 : ℝ) ^ k *
        (approxError (hermiteCoeff f) aHat k t - |hermiteCoeff f k t|) = -(τ : ℝ) / 40 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, approxError_def, ha0, ha1, aHat,
        ↓reduceIte, Nat.one_ne_zero]
      norm_num; ring
    rw [hnorm, hsum, Real.rpow_two]
    dsimp only [G₁]; ring
  have hG1_le : G₁ ^ 2 ≤ (1 : ℝ) ^ 2 / 5 := by
    have hsub : 0 ≤ (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ * Real.sqrt (1 / 320) - 1 / 40 := by
      rw [sub_nonneg, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num),
        show (1 / 40 : ℝ) = Real.sqrt ((1 / 40) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hnn : 0 ≤ G₁ := (show G₁ = (τ : ℝ) * ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
      Real.sqrt (1 / 320) - 1 / 40) by dsimp only [G₁]; ring) ▸ mul_nonneg τ.coe_nonneg hsub
    have hub : G₁ ≤ Real.sqrt 2 / Real.sqrt (3 / 4) * Real.sqrt (1 / 320) := by
      dsimp only [G₁, τ]
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]; linarith [Real.sqrt_nonneg 2]
    refine (pow_le_pow_left₀ hnn hub 2).trans ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨h_int, hc1, hc2⟩ := nonneg_const_sq_thresholds one_pos h_val hG1_le
  have hbound := hermite_modelingError_decay_bound (P := P) (T := 1) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) hγβ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) one_pos 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hX_meas' hξ_indep hξ_sub hexp'
    (fun _ _ ↦ aestronglyMeasurable_const) hf_meas' hf_mem' h_int hc1 hc2
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 2, 4, 4 / 3, 1 / 2, 1, 1 / 2, τ, 1, f, ξ,
    aHat, X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hξ_indep, hξ_sub, hf_meas', hf_mem',
    hX_meas', hexp', fun _ _ ↦ aestronglyMeasurable_const,
    by rw [approxError_def, ha_val 0 0]; simp [aHat]; norm_num,
    by rw [ha_val 2 0]; norm_num, h_int, hc1, hc2, hbound⟩

end ErrataAndWitnesses

end Papers.arxiv_2503_17532

end

