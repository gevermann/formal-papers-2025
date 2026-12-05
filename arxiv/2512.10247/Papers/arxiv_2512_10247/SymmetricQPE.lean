module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM
import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Symmetric Quantum Phase Estimation and High-Confidence Boosting (`arXiv:2512.10247`)

This module develops the self-contained, unconditional phase-estimation and high-confidence
amplification primitives used in the proof of Algorithm 1 (`alg:main`) of Chi-Fang Chen and
Robbie King, *"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`):

## Main definitions

* `compBasisProb`: marginal computational-basis measurement probability on the ancilla register.
* `centeredQftInv`, `ctrlSignedPow`, `sqpeUnitary`: centered inverse QFT, controlled signed
  powers `∑ |j⟩⟨j| ⊗ W^{j - M}`, and single-shot symmetric quantum phase estimation circuit.
* `sqpeState`, `distToTwoPiZ`: ideal QPE phase-register state and circular phase distance.
* `tensorPow`, `empiricalMedian`, `majorityBool`: `K`-fold product states, empirical median
  estimator, and majority vote.

## Main results

* `traceDistance_partialTraceLeft_pureState_le`, `abs_sum_compBasisProb_sub_le`: trace-distance
  and computational-basis probability stability under Hilbert-space state perturbation.
* `sqpeUnitary_mem_unitaryGroup`, `norm_sqpeUnitary_approx_eigenstate`: unitarity and linear
  sensitivity `M * η` of symmetric QPE on an `η`-approximate eigenstate.
* `sqpeState_good_prob_ge`: Dirichlet-kernel concentration proving
  `Pr[distToTwoPiZ(2π y / N - φ) ≤ 8π / N] ≥ 3/4` for all `M ≥ 1` and `φ : ℝ`.
* `tensorPow_bad_majority_prob_le`, `empiricalMedian_mem_of_majority`: `K`-fold Hoeffding
  amplification (via `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`) to failure probability
  at most `exp(-K / 8)`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Matrix

section PartialTraceAndMeasurement

/-- Tracing out the ancilla register of a product pure state `|χ⟩⟨χ| ⊗ |ψ⟩⟨ψ|` with `‖χ‖ = 1`
recovers `|ψ⟩⟨ψ|`. -/
theorem partialTraceLeft_pureState_prodState {α ι : Type*} [Fintype α]
    {χ : EuclideanSpace ℂ α} (hχ : ‖χ‖ = 1) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (Cslib.Quantum.prodState χ ψ)) =
      Cslib.Quantum.pureState ψ := by
  ext i j
  simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply,
    Cslib.Quantum.prodState_apply, star_mul']
  have hsum : ∑ a : α, χ.ofLp a * ψ.ofLp i * (star (χ.ofLp a) * star (ψ.ofLp j)) =
      (∑ a : α, χ.ofLp a * star (χ.ofLp a)) * (ψ.ofLp i * star (ψ.ofLp j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum]
  have hχ_one : ∑ a : α, χ.ofLp a * star (χ.ofLp a) = (1 : ℂ) := by
    have h1 : inner ℂ χ χ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hχ]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct, Pi.star_apply, mul_comm] using h1
  rw [hχ_one, one_mul]

/-- If a normalized bipartite state `Φ` is close to `|χ⟩ ⊗ |ψ⟩`, then its reduced density matrix
on `ι` is equally close to `|ψ⟩⟨ψ|` in trace distance. -/
theorem traceDistance_partialTraceLeft_pureState_le {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq ι]
    {Φ : EuclideanSpace ℂ (α × ι)}
    {χ : EuclideanSpace ℂ α} {ψ : EuclideanSpace ℂ ι}
    (hΦ : ‖Φ‖ = 1) (hχ : ‖χ‖ = 1) (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.traceDistance
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ))
        (Cslib.Quantum.pureState ψ) ≤
      ‖Φ - Cslib.Quantum.prodState χ ψ‖ := by
  classical
  rw [← partialTraceLeft_pureState_prodState hχ ψ]
  have hdp := Cslib.Quantum.traceDistance_partialTraceLeft_le
    (Cslib.Quantum.pureState Φ) (Cslib.Quantum.pureState (Cslib.Quantum.prodState χ ψ))
  have hprod_norm : ‖Cslib.Quantum.prodState χ ψ‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hχ, hψ, mul_one]
  exact hdp.trans (traceDistance_pureState_le_norm_sub hΦ hprod_norm)

/-- Marginal computational-basis measurement probability of outcome `a : α` on state `Φ`. -/
noncomputable def compBasisProb {α ι : Type*} [Fintype ι]
    (Φ : EuclideanSpace ℂ (α × ι)) (a : α) : ℝ :=
  ∑ i : ι, ‖Φ.ofLp (a, i)‖ ^ 2

/-- Sum formula for `compBasisProb`. -/
theorem compBasisProb_apply {α ι : Type*} [Fintype ι]
    (Φ : EuclideanSpace ℂ (α × ι)) (a : α) :
    compBasisProb Φ a = ∑ i : ι, ‖Φ.ofLp (a, i)‖ ^ 2 := by rfl

/-- `compBasisProb` is nonnegative. -/
theorem compBasisProb_nonneg {α ι : Type*} [Fintype ι]
    (Φ : EuclideanSpace ℂ (α × ι)) (a : α) :
    0 ≤ compBasisProb Φ a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `compBasisProb` on a product state `|χ⟩ ⊗ |ψ⟩` with unit `ψ` equals `‖χ_a‖²`. -/
theorem compBasisProb_prodState {α ι : Type*} [Fintype ι]
    (χ : EuclideanSpace ℂ α) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (a : α) :
    compBasisProb (Cslib.Quantum.prodState χ ψ) a = ‖χ.ofLp a‖ ^ 2 := by
  unfold compBasisProb
  simp only [Cslib.Quantum.prodState_apply, norm_mul, mul_pow, ← Finset.mul_sum]
  have hψsq : ∑ i : ι, ‖ψ.ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [hψsq, mul_one]

/-- Computational-basis POVM on the ancilla register `α` of `α × ι`. -/
private noncomputable def ancillaBasisPOVM {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] :
    Cslib.Quantum.POVM α (α × ι) where
  effect a := Matrix.diagonal fun p : α × ι ↦ if p.1 = a then (1 : ℂ) else 0
  posSemidef a := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro p
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]

/-- Event probabilities of measuring the ancilla register in the computational basis differ by at
most `‖Φ₁ - Φ₂‖` for normalized states `Φ₁, Φ₂`. -/
theorem abs_sum_compBasisProb_sub_le {α ι : Type*} [Fintype α] [Fintype ι]
    {Φ₁ Φ₂ : EuclideanSpace ℂ (α × ι)}
    (hΦ₁ : ‖Φ₁‖ = 1) (hΦ₂ : ‖Φ₂‖ = 1) (S : Finset α) :
    |(∑ a ∈ S, compBasisProb Φ₁ a) - (∑ a ∈ S, compBasisProb Φ₂ a)| ≤ ‖Φ₁ - Φ₂‖ := by
  classical
  have hprob_eq : ∀ (Φ : EuclideanSpace ℂ (α × ι)) (a : α),
      (ancillaBasisPOVM (α := α) (ι := ι)).densityProb (Cslib.Quantum.pureState Φ) a =
        compBasisProb Φ a := by
    intro Φ a
    rw [Cslib.Quantum.POVM.densityProb_pureState]
    simp only [Cslib.Quantum.POVM.prob, ancillaBasisPOVM, dotProduct, Matrix.mulVec_diagonal,
      Pi.star_apply, Fintype.sum_prod_type]
    have hsum : (∑ x : α, ∑ i : ι,
        star (Φ.ofLp (x, i)) * ((if x = a then (1 : ℂ) else 0) * Φ.ofLp (x, i))) =
        ∑ i : ι, ((‖Φ.ofLp (a, i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [↓reduceIte, one_mul, Complex.star_def, mul_comm (starRingEnd ℂ _),
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · intro x _ hxa
        simp [hxa]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum]
    simp [compBasisProb, -Complex.ofReal_pow]
  have hhel := (ancillaBasisPOVM (α := α) (ι := ι)).abs_sum_densityProb_sub_le_traceDistance S
    (Cslib.Quantum.isDensityMatrix_pureState hΦ₁)
    (Cslib.Quantum.isDensityMatrix_pureState hΦ₂)
  simp_rw [hprob_eq] at hhel
  exact hhel.trans (traceDistance_pureState_le_norm_sub hΦ₁ hΦ₂)

end PartialTraceAndMeasurement

section CenteredQFTAndSQPE

/-- Centered inverse QFT unitary on `Fin (2 * M + 1)` with signed exponent `j - M`:
`F_{y, j} = (2M + 1)^{-1/2} exp(-2π i y (j - M) / (2M + 1))`. -/
noncomputable def centeredQftInv (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.of fun y j ↦
    ((Real.sqrt (2 * M + 1 : ℕ))⁻¹ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) /
        ((2 * M + 1 : ℕ) : ℂ))

/-- `centeredQftInv M` is a unitary matrix for every `M : ℕ`. -/
theorem centeredQftInv_mem_unitaryGroup (M : ℕ) :
    centeredQftInv M ∈ Matrix.unitaryGroup (Fin (2 * M + 1)) ℂ := by
  set N : ℕ := 2 * M + 1
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_cne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, centeredQftInv, Matrix.of_apply,
    Matrix.one_apply, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  have hrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hN_rpos.le
  have hconj : ∀ j : Fin N,
      (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (y₂.val : ℂ) *
          (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (y₂.val : ℂ) *
          (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ) := fun j ↦ by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, map_intCast]
    ring
  have hterm : ∀ j : Fin N,
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (y₁.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp ((starRingEnd ℂ) (-2 * Real.pi * Complex.I * (y₂.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ)))) =
      ((N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) *
          (M : ℂ) / (N : ℂ))) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) /
          (N : ℂ))) ^ j.val := by
    intro j
    rw [hconj j]
    have hmul :
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (y₁.val : ℂ) *
              (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (y₂.val : ℂ) *
              (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (y₁.val : ℂ) *
              (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (y₂.val : ℂ) *
              (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) := by ring
    rw [hmul, hrt, ← Complex.exp_add, ← Complex.exp_nat_mul]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hsum_eq : ∑ j : Fin N,
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (y₁.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp ((starRingEnd ℂ) (-2 * Real.pi * Complex.I * (y₂.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ)))) =
      ((N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) *
          (M : ℂ) / (N : ℂ))) *
        ∑ j : Fin N, (Complex.exp (-2 * Real.pi * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) /
          (N : ℂ))) ^ j.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  change (∑ j : Fin N,
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (y₁.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp ((starRingEnd ℂ) (-2 * Real.pi * Complex.I * (y₂.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))))) = _
  rw [hsum_eq]
  by_cases hy : y₁ = y₂
  · subst hy
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hN_cne]
  · simp only [hy, ↓reduceIte]
    set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) / (N : ℂ))
    have hsum_zero : ∑ j : Fin N, ζ ^ j.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) N]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hdiff_eq : ((y₁.val : ℤ) - (y₂.val : ℤ) : ℂ) = -((k : ℂ) * (N : ℂ)) := by
          have h2 : -2 * (Real.pi : ℂ) * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) =
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by
            have := congrArg (· * (N : ℂ)) hk
            rwa [div_mul_cancel₀ _ hN_cne] at this
          have hfac : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
          apply mul_left_cancel₀ hfac
          push_cast
          linear_combination -h2
        have hint : (y₁.val : ℤ) - (y₂.val : ℤ) = -(k * (N : ℤ)) := by
          exact_mod_cast hdiff_eq
        have hlt1 : -((N : ℤ)) < (y₁.val : ℤ) - (y₂.val : ℤ) := by omega
        have hlt2 : (y₁.val : ℤ) - (y₂.val : ℤ) < (N : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0
        have hval : y₁.val = y₂.val := by omega
        exact hy (Fin.ext hval)
      have hζN : ζ ^ N = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I *
            ((y₁.val : ℂ) - (y₂.val : ℂ)) / (N : ℂ)) =
            (((y₂.val : ℤ) - (y₁.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          field_simp [hN_cne]
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hgeom := geom_sum_mul ζ N
      rw [hζN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hsum_zero, mul_zero]

/-- Controlled signed powers `∑_{j : Fin (2M+1)} |j⟩⟨j| ⊗ W^{j - M}` of an operator `W`. -/
noncomputable def ctrlSignedPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (W : Matrix ι ι ℂ) :
    Matrix (Fin (2 * M + 1) × ι) (Fin (2 * M + 1) × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      (if M ≤ p.1.val then W ^ (p.1.val - M) else Wᴴ ^ (M - p.1.val)) p.2 q.2
    else 0

/-- Entry formula for `ctrlSignedPow`. -/
theorem ctrlSignedPow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (W : Matrix ι ι ℂ) (p q : Fin (2 * M + 1) × ι) :
    ctrlSignedPow M W p q =
      if p.1 = q.1 then
        (if M ≤ p.1.val then W ^ (p.1.val - M) else Wᴴ ^ (M - p.1.val)) p.2 q.2
      else 0 := by rfl

/-- Signed power helper `signedPow M W j = W^{j - M}` (using `Wᴴ` for negative exponents). -/
noncomputable def signedPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (W : Matrix ι ι ℂ) (j : Fin (2 * M + 1)) : Matrix ι ι ℂ :=
  if M ≤ j.val then W ^ (j.val - M) else Wᴴ ^ (M - j.val)

/-- Every signed power of a unitary is unitary. -/
theorem signedPow_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (M : ℕ) (j : Fin (2 * M + 1)) :
    signedPow M W j ∈ Matrix.unitaryGroup ι ℂ := by
  unfold signedPow
  split_ifs
  · exact Submonoid.pow_mem _ hW _
  · have hWstar : Wᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hW
    exact Submonoid.pow_mem _ hWstar _

/-- `ctrlSignedPow M W` is unitary whenever `W` is unitary. -/
theorem ctrlSignedPow_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (M : ℕ) :
    ctrlSignedPow M W ∈ Matrix.unitaryGroup (Fin (2 * M + 1) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlSignedPow, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · have hsum : ∑ k : Fin (2 * M + 1), ∑ i : ι,
        (if p.1 = k then signedPow M W p.1 p.2 i else 0) *
        star (if q.1 = k then signedPow M W q.1 q.2 i else 0) =
        ∑ i : ι, signedPow M W p.1 p.2 i * star (signedPow M W p.1 q.2 i) := by
      rw [Finset.sum_eq_single p.1]
      · simp [hpq]
      · intro k _ hkp; simp [Ne.symm hkp]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    change (∑ k : Fin (2 * M + 1), ∑ i : ι,
        (if p.1 = k then signedPow M W p.1 p.2 i else 0) *
        star (if q.1 = k then signedPow M W q.1 q.2 i else 0)) = _
    rw [hsum]
    have hunit := Matrix.mem_unitaryGroup_iff.mp (signedPow_mem_unitaryGroup hW M p.1)
    have hent := congrFun (congrFun hunit p.2) q.2
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hent
    rw [hent]
    by_cases hp2 : p.2 = q.2
    · have hpq_eq : p = q := Prod.ext hpq hp2
      simp [hpq_eq]
    · have hpq_ne : p ≠ q := fun h ↦ hp2 (congrArg Prod.snd h)
      simp [hp2, hpq_ne]
  · have hpq_ne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
    simp only [hpq_ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : p.1 = k
    · have h2 : q.1 ≠ k := fun hk ↦ hpq (h1.trans hk.symm)
      simp [h1, h2]
    · simp [h1]

/-- Single-shot symmetric quantum phase estimation unitary on `Fin (2 * M + 1) × ι`:
`(F_M ⊗ I) (∑_j |j⟩⟨j| ⊗ W^{j - M}) (F_M† ⊗ I)`. -/
noncomputable def sqpeUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (W : Matrix ι ι ℂ) :
    Matrix (Fin (2 * M + 1) × ι) (Fin (2 * M + 1) × ι) ℂ :=
  (centeredQftInv M ⊗ₖ (1 : Matrix ι ι ℂ)) * ctrlSignedPow M W *
    ((centeredQftInv M)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ))

/-- Product formula for `sqpeUnitary`. -/
theorem sqpeUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (W : Matrix ι ι ℂ) :
    sqpeUnitary M W =
      (centeredQftInv M ⊗ₖ (1 : Matrix ι ι ℂ)) * ctrlSignedPow M W *
        ((centeredQftInv M)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) := by rfl

/-- Helper: `U ⊗ₖ 1` is unitary whenever `U` is unitary. -/
theorem kronecker_one_mem_unitaryGroup {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (U ⊗ₖ (1 : Matrix ι ι ℂ)) ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hU' := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU'
  rw [hU', Matrix.one_kronecker_one]

/-- `sqpeUnitary M W` is unitary whenever `W` is unitary. -/
theorem sqpeUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (M : ℕ) :
    sqpeUnitary M W ∈ Matrix.unitaryGroup (Fin (2 * M + 1) × ι) ℂ := by
  have hF := kronecker_one_mem_unitaryGroup (ι := ι) (centeredQftInv_mem_unitaryGroup M)
  have hFstar : ((centeredQftInv M)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) ∈
      Matrix.unitaryGroup (Fin (2 * M + 1) × ι) ℂ := by
    have h := kronecker_one_mem_unitaryGroup (ι := ι)
      (by simpa [Matrix.star_eq_conjTranspose] using
        Unitary.star_mem (centeredQftInv_mem_unitaryGroup M))
    exact h
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hF (ctrlSignedPow_mem_unitaryGroup hW M)) hFstar

/-- Ideal phase-register output state of symmetric QPE on an exact eigenstate with phase `φ : ℝ`. -/
noncomputable def sqpeState (M : ℕ) (φ : ℝ) : EuclideanSpace ℂ (Fin (2 * M + 1)) :=
  WithLp.toLp 2 fun y : Fin (2 * M + 1) ↦
    (((2 * M + 1 : ℕ) : ℂ)⁻¹) *
      ∑ j : Fin (2 * M + 1),
        Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) *
          ((φ : ℂ) - 2 * Real.pi * (y.val : ℂ) / ((2 * M + 1 : ℕ) : ℂ)))

/-- `sqpeState M φ` is a unit vector for every `M : ℕ` and `φ : ℝ`. -/
theorem norm_sqpeState (M : ℕ) (φ : ℝ) : ‖sqpeState M φ‖ = 1 := by
  set N : ℕ := 2 * M + 1
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun j : Fin N ↦
    ((Real.sqrt (N : ℝ))⁻¹ : ℂ) *
      Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin N, ‖v.ofLp j‖ ^ 2 = (N : ℝ)⁻¹ := fun j ↦ by
        simp only [v, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hexp : ‖Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ))‖ =
          1 := by
          have harg : Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ) =
              (((((j.val : ℤ) - (M : ℤ) : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one, inv_pow, Real.sq_sqrt hN_rpos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hN_rpos.ne']
    nlinarith [norm_nonneg v]
  have heq : sqpeState M φ = (centeredQftInv M).toEuclideanLin v := by
    ext y
    simp only [sqpeState, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      centeredQftInv, Matrix.of_apply, v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      exact_mod_cast Real.mul_self_sqrt hN_rpos.le
    calc
      (N : ℂ)⁻¹ * Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) *
          ((φ : ℂ) - 2 * Real.pi * (y.val : ℂ) / (N : ℂ)))
        = (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) *
                (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
              Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ))) := by
          rw [hrt, ← Complex.exp_add]
          congr 2
          ring
      _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) *
              (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
            Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ))) := by ring
  rw [heq]
  have h1 : ‖(centeredQftInv M).toEuclideanLin v‖ ≤ ‖v‖ := by
    rw [← toEuclideanCLM_apply_eq]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredQftInv M) v‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredQftInv M)‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredQftInv M)).le_opNorm v
      _ = ‖centeredQftInv M‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 1 * ‖v‖ := by
          gcongr; exact l2_opNorm_unitary_le_one (centeredQftInv_mem_unitaryGroup M)
      _ = ‖v‖ := one_mul _
  have hFstar : (centeredQftInv M)ᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mem (centeredQftInv_mem_unitaryGroup M)
  have hFF : (centeredQftInv M)ᴴ * centeredQftInv M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (centeredQftInv_mem_unitaryGroup M)
  have h2 : ‖v‖ ≤ ‖(centeredQftInv M).toEuclideanLin v‖ := by
    calc
      ‖v‖ = ‖((centeredQftInv M)ᴴ * centeredQftInv M).toEuclideanLin v‖ := by
          rw [hFF, toEuclideanLin_one_apply]
      _ = ‖(centeredQftInv M)ᴴ.toEuclideanLin ((centeredQftInv M).toEuclideanLin v)‖ := by
          rw [toEuclideanLin_mul_apply]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredQftInv M)ᴴ
            ((centeredQftInv M).toEuclideanLin v)‖ := by rw [toEuclideanCLM_apply_eq]
      _ ≤ ‖(centeredQftInv M)ᴴ‖ * ‖(centeredQftInv M).toEuclideanLin v‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]
          exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredQftInv M)ᴴ).le_opNorm _
      _ ≤ 1 * ‖(centeredQftInv M).toEuclideanLin v‖ := by
          gcongr; exact l2_opNorm_unitary_le_one hFstar
      _ = ‖(centeredQftInv M).toEuclideanLin v‖ := one_mul _
  rw [le_antisymm h1 h2, hv_norm]

/-- Applying a unitary matrix via `toEuclideanLin` preserves Euclidean norm on any finite space. -/
theorem norm_toEuclideanLin_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (v : EuclideanSpace ℂ α) :
    ‖U.toEuclideanLin v‖ = ‖v‖ := by
  have h1 : ‖U.toEuclideanLin v‖ ≤ ‖v‖ := by
    rw [← toEuclideanCLM_apply_eq]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U).le_opNorm v
      _ = ‖U‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 1 * ‖v‖ := by gcongr; exact l2_opNorm_unitary_le_one hU
      _ = ‖v‖ := one_mul _
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : ‖v‖ ≤ ‖U.toEuclideanLin v‖ := by
    calc
      ‖v‖ = ‖(Uᴴ * U).toEuclideanLin v‖ := by rw [hUU, toEuclideanLin_one_apply]
      _ = ‖Uᴴ.toEuclideanLin (U.toEuclideanLin v)‖ := by rw [toEuclideanLin_mul_apply]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ (U.toEuclideanLin v)‖ := by
          rw [toEuclideanCLM_apply_eq]
      _ ≤ ‖Uᴴ‖ * ‖U.toEuclideanLin v‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]
          exact (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ).le_opNorm _
      _ ≤ 1 * ‖U.toEuclideanLin v‖ := by gcongr; exact l2_opNorm_unitary_le_one hUstar
      _ = ‖U.toEuclideanLin v‖ := one_mul _
  exact le_antisymm h1 h2

/-- Approximate-eigenstate power sensitivity: if `‖W w - e^{i φ} w‖ ≤ η` for unitary `W`, then
`‖W^k w - e^{i k φ} w‖ ≤ k * η` and `‖(Wᴴ)^k w - e^{-i k φ} w‖ ≤ k * η`. -/
private theorem norm_pow_approx_eigenstate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {w : EuclideanSpace ℂ ι} {φ η : ℝ}
    (happrox : ‖W.toEuclideanLin w - Complex.exp (Complex.I * (φ : ℂ)) • w‖ ≤ η) :
    (∀ k : ℕ, ‖(W ^ k).toEuclideanLin w - Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) • w‖ ≤
        (k : ℝ) * η) ∧
    (∀ k : ℕ, ‖(Wᴴ ^ k).toEuclideanLin w - Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) • w‖ ≤
        (k : ℝ) * η) := by
  have hpos : ∀ {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (α : ℝ),
      ‖U.toEuclideanLin w - Complex.exp (Complex.I * (α : ℂ)) • w‖ ≤ η →
      ∀ k : ℕ, ‖(U ^ k).toEuclideanLin w -
        Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) • w‖ ≤ (k : ℝ) * η := by
    intro U hU α hUapprox k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit : (U ^ (m + 1)).toEuclideanLin w -
          Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (α : ℂ)) • w =
          U.toEuclideanLin ((U ^ m).toEuclideanLin w -
            Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) • w) +
          Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) •
            (U.toEuclideanLin w - Complex.exp (Complex.I * (α : ℂ)) • w) := by
        rw [pow_succ', toEuclideanLin_mul_apply, map_sub, map_smul, smul_sub, smul_smul,
          ← Complex.exp_add]
        have harg : Complex.I * (m : ℂ) * (α : ℂ) + Complex.I * (α : ℂ) =
            Complex.I * ((m + 1 : ℕ) : ℂ) * (α : ℂ) := by push_cast; ring
        rw [harg]
        abel
      rw [hsplit]
      have hexp1 : ‖Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))‖ = 1 := by
        have harg : Complex.I * (m : ℂ) * (α : ℂ) = (((m : ℝ) * α : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      calc
        ‖U.toEuclideanLin ((U ^ m).toEuclideanLin w -
            Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) • w) +
          Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) •
            (U.toEuclideanLin w - Complex.exp (Complex.I * (α : ℂ)) • w)‖
          ≤ ‖U.toEuclideanLin ((U ^ m).toEuclideanLin w -
              Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) • w)‖ +
            ‖Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) •
              (U.toEuclideanLin w - Complex.exp (Complex.I * (α : ℂ)) • w)‖ := norm_add_le _ _
        _ = ‖(U ^ m).toEuclideanLin w - Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) • w‖ +
            ‖U.toEuclideanLin w - Complex.exp (Complex.I * (α : ℂ)) • w‖ := by
            rw [norm_toEuclideanLin_of_unitary hU, norm_smul, hexp1, one_mul]
        _ ≤ (m : ℝ) * η + η := add_le_add ih hUapprox
        _ = ((m + 1 : ℕ) : ℝ) * η := by push_cast; ring
  refine ⟨hpos hW φ happrox, ?_⟩
  have hWstar : Wᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hW
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have happrox_star : ‖Wᴴ.toEuclideanLin w - Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • w‖ ≤ η := by
    have heq : Wᴴ.toEuclideanLin w - Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • w =
        (-Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))) •
          Wᴴ.toEuclideanLin (W.toEuclideanLin w - Complex.exp (Complex.I * (φ : ℂ)) • w) := by
      rw [map_sub, map_smul, ← toEuclideanLin_mul_apply, hWW, toEuclideanLin_one_apply,
        smul_sub, smul_smul, neg_smul, neg_mul, ← Complex.exp_add]
      have h0 : Complex.I * ((-φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, neg_smul, one_smul]
      abel
    rw [heq, norm_smul, norm_neg, norm_toEuclideanLin_of_unitary hWstar]
    have hexp1 : ‖Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rwa [hexp1, one_mul]
  intro k
  have h := hpos hWstar (-φ) happrox_star k
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((-φ : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rwa [hexp]

/-- Approximate-eigenstate stability of symmetric QPE: if `‖W w - e^{i φ} w‖ ≤ η` (`0 ≤ η`,
`W` unitary), then `‖sqpeUnitary M W (|0⟩ ⊗ w) - |sqpeState M φ⟩ ⊗ w‖ ≤ M * η`. -/
theorem norm_sqpeUnitary_approx_eigenstate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {w : EuclideanSpace ℂ ι} {φ η : ℝ} (hη : 0 ≤ η)
    (happrox : ‖W.toEuclideanLin w - Complex.exp (Complex.I * (φ : ℂ)) • w‖ ≤ η) (M : ℕ) :
    ‖(sqpeUnitary M W).toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (⟨0, Nat.succ_pos _⟩ : Fin (2 * M + 1))) w) -
      Cslib.Quantum.prodState (sqpeState M φ) w‖ ≤ (M : ℝ) * η := by
  let N : ℕ := 2 * M + 1
  let z0 : Fin N := ⟨0, Nat.succ_pos _⟩
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set F : Matrix (Fin N) (Fin N) ℂ := centeredQftInv M
  set v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun j : Fin N ↦
    ((Real.sqrt (N : ℝ))⁻¹ : ℂ) *
      Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ))
  -- Step 1: `(F ⊗ I) (v ⊗ w) = sqpeState M φ ⊗ w`.
  have hFv : (F ⊗ₖ (1 : Matrix ι ι ℂ)).toEuclideanLin (Cslib.Quantum.prodState v w) =
      Cslib.Quantum.prodState (sqpeState M φ) w := by
    ext ⟨y, i⟩
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Cslib.Quantum.prodState_apply,
      Fintype.sum_prod_type]
    have hsum : ∑ j : Fin N, ∑ k : ι, F y j * (if i =
      k then (1 : ℂ) else 0) * (v.ofLp j * w.ofLp k) =
        (∑ j : Fin N, F y j * v.ofLp j) * w.ofLp i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    congr 1
    simp only [sqpeState, WithLp.ofLp_toLp, F, centeredQftInv, Matrix.of_apply, v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      exact_mod_cast Real.mul_self_sqrt hN_rpos.le
    calc
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) *
            (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        = (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) *
                (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
              Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ))) := by ring
      _ = (N : ℂ)⁻¹ * Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) *
            ((φ : ℂ) - 2 * Real.pi * (y.val : ℂ) / (N : ℂ))) := by
          rw [hrt, ← Complex.exp_add]
          congr 2
          ring
  -- Step 2: `(F† ⊗ I) (|0⟩ ⊗ w) = |+⟩ ⊗ w`.
  set u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun _ : Fin N ↦ ((Real.sqrt (N : ℝ))⁻¹ : ℂ)
  have hF0 : (Fᴴ ⊗ₖ (1 : Matrix ι ι ℂ)).toEuclideanLin
      (Cslib.Quantum.prodState (Cslib.Quantum.ket z0) w) =
      Cslib.Quantum.prodState u w := by
    ext ⟨j, i⟩
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Cslib.Quantum.prodState_apply,
      Cslib.Quantum.ket_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single i]
      · simp [F, centeredQftInv, z0, u, N]
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hkz; simp [hkz]
    · intro h; exact absurd (Finset.mem_univ z0) h
  -- Step 3: Pull out the unitary `F ⊗ I` and bound block-by-block.
  change ‖(sqpeUnitary M W).toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0) w) -
      Cslib.Quantum.prodState (sqpeState M φ) w‖ ≤ (M : ℝ) * η
  rw [← hFv, sqpeUnitary, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  change ‖(F ⊗ₖ (1 : Matrix ι ι ℂ)).toEuclideanLin
        ((ctrlSignedPow M W).toEuclideanLin
          ((Fᴴ ⊗ₖ (1 : Matrix ι ι ℂ)).toEuclideanLin
            (Cslib.Quantum.prodState (Cslib.Quantum.ket z0) w))) -
      (F ⊗ₖ (1 : Matrix ι ι ℂ)).toEuclideanLin (Cslib.Quantum.prodState v w)‖ ≤ (M : ℝ) * η
  rw [hF0, ← map_sub,
    norm_toEuclideanLin_of_unitary
      (kronecker_one_mem_unitaryGroup (ι := ι) (centeredQftInv_mem_unitaryGroup M))]
  have hpow := norm_pow_approx_eigenstate hW happrox
  have hsq : ‖(ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
      Cslib.Quantum.prodState v w‖ ^ 2 ≤ ((M : ℝ) * η) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hblock : ∀ j : Fin N,
        ∑ i : ι, ‖((ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
            Cslib.Quantum.prodState v w).ofLp (j, i)‖ ^ 2 ≤
          (N : ℝ)⁻¹ * ((M : ℝ) * η) ^ 2 := by
      intro j
      have hvec : (WithLp.toLp 2 fun i : ι ↦
          ((ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
            Cslib.Quantum.prodState v w).ofLp (j, i)) =
          ((Real.sqrt (N : ℝ))⁻¹ : ℂ) •
            ((signedPow M W j).toEuclideanLin w -
              Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ)) • w) := by
        ext i
        simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, ctrlSignedPow, Matrix.of_apply, Cslib.Quantum.prodState_apply, u, v,
          PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          change (∑ x : ι, signedPow M W j i x * ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * w.ofLp x)) - _ = _
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ by ring
          · ring
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hnorm_eq : ∑ i : ι, ‖((ctrlSignedPow M W).toEuclideanLin
            (Cslib.Quantum.prodState u w) - Cslib.Quantum.prodState v w).ofLp (j, i)‖ ^ 2 =
          (N : ℝ)⁻¹ * ‖(signedPow M W j).toEuclideanLin w -
            Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ)) • w‖ ^ 2 := by
        have h1 : ∑ i : ι, ‖((ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
              Cslib.Quantum.prodState v w).ofLp (j, i)‖ ^ 2 =
            ‖WithLp.toLp 2 fun i : ι ↦
              ((ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
                Cslib.Quantum.prodState v w).ofLp (j, i)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        rw [h1, hvec, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hN_rpos.le]
      rw [hnorm_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_rpos.le)
      have hj_le : ‖(signedPow M W j).toEuclideanLin w -
          Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ)) • w‖ ≤
          (M : ℝ) * η := by
        unfold signedPow
        split_ifs with hle
        · have hsub : (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) = ((j.val - M : ℕ) : ℂ) := by
            have : (j.val : ℤ) - (M : ℤ) = ((j.val - M : ℕ) : ℤ) := by omega
            exact_mod_cast this
          rw [hsub]
          refine (hpow.1 (j.val - M)).trans ?_
          have hjm : ((j.val - M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : j.val - M ≤ M)
          exact mul_le_mul_of_nonneg_right hjm hη
        · have hsub : Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (φ : ℂ) =
              -Complex.I * ((M - j.val : ℕ) : ℂ) * (φ : ℂ) := by
            have : (j.val : ℤ) - (M : ℤ) = -((M - j.val : ℕ) : ℤ) := by omega
            rw [this]; push_cast; ring
          rw [hsub]
          refine (hpow.2 (M - j.val)).trans ?_
          have hjm : ((M - j.val : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - j.val ≤ M)
          exact mul_le_mul_of_nonneg_right hjm hη
      exact pow_le_pow_left₀ (norm_nonneg _) hj_le 2
    calc
      ∑ j : Fin N, ∑ i : ι, ‖((ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
          Cslib.Quantum.prodState v w).ofLp (j, i)‖ ^ 2
        ≤ ∑ _j : Fin N, (N : ℝ)⁻¹ * ((M : ℝ) * η) ^ 2 := Finset.sum_le_sum fun j _ ↦ hblock j
      _ = ((M : ℝ) * η) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hN_rpos.ne', one_mul]
  nlinarith [norm_nonneg ((ctrlSignedPow M W).toEuclideanLin (Cslib.Quantum.prodState u w) -
      Cslib.Quantum.prodState v w), mul_nonneg (Nat.cast_nonneg M) hη]

end CenteredQFTAndSQPE

section DirichletConcentration

/-- Circular distance of an angle `θ : ℝ` to `2π ℤ`:
`distToTwoPiZ θ = |θ - 2π round(θ / (2π))| ∈ [0, π]`. -/
noncomputable def distToTwoPiZ (θ : ℝ) : ℝ :=
  |θ - 2 * Real.pi * (round (θ / (2 * Real.pi)) : ℝ)|

/-- `distToTwoPiZ θ` is attained at an integer multiple of `2π`. -/
theorem exists_int_abs_sub_eq_distToTwoPiZ (θ : ℝ) :
    ∃ k : ℤ, |θ - 2 * Real.pi * (k : ℝ)| = distToTwoPiZ θ := by
  exact ⟨round (θ / (2 * Real.pi)), rfl⟩

/-- `distToTwoPiZ θ` is always in `[0, π]`. -/
theorem distToTwoPiZ_mem_Icc (θ : ℝ) : 0 ≤ distToTwoPiZ θ ∧ distToTwoPiZ θ ≤ Real.pi := by
  refine ⟨abs_nonneg _, ?_⟩
  unfold distToTwoPiZ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hround := abs_sub_round (θ / (2 * Real.pi))
  have heq : θ - 2 * Real.pi * (round (θ / (2 * Real.pi)) : ℝ) =
      (2 * Real.pi) * (θ / (2 * Real.pi) - (round (θ / (2 * Real.pi)) : ℝ)) := by
    field_simp [h2pi.ne']
  rw [heq, abs_mul, abs_of_pos h2pi]
  nlinarith

/-- `distToTwoPiZ θ` is bounded by `|θ - 2π k|` for every integer `k : ℤ`. -/
theorem distToTwoPiZ_le_abs_sub (θ : ℝ) (k : ℤ) :
    distToTwoPiZ θ ≤ |θ - 2 * Real.pi * (k : ℝ)| := by
  unfold distToTwoPiZ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 : |θ / (2 * Real.pi) - (round (θ / (2 * Real.pi)) : ℝ)| ≤
      |θ / (2 * Real.pi) - (k : ℝ)| := by
    by_cases hge : (1 / 2 : ℝ) ≤ |θ / (2 * Real.pi) - (k : ℝ)|
    · exact (abs_sub_round _).trans hge
    · push Not at hge
      rw [abs_lt] at hge
      have hreq : round (θ / (2 * Real.pi)) = k := by
        rw [round_eq_iff]
        constructor <;> linarith
      rw [hreq]
  have heq1 : θ - 2 * Real.pi * (round (θ / (2 * Real.pi)) : ℝ) =
      (2 * Real.pi) * (θ / (2 * Real.pi) - (round (θ / (2 * Real.pi)) : ℝ)) := by
    field_simp [h2pi.ne']
  have heq2 : θ - 2 * Real.pi * (k : ℝ) =
      (2 * Real.pi) * (θ / (2 * Real.pi) - (k : ℝ)) := by
    field_simp [h2pi.ne']
  rw [heq1, heq2, abs_mul (2 * Real.pi), abs_mul (2 * Real.pi), abs_of_pos h2pi]
  exact mul_le_mul_of_nonneg_left h1 h2pi.le

/-- `cos` is 1-Lipschitz with respect to the circular distance `distToTwoPiZ`. -/
theorem abs_cos_sub_cos_le_distToTwoPiZ (α β : ℝ) :
    |Real.cos α - Real.cos β| ≤ distToTwoPiZ (α - β) := by
  set k : ℤ := round ((α - β) / (2 * Real.pi))
  have hper : Real.cos (β + 2 * Real.pi * (k : ℝ)) = Real.cos β := by
    rw [mul_comm (2 * Real.pi) (k : ℝ)]
    exact Real.cos_add_int_mul_two_pi β k
  rw [← hper]
  have hlip : |Real.cos α - Real.cos (β + 2 * Real.pi * (k : ℝ))| ≤
      |α - (β + 2 * Real.pi * (k : ℝ))| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul α (β + 2 * Real.pi * (k : ℝ))
  have heq : α - (β + 2 * Real.pi * (k : ℝ)) = α - β - 2 * Real.pi * (k : ℝ) := by ring
  rwa [heq] at hlip

/-- Closed-form Dirichlet-kernel bound for `sqpeState M φ`:
whenever `distToTwoPiZ (2π y / N - φ) > 0`,
`‖(sqpeState M φ).ofLp y‖ ≤ π / (N * distToTwoPiZ (2π y / N - φ))`. -/
theorem norm_sqpeState_le {M : ℕ} {φ : ℝ} {y : Fin (2 * M + 1)}
    (hd_pos : 0 < distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / ((2 * M + 1 : ℕ) : ℝ) - φ)) :
    ‖(sqpeState M φ).ofLp y‖ ≤
      Real.pi / (((2 * M + 1 : ℕ) : ℝ) *
        distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / ((2 * M + 1 : ℕ) : ℝ) - φ)) := by
  let N : ℕ := 2 * M + 1
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set δ : ℝ := φ - 2 * Real.pi * (y.val : ℝ) / (N : ℝ)
  set d : ℝ := distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ)
  have hd_pos' : 0 < d := hd_pos
  have hd_mem : 0 ≤ d ∧ d ≤ Real.pi := distToTwoPiZ_mem_Icc _
  have hsum_bd : ‖∑ j : Fin N, Complex.exp (Complex.I * (((j.val : ℤ) -
    (M : ℤ) : ℤ) : ℂ) * (δ : ℂ))‖ ≤
      1 / Real.sin (d / 2) := by
    set ζ : ℂ := Complex.exp (Complex.I * (δ : ℂ))
    have hpull : ∑ j : Fin N, Complex.exp (Complex.I * (((j.val : ℤ) -
      (M : ℤ) : ℤ) : ℂ) * (δ : ℂ)) =
        Complex.exp (-Complex.I * (M : ℂ) * (δ : ℂ)) * ∑ j ∈ Finset.range N, ζ ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Complex.exp (Complex.I * (((j : ℤ) - (M : ℤ) : ℤ) : ℂ) * (δ : ℂ))) N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hnorm_pre : ‖Complex.exp (-Complex.I * (M : ℂ) * (δ : ℂ))‖ = 1 := by
      have harg : -Complex.I * (M : ℂ) * (δ : ℂ) = ((-(M * δ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hnorm_sub : ‖ζ - 1‖ = 2 * Real.sin (d / 2) := by
      set k : ℤ := round ((2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) / (2 * Real.pi))
      set α : ℝ := 2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ - 2 * Real.pi * (k : ℝ)
      have hd_eq : d = |α| := rfl
      have hζ_eq : ζ = Complex.exp (-Complex.I * (α : ℂ)) := by
        simp only [ζ]
        have hdiff : Complex.I * (δ : ℂ) - (-Complex.I * (α : ℂ)) =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [δ, α]; push_cast; ring
        have h1 : Complex.I * (δ : ℂ) =
            -Complex.I * (α : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hdiff
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hζ_eq]
      have hfactor : Complex.exp (-Complex.I * (α : ℂ)) - 1 =
          Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : -Complex.I * ((α / 2 : ℝ) : ℂ) + -Complex.I * ((α / 2 : ℝ) : ℂ) =
            -Complex.I * (α : ℂ) := by push_cast; ring
        have h2 : -Complex.I * ((α / 2 : ℝ) : ℂ) + Complex.I * ((α / 2 : ℝ) : ℂ) = 0 := by ring
        rw [h1, h2, Complex.exp_zero]
      rw [hfactor, norm_mul]
      have h1 : ‖Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((α / 2 : ℝ) : ℂ) = ((-(α / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have h2 : Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) =
          -2 * Complex.I * (Real.sin (α / 2) : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have ha1 : -Complex.I * ((α / 2 : ℝ) : ℂ) = -(((α / 2 : ℝ) : ℂ) * Complex.I) := by ring
        have ha2 : Complex.I * ((α / 2 : ℝ) : ℂ) = ((α / 2 : ℝ) : ℂ) * Complex.I := by ring
        rw [ha1, ha2]
        field_simp [Complex.I_ne_zero]
        ring_nf
        simp
        ring
      rw [h1, one_mul, h2, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hsin_abs : |Real.sin (α / 2)| = Real.sin (d / 2) := by
        rw [hd_eq]
        rcases le_total 0 α with hα | hα
        · rw [abs_of_nonneg hα, abs_of_nonneg]
          apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          have hle := hd_mem.2
          rw [hd_eq, abs_of_nonneg hα] at hle
          linarith
        · rw [abs_of_nonpos hα]
          have hneg : Real.sin (α / 2) = -Real.sin (-α / 2) := by
            rw [← Real.sin_neg]; congr 1; ring
          rw [hneg, abs_neg, abs_of_nonneg]
          apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          have hle := hd_mem.2
          rw [hd_eq, abs_of_nonpos hα] at hle
          linarith
      rw [hsin_abs]
    have hsin_pos : 0 < Real.sin (d / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hd_pos']) (by linarith [hd_mem.2, Real.pi_pos])
    have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = ζ ^ N - 1 := geom_sum_mul ζ N
    have hζN_norm : ‖ζ ^ N - 1‖ ≤ 2 := by
      calc
        ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by
            rw [norm_pow, norm_one]
            have hζ1 : ‖ζ‖ = 1 := by
              simp only [ζ]
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
            rw [hζ1, one_pow]
        _ = 2 := by norm_num
    rw [hpull, norm_mul, hnorm_pre, one_mul, le_div_iff₀ hsin_pos]
    have hprod_norm : ‖∑ j ∈ Finset.range N, ζ ^ j‖ * (2 * Real.sin (d / 2)) ≤ 2 := by
      rw [← hnorm_sub, ← norm_mul, hgeom]
      exact hζN_norm
    linarith
  have hjordan : (2 / Real.pi) * (d / 2) ≤ Real.sin (d / 2) :=
    Real.mul_le_sin (by linarith [hd_mem.1]) (by linarith [hd_mem.2])
  have hsin_pos : 0 < Real.sin (d / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hd_pos']) (by linarith [hd_mem.2, Real.pi_pos])
  have h1_sin : 1 / Real.sin (d / 2) ≤ Real.pi / d := by
    rw [div_le_div_iff₀ hsin_pos hd_pos']
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 := mul_le_mul_of_nonneg_left hjordan hpi_pos.le
    have hsimp : Real.pi * (2 / Real.pi * (d / 2)) = d := by field_simp [hpi_pos.ne']
    linarith
  have heval : (sqpeState M φ).ofLp y =
      ((N : ℂ)⁻¹) *
        ∑ j : Fin N, Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (δ : ℂ)) := by
    simp only [sqpeState, WithLp.ofLp_toLp, δ, N]
    push_cast; rfl
  rw [heval, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ j : Fin N, Complex.exp (Complex.I * (((j.val : ℤ) - (M : ℤ) : ℤ) : ℂ) * (δ : ℂ))‖
      ≤ (N : ℝ)⁻¹ * (Real.pi / d) :=
        mul_le_mul_of_nonneg_left (hsum_bd.trans h1_sin) (inv_nonneg.mpr hN_rpos.le)
    _ = Real.pi / ((N : ℝ) * d) := by field_simp [hN_rpos.ne', hd_pos'.ne']

/-- Telescoping bound `∑_{k=3}^{n} 1 / k^2 ≤ 1 / 2` for all `n : ℕ`. -/
private theorem sum_inv_sq_from_three_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 := by
  have hstep : ∀ k : ℕ, 3 ≤ k →
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', div_le_div_iff₀ (pow_pos hk_pos 2)
      (mul_pos hk1_pos hk_pos), hcast]
    nlinarith
  have htele : ∀ m : ℕ, ∑ i ∈ Finset.range m,
      ((1 : ℝ) / ((i + 2 : ℕ) : ℝ) - 1 / ((i + 3 : ℕ) : ℝ)) =
      1 / 2 - 1 / ((m + 2 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((r + 1 + 2 : ℕ) : ℝ) = ((r + 3 : ℕ) : ℝ) := by congr 1
      rw [hcast]
      ring
  by_cases hn : n < 3
  · have hemp : Finset.Icc 3 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · push Not at hn
    calc
      ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 3 n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Icc.mp hk).1
      _ = ∑ i ∈ Finset.range (n - 2),
            ((1 : ℝ) / ((i + 2 : ℕ) : ℝ) - 1 / ((i + 3 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 3) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro i hi
            rw [Finset.mem_range] at hi
            exact ⟨i + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have h1 : k - 1 = k - 3 + 2 := by omega
            have h2 : k = k - 3 + 3 := by omega
            rw [h1]; congr 2; exact_mod_cast h2
      _ = 1 / 2 - 1 / ((n - 2 + 2 : ℕ) : ℝ) := htele (n - 2)
      _ ≤ 1 / 2 := by
          have : (0 : ℝ) ≤ 1 / ((n - 2 + 2 : ℕ) : ℝ) := by positivity
          linarith

/-- **Single-shot Dirichlet concentration for symmetric QPE**: for every `M ≥ 1` (`N = 2M + 1`)
and every phase `φ : ℝ`, with probability at least `3 / 4` the outcome `y : Fin N` satisfies
`distToTwoPiZ (2π y / N - φ) ≤ 8π / N`. -/
theorem sqpeState_good_prob_ge {M : ℕ} (hM : 1 ≤ M) (φ : ℝ) :
    let N := 2 * M + 1
    let _ := Classical.decPred
      (fun y : Fin N ↦ distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) ≤
        8 * Real.pi / (N : ℝ))
    (3 / 4 : ℝ) ≤
      ∑ y with distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) ≤
        8 * Real.pi / (N : ℝ), ‖(sqpeState M φ).ofLp y‖ ^ 2 := by
  classical
  set N : ℕ := 2 * M + 1
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set good : Fin N → Prop := fun y ↦
    distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) ≤ 8 * Real.pi / (N : ℝ)
  have htot : ∑ y : Fin N, ‖(sqpeState M φ).ofLp y‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_sqpeState, one_pow]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := good)
    (f := fun y : Fin N ↦ ‖(sqpeState M φ).ofLp y‖ ^ 2)
  rw [htot] at hsplit
  suffices hbad : ∑ y with ¬good y, ‖(sqpeState M φ).ofLp y‖ ^ 2 ≤ 1 / 4 by linarith
  -- Parameterize `y : Fin N` by signed offset `z ∈ [-M, M]` relative to `m = ⌊N φ / (2π)⌋`.
  set α : ℝ := (N : ℝ) * φ / (2 * Real.pi)
  set m : ℤ := ⌊α⌋
  set r : ℝ := α - (m : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le α)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one α)
  -- Explicit map `zOf : Fin N → ℤ` into `[-M, M]` representing `(y - m) mod N`.
  let zOf : Fin N → ℤ := fun y ↦
    let rem : ℤ := ((y.val : ℤ) - m) % (N : ℤ)
    if rem ≤ (M : ℤ) then rem else rem - (N : ℤ)
  have hz_mem : ∀ y : Fin N, -(M : ℤ) ≤ zOf y ∧ zOf y ≤ (M : ℤ) := by
    intro y
    simp only [zOf]
    have hmod0 : 0 ≤ ((y.val : ℤ) - m) % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have hmodN : ((y.val : ℤ) - m) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    split_ifs <;> omega
  have hz_inj : Function.Injective zOf := by
    intro y₁ y₂ h
    simp only [zOf] at h
    set r₁ : ℤ := ((y₁.val : ℤ) - m) % (N : ℤ)
    set r₂ : ℤ := ((y₂.val : ℤ) - m) % (N : ℤ)
    have hr1_0 : 0 ≤ r₁ := Int.emod_nonneg _ (by omega)
    have hr1_N : r₁ < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hr2_0 : 0 ≤ r₂ := Int.emod_nonneg _ (by omega)
    have hr2_N : r₂ < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hreq : r₁ = r₂ := by
      split_ifs at h <;> omega
    have hmod : ((y₁.val : ℤ) - (y₂.val : ℤ)) % (N : ℤ) = 0 := by
      have hsub : (y₁.val : ℤ) - (y₂.val : ℤ) = ((y₁.val : ℤ) - m) - ((y₂.val : ℤ) - m) := by ring
      rw [hsub, Int.sub_emod]
      change (r₁ - r₂) % (N : ℤ) = 0
      rw [hreq, sub_self, Int.zero_emod]
    have hdvd : (N : ℤ) ∣ (y₁.val : ℤ) - (y₂.val : ℤ) := Int.dvd_of_emod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdvd
    have hlt1 : -((N : ℤ)) < (y₁.val : ℤ) - (y₂.val : ℤ) := by omega
    have hlt2 : (y₁.val : ℤ) - (y₂.val : ℤ) < (N : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0
    exact Fin.ext (by omega)
  -- For any `y`, relate `distToTwoPiZ (2π y / N - φ)` to `zOf y`.
  have hdist_ge : ∀ y : Fin N, ¬good y →
      4 ≤ (zOf y).natAbs ∧
      2 * Real.pi * (((zOf y).natAbs - 1 : ℕ) : ℝ) / (N : ℝ) ≤
        distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) := by
    intro y hng
    have hgt : 8 * Real.pi / (N : ℝ) < distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) :=
      lt_of_not_ge hng
    -- Write `2π y / N - φ ≡ (2π / N) * (zOf y - r) (mod 2π)`.
    have hcong : ∃ q : ℤ, (y.val : ℤ) - m = zOf y + q * (N : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv ((y.val : ℤ) - m) (N : ℤ)
      simp only [zOf]
      split_ifs with hle
      · exact ⟨((y.val : ℤ) - m) / (N : ℤ), by linarith⟩
      · exact ⟨((y.val : ℤ) - m) / (N : ℤ) + 1, by linarith⟩
    obtain ⟨q, hq⟩ := hcong
    have hangle_eq : 2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ =
        (2 * Real.pi / (N : ℝ)) * ((zOf y : ℝ) - r) + 2 * Real.pi * (q : ℝ) := by
      have hφ : φ = (2 * Real.pi / (N : ℝ)) * ((m : ℝ) + r) := by
        simp only [r, α]; field_simp [hN_rpos.ne', Real.pi_ne_zero]; ring
      have hq_r : (y.val : ℝ) - (m : ℝ) = (zOf y : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hq
      rw [hφ]
      field_simp [hN_rpos.ne']
      nlinarith
    -- Upper bound if `|zOf y| ≤ 3`: then `|zOf y - r| ≤ 4`, contradicting `hgt`.
    have hnatAbs_ge4 : 4 ≤ (zOf y).natAbs := by
      by_contra hlt
      push Not at hlt
      have hzr : |(zOf y : ℝ) - r| ≤ 4 := by
        have hz3 : |(zOf y : ℝ)| ≤ 3 := by
          have : (zOf y).natAbs ≤ 3 := by omega
          have h1 : |(zOf y : ℝ)| = ((zOf y).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1]; exact_mod_cast this
        have htri : |(zOf y : ℝ) - r| ≤ |(zOf y : ℝ)| + |r| := abs_sub _ _
        rw [abs_of_nonneg hr0] at htri
        linarith
      have hle := distToTwoPiZ_le_abs_sub (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) q
      have hsub : 2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ - 2 * Real.pi * (q : ℝ) =
          (2 * Real.pi / (N : ℝ)) * ((zOf y : ℝ) - r) := by linarith
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (N : ℝ))] at hle
      have hle8 : (2 * Real.pi / (N : ℝ)) * |(zOf y : ℝ) - r| ≤ 8 * Real.pi / (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hzr (by positivity : 0 ≤ 2 * Real.pi / (N : ℝ))
        have h4 : 2 * Real.pi / (N : ℝ) * 4 = 8 * Real.pi / (N : ℝ) := by ring
        linarith
      linarith
    refine ⟨hnatAbs_ge4, ?_⟩
    -- Lower bound `distToTwoPiZ ≥ (2π / N) * (|zOf y| - 1)` for all `k : ℤ`.
    unfold distToTwoPiZ
    set k : ℤ := round ((2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) / (2 * Real.pi))
    have hdiff : 2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ - 2 * Real.pi * (k : ℝ) =
        (2 * Real.pi / (N : ℝ)) * ((zOf y : ℝ) - r + ((q - k : ℤ) : ℝ) * (N : ℝ)) := by
      rw [hangle_eq]; push_cast; field_simp [hN_rpos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (N : ℝ))]
    have hrew : 2 * Real.pi * (((zOf y).natAbs - 1 : ℕ) : ℝ) / (N : ℝ) =
        (2 * Real.pi / (N : ℝ)) * (((zOf y).natAbs - 1 : ℕ) : ℝ) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hz_b := hz_mem y
    have hcast_abs : (((zOf y).natAbs - 1 : ℕ) : ℝ) = |(zOf y : ℝ)| - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ (zOf y).natAbs), Nat.cast_one]
      have : ((zOf y).natAbs : ℝ) = |(zOf y : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this]
    rw [hcast_abs]
    set t : ℤ := q - k
    have ht_cases : t = 0 ∨ 1 ≤ t ∨ t ≤ -1 := by omega
    rcases ht_cases with ht0 | ht_pos | ht_neg
    · rw [ht0, Int.cast_zero, zero_mul, add_zero]
      have h1 : |(zOf y : ℝ)| - |r| ≤ |(zOf y : ℝ) - r| := abs_sub_abs_le_abs_sub _ _
      rw [abs_of_nonneg hr0] at h1
      linarith
    · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
      have hzm : -(M : ℝ) ≤ (zOf y : ℝ) := by exact_mod_cast hz_b.1
      have hzm2 : |(zOf y : ℝ)| ≤ (M : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hz_b.1, by exact_mod_cast hz_b.2⟩
      have hN_eq : (N : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast (rfl : N = 2 * M + 1)
      have hval_ge : (M : ℝ) ≤ (zOf y : ℝ) - r + (t : ℝ) * (N : ℝ) := by nlinarith
      conv_rhs => rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])]
      linarith
    · have ht1 : (t : ℝ) ≤ -1 := by exact_mod_cast ht_neg
      have hzm : (zOf y : ℝ) ≤ (M : ℝ) := by exact_mod_cast hz_b.2
      have hzm2 : |(zOf y : ℝ)| ≤ (M : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hz_b.1, by exact_mod_cast hz_b.2⟩
      have hN_eq : (N : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast (rfl : N = 2 * M + 1)
      have hval_le : (zOf y : ℝ) - r + (t : ℝ) * (N : ℝ) ≤ -(M : ℝ) := by nlinarith
      conv_rhs => rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) M])]
      linarith
  -- Bound each bad term by `1 / (4 * (|zOf y| - 1)^2)` and sum over positive & negative `z`.
  have hterm_le : ∀ y : Fin N, ¬good y →
      ‖(sqpeState M φ).ofLp y‖ ^ 2 ≤ (1 / 4 : ℝ) * (1 / (((zOf y).natAbs - 1 : ℕ) : ℝ) ^ 2) := by
    intro y hng
    obtain ⟨h4, hd_lb⟩ := hdist_ge y hng
    have hk_pos : (0 : ℝ) < (((zOf y).natAbs - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < (zOf y).natAbs - 1)
    have hd_pos : 0 < distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (N : ℝ) - φ) :=
      lt_of_lt_of_le (by positivity) hd_lb
    have hamp := norm_sqpeState_le hd_pos
    have hamp2 : ‖(sqpeState M φ).ofLp y‖ ≤
        1 / (2 * (((zOf y).natAbs - 1 : ℕ) : ℝ)) := by
      refine hamp.trans ?_
      rw [div_le_div_iff₀ (mul_pos hN_rpos hd_pos) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hd_lb hN_rpos.le
      rw [mul_div_cancel₀ _ hN_rpos.ne'] at h1
      nlinarith [Real.pi_pos]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hamp2 2
    calc
      ‖(sqpeState M φ).ofLp y‖ ^ 2
        ≤ (1 / (2 * (((zOf y).natAbs - 1 : ℕ) : ℝ))) ^ 2 := hsq
      _ = (1 / 4 : ℝ) * (1 / (((zOf y).natAbs - 1 : ℕ) : ℝ) ^ 2) := by ring
  -- Split bad indices by sign of `zOf y`: `zOf y ≥ 4` vs `zOf y ≤ -4`.
  set bad := Finset.univ.filter fun y : Fin N ↦ ¬good y
  set badPos := bad.filter fun y : Fin N ↦ 0 ≤ zOf y
  set badNeg := bad.filter fun y : Fin N ↦ ¬(0 ≤ zOf y)
  have hbad_split : ∑ y ∈ bad, ‖(sqpeState M φ).ofLp y‖ ^ 2 =
      ∑ y ∈ badPos, ‖(sqpeState M φ).ofLp y‖ ^ 2 +
      ∑ y ∈ badNeg, ‖(sqpeState M φ).ofLp y‖ ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not bad (fun y ↦ 0 ≤ zOf y) _).symm
  have hpos_le : ∑ y ∈ badPos, ‖(sqpeState M φ).ofLp y‖ ^ 2 ≤ 1 / 8 := by
    calc
      ∑ y ∈ badPos, ‖(sqpeState M φ).ofLp y‖ ^ 2
        ≤ ∑ y ∈ badPos, (1 / 4 : ℝ) * (1 / (((zOf y).natAbs - 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun y hy ↦
            hterm_le y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      _ = (1 / 4 : ℝ) * ∑ y ∈ badPos, 1 / (((zOf y).natAbs - 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hinj : Set.InjOn (fun y : Fin N ↦ (zOf y).natAbs - 1) (badPos : Set (Fin N)) := by
            intro y₁ hy₁ y₂ hy₂ heq
            dsimp only at heq
            have hng₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
            have hng₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2
            have hp₁ := (Finset.mem_filter.mp hy₁).2
            have hp₂ := (Finset.mem_filter.mp hy₂).2
            have h4₁ := (hdist_ge y₁ hng₁).1
            have h4₂ := (hdist_ge y₂ hng₂).1
            apply hz_inj
            omega
          have hsub : badPos.image (fun y : Fin N ↦ (zOf y).natAbs - 1) ⊆ Finset.Icc 3 M := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
            have hng := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
            have h4 := (hdist_ge y hng).1
            have hzb := hz_mem y
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (1 / 4 : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_from_three_le M) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hneg_le : ∑ y ∈ badNeg, ‖(sqpeState M φ).ofLp y‖ ^ 2 ≤ 1 / 8 := by
    calc
      ∑ y ∈ badNeg, ‖(sqpeState M φ).ofLp y‖ ^ 2
        ≤ ∑ y ∈ badNeg, (1 / 4 : ℝ) * (1 / (((zOf y).natAbs - 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun y hy ↦
            hterm_le y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      _ = (1 / 4 : ℝ) * ∑ y ∈ badNeg, 1 / (((zOf y).natAbs - 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hinj : Set.InjOn (fun y : Fin N ↦ (zOf y).natAbs - 1) (badNeg : Set (Fin N)) := by
            intro y₁ hy₁ y₂ hy₂ heq
            dsimp only at heq
            have hng₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
            have hng₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2
            have hn₁ := (Finset.mem_filter.mp hy₁).2
            have hn₂ := (Finset.mem_filter.mp hy₂).2
            have h4₁ := (hdist_ge y₁ hng₁).1
            have h4₂ := (hdist_ge y₂ hng₂).1
            apply hz_inj
            omega
          have hsub : badNeg.image (fun y : Fin N ↦ (zOf y).natAbs - 1) ⊆ Finset.Icc 3 M := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
            have hng := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
            have h4 := (hdist_ge y hng).1
            have hzb := hz_mem y
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (1 / 4 : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_from_three_le M) (by norm_num)
      _ = 1 / 8 := by norm_num
  linarith

end DirichletConcentration

section HighConfidenceBoosting

variable {α : Type*} [Fintype α]

/-- `K`-fold tensor-power state `v^{⊗ K}` on `Fin K → α`. -/
noncomputable def tensorPow (K : ℕ) (v : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (Fin K → α) :=
  WithLp.toLp 2 fun x : Fin K → α ↦ ∏ r : Fin K, v.ofLp (x r)

omit [Fintype α] in
/-- Entry formula for `tensorPow`. -/
theorem tensorPow_apply (K : ℕ) (v : EuclideanSpace ℂ α) (x : Fin K → α) :
    (tensorPow K v).ofLp x = ∏ r : Fin K, v.ofLp (x r) := by rfl

/-- Norm of `tensorPow K v` equals `‖v‖ ^ K` (in particular `1` when `‖v‖ = 1`). -/
theorem norm_tensorPow (K : ℕ) {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) :
    ‖tensorPow K v‖ = 1 := by
  have hsq : ‖tensorPow K v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin K → α, ‖(tensorPow K v).ofLp x‖ ^ 2 =
        ∏ r : Fin K, ‖v.ofLp (x r)‖ ^ 2 := fun x ↦ by
      simp only [tensorPow, WithLp.ofLp_toLp, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (a : α) ↦ ‖v.ofLp a‖ ^ 2)]
    have hvsq : ∑ a : α, ‖v.ofLp a‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
    simp [hvsq]
  nlinarith [norm_nonneg (tensorPow K v)]

/-- **`K`-fold majority amplification via Hoeffding's inequality**
(`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`): if a single-shot unit state `v` lands in
`good` with probability at least `3 / 4`, then the probability that `tensorPow K v` has at most
`K / 2` good coordinates is at most `exp(-K / 8)`. -/
theorem tensorPow_bad_majority_prob_le (K : ℕ) {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1)
    (good : α → Prop) [DecidablePred good]
    (hgood : (3 / 4 : ℝ) ≤ ∑ a with good a, ‖v.ofLp a‖ ^ 2) :
    ∑ x : Fin K → α with (Finset.univ.filter fun r : Fin K ↦ good (x r)).card ≤ K / 2,
      ‖(tensorPow K v).ofLp x‖ ^ 2 ≤ Real.exp (-(K : ℝ) / 8) := by
  have hsum1 : ∑ a : α, ENNReal.ofReal (‖v.ofLp a‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← EuclideanSpace.norm_sq_eq, hv, one_pow, ENNReal.ofReal_one]
  let p : PMF α := PMF.ofFintype (fun a ↦ ENNReal.ofReal (‖v.ofLp a‖ ^ 2)) hsum1
  let score : Fin K → α → ℝ := fun _ a ↦ if good a then 1 else 0
  have hscore_icc : ∀ (r : Fin K) (a : α), a ∈ p.support → score r a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; simp only [score]; split_ifs <;> norm_num
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (p := fun _ : Fin K ↦ p) (score := score) hscore_icc (γ := 1 / 4) (by norm_num)
  -- Check mean of each coordinate is `≥ 3 / 4`.
  have hmean : ∀ _r : Fin K, (3 / 4 : ℝ) ≤ ∑ a : α, (p a).toReal * score _r a := by
    intro r
    have heq : ∑ a : α, (p a).toReal * score r a = ∑ a with good a, ‖v.ofLp a‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sq_nonneg _), score]
      split_ifs <;> ring
    rw [heq]
    exact hgood
  have hmean_sum : (3 / 4 : ℝ) * (K : ℝ) ≤
      ∑ r : Fin K, ∑ a : α, (p a).toReal * score r a := by
    calc
      (3 / 4 : ℝ) * (K : ℝ) = ∑ _r : Fin K, (3 / 4 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ r : Fin K, ∑ a : α, (p a).toReal * score r a := Finset.sum_le_sum fun r _ ↦ hmean r
  -- Relate the bad event to the Hoeffding tail event.
  set E_bad : Set (Fin K → α) :=
    {x | (Finset.univ.filter fun r : Fin K ↦ good (x r)).card ≤ K / 2}
  set E_hoeff : Set (Fin K → α) :=
    {x | ∑ r : Fin K, score r (x r) ≤
      (∑ r : Fin K, ∑ a : α, (p a).toReal * score r a) - (Fintype.card (Fin K) : ℝ) * (1 / 4)}
  have hsub : E_bad ⊆ E_hoeff := by
    intro x hx
    simp only [E_bad, Set.mem_ofPred_eq] at hx
    simp only [E_hoeff, Set.mem_ofPred_eq, Fintype.card_fin]
    have hcard_eq : ∑ r : Fin K, score r (x r) =
        ((Finset.univ.filter fun r : Fin K ↦ good (x r)).card : ℝ) := by
      simp [score, Finset.sum_boole]
    have hhalf : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := by
      have : 2 * (K / 2) ≤ K := Nat.mul_div_le K 2
      have h2 : (2 : ℝ) * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    have hle : ((Finset.univ.filter fun r : Fin K ↦ good (x r)).card : ℝ) ≤ (K : ℝ) / 2 :=
      (by exact_mod_cast hx : ((Finset.univ.filter fun r : Fin K ↦ good (x r)).card : ℝ) ≤
        ((K / 2 : ℕ) : ℝ)).trans hhalf
    linarith
  have hpi_toReal : ∀ x : Fin K → α,
      ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ p)) x).toReal = ‖(tensorPow K v).ofLp x‖ ^ 2 := by
    intro x
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sq_nonneg _), tensorPow,
      WithLp.ofLp_toLp, norm_prod, Finset.prod_pow]
  have hsum_eq : ∑ x : Fin K → α with (Finset.univ.filter fun r : Fin K ↦ good (x r)).card ≤ K / 2,
      ‖(tensorPow K v).ofLp x‖ ^ 2 =
      ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ p)).toOuterMeasure E_bad).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [E_bad, Set.mem_ofPred_eq, hpi_toReal]
  rw [hsum_eq]
  have hmono : ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ p)).toOuterMeasure E_bad).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ p)).toOuterMeasure E_hoeff).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ?_
    · exact ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ p)).toOuterMeasure.mono
        (Set.subset_univ E_hoeff)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
    · exact (Cslib.Probability.PMF.pi (fun _ : Fin K ↦ p)).toOuterMeasure.mono hsub
  have hexp_eq : -2 * (Fintype.card (Fin K) : ℝ) * (1 / 4 : ℝ) ^ 2 = -(K : ℝ) / 8 := by
    rw [Fintype.card_fin]; ring
  rw [hexp_eq] at hhoeff
  exact hmono.trans hhoeff

/-- Majority Boolean vote over `Fin K`: returns `true` iff strictly more than `K / 2` entries are
`true`. -/
def majorityBool {K : ℕ} (bits : Fin K → Bool) : Bool :=
  decide (K / 2 < (Finset.univ.filter fun r : Fin K ↦ bits r = true).card)

/-- If strictly more than `K / 2` entries equal `b`, then `majorityBool bits = b`. -/
theorem majorityBool_eq_of_majority {K : ℕ} {bits : Fin K → Bool} {b : Bool}
    (hmaj : K / 2 < (Finset.univ.filter fun r : Fin K ↦ bits r = b).card) :
    majorityBool bits = b := by
  unfold majorityBool
  cases b
  · rw [decide_eq_false_iff_not, not_lt]
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin K ↦ bits r = true)
        (Finset.univ.filter fun r : Fin K ↦ bits r = false) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hle : (Finset.univ.filter fun r : Fin K ↦ bits r = true).card +
        (Finset.univ.filter fun r : Fin K ↦ bits r = false).card ≤ K := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin K)
    omega
  · exact decide_eq_true hmaj

/-- Empirical median of `K` real values: the smallest sample value `m` such that strictly more
than `K / 2` samples satisfy `vals r ≤ m` (returning `0` when `K = 0`). -/
noncomputable def empiricalMedian {K : ℕ} (vals : Fin K → ℝ) : ℝ :=
  if h : 0 < K then
    let S := (Finset.univ.image vals).filter
      fun m ↦ K / 2 < (Finset.univ.filter fun r : Fin K ↦ vals r ≤ m).card
    have hS : S.Nonempty := by
      have himg : (Finset.univ.image vals).Nonempty :=
        Finset.image_nonempty.mpr ⟨⟨0, h⟩, Finset.mem_univ _⟩
      refine ⟨(Finset.univ.image vals).max' himg, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
      have hall : Finset.univ.filter (fun r : Fin K ↦ vals r ≤ (Finset.univ.image vals).max' himg) =
          Finset.univ := by
        ext r; simp [Finset.le_max' _ _ (Finset.mem_image_of_mem vals (Finset.mem_univ r))]
      rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
    S.min' hS
  else 0

/-- If strictly more than `K / 2` samples lie within `ε` of `μ`, then `empiricalMedian vals` lies
within `ε` of `μ`. -/
theorem abs_empiricalMedian_sub_le_of_majority {K : ℕ} {vals : Fin K → ℝ} {μ ε : ℝ}
    (hmaj : K / 2 < (Finset.univ.filter fun r : Fin K ↦ |vals r - μ| ≤ ε).card) :
    |empiricalMedian vals - μ| ≤ ε := by
  have hK : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    simp at hmaj
  set G : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦ |vals r - μ| ≤ ε
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
  set S : Finset ℝ := (Finset.univ.image vals).filter
    fun m ↦ K / 2 < (Finset.univ.filter fun r : Fin K ↦ vals r ≤ m).card
  have hS : S.Nonempty := by
    have himg : (Finset.univ.image vals).Nonempty :=
      Finset.image_nonempty.mpr ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    refine ⟨(Finset.univ.image vals).max' himg, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hall : Finset.univ.filter (fun r : Fin K ↦ vals r ≤ (Finset.univ.image vals).max' himg) =
        Finset.univ := by
      ext r; simp [Finset.le_max' _ _ (Finset.mem_image_of_mem vals (Finset.mem_univ r))]
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  have hmed_eq : empiricalMedian vals = S.min' hS := by
    simp only [empiricalMedian, hK, ↓reduceDIte]
    rfl
  rw [hmed_eq]
  set m : ℝ := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hm_card : K / 2 < (Finset.univ.filter fun r : Fin K ↦ vals r ≤ m).card :=
    (Finset.mem_filter.mp hm_mem).2
  rw [abs_le]
  constructor
  · -- Lower bound: `μ - ε ≤ m` (else `{r | vals r ≤ m}` and `G` are disjoint, exceeding `K`).
    by_contra hlt
    push Not at hlt
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin K ↦ vals r ≤ m) G := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 : vals r ≤ m := (Finset.mem_filter.mp hr1).2
      have h2 : |vals r - μ| ≤ ε := (Finset.mem_filter.mp hr2).2
      have h3 := (abs_le.mp h2).1
      linarith
    have hle : (Finset.univ.filter fun r : Fin K ↦ vals r ≤ m).card + G.card ≤ K := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin K)
    omega
  · -- Upper bound: `m ≤ max_{r ∈ G} vals r ≤ μ + ε`.
    set mG : ℝ := (G.image vals).max' (Finset.image_nonempty.mpr hG_ne)
    have hmG_mem_img : mG ∈ Finset.univ.image vals := by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.max'_mem (G.image vals) _)
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    have hmG_S : mG ∈ S := by
      refine Finset.mem_filter.mpr ⟨hmG_mem_img, ?_⟩
      have hsub : G ⊆ Finset.univ.filter fun r : Fin K ↦ vals r ≤ mG := by
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          Finset.le_max' (G.image vals) (vals r) (Finset.mem_image_of_mem vals hr)⟩
      exact lt_of_lt_of_le hmaj (Finset.card_le_card hsub)
    have hm_le_mG : m ≤ mG := Finset.min'_le S mG hmG_S
    have hmG_le : mG ≤ μ + ε := by
      obtain ⟨r, hrG, hr_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (G.image vals) _)
      have h2 : |vals r - μ| ≤ ε := (Finset.mem_filter.mp hrG).2
      linarith [(abs_le.mp h2).2]
    linarith

end HighConfidenceBoosting

end Papers.arxiv_2512_10247
