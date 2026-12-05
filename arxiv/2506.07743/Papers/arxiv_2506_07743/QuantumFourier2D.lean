module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2506_07743.QuantumRegister2D

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Born-Rule Spectral Estimation and Finite-Shot Statistics

This module builds on `Papers.«arxiv-2506.07743».QuantumRegister2D` and
`PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement` to formalize the Born-rule
measurement distribution, its canonical projective-measurement density-operator bridge, finite-shot
empirical estimation statistics with Chebyshev concentration, and the normalized count matrix from
G. Intoccia, U. Chirico, G. Pepe, and S. Cuomo, *"Quantum-Enhanced Spectral Solution of the
Poisson Equation"* (`arXiv:2506.07743v1`), proved unconditionally under standard Lean axioms. The
explicit $n$-qubit QFT gate circuit and classical-versus-quantum Fourier complexity hierarchy live
in `Papers.«arxiv-2506.07743».QFTCircuit` and `Papers.«arxiv-2506.07743».FourierComplexity`.

## Source correspondence (`main.tex`, `arXiv:2506.07743v1`)

- **Section 2.2, Eqs. (10)–(14) (`lines 179–214`), Born measurement, projective-measurement bridge,
  and shot statistics**:
  `bornOutcomeProb`, `sum_bornOutcomeProb_eq_norm_sq`, `sum_bornOutcomeProb_eq_one`,
  `bornOutcomeProb_le_one`, `bornOutcomePMF`, `gridBasisMeasurement`,
  `isProjectiveMeasurement_gridBasisMeasurement`, `bornPMF_qft2D_eq_bornOutcomePMF`,
  `outcomeShotCount`, `outcomeShotCount_le_shots`, `sum_outcomeShotCount_eq_shots`,
  `empiricalShotProb`, `sum_empiricalShotProb_eq_one`, `empiricalAmplitudeMag`,
  `sq_empiricalAmplitudeMag`, `expected_empiricalShotProb_eq_bornOutcomeProb`,
  `expected_sq_sub_empiricalShotProb`, `sum_ite_abs_sub_empiricalShotProb_ge_le`,
  `normalizedCountMatrix`, `im_normalizedCountMatrix`,
  `sum_norm_sq_normalizedCountMatrix_eq_one`, `normalizedCountMatrix_eq_empiricalAmplitudeMag`.
-/

public section

namespace Papers.arxiv_2506_07743

open scoped BigOperators TensorProduct ENNReal InnerProductSpace ComplexOrder

/-! ### Born-rule measurement probabilities and projective-measurement bridge -/

/-- Born-rule probability $\mathbb{P}(k, l) = |\tilde{\psi}_{kl}|^2$ of observing outcome $(k, l)$
upon computational-basis measurement after the 2D Quantum Fourier Transform. -/
noncomputable def bornOutcomeProb (n m : ℕ) (ψ : GridStateSpace n m)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : ℝ :=
  ‖qft2D n m ψ (k, l)‖ ^ 2

/-- Definitional expansion of `bornOutcomeProb`. -/
theorem bornOutcomeProb_def (n m : ℕ) (ψ : GridStateSpace n m)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    bornOutcomeProb n m ψ k l = ‖qft2D n m ψ (k, l)‖ ^ 2 := by rfl

/-- Every Born-rule outcome probability is nonnegative. -/
theorem bornOutcomeProb_nonneg (n m : ℕ) (ψ : GridStateSpace n m)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : 0 ≤ bornOutcomeProb n m ψ k l := sq_nonneg _

/-- Summing `bornOutcomeProb` over all frequency pairs $(k, l)$ recovers $\|\psi\|^2$. -/
theorem sum_bornOutcomeProb_eq_norm_sq (n m : ℕ) (ψ : GridStateSpace n m) :
    ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), bornOutcomeProb n m ψ k l = ‖ψ‖ ^ 2 := by
  simp_rw [bornOutcomeProb_def]; rw [← norm_sq_gridState, norm_qft2D]

/-- For any normalized quantum state $\psi$, the Born-rule probabilities sum to $1$. -/
theorem sum_bornOutcomeProb_eq_one (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), bornOutcomeProb n m ψ k l = 1 := by
  rw [QuantumInformation.isNormalizedState_iff] at hψ
  rw [sum_bornOutcomeProb_eq_norm_sq, hψ, one_pow]

/-- Every Born-rule outcome probability of a normalized quantum state is bounded above by $1$. -/
theorem bornOutcomeProb_le_one (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    bornOutcomeProb n m ψ k l ≤ 1 := by
  rw [← sum_bornOutcomeProb_eq_one n m hψ, ← Fintype.sum_prod_type']
  exact Finset.single_le_sum (fun p _ ↦ bornOutcomeProb_nonneg n m ψ p.1 p.2)
    (Finset.mem_univ (k, l))

/-- Discrete probability mass function (`PMF`) on $\mathrm{Fin}\,2^n \times \mathrm{Fin}\,2^m$
induced by computational-basis measurement after the 2D Quantum Fourier Transform. -/
noncomputable def bornOutcomePMF (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) : PMF (Fin (2 ^ n) × Fin (2 ^ m)) :=
  ⟨fun p ↦ ENNReal.ofReal (bornOutcomeProb n m ψ p.1 p.2), by
    have hsum : ∑ p : Fin (2 ^ n) × Fin (2 ^ m),
        ENNReal.ofReal (bornOutcomeProb n m ψ p.1 p.2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ bornOutcomeProb_nonneg n m ψ p.1 p.2),
        Fintype.sum_prod_type, sum_bornOutcomeProb_eq_one n m hψ, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluating `bornOutcomePMF` at $(k, l)$ returns `ENNReal.ofReal (bornOutcomeProb n m ψ k l)`. -/
@[simp, grind =]
theorem bornOutcomePMF_apply (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    bornOutcomePMF n m hψ p = ENNReal.ofReal (bornOutcomeProb n m ψ p.1 p.2) := by rfl

/-- Computational-basis projective measurement
$\Pi(k, l) = |k, l\rangle\langle k, l|$ on `GridStateSpace n m`. -/
noncomputable def gridBasisMeasurement (n m : ℕ) :
    (Fin (2 ^ n) × Fin (2 ^ m)) →₀ (GridStateSpace n m →ₗ[ℂ] GridStateSpace n m) :=
  Finsupp.equivFunOnFinite.symm fun p ↦
    (InnerProductSpace.rankOne ℂ (basisKet2D n m p.1 p.2) (basisKet2D n m p.1 p.2) :
      GridStateSpace n m →ₗ[ℂ] GridStateSpace n m)

/-- Definitional expansion of `gridBasisMeasurement`. -/
theorem gridBasisMeasurement_def (n m : ℕ) :
    gridBasisMeasurement n m =
      Finsupp.equivFunOnFinite.symm fun p ↦
        (InnerProductSpace.rankOne ℂ (basisKet2D n m p.1 p.2) (basisKet2D n m p.1 p.2) :
          GridStateSpace n m →ₗ[ℂ] GridStateSpace n m) := by rfl

/-- Pointwise evaluation of `gridBasisMeasurement` at $(k, l)$ returns the rank-one projector
$|k, l\rangle\langle k, l|$. -/
@[simp, grind =]
theorem gridBasisMeasurement_apply (n m : ℕ) (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    gridBasisMeasurement n m (k, l) =
      (InnerProductSpace.rankOne ℂ (basisKet2D n m k l) (basisKet2D n m k l) :
        GridStateSpace n m →ₗ[ℂ] GridStateSpace n m) := by rfl

private lemma inner_basisKet2D_left (n m : ℕ) (k : Fin (2 ^ n)) (l : Fin (2 ^ m))
    (x : GridStateSpace n m) : ⟪basisKet2D n m k l, x⟫_ℂ = x (k, l) := by
  simp [PiLp.inner_apply, basisKet2D_apply]

private lemma gridBasisMeasurement_apply_vec (n m : ℕ) (p : Fin (2 ^ n) × Fin (2 ^ m))
    (x : GridStateSpace n m) : gridBasisMeasurement n m p x = x p • basisKet2D n m p.1 p.2 := by
  change (InnerProductSpace.rankOne ℂ (basisKet2D n m p.1 p.2) (basisKet2D n m p.1 p.2)) x = _
  rw [InnerProductSpace.rankOne_apply, inner_basisKet2D_left]

/-- The computational-basis rank-one family `gridBasisMeasurement n m` is a canonical
`QuantumInformation.IsProjectiveMeasurement` on `GridStateSpace n m`. -/
theorem isProjectiveMeasurement_gridBasisMeasurement (n m : ℕ) :
    QuantumInformation.IsProjectiveMeasurement (gridBasisMeasurement n m) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_, ?_⟩
  · rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_, fun x y ↦ ?_⟩
    · ext x; rw [mul_apply_eq_comp]; simp [gridBasisMeasurement_apply_vec]
    · simp only [gridBasisMeasurement_apply_vec, inner_smul_left, inner_smul_right,
        inner_basisKet2D_left]
      rw [← inner_conj_symm, inner_basisKet2D_left]; ring
  · ext x; rw [mul_apply_eq_comp]; simp [gridBasisMeasurement_apply_vec, hpq]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    ext x i; rw [one_apply_eq_self]
    have hsum : (∑ p : Fin (2 ^ n) × Fin (2 ^ m), gridBasisMeasurement n m p) x = x := by
      simp_rw [LinearMap.sum_apply, gridBasisMeasurement_apply_vec, Fintype.sum_prod_type]
      exact (gridState_eq_sum_basisKet2D x).symm
    exact congrFun (congrArg WithLp.ofLp hsum) i

/-- Bridge between `bornOutcomePMF` and the canonical density-operator Born `PMF`
`IsDensityOperator.bornPMF` applied to $|\tilde{\psi}\rangle\langle\tilde{\psi}|$ and
`gridBasisMeasurement n m`. -/
theorem bornPMF_qft2D_eq_bornOutcomePMF (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    (QuantumInformation.isDensityOperator_rankOne
      ((QuantumInformation.isNormalizedState_iff _).mp
        ((isNormalizedState_qft2D_iff n m ψ).mpr hψ))).bornPMF
      (isProjectiveMeasurement_gridBasisMeasurement n m) = bornOutcomePMF n m hψ := by
  ext ⟨k, l⟩; rw [QuantumInformation.bornPMF_apply, bornOutcomePMF_apply]; congr 1
  rw [QuantumInformation.bornFinsupp_apply, gridBasisMeasurement_apply]
  have htrace :
      LinearMap.trace ℂ (GridStateSpace n m)
        ((InnerProductSpace.rankOne ℂ (qft2D n m ψ) (qft2D n m ψ) :
          GridStateSpace n m →ₗ[ℂ] GridStateSpace n m) *
          (InnerProductSpace.rankOne ℂ (basisKet2D n m k l) (basisKet2D n m k l) :
            GridStateSpace n m →ₗ[ℂ] GridStateSpace n m)) =
        ((‖qft2D n m ψ (k, l)‖ ^ 2 : ℝ) : ℂ) := by
    rw [QuantumInformation.trace_mul_rankOne_self]
    change ⟪basisKet2D n m k l,
      InnerProductSpace.rankOne ℂ (qft2D n m ψ) (qft2D n m ψ) (basisKet2D n m k l)⟫_ℂ = _
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_basisKet2D_left,
      ← inner_conj_symm, inner_basisKet2D_left, Complex.conj_mul', Complex.ofReal_pow]
  rw [htrace, Complex.ofReal_re, bornOutcomeProb_def]

/-! ### Finite-shot empirical estimators, Chebyshev concentration, and normalized count matrix -/

/-- Number of occurrences $C_{kl}$ of outcome `p` across an $S$-shot measurement trajectory
`ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m)`. -/
def outcomeShotCount {n m S : ℕ} (ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m))
    (p : Fin (2 ^ n) × Fin (2 ^ m)) : ℕ :=
  (Finset.univ.filter (fun s : Fin S ↦ ω s = p)).card

/-- Definitional expansion of `outcomeShotCount`. -/
theorem outcomeShotCount_def {n m S : ℕ} (ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m))
    (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    outcomeShotCount ω p = (Finset.univ.filter (fun s : Fin S ↦ ω s = p)).card := by rfl

/-- Each outcome count in an $S$-shot experiment is at most $S$. -/
theorem outcomeShotCount_le_shots {n m S : ℕ} (ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m))
    (p : Fin (2 ^ n) × Fin (2 ^ m)) : outcomeShotCount ω p ≤ S := by
  simpa [outcomeShotCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin S)) (fun s ↦ ω s = p)

/-- Summing `outcomeShotCount` over all grid outcomes equals the total number of shots $S$. -/
theorem sum_outcomeShotCount_eq_shots {n m S : ℕ} (ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m)) :
    ∑ p : Fin (2 ^ n) × Fin (2 ^ m), outcomeShotCount ω p = S := by
  simp_rw [outcomeShotCount_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Empirical outcome frequency estimator $C_{kl} / S$ from $S$ measurement shots. -/
noncomputable def empiricalShotProb (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : ℝ := (C (k, l) : ℝ) / (S : ℝ)

/-- Definitional expansion of `empiricalShotProb`. -/
theorem empiricalShotProb_def (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    empiricalShotProb n m C S k l = (C (k, l) : ℝ) / (S : ℝ) := by rfl

/-- Empirical shot probabilities are nonnegative. -/
theorem empiricalShotProb_nonneg (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : 0 ≤ empiricalShotProb n m C S k l :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Whenever total shot counts sum to $S > 0$, empirical shot probabilities sum to $1$. -/
theorem sum_empiricalShotProb_eq_one (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) {S : ℕ}
    (hS : 0 < S) (hsum : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), C p = S) :
    ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), empiricalShotProb n m C S k l = 1 := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  simp_rw [empiricalShotProb_def]; rw [← Fintype.sum_prod_type', ← Finset.sum_div]
  have hcast : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), (C p : ℝ) = (S : ℝ) := by exact_mod_cast hsum
  rw [hcast, div_self hS_ne]

/-- Empirical Fourier amplitude magnitude estimator $\sqrt{C_{kl} / S}$ from $S$ shots. -/
noncomputable def empiricalAmplitudeMag (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : ℝ := Real.sqrt (empiricalShotProb n m C S k l)

/-- Definitional expansion of `empiricalAmplitudeMag`. -/
theorem empiricalAmplitudeMag_def (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    empiricalAmplitudeMag n m C S k l = Real.sqrt (empiricalShotProb n m C S k l) := by rfl

/-- Empirical Fourier amplitude magnitudes are nonnegative. -/
theorem empiricalAmplitudeMag_nonneg (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : 0 ≤ empiricalAmplitudeMag n m C S k l :=
  Real.sqrt_nonneg _

/-- Squaring `empiricalAmplitudeMag` recovers `empiricalShotProb`. -/
theorem sq_empiricalAmplitudeMag (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    empiricalAmplitudeMag n m C S k l ^ 2 = empiricalShotProb n m C S k l :=
  Real.sq_sqrt (empiricalShotProb_nonneg n m C S k l)

private lemma sum_prod_univ {ι : Type*} [Fintype ι] {S : ℕ} (g : Fin S → ι → ℝ) :
    (∑ ω : Fin S → ι, ∏ s : Fin S, g s (ω s)) = ∏ s : Fin S, ∑ p : ι, g s p := by
  simpa [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (ι := Fin S) Finset.univ g

private lemma sum_prod_trajectory_eq_one {ι : Type*} [Fintype ι] {S : ℕ}
    (w : ι → ℝ) (hw : ∑ p : ι, w p = 1) : ∑ ω : Fin S → ι, ∏ s : Fin S, w (ω s) = 1 := by
  rw [sum_prod_univ (fun _ p ↦ w p)]; simp [hw]

private lemma sum_prod_trajectory_ind_single {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℕ}
    (w : ι → ℝ) (hw : ∑ p : ι, w p = 1) (s₀ : Fin S) (p₀ : ι) :
    ∑ ω : Fin S → ι, (∏ s : Fin S, w (ω s)) * (if ω s₀ = p₀ then (1 : ℝ) else 0) = w p₀ := by
  let f : Fin S → ι → ℝ := fun s p ↦ if s = s₀ then (if p = p₀ then w p else 0) else w p
  have hpoint : ∀ ω : Fin S → ι,
      (∏ s : Fin S, w (ω s)) * (if ω s₀ = p₀ then (1 : ℝ) else 0) = ∏ s : Fin S, f s (ω s) := by
    intro ω; by_cases h : ω s₀ = p₀
    · simp only [h, ↓reduceIte, mul_one]; refine Finset.prod_congr rfl fun s _ ↦ ?_
      rcases eq_or_ne s s₀ with rfl | hs <;> simp [f, *]
    · simp only [h, ↓reduceIte, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [f, h])).symm
  simp_rw [hpoint]; rw [sum_prod_univ]
  have hinner : ∀ s : Fin S, ∑ p : ι, f s p = if s = s₀ then w p₀ else 1 := fun s ↦ by
    rcases eq_or_ne s s₀ with rfl | hs
    · simp [f]
    · simp [f, hs, hw]
  simp_rw [hinner]; simp

private lemma sum_prod_trajectory_ind_pair_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℕ}
    (w : ι → ℝ) (hw : ∑ p : ι, w p = 1) {s₁ s₂ : Fin S} (hne : s₁ ≠ s₂) (p₀ : ι) :
    ∑ ω : Fin S → ι,
      (∏ s : Fin S, w (ω s)) *
        ((if ω s₁ = p₀ then (1 : ℝ) else 0) * (if ω s₂ = p₀ then (1 : ℝ) else 0)) =
      w p₀ ^ 2 := by
  let g : Fin S → ι → ℝ :=
    fun s p ↦ if s = s₁ ∨ s = s₂ then (if p = p₀ then w p else 0) else w p
  have hpoint : ∀ ω : Fin S → ι,
      (∏ s : Fin S, w (ω s)) *
        ((if ω s₁ = p₀ then (1 : ℝ) else 0) * (if ω s₂ = p₀ then (1 : ℝ) else 0)) =
      ∏ s : Fin S, g s (ω s) := by
    intro ω; by_cases h₁ : ω s₁ = p₀
    · by_cases h₂ : ω s₂ = p₀
      · simp only [h₁, h₂, ↓reduceIte, mul_one]; refine Finset.prod_congr rfl fun s _ ↦ ?_
        rcases eq_or_ne s s₁ with rfl | hs₁
        · simp [g, h₁]
        · rcases eq_or_ne s s₂ with rfl | hs₂ <;> simp [g, *]
      · simp only [h₁, h₂, ↓reduceIte, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ s₂) (by simp [g, h₂])).symm
    · simp only [h₁, ↓reduceIte, zero_mul, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [g, h₁])).symm
  simp_rw [hpoint]; rw [sum_prod_univ]
  have hinner : ∀ s : Fin S, ∑ p : ι, g s p = if s = s₁ ∨ s = s₂ then w p₀ else 1 := fun s ↦ by
    by_cases hs : s = s₁ ∨ s = s₂ <;> simp [g, hs, hw]
  simp_rw [hinner]
  have hsplit : ∀ s : Fin S,
      (if s = s₁ ∨ s = s₂ then w p₀ else 1) =
        (if s = s₁ then w p₀ else 1) * (if s = s₂ then w p₀ else 1) := fun s ↦ by
    rcases eq_or_ne s s₁ with rfl | hs₁
    · simp [hne]
    · rcases eq_or_ne s s₂ with rfl | hs₂
      · simp [hs₁]
      · simp [hs₁, hs₂]
  simp_rw [hsplit]; rw [Finset.prod_mul_distrib]; simp [sq]

private lemma outcomeShotCount_cast_eq_sum_ite {n m S : ℕ}
    (ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m)) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    (outcomeShotCount ω p : ℝ) = ∑ s : Fin S, if ω s = p then (1 : ℝ) else 0 := by
  rw [outcomeShotCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp

private lemma sum_prod_bornOutcomeProb_count {n m S : ℕ} {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) * (outcomeShotCount ω (k, l) : ℝ) =
      (S : ℝ) * bornOutcomeProb n m ψ k l := by
  let w : Fin (2 ^ n) × Fin (2 ^ m) → ℝ := fun p ↦ bornOutcomeProb n m ψ p.1 p.2
  have hw : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), w p = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_bornOutcomeProb_eq_one n m hψ
  change ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, w (ω s)) * (outcomeShotCount ω (k, l) : ℝ) = (S : ℝ) * w (k, l)
  simp_rw [outcomeShotCount_cast_eq_sum_ite, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [fun s ↦ sum_prod_trajectory_ind_single w hw s (k, l)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Multinomial unbiasedness: for a normalized state $\psi$ and $S > 0$ independent measurement
shots, the expected value of the empirical frequency $C_{kl} / S$ equals `bornOutcomeProb`. -/
theorem expected_empiricalShotProb_eq_bornOutcomeProb (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) {S : ℕ} (hS : 0 < S)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) *
        empiricalShotProb n m (outcomeShotCount ω) S k l =
      bornOutcomeProb n m ψ k l := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  simp_rw [empiricalShotProb_def, ← mul_div_assoc]
  rw [← Finset.sum_div, sum_prod_bornOutcomeProb_count hψ k l, mul_div_cancel_left₀ _ hS_ne]

/-- Exact finite-sample mean-squared error $\mathbb{E}[(C_{kl}/S - \mathbb{P}(k,l))^2] =
\mathbb{P}(k,l)(1 - \mathbb{P}(k,l)) / S$ of the $S$-shot empirical frequency estimator, proving
$O(1/S)$ shot convergence. -/
theorem expected_sq_sub_empiricalShotProb (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) {S : ℕ} (hS : 0 < S)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) *
        (empiricalShotProb n m (outcomeShotCount ω) S k l - bornOutcomeProb n m ψ k l) ^ 2 =
      bornOutcomeProb n m ψ k l * (1 - bornOutcomeProb n m ψ k l) / (S : ℝ) := by
  let w : Fin (2 ^ n) × Fin (2 ^ m) → ℝ := fun p ↦ bornOutcomeProb n m ψ p.1 p.2
  have hw : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), w p = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_bornOutcomeProb_eq_one n m hψ
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have hcount_sq :
      ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
        (∏ s : Fin S, w (ω s)) * (outcomeShotCount ω (k, l) : ℝ) ^ 2 =
      (S : ℝ) ^ 2 * w (k, l) ^ 2 + (S : ℝ) * w (k, l) * (1 - w (k, l)) := by
    have hsq_expand : ∀ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
        (outcomeShotCount ω (k, l) : ℝ) ^ 2 =
          ∑ s₁ : Fin S, ∑ s₂ : Fin S,
            (if ω s₁ = (k, l) then (1 : ℝ) else 0) * (if ω s₂ = (k, l) then (1 : ℝ) else 0) := by
      intro ω; rw [outcomeShotCount_cast_eq_sum_ite, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq_expand, Finset.mul_sum]; rw [Finset.sum_comm]
    have hrow : ∀ s₁ : Fin S,
        ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m), ∑ s₂ : Fin S,
          (∏ s : Fin S, w (ω s)) *
            ((if ω s₁ = (k, l) then (1 : ℝ) else 0) *
              (if ω s₂ = (k, l) then (1 : ℝ) else 0)) =
        (S : ℝ) * w (k, l) ^ 2 + w (k, l) * (1 - w (k, l)) := by
      intro s₁; rw [Finset.sum_comm]
      have hpair : ∀ s₂ : Fin S,
          ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
            (∏ s : Fin S, w (ω s)) *
              ((if ω s₁ = (k, l) then (1 : ℝ) else 0) *
                (if ω s₂ = (k, l) then (1 : ℝ) else 0)) =
          w (k, l) ^ 2 + (if s₂ = s₁ then w (k, l) - w (k, l) ^ 2 else 0) := by
        intro s₂; rcases eq_or_ne s₂ s₁ with rfl | hne
        · have idem : ∀ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
              (if ω s₂ = (k, l) then (1 : ℝ) else 0) * (if ω s₂ = (k, l) then (1 : ℝ) else 0) =
                (if ω s₂ = (k, l) then (1 : ℝ) else 0) := fun ω ↦ by split_ifs <;> ring
          simp_rw [idem, sum_prod_trajectory_ind_single w hw s₂ (k, l)]; simp
        · rw [sum_prod_trajectory_ind_pair_ne w hw hne.symm (k, l)]; simp [hne]
      simp_rw [hpair, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hrow]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have htot := sum_prod_trajectory_eq_one (S := S) w hw
  have hmean := sum_prod_bornOutcomeProb_count (S := S) hψ k l
  have hdecomp : ∀ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, w (ω s)) *
        (empiricalShotProb n m (outcomeShotCount ω) S k l - w (k, l)) ^ 2 =
      ((∏ s : Fin S, w (ω s)) * (outcomeShotCount ω (k, l) : ℝ) ^ 2 -
        2 * (S : ℝ) * w (k, l) * ((∏ s : Fin S, w (ω s)) * (outcomeShotCount ω (k, l) : ℝ)) +
        (S : ℝ) ^ 2 * w (k, l) ^ 2 * (∏ s : Fin S, w (ω s))) / (S : ℝ) ^ 2 := by
    intro ω; rw [empiricalShotProb_def]; field_simp [hS_ne]; ring
  change ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, w (ω s)) *
        (empiricalShotProb n m (outcomeShotCount ω) S k l - w (k, l)) ^ 2 =
      w (k, l) * (1 - w (k, l)) / (S : ℝ)
  simp_rw [hdecomp]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hcount_sq, hmean, htot]
  field_simp [hS_ne]; ring

/-- Finite-shot Chebyshev tail concentration bound: for any normalized state $\psi$, $S > 0$ shots,
and tolerance $\varepsilon > 0$,
$\mathbb{P}(|C_{kl}/S - \mathbb{P}(k, l)| \ge \varepsilon) \le
\mathbb{P}(k, l)(1 - \mathbb{P}(k, l)) / (S \varepsilon^2)$. -/
theorem sum_ite_abs_sub_empiricalShotProb_ge_le (n m : ℕ) {ψ : GridStateSpace n m}
    (hψ : QuantumInformation.IsNormalizedState ψ) {S : ℕ} (hS : 0 < S) {ε : ℝ} (hε : 0 < ε)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
      (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) *
        (if ε ≤ |empiricalShotProb n m (outcomeShotCount ω) S k l - bornOutcomeProb n m ψ k l|
          then (1 : ℝ) else 0) ≤
      bornOutcomeProb n m ψ k l * (1 - bornOutcomeProb n m ψ k l) / ((S : ℝ) * ε ^ 2) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hmarkov :
      ε ^ 2 *
        ∑ ω : Fin S → Fin (2 ^ n) × Fin (2 ^ m),
          (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) *
            (if ε ≤ |empiricalShotProb n m (outcomeShotCount ω) S k l - bornOutcomeProb n m ψ k l|
              then (1 : ℝ) else 0) ≤
        bornOutcomeProb n m ψ k l * (1 - bornOutcomeProb n m ψ k l) / (S : ℝ) := by
    rw [← expected_sq_sub_empiricalShotProb n m hψ hS k l, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw_nonneg : 0 ≤ ∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2 :=
      Finset.prod_nonneg fun s _ ↦ bornOutcomeProb_nonneg n m ψ (ω s).1 (ω s).2
    let d : ℝ := empiricalShotProb n m (outcomeShotCount ω) S k l - bornOutcomeProb n m ψ k l
    have hpt : ε ^ 2 * (if ε ≤ |d| then (1 : ℝ) else 0) ≤ d ^ 2 := by
      split_ifs with h
      · have habs : ε ≤ |d| := h
        calc ε ^ 2 * 1 = ε ^ 2 := mul_one _
          _ ≤ |d| ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hε, abs_abs]; exact habs)
          _ = d ^ 2 := sq_abs d
      · rw [mul_zero]; exact sq_nonneg d
    calc ε ^ 2 * ((∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) *
            (if ε ≤ |d| then (1 : ℝ) else 0))
        = (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) *
            (ε ^ 2 * (if ε ≤ |d| then (1 : ℝ) else 0)) := by ring
      _ ≤ (∏ s : Fin S, bornOutcomeProb n m ψ (ω s).1 (ω s).2) * d ^ 2 :=
          mul_le_mul_of_nonneg_left hpt hw_nonneg
  rw [← div_div]; exact (le_div_iff₀' hε2_pos).mpr hmarkov

/-- Normalized count matrix $a_{kl} = \sqrt{C_{kl}} / \sqrt{\sum_{p} C_p} \in \mathbb{C}$ built
from measurement occurrence counts $C_{kl}$. -/
noncomputable def normalizedCountMatrix (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) : ℂ :=
  ((Real.sqrt (C (k, l) : ℝ) / Real.sqrt (∑ p : Fin (2 ^ n) × Fin (2 ^ m), (C p : ℝ))) : ℝ)

/-- Definitional expansion of `normalizedCountMatrix`. -/
theorem normalizedCountMatrix_def (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    normalizedCountMatrix n m C k l =
      ((Real.sqrt (C (k, l) : ℝ) /
        Real.sqrt (∑ p : Fin (2 ^ n) × Fin (2 ^ m), (C p : ℝ))) : ℝ) := by rfl

/-- Every entry of `normalizedCountMatrix` has zero imaginary part. -/
@[simp]
theorem im_normalizedCountMatrix (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    (normalizedCountMatrix n m C k l).im = 0 := Complex.ofReal_im _

/-- Normalization identity $\sum_{k,l} |a_{kl}|^2 = 1$ for `normalizedCountMatrix` whenever at
least one outcome has positive shot count. -/
theorem sum_norm_sq_normalizedCountMatrix_eq_one (n m : ℕ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ)
    (hC : ∃ p, 0 < C p) :
    ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), ‖normalizedCountMatrix n m C k l‖ ^ 2 = 1 := by
  rcases hC with ⟨p₀, hp₀⟩
  let tot : ℝ := ∑ p : Fin (2 ^ n) × Fin (2 ^ m), (C p : ℝ)
  have htot_pos : 0 < tot :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hp₀)
      (Finset.single_le_sum (fun p _ ↦ Nat.cast_nonneg (C p)) (Finset.mem_univ p₀))
  have hterm : ∀ (k : Fin (2 ^ n)) (l : Fin (2 ^ m)),
      ‖normalizedCountMatrix n m C k l‖ ^ 2 = (C (k, l) : ℝ) / tot := fun k l ↦ by
    rw [normalizedCountMatrix_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (le_of_lt htot_pos)]
  simp_rw [hterm]; rw [← Fintype.sum_prod_type', ← Finset.sum_div]
  exact div_self (ne_of_gt htot_pos)

/-- When total shot counts equal $S$, `normalizedCountMatrix` agrees entrywise with
`empiricalAmplitudeMag`. -/
theorem normalizedCountMatrix_eq_empiricalAmplitudeMag (n m : ℕ)
    (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) (S : ℕ)
    (hsum : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), C p = S)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    normalizedCountMatrix n m C k l = (empiricalAmplitudeMag n m C S k l : ℂ) := by
  rw [normalizedCountMatrix_def, empiricalAmplitudeMag_def, empiricalShotProb_def,
    Real.sqrt_div (Nat.cast_nonneg _)]
  have hcast : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), (C p : ℝ) = (S : ℝ) := by exact_mod_cast hsum
  rw [hcast]

end Papers.arxiv_2506_07743
