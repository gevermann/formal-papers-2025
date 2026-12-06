module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.Network
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Distributionally Robust Service Time Window Design

This module formalizes Section 3.2 ("Design under Partially Known Distribution") of
"Service Time Window Design in Last-Mile Delivery" (`arXiv:2508.01032`):

1. **Moment ambiguity sets** (`FixedMomentFamily`, `frobeniusDist`, `MomentAmbiguitySet`):
   the fixed-moment family $\mathcal{F}_{(\bar\mu, \bar C)}$ and the ellipsoid-Frobenius
   ambiguity set $\mathbb{D}$ on `TauCeti.covMatrix` and `Matrix.Norms.Frobenius`.
2. **Realizability and Scarf's minimax theorem** (`nonempty_fixedMomentFamily_of_posSemidef`,
   `integral_earliness_le_scarfBound`, `integral_tardiness_le_scarfBound`,
   `exists_mem_fixedMomentFamily_earliness_eq`, `exists_mem_fixedMomentFamily_tardiness_eq`,
   `sSup_stochEarliness_fixedMomentFamily`, `sSup_stochTardiness_fixedMomentFamily`).
3. **Closed-form cost and repaired Proposition 4** (`fixedMomentCost`, `convexOn_fixedMomentCost`,
   `hasDerivAt_fixedMomentCost_left`, `hasDerivAt_fixedMomentCost_right`, `droWingCoeff`,
   `droOptLower`, `droOptUpper`, `droOptLower_le_droOptUpper`, `isMin_fixedMomentCost_droOpt`,
   `fixedMomentCost_droOpt_eq`), specialization to $a_\ell = a_u = 1$, and comparative statics.
4. **Non-vacuity witness**: explicit $2$-arc strictly positive-definite covariance model.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Papers.arxiv_2508_01032

/-! ### Section 1: Moment Ambiguity Sets -/

section AmbiguitySets

/-- Fixed-moment family `ℱ_(μ, C)` of probability measures on `EuclideanSpace ℝ A` with finite
second moment, mean `μ`, and covariance matrix `C`. -/
@[expose] def FixedMomentFamily {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) :
    Set (Measure (EuclideanSpace ℝ A)) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ t, t ∂P) = μ ∧ TauCeti.covMatrix P = C}

/-- Definitional unfolding of `FixedMomentFamily`. -/
lemma fixedMomentFamily_def {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) :
    FixedMomentFamily μ C =
      {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ t, t ∂P) = μ ∧ TauCeti.covMatrix P = C} :=
  rfl

/-- Membership characterization for `FixedMomentFamily`. -/
@[simp, grind =]
theorem mem_fixedMomentFamily_iff {A : Type*} [Fintype A]
    {μ : EuclideanSpace ℝ A} {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} :
    P ∈ FixedMomentFamily μ C ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ t, t ∂P) = μ ∧ TauCeti.covMatrix P = C := .rfl

/-- Any covariance matrix realized by `FixedMomentFamily μ C` is positive semidefinite. -/
theorem posSemidef_of_mem_fixedMomentFamily {A : Type*} [Fintype A]
    {μ : EuclideanSpace ℝ A} {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)}
    (hP : P ∈ FixedMomentFamily μ C) : C.PosSemidef := by
  have : IsProbabilityMeasure P := hP.1
  rw [← hP.2.2.2]; exact TauCeti.posSemidef_covMatrix P hP.2.1

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm distance `‖C - CHat‖_F` between two `A × A` real matrices. -/
@[expose] noncomputable def frobeniusDist {A : Type*} [Fintype A]
    (C CHat : Matrix A A ℝ) : ℝ := ‖C - CHat‖

/-- Definitional unfolding of `frobeniusDist`. -/
lemma frobeniusDist_def {A : Type*} [Fintype A] (C CHat : Matrix A A ℝ) :
    frobeniusDist C CHat = ‖C - CHat‖ := rfl

/-- Nonnegativity of `frobeniusDist`. -/
theorem frobeniusDist_nonneg {A : Type*} [Fintype A] (C CHat : Matrix A A ℝ) :
    0 ≤ frobeniusDist C CHat := norm_nonneg _

/-- Self-distance vanishes for `frobeniusDist`. -/
@[simp] theorem frobeniusDist_self {A : Type*} [Fintype A] (C : Matrix A A ℝ) :
    frobeniusDist C C = 0 := by simp [frobeniusDist]

/-- Coordinate formula for `frobeniusDist`. -/
theorem frobeniusDist_eq_sqrt_sum {A : Type*} [Fintype A] (C CHat : Matrix A A ℝ) :
    frobeniusDist C CHat = √(∑ i : A, ∑ j : A, (C i j - CHat i j) ^ 2) := by
  rw [frobeniusDist_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

end Frobenius

/-- Moment ambiguity set `𝔻` (`eq:ambiguity_set1`) on `EuclideanSpace ℝ A`. -/
@[expose] def MomentAmbiguitySet {A : Type*} [Fintype A] [DecidableEq A]
    (μHat : EuclideanSpace ℝ A) (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) :
    Set (Measure (EuclideanSpace ℝ A)) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧
    ((∫ t, t ∂P).ofLp - μHat.ofLp) ⬝ᵥ (CHat⁻¹ *ᵥ ((∫ t, t ∂P).ofLp - μHat.ofLp)) ≤ α₁ ∧
    frobeniusDist (TauCeti.covMatrix P) CHat ≤ α₂ ∧ (TauCeti.covMatrix P).PosSemidef}

/-- Definitional unfolding of `MomentAmbiguitySet`. -/
lemma momentAmbiguitySet_def {A : Type*} [Fintype A] [DecidableEq A]
    (μHat : EuclideanSpace ℝ A) (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) :
    MomentAmbiguitySet μHat CHat α₁ α₂ =
      {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧
        ((∫ t, t ∂P).ofLp - μHat.ofLp) ⬝ᵥ
          (CHat⁻¹ *ᵥ ((∫ t, t ∂P).ofLp - μHat.ofLp)) ≤ α₁ ∧
        frobeniusDist (TauCeti.covMatrix P) CHat ≤ α₂ ∧ (TauCeti.covMatrix P).PosSemidef} := rfl

/-- Characterization of membership in `MomentAmbiguitySet`. -/
@[simp, grind =]
theorem mem_momentAmbiguitySet_iff {A : Type*} [Fintype A] [DecidableEq A]
    {μHat : EuclideanSpace ℝ A} {CHat : Matrix A A ℝ} {α₁ α₂ : ℝ}
    {P : Measure (EuclideanSpace ℝ A)} :
    P ∈ MomentAmbiguitySet μHat CHat α₁ α₂ ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧
        ((∫ t, t ∂P).ofLp - μHat.ofLp) ⬝ᵥ
          (CHat⁻¹ *ᵥ ((∫ t, t ∂P).ofLp - μHat.ofLp)) ≤ α₁ ∧
        frobeniusDist (TauCeti.covMatrix P) CHat ≤ α₂ ∧ (TauCeti.covMatrix P).PosSemidef := .rfl

/-- Inclusion of `FixedMomentFamily μ C` inside `MomentAmbiguitySet μHat CHat α₁ α₂`. -/
theorem fixedMomentFamily_subset_momentAmbiguitySet {A : Type*} [Fintype A] [DecidableEq A]
    {μ μHat : EuclideanSpace ℝ A} {C CHat : Matrix A A ℝ} {α₁ α₂ : ℝ}
    (hμ : (μ.ofLp - μHat.ofLp) ⬝ᵥ (CHat⁻¹ *ᵥ (μ.ofLp - μHat.ofLp)) ≤ α₁)
    (hC : frobeniusDist C CHat ≤ α₂) :
    FixedMomentFamily μ C ⊆ MomentAmbiguitySet μHat CHat α₁ α₂ := by
  intro P hP
  have hPSD := posSemidef_of_mem_fixedMomentFamily hP
  rcases hP with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, by simpa [h3] using hμ, by simpa [h4] using hC, by simpa [h4] using hPSD⟩

/-- Decomposition of `MomentAmbiguitySet` over `FixedMomentFamily μ C`. -/
theorem mem_momentAmbiguitySet_iff_exists {A : Type*} [Fintype A] [DecidableEq A]
    {μHat : EuclideanSpace ℝ A} {CHat : Matrix A A ℝ} {α₁ α₂ : ℝ}
    {P : Measure (EuclideanSpace ℝ A)} :
    P ∈ MomentAmbiguitySet μHat CHat α₁ α₂ ↔
      ∃ μ C, (μ.ofLp - μHat.ofLp) ⬝ᵥ (CHat⁻¹ *ᵥ (μ.ofLp - μHat.ofLp)) ≤ α₁ ∧
        frobeniusDist C CHat ≤ α₂ ∧ C.PosSemidef ∧ P ∈ FixedMomentFamily μ C := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨∫ t, t ∂P, TauCeti.covMatrix P, h3, h4, h5, h1, h2, rfl, rfl⟩, ?_⟩
  rintro ⟨μ, C, hμ, hC, _, hP⟩
  exact fixedMomentFamily_subset_momentAmbiguitySet hμ hC hP

end AmbiguitySets

/-! ### Section 2: Finite Atomic Mixtures & Spectral Realizability -/

section Realizability

private noncomputable def atomicMeasure {A ι : Type*} [Fintype ι]
    (p : ι → ℝ) (x : ι → EuclideanSpace ℝ A) : Measure (EuclideanSpace ℝ A) :=
  ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (x i)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (S : Set α) : (∑ i ∈ s, ν i) S = ∑ i ∈ s, ν i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma isProbabilityMeasure_atomicMeasure {A ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1)
    (x : ι → EuclideanSpace ℝ A) : IsProbabilityMeasure (atomicMeasure p x) := by
  refine ⟨?_⟩
  rw [atomicMeasure, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i), hsum, ENNReal.ofReal_one]

private lemma integrable_atomicMeasure {A ι F : Type*} [Finite A] [Fintype ι]
    [NormedAddCommGroup F] (p : ι → ℝ) (x : ι → EuclideanSpace ℝ A)
    (f : EuclideanSpace ℝ A → F) : Integrable f (atomicMeasure p x) := by
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  by_cases hi : p i ≤ 0
  · simp [ENNReal.ofReal_eq_zero.mpr hi]
  · exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (lt_of_not_ge hi)).ne'
      ENNReal.ofReal_lt_top.ne).mpr (integrable_dirac (by simp))

private lemma integral_atomicMeasure {A ι F : Type*} [Finite A] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → EuclideanSpace ℝ A) (f : EuclideanSpace ℝ A → F) :
    ∫ z, f z ∂(atomicMeasure p x) = ∑ i : ι, p i • f (x i) := by
  rw [atomicMeasure, integral_finsetSum_measure fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp i), integral_dirac]
  · by_cases hi : p i ≤ 0
    · simp [ENNReal.ofReal_eq_zero.mpr hi]
    · exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (lt_of_not_ge hi)).ne'
        ENNReal.ofReal_lt_top.ne).mpr (integrable_dirac (by simp))

private lemma memLp_two_id_atomicMeasure {A ι : Type*} [Fintype A] [Fintype ι]
    (p : ι → ℝ) (x : ι → EuclideanSpace ℝ A) :
    MemLp (id : EuclideanSpace ℝ A → EuclideanSpace ℝ A) 2 (atomicMeasure p x) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_atomicMeasure p x _)

private lemma covMatrix_atomicMeasure_add {A ι : Type*} [Finite A] [Fintype ι]
    (μ : EuclideanSpace ℝ A) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (Δ : ι → EuclideanSpace ℝ A) (hzero : ∑ i, p i • Δ i = 0) (a b : A) :
    TauCeti.covMatrix (atomicMeasure p (fun i ↦ μ + Δ i)) a b =
      ∑ i : ι, p i * (Δ i).ofLp a * (Δ i).ofLp b := by
  have hint : ∀ c : A, ∫ z, z.ofLp c ∂(atomicMeasure p (fun i ↦ μ + Δ i)) = μ.ofLp c := fun c ↦ by
    rw [integral_atomicMeasure hp]
    simp only [PiLp.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum, one_mul]
    have h0 : (∑ i : ι, p i • Δ i).ofLp c = 0 := by rw [hzero]; simp
    simpa [Finset.sum_apply] using h0
  rw [TauCeti.covMatrix_apply, covariance, hint a, hint b, integral_atomicMeasure hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.add_apply, add_sub_cancel_left, smul_eq_mul]; ring

private noncomputable def spectralVec {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℝ} (hM : M.PosSemidef) (k : A) : EuclideanSpace ℝ A :=
  √(hM.isHermitian.eigenvalues k) • hM.isHermitian.eigenvectorBasis k

private lemma spectralVec_sum_eq {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℝ} (hM : M.PosSemidef) (a b : A) :
    M a b = ∑ k : A, (spectralVec hM k).ofLp a * (spectralVec hM k).ofLp b := by
  let hH := hM.isHermitian
  have hspec := congrArg (fun N : Matrix A A ℝ ↦ N a b) hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec; rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, spectralVec, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (hH.eigenvectorBasis k).ofLp a * hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp b
    _ = √(hH.eigenvalues k) ^ 2 *
          ((hH.eigenvectorBasis k).ofLp a * (hH.eigenvectorBasis k).ofLp b) := by
        rw [Real.sq_sqrt (hM.eigenvalues_nonneg k)]; ring
    _ = _ := by ring

private noncomputable def mixedProb {A : Type*} [Fintype A] (pZ : Bool → ℝ) :
    Bool × (A × Bool) → ℝ :=
  fun q ↦ pZ q.1 * (1 / (2 * (Fintype.card A : ℝ)))

private noncomputable def mixedPoint {A : Type*} [Fintype A]
    (μ u0 : EuclideanSpace ℝ A) (u : A → EuclideanSpace ℝ A) (z : Bool → ℝ) :
    Bool × (A × Bool) → EuclideanSpace ℝ A :=
  fun q ↦ μ + z q.1 • u0 +
    (if q.2.2 then √(Fintype.card A : ℝ) else -√(Fintype.card A : ℝ)) • u q.2.1

private lemma sum_uniform_prod_eq_one {A : Type*} [Fintype A] [Nonempty A] :
    ∑ _x : A × Bool, (1 / (2 * (Fintype.card A : ℝ))) = 1 := by
  have hN : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hN.ne']

private lemma mixedAtomicMeasure_mem {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (μ u0 : EuclideanSpace ℝ A) {M C : Matrix A A ℝ} (hM : M.PosSemidef)
    (hdecomp : ∀ a b, u0.ofLp a * u0.ofLp b + M a b = C a b)
    {pZ z : Bool → ℝ} (hpZ : ∀ r, 0 ≤ pZ r) (hpZ_sum : ∑ r, pZ r = 1)
    (hz_mean : ∑ r, pZ r * z r = 0) (hz_var : ∑ r, pZ r * z r ^ 2 = 1) :
    atomicMeasure (mixedProb pZ) (mixedPoint μ u0 (spectralVec hM) z) ∈
      FixedMomentFamily μ C := by
  let u := spectralVec hM
  let N : ℝ := (Fintype.card A : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have h1_sum : ∑ _x : A × Bool, (1 / (2 * N)) = 1 := sum_uniform_prod_eq_one
  have hp_nonneg : ∀ q, 0 ≤ mixedProb pZ q := fun q ↦ mul_nonneg (hpZ q.1) (by positivity)
  have hp_sum : ∑ q : Bool × (A × Bool), mixedProb pZ q = 1 := by
    rw [Fintype.sum_prod_type]
    change ∑ x : Bool, ∑ _y : A × Bool, pZ x * (1 / (2 * N)) = 1
    simp_rw [← Finset.mul_sum, h1_sum, mul_one]; exact hpZ_sum
  let Δ : Bool × (A × Bool) → EuclideanSpace ℝ A :=
    fun q ↦ z q.1 • u0 + (if q.2.2 then √N else -√N) • u q.2.1
  have hΔ_eq : mixedPoint μ u0 u z = fun q ↦ μ + Δ q := by
    ext q a; simp [mixedPoint, Δ, N, add_assoc]
  have hΔ_zero : ∑ q : Bool × (A × Bool), mixedProb pZ q • Δ q = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [mixedProb, Δ, smul_add, Finset.sum_add_distrib, smul_smul]
    have h1 : ∑ x : Bool, ∑ _y : A × Bool, (pZ x * (1 / (2 * N)) * z x) • u0 = 0 := by
      have hs : ∀ x : Bool, ∑ _y : A × Bool, (pZ x * (1 / (2 * N)) * z x) • u0 =
          (pZ x * z x) • u0 := fun x ↦ by
        rw [← Finset.sum_smul]
        have hc : ∑ _y : A × Bool, (pZ x * (1 / (2 * N)) * z x) = pZ x * z x := by
          calc ∑ _y : A × Bool, (pZ x * (1 / (2 * N)) * z x)
            _ = (pZ x * z x) * ∑ _y : A × Bool, (1 / (2 * N)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = pZ x * z x := by rw [h1_sum, mul_one]
        rw [hc]
      simp_rw [hs, ← Finset.sum_smul, hz_mean, zero_smul]
    have h2 : ∑ x : Bool, ∑ y : A × Bool,
        (pZ x * (1 / (2 * N)) * (if y.2 then √N else -√N)) • u y.1 = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun k _ ↦ by simp
    rw [h1, h2, add_zero]
  refine ⟨isProbabilityMeasure_atomicMeasure hp_nonneg hp_sum _,
    memLp_two_id_atomicMeasure _ _, ?_, ?_⟩
  · rw [hΔ_eq, integral_atomicMeasure hp_nonneg]
    simp [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hp_sum, hΔ_zero]
  · ext a b
    rw [hΔ_eq, covMatrix_atomicMeasure_add μ hp_nonneg hp_sum Δ hΔ_zero a b,
      Fintype.sum_prod_type]
    have hcross : ∀ q : Bool × (A × Bool),
        mixedProb pZ q * (Δ q).ofLp a * (Δ q).ofLp b =
          (pZ q.1 * z q.1 ^ 2) * ((1 / (2 * N)) * (u0.ofLp a * u0.ofLp b)) +
          (pZ q.1 * z q.1) * ((1 / (2 * N)) * (if q.2.2 then √N else -√N) *
            (u0.ofLp a * (u q.2.1).ofLp b + (u q.2.1).ofLp a * u0.ofLp b)) +
          pZ q.1 * ((1 / (2 * N)) * (if q.2.2 then √N else -√N) ^ 2 *
            ((u q.2.1).ofLp a * (u q.2.1).ofLp b)) := fun q ↦ by
      simp only [mixedProb, Δ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hcross, Finset.sum_add_distrib]
    have ht1 : (∑ x : Bool, ∑ _y : A × Bool,
        (pZ x * z x ^ 2) * ((1 / (2 * N)) * (u0.ofLp a * u0.ofLp b))) =
        u0.ofLp a * u0.ofLp b := by
      have hin : ∀ x : Bool, ∑ _y : A × Bool,
          (pZ x * z x ^ 2) * ((1 / (2 * N)) * (u0.ofLp a * u0.ofLp b)) =
          (pZ x * z x ^ 2) * (u0.ofLp a * u0.ofLp b) := fun x ↦ by
        rw [← Finset.mul_sum, ← Finset.sum_mul, h1_sum, one_mul]
      simp_rw [hin, ← Finset.sum_mul, hz_var, one_mul]
    have ht2 : (∑ x : Bool, ∑ y : A × Bool,
        (pZ x * z x) * ((1 / (2 * N)) * (if y.2 then √N else -√N) *
          (u0.ofLp a * (u y.1).ofLp b + (u y.1).ofLp a * u0.ofLp b))) = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hz_mean, zero_mul]
    have ht3 : (∑ x : Bool, ∑ y : A × Bool,
        pZ x * ((1 / (2 * N)) * (if y.2 then √N else -√N) ^ 2 *
          ((u y.1).ofLp a * (u y.1).ofLp b))) = M a b := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpZ_sum, one_mul, Fintype.sum_prod_type]
      rw [spectralVec_sum_eq hM a b]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, neg_sq, Real.sq_sqrt hN.le]
      field_simp [hN.ne']; ring
    rw [ht1, ht2, add_zero, ht3, hdecomp a b]

/-- Every positive semidefinite covariance matrix `C` and mean vector `μ` are jointly realized by
a probability measure in `FixedMomentFamily μ C`. -/
theorem nonempty_fixedMomentFamily_of_posSemidef {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) :
    (FixedMomentFamily μ C).Nonempty := by
  classical
  by_cases hA : IsEmpty A
  · refine ⟨Measure.dirac μ, inferInstance,
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_dirac (by simp)),
      integral_dirac (fun t : EuclideanSpace ℝ A ↦ t) μ, ?_⟩
    ext a; exact False.elim (hA.false a)
  · rw [not_isEmpty_iff] at hA
    let pZ : Bool → ℝ := fun _ ↦ 1 / 2
    let z : Bool → ℝ := fun b ↦ if b then 1 else -1
    exact ⟨_, mixedAtomicMeasure_mem μ 0 hC (fun _ _ ↦ by simp) (pZ := pZ) (z := z)
      (fun _ ↦ by norm_num [pZ]) (by simp [pZ]) (by simp [pZ, z]) (by simp [pZ, z])⟩

end Realizability

/-! ### Section 3: Scarf's Minimax Expectation Identities -/

section Scarf

/-- Scarf worst-case hinge bound `(m + √(s² + m²)) / 2` for mean `m` and variance `s2`. -/
@[expose] noncomputable def scarfBound (m s2 : ℝ) : ℝ := (1 / 2 : ℝ) * (m + √(s2 + m ^ 2))

/-- Definitional unfolding of `scarfBound`. -/
lemma scarfBound_def (m s2 : ℝ) : scarfBound m s2 = (1 / 2 : ℝ) * (m + √(s2 + m ^ 2)) := rfl

/-- Nonnegativity of `scarfBound m s2` when `0 ≤ s2`. -/
theorem scarfBound_nonneg (m : ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) : 0 ≤ scarfBound m s2 := by
  rw [scarfBound_def]
  have h1 : |m| ≤ √(s2 + m ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  linarith [neg_abs_le m]

/-- Variance `yᵀ C y` of arrival time along `y` under covariance matrix `C`. -/
@[expose] def arrivalVar {A : Type*} [Fintype A] (C : Matrix A A ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ (C *ᵥ y)

/-- Definitional unfolding of `arrivalVar`. -/
lemma arrivalVar_def {A : Type*} [Fintype A] (C : Matrix A A ℝ) (y : A → ℝ) :
    arrivalVar C y = y ⬝ᵥ (C *ᵥ y) := rfl

/-- Nonnegativity of `arrivalVar C y` when `C` is positive semidefinite. -/
theorem arrivalVar_nonneg {A : Type*} [Fintype A] {C : Matrix A A ℝ} (hC : C.PosSemidef)
    (y : A → ℝ) : 0 ≤ arrivalVar C y := by
  simpa [arrivalVar_def] using hC.dotProduct_mulVec_nonneg y

/-- Square-integrability of `arrivalTime y` for any measure in `FixedMomentFamily μ C`. -/
theorem arrivalTime_memLp {A : Type*} [Fintype A] {μ : EuclideanSpace ℝ A}
    {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} (hP : P ∈ FixedMomentFamily μ C)
    (y : A → ℝ) : MemLp (arrivalTime y) 2 P := by
  have hfun : arrivalTime y = fun t ↦ (innerSL ℝ (WithLp.toLp 2 y)) t := by
    ext t; exact arrivalTime_eq_inner y t
  rw [hfun]; exact (innerSL ℝ (WithLp.toLp 2 y)).comp_memLp' hP.2.1

/-- Expected arrival time `𝔼_P[τ(y, t)] = yᵀ μ` for `P ∈ FixedMomentFamily μ C`. -/
theorem arrivalTime_mean_eq {A : Type*} [Fintype A] {μ : EuclideanSpace ℝ A}
    {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} (hP : P ∈ FixedMomentFamily μ C)
    (y : A → ℝ) : ∫ t, arrivalTime y t ∂P = y ⬝ᵥ μ.ofLp := by
  have : IsProbabilityMeasure P := hP.1
  have hfun : arrivalTime y = fun t ↦ (innerSL ℝ (WithLp.toLp 2 y)) (id t) := by
    ext t; exact arrivalTime_eq_inner y t
  rw [hfun, ContinuousLinearMap.integral_comp_comm _ (hP.2.1.integrable one_le_two),
    show (∫ t, id t ∂P) = μ from hP.2.2.1, innerSL_apply_apply]
  exact (arrivalTime_eq_inner y μ).symm

/-- Variance `Var_P[τ(y, t)] = yᵀ C y` for `P ∈ FixedMomentFamily μ C`. -/
theorem arrivalTime_variance_eq {A : Type*} [Fintype A] {μ : EuclideanSpace ℝ A}
    {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} (hP : P ∈ FixedMomentFamily μ C)
    (y : A → ℝ) : Var[arrivalTime y; P] = arrivalVar C y := by
  classical
  have : IsProbabilityMeasure P := hP.1
  have hfun : arrivalTime y = fun t ↦ inner ℝ (WithLp.toLp 2 y) t := by
    ext t; exact arrivalTime_eq_inner y t
  rw [hfun, ← covarianceBilin_self hP.2.1 (WithLp.toLp 2 y),
    TauCeti.covarianceBilin_eq_covMatrix P hP.2.1, hP.2.2.2, arrivalVar_def,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toLpLin_apply, dotProduct_comm]

private lemma hinge_le_quadratic_majorant {a c : ℝ} (hc : 0 < c) :
    max a 0 ≤ (1 / 2 : ℝ) * a + (c + a ^ 2 / c) / 4 := by
  have h1 : 2 * c * |a| ≤ c ^ 2 + a ^ 2 := by rw [← sq_abs a]; linarith [sq_nonneg (c - |a|)]
  have hsq : |a| ≤ (c + a ^ 2 / c) / 2 := by
    have h2 : 2 * |a| ≤ c + a ^ 2 / c := by rw [← mul_le_mul_iff_right₀ hc]; field_simp; linarith
    linarith
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]; linarith [abs_of_nonpos ha]
  · rw [max_eq_left ha]; linarith [abs_of_nonneg ha]

private lemma integral_hinge_of_arrivalVar_zero {A : Type*} [Fintype A]
    {μ : EuclideanSpace ℝ A} {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)}
    (hP : P ∈ FixedMomentFamily μ C) (y : A → ℝ) (sgn d : ℝ)
    (hs2_zero : arrivalVar C y = 0) :
    ∫ t, max (d + sgn * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 ∂P =
      scarfBound d (arrivalVar C y) := by
  have : IsProbabilityMeasure P := hP.1
  have hae := ae_eq_integral_of_variance_eq_zero (arrivalTime_memLp hP y)
    ((arrivalTime_variance_eq hP y).trans hs2_zero)
  rw [arrivalTime_mean_eq hP y] at hae
  have hint_ae : (fun t ↦ max (d + sgn * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0) =ᵐ[P]
      fun _ ↦ max d 0 := by
    filter_upwards [hae] with t ht; rw [ht, sub_self, mul_zero, add_zero]
  rw [integral_congr_ae hint_ae, integral_const, probReal_univ, one_smul, scarfBound_def,
    hs2_zero, zero_add, Real.sqrt_sq_eq_abs]
  rcases le_total d 0 with hd | hd
  · rw [max_eq_right hd, abs_of_nonpos hd]; ring
  · rw [max_eq_left hd, abs_of_nonneg hd]; ring

private lemma scarf_upper_general {A : Type*} [Fintype A] {μ : EuclideanSpace ℝ A}
    {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} (hP : P ∈ FixedMomentFamily μ C)
    (y : A → ℝ) (sgn d : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∫ t, max (d + sgn * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 ∂P ≤
      scarfBound d (arrivalVar C y) := by
  have : IsProbabilityMeasure P := hP.1
  set m := y ⬝ᵥ μ.ofLp
  set s2 := arrivalVar C y
  have hτ_lp := arrivalTime_memLp hP y
  have hτ_mean : ∫ t, arrivalTime y t ∂P = m := arrivalTime_mean_eq hP y
  have hτ_var : Var[arrivalTime y; P] = s2 := arrivalTime_variance_eq hP y
  have hs2 : 0 ≤ s2 := hτ_var ▸ variance_nonneg _ _
  rcases eq_or_lt_of_le hs2 with hs2_zero | hs2_pos
  · exact (integral_hinge_of_arrivalVar_zero hP y sgn d hs2_zero.symm).le
  · set c := √(s2 + d ^ 2)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hΔ_lp : MemLp (fun t ↦ arrivalTime y t - m) 2 P := hτ_lp.sub (memLp_const m)
    have hΔ_int := hΔ_lp.integrable one_le_two
    have hΔ_sq_int := hΔ_lp.integrable_sq
    have hΔ_mean : ∫ t, (arrivalTime y t - m) ∂P = 0 := by
      rw [integral_sub (hτ_lp.integrable one_le_two) (integrable_const m), integral_const,
        probReal_univ, one_smul, hτ_mean, sub_self]
    have hΔ_sq : ∫ t, (arrivalTime y t - m) ^ 2 ∂P = s2 := by
      rw [← hτ_var, variance_eq_integral hτ_lp.aemeasurable, hτ_mean]
    have hint_lhs : Integrable (fun t ↦ max (d + sgn * (arrivalTime y t - m)) 0) P :=
      ((integrable_const d).add (hΔ_int.const_mul sgn)).sup (integrable_const 0)
    set c₀ := (1 / 2 : ℝ) * d + (c + d ^ 2 / c) / 4
    set c₁ := sgn / 2 + d * sgn / (2 * c)
    set c₂ := 1 / (4 * c)
    have hmaj_eq : ∀ t, (1 / 2 : ℝ) * (d + sgn * (arrivalTime y t - m)) +
        (c + (d + sgn * (arrivalTime y t - m)) ^ 2 / c) / 4 =
        (c₀ + c₁ * (arrivalTime y t - m)) + c₂ * (arrivalTime y t - m) ^ 2 := fun t ↦ by
      rcases hsgn with rfl | rfl <;> dsimp [c₀, c₁, c₂] <;> ring
    have hint_rhs : Integrable (fun t ↦ (1 / 2 : ℝ) * (d + sgn * (arrivalTime y t - m)) +
        (c + (d + sgn * (arrivalTime y t - m)) ^ 2 / c) / 4) P := by
      simp_rw [hmaj_eq]
      exact ((integrable_const c₀).add (hΔ_int.const_mul c₁)).add (hΔ_sq_int.const_mul c₂)
    refine (integral_mono hint_lhs hint_rhs fun t ↦ hinge_le_quadratic_majorant hc).trans_eq ?_
    simp_rw [hmaj_eq]
    rw [integral_add (f := fun t ↦ c₀ + c₁ * (arrivalTime y t - m))
        ((integrable_const c₀).add (hΔ_int.const_mul c₁)) (hΔ_sq_int.const_mul c₂),
      integral_add (f := fun _ ↦ c₀) (integrable_const c₀) (hΔ_int.const_mul c₁),
      integral_const, probReal_univ, one_smul, integral_const_mul, hΔ_mean, mul_zero, add_zero,
      integral_const_mul, hΔ_sq]
    have hc2 : c ^ 2 = s2 + d ^ 2 := Real.sq_sqrt (by positivity)
    rw [scarfBound_def]; dsimp [c₀, c₂]; field_simp [hc.ne']; linarith

/-- Scarf upper bound on expected earliness for every `P ∈ FixedMomentFamily μ C`. -/
theorem integral_earliness_le_scarfBound {A : Type*} [Fintype A] {μ : EuclideanSpace ℝ A}
    {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} (hP : P ∈ FixedMomentFamily μ C)
    (y : A → ℝ) (l : ℝ) :
    ∫ t, earliness (arrivalTime y t) l ∂P ≤ scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) := by
  have hfun : (fun t ↦ earliness (arrivalTime y t) l) =
      fun t ↦ max ((l - y ⬝ᵥ μ.ofLp) + (-1) * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 := by
    ext t; simp only [earliness_def]; ring_nf
  rw [hfun]; exact scarf_upper_general hP y (-1) (l - y ⬝ᵥ μ.ofLp) (Or.inr rfl)

/-- Scarf upper bound on expected tardiness for every `P ∈ FixedMomentFamily μ C`. -/
theorem integral_tardiness_le_scarfBound {A : Type*} [Fintype A] {μ : EuclideanSpace ℝ A}
    {C : Matrix A A ℝ} {P : Measure (EuclideanSpace ℝ A)} (hP : P ∈ FixedMomentFamily μ C)
    (y : A → ℝ) (u : ℝ) :
    ∫ t, tardiness (arrivalTime y t) u ∂P ≤ scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y) := by
  have hfun : (fun t ↦ tardiness (arrivalTime y t) u) =
      fun t ↦ max ((y ⬝ᵥ μ.ofLp - u) + (1 : ℝ) * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 := by
    ext t; simp only [tardiness_def]; ring_nf
  rw [hfun]; exact scarf_upper_general hP y 1 (y ⬝ᵥ μ.ofLp - u) (Or.inl rfl)

private lemma posSemidef_cauchy_schwarz {A : Type*} [Fintype A]
    {C : Matrix A A ℝ} (hC : C.PosSemidef) (z y : A → ℝ) :
    (z ⬝ᵥ (C *ᵥ y)) ^ 2 ≤ (z ⬝ᵥ (C *ᵥ z)) * (y ⬝ᵥ (C *ᵥ y)) := by
  rcases eq_or_lt_of_le (arrivalVar_nonneg hC y) with hy0 | hy_pos
  · have hy_mul : C *ᵥ y = 0 := by
      rw [← hC.dotProduct_mulVec_zero_iff]; simpa [arrivalVar_def] using hy0.symm
    simp [hy_mul]
  · have hquad := hC.dotProduct_mulVec_nonneg ((y ⬝ᵥ (C *ᵥ y)) • z - (z ⬝ᵥ (C *ᵥ y)) • y)
    have hcomm : y ⬝ᵥ (C *ᵥ z) = z ⬝ᵥ (C *ᵥ y) := by
      simpa [star_trivial] using hC.isHermitian.star_dotProduct_mulVec_comm y z
    have hexp : star ((y ⬝ᵥ (C *ᵥ y)) • z - (z ⬝ᵥ (C *ᵥ y)) • y) ⬝ᵥ
        (C *ᵥ ((y ⬝ᵥ (C *ᵥ y)) • z - (z ⬝ᵥ (C *ᵥ y)) • y)) =
        (y ⬝ᵥ (C *ᵥ y)) * ((z ⬝ᵥ (C *ᵥ z)) * (y ⬝ᵥ (C *ᵥ y)) - (z ⬝ᵥ (C *ᵥ y)) ^ 2) := by
      simp [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct, hcomm]; ring
    rw [hexp] at hquad
    linarith [nonneg_of_mul_nonneg_right hquad hy_pos]

private lemma scarf_attain_general {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef)
    (y : A → ℝ) (sgn d : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ P ∈ FixedMomentFamily μ C,
      ∫ t, max (d + sgn * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 ∂P =
        scarfBound d (arrivalVar C y) := by
  classical
  rcases eq_or_lt_of_le (arrivalVar_nonneg hC y) with hs2_zero | hs2_pos
  · obtain ⟨P, hP⟩ := nonempty_fixedMomentFamily_of_posSemidef μ hC
    exact ⟨P, hP, integral_hinge_of_arrivalVar_zero hP y sgn d hs2_zero.symm⟩
  · have hA : Nonempty A := by
      by_contra hE; rw [not_nonempty_iff] at hE
      have hs0 : arrivalVar C y = 0 := by simp [arrivalVar_def]
      linarith
    let s2 := arrivalVar C y
    let σ := √s2
    have hσ : 0 < σ := Real.sqrt_pos.mpr hs2_pos
    have hσ2 : σ ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
    let u0 : EuclideanSpace ℝ A := (1 / σ) • WithLp.toLp 2 (C *ᵥ y)
    let M : Matrix A A ℝ := C - Matrix.vecMulVec u0.ofLp u0.ofLp
    have hM_herm : M.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext a b
      simp [M, Matrix.vecMulVec, (hC.isHermitian.apply b a).symm, mul_comm]
    have hvec_sq : ∀ z : A → ℝ,
        z ⬝ᵥ (Matrix.vecMulVec u0.ofLp u0.ofLp *ᵥ z) = (z ⬝ᵥ u0.ofLp) ^ 2 := fun z ↦ by
      simp only [Matrix.vecMulVec, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
        sq, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hM_psd : M.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun z ↦ ?_
      have hzu : (z ⬝ᵥ u0.ofLp) ^ 2 = (z ⬝ᵥ (C *ᵥ y)) ^ 2 / s2 := by
        have hdot : z ⬝ᵥ u0.ofLp = (1 / σ) * (z ⬝ᵥ (C *ᵥ y)) := by simp [u0, dotProduct_smul]
        rw [hdot, mul_pow, one_div, inv_pow, hσ2]; ring
      have hle : (z ⬝ᵥ (C *ᵥ y)) ^ 2 / s2 ≤ z ⬝ᵥ (C *ᵥ z) :=
        (div_le_iff₀ hs2_pos).mpr (posSemidef_cauchy_schwarz hC z y)
      simpa [M, star_trivial, Matrix.sub_mulVec, dotProduct_sub, hvec_sq z, hzu] using
        sub_nonneg.mpr hle
    have hy_u0 : y ⬝ᵥ u0.ofLp = σ := by
      have hdot : y ⬝ᵥ u0.ofLp = (1 / σ) * s2 := by simp [u0, dotProduct_smul, s2, arrivalVar_def]
      rw [hdot, ← hσ2]; field_simp [hσ.ne']
    have hM_y : y ⬝ᵥ (M *ᵥ y) = 0 := by
      rw [Matrix.sub_mulVec C _ y, dotProduct_sub, hvec_sq y, hy_u0, hσ2]
      exact sub_self (y ⬝ᵥ (C *ᵥ y))
    let u := spectralVec hM_psd
    have hy_u : ∀ k : A, y ⬝ᵥ (u k).ofLp = 0 := by
      have hsum0 : ∑ k : A, (y ⬝ᵥ (u k).ofLp) ^ 2 = 0 := by
        calc ∑ k : A, (y ⬝ᵥ (u k).ofLp) ^ 2
          _ = ∑ k : A, ∑ a : A, ∑ b : A, y a * ((u k).ofLp a * (u k).ofLp b) * y b :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ a : A, ∑ b : A, y a * M a b * y b := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
              dsimp [u]; simp_rw [spectralVec_sum_eq hM_psd a b, Finset.mul_sum, Finset.sum_mul]
          _ = y ⬝ᵥ (M *ᵥ y) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          _ = 0 := hM_y
      exact fun k ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k))
    let c := √(s2 + d ^ 2)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc2 : c ^ 2 = s2 + d ^ 2 := Real.sq_sqrt (by positivity)
    have hcd : |d| < c := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    let pZ : Bool → ℝ := fun r ↦ if r then (c + d) / (2 * c) else (c - d) / (2 * c)
    let z : Bool → ℝ := fun r ↦ sgn * (if r then (c - d) / σ else (-c - d) / σ)
    have hpZ : ∀ r, 0 ≤ pZ r := fun r ↦ by
      cases r <;> dsimp [pZ] <;> exact div_nonneg (by linarith [neg_abs_le d, le_abs_self d])
        (by positivity)
    have hpZ_sum : ∑ r, pZ r = 1 := by simp [pZ]; field_simp [hc.ne']; ring
    have hz_mean : ∑ r, pZ r * z r = 0 := by simp [pZ, z]; field_simp [hc.ne', hσ.ne']; ring
    have hz_var : ∑ r, pZ r * z r ^ 2 = 1 := by
      simp only [Fintype.sum_bool, pZ, z, ↓reduceIte, Bool.false_eq_true]
      have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hcd2 : c ^ 2 - d ^ 2 = s2 := by linarith
      calc ((c + d) / (2 * c)) * (sgn * ((c - d) / σ)) ^ 2 +
            ((c - d) / (2 * c)) * (sgn * ((-c - d) / σ)) ^ 2
        _ = sgn ^ 2 * (2 * c * (c ^ 2 - d ^ 2)) / (2 * c * σ ^ 2) := by ring
        _ = 1 := by
            rw [hsgn2, hcd2, hσ2]; field_simp [hc.ne', hs2_pos.ne']; rw [div_self hs2_pos.ne']
    have hP := mixedAtomicMeasure_mem μ u0 hM_psd
      (fun a b ↦ by simp [M, Matrix.vecMulVec_apply]; ring) hpZ hpZ_sum hz_mean hz_var
    refine ⟨_, hP, ?_⟩
    have hp_mix : ∀ q : Bool × (A × Bool), 0 ≤ mixedProb pZ q :=
      fun q ↦ mul_nonneg (hpZ q.1) (by positivity)
    rw [integral_atomicMeasure hp_mix]
    have hτ_pt : ∀ q : Bool × (A × Bool),
        arrivalTime y (mixedPoint μ u0 (spectralVec hM_psd) z q) - y ⬝ᵥ μ.ofLp =
          z q.1 * σ := fun q ↦ by
      rw [arrivalTime_eq_dotProduct]
      change y ⬝ᵥ (μ.ofLp + z q.1 • u0.ofLp +
        (if q.2.2 then √(Fintype.card A : ℝ) else -√(Fintype.card A : ℝ)) • (u q.2.1).ofLp) -
        y ⬝ᵥ μ.ofLp = z q.1 * σ
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hy_u0, hy_u q.2.1, mul_zero,
        add_zero, add_sub_cancel_left]
    have hmul : ∀ x : ℝ, sgn * ((sgn * x) * σ) = x * σ := fun x ↦ by
      rcases hsgn with rfl | rfl <;> ring
    have hinner : ∀ r : Bool,
        d + (if r then (c - d) / σ else (-c - d) / σ) * σ = if r then c else -c := fun r ↦ by
      cases r <;> dsimp <;> field_simp [hσ.ne'] <;> ring
    simp_rw [hτ_pt, smul_eq_mul, z, hmul, hinner]
    rw [Fintype.sum_prod_type]
    have hsum_inner : ∀ r : Bool,
        ∑ y : A × Bool, mixedProb pZ (r, y) * max (if r then c else -c) 0 =
          pZ r * max (if r then c else -c) 0 := fun r ↦ by
      simp only [mixedProb]
      calc ∑ _y : A × Bool, pZ r * (1 / (2 * (Fintype.card A : ℝ))) *
              max (if r then c else -c) 0
        _ = (pZ r * max (if r then c else -c) 0) *
              ∑ _y : A × Bool, (1 / (2 * (Fintype.card A : ℝ))) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = pZ r * max (if r then c else -c) 0 := by rw [sum_uniform_prod_eq_one, mul_one]
    simp_rw [hsum_inner]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [max_eq_left hc.le, max_eq_right (by linarith), mul_zero, add_zero, scarfBound_def]
    dsimp [pZ]; field_simp [hc.ne']; ring

/-- Scarf attainment for expected earliness over `FixedMomentFamily μ C`. -/
theorem exists_mem_fixedMomentFamily_earliness_eq {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ) (l : ℝ) :
    ∃ P ∈ FixedMomentFamily μ C,
      ∫ t, earliness (arrivalTime y t) l ∂P = scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) := by
  have hfun : ∀ P : Measure (EuclideanSpace ℝ A),
      (∫ t, earliness (arrivalTime y t) l ∂P) =
        ∫ t, max ((l - y ⬝ᵥ μ.ofLp) + (-1) * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 ∂P := fun P ↦
    integral_congr_ae (.of_forall fun t ↦ by simp only [earliness_def]; ring_nf)
  simp_rw [hfun]; exact scarf_attain_general μ hC y (-1) (l - y ⬝ᵥ μ.ofLp) (Or.inr rfl)

/-- Scarf attainment for expected tardiness over `FixedMomentFamily μ C`. -/
theorem exists_mem_fixedMomentFamily_tardiness_eq {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ) (u : ℝ) :
    ∃ P ∈ FixedMomentFamily μ C,
      ∫ t, tardiness (arrivalTime y t) u ∂P = scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y) := by
  have hfun : ∀ P : Measure (EuclideanSpace ℝ A),
      (∫ t, tardiness (arrivalTime y t) u ∂P) =
        ∫ t, max ((y ⬝ᵥ μ.ofLp - u) + (1 : ℝ) * (arrivalTime y t - y ⬝ᵥ μ.ofLp)) 0 ∂P := fun P ↦
    integral_congr_ae (.of_forall fun t ↦ by simp only [tardiness_def]; ring_nf)
  simp_rw [hfun]; exact scarf_attain_general μ hC y 1 (y ⬝ᵥ μ.ofLp - u) (Or.inl rfl)

/-- Exact worst-case expected earliness over `FixedMomentFamily μ C`. -/
theorem sSup_stochEarliness_fixedMomentFamily {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ) (l : ℝ) :
    sSup ((fun P ↦ ∫ t, earliness (arrivalTime y t) l ∂P) '' FixedMomentFamily μ C) =
      scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) := by
  obtain ⟨P₀, hP₀, hP₀_eq⟩ := exists_mem_fixedMomentFamily_earliness_eq μ hC y l
  have hup : ∀ v ∈ (fun P ↦ ∫ t, earliness (arrivalTime y t) l ∂P) '' FixedMomentFamily μ C,
      v ≤ scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) := by
    rintro _ ⟨P, hP, rfl⟩; exact integral_earliness_le_scarfBound hP y l
  exact le_antisymm (csSup_le ⟨_, P₀, hP₀, rfl⟩ hup)
    (hP₀_eq ▸ le_csSup ⟨scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y), hup⟩ ⟨P₀, hP₀, rfl⟩)

/-- Exact worst-case expected tardiness over `FixedMomentFamily μ C`. -/
theorem sSup_stochTardiness_fixedMomentFamily {A : Type*} [Fintype A]
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ) (u : ℝ) :
    sSup ((fun P ↦ ∫ t, tardiness (arrivalTime y t) u ∂P) '' FixedMomentFamily μ C) =
      scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y) := by
  obtain ⟨P₀, hP₀, hP₀_eq⟩ := exists_mem_fixedMomentFamily_tardiness_eq μ hC y u
  have hup : ∀ v ∈ (fun P ↦ ∫ t, tardiness (arrivalTime y t) u ∂P) '' FixedMomentFamily μ C,
      v ≤ scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y) := by
    rintro _ ⟨P, hP, rfl⟩; exact integral_tardiness_le_scarfBound hP y u
  exact le_antisymm (csSup_le ⟨_, P₀, hP₀, rfl⟩ hup)
    (hP₀_eq ▸ le_csSup ⟨scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y), hup⟩ ⟨P₀, hP₀, rfl⟩)

end Scarf

/-! ### Section 4: Closed-Form Worst-Case Cost & Repaired Proposition 4 -/

section FixedMomentCost

/-- Closed-form worst-case window cost over `FixedMomentFamily μ C`. -/
@[expose] noncomputable def fixedMomentCost {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ)
    (y : A → ℝ) (l u : ℝ) : ℝ :=
  w.aW * (u - l) +
    w.aL * scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) +
    w.aU * scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y)

/-- Definitional unfolding of `fixedMomentCost`. -/
lemma fixedMomentCost_def {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ)
    (y : A → ℝ) (l u : ℝ) :
    fixedMomentCost w μ C y l u =
      w.aW * (u - l) +
        w.aL * scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) +
        w.aU * scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y) := rfl

/-- Evaluation lemma for `fixedMomentCost`. -/
@[simp] theorem fixedMomentCost_apply {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ)
    (y : A → ℝ) (l u : ℝ) :
    fixedMomentCost w μ C y l u =
      w.aW * (u - l) +
        w.aL * scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y) +
        w.aU * scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y) := rfl

/-- Equality between `fixedMomentCost` and `windowCost` at the worst-case `sSup` values. -/
theorem fixedMomentCost_eq_sSup {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef)
    (y : A → ℝ) (l u : ℝ) :
    fixedMomentCost w μ C y l u =
      windowCost w.aW w.aL w.aU
        (fun l' ↦ sSup ((fun P ↦ ∫ t, earliness (arrivalTime y t) l' ∂P) ''
          FixedMomentFamily μ C))
        (fun u' ↦ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime y t) u' ∂P) ''
          FixedMomentFamily μ C))
        l u := by
  rw [windowCost_apply, sSup_stochEarliness_fixedMomentFamily μ hC,
    sSup_stochTardiness_fixedMomentFamily μ hC, fixedMomentCost_def w]

/-- Convexity of `m ↦ scarfBound m s2` whenever `0 ≤ s2`. -/
theorem convexOn_scarfBound {s2 : ℝ} (hs2 : 0 ≤ s2) :
    ConvexOn ℝ Set.univ (fun m ↦ scarfBound m s2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsqrt : √(s2 + (a * x + b * y) ^ 2) ≤ a * √(s2 + x ^ 2) + b * √(s2 + y ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcs : (x * y + s2) ^ 2 ≤ (s2 + x ^ 2) * (s2 + y ^ 2) := by
      have : (s2 + x ^ 2) * (s2 + y ^ 2) - (x * y + s2) ^ 2 = s2 * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg hs2 (sq_nonneg (x - y))]
    have hsq : (x * y + s2) ^ 2 ≤ (√(s2 + x ^ 2) * √(s2 + y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hcs
    have hprod : x * y + s2 ≤ √(s2 + x ^ 2) * √(s2 + y ^ 2) :=
      (abs_le_of_sq_le_sq' hsq (by positivity)).2
    calc s2 + (a * x + b * y) ^ 2
      _ = (a + b) ^ 2 * s2 + (a * x + b * y) ^ 2 := by rw [hab, one_pow, one_mul]
      _ = a ^ 2 * (s2 + x ^ 2) + b ^ 2 * (s2 + y ^ 2) + 2 * a * b * (x * y + s2) := by ring
      _ ≤ a ^ 2 * (s2 + x ^ 2) + b ^ 2 * (s2 + y ^ 2) +
            2 * a * b * (√(s2 + x ^ 2) * √(s2 + y ^ 2)) := by gcongr
      _ = (a * √(s2 + x ^ 2) + b * √(s2 + y ^ 2)) ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
  simp only [scarfBound_def, smul_eq_mul]; linarith

/-- Joint convexity of `(l, u) ↦ fixedMomentCost w μ C y l u` on `ℝ × ℝ` when `C.PosSemidef`. -/
theorem convexOn_fixedMomentCost {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef)
    (y : A → ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ fixedMomentCost w μ C y p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_scarfBound (arrivalVar_nonneg hC y)).2
  have hL := hconv (Set.mem_univ (p.1 - y ⬝ᵥ μ.ofLp)) (Set.mem_univ (q.1 - y ⬝ᵥ μ.ofLp))
    ha hb hab
  have hU := hconv (Set.mem_univ (y ⬝ᵥ μ.ofLp - p.2)) (Set.mem_univ (y ⬝ᵥ μ.ofLp - q.2))
    ha hb hab
  have hpL : a * p.1 + b * q.1 - y ⬝ᵥ μ.ofLp =
      a * (p.1 - y ⬝ᵥ μ.ofLp) + b * (q.1 - y ⬝ᵥ μ.ofLp) := by
    calc a * p.1 + b * q.1 - y ⬝ᵥ μ.ofLp
      _ = a * p.1 + b * q.1 - (a + b) * (y ⬝ᵥ μ.ofLp) := by rw [hab, one_mul]
      _ = _ := by ring
  have hpU : y ⬝ᵥ μ.ofLp - (a * p.2 + b * q.2) =
      a * (y ⬝ᵥ μ.ofLp - p.2) + b * (y ⬝ᵥ μ.ofLp - q.2) := by
    calc y ⬝ᵥ μ.ofLp - (a * p.2 + b * q.2)
      _ = (a + b) * (y ⬝ᵥ μ.ofLp) - (a * p.2 + b * q.2) := by rw [hab, one_mul]
      _ = _ := by ring
  simp only [fixedMomentCost_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hL hU ⊢
  rw [hpL, hpU]
  nlinarith [w.aL_nonneg, w.aU_nonneg]

/-- Derivative of `m ↦ scarfBound m s2` whenever `0 < s2 + m ^ 2`. -/
theorem hasDerivAt_scarfBound {m s2 : ℝ} (hm : 0 < s2 + m ^ 2) :
    HasDerivAt (fun x ↦ scarfBound x s2) ((1 / 2 : ℝ) * (1 + m / √(s2 + m ^ 2))) m := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * m) m :=
    (hasDerivAt_pow 2 m).congr_deriv (by simp)
  have hinner : HasDerivAt (fun x ↦ s2 + x ^ 2) (2 * m) m := hpow.const_add s2
  have hsum : HasDerivAt (fun x ↦ x + √(s2 + x ^ 2)) (1 + 2 * m / (2 * √(s2 + m ^ 2))) m :=
    (hasDerivAt_id m).add (hinner.sqrt hm.ne')
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  field_simp

/-- Partial derivative of `fixedMomentCost` with respect to `l`. -/
theorem hasDerivAt_fixedMomentCost_left {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ)
    {l u : ℝ} (hl : 0 < arrivalVar C y + (l - y ⬝ᵥ μ.ofLp) ^ 2) :
    HasDerivAt (fun l' ↦ fixedMomentCost w μ C y l' u)
      (-w.aW + (w.aL / 2) * (1 + (l - y ⬝ᵥ μ.ofLp) /
        √(arrivalVar C y + (l - y ⬝ᵥ μ.ofLp) ^ 2))) l := by
  have hlin : HasDerivAt (fun l' ↦ w.aW * (u - l')) (-w.aW) l := by
    have h1 : HasDerivAt (fun l' : ℝ ↦ u - l') (-1) l := (hasDerivAt_id l).const_sub u
    exact (h1.const_mul w.aW).congr_deriv (by ring)
  have hshift : HasDerivAt (fun l' ↦ l' - y ⬝ᵥ μ.ofLp) 1 l :=
    (hasDerivAt_id l).sub_const (y ⬝ᵥ μ.ofLp)
  have hcomp : HasDerivAt
      ((fun x ↦ scarfBound x (arrivalVar C y)) ∘ fun l' ↦ l' - y ⬝ᵥ μ.ofLp)
      ((1 / 2 : ℝ) * (1 + (l - y ⬝ᵥ μ.ofLp) /
        √(arrivalVar C y + (l - y ⬝ᵥ μ.ofLp) ^ 2)) * 1) l :=
    (hasDerivAt_scarfBound hl).comp l hshift
  have hscarf : HasDerivAt (fun l' ↦ w.aL * scarfBound (l' - y ⬝ᵥ μ.ofLp) (arrivalVar C y))
      ((w.aL / 2) * (1 + (l - y ⬝ᵥ μ.ofLp) /
        √(arrivalVar C y + (l - y ⬝ᵥ μ.ofLp) ^ 2))) l :=
    (hcomp.const_mul w.aL).congr_deriv (by ring)
  exact ((hlin.add hscarf).add_const
    (w.aU * scarfBound (y ⬝ᵥ μ.ofLp - u) (arrivalVar C y))).congr_deriv (by ring)

/-- Partial derivative of `fixedMomentCost` with respect to `u`. -/
theorem hasDerivAt_fixedMomentCost_right {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ)
    {l u : ℝ} (hu : 0 < arrivalVar C y + (y ⬝ᵥ μ.ofLp - u) ^ 2) :
    HasDerivAt (fun u' ↦ fixedMomentCost w μ C y l u')
      (w.aW - (w.aU / 2) * (1 + (y ⬝ᵥ μ.ofLp - u) /
        √(arrivalVar C y + (y ⬝ᵥ μ.ofLp - u) ^ 2))) u := by
  have hlin : HasDerivAt (fun u' ↦ w.aW * (u' - l)) w.aW u := by
    have h1 : HasDerivAt (fun u' : ℝ ↦ u' - l) 1 u := (hasDerivAt_id u).sub_const l
    exact (h1.const_mul w.aW).congr_deriv (by ring)
  have hshift : HasDerivAt (fun u' ↦ y ⬝ᵥ μ.ofLp - u') (-1) u :=
    (hasDerivAt_id u).const_sub (y ⬝ᵥ μ.ofLp)
  have hcomp : HasDerivAt
      ((fun x ↦ scarfBound x (arrivalVar C y)) ∘ fun u' ↦ y ⬝ᵥ μ.ofLp - u')
      ((1 / 2 : ℝ) * (1 + (y ⬝ᵥ μ.ofLp - u) /
        √(arrivalVar C y + (y ⬝ᵥ μ.ofLp - u) ^ 2)) * (-1)) u :=
    (hasDerivAt_scarfBound hu).comp u hshift
  have hscarf : HasDerivAt (fun u' ↦ w.aU * scarfBound (y ⬝ᵥ μ.ofLp - u') (arrivalVar C y))
      (-(w.aU / 2) * (1 + (y ⬝ᵥ μ.ofLp - u) /
        √(arrivalVar C y + (y ⬝ᵥ μ.ofLp - u) ^ 2))) u :=
    (hcomp.const_mul w.aU).congr_deriv (by ring)
  exact ((hlin.add_const
    (w.aL * scarfBound (l - y ⬝ᵥ μ.ofLp) (arrivalVar C y))).add hscarf).congr_deriv (by ring)

/-- Closed-form wing coefficient `(a_P - 2 a_w) / (2 √(a_w (a_P - a_w)))` for `a_w < a_P`. -/
@[expose] noncomputable def droWingCoeff (aW aP : ℝ) : ℝ :=
  (aP - 2 * aW) / (2 * √(aW * (aP - aW)))

/-- Definitional unfolding of `droWingCoeff`. -/
lemma droWingCoeff_def (aW aP : ℝ) :
    droWingCoeff aW aP = (aP - 2 * aW) / (2 * √(aW * (aP - aW))) := rfl

/-- Equivalent denominator `√(a_P² - (a_P - 2 a_w)²)` for `droWingCoeff`. -/
theorem droWingCoeff_eq_div_sqrt_sq_sub (aW aP : ℝ) :
    droWingCoeff aW aP = (aP - 2 * aW) / √(aP ^ 2 - (aP - 2 * aW) ^ 2) := by
  have hid : aP ^ 2 - (aP - 2 * aW) ^ 2 = 2 ^ 2 * (aW * (aP - aW)) := by ring
  rw [droWingCoeff_def, hid, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num)]

/-- Specialization of `droWingCoeff` to `a_P = 1`, matching `eq:lbar_robust` and
`eq:ubar_robust`. -/
theorem droWingCoeff_one (aW : ℝ) :
    droWingCoeff aW 1 = (1 - 2 * aW) / √(1 - (1 - 2 * aW) ^ 2) := by
  simpa using droWingCoeff_eq_div_sqrt_sq_sub aW 1

/-- Closed-form DRO optimal lower window bound `l̄` (repaired Proposition 4). -/
@[expose] noncomputable def droOptLower {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ μ.ofLp - droWingCoeff w.aW w.aL * √(arrivalVar C y)

/-- Definitional unfolding of `droOptLower`. -/
lemma droOptLower_def {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptLower w μ C y = y ⬝ᵥ μ.ofLp - droWingCoeff w.aW w.aL * √(arrivalVar C y) := rfl

/-- Closed-form DRO optimal upper window bound `ū` (repaired Proposition 4). -/
@[expose] noncomputable def droOptUpper {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ μ.ofLp + droWingCoeff w.aW w.aU * √(arrivalVar C y)

/-- Definitional unfolding of `droOptUpper`. -/
lemma droOptUpper_def {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptUpper w μ C y = y ⬝ᵥ μ.ofLp + droWingCoeff w.aW w.aU * √(arrivalVar C y) := rfl

/-- Specialization of `droOptLower` to `w.aL = 1`, matching `eq:lbar_robust`. -/
theorem droOptLower_eq_of_aL_one {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hL : w.aL = 1)
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptLower w μ C y = y ⬝ᵥ μ.ofLp -
      ((w.aL - 2 * w.aW) / √(1 - (w.aL - 2 * w.aW) ^ 2)) * √(arrivalVar C y) := by
  rw [droOptLower_def, hL, droWingCoeff_one]

/-- Specialization of `droOptUpper` to `w.aU = 1`, matching `eq:ubar_robust`. -/
theorem droOptUpper_eq_of_aU_one {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hU : w.aU = 1)
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptUpper w μ C y = y ⬝ᵥ μ.ofLp +
      ((w.aU - 2 * w.aW) / √(1 - (w.aU - 2 * w.aW) ^ 2)) * √(arrivalVar C y) := by
  rw [droOptUpper_def, hU, droWingCoeff_one]

/-- `w.ratioSum ≤ 1` implies `w.aW < w.aL`. -/
theorem ratioSum_le_one_imp_lt_left {w : TimeWindowWeights} (h : w.ratioSum ≤ 1) :
    w.aW < w.aL := by
  have := div_pos w.aW_pos w.aU_pos; rw [TimeWindowWeights.ratioSum_def] at h
  exact (div_lt_one w.aL_pos).mp (by linarith)

/-- `w.ratioSum ≤ 1` implies `w.aW < w.aU`. -/
theorem ratioSum_le_one_imp_lt_right {w : TimeWindowWeights} (h : w.ratioSum ≤ 1) :
    w.aW < w.aU := by
  have := div_pos w.aW_pos w.aL_pos; rw [TimeWindowWeights.ratioSum_def] at h
  exact (div_lt_one w.aU_pos).mp (by linarith)

private lemma droWingCoeff_rescale {aW aP : ℝ} (haP : 0 < aP) :
    droWingCoeff aW aP = droWingCoeff (aW / aP) 1 := by
  have hsqrt : √(aW * (aP - aW)) = aP * √((aW / aP) * (1 - aW / aP)) := by
    have hid : aW * (aP - aW) = aP ^ 2 * ((aW / aP) * (1 - aW / aP)) := by field_simp [haP.ne']
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haP.le]
  rw [droWingCoeff_def, droWingCoeff_def, hsqrt]; field_simp [haP.ne']

private lemma wing_ratio_cross_nonneg {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hsum : r₁ + r₂ ≤ 1)
    (h1le : 0 ≤ 1 - 2 * r₁) :
    0 ≤ (1 - 2 * r₁) * √(r₂ * (1 - r₂)) + (1 - 2 * r₂) * √(r₁ * (1 - r₁)) := by
  by_cases h2le : 0 ≤ 1 - 2 * r₂
  · positivity
  · push Not at h2le
    have hsq : ((2 * r₂ - 1) * √(r₁ * (1 - r₁))) ^ 2 ≤ ((1 - 2 * r₁) * √(r₂ * (1 - r₂))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos h1 (by linarith)).le,
        Real.sq_sqrt (mul_pos h2 (by linarith)).le]
      have hfac : (1 - 2 * r₁) ^ 2 * (r₂ * (1 - r₂)) -
          (2 * r₂ - 1) ^ 2 * (r₁ * (1 - r₁)) = (r₂ - r₁) * (1 - r₁ - r₂) := by ring
      nlinarith [mul_nonneg (by linarith : 0 ≤ r₂ - r₁) (by linarith : 0 ≤ 1 - r₁ - r₂)]
    linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]

/-- Nonnegativity of `droWingCoeff aW aL + droWingCoeff aW aU` whenever `aW / aL + aW / aU ≤ 1`. -/
theorem droWingCoeff_add_nonneg {aW aL aU : ℝ} (hW : 0 < aW) (hL : aW < aL) (hU : aW < aU)
    (hsum : aW / aL + aW / aU ≤ 1) :
    0 ≤ droWingCoeff aW aL + droWingCoeff aW aU := by
  rw [droWingCoeff_rescale (hW.trans hL), droWingCoeff_rescale (hW.trans hU)]
  set r₁ := aW / aL; set r₂ := aW / aU
  have hr1 : 0 < r₁ := div_pos hW (hW.trans hL)
  have hr2 : 0 < r₂ := div_pos hW (hW.trans hU)
  have hs1 : 0 < √(r₁ * (1 - r₁)) := Real.sqrt_pos.mpr (mul_pos hr1 (by linarith))
  have hs2 : 0 < √(r₂ * (1 - r₂)) := Real.sqrt_pos.mpr (mul_pos hr2 (by linarith))
  rw [droWingCoeff_def, droWingCoeff_def, div_add_div _ _ (by positivity) (by positivity)]
  refine div_nonneg ?_ (by positivity)
  have hnum : (1 - 2 * r₁) * (2 * √(r₂ * (1 - r₂))) + (2 * √(r₁ * (1 - r₁))) * (1 - 2 * r₂) =
      2 * ((1 - 2 * r₁) * √(r₂ * (1 - r₂)) + (1 - 2 * r₂) * √(r₁ * (1 - r₁))) := by ring
  rw [hnum]
  by_cases h1le : 0 ≤ 1 - 2 * r₁
  · exact mul_nonneg (by norm_num) (wing_ratio_cross_nonneg hr1 hr2 hsum h1le)
  · have h2le : 0 ≤ 1 - 2 * r₂ := by linarith
    have hc := wing_ratio_cross_nonneg hr2 hr1 (by linarith) h2le
    linarith

/-- Ordering `droOptLower ≤ droOptUpper` whenever `w.ratioSum ≤ 1`. -/
theorem droOptLower_le_droOptUpper {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hsum : w.ratioSum ≤ 1)
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptLower w μ C y ≤ droOptUpper w μ C y := by
  have hsum_coeff := droWingCoeff_add_nonneg w.aW_pos (ratioSum_le_one_imp_lt_left hsum)
    (ratioSum_le_one_imp_lt_right hsum) hsum
  have hsub : droOptUpper w μ C y - droOptLower w μ C y =
      (droWingCoeff w.aW w.aL + droWingCoeff w.aW w.aU) * √(arrivalVar C y) := by
    simp only [droOptUpper_def, droOptLower_def]; ring
  exact sub_nonneg.mp (hsub ▸ mul_nonneg hsum_coeff (Real.sqrt_nonneg _))

private lemma dro_one_side_min {aW aP s d : ℝ} (hW : 0 < aW) (hP : aW < aP) :
    √(aW * (aP - aW)) * s ≤ (aP - 2 * aW) / 2 * d + aP / 2 * √(s ^ 2 + d ^ 2) := by
  let p := √(aW * (aP - aW)); let q := (aP - 2 * aW) / 2
  have hp2 : p ^ 2 = aW * (aP - aW) := Real.sq_sqrt (mul_nonneg hW.le (sub_nonneg.mpr hP.le))
  have hid : p ^ 2 + q ^ 2 = (aP / 2) ^ 2 := by rw [hp2]; dsimp [q]; ring
  have hcs : (p * s - q * d) ^ 2 ≤ (aP / 2 * √(s ^ 2 + d ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hid]; linarith [sq_nonneg (p * d + q * s)]
  have hle := (abs_le_of_sq_le_sq' hcs (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).2
  dsimp [p, q] at hle; linarith

private lemma dro_one_side_val {aW aP s : ℝ} (hW : 0 < aW) (hP : aW < aP) (hs : 0 ≤ s) :
    (aP - 2 * aW) / 2 * (-droWingCoeff aW aP * s) +
      aP / 2 * √(s ^ 2 + (-droWingCoeff aW aP * s) ^ 2) = √(aW * (aP - aW)) * s := by
  let u := √(aW * (aP - aW))
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hW (sub_pos.mpr hP))
  have hu2 : u ^ 2 = aW * (aP - aW) := Real.sq_sqrt (mul_nonneg hW.le (sub_nonneg.mpr hP.le))
  have hinside : s ^ 2 + (-droWingCoeff aW aP * s) ^ 2 = (aP / (2 * u) * s) ^ 2 := by
    rw [droWingCoeff_def]; field_simp [hu.ne']; rw [hu2]; ring
  have haP0 : 0 ≤ aP / (2 * u) * s := mul_nonneg (div_nonneg (by linarith) (by positivity)) hs
  rw [hinside, Real.sqrt_sq haP0, droWingCoeff_def]
  change (aP - 2 * aW) / 2 * (-((aP - 2 * aW) / (2 * u)) * s) + aP / 2 * (aP / (2 * u) * s) = u * s
  field_simp [hu.ne']; rw [hu2]; ring

/-- Exact value of `fixedMomentCost` at `(droOptLower, droOptUpper)`. -/
theorem fixedMomentCost_droOpt_eq {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hL : w.aW < w.aL) (hU : w.aW < w.aU)
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ) :
    fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) =
      (√(w.aW * (w.aL - w.aW)) + √(w.aW * (w.aU - w.aW))) * √(arrivalVar C y) := by
  have hs : 0 ≤ √(arrivalVar C y) := Real.sqrt_nonneg _
  have hs_sq : √(arrivalVar C y) ^ 2 = arrivalVar C y := Real.sq_sqrt (arrivalVar_nonneg hC y)
  have hsplit : fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) =
      ((w.aL - 2 * w.aW) / 2 * (-droWingCoeff w.aW w.aL * √(arrivalVar C y)) +
        w.aL / 2 * √(√(arrivalVar C y) ^ 2 +
          (-droWingCoeff w.aW w.aL * √(arrivalVar C y)) ^ 2)) +
      ((w.aU - 2 * w.aW) / 2 * (-droWingCoeff w.aW w.aU * √(arrivalVar C y)) +
        w.aU / 2 * √(√(arrivalVar C y) ^ 2 +
          (-droWingCoeff w.aW w.aU * √(arrivalVar C y)) ^ 2)) := by
    simp only [fixedMomentCost_def, droOptLower_def, droOptUpper_def, scarfBound_def, hs_sq]
    ring_nf
  rw [hsplit, dro_one_side_val w.aW_pos hL hs, dro_one_side_val w.aW_pos hU hs]; ring

/-- Global optimality of `(droOptLower, droOptUpper)` over all `(l, u) : ℝ × ℝ` (Repaired
Proposition 4). -/
theorem isMin_fixedMomentCost_droOpt {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hL : w.aW < w.aL) (hU : w.aW < w.aU)
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ) (l u : ℝ) :
    fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) ≤
      fixedMomentCost w μ C y l u := by
  rw [fixedMomentCost_droOpt_eq hL hU μ hC y]
  have hs_sq : √(arrivalVar C y) ^ 2 = arrivalVar C y := Real.sq_sqrt (arrivalVar_nonneg hC y)
  have hsplit : fixedMomentCost w μ C y l u =
      ((w.aL - 2 * w.aW) / 2 * (l - y ⬝ᵥ μ.ofLp) +
        w.aL / 2 * √(√(arrivalVar C y) ^ 2 + (l - y ⬝ᵥ μ.ofLp) ^ 2)) +
      ((w.aU - 2 * w.aW) / 2 * (y ⬝ᵥ μ.ofLp - u) +
        w.aU / 2 * √(√(arrivalVar C y) ^ 2 + (y ⬝ᵥ μ.ofLp - u) ^ 2)) := by
    simp only [fixedMomentCost_def, scarfBound_def, hs_sq]; ring_nf
  rw [hsplit, add_mul]
  exact add_le_add (dro_one_side_min w.aW_pos hL) (dro_one_side_min w.aW_pos hU)

/-- Feasibility and optimality of `(droOptLower, droOptUpper)` for `SP^k` whenever
`w.ratioSum ≤ 1` and `0 ≤ droOptLower`. -/
theorem isMin_fixedMomentCost_droOpt_feasible {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hsum : w.ratioSum ≤ 1)
    (μ : EuclideanSpace ℝ A) {C : Matrix A A ℝ} (hC : C.PosSemidef) (y : A → ℝ)
    (hnonneg : 0 ≤ droOptLower w μ C y) :
    IsWindowFeasible (droOptLower w μ C y) (droOptUpper w μ C y) ∧
      ∀ l u, fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) ≤
        fixedMomentCost w μ C y l u :=
  ⟨⟨hnonneg, droOptLower_le_droOptUpper hsum μ C y⟩,
    fun l u ↦ isMin_fixedMomentCost_droOpt (ratioSum_le_one_imp_lt_left hsum)
      (ratioSum_le_one_imp_lt_right hsum) μ hC y l u⟩

/-- Symmetry of the optimal DRO time window when `a_ℓ = a_u`. -/
theorem droOpt_symm {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (heq : w.aL = w.aU)
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptUpper w μ C y - y ⬝ᵥ μ.ofLp = y ⬝ᵥ μ.ofLp - droOptLower w μ C y := by
  simp [droOptUpper_def, droOptLower_def, heq]

/-- Strict monotonicity (decreasing) of `droWingCoeff aW aP` with respect to `aW ∈ (0, aP)`. -/
theorem droWingCoeff_strictAnti_left {aW₁ aW₂ aP : ℝ}
    (h1 : 0 < aW₁) (h12 : aW₁ < aW₂) (h2 : aW₂ < aP) :
    droWingCoeff aW₂ aP < droWingCoeff aW₁ aP := by
  have haP : 0 < aP := h1.trans (h12.trans h2)
  let d₁ := aP - 2 * aW₁; let d₂ := aP - 2 * aW₂
  let u₁ := √(aW₁ * (aP - aW₁)); let u₂ := √(aW₂ * (aP - aW₂))
  have hu₁ : 0 < u₁ := Real.sqrt_pos.mpr (mul_pos h1 (by linarith))
  have hu₂ : 0 < u₂ := Real.sqrt_pos.mpr (mul_pos (h1.trans h12) (by linarith))
  have hu₁2 : u₁ ^ 2 = aW₁ * (aP - aW₁) := Real.sq_sqrt (mul_pos h1 (by linarith)).le
  have hu₂2 : u₂ ^ 2 = aW₂ * (aP - aW₂) := Real.sq_sqrt (mul_pos (h1.trans h12) (by linarith)).le
  have hcross : d₂ * u₁ < d₁ * u₂ := by
    have hd : d₂ < d₁ := by dsimp [d₁, d₂]; linarith
    have hid : (d₁ * u₂ - d₂ * u₁) * (d₁ * u₂ + d₂ * u₁) = aP ^ 2 * (d₁ ^ 2 - d₂ ^ 2) / 4 := by
      calc (d₁ * u₂ - d₂ * u₁) * (d₁ * u₂ + d₂ * u₁) = d₁ ^ 2 * u₂ ^ 2 - d₂ ^ 2 * u₁ ^ 2 := by ring
        _ = aP ^ 2 * (d₁ ^ 2 - d₂ ^ 2) / 4 := by rw [hu₁2, hu₂2]; dsimp [d₁, d₂]; ring
    rcases le_total d₂ 0 with hd₂_le | hd₂_ge
    · rcases le_total 0 d₁ with hd₁_ge | hd₁_le
      · rcases lt_or_eq_of_le (mul_nonpos_of_nonpos_of_nonneg hd₂_le hu₁.le) with hlt | heq
        · exact hlt.trans_le (mul_nonneg hd₁_ge hu₂.le)
        · have hd₂0 : d₂ = 0 := (mul_eq_zero.mp heq).resolve_right hu₁.ne'
          exact heq.trans_lt (mul_pos (hd₂0 ▸ hd) hu₂)
      · have hmul : (d₁ * u₂ - d₂ * u₁) * (d₁ * u₂ + d₂ * u₁) < 0 := by
          rw [hid]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos haP)
            (by nlinarith)) (by norm_num)
        have hneg : d₁ * u₂ + d₂ * u₁ < 0 := add_lt_of_le_of_neg
          (mul_nonpos_of_nonpos_of_nonneg hd₁_le hu₂.le) (mul_neg_of_neg_of_pos (by linarith) hu₁)
        linarith [pos_of_mul_neg_left hmul hneg.le]
    · have hmul : 0 < (d₁ * u₂ - d₂ * u₁) * (d₁ * u₂ + d₂ * u₁) := by
        rw [hid]; exact div_pos (mul_pos (sq_pos_of_pos haP) (by nlinarith)) (by norm_num)
      have hpos : 0 < d₁ * u₂ + d₂ * u₁ :=
        add_pos_of_pos_of_nonneg (mul_pos (by linarith) hu₂) (mul_nonneg hd₂_ge hu₁.le)
      linarith [pos_of_mul_pos_left hmul hpos.le]
  rw [droWingCoeff_def, droWingCoeff_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  change d₂ * (2 * u₁) < d₁ * (2 * u₂); linarith

/-- Increasing `a_w` shrinks both wings around `yᵀ μ`. -/
theorem droOpt_mono_aW {A : Type*} [Fintype A]
    {w₁ w₂ : TimeWindowWeights} (haW : w₁.aW < w₂.aW)
    (haL : w₁.aL = w₂.aL) (haU : w₁.aU = w₂.aU)
    (hL₂ : w₂.aW < w₂.aL) (hU₂ : w₂.aW < w₂.aU)
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    droOptLower w₁ μ C y ≤ droOptLower w₂ μ C y ∧
      droOptUpper w₂ μ C y ≤ droOptUpper w₁ μ C y := by
  have h1 : droWingCoeff w₂.aW w₂.aL < droWingCoeff w₁.aW w₁.aL := by
    rw [haL]; exact droWingCoeff_strictAnti_left w₁.aW_pos haW hL₂
  have h2 : droWingCoeff w₂.aW w₂.aU < droWingCoeff w₁.aW w₁.aU := by
    rw [haU]; exact droWingCoeff_strictAnti_left w₁.aW_pos haW hU₂
  have hs : 0 ≤ √(arrivalVar C y) := Real.sqrt_nonneg _
  exact ⟨by dsimp [droOptLower]; nlinarith, by dsimp [droOptUpper]; nlinarith⟩

/-- Strict monotonicity (increasing) of `droWingCoeff aW aP` with respect to `aP ∈ (aW, ∞)`. -/
theorem droWingCoeff_strictMono_right {aW aL aU : ℝ}
    (hW : 0 < aW) (hL : aW < aL) (hLU : aL < aU) :
    droWingCoeff aW aL < droWingCoeff aW aU := by
  have hL0 : 0 < aL := hW.trans hL
  have hU0 : 0 < aU := hL0.trans hLU
  rw [droWingCoeff_rescale hL0, droWingCoeff_rescale hU0]
  exact droWingCoeff_strictAnti_left (div_pos hW hU0) (div_lt_div_of_pos_left hW hL0 hLU)
    ((div_lt_one hL0).mpr hL)

/-- Wing asymmetry: `a_ℓ < a_u` produces a strictly longer right wing than left wing when
`0 < arrivalVar C y`. -/
theorem droOpt_asym_lt {A : Type*} [Fintype A]
    {w : TimeWindowWeights} (hL : w.aW < w.aL) (hLU : w.aL < w.aU)
    (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) (hy : 0 < arrivalVar C y) :
    y ⬝ᵥ μ.ofLp - droOptLower w μ C y < droOptUpper w μ C y - y ⬝ᵥ μ.ofLp := by
  simp only [droOptLower_def, droOptUpper_def, sub_sub_cancel, add_sub_cancel_left]
  exact mul_lt_mul_of_pos_right (droWingCoeff_strictMono_right w.aW_pos hL hLU)
    (Real.sqrt_pos.mpr hy)

end FixedMomentCost

/-! ### Section 5: Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete `2 × 2` correlated positive-definite covariance matrix `!![2, 1; 1, 2]`. -/
@[expose] def witnessCov : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- Positive definiteness of `witnessCov`. -/
theorem witnessCov_posDef : witnessCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hq : star z ⬝ᵥ (witnessCov *ᵥ z) = z 0 ^ 2 + z 1 ^ 2 + (z 0 + z 1) ^ 2 := by
      simp [witnessCov, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hnz : 0 < z 0 ^ 2 + z 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      exact hz (funext fun i ↦ by fin_cases i <;> assumption)
    linarith [sq_nonneg (z 0 + z 1)]

/-- Concrete asymmetric window weights `(a_w, a_ℓ, a_u) = (1/4, 1/2, 1)`. -/
@[expose] noncomputable def droWitnessWeights : TimeWindowWeights where
  aW := 1 / 4
  aL := 1 / 2
  aU := 1
  aW_pos := by norm_num
  aL_pos := by norm_num
  aU_pos := by norm_num
  aW_le_one := by norm_num
  aL_le_one := by norm_num
  aU_le_one := by norm_num

/-- Earliness-width weight `aW` of `droWitnessWeights`. -/
@[simp] theorem droWitnessWeights_aW : droWitnessWeights.aW = 1 / 4 := rfl

/-- Earliness weight `aL` of `droWitnessWeights`. -/
@[simp] theorem droWitnessWeights_aL : droWitnessWeights.aL = 1 / 2 := rfl

/-- Tardiness weight `aU` of `droWitnessWeights`. -/
@[simp] theorem droWitnessWeights_aU : droWitnessWeights.aU = 1 := rfl

/-- Non-vacuity witness on `Fin 2` with strictly positive-definite covariance `witnessCov`,
mean `(10, 10)`, route `y = (1, 1)`, and asymmetric weights `droWitnessWeights`. -/
theorem dro_witness_fin2 :
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
    let y : Fin 2 → ℝ := ![1, 1]
    (FixedMomentFamily μ witnessCov).Nonempty ∧
      FixedMomentFamily μ witnessCov ⊆ MomentAmbiguitySet μ witnessCov 1 1 ∧
      arrivalVar witnessCov y = 6 ∧
      (∃ P ∈ FixedMomentFamily μ witnessCov,
        ∫ t, earliness (arrivalTime y t) 20 ∂P = scarfBound 0 6) ∧
      IsWindowFeasible (droOptLower droWitnessWeights μ witnessCov y)
        (droOptUpper droWitnessWeights μ witnessCov y) ∧
      droOptLower droWitnessWeights μ witnessCov y <
        droOptUpper droWitnessWeights μ witnessCov y ∧
      droOptLower droWitnessWeights μ witnessCov y = 20 ∧
      (∀ l u, fixedMomentCost droWitnessWeights μ witnessCov y
          (droOptLower droWitnessWeights μ witnessCov y)
          (droOptUpper droWitnessWeights μ witnessCov y) ≤
        fixedMomentCost droWitnessWeights μ witnessCov y l u) := by
  intro μ y
  have hPSD := witnessCov_posDef.posSemidef
  have hsum : droWitnessWeights.ratioSum ≤ 1 := by
    simp [TimeWindowWeights.ratioSum_def, droWitnessWeights]; norm_num
  have hm : y ⬝ᵥ μ.ofLp = 20 := by simp [y, μ, dotProduct, Fin.sum_univ_two]; norm_num
  have hvar : arrivalVar witnessCov y = 6 := by
    simp [arrivalVar_def, witnessCov, y, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hlow : droOptLower droWitnessWeights μ witnessCov y = 20 := by
    have hc : droWingCoeff droWitnessWeights.aW droWitnessWeights.aL = 0 := by
      simp [droWingCoeff_def, droWitnessWeights]; norm_num
    rw [droOptLower_def, hm, hc, zero_mul, sub_zero]
  have hfeas := isMin_fixedMomentCost_droOpt_feasible hsum μ hPSD y (by linarith)
  have hlt : droOptLower droWitnessWeights μ witnessCov y <
      droOptUpper droWitnessWeights μ witnessCov y := by
    have hasym := droOpt_asym_lt (w := droWitnessWeights)
      (by norm_num [droWitnessWeights]) (by norm_num [droWitnessWeights])
      μ witnessCov y (by linarith)
    linarith
  have hscarf : ∃ P ∈ FixedMomentFamily μ witnessCov,
      ∫ t, earliness (arrivalTime y t) 20 ∂P = scarfBound 0 6 := by
    simpa [hm, hvar] using exists_mem_fixedMomentFamily_earliness_eq μ hPSD y 20
  exact ⟨nonempty_fixedMomentFamily_of_posSemidef μ hPSD,
    fixedMomentFamily_subset_momentAmbiguitySet (by simp) (by simp),
    hvar, hscarf, hfeas.1, hlt, hlow, hfeas.2⟩

end Witnesses

end Papers.arxiv_2508_01032
