module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import TauCeti.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bandlimited 2D Sine Basis, Sensor Evaluation Ring, and Gaussian Scattering Potentials

Helper submodule for `Papers.arxiv_2503_17535.InverseScattering` defining the bandlimited 2D
sine basis `B_γ` on `[-1, 1]^2`, exact mode counts for `γ = 5` and `γ = 25`, Green's theorem for
bandlimited sine series on `[-1, 1]^2`, the 100-point sensor ring of radius `5`, and the single-
and multi-Gaussian scattering potentials.

## Main declarations

- `Papers.arxiv_2503_17535.sineModeSet`, `Papers.arxiv_2503_17535.sineBasisFn`,
  `Papers.arxiv_2503_17535.discreteSineTransform`,
  `Papers.arxiv_2503_17535.card_sineModeSet_five`,
  `Papers.arxiv_2503_17535.card_sineModeSet_twentyFive`,
  `Papers.arxiv_2503_17535.integral_jacobian_discreteSineTransform_unitSquare`: bandlimited
  2D sine basis on `[-1, 1]^2`, boundary vanishing, cardinalities (`15` and `465`), and Green's
  theorem on `[-1, 1]^2`.
- `Papers.arxiv_2503_17535.sensorRingPt`, `Papers.arxiv_2503_17535.norm_sensorRingPt`,
  `Papers.arxiv_2503_17535.injective_sensorRingPt`,
  `Papers.arxiv_2503_17535.singleGaussianPotential`,
  `Papers.arxiv_2503_17535.multiGaussianPotential`: 100-point sensor ring and Gaussian bump
  scattering potentials.

## Source correspondence

- `experiments_2D.tex` (§5.2–5.3): `singleGaussianPotential`,
  `multiGaussianPotential`, `sineModeSet`, `sineBasisFn`, `discreteSineTransform`,
  `card_sineModeSet_five`.
- `appendix_inverse_scattering_details.tex` (Appendix D):
  `sensorRingPt`, `norm_sensorRingPt`, `injective_sensorRingPt`, `card_sineModeSet_twentyFive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Real

/-! ### Bandlimited 2D Sine Basis and Discrete Sine Transform -/

section SineBasis

/-- Index set of bandlimited 2D sine basis modes `(m₁, m₂)` with `1 ≤ m₁`, `1 ≤ m₂`, and
`m₁^2 + m₂^2 ≤ ⌊γ^2⌋₊`. -/
noncomputable def sineModeSet (γ : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊γ ^ 2⌋₊) ×ˢ (Finset.Icc 1 ⌊γ ^ 2⌋₊)).filter
    fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ ⌊γ ^ 2⌋₊

/-- Definitional unfolding of `sineModeSet`. -/
lemma sineModeSet_def (γ : ℝ) :
    sineModeSet γ = ((Finset.Icc 1 ⌊γ ^ 2⌋₊) ×ˢ (Finset.Icc 1 ⌊γ ^ 2⌋₊)).filter
      fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ ⌊γ ^ 2⌋₊ := rfl

/-- Membership characterization of `sineModeSet γ`. -/
@[simp, grind =] lemma mem_sineModeSet_iff (γ : ℝ) (p : ℕ × ℕ) :
    p ∈ sineModeSet γ ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ ⌊γ ^ 2⌋₊ := by
  simp only [sineModeSet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hsq⟩ ↦ ⟨h1, h2, hsq⟩,
    fun ⟨h1, h2, hsq⟩ ↦ ⟨⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩, hsq⟩⟩
  · calc p.1 ≤ p.1 * p.1 := Nat.le_mul_self p.1
      _ = p.1 ^ 2 := (sq p.1).symm
      _ ≤ p.1 ^ 2 + p.2 ^ 2 := Nat.le_add_right _ _
      _ ≤ ⌊γ ^ 2⌋₊ := hsq
  · calc p.2 ≤ p.2 * p.2 := Nat.le_mul_self p.2
      _ = p.2 ^ 2 := (sq p.2).symm
      _ ≤ p.1 ^ 2 + p.2 ^ 2 := Nat.le_add_left _ _
      _ ≤ ⌊γ ^ 2⌋₊ := hsq

/-- For `0 ≤ γ`, `(m₁, m₂) ∈ sineModeSet γ` iff `1 ≤ m₁`, `1 ≤ m₂`, and `√(m₁^2 + m₂^2) ≤ γ`. -/
lemma mem_sineModeSet_sqrt_iff {γ : ℝ} (hγ : 0 ≤ γ) (m₁ m₂ : ℕ) :
    (m₁, m₂) ∈ sineModeSet γ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ Real.sqrt ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ γ := by
  rw [mem_sineModeSet_iff]
  have hiff : m₁ ^ 2 + m₂ ^ 2 ≤ ⌊γ ^ 2⌋₊ ↔ Real.sqrt ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ γ := by
    rw [Nat.le_floor_iff (sq_nonneg γ), Real.sqrt_le_iff]
    exact ⟨fun h ↦ ⟨hγ, by exact_mod_cast h⟩, fun ⟨_, h⟩ ↦ by exact_mod_cast h⟩
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff

private def countRow (N m₁ : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => countRow N m₁ b + if m₁ ^ 2 + (b + 1) ^ 2 ≤ N then 1 else 0

private def countDisk (N B : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => countDisk N B a + countRow N (a + 1) B

private lemma Icc_one_succ_eq (b : ℕ) :
    Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma card_filter_Icc_row (N m₁ B : ℕ) :
    ((Finset.Icc 1 B).filter fun m₂ ↦ m₁ ^ 2 + m₂ ^ 2 ≤ N).card = countRow N m₁ B := by
  induction B with
  | zero => simp [countRow]
  | succ b ih =>
    rw [Icc_one_succ_eq b, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      simp [countRow, h]
    · rw [ih]
      simp [countRow, h]

private lemma insert_product_eq (a B : ℕ) :
    (insert (a + 1) (Finset.Icc 1 a)) ×ˢ Finset.Icc 1 B =
      ((Finset.Icc 1 B).image fun m₂ ↦ (a + 1, m₂)) ∪ (Finset.Icc 1 a ×ˢ Finset.Icc 1 B) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | hx, hy⟩
    · exact Or.inl ⟨y, hy, rfl, rfl⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨m, hm, rfl, rfl⟩ | ⟨hx, hy⟩)
    · exact ⟨Or.inl rfl, hm⟩
    · exact ⟨Or.inr hx, hy⟩

private lemma card_filter_Icc_prod (N B A : ℕ) :
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter
      fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ N).card = countDisk N B A := by
  induction A with
  | zero => simp [countDisk]
  | succ a ih =>
    rw [Icc_one_succ_eq a, insert_product_eq a B, Finset.filter_union,
      Finset.card_union_of_disjoint]
    · have hrow : (((Finset.Icc 1 B).image fun m₂ ↦ (a + 1, m₂)).filter
          fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ N).card = countRow N (a + 1) B := by
        rw [Finset.filter_image,
          Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
        exact card_filter_Icc_row N (a + 1) B
      rw [hrow, ih, add_comm]
      rfl
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ hx hy
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
        Prod.mk.injEq] at hx hy
      rcases hx with ⟨⟨_, _, rfl, rfl⟩, _⟩
      omega

private lemma filter_sq_eq_of_sq_ge {M N : ℕ} (hMN : N ≤ M ^ 2) :
    (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ N) =
      (((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ N) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hsq⟩ ↦ ⟨⟨⟨ha1, ?_⟩, ⟨hb1, ?_⟩⟩, hsq⟩,
    fun ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hsq⟩ ↦ ⟨⟨⟨ha1, ?_⟩, ⟨hb1, ?_⟩⟩, hsq⟩⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- For `γ = 5`, the bandlimited sine basis has cardinality `15`. -/
theorem card_sineModeSet_five : (sineModeSet 5).card = 15 := by
  rw [sineModeSet_def, show ⌊(5 : ℝ) ^ 2⌋₊ = 25 by norm_num,
    filter_sq_eq_of_sq_ge (M := 5) (by norm_num), card_filter_Icc_prod]
  decide

/-- For `γ = 25`, the bandlimited sine basis has cardinality `465`. -/
theorem card_sineModeSet_twentyFive : (sineModeSet 25).card = 465 := by
  rw [sineModeSet_def, show ⌊(25 : ℝ) ^ 2⌋₊ = 625 by norm_num,
    filter_sq_eq_of_sq_ge (M := 25) (by norm_num), card_filter_Icc_prod]
  decide

/-- Two-dimensional sine basis function
`b_{m₁, m₂}(x) = sin(m₁ (π / 2) (x₀ - 1)) * sin(m₂ (π / 2) (x₁ - 1))`. -/
noncomputable def sineBasisFn (m₁ m₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((m₁ : ℝ) * (π / 2) * (x 0 - 1)) * Real.sin ((m₂ : ℝ) * (π / 2) * (x 1 - 1))

/-- Definitional unfolding of `sineBasisFn`. -/
lemma sineBasisFn_def (m₁ m₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sineBasisFn m₁ m₂ x =
      Real.sin ((m₁ : ℝ) * (π / 2) * (x 0 - 1)) * Real.sin ((m₂ : ℝ) * (π / 2) * (x 1 - 1)) :=
  rfl

/-- Evaluation lemma for `sineBasisFn`. -/
@[simp, grind =] lemma sineBasisFn_apply (m₁ m₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sineBasisFn m₁ m₂ x =
      Real.sin ((m₁ : ℝ) * (π / 2) * (x 0 - 1)) * Real.sin ((m₂ : ℝ) * (π / 2) * (x 1 - 1)) :=
  rfl

/-- Every basis function `sineBasisFn m₁ m₂` vanishes on all four boundary sides
`x₀ = -1`, `x₀ = 1`, `x₁ = -1`, `x₁ = 1` of `[-1, 1]^2`. -/
theorem sineBasisFn_eq_zero_on_boundary (m₁ m₂ : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) : sineBasisFn m₁ m₂ x = 0 := by
  rw [sineBasisFn_def]
  rcases hx with h0 | h0 | h1 | h1
  · rw [h0, show (m₁ : ℝ) * (π / 2) * (-1 - 1) = -((m₁ : ℝ) * π) by ring,
      Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_mul]
  · rw [h0, sub_self, mul_zero, Real.sin_zero, zero_mul]
  · rw [h1, show (m₂ : ℝ) * (π / 2) * (-1 - 1) = -((m₂ : ℝ) * π) by ring,
      Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, mul_zero]
  · rw [h1, sub_self, mul_zero, Real.sin_zero, mul_zero]

/-- Pointwise bound `|sineBasisFn m₁ m₂ x| ≤ 1` on `ℝ^2`. -/
lemma abs_sineBasisFn_le_one (m₁ m₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    |sineBasisFn m₁ m₂ x| ≤ 1 := by
  rw [sineBasisFn_def, abs_mul]
  calc |Real.sin ((m₁ : ℝ) * (π / 2) * (x 0 - 1))| *
        |Real.sin ((m₂ : ℝ) * (π / 2) * (x 1 - 1))|
      ≤ 1 * |Real.sin ((m₂ : ℝ) * (π / 2) * (x 1 - 1))| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |Real.sin ((m₂ : ℝ) * (π / 2) * (x 1 - 1))| := one_mul _
    _ ≤ 1 := Real.abs_sin_le_one _

/-- Global `C^∞` smoothness of `sineBasisFn m₁ m₂`. -/
theorem contDiff_sineBasisFn (m₁ m₂ : ℕ) : ContDiff ℝ ∞ (sineBasisFn m₁ m₂) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
  exact (Real.contDiff_sin.comp (contDiff_const.mul (p0.contDiff.sub contDiff_const))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (p1.contDiff.sub contDiff_const)))

/-- Discrete sine transform `B_γ(θ)(x) = ∑_{(m₁, m₂) ∈ sineModeSet γ} θ_{m₁, m₂} b_{m₁, m₂}(x)`. -/
noncomputable def discreteSineTransform (γ : ℝ) (θ : sineModeSet γ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ p : sineModeSet γ, θ p * sineBasisFn p.1.1 p.1.2 x

/-- Definitional unfolding of `discreteSineTransform`. -/
lemma discreteSineTransform_def (γ : ℝ) (θ : sineModeSet γ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    discreteSineTransform γ θ x = ∑ p : sineModeSet γ, θ p * sineBasisFn p.1.1 p.1.2 x := rfl

/-- Evaluation lemma for `discreteSineTransform`. -/
@[simp, grind =] lemma discreteSineTransform_apply (γ : ℝ) (θ : sineModeSet γ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    discreteSineTransform γ θ x = ∑ p : sineModeSet γ, θ p * sineBasisFn p.1.1 p.1.2 x := rfl

/-- Every bandlimited sine series `discreteSineTransform γ θ` vanishes on all four sides of
`[-1, 1]^2`. -/
theorem discreteSineTransform_eq_zero_on_boundary (γ : ℝ) (θ : sineModeSet γ → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) :
    discreteSineTransform γ θ x = 0 := by
  rw [discreteSineTransform_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [sineBasisFn_eq_zero_on_boundary p.1.1 p.1.2 hx, mul_zero]

/-- Global `C^∞` smoothness of `discreteSineTransform γ θ`. -/
theorem contDiff_discreteSineTransform (γ : ℝ) (θ : sineModeSet γ → ℝ) :
    ContDiff ℝ ∞ (discreteSineTransform γ θ) := by
  rw [show discreteSineTransform γ θ =
      fun x ↦ ∑ p : sineModeSet γ, θ p * sineBasisFn p.1.1 p.1.2 x from
    funext (discreteSineTransform_def γ θ)]
  exact ContDiff.sum fun p _ ↦ contDiff_const.mul (contDiff_sineBasisFn p.1.1 p.1.2)

/-- Complex-valued bounded continuous function realization of a single sine mode `b_{m₁, m₂}`. -/
noncomputable def sineBasisBCF (m₁ m₂ : ℕ) : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ (sineBasisFn m₁ m₂ x : ℂ))
    (Complex.continuous_ofReal.comp (contDiff_sineBasisFn m₁ m₂).continuous)
    1
    (fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_sineBasisFn_le_one m₁ m₂ x)

/-- Definitional unfolding of `sineBasisBCF`. -/
lemma sineBasisBCF_def (m₁ m₂ : ℕ) :
    sineBasisBCF m₁ m₂ = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ (sineBasisFn m₁ m₂ x : ℂ))
      (Complex.continuous_ofReal.comp (contDiff_sineBasisFn m₁ m₂).continuous)
      1
      (fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_sineBasisFn_le_one m₁ m₂ x) := rfl

/-- Pointwise evaluation of `sineBasisBCF m₁ m₂`. -/
@[simp, grind =] lemma sineBasisBCF_apply (m₁ m₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sineBasisBCF m₁ m₂ x = (sineBasisFn m₁ m₂ x : ℂ) := rfl

/-- Continuous `ℝ`-linear map embedding `θ : sineModeSet γ → ℝ` into complex bounded continuous
functions `EuclideanSpace ℝ (Fin 2) →ᵇ ℂ` via `discreteSineTransform`. -/
noncomputable def discreteSineTransformBCF (γ : ℝ) :
    (sineModeSet γ → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
  ∑ p : sineModeSet γ,
    (ContinuousLinearMap.proj (R := ℝ) (ι := sineModeSet γ)
      (φ := fun _ ↦ ℝ) p).smulRight (sineBasisBCF p.1.1 p.1.2)

/-- Definitional unfolding of `discreteSineTransformBCF`. -/
lemma discreteSineTransformBCF_def (γ : ℝ) :
    discreteSineTransformBCF γ = ∑ p : sineModeSet γ,
      (ContinuousLinearMap.proj (R := ℝ) (ι := sineModeSet γ)
        (φ := fun _ ↦ ℝ) p).smulRight (sineBasisBCF p.1.1 p.1.2) := rfl

/-- Pointwise evaluation of `discreteSineTransformBCF γ θ x` as `(discreteSineTransform γ θ x : ℂ)`.
-/
@[simp, grind =] lemma discreteSineTransformBCF_apply (γ : ℝ) (θ : sineModeSet γ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    discreteSineTransformBCF γ θ x = (discreteSineTransform γ θ x : ℂ) := by
  rw [discreteSineTransformBCF_def, discreteSineTransform_def, Complex.ofReal_sum,
    sum_apply, FunLike.coe_sum (F := EuclideanSpace ℝ (Fin 2) →ᵇ ℂ), Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_apply, sineBasisBCF_apply, Complex.real_smul, Complex.ofReal_mul]

/-- Green's theorem on `[-1, 1]^2` (`Icc (-1, -1) (1, 1)`): for any bandlimited sine series
`f = discreteSineTransform γ θ` and any `C^2` function `g : ℝ × ℝ → ℂ`, the Jacobian pairing
`∂_x f ∂_y g - ∂_y f ∂_x g` integrates to `0` over `[-1, 1]^2`. -/
theorem integral_jacobian_discreteSineTransform_unitSquare (γ : ℝ) (θ : sineModeSet γ → ℝ)
    (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ 2 g) :
    ∫ z in Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1),
      (fderiv ℝ (fun p : ℝ × ℝ ↦
        (discreteSineTransform γ θ (Elasticity.planarRealVecMk p.1 p.2) : ℂ)) z (1, 0) *
        fderiv ℝ g z (0, 1) -
      fderiv ℝ (fun p : ℝ × ℝ ↦
        (discreteSineTransform γ θ (Elasticity.planarRealVecMk p.1 p.2) : ℂ)) z (0, 1) *
        fderiv ℝ g z (1, 0)) = 0 := by
  let f : ℝ × ℝ → ℂ := fun p ↦
    (discreteSineTransform γ θ (Elasticity.planarRealVecMk p.1 p.2) : ℂ)
  let B : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
      (ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let u : ℝ × ℝ → ℂ × ℂ := fun p ↦ (f p, g p)
  have hp_lin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) =
        fun p : ℝ × ℝ ↦ p.1 • Elasticity.planarBasis 0 + p.2 • Elasticity.planarBasis 1 by
      ext p i; fin_cases i <;> simp]
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hf_cd : ContDiff ℝ 2 f :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_discreteSineTransform γ θ)).comp hp_lin |>.of_le
      (by simp)
  have hu_cd : ∀ z ∈ Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1), ContDiffAt ℝ 2 u z := fun z _ ↦
    (hf_cd.contDiffAt).prodMk (hg.contDiffAt)
  have hgreen := ContinuousLinearMap.integral_bilinear_fderiv_sub_prod_Icc B
    (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1)) (by norm_num) hu_cd
  have hB_zero : ∀ p : ℝ × ℝ, p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1 →
      ∀ v : ℝ × ℝ, B (u p) (fderiv ℝ u p v) = 0 := by
    intro p hp v
    have hfp : f p = 0 := by
      dsimp only [f]
      rw [discreteSineTransform_eq_zero_on_boundary γ θ (by simpa using hp), Complex.ofReal_zero]
    have hup : u p = (0, g p) := by simp [u, hfp]
    rw [hup]
    simp [B]
  have hr : ∫ t in (-1 : ℝ)..1, B (u (1, t)) (fderiv ℝ u (1, t) (0, 1)) = 0 := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hB_zero (1, t) (Or.inr (Or.inl rfl)) (0, 1)]; simp
  have hl : ∫ t in (-1 : ℝ)..1, B (u (-1, t)) (fderiv ℝ u (-1, t) (0, 1)) = 0 := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hB_zero (-1, t) (Or.inl rfl) (0, 1)]; simp
  have ht : ∫ s in (-1 : ℝ)..1, B (u (s, 1)) (fderiv ℝ u (s, 1) (1, 0)) = 0 := by
    rw [intervalIntegral.integral_congr fun s _ ↦
      hB_zero (s, 1) (Or.inr (Or.inr (Or.inr rfl))) (1, 0)]; simp
  have hb : ∫ s in (-1 : ℝ)..1, B (u (s, -1)) (fderiv ℝ u (s, -1) (1, 0)) = 0 := by
    rw [intervalIntegral.integral_congr fun s _ ↦
      hB_zero (s, -1) (Or.inr (Or.inr (Or.inl rfl))) (1, 0)]; simp
  simp only [hr, hl, ht, hb, sub_zero] at hgreen
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_) hgreen
  have hu1 := (hf_cd.differentiable (by norm_num) z).hasFDerivAt.prodMk
    (hg.differentiable (by norm_num) z).hasFDerivAt
  rw [hu1.fderiv]
  rfl

end SineBasis

/-! ### Sensor Evaluation Ring and Gaussian Bump Scattering Potentials -/

section SensorsAndPotentials

/-- Equispaced sensor point `x^{(j)} = (5 sin(2π j / 100), 5 cos(2π j / 100))` on the circle of
radius `5` (`j : Fin 100`). -/
noncomputable def sensorRingPt (j : Fin 100) : EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk
    (5 * Real.sin (2 * π * (j : ℝ) / 100))
    (5 * Real.cos (2 * π * (j : ℝ) / 100))

/-- Definitional unfolding of `sensorRingPt`. -/
lemma sensorRingPt_def (j : Fin 100) :
    sensorRingPt j = Elasticity.planarRealVecMk
      (5 * Real.sin (2 * π * (j : ℝ) / 100))
      (5 * Real.cos (2 * π * (j : ℝ) / 100)) := rfl

/-- Zeroth coordinate of `sensorRingPt j`. -/
@[simp, grind =] lemma sensorRingPt_zero_apply (j : Fin 100) :
    sensorRingPt j 0 = 5 * Real.sin (2 * π * (j : ℝ) / 100) := rfl

/-- First coordinate of `sensorRingPt j`. -/
@[simp, grind =] lemma sensorRingPt_one_apply (j : Fin 100) :
    sensorRingPt j 1 = 5 * Real.cos (2 * π * (j : ℝ) / 100) := rfl

/-- Every sensor point `sensorRingPt j` lies on the circle of radius `5`. -/
theorem norm_sensorRingPt (j : Fin 100) : ‖sensorRingPt j‖ = 5 := by
  have hsq : ‖sensorRingPt j‖ ^ 2 = 5 ^ 2 := by
    rw [sensorRingPt_def, Elasticity.norm_sq_planarRealVecMk]
    calc (5 * Real.sin (2 * π * (j : ℝ) / 100)) ^ 2 +
          (5 * Real.cos (2 * π * (j : ℝ) / 100)) ^ 2
        = 5 ^ 2 * (Real.sin (2 * π * (j : ℝ) / 100) ^ 2 +
            Real.cos (2 * π * (j : ℝ) / 100) ^ 2) := by ring
      _ = 5 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [norm_nonneg (sensorRingPt j)]

/-- Every point of `[-1, 1]^2` lies in the closed disk of radius `√2`. -/
lemma mem_closedBall_sqrt_two_of_unitSquare {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0| ≤ 1) (hx1 : |x 1| ≤ 1) : ‖x‖ ≤ Real.sqrt 2 := by
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx0]
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
  have hsq : ‖x‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]

/-- Every sensor point `sensorRingPt j` satisfies `√2 < ‖sensorRingPt j‖` and lies strictly outside
`[-1, 1]^2`. -/
theorem sqrt_two_lt_norm_sensorRingPt (j : Fin 100) : Real.sqrt 2 < ‖sensorRingPt j‖ := by
  rw [norm_sensorRingPt]
  have hsq : Real.sqrt 2 ^ 2 < (5 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- No sensor point `sensorRingPt j` lies in the computational square `[-1, 1]^2`. -/
theorem sensorRingPt_notMem_unitSquare (j : Fin 100) :
    ¬ (|sensorRingPt j 0| ≤ 1 ∧ |sensorRingPt j 1| ≤ 1) := by
  rintro ⟨h0, h1⟩
  have hle := mem_closedBall_sqrt_two_of_unitSquare h0 h1
  have hlt := sqrt_two_lt_norm_sensorRingPt j
  linarith

/-- The 100 sensor locations `sensorRingPt j` (`j : Fin 100`) are pairwise distinct. -/
theorem injective_sensorRingPt : Function.Injective sensorRingPt := by
  intro j₁ j₂ hij
  have hsin : Real.sin (2 * π * (j₁ : ℝ) / 100) = Real.sin (2 * π * (j₂ : ℝ) / 100) := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
    simp only [sensorRingPt_zero_apply] at h0
    linarith
  have hcos : Real.cos (2 * π * (j₁ : ℝ) / 100) = Real.cos (2 * π * (j₂ : ℝ) / 100) := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hij
    simp only [sensorRingPt_one_apply] at h1
    linarith
  have hexp : Complex.exp ((2 * π * (j₁ : ℝ) / 100 : ℝ) * Complex.I) =
      Complex.exp ((2 * π * (j₂ : ℝ) / 100 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have him : 2 * π * (j₁ : ℝ) / 100 = 2 * π * (j₂ : ℝ) / 100 + (m : ℝ) * (2 * π) := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hm
  have hq : ((j₁ : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) + (m : ℝ) * 100 := by
    have h1 : (2 * π : ℝ) * ((j₁ : ℝ) / 100) =
        (2 * π : ℝ) * ((j₂ : ℝ) / 100 + (m : ℝ)) := by linarith
    have h2 := mul_left_cancel₀ Real.two_pi_pos.ne' h1
    linarith
  have hint : (j₁ : ℤ) = (j₂ : ℤ) + m * 100 := by exact_mod_cast hq
  have hm0 : m = 0 := by omega
  ext
  omega

/-- Single Gaussian bump scattering potential `q(x) = (3 / 2) exp(-160 ‖x‖^2)`. -/
noncomputable def singleGaussianPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2) * Real.exp (-160 * ‖x‖ ^ 2)

/-- Definitional unfolding of `singleGaussianPotential`. -/
lemma singleGaussianPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    singleGaussianPotential x = (3 / 2) * Real.exp (-160 * ‖x‖ ^ 2) := rfl

/-- Evaluation lemma for `singleGaussianPotential`. -/
@[simp, grind =] lemma singleGaussianPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    singleGaussianPotential x = (3 / 2) * Real.exp (-160 * ‖x‖ ^ 2) := rfl

/-- Strict positivity of `singleGaussianPotential`. -/
theorem singleGaussianPotential_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < singleGaussianPotential x := by
  rw [singleGaussianPotential_def]
  positivity

/-- Global `C^∞` smoothness of `singleGaussianPotential`. -/
theorem contDiff_singleGaussianPotential : ContDiff ℝ ∞ singleGaussianPotential := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hfn : singleGaussianPotential =
      fun x ↦ (3 / 2) * Real.exp (-160 * (x 0 ^ 2 + x 1 ^ 2)) :=
    funext fun x ↦ by rw [singleGaussianPotential_def, hnorm x]
  rw [hfn]
  exact contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((p0.contDiff.pow 2).add (p1.contDiff.pow 2))))

/-- Multi-Gaussian bump scattering potential `q(x) = ∑_{i=1}^{10} exp(-50 ‖x - z^{(i)}‖^2)`. -/
noncomputable def multiGaussianPotential (centers : Fin 10 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 10, Real.exp (-50 * ‖x - centers i‖ ^ 2)

/-- Definitional unfolding of `multiGaussianPotential`. -/
lemma multiGaussianPotential_def (centers : Fin 10 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    multiGaussianPotential centers x = ∑ i : Fin 10, Real.exp (-50 * ‖x - centers i‖ ^ 2) := rfl

/-- Evaluation lemma for `multiGaussianPotential`. -/
@[simp, grind =] lemma multiGaussianPotential_apply (centers : Fin 10 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    multiGaussianPotential centers x = ∑ i : Fin 10, Real.exp (-50 * ‖x - centers i‖ ^ 2) := rfl

/-- Strict positivity of `multiGaussianPotential`. -/
theorem multiGaussianPotential_pos (centers : Fin 10 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < multiGaussianPotential centers x := by
  rw [multiGaussianPotential_def]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Global `C^∞` smoothness of `multiGaussianPotential`. -/
theorem contDiff_multiGaussianPotential (centers : Fin 10 → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (multiGaussianPotential centers) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
  have hnorm (i : Fin 10) (x : EuclideanSpace ℝ (Fin 2)) :
      ‖x - centers i‖ ^ 2 = (x 0 - centers i 0) ^ 2 + (x 1 - centers i 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hfn : multiGaussianPotential centers =
      fun x ↦ ∑ i : Fin 10,
        Real.exp (-50 * ((x 0 - centers i 0) ^ 2 + (x 1 - centers i 1) ^ 2)) :=
    funext fun x ↦ by
      rw [multiGaussianPotential_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hnorm i x]
  rw [hfn]
  refine ContDiff.sum fun i _ ↦ Real.contDiff_exp.comp (contDiff_const.mul
    (((p0.contDiff.sub contDiff_const).pow 2).add ((p1.contDiff.sub contDiff_const).pow 2)))

end SensorsAndPotentials

end Papers.arxiv_2503_17535
