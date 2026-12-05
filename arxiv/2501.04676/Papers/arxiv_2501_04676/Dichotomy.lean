module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Discrete $\mu$-Dichotomies, Evolution Operators, and Growth Rates

Formalizes the foundational system, projector, growth-rate, and $\mu$-dichotomy definitions of
`arXiv:2501.04676v1` for nonautonomous linear difference equations $x(k + 1) = A(k) x(k)$ on
$\mathbb{Z}$ with $A \colon \mathbb{Z} \to \mathbb{R}^{d \times d}$:

- Solutions, fundamental operators, forward and two-sided evolution operators, invariant
  projectors, constant projector rank, and backward complementary evolution on $\ker P$.
- Discrete growth rates (`DiscreteGrowthRate`), the integer sign function `intSign`, and the
  canonical exponential, polynomial, quadratic-exponential, and cubic-exponential growth rates.
- Uniform ($\mu\mathrm{D}$), nonuniform ($\mathrm{N}\mu\mathrm{D}$), and slow nonuniform
  ($\mathrm{sN}\mu\mathrm{D}$) dichotomies, equivalence with multiplicative exponential parameters,
  strict inclusion of Chu–Liao–Siegmund–Xia–Zhu parameter cones, and scalar $1 \times 1$ matrix
  embeddings.

## Main declarations

- **Linear difference systems and invariant projectors**:
  - `Papers.arxiv_2501_04676.IsSolution`, `Papers.arxiv_2501_04676.IsFundamentalOperator`,
    `Papers.arxiv_2501_04676.fwdEvol`, `Papers.arxiv_2501_04676.evolOp`,
    `Papers.arxiv_2501_04676.IsInvariantProjector`,
    `Papers.arxiv_2501_04676.IsInvariantProjector.rank_eq`,
    `Papers.arxiv_2501_04676.bwdComplEvol`, `Papers.arxiv_2501_04676.scalarSystem`.
- **Growth rates and dichotomy notions**:
  - `Papers.arxiv_2501_04676.DiscreteGrowthRate`,
    `Papers.arxiv_2501_04676.expGrowthRate`, `Papers.arxiv_2501_04676.polyGrowthRate`,
    `Papers.arxiv_2501_04676.quadExpGrowthRate`, `Papers.arxiv_2501_04676.cubicExpGrowthRate`,
    `Papers.arxiv_2501_04676.intSign`.
  - `Papers.arxiv_2501_04676.HasDichotomyBounds`,
    `Papers.arxiv_2501_04676.AdmitsMuDWith`, `Papers.arxiv_2501_04676.AdmitsMuDProj`,
    `Papers.arxiv_2501_04676.AdmitsMuD`,
    `Papers.arxiv_2501_04676.AdmitsNMuDWith`, `Papers.arxiv_2501_04676.AdmitsNMuDProj`,
    `Papers.arxiv_2501_04676.AdmitsNMuD`,
    `Papers.arxiv_2501_04676.AdmitsSNMuDWith`, `Papers.arxiv_2501_04676.AdmitsSNMuDProj`,
    `Papers.arxiv_2501_04676.AdmitsSNMuD`,
    `Papers.arxiv_2501_04676.expGrowthRate_dichotomyBounds_iff_multiplicative`,
    `Papers.arxiv_2501_04676.chu_parameter_cone_ssubset`.

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Section 2 (`\label{700}`,
and `\label{730}`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for threshold and spectral-example
notes in downstream modules).
-/

public section

namespace Papers.arxiv_2501_04676

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### Linear difference systems and evolution operators -/

private lemma toEuclideanLin_mul_apply {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp]

private lemma toEuclideanLin_one_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma norm_toEuclideanLin_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) M) v

/-- A two-sided trajectory `x : ℤ → EuclideanSpace ℝ (Fin d)` solves the nonautonomous linear
difference system `x(k + 1) = A(k) x(k)` on `ℤ`. -/
def IsSolution {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℤ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℤ, x (k + 1) = Matrix.toEuclideanLin (A k) (x k)

@[simp, grind =]
lemma isSolution_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin d)} :
    IsSolution A x ↔ ∀ k : ℤ, x (k + 1) = Matrix.toEuclideanLin (A k) (x k) := by rfl

/-- Zero trajectory solves `x(k + 1) = A(k) x(k)`. -/
lemma isSolution_zero {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsSolution A 0 := fun _ ↦ by simp

/-- Difference of two solutions solves `x(k + 1) = A(k) x(k)`. -/
lemma IsSolution.sub {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {x y : ℤ → EuclideanSpace ℝ (Fin d)} (hx : IsSolution A x) (hy : IsSolution A y) :
    IsSolution A (x - y) := fun k ↦ by
  rw [isSolution_iff] at hx hy
  simp only [Pi.sub_apply, hx k, hy k, map_sub]

/-- Sum of two solutions solves `x(k + 1) = A(k) x(k)`. -/
lemma IsSolution.add {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {x y : ℤ → EuclideanSpace ℝ (Fin d)} (hx : IsSolution A x) (hy : IsSolution A y) :
    IsSolution A (x + y) := fun k ↦ by
  rw [isSolution_iff] at hx hy
  simp only [Pi.add_apply, hx k, hy k, map_add]

/-- Scalar multiple of a solution solves `x(k + 1) = A(k) x(k)`. -/
lemma IsSolution.smul {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (c : ℝ)
    {x : ℤ → EuclideanSpace ℝ (Fin d)} (hx : IsSolution A x) :
    IsSolution A (c • x) := fun k ↦ by
  rw [isSolution_iff] at hx
  simp only [Pi.smul_apply, hx k, map_smul]

/-- A matrix map `X : ℤ → Matrix (Fin d) (Fin d) ℝ` is a fundamental operator for
`x(k + 1) = A(k) x(k)` if `X(k + 1) = A(k) X(k)` and `ker A(k) ≃ₗ[ℝ] ker A(k + 1)` for every
`k : ℤ`. -/
def IsFundamentalOperator {d : ℕ} (A X : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ k : ℤ, X (k + 1) = A k * X k) ∧
    ∀ k : ℤ, Nonempty (LinearMap.ker (Matrix.toEuclideanLin (A k)) ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toEuclideanLin (A (k + 1))))

lemma isFundamentalOperator_def {d : ℕ} (A X : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsFundamentalOperator A X =
      ((∀ k : ℤ, X (k + 1) = A k * X k) ∧
        ∀ k : ℤ, Nonempty (LinearMap.ker (Matrix.toEuclideanLin (A k)) ≃ₗ[ℝ]
          LinearMap.ker (Matrix.toEuclideanLin (A (k + 1))))) := by rfl

@[simp, grind =]
lemma isFundamentalOperator_iff {d : ℕ} {A X : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    IsFundamentalOperator A X ↔
      (∀ k : ℤ, X (k + 1) = A k * X k) ∧
        ∀ k : ℤ, Nonempty (LinearMap.ker (Matrix.toEuclideanLin (A k)) ≃ₗ[ℝ]
          LinearMap.ker (Matrix.toEuclideanLin (A (k + 1)))) := by rfl

private def fwdEvolSteps {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | m + 1 => A (n + m) * fwdEvolSteps A n m

private lemma fwdEvolSteps_add {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ)
    (m₁ : ℕ) : ∀ m₂ : ℕ,
    fwdEvolSteps A (n + m₁) m₂ * fwdEvolSteps A n m₁ = fwdEvolSteps A n (m₁ + m₂)
  | 0 => by simp [fwdEvolSteps]
  | m₂ + 1 => by
      change (A (n + (m₁ : ℤ) + (m₂ : ℤ)) * fwdEvolSteps A (n + m₁) m₂) *
          fwdEvolSteps A n m₁ =
        A (n + ((m₁ + m₂ : ℕ) : ℤ)) * fwdEvolSteps A n (m₁ + m₂)
      have hidx : n + (m₁ : ℤ) + (m₂ : ℤ) = n + ((m₁ + m₂ : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hidx, mul_assoc, fwdEvolSteps_add A n m₁ m₂]

/-- Forward evolution operator `Φ(k, n) = A(k - 1) ⋯ A(n)` for `k ≥ n` (and `1` when `k ≤ n`). -/
def fwdEvol {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (k n : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fwdEvolSteps A n (k - n).toNat

@[simp, grind =]
lemma fwdEvol_self {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    fwdEvol A n n = 1 := by
  simp [fwdEvol, fwdEvolSteps]

@[simp, grind =]
lemma fwdEvol_add_one {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    fwdEvol A (n + 1) n = A n := by
  have h : ((n + 1) - n).toNat = 1 := by omega
  rw [fwdEvol, h]
  simp [fwdEvolSteps]

/-- Forward cocycle law `fwdEvol A k m * fwdEvol A m n = fwdEvol A k n` for `n ≤ m ≤ k`. -/
theorem fwdEvol_comp {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k m n : ℤ}
    (hnm : n ≤ m) (hmk : m ≤ k) :
    fwdEvol A k m * fwdEvol A m n = fwdEvol A k n := by
  obtain ⟨m₁, rfl⟩ := Int.exists_add_of_le hnm
  obtain ⟨m₂, rfl⟩ := Int.exists_add_of_le hmk
  have h1 : (n + (m₁ : ℤ) + (m₂ : ℤ) - (n + (m₁ : ℤ))).toNat = m₂ := by omega
  have h2 : (n + (m₁ : ℤ) - n).toNat = m₁ := by omega
  have h3 : (n + (m₁ : ℤ) + (m₂ : ℤ) - n).toNat = m₁ + m₂ := by omega
  simp only [fwdEvol, h1, h2, h3]
  exact fwdEvolSteps_add A n m₁ m₂

lemma fwdEvol_add_one_left {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k n : ℤ}
    (hnk : n ≤ k) :
    fwdEvol A (k + 1) n = A k * fwdEvol A k n := by
  rw [← fwdEvol_add_one A k, fwdEvol_comp A hnk (by omega)]

lemma fwdEvol_add_one_right {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k n : ℤ}
    (hnk : n < k) :
    fwdEvol A k n = fwdEvol A k (n + 1) * A n := by
  rw [← fwdEvol_add_one A n, fwdEvol_comp A (by omega) (by omega)]

/-- Any solution `x` satisfies `x k = toEuclideanLin (fwdEvol A k n) (x n)` for all `n ≤ k`. -/
theorem IsSolution.eq_fwdEvol {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin d)} (hx : IsSolution A x) {k n : ℤ} (hnk : n ≤ k) :
    x k = Matrix.toEuclideanLin (fwdEvol A k n) (x n) := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hnk
  induction m with
  | zero => simp
  | succ m ih =>
      have hle : n ≤ n + (m : ℤ) := by omega
      have hstep : n + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) + 1 := by omega
      rw [hstep, hx (n + m), ih hle, fwdEvol_add_one_left A hle, toEuclideanLin_mul_apply]

/-- Invertibility of `fwdEvol A k n` when each `A m` is invertible. -/
lemma isUnit_fwdEvol {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ m : ℤ, IsUnit (A m)) (k n : ℤ) : IsUnit (fwdEvol A k n) := by
  unfold fwdEvol
  generalize (k - n).toNat = m
  induction m with
  | zero => simp [fwdEvolSteps]
  | succ m ih => exact (hA _).mul ih

/-- Two-sided evolution operator `Φ(k, n)` on `ℤ × ℤ`, equal to `fwdEvol A k n` for `n ≤ k` and
`(fwdEvol A n k)⁻¹` for `k < n`. -/
noncomputable def evolOp {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (k n : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if n ≤ k then fwdEvol A k n else (fwdEvol A n k)⁻¹

lemma evolOp_of_le {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k n : ℤ} (hnk : n ≤ k) :
    evolOp A k n = fwdEvol A k n := by
  simp [evolOp, hnk]

@[simp, grind =]
lemma evolOp_self {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    evolOp A n n = 1 := by
  simp [evolOp]

@[simp, grind =]
lemma evolOp_add_one {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    evolOp A (n + 1) n = A n := by
  rw [evolOp_of_le A (by omega), fwdEvol_add_one]

lemma evolOp_of_ge {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) {k n : ℤ} (hkn : k ≤ n) :
    evolOp A k n = (fwdEvol A n k)⁻¹ := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp [evolOp]
  · have hnot : ¬ (n ≤ k) := not_le.mpr hlt
    simp [evolOp, hnot]

/-- Full two-sided cocycle identity `evolOp A k m * evolOp A m n = evolOp A k n` for nonsingular
matrix sequences `A`. -/
theorem evolOp_comp {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) (k m n : ℤ) :
    evolOp A k m * evolOp A m n = evolOp A k n := by
  have hdet : ∀ u v : ℤ, IsUnit (fwdEvol A u v).det := fun u v ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fwdEvol hA u v)
  have inv_mul_c : ∀ u v : ℤ, (fwdEvol A u v)⁻¹ * fwdEvol A u v = 1 := fun u v ↦
    Matrix.nonsing_inv_mul _ (hdet u v)
  have mul_inv_c : ∀ u v : ℤ, fwdEvol A u v * (fwdEvol A u v)⁻¹ = 1 := fun u v ↦
    Matrix.mul_nonsing_inv _ (hdet u v)
  rcases le_total m k with hmk | hkm <;> rcases le_total n m with hnm | hmn
  · rw [evolOp_of_le A hmk, evolOp_of_le A hnm, evolOp_of_le A (le_trans hnm hmk),
      fwdEvol_comp A hnm hmk]
  · rcases le_total n k with hnk | hkn
    · rw [evolOp_of_le A hmk, evolOp_of_ge A hmn, evolOp_of_le A hnk,
        ← fwdEvol_comp A hmn hnk, mul_assoc, mul_inv_c, mul_one]
    · rw [evolOp_of_le A hmk, evolOp_of_ge A hmn, evolOp_of_ge A hkn,
        ← fwdEvol_comp A hmk hkn, Matrix.mul_inv_rev, ← mul_assoc, mul_inv_c, one_mul]
  · rcases le_total n k with hnk | hkn
    · rw [evolOp_of_ge A hkm, evolOp_of_le A hnm, evolOp_of_le A hnk,
        ← fwdEvol_comp A hnk hkm, ← mul_assoc, inv_mul_c, one_mul]
    · rw [evolOp_of_ge A hkm, evolOp_of_le A hnm, evolOp_of_ge A hkn,
        ← fwdEvol_comp A hkn hnm, Matrix.mul_inv_rev, mul_assoc, inv_mul_c, mul_one]
  · rw [evolOp_of_ge A hkm, evolOp_of_ge A hmn, evolOp_of_ge A (le_trans hkm hmn),
      ← fwdEvol_comp A hkm hmn, Matrix.mul_inv_rev]

/-- One-step recurrence `evolOp A (k + 1) n = A k * evolOp A k n` for nonsingular `A`. -/
lemma evolOp_add_one_left {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) (k n : ℤ) :
    evolOp A (k + 1) n = A k * evolOp A k n := by
  rw [← evolOp_add_one A k, evolOp_comp hA]

/-- Fundamental-operator representation `evolOp A k n = X k * (X n)⁻¹` when `X` is a nonsingular
fundamental operator for `A`. -/
theorem evolOp_eq_mul_inv_of_fundamental {d : ℕ} {A X : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) (hX : ∀ i : ℤ, X (i + 1) = A i * X i)
    (hX_unit : ∀ i : ℤ, IsUnit (X i)) (k n : ℤ) :
    evolOp A k n = X k * (X n)⁻¹ := by
  have hfwd : ∀ {u v : ℤ}, v ≤ u → X u = fwdEvol A u v * X v := by
    intro u v hvu
    obtain ⟨m, rfl⟩ := Int.exists_add_of_le hvu
    induction m with
    | zero => simp
    | succ m ih =>
        have hle : v ≤ v + (m : ℤ) := by omega
        have hstep : v + ((m + 1 : ℕ) : ℤ) = v + (m : ℤ) + 1 := by omega
        rw [hstep, hX (v + m), ih hle, fwdEvol_add_one_left A hle, mul_assoc]
  have hX_inv : ∀ u : ℤ, X u * (X u)⁻¹ = 1 := fun u ↦
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hX_unit u))
  rcases le_total n k with hnk | hkn
  · rw [evolOp_of_le A hnk, hfwd hnk, mul_assoc, hX_inv, mul_one]
  · rw [evolOp_of_ge A hkn]
    have hdet : IsUnit (fwdEvol A n k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fwdEvol hA n k)
    calc (fwdEvol A n k)⁻¹
        = (fwdEvol A n k)⁻¹ * (X n * (X n)⁻¹) := by rw [hX_inv, mul_one]
      _ = ((fwdEvol A n k)⁻¹ * fwdEvol A n k) * X k * (X n)⁻¹ := by
            rw [hfwd hkn, ← mul_assoc, ← mul_assoc]
      _ = X k * (X n)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Unique trajectory through `(n, ξ)` generated by `evolOp` when `A` is nonsingular. -/
lemma isSolution_evolOp {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) (n : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsSolution A (fun k ↦ Matrix.toEuclideanLin (evolOp A k n) ξ) := fun k ↦ by
  dsimp only
  rw [evolOp_add_one_left hA, toEuclideanLin_mul_apply]

/-- For nonsingular `A`, any solution `x` satisfies `x k = toEuclideanLin (evolOp A k n) (x n)`
for all `k, n : ℤ`. -/
theorem IsSolution.eq_evolOp {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) {x : ℤ → EuclideanSpace ℝ (Fin d)} (hx : IsSolution A x)
    (k n : ℤ) :
    x k = Matrix.toEuclideanLin (evolOp A k n) (x n) := by
  rcases le_total n k with hnk | hkn
  · rw [evolOp_of_le A hnk]
    exact hx.eq_fwdEvol hnk
  · have hfwd := hx.eq_fwdEvol hkn
    calc x k
        = Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (x k) :=
            (toEuclideanLin_one_apply _).symm
      _ = Matrix.toEuclideanLin (evolOp A k n * evolOp A n k) (x k) := by
            rw [evolOp_comp hA, evolOp_self]
      _ = Matrix.toEuclideanLin (evolOp A k n)
            (Matrix.toEuclideanLin (fwdEvol A n k) (x k)) := by
            rw [toEuclideanLin_mul_apply, evolOp_of_le A hkn]
      _ = Matrix.toEuclideanLin (evolOp A k n) (x n) := by rw [← hfwd]

/-! ### Invariant projectors and backward evolution on the complementary kernel -/

/-- A map `P : ℤ → Matrix (Fin d) (Fin d) ℝ` is an invariant projector for `x(k + 1) = A(k) x(k)`
if each `P n` is idempotent, `A n * P n = P (n + 1) * A n`, and `A n` restricts to a bijection
from `ker (P n)` onto `ker (P (n + 1))` for all `n : ℤ`. -/
structure IsInvariantProjector {d : ℕ} (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Pointwise idempotence `P n * P n = P n`. -/
  idem : ∀ n : ℤ, P n * P n = P n
  /-- One-step intertwining `A n * P n = P (n + 1) * A n`. -/
  comm : ∀ n : ℤ, A n * P n = P (n + 1) * A n
  /-- Bijectivity of `A n` from `ker (P n)` onto `ker (P (n + 1))`. -/
  bij_ker : ∀ n : ℤ, Set.BijOn (Matrix.toEuclideanLin (A n))
    (LinearMap.ker (Matrix.toEuclideanLin (P n)) : Set (EuclideanSpace ℝ (Fin d)))
    (LinearMap.ker (Matrix.toEuclideanLin (P (n + 1))) : Set (EuclideanSpace ℝ (Fin d)))

/-- Identity projector `fun _ ↦ 1` is always an invariant projector for `A`. -/
lemma isInvariantProjector_one {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsInvariantProjector A (fun _ ↦ 1) where
  idem _ := mul_one 1
  comm _ := by simp
  bij_ker n := by
    have hker :
        (LinearMap.ker (Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) :
          Set (EuclideanSpace ℝ (Fin d))) = {0} := by
      ext v
      simp
    rw [hker]
    exact ⟨fun v hv ↦ by simp [Set.mem_singleton_iff.mp hv],
      fun u hu v hv _ ↦ by rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv],
      fun v hv ↦ ⟨0, rfl, by simp [Set.mem_singleton_iff.mp hv]⟩⟩

/-- Zero projector `fun _ ↦ 0` is an invariant projector for `A` whenever every `A n` is
invertible. -/
lemma isInvariantProjector_zero_of_isUnit {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ n : ℤ, IsUnit (A n)) :
    IsInvariantProjector A (fun _ ↦ 0) where
  idem _ := mul_zero 0
  comm _ := by simp
  bij_ker n := by
    have hdet : (A n).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hA n)).ne_zero
    have hker :
        (LinearMap.ker (Matrix.toEuclideanLin (0 : Matrix (Fin d) (Fin d) ℝ)) :
          Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by
      ext v
      simp
    rw [hker]
    refine ⟨fun _ _ ↦ trivial, fun u _ v _ huv ↦ ?_, fun v _ ↦ ?_⟩
    · have hcle : (A n).toEuclideanCLE hdet u = (A n).toEuclideanCLE hdet v := by
        rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply]
        exact huv
      exact ((A n).toEuclideanCLE hdet).injective hcle
    · refine ⟨((A n).toEuclideanCLE hdet).symm v, trivial, ?_⟩
      simpa only [Matrix.toEuclideanCLE_apply] using
        ((A n).toEuclideanCLE hdet).apply_symm_apply v

/-- Forward evolution commutes with an invariant projector: `P k * fwdEvol A k n =
fwdEvol A k n * P n` for `n ≤ k`. -/
theorem IsInvariantProjector.comm_fwdEvol {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsInvariantProjector A P) {k n : ℤ} (hnk : n ≤ k) :
    P k * fwdEvol A k n = fwdEvol A k n * P n := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hnk
  induction m with
  | zero => simp
  | succ m ih =>
      have hle : n ≤ n + (m : ℤ) := by omega
      have hstep : n + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) + 1 := by omega
      rw [hstep, fwdEvol_add_one_left A hle, ← mul_assoc, ← hP.comm (n + m),
        mul_assoc, ih hle, ← mul_assoc]

/-- Two-sided evolution commutes with an invariant projector for nonsingular `A`. -/
theorem IsInvariantProjector.comm_evolOp {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) (hP : IsInvariantProjector A P) (k n : ℤ) :
    P k * evolOp A k n = evolOp A k n * P n := by
  rcases le_total n k with hnk | hkn
  · rw [evolOp_of_le A hnk]
    exact hP.comm_fwdEvol hnk
  · have hdet : IsUnit (fwdEvol A n k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fwdEvol hA n k)
    rw [evolOp_of_ge A hkn]
    calc P k * (fwdEvol A n k)⁻¹
        = (fwdEvol A n k)⁻¹ * (fwdEvol A n k * P k) * (fwdEvol A n k)⁻¹ := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
      _ = (fwdEvol A n k)⁻¹ * (P n * fwdEvol A n k) * (fwdEvol A n k)⁻¹ := by
            rw [hP.comm_fwdEvol hkn]
      _ = (fwdEvol A n k)⁻¹ * P n := by
            rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]

/-- Forward evolution maps `ker (P n)` bijectively onto `ker (P k)` for `n ≤ k`. -/
lemma IsInvariantProjector.bijOn_fwdEvol_ker {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsInvariantProjector A P) {k n : ℤ} (hnk : n ≤ k) :
    Set.BijOn (Matrix.toEuclideanLin (fwdEvol A k n))
      (LinearMap.ker (Matrix.toEuclideanLin (P n)) : Set (EuclideanSpace ℝ (Fin d)))
      (LinearMap.ker (Matrix.toEuclideanLin (P k)) : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hnk
  induction m with
  | zero =>
      simp only [Nat.cast_zero, add_zero, fwdEvol_self]
      exact ⟨fun v hv ↦ by simpa using hv,
        fun u _ v _ h ↦ by simpa using h,
        fun v hv ↦ ⟨v, hv, by simp⟩⟩
  | succ m ih =>
      have hle : n ≤ n + (m : ℤ) := by omega
      have hstep : n + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) + 1 := by omega
      rw [hstep, fwdEvol_add_one_left A hle]
      have hcomp := (hP.bij_ker (n + m)).comp (ih hle)
      have hfun : ⇑(Matrix.toEuclideanLin (A (n + ↑m) * fwdEvol A (n + ↑m) n)) =
          ⇑(Matrix.toEuclideanLin (A (n + ↑m))) ∘
            ⇑(Matrix.toEuclideanLin (fwdEvol A (n + ↑m) n)) :=
        funext fun v ↦ toEuclideanLin_mul_apply _ _ v
      rw [hfun]
      exact hcomp

/-- Linear isomorphism `ker (P n) ≃ₗ[ℝ] ker (P k)` induced by `fwdEvol A k n` for `n ≤ k`. -/
noncomputable def IsInvariantProjector.kerLinearEquiv {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P)
    {k n : ℤ} (hnk : n ≤ k) :
    LinearMap.ker (Matrix.toEuclideanLin (P n)) ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toEuclideanLin (P k)) :=
  LinearEquiv.ofBijective
    (LinearMap.restrict (Matrix.toEuclideanLin (fwdEvol A k n))
      (fun v hv ↦ (hP.bijOn_fwdEvol_ker hnk).mapsTo hv))
    ⟨fun u v huv ↦ Subtype.ext ((hP.bijOn_fwdEvol_ker hnk).injOn u.2 v.2
        (congrArg Subtype.val huv)),
     fun w ↦ by
       obtain ⟨u, hu, huw⟩ := (hP.bijOn_fwdEvol_ker hnk).surjOn w.2
       exact ⟨⟨u, hu⟩, Subtype.ext huw⟩⟩

/-- Every invariant projector `P` has constant rank across all times `n, m : ℤ`. -/
theorem IsInvariantProjector.rank_eq {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsInvariantProjector A P) (n m : ℤ) :
    (P n).rank = (P m).rank := by
  have hker_eq : ∀ u v : ℤ, v ≤ u →
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (P v))) =
        Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (P u))) := fun u v hvu ↦
    LinearEquiv.finrank_eq (hP.kerLinearEquiv hvu)
  have hker_nm : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (P n))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (P m))) := by
    rcases le_total n m with hnm | hmn
    · exact hker_eq m n hnm
    · exact (hker_eq n m hmn).symm
  have hrn_n := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (P n))
  have hrn_m := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (P m))
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  omega

private lemma sub_idem_mem_ker {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M * M = M)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 - M) v ∈ LinearMap.ker (Matrix.toEuclideanLin M) := by
  rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, mul_sub, mul_one, hM, sub_self, map_zero,
    LinearMap.zero_apply]

/-- Two idempotent matrices with equal range and equal kernel are equal. -/
lemma eq_of_idem_of_range_eq_of_ker_eq {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hrange : LinearMap.range (Matrix.toEuclideanLin P) =
      LinearMap.range (Matrix.toEuclideanLin Q))
    (hker : LinearMap.ker (Matrix.toEuclideanLin P) =
      LinearMap.ker (Matrix.toEuclideanLin Q)) :
    P = Q := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  have hv1 : Matrix.toEuclideanLin P v ∈ LinearMap.range (Matrix.toEuclideanLin Q) := by
    rw [← hrange]
    exact LinearMap.mem_range_self _ v
  obtain ⟨u, hu⟩ := hv1
  have hQ_fix : Matrix.toEuclideanLin Q (Matrix.toEuclideanLin P v) =
      Matrix.toEuclideanLin P v := by
    rw [← hu, ← toEuclideanLin_mul_apply, hQ]
  have hv2 : Matrix.toEuclideanLin (1 - P) v ∈ LinearMap.ker (Matrix.toEuclideanLin Q) := by
    rw [← hker]
    exact sub_idem_mem_ker hP v
  rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, map_sub,
    sub_eq_zero] at hv2
  rw [hv2, hQ_fix]

/-- Backward complementary evolution operator representing `[Φ(n, k)|_{ker P(k)}]⁻¹ ∘ (Id - P(n))`
for `k ≤ n`, well-defined even when `A` is singular and equal to `evolOp A k n * (1 - P n)` when
`A` is nonsingular. -/
noncomputable def bwdComplEvol {d : ℕ} (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (k n : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  by
    classical
    exact if h : IsInvariantProjector A P ∧ k ≤ n then
      Matrix.toEuclideanLin.symm
        ((LinearMap.ker (Matrix.toEuclideanLin (P k))).subtype.comp
          ((h.1.kerLinearEquiv h.2).symm.toLinearMap.comp
            (LinearMap.codRestrict (LinearMap.ker (Matrix.toEuclideanLin (P n)))
              (Matrix.toEuclideanLin (1 - P n)) (sub_idem_mem_ker (h.1.idem n)))))
    else evolOp A k n * (1 - P n)

/-- Columns of `bwdComplEvol A P k n` lie in `ker (P k)`, i.e. `P k * bwdComplEvol A P k n = 0`,
for `k ≤ n`. -/
lemma IsInvariantProjector.mul_bwdComplEvol {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsInvariantProjector A P) {k n : ℤ} (hkn : k ≤ n) :
    P k * bwdComplEvol A P k n = 0 := by
  classical
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [toEuclideanLin_mul_apply, map_zero, LinearMap.zero_apply]
  have hcond : IsInvariantProjector A P ∧ k ≤ n := ⟨hP, hkn⟩
  simp only [bwdComplEvol, hcond, and_self, ↓reduceDIte, LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]
  exact ((hP.kerLinearEquiv hkn).symm _).2

/-- Forward-backward inverse identity `fwdEvol A n k * bwdComplEvol A P k n = 1 - P n` for
`k ≤ n`. -/
lemma IsInvariantProjector.fwdEvol_mul_bwdComplEvol {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P) {k n : ℤ}
    (hkn : k ≤ n) :
    fwdEvol A n k * bwdComplEvol A P k n = 1 - P n := by
  classical
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  have hcond : IsInvariantProjector A P ∧ k ≤ n := ⟨hP, hkn⟩
  rw [toEuclideanLin_mul_apply]
  simp only [bwdComplEvol, hcond, and_self, ↓reduceDIte, LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]
  have happ := (hP.kerLinearEquiv hkn).apply_symm_apply
    ⟨Matrix.toEuclideanLin (1 - P n) v, sub_idem_mem_ker (hP.idem n) v⟩
  exact congrArg Subtype.val happ

/-- Diagonal evaluation `bwdComplEvol A P n n = 1 - P n`. -/
@[simp]
lemma IsInvariantProjector.bwdComplEvol_self {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsInvariantProjector A P) (n : ℤ) :
    bwdComplEvol A P n n = 1 - P n := by
  simpa only [fwdEvol_self, one_mul] using hP.fwdEvol_mul_bwdComplEvol (le_rfl : n ≤ n)

/-- Right-projection absorption `bwdComplEvol A P k n * (1 - P n) = bwdComplEvol A P k n` for
`k ≤ n`. -/
lemma IsInvariantProjector.bwdComplEvol_mul_sub {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P) {k n : ℤ}
    (hkn : k ≤ n) :
    bwdComplEvol A P k n * (1 - P n) = bwdComplEvol A P k n := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  have hker_lhs : Matrix.toEuclideanLin (bwdComplEvol A P k n * (1 - P n)) v ∈
      LinearMap.ker (Matrix.toEuclideanLin (P k)) := by
    rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, ← mul_assoc,
      hP.mul_bwdComplEvol hkn, zero_mul, map_zero, LinearMap.zero_apply]
  have hker_rhs : Matrix.toEuclideanLin (bwdComplEvol A P k n) v ∈
      LinearMap.ker (Matrix.toEuclideanLin (P k)) := by
    rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, hP.mul_bwdComplEvol hkn,
      map_zero, LinearMap.zero_apply]
  refine (hP.bijOn_fwdEvol_ker hkn).injOn hker_lhs hker_rhs ?_
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← mul_assoc,
    hP.fwdEvol_mul_bwdComplEvol hkn]
  have hidem : (1 - P n) * (1 - P n) = 1 - P n := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP.idem n, sub_self, sub_zero]
  rw [hidem]

/-- Left-action of `bwdComplEvol A P k n` inverts `fwdEvol A n k` on `ker (P k)`:
`bwdComplEvol A P k n * fwdEvol A n k * (1 - P k) = 1 - P k` for `k ≤ n`. -/
lemma IsInvariantProjector.bwdComplEvol_mul_fwdEvol_sub {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P) {k n : ℤ}
    (hkn : k ≤ n) :
    bwdComplEvol A P k n * fwdEvol A n k * (1 - P k) = 1 - P k := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  have hker_lhs :
      Matrix.toEuclideanLin (bwdComplEvol A P k n * fwdEvol A n k * (1 - P k)) v ∈
        LinearMap.ker (Matrix.toEuclideanLin (P k)) := by
    rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, ← mul_assoc, ← mul_assoc,
      hP.mul_bwdComplEvol hkn, zero_mul, zero_mul, map_zero, LinearMap.zero_apply]
  have hker_rhs := sub_idem_mem_ker (hP.idem k) v
  refine (hP.bijOn_fwdEvol_ker hkn).injOn hker_lhs hker_rhs ?_
  rw [← toEuclideanLin_mul_apply, ← mul_assoc, ← mul_assoc, hP.fwdEvol_mul_bwdComplEvol hkn]
  have hcomm : (1 - P n) * fwdEvol A n k = fwdEvol A n k * (1 - P k) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP.comm_fwdEvol hkn]
  have hidem : (1 - P k) * (1 - P k) = 1 - P k := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP.idem k, sub_self, sub_zero]
  rw [hcomm, mul_assoc, hidem, toEuclideanLin_mul_apply]

/-- When `A` is nonsingular, `bwdComplEvol A P k n` coincides with `evolOp A k n * (1 - P n)`. -/
theorem bwdComplEvol_eq_evolOp_mul_sub {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) (k n : ℤ) :
    bwdComplEvol A P k n = evolOp A k n * (1 - P n) := by
  classical
  by_cases h : IsInvariantProjector A P ∧ k ≤ n
  · rcases h with ⟨hP, hkn⟩
    have hdet : IsUnit (fwdEvol A n k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fwdEvol hA n k)
    rw [evolOp_of_ge A hkn, ← hP.fwdEvol_mul_bwdComplEvol hkn, ← mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, one_mul]
  · simp [bwdComplEvol, h]

/-- One-step relation `A k * bwdComplEvol A P k n = bwdComplEvol A P (k + 1) n` for `k < n`. -/
lemma IsInvariantProjector.step_mul_bwdComplEvol {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hP : IsInvariantProjector A P) {k n : ℤ}
    (hkn : k < n) :
    A k * bwdComplEvol A P k n = bwdComplEvol A P (k + 1) n := by
  have hk1 : k + 1 ≤ n := by omega
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  have hker_lhs : Matrix.toEuclideanLin (A k * bwdComplEvol A P k n) v ∈
      LinearMap.ker (Matrix.toEuclideanLin (P (k + 1))) := by
    rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, ← mul_assoc, ← hP.comm k, mul_assoc,
      hP.mul_bwdComplEvol hkn.le, mul_zero, map_zero, LinearMap.zero_apply]
  have hker_rhs : Matrix.toEuclideanLin (bwdComplEvol A P (k + 1) n) v ∈
      LinearMap.ker (Matrix.toEuclideanLin (P (k + 1))) := by
    rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply, hP.mul_bwdComplEvol hk1,
      map_zero, LinearMap.zero_apply]
  refine (hP.bijOn_fwdEvol_ker hk1).injOn hker_lhs hker_rhs ?_
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← mul_assoc,
    ← fwdEvol_add_one_right A hkn, hP.fwdEvol_mul_bwdComplEvol hkn.le,
    hP.fwdEvol_mul_bwdComplEvol hk1]

/-! ### Discrete growth rates and concrete examples -/

/-- Real-valued sign map `sgn : ℤ → ℝ` sending positive integers to `1`, `0` to `0`, and negative
integers to `-1`. -/
def intSign (n : ℤ) : ℝ :=
  if 0 < n then 1 else if n = 0 then 0 else -1

@[simp, grind =]
lemma intSign_zero : intSign 0 = 0 := by simp [intSign]

lemma intSign_of_pos {n : ℤ} (hn : 0 < n) : intSign n = 1 := by
  simp [intSign, hn]

lemma intSign_of_neg {n : ℤ} (hn : n < 0) : intSign n = -1 := by
  have h1 : ¬ (0 < n) := by omega
  have h2 : n ≠ 0 := by omega
  simp [intSign, h1, h2]

lemma intSign_mul_cast_eq_abs (n : ℤ) : intSign n * (n : ℝ) = |(n : ℝ)| := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hnr : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hn
    rw [intSign_of_neg hn, abs_of_neg hnr]
    ring
  · simp
  · have hnr : 0 < (n : ℝ) := Int.cast_pos.mpr hn
    rw [intSign_of_pos hn, abs_of_pos hnr, one_mul]

lemma abs_intSign_le_one (n : ℤ) : |intSign n| ≤ 1 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [intSign_of_neg hn]
  · simp
  · simp [intSign_of_pos hn]

private lemma tendsto_int_cast_real_atTop : Tendsto (fun n : ℤ ↦ (n : ℝ)) atTop atTop :=
  tendsto_intCast_atTop_atTop

private lemma tendsto_neg_int_cast_real_atBot : Tendsto (fun n : ℤ ↦ -(n : ℝ)) atBot atTop := by
  refine ((tendsto_intCast_atTop_atTop (R := ℝ)).comp tendsto_neg_atBot_atTop).congr fun n ↦ ?_
  simp

private lemma tendsto_int_cast_real_atBot : Tendsto (fun n : ℤ ↦ (n : ℝ)) atBot atBot := by
  refine (tendsto_neg_atTop_atBot.comp tendsto_neg_int_cast_real_atBot).congr fun n ↦ ?_
  simp

/-- A discrete growth rate is a positive, non-decreasing sequence `μ : ℤ → ℝ` satisfying
`μ 0 = 1`, `lim_{n → +∞} μ n = +∞`, and `lim_{n → -∞} μ n = 0`. -/
structure DiscreteGrowthRate where
  /-- Underlying positive sequence `ℤ → ℝ`. -/
  toFun : ℤ → ℝ
  /-- Strict positivity `0 < μ n` for all `n : ℤ`. -/
  pos : ∀ n : ℤ, 0 < toFun n
  /-- Monotonicity `n ≤ k → μ n ≤ μ k`. -/
  mono : Monotone toFun
  /-- Normalization `μ 0 = 1`. -/
  map_zero : toFun 0 = 1
  /-- Forward divergence `lim_{n → +∞} μ n = +∞`. -/
  tendsto_atTop : Tendsto toFun atTop atTop
  /-- Backward decay `lim_{n → -∞} μ n = 0`. -/
  tendsto_atBot : Tendsto toFun atBot (𝓝 0)

instance instCoeFunDiscreteGrowthRate : CoeFun DiscreteGrowthRate (fun _ ↦ ℤ → ℝ) where
  coe := DiscreteGrowthRate.toFun

@[ext]
lemma DiscreteGrowthRate.ext {μ₁ μ₂ : DiscreteGrowthRate} (h : ∀ n : ℤ, μ₁ n = μ₂ n) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr
  exact funext h

namespace DiscreteGrowthRate

lemma nonneg (μ : DiscreteGrowthRate) (n : ℤ) : 0 ≤ μ n := (μ.pos n).le

lemma ne_zero (μ : DiscreteGrowthRate) (n : ℤ) : μ n ≠ 0 := (μ.pos n).ne'

@[simp, grind =]
lemma apply_zero (μ : DiscreteGrowthRate) : μ 0 = 1 := μ.map_zero

lemma one_le_of_nonneg (μ : DiscreteGrowthRate) {n : ℤ} (hn : 0 ≤ n) : 1 ≤ μ n := by
  simpa only [μ.apply_zero] using μ.mono hn

lemma le_one_of_nonpos (μ : DiscreteGrowthRate) {n : ℤ} (hn : n ≤ 0) : μ n ≤ 1 := by
  simpa only [μ.apply_zero] using μ.mono hn

lemma div_pos (μ : DiscreteGrowthRate) (k n : ℤ) : 0 < μ k / μ n :=
  _root_.div_pos (μ.pos k) (μ.pos n)

lemma div_nonneg (μ : DiscreteGrowthRate) (k n : ℤ) : 0 ≤ μ k / μ n :=
  (μ.div_pos k n).le

@[simp, grind =]
lemma div_self_eq_one (μ : DiscreteGrowthRate) (n : ℤ) : μ n / μ n = 1 :=
  div_self (μ.ne_zero n)

lemma one_le_div_of_le (μ : DiscreteGrowthRate) {k n : ℤ} (hnk : n ≤ k) :
    1 ≤ μ k / μ n :=
  (one_le_div (μ.pos n)).mpr (μ.mono hnk)

lemma div_le_one_of_ge (μ : DiscreteGrowthRate) {k n : ℤ} (hkn : k ≤ n) :
    μ k / μ n ≤ 1 :=
  (div_le_one (μ.pos n)).mpr (μ.mono hkn)

lemma one_le_rpow_intSign (μ : DiscreteGrowthRate) (n : ℤ) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 ≤ (μ n) ^ (intSign n * θ) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [intSign_of_neg hn, neg_one_mul]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge (μ.pos n) (μ.le_one_of_nonpos hn.le) (neg_nonpos.mpr hθ)
  · simp
  · rw [intSign_of_pos hn, one_mul]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (μ.one_le_of_nonneg hn.le) hθ

lemma rpow_intSign_mono (μ : DiscreteGrowthRate) (n : ℤ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    (μ n) ^ (intSign n * θ₁) ≤ (μ n) ^ (intSign n * θ₂) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [intSign_of_neg hn, neg_one_mul, neg_one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge (μ.pos n) (μ.le_one_of_nonpos hn.le) (neg_le_neg hθ)
  · simp
  · rw [intSign_of_pos hn, one_mul, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (μ.one_le_of_nonneg hn.le) hθ

lemma tendsto_rpow_neg_atTop (μ : DiscreteGrowthRate) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℤ ↦ (μ k) ^ (-c)) atTop (𝓝 0) :=
  (_root_.tendsto_rpow_neg_atTop hc).comp μ.tendsto_atTop

lemma tendsto_rpow_pos_atBot (μ : DiscreteGrowthRate) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℤ ↦ (μ k) ^ c) atBot (𝓝 0) := by
  have hcont : Tendsto (fun x : ℝ ↦ x ^ c) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hc.ne'] using
      (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
  exact hcont.comp μ.tendsto_atBot

lemma eq_zero_of_le_mul_rpow_neg_atTop (μ : DiscreteGrowthRate) {v C c : ℝ}
    (hv : 0 ≤ v) (hc : 0 < c) (N : ℤ)
    (h : ∀ k : ℤ, N ≤ k → v ≤ C * (μ k) ^ (-c)) : v = 0 := by
  have htend : Tendsto (fun k : ℤ ↦ C * (μ k) ^ (-c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (μ.tendsto_rpow_neg_atTop hc)
  have hle : v ≤ 0 := ge_of_tendsto htend (eventually_atTop.mpr ⟨N, h⟩)
  linarith

lemma eq_zero_of_le_mul_rpow_pos_atBot (μ : DiscreteGrowthRate) {v C c : ℝ}
    (hv : 0 ≤ v) (hc : 0 < c) (N : ℤ)
    (h : ∀ k : ℤ, k ≤ N → v ≤ C * (μ k) ^ c) : v = 0 := by
  have htend : Tendsto (fun k : ℤ ↦ C * (μ k) ^ c) atBot (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (μ.tendsto_rpow_pos_atBot hc)
  have hle : v ≤ 0 := ge_of_tendsto htend (eventually_atBot.mpr ⟨N, h⟩)
  linarith

end DiscreteGrowthRate

/-- Classical exponential discrete growth rate `n ↦ exp n`. -/
noncomputable def expGrowthRate : DiscreteGrowthRate where
  toFun n := Real.exp (n : ℝ)
  pos _ := Real.exp_pos _
  mono _ _ h := Real.exp_le_exp.mpr (Int.cast_le.mpr h)
  map_zero := by simp
  tendsto_atTop := Real.tendsto_exp_atTop.comp tendsto_int_cast_real_atTop
  tendsto_atBot := Real.tendsto_exp_atBot.comp tendsto_int_cast_real_atBot

@[simp, grind =]
lemma expGrowthRate_apply (n : ℤ) : expGrowthRate n = Real.exp (n : ℝ) := by rfl

lemma expGrowthRate_div_rpow (k n : ℤ) (r : ℝ) :
    (expGrowthRate k / expGrowthRate n) ^ r = Real.exp (r * ((k : ℝ) - (n : ℝ))) := by
  rw [expGrowthRate_apply, expGrowthRate_apply, ← Real.exp_sub, ← Real.exp_mul, mul_comm]

lemma expGrowthRate_rpow_intSign (n : ℤ) (θ : ℝ) :
    (expGrowthRate n) ^ (intSign n * θ) = Real.exp (θ * |(n : ℝ)|) := by
  rw [expGrowthRate_apply, ← Real.exp_mul]
  congr 1
  calc (n : ℝ) * (intSign n * θ) = θ * (intSign n * (n : ℝ)) := by ring
    _ = θ * |(n : ℝ)| := by rw [intSign_mul_cast_eq_abs]

/-- Polynomial discrete growth rate `p(n) = n` for `n > 0`, `1` for `n = 0`, and `1 / (-n)` for
`n < 0`. -/
noncomputable def polyGrowthRate : DiscreteGrowthRate where
  toFun n := if 0 < n then (n : ℝ) else if n = 0 then 1 else 1 / (-(n : ℝ))
  pos n := by
    split_ifs with h1 h2
    · exact Int.cast_pos.mpr h1
    · exact one_pos
    · have hn : n < 0 := by omega
      exact div_pos one_pos (neg_pos.mpr (Int.cast_lt_zero.mpr hn))
  mono k m hkm := by
    dsimp only
    split_ifs with hk1 hk2 hm1 hm2
    · exact Int.cast_le.mpr hkm
    · omega
    · omega
    · have : 1 ≤ m := by omega
      exact_mod_cast this
    · exact le_rfl
    · omega
    · have hge1 : (1 : ℝ) ≤ -(k : ℝ) := by
        have : k ≤ -1 := by omega
        have : (k : ℝ) ≤ -1 := by exact_mod_cast this
        linarith
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      exact le_trans (div_le_one_of_le₀ hge1 (by linarith)) hm_ge1
    · have hge1 : (1 : ℝ) ≤ -(k : ℝ) := by
        have : k ≤ -1 := by omega
        have : (k : ℝ) ≤ -1 := by exact_mod_cast this
        linarith
      exact div_le_one_of_le₀ hge1 (by linarith)
    · have hm_neg : m < 0 := by omega
      exact one_div_le_one_div_of_le (neg_pos.mpr (Int.cast_lt_zero.mpr hm_neg))
        (neg_le_neg (Int.cast_le.mpr hkm))
  map_zero := by simp
  tendsto_atTop := by
    refine tendsto_int_cast_real_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with n hn
    simp [hn]
  tendsto_atBot := by
    have hinv : Tendsto (fun n : ℤ ↦ 1 / (-(n : ℝ))) atBot (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_neg_int_cast_real_atBot).congr fun n ↦ by
        simp [one_div]
    refine hinv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hn
    have h1 : ¬ (0 < n) := by omega
    have h2 : n ≠ 0 := by omega
    simp [h1, h2]

/-- Quadratic exponential discrete growth rate `q(n) = exp (sgn(n) * n^2)` (`exp(n^2)` for `n > 0`,
`1` for `n = 0`, and `exp(-n^2)` for `n < 0`). -/
noncomputable def quadExpGrowthRate : DiscreteGrowthRate where
  toFun n := if 0 < n then Real.exp ((n : ℝ) ^ 2)
    else if n = 0 then 1 else Real.exp (-((n : ℝ) ^ 2))
  pos n := by
    split_ifs <;> positivity
  mono k m hkm := by
    dsimp only
    have hform : ∀ z : ℤ,
        (if 0 < z then Real.exp ((z : ℝ) ^ 2)
          else if z = 0 then 1 else Real.exp (-((z : ℝ) ^ 2))) =
          Real.exp (intSign z * (z : ℝ) ^ 2) := by
      intro z
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · have h1 : ¬ (0 < z) := by omega
        have h2 : z ≠ 0 := by omega
        simp [h1, h2, intSign_of_neg hz]
      · simp
      · simp [hz, intSign_of_pos hz]
    rw [hform k, hform m, Real.exp_le_exp]
    rcases lt_trichotomy k 0 with hk | rfl | hk <;>
      rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [intSign_of_neg hk, intSign_of_neg hm]
      have hkr : (k : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hkm
      have hmr : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
      nlinarith
    · rw [intSign_of_neg hk, intSign_zero]
      nlinarith [sq_nonneg (k : ℝ)]
    · rw [intSign_of_neg hk, intSign_of_pos hm]
      nlinarith [sq_nonneg (k : ℝ), sq_nonneg (m : ℝ)]
    · omega
    · simp
    · rw [intSign_zero, intSign_of_pos hm]
      nlinarith [sq_nonneg (m : ℝ)]
    · omega
    · omega
    · rw [intSign_of_pos hk, intSign_of_pos hm]
      have hkr : 0 < (k : ℝ) := Int.cast_pos.mpr hk
      have hkmr : (k : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hkm
      nlinarith
  map_zero := by simp
  tendsto_atTop := by
    have hsq : Tendsto (fun n : ℤ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_int_cast_real_atTop
    refine (Real.tendsto_exp_atTop.comp hsq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with n hn
    simp [hn]
  tendsto_atBot := by
    have hsq : Tendsto (fun n : ℤ ↦ -((n : ℝ) ^ 2)) atBot atBot := by
      have h1 : Tendsto (fun n : ℤ ↦ (-(n : ℝ)) ^ 2) atBot atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_neg_int_cast_real_atBot
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        ring
    refine (Real.tendsto_exp_atBot.comp hsq).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hn
    have h1 : ¬ (0 < n) := by omega
    have h2 : n ≠ 0 := by omega
    simp [h1, h2]

lemma quadExpGrowthRate_eq_exp (n : ℤ) :
    quadExpGrowthRate n = Real.exp (intSign n * (n : ℝ) ^ 2) := by
  change (if 0 < n then Real.exp ((n : ℝ) ^ 2)
    else if n = 0 then 1 else Real.exp (-((n : ℝ) ^ 2))) = _
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h1 : ¬ (0 < n) := by omega
    have h2 : n ≠ 0 := by omega
    simp [h1, h2, intSign_of_neg hn]
  · simp
  · simp [hn, intSign_of_pos hn]

/-- Cubic exponential discrete growth rate `c(n) = exp (n^3)`. -/
noncomputable def cubicExpGrowthRate : DiscreteGrowthRate where
  toFun n := Real.exp ((n : ℝ) ^ 3)
  pos _ := Real.exp_pos _
  mono k m hkm := Real.exp_le_exp.mpr <|
    ((Odd.strictMono_pow (by decide : Odd 3)).monotone) (Int.cast_le.mpr hkm)
  map_zero := by simp
  tendsto_atTop := Real.tendsto_exp_atTop.comp <|
    (Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_int_cast_real_atTop
  tendsto_atBot := by
    have hpow : Tendsto (fun n : ℤ ↦ (-(n : ℝ)) ^ 3) atBot atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_neg_int_cast_real_atBot
    have hcube : Tendsto (fun n : ℤ ↦ (n : ℝ) ^ 3) atBot atBot := by
      refine (tendsto_neg_atTop_atBot.comp hpow).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    exact Real.tendsto_exp_atBot.comp hcube

@[simp, grind =]
lemma cubicExpGrowthRate_apply (n : ℤ) :
    cubicExpGrowthRate n = Real.exp ((n : ℝ) ^ 3) := by rfl

/-! ### Uniform, nonuniform, and slow nonuniform $\mu$-dichotomies -/

/-- Forward and backward `μ`-dichotomy norm estimates with invariant projector `P`, constant `K`,
and exponents `(α, β, θ, ν)`. -/
def HasDichotomyBounds {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (K α β θ ν : ℝ) : Prop :=
  IsInvariantProjector A P ∧ 1 ≤ K ∧
    (∀ k n : ℤ, n ≤ k →
      ‖fwdEvol A k n * P n‖ ≤ K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) ∧
    (∀ k n : ℤ, k ≤ n →
      ‖bwdComplEvol A P k n‖ ≤ K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν))

lemma hasDichotomyBounds_def {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (K α β θ ν : ℝ) :
    HasDichotomyBounds μ A P K α β θ ν =
      (IsInvariantProjector A P ∧ 1 ≤ K ∧
        (∀ k n : ℤ, n ≤ k →
          ‖fwdEvol A k n * P n‖ ≤ K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) ∧
        (∀ k n : ℤ, k ≤ n →
          ‖bwdComplEvol A P k n‖ ≤ K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν))) := by rfl

/-- For nonsingular `A`, `HasDichotomyBounds` rewrites in terms of `evolOp A k n * P n` and
`evolOp A k n * (1 - P n)`. -/
lemma hasDichotomyBounds_iff_evolOp {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i : ℤ, IsUnit (A i))
    {K α β θ ν : ℝ} :
    HasDichotomyBounds μ A P K α β θ ν ↔
      IsInvariantProjector A P ∧ 1 ≤ K ∧
        (∀ k n : ℤ, n ≤ k →
          ‖evolOp A k n * P n‖ ≤ K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) ∧
        (∀ k n : ℤ, k ≤ n →
          ‖evolOp A k n * (1 - P n)‖ ≤ K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) := by
  rw [hasDichotomyBounds_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun k n ↦ imp_congr_right fun hnk ↦ ?_
    rw [evolOp_of_le A hnk]
  · refine forall₂_congr fun k n ↦ imp_congr_right fun _ ↦ ?_
    rw [bwdComplEvol_eq_evolOp_mul_sub hA]

@[simp, grind =]
lemma hasDichotomyBounds_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {K α β θ ν : ℝ} :
    HasDichotomyBounds μ A P K α β θ ν ↔
      IsInvariantProjector A P ∧ 1 ≤ K ∧
        (∀ k n : ℤ, n ≤ k →
          ‖fwdEvol A k n * P n‖ ≤ K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) ∧
        (∀ k n : ℤ, k ≤ n →
          ‖bwdComplEvol A P k n‖ ≤ K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a slow nonuniform `μ`-dichotomy (`sNμD`) with parameters
`(P; α, β, θ, ν)`. -/
def AdmitsSNMuDWith {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (α β θ ν : ℝ) : Prop :=
  α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ ∃ K : ℝ, HasDichotomyBounds μ A P K α β θ ν

@[simp, grind =]
lemma admitsSNMuDWith_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β θ ν : ℝ} :
    AdmitsSNMuDWith μ A P α β θ ν ↔
      α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ ∃ K : ℝ, HasDichotomyBounds μ A P K α β θ ν := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a slow nonuniform `μ`-dichotomy (`sNμD`) with invariant
projector `P`. -/
def AdmitsSNMuDProj {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ α β θ ν : ℝ, AdmitsSNMuDWith μ A P α β θ ν

@[simp, grind =]
lemma admitsSNMuDProj_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    AdmitsSNMuDProj μ A P ↔ ∃ α β θ ν : ℝ, AdmitsSNMuDWith μ A P α β θ ν := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a slow nonuniform `μ`-dichotomy (`sNμD`). -/
def AdmitsSNMuD {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ A P

@[simp, grind =]
lemma admitsSNMuD_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    AdmitsSNMuD μ A ↔ ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ A P := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a nonuniform `μ`-dichotomy (`NμD`) with parameters
`(P; α, β, θ, ν)` satisfying `α + θ < 0` and `0 < β - ν`. -/
def AdmitsNMuDWith {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (α β θ ν : ℝ) : Prop :=
  α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ α + θ < 0 ∧ 0 < β - ν ∧
    ∃ K : ℝ, HasDichotomyBounds μ A P K α β θ ν

@[simp, grind =]
lemma admitsNMuDWith_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β θ ν : ℝ} :
    AdmitsNMuDWith μ A P α β θ ν ↔
      α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ α + θ < 0 ∧ 0 < β - ν ∧
        ∃ K : ℝ, HasDichotomyBounds μ A P K α β θ ν := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a nonuniform `μ`-dichotomy (`NμD`) with invariant
projector `P`. -/
def AdmitsNMuDProj {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ α β θ ν : ℝ, AdmitsNMuDWith μ A P α β θ ν

@[simp, grind =]
lemma admitsNMuDProj_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    AdmitsNMuDProj μ A P ↔ ∃ α β θ ν : ℝ, AdmitsNMuDWith μ A P α β θ ν := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a nonuniform `μ`-dichotomy (`NμD`). -/
def AdmitsNMuD {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsNMuDProj μ A P

@[simp, grind =]
lemma admitsNMuD_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    AdmitsNMuD μ A ↔ ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsNMuDProj μ A P := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a uniform `μ`-dichotomy (`μD`) with parameters
`(P; α, β)` (`θ = 0` and `ν = 0`). -/
def AdmitsMuDWith {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (α β : ℝ) : Prop :=
  α < 0 ∧ 0 < β ∧ ∃ K : ℝ, HasDichotomyBounds μ A P K α β 0 0

@[simp, grind =]
lemma admitsMuDWith_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β : ℝ} :
    AdmitsMuDWith μ A P α β ↔ α < 0 ∧ 0 < β ∧ ∃ K : ℝ, HasDichotomyBounds μ A P K α β 0 0 := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a uniform `μ`-dichotomy (`μD`) with invariant
projector `P`. -/
def AdmitsMuDProj {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ α β : ℝ, AdmitsMuDWith μ A P α β

@[simp, grind =]
lemma admitsMuDProj_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    AdmitsMuDProj μ A P ↔ ∃ α β : ℝ, AdmitsMuDWith μ A P α β := by rfl

/-- System `x(k + 1) = A(k) x(k)` admits a uniform `μ`-dichotomy (`μD`). -/
def AdmitsMuD {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsMuDProj μ A P

@[simp, grind =]
lemma admitsMuD_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    AdmitsMuD μ A ↔ ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsMuDProj μ A P := by rfl

/-- Every uniform `μ`-dichotomy with parameters `(P; α, β)` is a nonuniform `μ`-dichotomy with
parameters `(P; α, β, 0, 0)`. -/
theorem AdmitsMuDWith.to_admitsNMuDWith {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β : ℝ}
    (h : AdmitsMuDWith μ A P α β) :
    AdmitsNMuDWith μ A P α β 0 0 := by
  rcases h with ⟨hα, hβ, K, hK⟩
  exact ⟨hα, hβ, le_rfl, le_rfl, by linarith, by linarith, K, hK⟩

/-- Every nonuniform `μ`-dichotomy with parameters `(P; α, β, θ, ν)` is a slow nonuniform
`μ`-dichotomy with the same parameters. -/
theorem AdmitsNMuDWith.to_admitsSNMuDWith {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β θ ν : ℝ}
    (h : AdmitsNMuDWith μ A P α β θ ν) :
    AdmitsSNMuDWith μ A P α β θ ν := by
  rcases h with ⟨hα, hβ, hθ, hν, _, _, K, hK⟩
  exact ⟨hα, hβ, hθ, hν, K, hK⟩

theorem AdmitsMuDProj.to_admitsNMuDProj {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsMuDProj μ A P) :
    AdmitsNMuDProj μ A P := by
  rcases h with ⟨α, β, h⟩
  exact ⟨α, β, 0, 0, h.to_admitsNMuDWith⟩

theorem AdmitsNMuDProj.to_admitsSNMuDProj {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsNMuDProj μ A P) :
    AdmitsSNMuDProj μ A P := by
  rcases h with ⟨α, β, θ, ν, h⟩
  exact ⟨α, β, θ, ν, h.to_admitsSNMuDWith⟩

theorem AdmitsMuD.to_admitsNMuD {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsMuD μ A) :
    AdmitsNMuD μ A := by
  rcases h with ⟨P, hP⟩
  exact ⟨P, hP.to_admitsNMuDProj⟩

theorem AdmitsNMuD.to_admitsSNMuD {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsNMuD μ A) :
    AdmitsSNMuD μ A := by
  rcases h with ⟨P, hP⟩
  exact ⟨P, hP.to_admitsSNMuDProj⟩

lemma AdmitsSNMuDProj.isInvariantProjector {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsSNMuDProj μ A P) :
    IsInvariantProjector A P := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hK⟩
  exact hK.1

/-- Identity-projector constructor `(Id; α, *, θ, *)` for `HasDichotomyBounds`: when `P = 1`, any
`β, ν : ℝ` satisfy the backward estimate trivially because `bwdComplEvol A (fun _ ↦ 1) k n = 0`. -/
lemma hasDichotomyBounds_one_of_fwd {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {K α θ : ℝ} (hK : 1 ≤ K)
    (hfwd : ∀ k n : ℤ, n ≤ k →
      ‖fwdEvol A k n‖ ≤ K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ))
    (β ν : ℝ) :
    HasDichotomyBounds μ A (fun _ ↦ 1) K α β θ ν := by
  have hP := isInvariantProjector_one A
  refine ⟨hP, hK, fun k n hnk ↦ by simpa only [mul_one] using hfwd k n hnk, fun k n hkn ↦ ?_⟩
  have hbwd : bwdComplEvol A (fun _ ↦ 1) k n = 0 := by
    have hmul := hP.mul_bwdComplEvol hkn
    simpa only [one_mul] using hmul
  rw [hbwd, norm_zero]
  exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) β))
    (Real.rpow_nonneg (μ.nonneg n) _)

/-- Zero-projector constructor `(0; *, β, *, ν)` for `HasDichotomyBounds` on nonsingular `A`. -/
lemma hasDichotomyBounds_zero_of_bwd {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i : ℤ, IsUnit (A i))
    {K β ν : ℝ} (hK : 1 ≤ K)
    (hbwd : ∀ k n : ℤ, k ≤ n →
      ‖evolOp A k n‖ ≤ K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν))
    (α θ : ℝ) :
    HasDichotomyBounds μ A (fun _ ↦ 0) K α β θ ν := by
  refine ⟨isInvariantProjector_zero_of_isUnit hA, hK, fun k n _ ↦ ?_, fun k n hkn ↦ ?_⟩
  · rw [mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) α))
      (Real.rpow_nonneg (μ.nonneg n) _)
  · rw [bwdComplEvol_eq_evolOp_mul_sub hA, sub_zero, mul_one]
    exact hbwd k n hkn

/-- Equivalence between additive symmetric exponential dichotomy bounds (`α < 0`, `β = -α`,
`θ = ν ≥ 0`) for `expGrowthRate` and traditional multiplicative bounds `a ∈ (0, 1)`, `ε ≥ 1`
via `a = exp α` and `ε = exp θ`. -/
theorem expGrowthRate_dichotomyBounds_iff_multiplicative {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {K α θ : ℝ} (hα : α < 0) (hθ : 0 ≤ θ) :
    HasDichotomyBounds expGrowthRate A P K α (-α) θ θ ↔
      let a := Real.exp α
      let ε := Real.exp θ
      0 < a ∧ a < 1 ∧ 1 ≤ ε ∧ IsInvariantProjector A P ∧ 1 ≤ K ∧
        (∀ k n : ℤ, n ≤ k →
          ‖fwdEvol A k n * P n‖ ≤ K * a ^ (k - n) * ε ^ n.natAbs) ∧
        (∀ k n : ℤ, k ≤ n →
          ‖bwdComplEvol A P k n‖ ≤ K * (1 / a) ^ (k - n) * ε ^ n.natAbs) := by
  have ha0 : 0 < Real.exp α := Real.exp_pos α
  have ha1 : Real.exp α < 1 := Real.exp_lt_one_iff.mpr hα
  have hε1 : 1 ≤ Real.exp θ := Real.one_le_exp hθ
  have hpow_a : ∀ k n : ℤ,
      (expGrowthRate k / expGrowthRate n) ^ α = (Real.exp α) ^ (k - n) := by
    intro k n
    rw [expGrowthRate_div_rpow, ← Real.rpow_intCast, ← Real.exp_mul, Int.cast_sub]
  have hpow_inva : ∀ k n : ℤ,
      (expGrowthRate k / expGrowthRate n) ^ (-α) = (1 / Real.exp α) ^ (k - n) := by
    intro k n
    rw [one_div, ← Real.exp_neg, expGrowthRate_div_rpow, ← Real.rpow_intCast,
      ← Real.exp_mul, Int.cast_sub]
  have hpow_ε : ∀ n : ℤ,
      (expGrowthRate n) ^ (intSign n * θ) = (Real.exp θ) ^ n.natAbs := by
    intro n
    rw [expGrowthRate_rpow_intSign, ← Real.exp_nat_mul]
    congr 1
    have habs : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    rw [habs, mul_comm]
  dsimp only
  rw [hasDichotomyBounds_def]
  constructor
  · rintro ⟨hP, hK, hfwd, hbwd⟩
    refine ⟨ha0, ha1, hε1, hP, hK, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
    · simpa only [hpow_a, hpow_ε] using hfwd k n hnk
    · simpa only [hpow_inva, hpow_ε] using hbwd k n hkn
  · rintro ⟨_, _, _, hP, hK, hfwd, hbwd⟩
    refine ⟨hP, hK, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
    · simpa only [← hpow_a, ← hpow_ε] using hfwd k n hnk
    · simpa only [← hpow_inva, ← hpow_ε] using hbwd k n hkn

/-- Strict inclusion of the Chu–Liao–Siegmund–Xia–Zhu parameter cone `α + 2θ < 0` inside the
`NμD` parameter cone `α + θ < 0` on `(-∞, 0) × [0, +∞)`. -/
theorem chu_parameter_cone_ssubset :
    {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2 ∧ p.1 + 2 * p.2 < 0} ⊂
      {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < 0} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, ?_⟩
  · rcases hp with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by linarith⟩
  · intro heq
    have hmem : ((-3 : ℝ), (2 : ℝ)) ∈
        {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < 0} := by
      change (-3 : ℝ) < 0 ∧ (0 : ℝ) ≤ 2 ∧ (-3 : ℝ) + 2 < 0
      norm_num
    rw [← heq] at hmem
    change (-3 : ℝ) < 0 ∧ (0 : ℝ) ≤ 2 ∧ (-3 : ℝ) + 2 * 2 < 0 at hmem
    linarith

/-! ### Scalar $1 \times 1$ matrix system helpers -/

/-- Embeds a scalar sequence `a : ℤ → ℝ` as a `1 × 1` matrix system
`n ↦ Matrix.diagonal (fun _ ↦ a n)` on `EuclideanSpace ℝ (Fin 1)`. -/
def scalarSystem (a : ℤ → ℝ) (n : ℤ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ ↦ a n)

@[simp, grind =]
lemma scalarSystem_apply (a : ℤ → ℝ) (n : ℤ) :
    scalarSystem a n = Matrix.diagonal (fun _ ↦ a n) := by rfl

private lemma toEuclideanLin_diagonal_fin_one_apply (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ c)) v = c • v := by
  rw [← Matrix.toEuclideanCLM_apply]
  ext i
  fin_cases i
  simp

lemma toEuclideanLin_scalarSystem_apply (a : ℤ → ℝ) (n : ℤ) (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (scalarSystem a n) v = (a n) • v := by
  rw [scalarSystem_apply, toEuclideanLin_diagonal_fin_one_apply]

lemma norm_scalarSystem (a : ℤ → ℝ) (n : ℤ) :
    ‖scalarSystem a n‖ = |a n| := by
  rw [scalarSystem_apply, Matrix.l2_opNorm_diagonal]
  simp [pi_norm_const]

lemma isUnit_scalarSystem {a : ℤ → ℝ} {n : ℤ} (hn : a n ≠ 0) :
    IsUnit (scalarSystem a n) := by
  rw [scalarSystem_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  simp [hn]

lemma scalarSystem_inv {a : ℤ → ℝ} {n : ℤ} (hn : a n ≠ 0) :
    (scalarSystem a n)⁻¹ = scalarSystem (fun m ↦ (a m)⁻¹) n := by
  have hdet : IsUnit (scalarSystem a n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_scalarSystem hn)
  have hmul : scalarSystem a n * scalarSystem (fun m ↦ (a m)⁻¹) n = 1 := by
    rw [scalarSystem_apply, scalarSystem_apply, Matrix.diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ hn]
  calc (scalarSystem a n)⁻¹
      = (scalarSystem a n)⁻¹ * (scalarSystem a n * scalarSystem (fun m ↦ (a m)⁻¹) n) := by
          rw [hmul, mul_one]
    _ = scalarSystem (fun m ↦ (a m)⁻¹) n := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Classification of invariant projectors of any `1 × 1` system: every invariant projector on
`Fin 1` is constantly `1` or constantly `0`. -/
theorem eq_one_or_eq_zero_of_isInvariantProjector_fin_one
    {A P : ℤ → Matrix (Fin 1) (Fin 1) ℝ} (hP : IsInvariantProjector A P) :
    P = (fun _ ↦ 1) ∨ P = (fun _ ↦ 0) := by
  have h01 : ∀ n : ℤ, P n = 0 ∨ P n = 1 := by
    intro n
    have hidem := congrFun (congrFun (hP.idem n) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at hidem
    have hmul : P n 0 0 * (P n 0 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · left
      ext i j
      fin_cases i
      fin_cases j
      exact h0
    · right
      have hval : P n 0 0 = 1 := by linarith
      ext i j
      fin_cases i
      fin_cases j
      simpa using hval
  have hrank1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by simp
  have hrank0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).rank = 0 := by simp
  rcases h01 0 with h0 | h1
  · right
    ext n : 1
    rcases h01 n with hn0 | hn1
    · exact hn0
    · have hr := hP.rank_eq n 0
      rw [hn1, h0, hrank1, hrank0] at hr
      omega
  · left
    ext n : 1
    rcases h01 n with hn0 | hn1
    · have hr := hP.rank_eq n 0
      rw [hn0, h1, hrank0, hrank1] at hr
      omega
    · exact hn1

end Papers.arxiv_2501_04676
