module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2507_00747.PedagogicalSystem

/-!
# Relative Coefficient Error, Agnostic Ill-Conditioning, and 9-Point Vandermonde Witness

Formalization of the relative Frobenius coefficient error (`relCoeffError`), universal rank
deficiency and $O(\delta^{-4})$ ill-conditioning of the manifold-agnostic library on the 2D
pedagogical system, and the 9-point Vandermonde joint non-vacuity witness (Sections 3.2, 4.1, 5.1)
of Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`).

## Main declarations

- `relCoeffError`, `relCoeffError_def`, `relCoeffError_nonneg`, `relCoeffError_self`,
  `relCoeffError_zero_right`, `relCoeffError_eq_zero_iff`, `relCoeffError_smul`.
- `toyAgnosticQuadratic_rank_deficient`, `toyAgnosticQuadraticNoBias_rank_deficient`,
  `toyAgnosticQuartic_near_null_vector`, `toyAgnosticQuartic_minSingularValue_le`,
  `toyAgnosticQuartic_cond_lower_bound`, `toyNodes`, `toyScaledNodes`,
  `toyDegEightExponentsEquiv`, `manifoldAwareMatrix_submatrix_eq_vandermonde`,
  `isUnit_manifoldAwareMatrix_vandermonde`, `toyAgnosticQuartic_minSingularValue_pos_of_injective`,
  `toySystem_scaled_nonvacuity_witness`, `toySystem_joint_nonvacuity_witness`.

Source: `manuscript_arxiv.tex` (`arXiv:2507.00747v1`, 2025-07-01),
Sections 3.2, 4.1, and 5.1.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

section RelCoeffSection
open Matrix

section RelCoeffError

open scoped Matrix.Norms.Frobenius

variable {l k : Type*} [Fintype l] [Fintype k]

/-- Relative Frobenius coefficient identification error
$e_{\Xi} = \|\Xi - \Xi_{\mathrm{true}}\|_F / \|\Xi_{\mathrm{true}}\|_F$
(evaluating to `0` by totalized division when `Ξ_true = 0`). -/
noncomputable def relCoeffError (Ξ Ξ_true : Matrix l k ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖Ξ - Ξ_true‖ / ‖Ξ_true‖

/-- Definitional expansion of `relCoeffError`. -/
theorem relCoeffError_def (Ξ Ξ_true : Matrix l k ℝ) :
    relCoeffError Ξ Ξ_true = ‖Ξ - Ξ_true‖ / ‖Ξ_true‖ := rfl

/-- Unconditional nonnegativity of `relCoeffError`. -/
theorem relCoeffError_nonneg (Ξ Ξ_true : Matrix l k ℝ) : 0 ≤ relCoeffError Ξ Ξ_true :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The relative coefficient error between a matrix and itself is `0`. -/
@[simp, grind =]
theorem relCoeffError_self (Ξ : Matrix l k ℝ) : relCoeffError Ξ Ξ = 0 := by simp [relCoeffError_def]

/-- Totalized-value guard: when `Ξ_true = 0`, `relCoeffError Ξ 0 = 0`. -/
@[simp, grind =]
theorem relCoeffError_zero_right (Ξ : Matrix l k ℝ) : relCoeffError Ξ 0 = 0 := by
  simp [relCoeffError_def]

/-- Exact-recovery characterization: when `Ξ_true ≠ 0`, `relCoeffError Ξ Ξ_true = 0` iff
`Ξ = Ξ_true`. -/
theorem relCoeffError_eq_zero_iff {Ξ Ξ_true : Matrix l k ℝ} (hΞ : Ξ_true ≠ 0) :
    relCoeffError Ξ Ξ_true = 0 ↔ Ξ = Ξ_true := by
  rw [relCoeffError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact or_iff_left hΞ

/-- Nonzero scalar scaling invariance of `relCoeffError`. -/
theorem relCoeffError_smul {c : ℝ} (hc : c ≠ 0) (Ξ Ξ_true : Matrix l k ℝ) :
    relCoeffError (c • Ξ) (c • Ξ_true) = relCoeffError Ξ Ξ_true := by
  rw [relCoeffError_def, relCoeffError_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end RelCoeffError

end RelCoeffSection

section AgnosticCondSection
open Dynamics Filter Topology
open scoped ContDiff Matrix

private lemma finOne_sum_finsupp_eq (α : Fin 1 ⊕ Fin 1 →₀ ℕ) :
    α = Finsupp.single (Sum.inl (0 : Fin 1)) (α (Sum.inl 0)) +
      Finsupp.single (Sum.inr (0 : Fin 1)) (α (Sum.inr 0)) := by
  ext (i | i) <;> fin_cases i <;> simp

private lemma toyManifoldPoly_eq_C_mul :
    toyManifoldPoly = MvPolynomial.C (1 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 / 45 : ℝ) * MvPolynomial.X 0 ^ 4 := by
  rw [toyManifoldPoly_def, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]

private lemma toyManifoldPoly_mul_X :
    MvPolynomial.X (0 : Fin 1) * toyManifoldPoly =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 3) (1 / 3 : ℝ) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 5) (2 / 45 : ℝ) := by
  rw [toyManifoldPoly_eq_C_mul]; simp only [← MvPolynomial.C_mul_X_pow_eq_monomial]; ring

private lemma toyManifoldPoly_sq :
    toyManifoldPoly ^ 2 =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 4) (1 / 9 : ℝ) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 6) (4 / 135 : ℝ) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 8) (4 / 2025 : ℝ) := by
  rw [toyManifoldPoly_eq_C_mul]
  have hsq : (MvPolynomial.C (1 / 3 : ℝ) * MvPolynomial.X (0 : Fin 1) ^ 2 +
        MvPolynomial.C (2 / 45 : ℝ) * MvPolynomial.X 0 ^ 4) ^ 2 =
      MvPolynomial.C ((1 / 3 : ℝ) ^ 2) * MvPolynomial.X 0 ^ 4 +
        MvPolynomial.C (2 * (1 / 3 : ℝ) * (2 / 45 : ℝ)) * MvPolynomial.X 0 ^ 6 +
        MvPolynomial.C ((2 / 45 : ℝ) ^ 2) * MvPolynomial.X 0 ^ 8 := by
    simp only [map_pow, map_mul, map_ofNat]; ring
  rw [hsq]; norm_num; simp only [← MvPolynomial.C_mul_X_pow_eq_monomial]


section AgnosticIllConditioning

/-- **Quadratic truncation rank deficiency**: when fast snapshots follow $y_j = x_j^2 / 3$, the
degree-`2` manifold-agnostic matrix $\Theta_z$ has `minSingularValue = 0` and
`(Θ_zᵀ * Θ_z).det = 0`. -/
theorem toyAgnosticQuadratic_rank_deficient {m : ℕ} (x_pts : Fin m → Fin 1 → ℝ) :
    let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3
    let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
    ∃ c : denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 → ℝ,
      c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 := by
  have hy : (fun j (r : Fin 1) ↦ MvPolynomial.eval (x_pts j) toyManifoldQuadraticPoly) =
      fun j (_ : Fin 1) ↦ (x_pts j 0) ^ 2 / 3 := by
    ext j _; exact eval_toyManifoldQuadraticPoly (x_pts j)
  simpa only [← hy] using
    manifoldAgnosticMatrix_rank_deficient_on_manifold (n_x := 1) (n_y := 1) (d_z := 2)
      (h := fun _ ↦ toyManifoldQuadraticPoly) (by decide)
      ⟨0, totalDegree_toyManifoldQuadraticPoly.le⟩ x_pts

/-- **Bias-free quadratic truncation rank deficiency** for `manifoldAgnosticMatrixNoBias`. -/
theorem toyAgnosticQuadraticNoBias_rank_deficient {m : ℕ} (x_pts : Fin m → Fin 1 → ℝ) :
    let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3
    let Θ_z := manifoldAgnosticMatrixNoBias 2 x_pts y_pts
    ∃ c : denseMonomialExponentsNoBias (Fin 1 ⊕ Fin 1) 2 → ℝ,
      c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 := by
  have hy : (fun j (r : Fin 1) ↦ MvPolynomial.eval (x_pts j) toyManifoldQuadraticPoly) =
      fun j (_ : Fin 1) ↦ (x_pts j 0) ^ 2 / 3 := by
    ext j _; exact eval_toyManifoldQuadraticPoly (x_pts j)
  simpa only [← hy] using
    manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold (n_x := 1) (n_y := 1) (d_z := 2)
      (h := fun _ ↦ toyManifoldQuadraticPoly) (by decide)
      ⟨0, totalDegree_toyManifoldQuadraticPoly.le, coeff_zero_toyManifoldQuadraticPoly⟩ x_pts

private noncomputable def toyNearNullFun :
    denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 → ℝ := fun α ↦
  if α.1 = Finsupp.single (Sum.inr (0 : Fin 1)) 1 then 1
  else if α.1 = Finsupp.single (Sum.inl (0 : Fin 1)) 2 then -(1 / 3 : ℝ) else 0

private lemma toyNearNull_mem_exponents :
    Finsupp.single (Sum.inr (0 : Fin 1)) 1 ∈
        denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 ∧
      Finsupp.single (Sum.inl (0 : Fin 1)) 2 ∈
        denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 := by
  rw [mem_denseMonomialExponents, mem_denseMonomialExponents]; simp

private lemma toyNearNull_ne_exponents :
    Finsupp.single (Sum.inr (0 : Fin 1)) 1 ≠ Finsupp.single (Sum.inl (0 : Fin 1)) 2 := by
  intro heq
  have h := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ ↦ f (Sum.inr (0 : Fin 1))) heq
  simp at h

private lemma toyNearNull_norm_sq :
    ‖(WithLp.toLp 2 toyNearNullFun :
      EuclideanSpace ℝ (denseMonomialExponents (Fin 1 ⊕ Fin 1) 2))‖ =
      Real.sqrt (10 / 9) := by
  classical
  let S := denseMonomialExponents (Fin 1 ⊕ Fin 1) 2
  let αy : S := ⟨Finsupp.single (Sum.inr 0) 1, toyNearNull_mem_exponents.1⟩
  let αx : S := ⟨Finsupp.single (Sum.inl 0) 2, toyNearNull_mem_exponents.2⟩
  have hne : αy ≠ αx := fun h ↦ toyNearNull_ne_exponents (congrArg Subtype.val h)
  rw [EuclideanSpace.norm_eq]
  have hsplit : ∀ α : S, ‖toyNearNullFun α‖ ^ 2 =
      (if α = αy then (1 : ℝ) else 0) + (if α = αx then (1 / 9 : ℝ) else 0) := by
    intro α
    by_cases h1 : α = αy
    · subst h1; simp [toyNearNullFun, αy, hne]
    · by_cases h2 : α = αx
      · subst h2
        have h1' : αx.1 ≠ Finsupp.single (Sum.inr (0 : Fin 1)) 1 := toyNearNull_ne_exponents.symm
        simp only [toyNearNullFun, αx, h1, h1', ↓reduceIte]; norm_num
      · have h1' : α.1 ≠ Finsupp.single (Sum.inr (0 : Fin 1)) 1 :=
          fun heq ↦ h1 (Subtype.ext heq)
        have h2' : α.1 ≠ Finsupp.single (Sum.inl (0 : Fin 1)) 2 :=
          fun heq ↦ h2 (Subtype.ext heq)
        simp [toyNearNullFun, h1, h2, h1', h2']
  have hsum : (∑ α : S, ‖toyNearNullFun α‖ ^ 2) = 10 / 9 := by
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  rw [hsum]

private lemma toyAgnosticQuartic_mulVec_nearNull {m : ℕ} (x_pts : Fin m → Fin 1 → ℝ) (j : Fin m) :
    let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
    (manifoldAgnosticMatrix 2 x_pts y_pts *ᵥ toyNearNullFun) j =
      (2 / 45 : ℝ) * (x_pts j 0) ^ 4 := by
  classical
  let S := denseMonomialExponents (Fin 1 ⊕ Fin 1) 2
  let αy : S := ⟨Finsupp.single (Sum.inr 0) 1, toyNearNull_mem_exponents.1⟩
  let αx : S := ⟨Finsupp.single (Sum.inl 0) 2, toyNearNull_mem_exponents.2⟩
  have hne : αy ≠ αx := fun h ↦ toyNearNull_ne_exponents (congrArg Subtype.val h)
  let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
  have hterm : ∀ α : S, (manifoldAgnosticMatrix 2 x_pts y_pts) j α * toyNearNullFun α =
      (if α = αy then y_pts j 0 else 0) +
        (if α = αx then -(1 / 3 : ℝ) * (x_pts j 0) ^ 2 else 0) := by
    intro α; rw [manifoldAgnosticMatrix_apply]
    by_cases h1 : α = αy
    · subst h1; simp only [toyNearNullFun, αy, ite_true, ite_false, hne, mul_one, add_zero]
      simp [← MvPolynomial.X_pow_eq_monomial]
    · by_cases h2 : α = αx
      · subst h2
        have h1' : αx.1 ≠ Finsupp.single (Sum.inr (0 : Fin 1)) 1 := toyNearNull_ne_exponents.symm
        simp only [toyNearNullFun, αx, h1, h1', ↓reduceIte, zero_add]
        simp [← MvPolynomial.X_pow_eq_monomial, mul_comm]
      · have h1' : α.1 ≠ Finsupp.single (Sum.inr (0 : Fin 1)) 1 :=
          fun heq ↦ h1 (Subtype.ext heq)
        have h2' : α.1 ≠ Finsupp.single (Sum.inl (0 : Fin 1)) 2 :=
          fun heq ↦ h2 (Subtype.ext heq)
        simp [toyNearNullFun, h1, h2, h1', h2']
  change ∑ α : S, (manifoldAgnosticMatrix 2 x_pts y_pts) j α * toyNearNullFun α = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [y_pts]; ring

/-- **Near-null vector for quartic manifold snapshots (Section `5.1`)**: for snapshots
`x_pts : Fin m → Fin 1 → ℝ` with `∀ j, |x_pts j 0| ≤ δ` (`0 < δ`) and
$y_j = x_j^2/3 + 2x_j^4/45$, $\Theta_z$ admits a nonzero vector `c` supported at `{y₀, x₀²}` with
`‖c‖ ≥ 1` and `‖Θ_z.toEuclideanLin c‖ ≤ (2 / 45 * Real.sqrt m * δ ^ 4) * ‖c‖`. -/
theorem toyAgnosticQuartic_near_null_vector {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x_pts : Fin m → Fin 1 → ℝ) (hx : ∀ j, |x_pts j 0| ≤ δ) :
    let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
    let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
    ∃ c : EuclideanSpace ℝ (denseMonomialExponents (Fin 1 ⊕ Fin 1) 2),
      c ≠ 0 ∧ 1 ≤ ‖c‖ ∧
      (∀ α, c.ofLp α ≠ 0 →
        α.1 = Finsupp.single (Sum.inr (0 : Fin 1)) 1 ∨
          α.1 = Finsupp.single (Sum.inl (0 : Fin 1)) 2) ∧
      ‖Θ_z.toEuclideanLin c‖ ≤ 2 / 45 * Real.sqrt m * δ ^ 4 ∧
      ‖Θ_z.toEuclideanLin c‖ ≤ (2 / 45 * Real.sqrt m * δ ^ 4) * ‖c‖ := by
  let S := denseMonomialExponents (Fin 1 ⊕ Fin 1) 2
  let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
  let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
  let c : EuclideanSpace ℝ S := WithLp.toLp 2 toyNearNullFun
  have hc_ge : 1 ≤ ‖c‖ := by
    rw [show ‖c‖ = Real.sqrt (10 / 9) from toyNearNull_norm_sq]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hcne : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_ge; linarith
  have hsupp : ∀ α : S, c.ofLp α ≠ 0 →
      α.1 = Finsupp.single (Sum.inr (0 : Fin 1)) 1 ∨
        α.1 = Finsupp.single (Sum.inl (0 : Fin 1)) 2 := by
    intro α hα; by_contra hnot; push Not at hnot; apply hα
    change toyNearNullFun α = 0; simp [toyNearNullFun, hnot.1, hnot.2]
  have hlin_norm : ‖Θ_z.toEuclideanLin c‖ ≤ 2 / 45 * Real.sqrt m * δ ^ 4 := by
    have hterm_le : ∀ j : Fin m,
        ‖(Θ_z.toEuclideanLin c).ofLp j‖ ^ 2 ≤ ((2 / 45 : ℝ) * δ ^ 4) ^ 2 := by
      intro j; change ‖(Θ_z *ᵥ toyNearNullFun) j‖ ^ 2 ≤ ((2 / 45 : ℝ) * δ ^ 4) ^ 2
      rw [toyAgnosticQuartic_mulVec_nearNull x_pts j, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 45), abs_pow]
      exact (sq_le_sq₀ (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) 4))
        (mul_nonneg (by norm_num) (pow_nonneg hδ.le 4))).mpr
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx j) 4) (by norm_num))
    have hsum_le : (∑ j : Fin m, ‖(Θ_z.toEuclideanLin c).ofLp j‖ ^ 2) ≤
        (m : ℝ) * ((2 / 45 : ℝ) * δ ^ 4) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc ‖Θ_z.toEuclideanLin c‖
        = Real.sqrt (∑ j : Fin m, ‖(Θ_z.toEuclideanLin c).ofLp j‖ ^ 2) :=
            EuclideanSpace.norm_eq (Θ_z.toEuclideanLin c)
      _ ≤ Real.sqrt ((m : ℝ) * ((2 / 45 : ℝ) * δ ^ 4) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt m * Real.sqrt (((2 / 45 : ℝ) * δ ^ 4) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg m) _
      _ = Real.sqrt m * ((2 / 45 : ℝ) * δ ^ 4) := by
            rw [Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg hδ.le 4))]
      _ = 2 / 45 * Real.sqrt m * δ ^ 4 := by ring
  exact ⟨c, hcne, hc_ge, hsupp, hlin_norm, hlin_norm.trans (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) (pow_nonneg hδ.le 4)) hc_ge)⟩

/-- **Explicit $O(\delta^4)$ minimum singular value upper bound (Section `5.1`)**. -/
theorem toyAgnosticQuartic_minSingularValue_le {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x_pts : Fin m → Fin 1 → ℝ) (hx : ∀ j, |x_pts j 0| ≤ δ) :
    let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
    (manifoldAgnosticMatrix 2 x_pts y_pts).minSingularValue ≤
      2 / 45 * Real.sqrt m * δ ^ 4 := by
  obtain ⟨c, hc, _, _, _, hle⟩ := toyAgnosticQuartic_near_null_vector hδ x_pts hx
  exact manifoldAgnosticMatrix_minSingularValue_le_of_approx hc hle

/-- **Explicit $\Omega(\delta^{-4})$ condition-number lower bound (Section `5.1`)**. -/
theorem toyAgnosticQuartic_cond_lower_bound {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x_pts : Fin m → Fin 1 → ℝ) (hx : ∀ j, |x_pts j 0| ≤ δ)
    (hσ : 0 < (manifoldAgnosticMatrix 2 x_pts
      (fun j (_ : Fin 1) ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45)).minSingularValue) :
    let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
    let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
    open scoped Matrix.Norms.L2Operator in
    1 ≤ m ∧ ‖Θ_z‖ / (2 / 45 * Real.sqrt m * δ ^ 4) ≤ Θ_z.l2CondNumberRect ∧
      45 / (2 * δ ^ 4) ≤ Θ_z.l2CondNumberRect := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hm : 1 ≤ m := by
    cases m with
    | zero =>
      obtain ⟨c, hc, _, _, _, _⟩ := toyAgnosticQuartic_near_null_vector hδ x_pts hx
      have hinj := ((manifoldAgnosticMatrix 2 x_pts (fun j (_ : Fin 1) ↦
        (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45)).minSingularValue_pos_iff.mp hσ).2
      exact False.elim (hc (hinj (by apply WithLp.ofLp_injective 2; ext j; exact j.elim0)))
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  let y_pts : Fin m → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
  let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
  obtain ⟨c, hc, _, _, _, hle⟩ := toyAgnosticQuartic_near_null_vector hδ x_pts hx
  have hε : 0 < 2 / 45 * Real.sqrt m * δ ^ 4 := by
    have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm); positivity
  have hcond := (manifoldAgnosticMatrix_cond_lower_bound_of_approx hσ hε hc hle).2
  let S := denseMonomialExponents (Fin 1 ⊕ Fin 1) 2
  let α₀ : S := ⟨0, zero_mem_denseMonomialExponents (Fin 1 ⊕ Fin 1) 2⟩
  let f₀ : S → ℝ := Pi.single α₀ (1 : ℝ)
  let e₀ : EuclideanSpace ℝ S := WithLp.toLp 2 f₀
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ α : S, ‖f₀ α‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single α₀]
      · simp [f₀]
      · intro α _ hα; simp [f₀, Pi.single_eq_of_ne hα]
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    change Real.sqrt (∑ α : S, ‖f₀ α‖ ^ 2) = 1
    rw [hsum, Real.sqrt_one]
  have hΘe₀_norm : ‖Θ_z.toEuclideanLin e₀‖ = Real.sqrt m := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ j : Fin m, (Θ_z.toEuclideanLin e₀).ofLp j = 1 := fun j ↦ by
      change (Θ_z *ᵥ f₀) j = 1; simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single α₀ (fun α _ hα ↦ by simp [f₀, hα])
        (fun hnot ↦ absurd (Finset.mem_univ α₀) hnot)]
      simp [Θ_z, manifoldAgnosticMatrix_apply, α₀, f₀]
    simp_rw [hcoord, norm_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hsqrt_le_norm : Real.sqrt m ≤ ‖Θ_z‖ := by
    have hb : ‖Θ_z.toEuclideanLin e₀‖ ≤ ‖Θ_z‖ * ‖e₀‖ := Θ_z.l2_opNorm_mulVec e₀
    rwa [hΘe₀_norm, he₀_norm, mul_one] at hb
  have hfrac_le : 45 / (2 * δ ^ 4) ≤ ‖Θ_z‖ / (2 / 45 * Real.sqrt m * δ ^ 4) := by
    have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
    rw [show 45 / (2 * δ ^ 4) = Real.sqrt m / (2 / 45 * Real.sqrt m * δ ^ 4) by
      field_simp [hsqrt_ne, hδ.ne']]
    exact div_le_div_of_nonneg_right hsqrt_le_norm hε.le
  exact ⟨hm, hcond, hfrac_le.trans hcond⟩

/-! #### Joint Intended-Domain Non-Vacuity (9-Point Vandermonde Check) -/

/-- Canonical 9-point intended-domain slow snapshot family $x_j = (j + 1) / 10 \in (0, 1)$. -/
noncomputable def toyNodes (j : Fin 9) (_ : Fin 1) : ℝ := ((j : ℕ) + 1 : ℝ) / 10

/-- Definitional formula for `toyNodes`. -/
theorem toyNodes_def : toyNodes = fun (j : Fin 9) (_ : Fin 1) ↦ ((j : ℕ) + 1 : ℝ) / 10 := rfl

/-- Pointwise evaluation of `toyNodes`. -/
@[simp, grind =] theorem toyNodes_apply (j : Fin 9) (i : Fin 1) :
    toyNodes j i = ((j : ℕ) + 1 : ℝ) / 10 := rfl

/-- Scaled 9-point snapshot family $x_j = \delta (j + 1) / 9$ inside $[0, \delta]$. -/
noncomputable def toyScaledNodes (δ : ℝ) (j : Fin 9) (_ : Fin 1) : ℝ :=
  δ * ((j : ℕ) + 1 : ℝ) / 9

/-- Definitional formula for `toyScaledNodes`. -/
theorem toyScaledNodes_def (δ : ℝ) :
    toyScaledNodes δ = fun (j : Fin 9) (_ : Fin 1) ↦ δ * ((j : ℕ) + 1 : ℝ) / 9 := rfl

/-- Pointwise evaluation of `toyScaledNodes`. -/
@[simp, grind =] theorem toyScaledNodes_apply (δ : ℝ) (j : Fin 9) (i : Fin 1) :
    toyScaledNodes δ j i = δ * ((j : ℕ) + 1 : ℝ) / 9 := rfl

/-- `toyNodes` coincides with `toyScaledNodes (9 / 10)`. -/
theorem toyNodes_eq_toyScaledNodes : toyNodes = toyScaledNodes (9 / 10) := by
  ext j i; simp only [toyNodes_apply, toyScaledNodes_apply]; ring

/-- Explicit bijection between `Fin 9` and `denseMonomialExponents (Fin 1) 8`. -/
noncomputable def toyDegEightExponentsEquiv :
    Fin 9 ≃ denseMonomialExponents (Fin 1) 8 where
  toFun k := ⟨Finsupp.single 0 k.1,
    mem_denseMonomialExponents.2 (by simpa using Nat.le_of_lt_succ k.2)⟩
  invFun α := ⟨α.1 0, Nat.lt_succ_of_le (by
    simpa [Finsupp.degree_eq_sum] using mem_denseMonomialExponents.1 α.2)⟩
  left_inv k := by ext; simp
  right_inv α := Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i; simp)

/-- Reindexing `manifoldAwareMatrix 8 x_pts` along `toyDegEightExponentsEquiv`
yields `Matrix.vandermonde (fun j ↦ x_pts j 0)`. -/
theorem manifoldAwareMatrix_submatrix_eq_vandermonde (x_pts : Fin 9 → Fin 1 → ℝ) :
    (manifoldAwareMatrix 8 x_pts).submatrix id toyDegEightExponentsEquiv =
      Matrix.vandermonde (fun j ↦ x_pts j 0) := by
  ext j k; simp [manifoldAwareMatrix_apply, toyDegEightExponentsEquiv,
    MvPolynomial.eval_monomial, Finsupp.prod_single_index]

/-- Whenever the 9 slow nodes `x_pts j 0` are pairwise distinct, the `9 × 9` reindexed dense
degree-`8` library matrix is nonsingular (`IsUnit`) via `Matrix.det_vandermonde`, has invertible
Gram matrix, and satisfies `0 < (manifoldAwareMatrix 8 x_pts).minSingularValue`. -/
theorem isUnit_manifoldAwareMatrix_vandermonde {x_pts : Fin 9 → Fin 1 → ℝ}
    (hx : Function.Injective (fun j ↦ x_pts j 0)) :
    IsUnit ((manifoldAwareMatrix 8 x_pts).submatrix id toyDegEightExponentsEquiv) ∧
      0 < (manifoldAwareMatrix 8 x_pts).minSingularValue ∧
      IsUnit ((manifoldAwareMatrix 8 x_pts)ᵀ * manifoldAwareMatrix 8 x_pts) := by
  let V := (manifoldAwareMatrix 8 x_pts).submatrix id toyDegEightExponentsEquiv
  have hdet_ne : V.det ≠ 0 := by
    dsimp only [V]
    rw [manifoldAwareMatrix_submatrix_eq_vandermonde x_pts, Matrix.det_vandermonde,
      Finset.prod_ne_zero_iff]
    intro i _; rw [Finset.prod_ne_zero_iff]
    intro j hj; exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (hx heq)
  have hunitV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hdet_ne.isUnit
  have hmin : 0 < (manifoldAwareMatrix 8 x_pts).minSingularValue := by
    rw [(manifoldAwareMatrix 8 x_pts).minSingularValue_pos_iff]
    refine ⟨⟨toyDegEightExponentsEquiv 0⟩, fun u v huv ↦ ?_⟩
    have hmul0 : manifoldAwareMatrix 8 x_pts *ᵥ (u.ofLp - v.ofLp) = 0 :=
      congrArg WithLp.ofLp (by rw [map_sub, huv, sub_self] :
        (manifoldAwareMatrix 8 x_pts).toEuclideanLin (u - v) = 0)
    let w : Fin 9 → ℝ := fun k ↦ (u.ofLp - v.ofLp) (toyDegEightExponentsEquiv k)
    have hVw : V *ᵥ w = 0 := by
      ext j; simp only [V, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply, w]
      calc ∑ k : Fin 9, manifoldAwareMatrix 8 x_pts j (toyDegEightExponentsEquiv k) *
              (u.ofLp - v.ofLp) (toyDegEightExponentsEquiv k)
          = ∑ α : denseMonomialExponents (Fin 1) 8,
              manifoldAwareMatrix 8 x_pts j α * (u.ofLp - v.ofLp) α :=
            Equiv.sum_comp toyDegEightExponentsEquiv
              (fun α ↦ manifoldAwareMatrix 8 x_pts j α * (u.ofLp - v.ofLp) α)
        _ = 0 := congrFun hmul0 j
    have hw0 : w = 0 :=
      Matrix.mulVec_injective_of_isUnit hunitV (hVw.trans (Matrix.mulVec_zero _).symm)
    apply WithLp.ofLp_injective 2; ext α
    simpa [w, sub_eq_zero] using congrFun hw0 (toyDegEightExponentsEquiv.symm α)
  have hgram :
      IsUnit ((manifoldAwareMatrix 8 x_pts)ᵀ * manifoldAwareMatrix 8 x_pts) := by
    have hp := (Matrix.minSingularValue_pos_iff_isUnit_gram
      (manifoldAwareMatrix 8 x_pts)).mp hmin
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hp.2
  exact ⟨hunitV, hmin, hgram⟩

private lemma coeff_substSlowFast_toyManifoldPoly_eq_zero_of_zero
    {c : denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 → ℝ}
    (hq : (∑ α, c α • substSlowFast (fun _ : Fin 1 ↦ toyManifoldPoly)
      (MvPolynomial.monomial α.1 (1 : ℝ))) = 0) :
    c = 0 := by
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ toyManifoldPoly
  let S := denseMonomialExponents (Fin 1 ⊕ Fin 1) 2
  have hmem (i j : ℕ) (hij : i + j ≤ 2) :
      Finsupp.single (Sum.inl (0 : Fin 1)) i + Finsupp.single (Sum.inr (0 : Fin 1)) j ∈ S := by
    rw [mem_denseMonomialExponents, Finsupp.degree_eq_sum]
    simp [Fintype.sum_sum_type, hij]
  let α00 : S := ⟨0, zero_mem_denseMonomialExponents _ 2⟩
  let α10 : S := ⟨Finsupp.single (Sum.inl 0) 1, by simpa using hmem 1 0 (by decide)⟩
  let α20 : S := ⟨Finsupp.single (Sum.inl 0) 2, by simpa using hmem 2 0 (by decide)⟩
  let α01 : S := ⟨Finsupp.single (Sum.inr 0) 1, by simpa using hmem 0 1 (by decide)⟩
  let α11 : S := ⟨Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1, hmem 1 1 (by decide)⟩
  let α02 : S := ⟨Finsupp.single (Sum.inr 0) 2, by simpa using hmem 0 2 (by decide)⟩
  have huniv : (Finset.univ : Finset S) = {α00, α10, α20, α01, α11, α02} := by
    ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hdeg : α.1 (Sum.inl 0) + α.1 (Sum.inr 0) ≤ 2 := by
      have hd := mem_denseMonomialExponents.1 α.2
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at hd; simpa using hd
    have hEq := finOne_sum_finsupp_eq α.1
    have hi : α.1 (Sum.inl 0) = 0 ∨ α.1 (Sum.inl 0) = 1 ∨ α.1 (Sum.inl 0) = 2 := by omega
    have hj : α.1 (Sum.inr 0) = 0 ∨ α.1 (Sum.inr 0) = 1 ∨ α.1 (Sum.inr 0) = 2 := by omega
    rcases hi with (hi | hi | hi) <;> rcases hj with (hj | hj | hj)
    all_goals rw [hi, hj] at hdeg hEq; try omega
    · exact Or.inl (Subtype.ext (by simpa [α00] using hEq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (by simpa [α01] using hEq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (by simpa [α02] using hEq))))))
    · exact Or.inr (Or.inl (Subtype.ext (by simpa [α10] using hEq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (by simpa [α11] using hEq))))))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by simpa [α20] using hEq))))
  have hne_pair : ∀ (x y : S), (x.1 (Sum.inl 0), x.1 (Sum.inr 0)) ≠
      (y.1 (Sum.inl 0), y.1 (Sum.inr 0)) → x ≠ y := fun x y hxy heq ↦ hxy (by rw [heq])
  have hsplit : (∑ α : S, c α • substSlowFast h (MvPolynomial.monomial α.1 (1 : ℝ))) =
      c α00 • 1 + c α10 • MvPolynomial.X 0 + c α20 • MvPolynomial.X 0 ^ 2 +
        c α01 • toyManifoldPoly + c α11 • (MvPolynomial.X 0 * toyManifoldPoly) +
        c α02 • toyManifoldPoly ^ 2 := by
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have h00 : substSlowFast h (MvPolynomial.monomial α00.1 (1 : ℝ)) = 1 := by
        simp [α00]
      have h10 : substSlowFast h (MvPolynomial.monomial α10.1 (1 : ℝ)) =
          MvPolynomial.X 0 := by simp [α10, ← MvPolynomial.X_pow_eq_monomial]
      have h20 : substSlowFast h (MvPolynomial.monomial α20.1 (1 : ℝ)) =
          MvPolynomial.X 0 ^ 2 := by
        rw [show α20.1 = Finsupp.single (Sum.inl 0) 2 from rfl, ← MvPolynomial.X_pow_eq_monomial,
          map_pow, substSlowFast_X_inl]
      have h01 : substSlowFast h (MvPolynomial.monomial α01.1 (1 : ℝ)) =
          toyManifoldPoly := by simp [α01, h, ← MvPolynomial.X_pow_eq_monomial]
      have h11 : substSlowFast h (MvPolynomial.monomial α11.1 (1 : ℝ)) =
          MvPolynomial.X 0 * toyManifoldPoly := by
        rw [show α11.1 = Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1 from rfl,
          ← one_mul (1 : ℝ), ← MvPolynomial.monomial_mul_monomial, map_mul,
          ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, pow_one, pow_one,
          substSlowFast_X_inl, substSlowFast_X_inr]
      have h02 : substSlowFast h (MvPolynomial.monomial α02.1 (1 : ℝ)) =
          toyManifoldPoly ^ 2 := by
        rw [show α02.1 = Finsupp.single (Sum.inr 0) 2 from rfl, ← MvPolynomial.X_pow_eq_monomial,
          map_pow, substSlowFast_X_inr]
      rw [h00, h10, h20, h01, h11, h02]; ring
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; repeat first
      | constructor | exact hne_pair _ _ (by simp [α00, α10, α20, α01, α11, α02])
  let m0 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 0) (c α00)
  let m1 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) (c α10)
  let m2 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (c α20 + (1 / 3) * c α01)
  let m3 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 3) ((1 / 3) * c α11)
  let m4 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 4)
    ((2 / 45) * c α01 + (1 / 9) * c α02)
  let m5 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 5) ((2 / 45) * c α11)
  let m6 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 6) ((4 / 135) * c α02)
  let m8 := MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 8) ((4 / 2025) * c α02)
  have hpoly : m0 + m1 + m2 + m3 + m4 + m5 + m6 + m8 = 0 := by
    calc m0 + m1 + m2 + m3 + m4 + m5 + m6 + m8 =
          MvPolynomial.C (c α00) * MvPolynomial.X 0 ^ 0 +
          MvPolynomial.C (c α10) * MvPolynomial.X 0 ^ 1 +
          MvPolynomial.C (c α20 + (1 / 3) * c α01) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C ((1 / 3) * c α11) * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C ((2 / 45) * c α01 + (1 / 9) * c α02) * MvPolynomial.X 0 ^ 4 +
          MvPolynomial.C ((2 / 45) * c α11) * MvPolynomial.X 0 ^ 5 +
          MvPolynomial.C ((4 / 135) * c α02) * MvPolynomial.X 0 ^ 6 +
          MvPolynomial.C ((4 / 2025) * c α02) * MvPolynomial.X 0 ^ 8 := by
          simp only [m0, m1, m2, m3, m4, m5, m6, m8, MvPolynomial.C_mul_X_pow_eq_monomial]
      _ = c α00 • 1 + c α10 • MvPolynomial.X 0 + c α20 • MvPolynomial.X 0 ^ 2 +
          c α01 • toyManifoldPoly + c α11 • (MvPolynomial.X 0 * toyManifoldPoly) +
          c α02 • toyManifoldPoly ^ 2 := by
          rw [toyManifoldPoly_mul_X, toyManifoldPoly_sq, toyManifoldPoly_eq_C_mul]
          simp only [← MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.smul_eq_C_mul,
            map_add, map_mul, pow_zero, pow_one, mul_one]; ring
      _ = ∑ α : S, c α • substSlowFast h (MvPolynomial.monomial α.1 (1 : ℝ)) :=
          hsplit.symm
      _ = 0 := hq
  have hcoeff (k : ℕ) : (if k = 0 then c α00 else 0) + (if k = 1 then c α10 else 0) +
      (if k = 2 then c α20 + (1 / 3) * c α01 else 0) + (if k = 3 then (1 / 3) * c α11 else 0) +
      (if k = 4 then (2 / 45) * c α01 + (1 / 9) * c α02 else 0) +
      (if k = 5 then (2 / 45) * c α11 else 0) + (if k = 6 then (4 / 135) * c α02 else 0) +
      (if k = 8 then (4 / 2025) * c α02 else 0) = 0 := by
    have hk : (m0 + m1 + m2 + m3 + m4 + m5 + m6 + m8).coeff (Finsupp.single (0 : Fin 1) k) =
        0 := by rw [hpoly]; simp
    have s_inj' : ∀ m : ℕ,
        (Finsupp.single (0 : Fin 1) m = Finsupp.single (0 : Fin 1) k) ↔ k = m := fun m ↦
      ⟨fun heq ↦ (Finsupp.single_injective 0 heq).symm, fun heq ↦ by rw [heq]⟩
    simpa only [m0, m1, m2, m3, m4, m5, m6, m8, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, MvPolynomial.coeff_monomial, s_inj'] using hk
  have hc0 : c α00 = 0 := by simpa using hcoeff 0
  have hc1 : c α10 = 0 := by simpa using hcoeff 1
  have hc8 : c α02 = 0 := by have h := hcoeff 8; norm_num at h; linarith
  have hc5 : c α11 = 0 := by have h := hcoeff 5; norm_num at h; linarith
  have hc4 : c α01 = 0 := by have h := hcoeff 4; norm_num [hc8] at h; linarith
  have hc2 : c α20 = 0 := by have h := hcoeff 2; norm_num [hc4] at h; exact h
  ext α
  have hmem : α ∈ ({α00, α10, α20, α01, α11, α02} : Finset S) := huniv ▸ Finset.mem_univ α
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [hc0, hc1, hc2, hc4, hc5, hc8]

/-- Whenever the 9 slow nodes `x_pts j 0` are pairwise distinct, the quartic manifold-agnostic
matrix `Θ_z` of degree `2` has full column rank (`0 < Θ_z.minSingularValue`). -/
theorem toyAgnosticQuartic_minSingularValue_pos_of_injective {x_pts : Fin 9 → Fin 1 → ℝ}
    (hx : Function.Injective (fun j ↦ x_pts j 0)) :
    0 < (manifoldAgnosticMatrix 2 x_pts
      (fun j (_ : Fin 1) ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45)).minSingularValue := by
  let y_pts : Fin 9 → Fin 1 → ℝ := fun j _ ↦ (x_pts j 0) ^ 2 / 3 + 2 * (x_pts j 0) ^ 4 / 45
  let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
  rw [Θ_z.minSingularValue_pos_iff]
  refine ⟨⟨⟨0, zero_mem_denseMonomialExponents _ 2⟩⟩, fun u v huv ↦ ?_⟩
  suffices h0 : u - v = 0 from sub_eq_zero.mp h0
  let c : denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 → ℝ := (u - v).ofLp
  have hmul : Θ_z *ᵥ c = 0 :=
    congrArg WithLp.ofLp (by rw [map_sub, huv, sub_self] : Θ_z.toEuclideanLin (u - v) = 0)
  let f_q : denseMonomialExponents (Fin 1 ⊕ Fin 1) 2 → MvPolynomial (Fin 1) ℝ :=
    fun α ↦ c α • substSlowFast (fun _ : Fin 1 ↦ toyManifoldPoly)
      (MvPolynomial.monomial α.1 (1 : ℝ))
  let q : MvPolynomial (Fin 1) ℝ := ∑ α, f_q α
  have hq_deg : q.totalDegree ≤ 8 := by
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ f_q).trans (Finset.sup_le fun α _ ↦ ?_)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    have hmon : (MvPolynomial.monomial α.1 (1 : ℝ)).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (by
        simpa [Finsupp.degree_apply, Finsupp.sum] using
          mem_denseMonomialExponents.1 α.2)
    exact (totalDegree_substSlowFast_le_of_one_le (d_y := 4) (by decide) hmon
      (fun _ ↦ totalDegree_toyManifoldPoly.le)).trans (by norm_num)
  have hq_eval : ∀ j : Fin 9, MvPolynomial.eval (x_pts j) q = 0 := by
    intro j; have hj := congrFun hmul j
    simp only [Θ_z, Matrix.mulVec, dotProduct, manifoldAgnosticMatrix_apply,
      Pi.zero_apply] at hj
    simp only [q, f_q, map_sum, MvPolynomial.smul_eval, eval_substSlowFast]
    have hy_eq : (fun r : Fin 1 ↦ MvPolynomial.eval (x_pts j) toyManifoldPoly) = y_pts j := by
      ext r; simp [y_pts]
    simp_rw [hy_eq]
    calc ∑ α, c α * MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j))
          (MvPolynomial.monomial α.1 (1 : ℝ))
        = ∑ α, MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j))
            (MvPolynomial.monomial α.1 (1 : ℝ)) * c α :=
          Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      _ = 0 := hj
  let d : EuclideanSpace ℝ (denseMonomialExponents (Fin 1) 8) :=
    WithLp.toLp 2 (fun β ↦ q.coeff β.1)
  have hd_mul : (manifoldAwareMatrix 8 x_pts).toEuclideanLin d = 0 := by
    apply WithLp.ofLp_injective 2; ext j
    change (manifoldAwareMatrix 8 x_pts *ᵥ (fun β ↦ q.coeff β.1)) j = 0
    simp only [Matrix.mulVec, dotProduct, manifoldAwareMatrix_apply]
    have hsub : q.support ⊆ denseMonomialExponents (Fin 1) 8 := fun β hβ ↦
      mem_denseMonomialExponents.2 ((MvPolynomial.le_totalDegree hβ).trans hq_deg)
    have hq_sum : q = ∑ β ∈ denseMonomialExponents (Fin 1) 8,
        MvPolynomial.monomial β (q.coeff β) := by
      conv_lhs => rw [q.as_sum]
      exact Finset.sum_subset hsub fun β _ hβ ↦ by
        rw [MvPolynomial.notMem_support_iff.1 hβ, MvPolynomial.monomial_zero]
    have hsum_eval : MvPolynomial.eval (x_pts j) q =
        ∑ β : denseMonomialExponents (Fin 1) 8,
          MvPolynomial.eval (x_pts j) (MvPolynomial.monomial β.1 (1 : ℝ)) * q.coeff β.1 := by
      conv_lhs => rw [hq_sum, map_sum]
      rw [← Finset.sum_attach (denseMonomialExponents (Fin 1) 8)
        fun β ↦ MvPolynomial.eval (x_pts j) (MvPolynomial.monomial β (q.coeff β))]
      exact Finset.sum_congr rfl fun β _ ↦ by simp [MvPolynomial.eval_monomial, mul_comm]
    rw [← hsum_eval, hq_eval j]
  have hd0 : d = 0 :=
    ((manifoldAwareMatrix 8 x_pts).minSingularValue_pos_iff.mp
      (isUnit_manifoldAwareMatrix_vandermonde hx).2.1).2 (hd_mul.trans (map_zero _).symm)
  have hq0 : q = 0 := by
    ext β; by_cases hβ : β ∈ denseMonomialExponents (Fin 1) 8
    · simpa [d] using congrArg (fun v : EuclideanSpace ℝ
        (denseMonomialExponents (Fin 1) 8) ↦ v.ofLp ⟨β, hβ⟩) hd0
    · have hnot : β ∉ q.support := fun hs ↦ hβ
        (mem_denseMonomialExponents.2 ((MvPolynomial.le_totalDegree hs).trans hq_deg))
      simpa using MvPolynomial.notMem_support_iff.1 hnot
  apply WithLp.ofLp_injective 2; exact coeff_substSlowFast_toyManifoldPoly_eq_zero_of_zero hq0

private lemma injective_toyScaledNodes {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (fun j : Fin 9 ↦ toyScaledNodes δ j 0) := by
  intro i j hij; simp only [toyScaledNodes_apply] at hij
  have hmul : δ * ((i : ℕ) + 1 : ℝ) = δ * ((j : ℕ) + 1 : ℝ) := by linarith
  have hnat : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith [mul_left_cancel₀ hδ.ne' hmul]
  exact Fin.ext (Nat.cast_injective hnat)

/-- **Scaled joint intended-domain non-vacuity check for arbitrary `δ > 0`**. -/
theorem toySystem_scaled_nonvacuity_witness {δ : ℝ} (hδ : 0 < δ) :
    let Θ_x := manifoldAwareMatrix 8 (toyScaledNodes δ)
    let Θ_bar :=
      manifoldInformedMatrix (fun _ : Fin 1 ↦ toyManifoldPoly) 2 (toyScaledNodes δ)
    let Ξ_true := manifoldInformedCoeffs (fun _ : Fin 1 ↦ toyManifoldPoly) 2
      (fun _ : Fin 1 ↦ toySlowPoly)
    let y_quad : Fin 9 → Fin 1 → ℝ := fun j _ ↦ (toyScaledNodes δ j 0) ^ 2 / 3
    let Θ_z_quad := manifoldAgnosticMatrix 2 (toyScaledNodes δ) y_quad
    let y_quart : Fin 9 → Fin 1 → ℝ :=
      fun j _ ↦ (toyScaledNodes δ j 0) ^ 2 / 3 + 2 * (toyScaledNodes δ j 0) ^ 4 / 45
    let Θ_z_quart := manifoldAgnosticMatrix 2 (toyScaledNodes δ) y_quart
    IsUnit (Θ_x.submatrix id toyDegEightExponentsEquiv) ∧
      IsUnit (Θ_xᵀ * Θ_x) ∧ 0 < Θ_x.minSingularValue ∧ 0 < Θ_bar.minSingularValue ∧
      Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect ∧
      (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card <
        denseLibrarySize 1 8 ∧
      Matrix.of (fun j (_ : Fin 1) ↦ MvPolynomial.eval (toyScaledNodes δ j) toyReducedODEPoly) =
        Θ_bar * Ξ_true ∧
      relCoeffError Ξ_true Ξ_true = 0 ∧
      (∃ c, c ≠ 0 ∧ Θ_z_quad *ᵥ c = 0 ∧ Θ_z_quad.minSingularValue = 0 ∧
        (Θ_z_quadᵀ * Θ_z_quad).det = 0) ∧
      0 < Θ_z_quart.minSingularValue ∧ Θ_z_quart.minSingularValue ≤ 2 / 15 * δ ^ 4 ∧
      45 / (2 * δ ^ 4) ≤ Θ_z_quart.l2CondNumberRect := by
  have hh : ∀ r : Fin 1, ((fun _ : Fin 1 ↦ toyManifoldPoly) r).totalDegree ≤ 4 := fun r ↦ by
    fin_cases r; exact totalDegree_toyManifoldPoly.le
  obtain ⟨hunit, hΘ_x, hgram⟩ :=
    isUnit_manifoldAwareMatrix_vandermonde (injective_toyScaledNodes hδ)
  have hΘ_x' : 0 < (manifoldAwareMatrix (2 * 4) (toyScaledNodes δ)).minSingularValue := by
    simpa only [show (2 * 4 : ℕ) = 8 from rfl] using hΘ_x
  have hcond := l2CondNumberRect_manifoldInformedMatrix_le (hd_y := by decide) hh
    (toyScaledNodes δ) hΘ_x'
  have hcond_le : (manifoldInformedMatrix (fun _ : Fin 1 ↦ toyManifoldPoly) 2
        (toyScaledNodes δ)).l2CondNumberRect ≤
      (manifoldAwareMatrix 8 (toyScaledNodes δ)).l2CondNumberRect := by
    simpa only [show (2 * 4 : ℕ) = 8 from rfl] using hcond.2
  have hbound : ∀ j : Fin 9, |toyScaledNodes δ j 0| ≤ δ := by
    intro j
    rw [toyScaledNodes_apply, abs_of_nonneg (by positivity : 0 ≤ δ * ((j : ℕ) + 1 : ℝ) / 9)]
    have hj_r : ((j : ℕ) + 1 : ℝ) ≤ 9 := by
      have : ((j : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      linarith
    nlinarith
  have hΘz_pos := toyAgnosticQuartic_minSingularValue_pos_of_injective (injective_toyScaledNodes hδ)
  have hmin_le := toyAgnosticQuartic_minSingularValue_le hδ (toyScaledNodes δ) hbound
  have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [Nat.cast_ofNat, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt9] at hmin_le
  exact ⟨hunit, hgram, hΘ_x, hcond.1, hcond_le,
    card_manifoldInformedLibrary_toyManifoldPoly_bounds.2.2.2.2.1,
    (toyReducedODEPoly_exact_representation (toyScaledNodes δ)).1,
    relCoeffError_self _, toyAgnosticQuadratic_rank_deficient (toyScaledNodes δ),
    hΘz_pos, hmin_le.trans_eq (by ring),
    (toyAgnosticQuartic_cond_lower_bound hδ (toyScaledNodes δ) hbound hΘz_pos).2.2⟩

/-- **Joint intended-domain non-vacuity check on `toyNodes` (`m = 9`, `x_j = (j+1)/10`)**.
-/
theorem toySystem_joint_nonvacuity_witness :
    let Θ_x := manifoldAwareMatrix 8 toyNodes
    let Θ_bar := manifoldInformedMatrix (fun _ : Fin 1 ↦ toyManifoldPoly) 2 toyNodes
    let Ξ_true := manifoldInformedCoeffs (fun _ : Fin 1 ↦ toyManifoldPoly) 2
      (fun _ : Fin 1 ↦ toySlowPoly)
    let y_quad : Fin 9 → Fin 1 → ℝ := fun j _ ↦ (toyNodes j 0) ^ 2 / 3
    let Θ_z_quad := manifoldAgnosticMatrix 2 toyNodes y_quad
    let y_quart : Fin 9 → Fin 1 → ℝ :=
      fun j _ ↦ (toyNodes j 0) ^ 2 / 3 + 2 * (toyNodes j 0) ^ 4 / 45
    let Θ_z_quart := manifoldAgnosticMatrix 2 toyNodes y_quart
    IsUnit (Θ_x.submatrix id toyDegEightExponentsEquiv) ∧
      IsUnit (Θ_xᵀ * Θ_x) ∧ 0 < Θ_x.minSingularValue ∧ 0 < Θ_bar.minSingularValue ∧
      Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect ∧
      (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card <
        denseLibrarySize 1 8 ∧
      Matrix.of (fun j (_ : Fin 1) ↦ MvPolynomial.eval (toyNodes j) toyReducedODEPoly) =
        Θ_bar * Ξ_true ∧
      relCoeffError Ξ_true Ξ_true = 0 ∧
      (∃ c, c ≠ 0 ∧ Θ_z_quad *ᵥ c = 0 ∧ Θ_z_quad.minSingularValue = 0 ∧
        (Θ_z_quadᵀ * Θ_z_quad).det = 0) ∧
      0 < Θ_z_quart.minSingularValue ∧ Θ_z_quart.minSingularValue ≤ 2 / 15 * (9 / 10 : ℝ) ^ 4 ∧
      45 / (2 * (9 / 10 : ℝ) ^ 4) ≤ Θ_z_quart.l2CondNumberRect := by
  simpa only [← toyNodes_eq_toyScaledNodes] using
    toySystem_scaled_nonvacuity_witness (by norm_num : (0 : ℝ) < 9 / 10)

end AgnosticIllConditioning

end AgnosticCondSection

end Papers.arxiv_2507_00747
