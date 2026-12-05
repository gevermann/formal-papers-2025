module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll,
   "RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous
   Domains", arXiv:2512.06140, https://arxiv.org/abs/2512.06140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06140.PartialFractions
public import Papers.arxiv_2512_06140.VandermondeArnoldi

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Combined Prescribed-Poles Least Squares and Adaptive Discretization

This module formalizes the combined Vandermonde–Arnoldi and Cauchy partial-fraction linear
least-squares system and the continuum half-distance-to-nearest-pole path discretization criterion
from Tobin A. Driscoll, *"RationalFunctionApproximation.jl: Rational Approximation On Discrete and
Continuous Domains"* (`arXiv:2512.06140v1`), under standard Lean axioms.

## Main declarations

- **Combined prescribed-poles least-squares design system and non-vacuity**:
  - `Papers.arxiv_2512_06140.prescribedPolesDesignMatrix`,
    `Papers.arxiv_2512_06140.prescribedPolesDesignMatrix_def`,
    `Papers.arxiv_2512_06140.prescribedPolesDesignMatrix_apply_inl`,
    `Papers.arxiv_2512_06140.prescribedPolesDesignMatrix_apply_inr`,
    `Papers.arxiv_2512_06140.prescribedPolesDesignMatrix_mulVec_apply`.
  - `Papers.arxiv_2512_06140.isLeast_norm_sq_mulVec_sub_iff_normalEquations`,
    `Papers.arxiv_2512_06140.injective_prescribedPolesDesignMatrix_mulVec`,
    `Papers.arxiv_2512_06140.isUnit_conjTranspose_mul_self_prescribedPolesDesignMatrix`,
    `Papers.arxiv_2512_06140.existsUnique_prescribedPoles_leastSquares`,
    `Papers.arxiv_2512_06140.exists_prescribedPoles_intended_domain_witness`.
- **Continuum pole-distance path discretization and Cauchy-kernel stability**:
  - `Papers.arxiv_2512_06140.norm_sub_pole_ge_half_of_dist_le_half`,
    `Papers.arxiv_2512_06140.norm_inv_sub_pole_le_two_mul_of_dist_le_half`,
    `Papers.arxiv_2512_06140.exists_equispaced_half_distance_pole_discretization`,
    `Papers.arxiv_2512_06140.exists_equispaced_prescribedPoles_leastSquares_on_curve`.

## Source correspondence

- `arXiv:2512.06140v1`, Subsection 2.3 (`\label{sec:parfrac}`, lines 112–118) and Subsection 3.4
  (`Least squares`, lines 228–233): combined Vandermonde–Arnoldi polynomial and Cauchy
  partial-fraction least-squares design matrix, normal-equations optimality, full column rank,
  Gram-matrix invertibility, and unique solvability of the discrete prescribed-poles rational
  least-squares problem (`approximate(y, z, zeta)` and `approximate(f, z, zeta)`).
- `arXiv:2512.06140v1`, Subsection 3.4 (`Least squares`, line 230, `approximate(f, d, zeta)`):
  continuum path discretization placing equally spaced nodes and refining until the distance between
  adjacent nodes is at most one-half the distance to the nearest prescribed pole, yielding
  panel-wide pole avoidance, factor-of-2 Cauchy-kernel bounds, and unique least-squares solvability
  on injective continuous curves disjoint from the prescribed poles.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial
open Filter Set Topology

namespace Papers.arxiv_2512_06140

/-! ### 1. Combined Prescribed-Poles Least-Squares Design System and Non-Vacuity -/

section PrescribedPolesLeastSquares

/-- Combined $m \times ((N + 1) \oplus \nu)$ least-squares design matrix pairing the
Vandermonde–Arnoldi polynomial columns $q_k(t_i)$ with the prescribed-pole Cauchy columns
$(t_i - \zeta_j)^{-1}$. -/
noncomputable def prescribedPolesDesignMatrix {m ν : ℕ} (t : Fin m → ℂ) (N : ℕ)
    (ζ : Fin ν → ℂ) : Matrix (Fin m) (Fin (N + 1) ⊕ Fin ν) ℂ :=
  Matrix.of fun i col ↦
    match col with
    | Sum.inl k => vandermondeArnoldiQ t N k i
    | Sum.inr j => (t i - ζ j)⁻¹

/-- Definitional expansion of `prescribedPolesDesignMatrix`. -/
theorem prescribedPolesDesignMatrix_def {m ν : ℕ} (t : Fin m → ℂ) (N : ℕ)
    (ζ : Fin ν → ℂ) :
    prescribedPolesDesignMatrix t N ζ =
      Matrix.of fun i col ↦
        match col with
        | Sum.inl k => vandermondeArnoldiQ t N k i
        | Sum.inr j => (t i - ζ j)⁻¹ := by rfl

/-- Definitional polynomial-column entry formula for `prescribedPolesDesignMatrix`. -/
@[simp, grind =]
theorem prescribedPolesDesignMatrix_apply_inl {m ν : ℕ} (t : Fin m → ℂ) (N : ℕ) (ζ : Fin ν → ℂ)
    (i : Fin m) (k : Fin (N + 1)) :
    prescribedPolesDesignMatrix t N ζ i (Sum.inl k) = vandermondeArnoldiQ t N k i := by rfl

/-- Definitional Cauchy-column entry formula for `prescribedPolesDesignMatrix`. -/
@[simp, grind =]
theorem prescribedPolesDesignMatrix_apply_inr {m ν : ℕ} (t : Fin m → ℂ) (N : ℕ) (ζ : Fin ν → ℂ)
    (i : Fin m) (j : Fin ν) :
    prescribedPolesDesignMatrix t N ζ i (Sum.inr j) = (t i - ζ j)⁻¹ := by rfl

/-- Under `N + 1 ≤ (Finset.univ.image t).card`, multiplying `prescribedPolesDesignMatrix t N ζ` by
`Sum.elim a c` evaluates `partialFractionEval` at every test point $t_i$. -/
theorem prescribedPolesDesignMatrix_mulVec_apply {m ν : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (ζ : Fin ν → ℂ) (a : Fin (N + 1) → ℂ)
    (c : Fin ν → ℂ) (i : Fin m) :
    (prescribedPolesDesignMatrix t N ζ).mulVec (Sum.elim a c) i =
      partialFractionEval
        (∑ k : Fin (N + 1), Polynomial.C (a k) * arnoldiBasisPoly t N k) ζ c (t i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, partialFractionEval_def,
    Polynomial.eval_finsetSum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_arnoldiBasisPoly_apply hcard, mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
    rfl

private lemma inner_toLp_mulVec_eq_dotProduct {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (w : J → ℂ) (r : I → ℂ) :
    inner ℂ (WithLp.toLp 2 (A.mulVec w)) (WithLp.toLp 2 r) =
      dotProduct (star w) (Aᴴ.mulVec r) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    RCLike.inner_apply, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change r i * (star (A i j) * star (w j)) = star (w j) * (star (A i j) * r i)
  ring

/-- **Normal-equations characterization of discrete linear least squares**: for any complex matrix
$A \in M_{I \times J}(\mathbb{C})$ and target vector $y \in \mathbb{C}^I$, a parameter vector
$x \in \mathbb{C}^J$ minimizes $\sum_i \|(A x)_i - y_i\|^2$ globally over $\mathbb{C}^J$ if and
only if $(A^* A) x = A^* y$. -/
theorem isLeast_norm_sq_mulVec_sub_iff_normalEquations {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (y : I → ℂ) (x : J → ℂ) :
    IsLeast (Set.range fun z : J → ℂ ↦ ∑ i : I, ‖A.mulVec z i - y i‖ ^ 2)
      (∑ i : I, ‖A.mulVec x i - y i‖ ^ 2) ↔
      (Aᴴ * A).mulVec x = Aᴴ.mulVec y := by
  classical
  let obj : (J → ℂ) → ℝ := fun z ↦ ∑ i : I, ‖A.mulVec z i - y i‖ ^ 2
  have hobj_eucl : ∀ z : J → ℂ, obj z = ‖WithLp.toLp 2 (A.mulVec z - y)‖ ^ 2 := by
    intro z; rw [EuclideanSpace.norm_sq_eq]; rfl
  have hnormal_iff_orth :
      (Aᴴ * A).mulVec x = Aᴴ.mulVec y ↔
        ∀ w : J → ℂ, inner ℂ (WithLp.toLp 2 (A.mulVec w))
          (WithLp.toLp 2 (A.mulVec x - y)) = 0 := by
    rw [← sub_eq_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
    constructor
    · intro h0 w
      rw [inner_toLp_mulVec_eq_dotProduct, h0, dotProduct_zero]
    · intro horth
      ext j
      have hj := horth (Pi.single j 1 : J → ℂ)
      rw [inner_toLp_mulVec_eq_dotProduct] at hj
      have hstar : star (Pi.single j 1 : J → ℂ) = (Pi.single j 1 : J → ℂ) := by
        ext k; by_cases hkj : k = j <;> simp [hkj]
      rw [hstar, single_dotProduct, one_mul] at hj
      exact hj
  rw [hnormal_iff_orth]
  constructor
  · intro hleast w
    by_contra hne
    set α : ℂ := inner ℂ (WithLp.toLp 2 (A.mulVec w)) (WithLp.toLp 2 (A.mulVec x - y))
    have hAw_ne : WithLp.toLp 2 (A.mulVec w) ≠ 0 := fun h0 ↦
      hne (by dsimp only [α]; rw [h0, inner_zero_left])
    have hnw_pos : 0 < ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hAw_ne) 2
    let c : ℂ := -α / ((‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 : ℝ) : ℂ)
    have hle : obj x ≤ obj (x + c • w) := hleast.2 ⟨x + c • w, rfl⟩
    rw [hobj_eucl x, hobj_eucl (x + c • w)] at hle
    have hlin : WithLp.toLp 2 (A.mulVec (x + c • w) - y) =
        WithLp.toLp 2 (A.mulVec x - y) + c • WithLp.toLp 2 (A.mulVec w) := by
      ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul, add_sub_right_comm]
    rw [hlin, norm_add_sq (𝕜 := ℂ)] at hle
    have hswap : inner ℂ (WithLp.toLp 2 (A.mulVec x - y)) (WithLp.toLp 2 (A.mulVec w)) = star α :=
      (inner_conj_symm _ _).symm
    have hre : RCLike.re (inner ℂ (WithLp.toLp 2 (A.mulVec x - y))
        (c • WithLp.toLp 2 (A.mulVec w))) =
        -(‖α‖ ^ 2) / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 := by
      rw [inner_smul_right, hswap]
      have hmul_conj : α * star α = (‖α‖ : ℂ) ^ 2 := RCLike.mul_conj α
      have hprod : c * star α =
          ((-(‖α‖ ^ 2) / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [c]
        have hstep1 : (-α / ((‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 : ℝ) : ℂ)) * star α =
            -(α * star α) / ((‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 : ℝ) : ℂ) := by ring
        rw [hstep1, hmul_conj]
        push_cast
        rfl
      rw [hprod]
      exact Complex.ofReal_re _
    have hnorm_cw : ‖c • WithLp.toLp 2 (A.mulVec w)‖ ^ 2 =
        ‖α‖ ^ 2 / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      dsimp only [c]
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnw_pos.le, div_pow]
      field_simp [hnw_pos.ne']
    rw [hre, hnorm_cw] at hle
    have hα_pos : 0 < ‖α‖ ^ 2 / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 :=
      div_pos (pow_pos (norm_pos_iff.mpr hne) 2) hnw_pos
    have hneg : 2 * (-(‖α‖ ^ 2) / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2) +
        ‖α‖ ^ 2 / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2 =
        -(‖α‖ ^ 2 / ‖WithLp.toLp 2 (A.mulVec w)‖ ^ 2) := by ring
    linarith
  · intro horth
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    change obj x ≤ obj z
    rw [hobj_eucl x, hobj_eucl z]
    have hsplit : WithLp.toLp 2 (A.mulVec z - y) =
        WithLp.toLp 2 (A.mulVec (z - x)) + WithLp.toLp 2 (A.mulVec x - y) := by
      ext i; simp [Matrix.mulVec_sub]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (WithLp.toLp 2 (A.mulVec (z - x))) (WithLp.toLp 2 (A.mulVec x - y)) (horth (z - x))
    rw [hsplit]
    have hsq : ‖WithLp.toLp 2 (A.mulVec (z - x)) + WithLp.toLp 2 (A.mulVec x - y)‖ ^ 2 =
        ‖WithLp.toLp 2 (A.mulVec (z - x))‖ ^ 2 + ‖WithLp.toLp 2 (A.mulVec x - y)‖ ^ 2 := by
      simpa only [sq] using hpyth
    rw [hsq]
    linarith [sq_nonneg ‖WithLp.toLp 2 (A.mulVec (z - x))‖]

/-- **Full column rank of `prescribedPolesDesignMatrix`**: when the prescribed poles $\zeta$ are
distinct, every test point $t_i$ is distinct from every pole $\zeta_j$, and at least $N + 1 + \nu$
distinct test points are present, `(prescribedPolesDesignMatrix t N ζ).mulVec` is injective. -/
theorem injective_prescribedPolesDesignMatrix_mulVec {m ν : ℕ} {t : Fin m → ℂ} {N : ℕ}
    {ζ : Fin ν → ℂ} (hζ : Function.Injective ζ) (hdisj : ∀ i j, t i ≠ ζ j)
    (hcard : N + 1 + ν ≤ (Finset.univ.image t).card) :
    Function.Injective (prescribedPolesDesignMatrix t N ζ).mulVec := by
  have hcard_N : N + 1 ≤ (Finset.univ.image t).card := by omega
  change Function.Injective (prescribedPolesDesignMatrix t N ζ).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  let a : Fin (N + 1) → ℂ := fun k ↦ x (Sum.inl k)
  let c : Fin ν → ℂ := fun j ↦ x (Sum.inr j)
  have hx_eq : x = Sum.elim a c := by ext col; cases col <;> rfl
  let p : ℂ[X] := ∑ k : Fin (N + 1), Polynomial.C (a k) * arnoldiBasisPoly t N k
  have hp_deg : p.degree ≤ ((N : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    calc
      (Polynomial.C (a k) * arnoldiBasisPoly t N k).degree
        ≤ (Polynomial.C (a k)).degree + (arnoldiBasisPoly t N k).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((k.1 : ℕ) : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le (degree_arnoldiBasisPoly hcard_N k).le
      _ = ((k.1 : ℕ) : WithBot ℕ) := zero_add _
      _ ≤ ((N : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp k.2)
  have hnum_deg : (partialFractionClearedNum p ζ c).degree ≤ ((N + ν : ℕ) : WithBot ℕ) :=
    degree_partialFractionClearedNum_le hp_deg ζ c
  have hnum_eval : ∀ i : Fin m, (partialFractionClearedNum p ζ c).eval (t i) = 0 := by
    intro i
    rw [eval_partialFractionClearedNum_of_ne p ζ c (hdisj i)]
    have hi := congrArg (fun v : Fin m → ℂ ↦ v i) hx
    rw [hx_eq, prescribedPolesDesignMatrix_mulVec_apply hcard_N] at hi
    simp only [Pi.zero_apply] at hi
    rw [hi, mul_zero]
  have hnum_zero : partialFractionClearedNum p ζ c = 0 :=
    poly_eq_zero_of_degree_le_of_eval_image_eq_zero hnum_deg (by omega) hnum_eval
  have hc_zero : c = 0 := by
    ext j
    have hpole := eval_partialFractionClearedNum_at_pole p ζ c j
    rw [hnum_zero, Polynomial.eval_zero] at hpole
    have hprod_ne : (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦
        sub_ne_zero.mpr fun hEq ↦ (Finset.ne_of_mem_erase hk).symm (hζ hEq)
    exact (mul_eq_zero.mp hpole.symm).resolve_right hprod_ne
  have hp_zero : p = 0 := by
    have h1 := hnum_zero
    rw [partialFractionClearedNum_def, hc_zero] at h1
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (monic_nodalPoly ζ).ne_zero
  have ha_zero : a = 0 := by
    have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_arnoldiBasisPoly hcard_N) a
    have hsum_smul : ∑ k : Fin (N + 1), a k • arnoldiBasisPoly t N k = 0 := by
      simpa [p, Polynomial.smul_eq_C_mul] using hp_zero
    ext k; exact hlin hsum_smul k
  rw [hx_eq, ha_zero, hc_zero]
  ext col; cases col <;> rfl

/-- **Nonsingularity of the Gram matrix $A^* A$**: under the hypotheses of
`injective_prescribedPolesDesignMatrix_mulVec`, $A^* A$ is invertible (`IsUnit`). -/
theorem isUnit_conjTranspose_mul_self_prescribedPolesDesignMatrix {m ν : ℕ} {t : Fin m → ℂ}
    {N : ℕ} {ζ : Fin ν → ℂ} (hζ : Function.Injective ζ) (hdisj : ∀ i j, t i ≠ ζ j)
    (hcard : N + 1 + ν ≤ (Finset.univ.image t).card) :
    IsUnit ((prescribedPolesDesignMatrix t N ζ)ᴴ * prescribedPolesDesignMatrix t N ζ) := by
  let A := prescribedPolesDesignMatrix t N ζ
  have hinj := injective_prescribedPolesDesignMatrix_mulVec hζ hdisj hcard
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : (Aᴴ * A).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hinner : inner ℂ (WithLp.toLp 2 (A.mulVec (x - y)))
      (WithLp.toLp 2 (A.mulVec (x - y))) = 0 := by
    rw [inner_toLp_mulVec_eq_dotProduct, Matrix.mulVec_mulVec, hsub, dotProduct_zero]
  have hAxy : A.mulVec (x - y) = 0 :=
    congrArg WithLp.ofLp (inner_self_eq_zero.mp hinner)
  rw [Matrix.mulVec_sub, sub_eq_zero] at hAxy
  exact hinj hAxy

/-- **Existence and uniqueness of the prescribed-poles least-squares approximant**: when the
prescribed poles $\zeta$ are distinct, disjoint from the test set $t$, and
`N + 1 + ν ≤ (Finset.univ.image t).card`, for every target data vector $y \in \mathbb{C}^m$ there
exists a unique parameter pair `(a, c)` minimizing the discrete least-squares residual
$\sum_{i=0}^{m-1} \|r_{a, c}(t_i) - y_i\|^2$. -/
theorem existsUnique_prescribedPoles_leastSquares {m ν : ℕ} {t : Fin m → ℂ} {N : ℕ}
    {ζ : Fin ν → ℂ} (hζ : Function.Injective ζ) (hdisj : ∀ i j, t i ≠ ζ j)
    (hcard : N + 1 + ν ≤ (Finset.univ.image t).card) (y : Fin m → ℂ) :
    ∃! p : (Fin (N + 1) → ℂ) × (Fin ν → ℂ),
      IsLeast
        (Set.range fun q : (Fin (N + 1) → ℂ) × (Fin ν → ℂ) ↦
          ∑ i : Fin m,
            ‖partialFractionEval
                (∑ k : Fin (N + 1), Polynomial.C (q.1 k) * arnoldiBasisPoly t N k)
                ζ q.2 (t i) - y i‖ ^ 2)
        (∑ i : Fin m,
          ‖partialFractionEval
              (∑ k : Fin (N + 1), Polynomial.C (p.1 k) * arnoldiBasisPoly t N k)
              ζ p.2 (t i) - y i‖ ^ 2) := by
  let A := prescribedPolesDesignMatrix t N ζ
  have hcard_N : N + 1 ≤ (Finset.univ.image t).card := by omega
  have hunit : IsUnit (Aᴴ * A) :=
    isUnit_conjTranspose_mul_self_prescribedPolesDesignMatrix hζ hdisj hcard
  have hinj_gram : Function.Injective (Aᴴ * A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hsurj_gram : Function.Surjective (Aᴴ * A).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  obtain ⟨xStar, hxStar⟩ := hsurj_gram (Aᴴ.mulVec y)
  have hrange_eq :
      (Set.range fun q : (Fin (N + 1) → ℂ) × (Fin ν → ℂ) ↦
        ∑ i : Fin m,
          ‖partialFractionEval
              (∑ k : Fin (N + 1), Polynomial.C (q.1 k) * arnoldiBasisPoly t N k)
              ζ q.2 (t i) - y i‖ ^ 2) =
      (Set.range fun z : Fin (N + 1) ⊕ Fin ν → ℂ ↦ ∑ i : Fin m, ‖A.mulVec z i - y i‖ ^ 2) := by
    ext val
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨a, c⟩, rfl⟩
      exact ⟨Sum.elim a c, by simp only [A, prescribedPolesDesignMatrix_mulVec_apply hcard_N]⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(fun k ↦ z (Sum.inl k), fun j ↦ z (Sum.inr j)), ?_⟩
      have hz : Sum.elim (fun k ↦ z (Sum.inl k)) (fun j ↦ z (Sum.inr j)) = z := by
        ext col; cases col <;> rfl
      simp only [A, ← prescribedPolesDesignMatrix_mulVec_apply hcard_N, hz]
  let pStar : (Fin (N + 1) → ℂ) × (Fin ν → ℂ) :=
    (fun k ↦ xStar (Sum.inl k), fun j ↦ xStar (Sum.inr j))
  have hpStar_elim : Sum.elim pStar.1 pStar.2 = xStar := by ext col; cases col <;> rfl
  refine ⟨pStar, ?_, ?_⟩
  · rw [hrange_eq]
    simp only [← prescribedPolesDesignMatrix_mulVec_apply hcard_N, hpStar_elim]
    exact (isLeast_norm_sq_mulVec_sub_iff_normalEquations A y xStar).mpr hxStar
  · intro q hq
    rw [hrange_eq] at hq
    simp only [← prescribedPolesDesignMatrix_mulVec_apply hcard_N] at hq
    have hnorm_q := (isLeast_norm_sq_mulVec_sub_iff_normalEquations A y (Sum.elim q.1 q.2)).mp hq
    have heq_vec : Sum.elim q.1 q.2 = xStar := hinj_gram (hnorm_q.trans hxStar.symm)
    ext k
    · exact congrArg (fun v ↦ v (Sum.inl k)) heq_vec
    · exact congrArg (fun v ↦ v (Sum.inr k)) heq_vec

/-- **Non-vacuous intended-domain witness**: for $N = 1$, $\nu = 1$, and $m = 4$ distinct complex
test points $t = [-1, 0, 1, i]$ disjoint from the prescribed pole $\zeta_0 = 2$, all standing
hypotheses are jointly satisfied, the Vandermonde–Arnoldi subdiagonal is nonzero, the combined
design matrix has full column rank, its Gram matrix is invertible, and every target data vector
$y \in \mathbb{C}^4$ admits a unique least-squares rational approximant. -/
theorem exists_prescribedPoles_intended_domain_witness :
    let t : Fin 4 → ℂ := ![(-1 : ℂ), 0, 1, Complex.I]
    let ζ : Fin 1 → ℂ := ![(2 : ℂ)]
    Function.Injective t ∧
      Function.Injective ζ ∧
      (∀ i j, t i ≠ ζ j) ∧
      1 + 1 + 1 ≤ (Finset.univ.image t).card ∧
      vandermondeArnoldiH t 1 1 0 ≠ 0 ∧
      Function.Injective (prescribedPolesDesignMatrix t 1 ζ).mulVec ∧
      IsUnit ((prescribedPolesDesignMatrix t 1 ζ)ᴴ * prescribedPolesDesignMatrix t 1 ζ) ∧
      (∀ y : Fin 4 → ℂ,
        ∃! p : (Fin (1 + 1) → ℂ) × (Fin 1 → ℂ),
          IsLeast
            (Set.range fun q : (Fin (1 + 1) → ℂ) × (Fin 1 → ℂ) ↦
              ∑ i : Fin 4,
                ‖partialFractionEval
                    (∑ k : Fin (1 + 1), Polynomial.C (q.1 k) * arnoldiBasisPoly t 1 k)
                    ζ q.2 (t i) - y i‖ ^ 2)
            (∑ i : Fin 4,
              ‖partialFractionEval
                  (∑ k : Fin (1 + 1), Polynomial.C (p.1 k) * arnoldiBasisPoly t 1 k)
                  ζ p.2 (t i) - y i‖ ^ 2)) := by
  dsimp only
  let t : Fin 4 → ℂ := ![(-1 : ℂ), 0, 1, Complex.I]
  let ζ : Fin 1 → ℂ := ![(2 : ℂ)]
  have ht : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | (exfalso
         have hre := congrArg Complex.re hab
         have him := congrArg Complex.im hab
         first | (simp [t] at hre him; done) | (simp [t] at hre; norm_num at hre))
  have hζ : Function.Injective ζ := Function.injective_of_subsingleton ζ
  have hdisj : ∀ i j, t i ≠ ζ j := by
    intro i j hij
    fin_cases j
    fin_cases i
    all_goals
      have hre := congrArg Complex.re hij
      first | (simp [t, ζ] at hre; done) | (simp [t, ζ] at hre; norm_num at hre)
  have hcard : 1 + 1 + 1 ≤ (Finset.univ.image t).card := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
    omega
  have hcard_N : 1 + 1 ≤ (Finset.univ.image t).card := by omega
  exact ⟨ht, hζ, hdisj, hcard,
    vandermondeArnoldiH_subdiag_ne_zero hcard_N 0,
    injective_prescribedPolesDesignMatrix_mulVec hζ hdisj hcard,
    isUnit_conjTranspose_mul_self_prescribedPolesDesignMatrix hζ hdisj hcard,
    existsUnique_prescribedPoles_leastSquares hζ hdisj hcard⟩

end PrescribedPolesLeastSquares

/-! ### 2. Continuum Pole-Distance Discretization and Cauchy-Kernel Stability -/

section PoleDistanceDiscretization

/-- **Panel-wide pole-distance two-sided bound**: whenever the step from node $z_0$ to adjacent node
$z_1$ satisfies $\|z_1 - z_0\| \le \frac{1}{2} \|z_0 - \zeta_0\|$, every point $w \in \mathbb{C}$
with $\|w - z_0\| \le \|z_1 - z_0\|$ satisfies
$\frac{1}{2} \|z_0 - \zeta_0\| \le \|w - \zeta_0\| \le \frac{3}{2} \|z_0 - \zeta_0\|$. -/
theorem norm_sub_pole_ge_half_of_dist_le_half {z₀ z₁ w ζ₀ : ℂ}
    (hstep : ‖z₁ - z₀‖ ≤ (1 / 2 : ℝ) * ‖z₀ - ζ₀‖) (hw : ‖w - z₀‖ ≤ ‖z₁ - z₀‖) :
    (1 / 2 : ℝ) * ‖z₀ - ζ₀‖ ≤ ‖w - ζ₀‖ ∧ ‖w - ζ₀‖ ≤ (3 / 2 : ℝ) * ‖z₀ - ζ₀‖ := by
  have htri_sub : ‖z₀ - ζ₀‖ ≤ ‖w - ζ₀‖ + ‖w - z₀‖ := by
    have heq : z₀ - ζ₀ = (w - ζ₀) - (w - z₀) := by ring
    rw [heq]
    exact norm_sub_le (w - ζ₀) (w - z₀)
  have htri_add : ‖w - ζ₀‖ ≤ ‖z₀ - ζ₀‖ + ‖w - z₀‖ := by
    have heq : w - ζ₀ = (z₀ - ζ₀) + (w - z₀) := by ring
    rw [heq]
    exact norm_add_le (z₀ - ζ₀) (w - z₀)
  constructor <;> linarith

/-- **Panel-wide pole avoidance and factor-of-2 Cauchy-kernel stability**: if $z_0 \ne \zeta_0$,
$\|z_1 - z_0\| \le \frac{1}{2} \|z_0 - \zeta_0\|$, and $\|w - z_0\| \le \|z_1 - z_0\|$, then
$w \ne \zeta_0$ and $\|(w - \zeta_0)^{-1}\| \le 2 \|(z_0 - \zeta_0)^{-1}\|$. -/
theorem norm_inv_sub_pole_le_two_mul_of_dist_le_half {z₀ z₁ w ζ₀ : ℂ} (hz₀ : z₀ ≠ ζ₀)
    (hstep : ‖z₁ - z₀‖ ≤ (1 / 2 : ℝ) * ‖z₀ - ζ₀‖) (hw : ‖w - z₀‖ ≤ ‖z₁ - z₀‖) :
    w ≠ ζ₀ ∧ ‖(w - ζ₀)⁻¹‖ ≤ 2 * ‖(z₀ - ζ₀)⁻¹‖ := by
  have hlb := (norm_sub_pole_ge_half_of_dist_le_half hstep hw).1
  have hd_pos : 0 < ‖z₀ - ζ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₀)
  have hhalf_pos : 0 < (1 / 2 : ℝ) * ‖z₀ - ζ₀‖ := by positivity
  have hw_pos : 0 < ‖w - ζ₀‖ := hhalf_pos.trans_le hlb
  refine ⟨fun hw_eq ↦ hw_pos.ne' (by simp [hw_eq]), ?_⟩
  rw [norm_inv, norm_inv]
  have hinv : ‖w - ζ₀‖⁻¹ ≤ ((1 / 2 : ℝ) * ‖z₀ - ζ₀‖)⁻¹ := inv_anti₀ hhalf_pos hlb
  have htwo : ((1 / 2 : ℝ) * ‖z₀ - ζ₀‖)⁻¹ = 2 * ‖z₀ - ζ₀‖⁻¹ := by
    rw [mul_inv]
    norm_num
  exact hinv.trans_eq htwo

private lemma div_mem_Icc_zero_one {M : ℕ} (hM : 0 < M) (k : Fin (M + 1)) :
    (k : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hk_le : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
  exact ⟨div_nonneg (Nat.cast_nonneg k) hM_pos.le, div_le_one_of_le₀ hk_le hM_pos.le⟩

/-- **Existence of equispaced discretizations satisfying the half-distance pole criterion**: for
every continuous path $\gamma : \mathbb{R} \to \mathbb{C}$ on $[0, 1]$ disjoint from the prescribed
poles $\zeta_0, \dots, \zeta_{\nu - 1}$, there exists a positive grid resolution $M_0 > 0$ such that
for every $M \ge M_0$, the equispaced nodes $z_k = \gamma(k / M)$ ($0 \le k \le M$) avoid all
prescribed poles and satisfy $\|z_{i+1} - z_i\| \le \frac{1}{2} \|z_i - \zeta_j\|$ for every panel
$i$ and pole $\zeta_j$. -/
theorem exists_equispaced_half_distance_pole_discretization {ν : ℕ} {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Set.Icc 0 1)) {ζ : Fin ν → ℂ}
    (hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin ν, γ s ≠ ζ j) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      let z : Fin (M + 1) → ℂ := fun k ↦ γ ((k : ℝ) / (M : ℝ))
      (∀ (k : Fin (M + 1)) (j : Fin ν), z k ≠ ζ j) ∧
        (∀ (i : Fin M) (j : Fin ν),
          ‖z i.succ - z i.castSucc‖ ≤ (1 / 2 : ℝ) * ‖z i.castSucc - ζ j‖) := by
  classical
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · refine ⟨1, Nat.one_pos, fun M _ ↦ ?_⟩
    dsimp only
    exact ⟨fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
  · have huniv : (Finset.univ : Finset (Fin ν)).Nonempty :=
      ⟨⟨0, hν⟩, Finset.mem_univ _⟩
    have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
    have hex_min : ∀ j : Fin ν,
        ∃ δ_j : ℝ, 0 < δ_j ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, δ_j ≤ ‖γ s - ζ j‖ := by
      intro j
      have hcont_j : ContinuousOn (fun s : ℝ ↦ ‖γ s - ζ j‖) (Set.Icc 0 1) :=
        (hγ.sub continuousOn_const).norm
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcont_j
      refine ⟨‖γ s₀ - ζ j‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj s₀ hs₀_mem j)), ?_⟩
      intro s hs
      exact hs₀_min hs
    choose δ hδ_pos hδ_le using hex_min
    let δ_min : ℝ := Finset.univ.inf' huniv δ
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hδ_pos j
    have hunif := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hγ) ((1 / 2 : ℝ) * δ_min) (by positivity)
    obtain ⟨η, hη_pos, hη⟩ := hunif
    obtain ⟨M₀, hM₀_gt⟩ := exists_nat_gt (1 / η)
    have hM₀_pos_real : (0 : ℝ) < (M₀ : ℝ) := (div_pos one_pos hη_pos).trans hM₀_gt
    have hM₀_pos : 0 < M₀ := Nat.cast_pos.mp hM₀_pos_real
    refine ⟨M₀, hM₀_pos, fun M hM ↦ ?_⟩
    dsimp only
    have hM_pos : 0 < M := hM₀_pos.trans_le hM
    have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    refine ⟨fun k j ↦ hdisj _ (div_mem_Icc_zero_one hM_pos k) j, fun i j ↦ ?_⟩
    have ha_mem : ((i.castSucc : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      div_mem_Icc_zero_one hM_pos i.castSucc
    have hb_mem : ((i.succ : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      div_mem_Icc_zero_one hM_pos i.succ
    have hstep_dist :
        dist (((i.succ : ℕ) : ℝ) / (M : ℝ)) (((i.castSucc : ℕ) : ℝ) / (M : ℝ)) =
          1 / (M : ℝ) := by
      rw [Real.dist_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hdiff : ((i : ℝ) + 1) / (M : ℝ) - (i : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
      rw [hdiff, abs_of_pos (div_pos one_pos hM_pos_real)]
    have hinv_lt : 1 / (M : ℝ) < η := by
      have h1 : 1 / η < (M : ℝ) := hM₀_gt.trans_le (Nat.cast_le.mpr hM)
      rw [div_lt_iff₀ hM_pos_real]
      have h2 := (div_lt_iff₀ hη_pos).mp h1
      linarith
    have hγ_lt : ‖γ (((i.succ : ℕ) : ℝ) / (M : ℝ)) - γ (((i.castSucc : ℕ) : ℝ) / (M : ℝ))‖ <
        (1 / 2 : ℝ) * δ_min := by
      rw [← dist_eq_norm]
      exact hη _ hb_mem _ ha_mem (hstep_dist.trans_lt hinv_lt)
    have hδ_bound : δ_min ≤ ‖γ (((i.castSucc : ℕ) : ℝ) / (M : ℝ)) - ζ j‖ :=
      (Finset.inf'_le δ (Finset.mem_univ j)).trans (hδ_le j _ ha_mem)
    linarith

/-- **Unique prescribed-poles least squares on discretized curves**: for any continuous injective
curve $\gamma : \mathbb{R} \to \mathbb{C}$ on $[0, 1]$, distinct prescribed poles
$\zeta_0, \dots, \zeta_{\nu - 1}$ disjoint from $\gamma([0, 1])$, polynomial degree $N$, and target
function $f : \mathbb{C} \to \mathbb{C}$, there exists a positive resolution $M_0 > 0$ such that for
every $M \ge M_0$, the equispaced curve nodes $z_k = \gamma(k / M)$ satisfy the half-distance pole
spacing criterion and admit a unique prescribed-poles least-squares approximant for $f \circ z$. -/
theorem exists_equispaced_prescribedPoles_leastSquares_on_curve {ν : ℕ} {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Set.Icc 0 1)) (hγ_inj : Set.InjOn γ (Set.Icc 0 1))
    {ζ : Fin ν → ℂ} (hζ : Function.Injective ζ)
    (hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin ν, γ s ≠ ζ j) (N : ℕ) (f : ℂ → ℂ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      let z : Fin (M + 1) → ℂ := fun k ↦ γ ((k : ℝ) / (M : ℝ))
      (∀ (i : Fin M) (j : Fin ν),
        ‖z i.succ - z i.castSucc‖ ≤ (1 / 2 : ℝ) * ‖z i.castSucc - ζ j‖) ∧
      (∃! p : (Fin (N + 1) → ℂ) × (Fin ν → ℂ),
        IsLeast
          (Set.range fun q : (Fin (N + 1) → ℂ) × (Fin ν → ℂ) ↦
            ∑ i : Fin (M + 1),
              ‖partialFractionEval
                  (∑ k : Fin (N + 1), Polynomial.C (q.1 k) * arnoldiBasisPoly z N k)
                  ζ q.2 (z i) - f (z i)‖ ^ 2)
          (∑ i : Fin (M + 1),
            ‖partialFractionEval
                (∑ k : Fin (N + 1), Polynomial.C (p.1 k) * arnoldiBasisPoly z N k)
                ζ p.2 (z i) - f (z i)‖ ^ 2)) := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_equispaced_half_distance_pole_discretization hγ hdisj
  refine ⟨max M₁ (N + ν), lt_of_lt_of_le hM₁_pos (le_max_left _ _), fun M hM ↦ ?_⟩
  dsimp only
  let z : Fin (M + 1) → ℂ := fun k ↦ γ ((k : ℝ) / (M : ℝ))
  have hM_ge₁ : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM_ge₂ : N + ν ≤ M := (le_max_right _ _).trans hM
  have hM_pos : 0 < M := hM₁_pos.trans_le hM_ge₁
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  obtain ⟨hz_disj, hz_half⟩ := hM₁ M hM_ge₁
  have hz_inj : Function.Injective z := by
    intro a b hab
    have hdiv_eq : (a : ℝ) / (M : ℝ) = (b : ℝ) / (M : ℝ) :=
      hγ_inj (div_mem_Icc_zero_one hM_pos a) (div_mem_Icc_zero_one hM_pos b) hab
    have hcast_eq : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      have hmul := congrArg (· * (M : ℝ)) hdiv_eq
      simpa [div_mul_cancel₀ _ hM_ne] using hmul
    exact Fin.ext (Nat.cast_injective hcast_eq)
  have hcard : N + 1 + ν ≤ (Finset.univ.image z).card := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
    omega
  exact ⟨hz_half, existsUnique_prescribedPoles_leastSquares hζ hz_disj hcard (f ∘ z)⟩

end PoleDistanceDiscretization

end Papers.arxiv_2512_06140
