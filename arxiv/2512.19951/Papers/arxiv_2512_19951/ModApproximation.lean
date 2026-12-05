module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_19951.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Chebyshev `ModP` Approximation and Paterson–Stockmeyer Evaluation (`arXiv:2512.19951` §4)

This module formalizes Section 4 (*Accurate Mod Function for CKKS*, `main.tex:304-382`) and
the analytical degree-monotonicity property behind Section 7.1.1 (`main.tex:668-675`) of
Yufei Zhou, *Efficient Mod Approximation and Its Applications to CKKS Ciphertexts*
(`arXiv:2512.19951`).

## Main definitions

* `Papers.arxiv_2512_19951.domainMap`: the affine map `f(x) = 2x / B - 1` sending `[0, B]`
  onto `[-1, 1]` (`main.tex:335`).
* `Papers.arxiv_2512_19951.chebyshevSystemMatrix`: the `(B + 1) × (D + 1)` Chebyshev evaluation
  matrix with `(k, i)`-entry `T_i(2k / B - 1)` (`main.tex:338-348`).
* `Papers.arxiv_2512_19951.chebyshevEval`: evaluation of a degree-`D` Chebyshev series at
  `domainMap B x`.
* `Papers.arxiv_2512_19951.chebyshevMinNormSolution`: the unique minimal `ℓ₂`-norm
  least-squares solution to Eq. (4) via `LinearMap.moorePenroseInverse` (`main.tex:349`).
* `Papers.arxiv_2512_19951.scaledCoeffs`: scaled Chebyshev coefficients `β_i = α_i / δ`
  (`main.tex:369-373`).

## Main results

* `Papers.arxiv_2512_19951.chebyshevT_eq_cos_arccos` and
  `Papers.arxiv_2512_19951.chebyshevT_recurrence`: Eqs. (1)–(2) (`main.tex:325-331`).
* `Papers.arxiv_2512_19951.chebyshevSystemMatrix_rank`: for `0 < B ≤ D`, the matrix of
  Eq. (4) has full row rank `B + 1` (`main.tex:378`).
* `Papers.arxiv_2512_19951.existsUnique_chebyshevMinNormSolution`: exact solvability and
  uniqueness of the minimal `ℓ₂`-norm solution to Eq. (4) (`main.tex:349, 669`).
* `Papers.arxiv_2512_19951.chebyshevMinNormSolution_norm_antitone`: the minimal `ℓ₂`-norm is
  non-increasing in the polynomial degree `D` (`main.tex:671`).
* `Papers.arxiv_2512_19951.scaled_chebyshevEval_modP` and
  `Papers.arxiv_2512_19951.exists_scaling_factor_lt_one`: exactness and `< 1` coefficient
  bound for the scaled representation Eq. (5) (`main.tex:369-376`).
* `Papers.arxiv_2512_19951.patersonStockmeyer_source_formula_counterexample`,
  `Papers.arxiv_2512_19951.patersonStockmeyer_repaired_eval`, and
  `Papers.arxiv_2512_19951.patersonStockmeyer_ccs_degree_bounds`: formalization of the
  Chebyshev Paterson–Stockmeyer decomposition (`main.tex:354-365`), documenting the index typos
  in the printed combination formula at `main.tex:362-364` and proving both the exact repaired
  identity and the Chen–Chillotti–Song degree-reduction invariants.
-/

public section

namespace Papers.arxiv_2512_19951

open Polynomial Polynomial.Chebyshev

/-! ### Chebyshev Polynomials of the First Kind (Eqs. 1–2, `main.tex:324-331`) -/

/-- Trigonometric characterization of the Chebyshev polynomials of the first kind (Eq. 1,
`main.tex:326`): for `x ∈ [-1, 1]`, `T_n(x) = cos(n * arccos(x))`. -/
theorem chebyshevT_eq_cos_arccos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ (n : ℤ)).eval x = Real.cos ((n : ℝ) * Real.arccos x) := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  conv_lhs => rw [← hcos]
  simp

/-- Recursive definition of the Chebyshev polynomials of the first kind (Eq. 2, `main.tex:330`):
`T_0 = 1`, `T_1 = X`, and `T_{n + 2} = 2 X T_{n + 1} - T_n`. -/
theorem chebyshevT_recurrence (R : Type*) [CommRing R] (n : ℕ) :
    T R 0 = 1 ∧ T R 1 = X ∧ T R ((n + 2 : ℕ) : ℤ) = 2 * X * T R ((n + 1 : ℕ) : ℤ) - T R n := by
  refine ⟨T_zero R, T_one R, ?_⟩
  simp [Nat.cast_add]

/-- Giant-step doubling identity `T_{2n}(u) = 2 * T_n(u)^2 - 1` used to generate the giant-step
powers `gs = (T_k(u), T_{2k}(u), ..., T_{2^{m-1}k}(u))` (`main.tex:358`). -/
theorem chebyshevT_double_eval {R : Type*} [CommRing R] (n : ℤ) (u : R) :
    (T R (2 * n)).eval u = 2 * ((T R n).eval u) ^ 2 - 1 := by
  rw [T_mul, eval_comp, T_two]
  simp

/-! ### Affine Domain Mapping (Eq. 3, `main.tex:333-336`) -/

/-- Affine mapping `f(x) = 2x / B - 1` mapping `[0, B]` onto `[-1, 1]` (Eq. 3,
`main.tex:335`). -/
noncomputable def domainMap (B : ℕ) (x : ℝ) : ℝ :=
  2 * x / (B : ℝ) - 1

/-- `domainMap B 0 = -1`. -/
@[simp]
theorem domainMap_zero (B : ℕ) : domainMap B 0 = -1 := by
  simp [domainMap]

/-- `domainMap B B = 1` whenever `B ≠ 0`. -/
theorem domainMap_self {B : ℕ} (hB : B ≠ 0) : domainMap B (B : ℝ) = 1 := by
  have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB
  unfold domainMap
  field_simp [hB']
  ring

/-- For `0 < B`, `domainMap B` maps `[0, B]` into `[-1, 1]`. -/
theorem domainMap_mem_Icc {B : ℕ} (hB : 0 < B) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (B : ℝ)) :
    domainMap B x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  unfold domainMap
  constructor
  · have : 0 ≤ 2 * x / (B : ℝ) := div_nonneg (by linarith [hx.1]) hBpos.le
    linarith
  · have : 2 * x / (B : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hBpos]
      linarith [hx.2]
    linarith

/-- For `B ≠ 0`, `domainMap B` is injective on `ℝ`. -/
theorem domainMap_injective {B : ℕ} (hB : B ≠ 0) : Function.Injective (domainMap B) := by
  intro x y hxy
  have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB
  unfold domainMap at hxy
  have h1 : 2 * x / (B : ℝ) = 2 * y / (B : ℝ) := by linarith
  have h2 : 2 * x = 2 * y := (div_left_inj₀ hB').mp h1
  linarith

/-- For `0 < B`, the `B + 1` sample nodes `domainMap B k` (`k : Fin (B + 1)`) are pairwise
distinct. -/
theorem domainMap_fin_injective {B : ℕ} (hB : 0 < B) :
    Function.Injective (fun k : Fin (B + 1) ↦ domainMap B (k.val : ℝ)) := by
  intro i j hij
  have hcast : (i.val : ℝ) = (j.val : ℝ) := domainMap_injective hB.ne' hij
  exact Fin.ext (Nat.cast_injective hcast)

/-! ### Chebyshev Interpolation System Eq. (4) (`main.tex:337-349, 378`) -/

/-- The `(B + 1) × (D + 1)` coefficient matrix of the Chebyshev interpolation system Eq. (4)
(`\label{eq:approx_system1}`, `main.tex:338-348`), with `(k, i)`-entry `T_i(2k / B - 1)`. -/
noncomputable def chebyshevSystemMatrix (B D : ℕ) : Matrix (Fin (B + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun k i ↦ (T ℝ (i.val : ℤ)).eval (domainMap B (k.val : ℝ))

/-- Entrywise formula for `chebyshevSystemMatrix`. -/
theorem chebyshevSystemMatrix_apply (B D : ℕ) (k : Fin (B + 1)) (i : Fin (D + 1)) :
    chebyshevSystemMatrix B D k i = (T ℝ (i.val : ℤ)).eval (domainMap B (k.val : ℝ)) := by
  rfl

/-- Target right-hand side vector `(k mod p)_{k = 0}^B` of Eq. (4) (`main.tex:342-345`). -/
noncomputable def modPTarget (B p : ℕ) : Fin (B + 1) → ℝ :=
  fun k ↦ (modP (k.val : ℤ) p : ℝ)

/-- Evaluation of the degree-`D` Chebyshev series `∑_{i=0}^D α_i T_i(2x / B - 1)` at `x : ℝ`. -/
noncomputable def chebyshevEval (B D : ℕ) (α : Fin (D + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (D + 1), α i * (T ℝ (i.val : ℤ)).eval (domainMap B x)

/-- Multiplying `chebyshevSystemMatrix B D` by coefficient vector `α` evaluates the Chebyshev
series at each integer sample point `k ∈ {0, ..., B}`. -/
theorem chebyshevSystemMatrix_mulVec (B D : ℕ) (α : Fin (D + 1) → ℝ) (k : Fin (B + 1)) :
    (chebyshevSystemMatrix B D).mulVec α k = chebyshevEval B D α (k.val : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, chebyshevSystemMatrix_apply, chebyshevEval, mul_comm]

/-- For `0 < B`, the square `(B + 1) × (B + 1)` Chebyshev evaluation matrix is nonsingular
(`det ≠ 0`). -/
theorem det_chebyshevSystemMatrix_square_ne_zero {B : ℕ} (hB : 0 < B) :
    (chebyshevSystemMatrix B B).det ≠ 0 := by
  let v : Fin (B + 1) → ℝ := fun k ↦ domainMap B (k.val : ℝ)
  let p : Fin (B + 1) → ℝ[X] := fun i ↦ T ℝ (i.val : ℤ)
  have hdeg : ∀ i : Fin (B + 1), (p i).natDegree ≤ i.val := by
    intro i
    simp [p, natDegree_T]
  let U : Matrix (Fin (B + 1)) (Fin (B + 1)) ℝ := Matrix.of fun r i ↦ (p i).coeff r.val
  have hfact : chebyshevSystemMatrix B B = Matrix.vandermonde v * U := by
    simpa [chebyshevSystemMatrix, v, p, U] using
      Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p hdeg
  have hupper : U.IsUpperTriangular := by
    intro r i hri
    change (T ℝ (i.val : ℤ)).coeff r.val = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hlt : i.val < r.val := hri
    simpa [natDegree_T] using hlt
  have hdetU : U.det = ∏ i : Fin (B + 1), (2 : ℝ) ^ (i.val - 1) := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (T ℝ (i.val : ℤ)).coeff i.val = (2 : ℝ) ^ (i.val - 1)
    have hnd : (T ℝ (i.val : ℤ)).natDegree = i.val := by simp [natDegree_T]
    have hlc : (T ℝ (i.val : ℤ)).leadingCoeff = (2 : ℝ) ^ (i.val - 1) := by
      simp
    rw [← hlc, Polynomial.leadingCoeff, hnd]
  have hdetU_ne : U.det ≠ 0 := by
    rw [hdetU]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ two_ne_zero
  have hdetV_ne : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (domainMap_fin_injective hB)
  rw [hfact, Matrix.det_mul]
  exact mul_ne_zero hdetV_ne hdetU_ne

/-- For `0 < B ≤ D`, the linear map `(chebyshevSystemMatrix B D).mulVecLin` is surjective onto
`Fin (B + 1) → ℝ`. -/
theorem chebyshevSystemMatrix_surjective {B D : ℕ} (hB : 0 < B) (hBD : B ≤ D) :
    Function.Surjective (chebyshevSystemMatrix B D).mulVecLin := by
  intro y
  have hdet : IsUnit (chebyshevSystemMatrix B B).det :=
    isUnit_iff_ne_zero.mpr (det_chebyshevSystemMatrix_square_ne_zero hB)
  let α₀ : Fin (B + 1) → ℝ := (chebyshevSystemMatrix B B)⁻¹.mulVec y
  let α : Fin (D + 1) → ℝ := fun i ↦ if hi : i.val < B + 1 then α₀ ⟨i.val, hi⟩ else 0
  refine ⟨α, ?_⟩
  ext k
  change (chebyshevSystemMatrix B D).mulVec α k = y k
  have hmul : (chebyshevSystemMatrix B D).mulVec α k =
      (chebyshevSystemMatrix B B).mulVec α₀ k := by
    simp only [Matrix.mulVec, dotProduct, chebyshevSystemMatrix_apply]
    have hle : B + 1 ≤ D + 1 := Nat.add_le_add_right hBD 1
    have hsub : ∑ i : Fin (D + 1),
        (T ℝ (i.val : ℤ)).eval (domainMap B (k.val : ℝ)) * α i =
        ∑ i ∈ Finset.univ.image (Fin.castLE hle),
          (T ℝ (i.val : ℤ)).eval (domainMap B (k.val : ℝ)) * α i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnot : ¬ j.val < B + 1 := by
        intro hlt
        apply hj
        refine Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
        ext; rfl
      dsimp only [α]
      rw [dite_eq_right hnot, mul_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hle hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [α, Fin.val_castLE]
    rw [dite_eq_left i.isLt]
  rw [hmul]
  have hinv : (chebyshevSystemMatrix B B).mulVec α₀ = y := by
    dsimp only [α₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact congrFun hinv k

/-- Clean version of surjectivity for `chebyshevSystemMatrix B D` onto `EuclideanSpace`. -/
theorem chebyshevSystemMatrix_toEuclideanLin_surjective {B D : ℕ} (hB : 0 < B) (hBD : B ≤ D) :
    Function.Surjective (chebyshevSystemMatrix B D).toEuclideanLin := by
  intro y
  obtain ⟨α, hα⟩ := chebyshevSystemMatrix_surjective hB hBD y.ofLp
  refine ⟨WithLp.toLp 2 α, ?_⟩
  ext k
  have h1 : ((chebyshevSystemMatrix B D).toEuclideanLin (WithLp.toLp 2 α)).ofLp k =
      (chebyshevSystemMatrix B D).mulVec α k := rfl
  have h2 := congrFun hα k
  exact h1.trans h2

/-- Full row rank theorem (`main.tex:378`): for `0 < B ≤ D`, the `(B + 1) × (D + 1)` coefficient
matrix of Eq. (4) has full rank `B + 1`. -/
theorem chebyshevSystemMatrix_rank {B D : ℕ} (hB : 0 < B) (hBD : B ≤ D) :
    (chebyshevSystemMatrix B D).rank = B + 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hrange : LinearMap.range (chebyshevSystemMatrix B D).toEuclideanLin = ⊤ :=
    LinearMap.range_eq_top.mpr (chebyshevSystemMatrix_toEuclideanLin_surjective hB hBD)
  rw [hrange, finrank_top, finrank_euclideanSpace_fin]

/-- Exact solvability of Eq. (4) (`main.tex:338-349, 378`): for any `0 < B ≤ D` and modulus `p`,
there exists a degree-`D` Chebyshev series matching `ModP(k, p)` at every integer
`k ∈ {0, ..., B}`. -/
theorem exists_chebyshev_modP_solution {B D : ℕ} (p : ℕ) (hB : 0 < B) (hBD : B ≤ D) :
    ∃ α : Fin (D + 1) → ℝ, ∀ k : Fin (B + 1),
      chebyshevEval B D α (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ) := by
  obtain ⟨α, hα⟩ := chebyshevSystemMatrix_surjective hB hBD (modPTarget B p)
  refine ⟨α, fun k ↦ ?_⟩
  rw [← chebyshevSystemMatrix_mulVec]
  exact congrFun hα k

/-! ### Minimal `ℓ₂`-Norm Least-Squares Solution (`main.tex:349, 669, 671`) -/

/-- The canonical minimal `ℓ₂`-norm least-squares solution to Eq. (4) (`main.tex:349`),
constructed via the Moore–Penrose pseudoinverse `LinearMap.moorePenroseInverse`. -/
noncomputable def chebyshevMinNormSolution (B D p : ℕ) : EuclideanSpace ℝ (Fin (D + 1)) :=
  (chebyshevSystemMatrix B D).toEuclideanLin.moorePenroseInverse
    (WithLp.toLp 2 (modPTarget B p))

/-- For `0 < B ≤ D`, `chebyshevMinNormSolution B D p` solves Eq. (4) exactly at all integer
points `k ∈ {0, ..., B}`. -/
theorem chebyshevMinNormSolution_solves {B D : ℕ} (p : ℕ) (hB : 0 < B) (hBD : B ≤ D)
    (k : Fin (B + 1)) :
    chebyshevEval B D (chebyshevMinNormSolution B D p).ofLp (k.val : ℝ) =
      (modP (k.val : ℤ) p : ℝ) := by
  have hcomp := (LinearMap.isMoorePenroseInverse_moorePenroseInverse
    (chebyshevSystemMatrix B D).toEuclideanLin).comp_eq_id_of_surjective
    (chebyshevSystemMatrix_toEuclideanLin_surjective hB hBD)
  have happly : (chebyshevSystemMatrix B D).toEuclideanLin (chebyshevMinNormSolution B D p) =
      WithLp.toLp 2 (modPTarget B p) := by
    have h := LinearMap.congr_fun hcomp (WithLp.toLp 2 (modPTarget B p))
    simpa [chebyshevMinNormSolution] using h
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (B + 1)) ↦ v.ofLp k) happly
  rw [← chebyshevSystemMatrix_mulVec]
  exact hk

private theorem moorePenrose_pythagorean_of_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (hA : Function.Surjective A) {y : F} {x : E} (hx : A x = y) :
    ‖x‖ ^ 2 = ‖A.moorePenroseInverse y‖ ^ 2 + ‖x - A.moorePenroseInverse y‖ ^ 2 := by
  have hmp := LinearMap.isMoorePenroseInverse_moorePenroseInverse A
  have hAB : A (A.moorePenroseInverse y) = y := by
    have hcomp := hmp.comp_eq_id_of_surjective hA
    simpa using LinearMap.congr_fun hcomp y
  have hker : A (x - A.moorePenroseInverse y) = 0 := by
    rw [map_sub, hx, hAB, sub_self]
  have horth : inner ℝ (A.moorePenroseInverse y) (x - A.moorePenroseInverse y) = 0 := by
    have hBAB : (A.moorePenroseInverse ∘ₗ A) (A.moorePenroseInverse y) = A.moorePenroseInverse y :=
      hmp.apply_apply_apply' y
    calc
      inner ℝ (A.moorePenroseInverse y) (x - A.moorePenroseInverse y)
          = inner ℝ ((A.moorePenroseInverse ∘ₗ A) (A.moorePenroseInverse y))
              (x - A.moorePenroseInverse y) := by rw [hBAB]
      _ = inner ℝ (A.moorePenroseInverse y)
              ((A.moorePenroseInverse ∘ₗ A) (x - A.moorePenroseInverse y)) :=
            hmp.isSymmetric_comp' (A.moorePenroseInverse y) (x - A.moorePenroseInverse y)
      _ = 0 := by simp [hker]
  have hdecomp : x = A.moorePenroseInverse y + (x - A.moorePenroseInverse y) := by abel
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, horth]
  ring

/-- Every exact solution `β` to Eq. (4) has `ℓ₂`-norm at least `‖chebyshevMinNormSolution B D p‖`
(`main.tex:349, 669`). -/
theorem chebyshevMinNormSolution_norm_le {B D : ℕ} (p : ℕ) (hB : 0 < B) (hBD : B ≤ D)
    {β : EuclideanSpace ℝ (Fin (D + 1))}
    (hβ : ∀ k : Fin (B + 1), chebyshevEval B D β.ofLp (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ)) :
    ‖chebyshevMinNormSolution B D p‖ ≤ ‖β‖ := by
  have hAβ : (chebyshevSystemMatrix B D).toEuclideanLin β = WithLp.toLp 2 (modPTarget B p) := by
    ext k
    change (chebyshevSystemMatrix B D).mulVec β.ofLp k = modPTarget B p k
    rw [chebyshevSystemMatrix_mulVec]
    exact hβ k
  have hpyth := moorePenrose_pythagorean_of_eq (chebyshevSystemMatrix B D).toEuclideanLin
    (chebyshevSystemMatrix_toEuclideanLin_surjective hB hBD) hAβ
  have hsq : ‖chebyshevMinNormSolution B D p‖ ^ 2 ≤ ‖β‖ ^ 2 := by
    change ‖(chebyshevSystemMatrix B D).toEuclideanLin.moorePenroseInverse
      (WithLp.toLp 2 (modPTarget B p))‖ ^ 2 ≤ ‖β‖ ^ 2
    linarith [sq_nonneg ‖β - (chebyshevSystemMatrix B D).toEuclideanLin.moorePenroseInverse
      (WithLp.toLp 2 (modPTarget B p))‖]
  nlinarith [norm_nonneg (chebyshevMinNormSolution B D p), norm_nonneg β]

/-- Existence and uniqueness of the minimal `ℓ₂`-norm solution to Eq. (4) (`main.tex:349, 669`). -/
theorem existsUnique_chebyshevMinNormSolution {B D : ℕ} (p : ℕ) (hB : 0 < B) (hBD : B ≤ D) :
    ∃! α : EuclideanSpace ℝ (Fin (D + 1)),
      (∀ k : Fin (B + 1), chebyshevEval B D α.ofLp (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ)) ∧
      ∀ β : EuclideanSpace ℝ (Fin (D + 1)),
        (∀ k : Fin (B + 1), chebyshevEval B D β.ofLp (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ)) →
        ‖α‖ ≤ ‖β‖ := by
  refine ⟨chebyshevMinNormSolution B D p,
    ⟨chebyshevMinNormSolution_solves p hB hBD,
      fun β hβ ↦ chebyshevMinNormSolution_norm_le p hB hBD hβ⟩, ?_⟩
  intro α ⟨hα_sol, hα_min⟩
  have hAα : (chebyshevSystemMatrix B D).toEuclideanLin α = WithLp.toLp 2 (modPTarget B p) := by
    ext k
    change (chebyshevSystemMatrix B D).mulVec α.ofLp k = modPTarget B p k
    rw [chebyshevSystemMatrix_mulVec]
    exact hα_sol k
  have hpyth := moorePenrose_pythagorean_of_eq (chebyshevSystemMatrix B D).toEuclideanLin
    (chebyshevSystemMatrix_toEuclideanLin_surjective hB hBD) hAα
  have hle : ‖α‖ ≤ ‖chebyshevMinNormSolution B D p‖ :=
    hα_min (chebyshevMinNormSolution B D p) (chebyshevMinNormSolution_solves p hB hBD)
  have hsq : ‖α‖ ^ 2 ≤ ‖chebyshevMinNormSolution B D p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg α) hle 2
  have hdiff0 : ‖α - chebyshevMinNormSolution B D p‖ = 0 := by
    change ‖α - (chebyshevSystemMatrix B D).toEuclideanLin.moorePenroseInverse
      (WithLp.toLp 2 (modPTarget B p))‖ = 0
    have hnn := norm_nonneg (α - (chebyshevSystemMatrix B D).toEuclideanLin.moorePenroseInverse
      (WithLp.toLp 2 (modPTarget B p)))
    change ‖α‖ ^ 2 ≤ ‖(chebyshevSystemMatrix B D).toEuclideanLin.moorePenroseInverse
      (WithLp.toLp 2 (modPTarget B p))‖ ^ 2 at hsq
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)

/-- Monotonicity of the minimal `ℓ₂`-norm in the polynomial degree `D` (`main.tex:671`):
increasing the degree from `D₁` to `D₂` adds free variables and never increases the minimal
`ℓ₂`-norm of the Chebyshev coefficient vector. -/
theorem chebyshevMinNormSolution_norm_antitone {B D₁ D₂ : ℕ} (p : ℕ)
    (hB : 0 < B) (hBD₁ : B ≤ D₁) (hD : D₁ ≤ D₂) :
    ‖chebyshevMinNormSolution B D₂ p‖ ≤ ‖chebyshevMinNormSolution B D₁ p‖ := by
  let α₁ := chebyshevMinNormSolution B D₁ p
  let β : EuclideanSpace ℝ (Fin (D₂ + 1)) :=
    WithLp.toLp 2 fun i : Fin (D₂ + 1) ↦ if hi : i.val < D₁ + 1 then α₁.ofLp ⟨i.val, hi⟩ else 0
  have hβ_sol : ∀ k : Fin (B + 1),
      chebyshevEval B D₂ β.ofLp (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ) := by
    intro k
    rw [← chebyshevMinNormSolution_solves p hB hBD₁ k]
    unfold chebyshevEval
    have hle : D₁ + 1 ≤ D₂ + 1 := Nat.add_le_add_right hD 1
    have hsub : ∑ i : Fin (D₂ + 1),
        β.ofLp i * (T ℝ (i.val : ℤ)).eval (domainMap B (k.val : ℝ)) =
        ∑ i ∈ Finset.univ.image (Fin.castLE hle),
          β.ofLp i * (T ℝ (i.val : ℤ)).eval (domainMap B (k.val : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnot : ¬ j.val < D₁ + 1 := by
        intro hlt
        apply hj
        refine Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
        ext; rfl
      dsimp only [β]
      rw [dite_eq_right hnot, zero_mul]
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hle hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [β, α₁, Fin.val_castLE]
    rw [dite_eq_left i.isLt]
  have hnorm_eq : ‖β‖ = ‖α₁‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hle : D₁ + 1 ≤ D₂ + 1 := Nat.add_le_add_right hD 1
    have hsub : ∑ i : Fin (D₂ + 1), ‖β.ofLp i‖ ^ 2 =
        ∑ i ∈ Finset.univ.image (Fin.castLE hle), ‖β.ofLp i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnot : ¬ j.val < D₁ + 1 := by
        intro hlt
        apply hj
        refine Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
        ext; rfl
      dsimp only [β]
      rw [dite_eq_right hnot, norm_zero, zero_pow two_ne_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hle hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [β, Fin.val_castLE]
    rw [dite_eq_left i.isLt]
  calc
    ‖chebyshevMinNormSolution B D₂ p‖ ≤ ‖β‖ :=
      chebyshevMinNormSolution_norm_le p hB (le_trans hBD₁ hD) hβ_sol
    _ = ‖α₁‖ := hnorm_eq

/-! ### Coefficient Scaling Factor `δ` (Eq. 5, `main.tex:367-376`) -/

/-- Scaled Chebyshev coefficients `β_i = α_i / δ` (`main.tex:369`). -/
noncomputable def scaledCoeffs {D : ℕ} (α : Fin (D + 1) → ℝ) (δ : ℝ) : Fin (D + 1) → ℝ :=
  fun i ↦ α i / δ

/-- Algebraic invariance of the scaled Chebyshev representation (Eq. 5, `main.tex:372`):
for any `δ ≠ 0`, `δ * ∑ β_i T_i(2x/B - 1) = ∑ α_i T_i(2x/B - 1)`. -/
theorem scaled_chebyshevEval_eq {B D : ℕ} (α : Fin (D + 1) → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    δ * chebyshevEval B D (scaledCoeffs α δ) x = chebyshevEval B D α x := by
  unfold chebyshevEval scaledCoeffs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hδ]

/-- If `α` solves Eq. (4) and `δ ≠ 0`, then the scaled Chebyshev representation Eq. (5) evaluates
to `ModP(k, p)` identically at every integer `k ∈ {0, ..., B}`. -/
theorem scaled_chebyshevEval_modP {B D p : ℕ} {α : Fin (D + 1) → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (hα : ∀ k : Fin (B + 1), chebyshevEval B D α (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ))
    (k : Fin (B + 1)) :
    δ * chebyshevEval B D (scaledCoeffs α δ) (k.val : ℝ) = (modP (k.val : ℤ) p : ℝ) := by
  rw [scaled_chebyshevEval_eq α hδ, hα k]

/-- Choosing `δ > max_i |α_i|` guarantees every scaled coefficient satisfies `|β_i| < 1`
(`main.tex:369, 375`). -/
theorem scaledCoeffs_abs_lt_one {D : ℕ} (α : Fin (D + 1) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ i : Fin (D + 1), |α i| < δ) (i : Fin (D + 1)) :
    |scaledCoeffs α δ i| < 1 := by
  unfold scaledCoeffs
  rw [abs_div, abs_of_pos hδ, div_lt_one hδ]
  exact hbound i

/-- Existence of a positive scaling factor `δ > 0` keeping all scaled Chebyshev coefficients
strictly below `1` in magnitude (`main.tex:375-376`). -/
theorem exists_scaling_factor_lt_one {D : ℕ} (α : Fin (D + 1) → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin (D + 1), |scaledCoeffs α δ i| < 1 := by
  let δ : ℝ := 1 + ∑ j : Fin (D + 1), |α j|
  have hsum_nn : 0 ≤ ∑ j : Fin (D + 1), |α j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hδ : 0 < δ := by linarith
  refine ⟨δ, hδ, fun i ↦ scaledCoeffs_abs_lt_one α hδ (fun j ↦ ?_) i⟩
  have hle : |α j| ≤ ∑ l : Fin (D + 1), |α l| :=
    Finset.single_le_sum (fun l _ ↦ abs_nonneg (α l)) (Finset.mem_univ j)
  linarith

/-- Error propagation under scaling by `δ`: an `ε`-accurate evaluation of the scaled Chebyshev
series produces a `|δ| * ε`-accurate evaluation of the unscaled series. -/
theorem scaled_chebyshevEval_error_bound {B D : ℕ} (α : Fin (D + 1) → ℝ) {δ x approx ε : ℝ}
    (hδ : δ ≠ 0) (herr : |approx - chebyshevEval B D (scaledCoeffs α δ) x| ≤ ε) :
    |δ * approx - chebyshevEval B D α x| ≤ |δ| * ε := by
  rw [← scaled_chebyshevEval_eq α hδ x, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left herr (abs_nonneg δ)

/-! ### Chebyshev Paterson–Stockmeyer Decomposition (`main.tex:350-365`) -/

/-- Exact repaired evaluation identity for the polynomial long-division steps in `main.tex:362-363`.
Given `f̃ = f + T_{k(2^{m-1} - 1)}`, `f̃ = T_{k 2^{m-1}} * q + r`, `r̃ = r - T_{k(2^{m-1} - 1)}`,
`r̃ = c * q + s`, and `s̃ = s + T_{k(2^{m-1} - 1)}`, we have
`f̃(u) = (T_{k 2^{m-1}}(u) + c(u)) * q(u) + s̃(u)` and
`f(u) = (T_{k 2^{m-1}}(u) + c(u)) * q(u) + s̃(u) - T_{k(2^{m-1} - 1)}(u)`. -/
theorem patersonStockmeyer_repaired_eval {f fTilde q r rTilde c s sTilde : ℝ[X]}
    (k m : ℕ) (u : ℝ)
    (hf : fTilde = f + T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ))
    (hdiv1 : fTilde = T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ) * q + r)
    (hr : rTilde = r - T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ))
    (hdiv2 : rTilde = c * q + s)
    (hs : sTilde = s + T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ)) :
    fTilde.eval u =
      ((T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ)).eval u + c.eval u) * q.eval u + sTilde.eval u ∧
    f.eval u =
      ((T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ)).eval u + c.eval u) * q.eval u + sTilde.eval u -
        (T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ)).eval u := by
  have hr_eq : r = c * q + sTilde := by
    rw [hs]
    linear_combination -hr + hdiv2
  have hfTilde_eq : fTilde = (T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ) + c) * q + sTilde := by
    rw [hdiv1, hr_eq]
    ring
  have hf_eq : f = (T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ) + c) * q + sTilde -
      T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ) := by
    linear_combination -hf + hfTilde_eq
  constructor
  · rw [hfTilde_eq]; simp
  · rw [hf_eq]; simp

/-- Concrete counterexample showing that the literal combination equation printed in `main.tex:364`
(`f̃(u) = (T_{k(2^{m-1}-1)}(u) + c(u)) q(u) + s̃(u) - T_{k(2^m-1)}(u)`) does not hold under the
definitions in `main.tex:362-363`, even for a valid polynomial `f = T_2` (`D = 2`, `k = 1`, `m = 2`,
`k(2^m - 1) = 3 > D`, `q = 1 ≠ 0`, exact polynomial Euclidean divisions) evaluated at `u = 0`. -/
theorem patersonStockmeyer_source_formula_counterexample :
    ∃ (k m D : ℕ) (f fTilde q r rTilde c s sTilde : ℝ[X]) (u : ℝ),
      0 < k ∧ 0 < m ∧ D < k * (2 ^ m - 1) ∧ f.natDegree = D ∧
      fTilde = f + T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ) ∧
      fTilde = T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ) * q + r ∧
      r.degree < (T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ)).degree ∧
      rTilde = r - T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ) ∧
      rTilde = c * q + s ∧
      s.degree < q.degree ∧
      sTilde = s + T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ) ∧
      fTilde.eval u ≠
        ((T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ)).eval u + c.eval u) * q.eval u + sTilde.eval u -
          (T ℝ ((k * (2 ^ m - 1) : ℕ) : ℤ)).eval u := by
  refine ⟨1, 2, 2, T ℝ 2, T ℝ 2 + T ℝ 1, 1, T ℝ 1, 0, 0, 0, T ℝ 1, 0, ?_⟩
  have hT1_eval : (T ℝ 1).eval 0 = 0 := by simp
  have hT2_eval : (T ℝ 2).eval 0 = -1 := by simp [T_two]
  have hT3_eval : (T ℝ 3).eval 0 = 0 := by
    have h3 : T ℝ 3 = 2 * X * T ℝ 2 - T ℝ 1 := by simpa using T_add_two ℝ 1
    rw [h3]
    simp
  refine ⟨by norm_num, by norm_num, by norm_num, by simp [natDegree_T], by norm_num,
    by norm_num, ?_, by norm_num, by simp, ?_, by simp, ?_⟩
  · simp [degree_T]
  · simp
  · norm_num [hT1_eval, hT2_eval, hT3_eval]

/-- Exact Chen–Chillotti–Song (2019) Chebyshev Paterson–Stockmeyer identity with top shift
`f̃ = f + T_{k(2^m - 1)}` (`main.tex:350-364`):
`f(u) = (T_{k 2^{m-1}}(u) + c(u)) * q(u) + s̃(u) - T_{k(2^m - 1)}(u)`. -/
theorem patersonStockmeyer_ccs_eval {f fTilde q r rTilde c s sTilde : ℝ[X]}
    (k m : ℕ) (u : ℝ)
    (hf : fTilde = f + T ℝ ((k * (2 ^ m - 1) : ℕ) : ℤ))
    (hdiv1 : fTilde = T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ) * q + r)
    (hr : rTilde = r - T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ))
    (hdiv2 : rTilde = c * q + s)
    (hs : sTilde = s + T ℝ ((k * (2 ^ (m - 1) - 1) : ℕ) : ℤ)) :
    f.eval u =
      ((T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ)).eval u + c.eval u) * q.eval u + sTilde.eval u -
        (T ℝ ((k * (2 ^ m - 1) : ℕ) : ℤ)).eval u := by
  have hr_eq : r = c * q + sTilde := by
    rw [hs]
    linear_combination -hr + hdiv2
  have hf_eq : f = (T ℝ ((k * 2 ^ (m - 1) : ℕ) : ℤ) + c) * q + sTilde -
      T ℝ ((k * (2 ^ m - 1) : ℕ) : ℤ) := by
    linear_combination -hf + hdiv1 + hr_eq
  rw [hf_eq]
  simp

/-- Recursive degree-reduction invariants for the Chen–Chillotti–Song Chebyshev Paterson–Stockmeyer
step (`main.tex:354-364`): when `k ≥ 1`, `m ≥ 2`, and `f.natDegree < k * (2^m - 1)`, the exact
Euclidean divisions of `f̃ = f + T_{k(2^m - 1)}` by `T_{k 2^{m-1}}` and of
`r̃ = r - T_{k(2^{m-1}-1)}` by `q` yield:
1. `q ≠ 0` and `q.natDegree = k * (2^(m-1) - 1)`,
2. `c.natDegree < k` (so `c` evaluates directly from the baby-step vector `bs`), and
3. `s.natDegree < k * (2^(m-1) - 1)` (preserving the recursive invariant for `s̃`). -/
theorem patersonStockmeyer_ccs_degree_bounds {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {f : ℝ[X]} (hdegf : f.natDegree < k * (2 ^ m - 1)) :
    let dTop := k * (2 ^ m - 1)
    let dMid := k * 2 ^ (m - 1)
    let dLow := k * (2 ^ (m - 1) - 1)
    let fTilde := f + T ℝ (dTop : ℤ)
    let q := fTilde / T ℝ (dMid : ℤ)
    let r := fTilde % T ℝ (dMid : ℤ)
    let rTilde := r - T ℝ (dLow : ℤ)
    let c := rTilde / q
    let s := rTilde % q
    let sTilde := s + T ℝ (dLow : ℤ)
    q ≠ 0 ∧ q.natDegree = dLow ∧ c.natDegree < k ∧ s.natDegree < dLow ∧
    ∀ u : ℝ,
      f.eval u =
        ((T ℝ (dMid : ℤ)).eval u + c.eval u) * q.eval u + sTilde.eval u -
          (T ℝ (dTop : ℤ)).eval u := by
  intro dTop dMid dLow fTilde q r rTilde c s sTilde
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [pow_succ, mul_comm]
  have hpow_ge : 2 ≤ 2 ^ (m - 1) := by
    have : 1 ≤ m - 1 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hdTop_eq : dTop = dMid + dLow := by
    dsimp only [dTop, dMid, dLow]
    rw [hpow]
    zify [show 1 ≤ 2 * 2 ^ (m - 1) by omega, show 1 ≤ 2 ^ (m - 1) by omega]
    ring
  have hdLow_pos : 0 < dLow := by
    dsimp only [dLow]
    have : 1 ≤ 2 ^ (m - 1) - 1 := by omega
    exact Nat.mul_pos hk this
  have hdMid_eq : dMid = dLow + k := by
    dsimp only [dMid, dLow]
    zify [show 1 ≤ 2 ^ (m - 1) by omega]
    ring
  have hdeg_fTilde : fTilde.natDegree = dTop := by
    dsimp only [fTilde]
    have hdeg_TTop : (T ℝ (dTop : ℤ)).natDegree = dTop := by simp [natDegree_T]
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (hdeg_TTop.symm ▸ hdegf),
      hdeg_TTop]
  have hfTilde_ne : fTilde ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_fTilde
    omega
  have hTMid_ne : T ℝ (dMid : ℤ) ≠ 0 := T_ne_zero ℝ (dMid : ℤ)
  have hdeg_TMid : (T ℝ (dMid : ℤ)).natDegree = dMid := by simp [natDegree_T]
  have hdiv1 : fTilde = T ℝ (dMid : ℤ) * q + r := by
    dsimp only [q, r]
    exact (EuclideanDomain.div_add_mod fTilde (T ℝ (dMid : ℤ))).symm
  have hdeg_r_lt : r.degree < (T ℝ (dMid : ℤ)).degree :=
    Polynomial.degree_mod_lt fTilde hTMid_ne
  have hnatDeg_r_lt : r.natDegree < dMid := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0, Polynomial.natDegree_zero]; omega
    · have h1 : (r.natDegree : WithBot ℕ) < (dMid : WithBot ℕ) := by
        simpa [Polynomial.degree_eq_natDegree hr0, degree_T] using hdeg_r_lt
      exact WithBot.coe_lt_coe.mp h1
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero, zero_add] at hdiv1
    rw [hdiv1] at hdeg_fTilde
    omega
  have hdeg_q : q.natDegree = dLow := by
    have hmul_ne : T ℝ (dMid : ℤ) * q ≠ 0 := mul_ne_zero hTMid_ne hq_ne
    have hdeg_mul : (T ℝ (dMid : ℤ) * q).natDegree = dMid + q.natDegree := by
      rw [Polynomial.natDegree_mul hTMid_ne hq_ne, hdeg_TMid]
    have hlt_mul : r.natDegree < (T ℝ (dMid : ℤ) * q).natDegree := by omega
    have hnd : fTilde.natDegree = (T ℝ (dMid : ℤ) * q).natDegree := by
      rw [hdiv1, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_mul]
    omega
  have hdeg_TLow : (T ℝ (dLow : ℤ)).natDegree = dLow := by simp [natDegree_T]
  have hnatDeg_rTilde_lt : rTilde.natDegree < dMid := by
    dsimp only [rTilde]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le r (T ℝ (dLow : ℤ)))
      (max_lt hnatDeg_r_lt (by omega))
  have hdiv2 : rTilde = c * q + s := by
    dsimp only [c, s]
    rw [mul_comm]
    exact (EuclideanDomain.div_add_mod rTilde q).symm
  have hdeg_s_lt : s.degree < q.degree := Polynomial.degree_mod_lt rTilde hq_ne
  have hnatDeg_s_lt : s.natDegree < dLow := by
    rcases eq_or_ne s 0 with hs0 | hs0
    · rw [hs0, Polynomial.natDegree_zero]; exact hdLow_pos
    · have h1 : (s.natDegree : WithBot ℕ) < (dLow : WithBot ℕ) := by
        simpa [Polynomial.degree_eq_natDegree hs0, Polynomial.degree_eq_natDegree hq_ne,
          hdeg_q] using hdeg_s_lt
      exact WithBot.coe_lt_coe.mp h1
  have hnatDeg_c_lt : c.natDegree < k := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, Polynomial.natDegree_zero]; exact hk
    · have hmul_ne : c * q ≠ 0 := mul_ne_zero hc0 hq_ne
      have hdeg_mul : (c * q).natDegree = c.natDegree + dLow := by
        rw [Polynomial.natDegree_mul hc0 hq_ne, hdeg_q]
      have hlt_mul : s.natDegree < (c * q).natDegree := by omega
      have hnd : rTilde.natDegree = (c * q).natDegree := by
        rw [hdiv2, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_mul]
      omega
  refine ⟨hq_ne, hdeg_q, hnatDeg_c_lt, hnatDeg_s_lt, fun u ↦ ?_⟩
  exact patersonStockmeyer_ccs_eval k m u rfl hdiv1 rfl hdiv2 rfl

end Papers.arxiv_2512_19951
