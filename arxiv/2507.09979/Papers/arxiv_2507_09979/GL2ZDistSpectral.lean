module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Papers.arxiv_2507_09979.GL2ZDistCyclicity

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Upper-Half-Plane Coordinates and Spherical Family PDE on $\mathcal{H}_+$

This module develops the upper-half-plane reduction of the spherical principal series orbit
$h \mapsto \nu(g \mapsto \phi_{O_2}(gh))$ on $\mathcal{V}_\gamma^{(t)}$
(`HBGL2Qv2.tex:1095-1107, 1119-1142`):

- Upper-half-plane $\mathrm{GL}_2(\mathbb{R})$ coordinates `uhpGL x y`, their left
  $\mathrm{GL}_2(\mathbb{Z})$ and $\mathrm{SL}_2(\mathbb{Z})$ transformation laws up to
  right $O_2(\mathbb{R})$ factors, and the global Iwasawa reduction of every
  $h \in \mathrm{GL}_2(\mathbb{R})$.
- The smooth upper-half-plane spherical family `uhpSpherical` and its explicit $x, y$-partials up
  to second order satisfying `-y² (v_xx + v_yy) = s_E (1 - s_E) v`.

All declarations are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix Filter Real Complex
open scoped Topology

/-! ### 1. Upper-half-plane coordinates `uhpGL` and `GL₂(ℤ)` / `O₂(ℝ)` factorizations -/

/-- Upper-half-plane matrix representative `[[√y, x / √y], [0, (√y)⁻¹]]` in `GL (Fin 2) ℝ` for
`0 < y` (and `1` for `y ≤ 0`). -/
@[expose] def uhpGL (x y : ℝ) : GL (Fin 2) ℝ :=
  if hy : 0 < y then
    { val := Matrix.of ![![Real.sqrt y, x / Real.sqrt y], ![0, (Real.sqrt y)⁻¹]]
      inv := Matrix.of ![![(Real.sqrt y)⁻¹, -x / Real.sqrt y], ![0, Real.sqrt y]]
      val_inv := by
        have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
        field_simp [hs]; ring
      inv_val := by
        have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
        field_simp [hs]; ring }
  else 1

theorem uhpGL_coe {x y : ℝ} (hy : 0 < y) :
    (uhpGL x y : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.sqrt y, x / Real.sqrt y], ![0, (Real.sqrt y)⁻¹]] := by
  simp [uhpGL, hy]

theorem uhpGL_det {x y : ℝ} (hy : 0 < y) :
    (uhpGL x y : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [uhpGL_coe hy, Matrix.det_fin_two_of]
  simp [mul_inv_cancel₀ hs]

theorem uhpGL_eq_upperHalfPlaneRep {x y : ℝ} (hy : 0 < y) :
    uhpGL x y = upperHalfPlaneRep ⟨⟨x, y⟩, hy⟩ 1 zero_lt_one := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  ext i j
  rw [uhpGL_coe hy, upperHalfPlaneRep_coe]
  fin_cases i <;> fin_cases j <;> simp [Real.sqrt_one, one_div]
  · field_simp [hs]; exact Real.sq_sqrt hy.le
  · ring

/-- Left translation by `gl2ZGenT` shifts `x` by `1`: `T * uhpGL x y = uhpGL (x + 1) y`. -/
theorem uhpGL_gl2ZGenT_mul {x y : ℝ} (hy : 0 < y) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenT * uhpGL x y =
      uhpGL (x + 1) y := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, uhpGL_coe hy, uhpGL_coe hy]
  fin_cases i <;> fin_cases j <;>
    simp [gl2ZGenT_coe, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hs]

/-- Left reflection by `gl2ZGenR` negates `x` up to right multiplication by `O₂(ℝ)`. -/
theorem uhpGL_gl2ZGenR_mul {x y : ℝ} (hy : 0 < y) :
    ∃ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenR * uhpGL x y =
        uhpGL (-x) y * k := by
  let kR : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenR
  have hkR : (kR : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kR, gl2ZGenR_coe, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  refine ⟨kR, hkR, ?_⟩
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    uhpGL_coe hy, uhpGL_coe hy]
  fin_cases i <;> fin_cases j <;>
    simp [kR, gl2ZGenR_coe, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

private def orthRow1 (u v sgn : ℝ) (huv : u ^ 2 + v ^ 2 = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    GL (Fin 2) ℝ where
  val := Matrix.of ![![sgn * u, -sgn * v], ![v, u]]
  inv := Matrix.of ![![sgn * u, v], ![-sgn * v, u]]
  val_inv := by
    rcases hsgn with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  inv_val := by
    rcases hsgn with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

private lemma orthRow1_mem {u v sgn : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    (orthRow1 u v sgn huv hsgn : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  rcases hsgn with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [orthRow1, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Reflection across the unit circle:
`gl2ZGenS * uhpGL x y = uhpGL (x / (x²+y²)) (y / (x²+y²)) * k` with `k ∈ O₂(ℝ)`. -/
theorem uhpGL_gl2ZGenS_mul {x y : ℝ} (hy : 0 < y) :
    ∃ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS * uhpGL x y =
        uhpGL (x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) * k := by
  have hr2 : 0 < x ^ 2 + y ^ 2 := by positivity
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr2
  have hrsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr2.le
  have hy' : 0 < y / (x ^ 2 + y ^ 2) := div_pos hy hr2
  have huv : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hrsq, div_self hr2.ne']
  let k := orthRow1 (x / r) (y / r) (-1) huv (Or.inr rfl)
  refine ⟨k, orthRow1_mem huv (Or.inr rfl), ?_⟩
  have hsy : Real.sqrt (y / (x ^ 2 + y ^ 2)) = Real.sqrt y / r := Real.sqrt_div hy.le _
  have hsy0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hS : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![1, 0]] := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [gl2ZGenS_coe]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    hS, uhpGL_coe hy, uhpGL_coe hy']
  dsimp [k, orthRow1]
  apply Matrix.ext
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hsy]; field_simp [hr.ne', hsy0]; rw [Real.sq_sqrt hy.le, hrsq]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hsy]; field_simp [hr.ne', hsy0]; rw [Real.sq_sqrt hy.le, hrsq]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hsy]; field_simp [hr.ne', hsy0]; nlinarith [Real.sq_sqrt hy.le]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hsy]; field_simp [hr.ne', hsy0]; ring

/-- Left action of any `γ : Matrix.SpecialLinearGroup (Fin 2) ℤ` on `uhpGL x y` reduces to
`uhpGL (γ • τ).re (γ • τ).im` up to a right factor in `O₂(ℝ)`. -/
theorem uhpGL_sl2Z_mul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {x y : ℝ} (hy : 0 < y) :
    ∃ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (γ : GL (Fin 2) ℤ) * uhpGL x y =
        uhpGL ((γ • (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane) : UpperHalfPlane)).re
          ((γ • (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane) : UpperHalfPlane)).im * k := by
  let τ : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩
  let τ' : UpperHalfPlane := γ • τ
  let a : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)
  let b : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)
  let c : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)
  let d : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)
  have hdet : a * d - b * c = 1 := by
    have h1 : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.2
    rw [Matrix.det_fin_two] at h1
    dsimp [a, b, c, d]
    exact_mod_cast h1
  have hr2 : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := by
    by_contra hle
    have h1 : c * x + d = 0 := by nlinarith [sq_nonneg (c * x + d), sq_nonneg (c * y)]
    have h2 : c * y = 0 := by nlinarith [sq_nonneg (c * x + d), sq_nonneg (c * y)]
    have hc : c = 0 := (mul_eq_zero.mp h2).resolve_right hy.ne'
    rw [hc, zero_mul, zero_add] at h1
    rw [hc, h1, mul_zero, mul_zero, sub_self] at hdet
    norm_num at hdet
  let r : ℝ := Real.sqrt ((c * x + d) ^ 2 + (c * y) ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr2
  have hrsq : r ^ 2 = (c * x + d) ^ 2 + (c * y) ^ 2 := Real.sq_sqrt hr2.le
  have hnormSq : Complex.normSq ((c : ℂ) * (τ : ℂ) + (d : ℂ)) = r ^ 2 := by
    rw [Complex.normSq_apply, hrsq]
    simp [τ]; ring
  have hsmul_coe : ((τ' : UpperHalfPlane) : ℂ) =
      ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    simpa [τ', a, b, c, d] using UpperHalfPlane.coe_specialLinearGroup_apply γ τ
  have hre' : τ'.re = ((a * x + b) * (c * x + d) + a * c * y ^ 2) / r ^ 2 := by
    rw [← UpperHalfPlane.coe_re, hsmul_coe, Complex.div_re, hnormSq]
    simp only [τ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    ring
  have him' : τ'.im = y / r ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hsmul_coe, Complex.div_im, hnormSq]
    simp only [τ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    have hnum : (a * y) * (c * x + d) - (a * x + b) * (c * y) = y := by linear_combination y * hdet
    rw [← sub_div, hnum]
  have huv : ((c * x + d) / r) ^ 2 + (c * y / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hrsq, div_self hr2.ne']
  let k := orthRow1 ((c * x + d) / r) (c * y / r) 1 huv (Or.inl rfl)
  refine ⟨k, orthRow1_mem huv (Or.inl rfl), ?_⟩
  have hsy : Real.sqrt τ'.im = Real.sqrt y / r := by
    rw [him', Real.sqrt_div hy.le, Real.sqrt_sq hr.le]
  have hsy0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hmap : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (γ : GL (Fin 2) ℤ) :
      GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![a, b], ![c, d]] := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [a, b, c, d]
  apply Units.ext
  change ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (γ : GL (Fin 2) ℤ) *
      uhpGL x y : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    ((uhpGL τ'.re τ'.im * k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    hmap, uhpGL_coe hy, uhpGL_coe τ'.im_pos]
  dsimp [k, orthRow1]
  apply Matrix.ext
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, one_mul]
    rw [hsy, hre']; field_simp [hr.ne', hsy0]; rw [Real.sq_sqrt hy.le, hrsq]
    linear_combination y * (c * x + d) * hdet
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_one_mul]
    rw [hsy, hre']; field_simp [hr.ne', hsy0]; rw [Real.sq_sqrt hy.le, hrsq]
    linear_combination (-c * y ^ 2) * hdet
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [hsy]; field_simp [hr.ne', hsy0]; rw [Real.sq_sqrt hy.le]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add]
    rw [hsy]; field_simp [hr.ne', hsy0]

/-- Every element `h : GL (Fin 2) ℝ` factors as `((λ • 1) : GL (Fin 2) ℝ) * uhpGL x y * k` with
`0 < λ`, `0 < y`, and `k ∈ O₂(ℝ)`. -/
theorem gl2R_eq_scalar_mul_uhpGL_mul_orthogonal (h : GL (Fin 2) ℝ) :
    ∃ (lam : ℝ) (hlam : 0 < lam) (x y : ℝ) (_ : 0 < y) (k : GL (Fin 2) ℝ),
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      h = (Matrix.GeneralLinearGroup.mkOfDetNeZero (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          exact pow_ne_zero 2 hlam.ne')) *
        uhpGL x y * k := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (h : Matrix (Fin 2) (Fin 2) ℝ)
  let p : ℝ := M 0 0; let q : ℝ := M 0 1; let r : ℝ := M 1 0; let s : ℝ := M 1 1
  have hdet_ne : M.det ≠ 0 := h.det_ne_zero
  have hD2 : 0 < r ^ 2 + s ^ 2 := by
    by_contra hle
    have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
    have hs0 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
    apply hdet_ne; rw [Matrix.det_fin_two]; simp [r, s, hr0, hs0]
  let D : ℝ := Real.sqrt (r ^ 2 + s ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr hD2
  have hDsq : D ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt hD2.le
  let sgn : ℝ := if 0 < M.det then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hsgn_mul : sgn * |M.det| = M.det := by
    dsimp [sgn]; split_ifs with hd
    · rw [one_mul, abs_of_pos hd]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hd) hdet_ne), neg_neg]
  let A : ℝ := |M.det| / D
  have hA : 0 < A := div_pos (abs_pos.mpr hdet_ne) hD
  let B : ℝ := (p * r + q * s) / D
  let lam : ℝ := Real.sqrt |M.det|
  have hlam : 0 < lam := Real.sqrt_pos.mpr (abs_pos.mpr hdet_ne)
  let y : ℝ := A / D
  have hy : 0 < y := div_pos hA hD
  let x : ℝ := B / D
  have huv : (s / D) ^ 2 + (r / D) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hDsq, add_comm, div_self hD2.ne']
  let k := orthRow1 (s / D) (r / D) sgn huv hsgn
  refine ⟨lam, hlam, x, y, hy, k, orthRow1_mem huv hsgn, ?_⟩
  have hsy : Real.sqrt y = Real.sqrt A / Real.sqrt D := Real.sqrt_div hA.le D
  have hl_split : lam = Real.sqrt A * Real.sqrt D := by
    rw [← Real.sqrt_mul hA.le]; dsimp [lam, A]; rw [div_mul_cancel₀ _ hD.ne']
  have hlA : lam * Real.sqrt y = A := by
    rw [hl_split, hsy]; field_simp [(Real.sqrt_pos.mpr hD).ne']; exact Real.sq_sqrt hA.le
  have hlB : lam * (x / Real.sqrt y) = B := by
    rw [hl_split, hsy]; dsimp [x]
    field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hD).ne']
    rw [Real.sq_sqrt hD.le]; ring
  have hlD : lam * (Real.sqrt y)⁻¹ = D := by
    rw [hl_split, hsy]; field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hD).ne']
    exact Real.sq_sqrt hD.le
  have hdet_eq : p * s - q * r = M.det := (Matrix.det_fin_two M).symm
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, uhpGL_coe hy]
  change M = _
  dsimp [k, orthRow1]
  apply Matrix.ext
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, mul_one,
      mul_zero, zero_mul, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change p = lam * Real.sqrt y * (sgn * (s / D)) + lam * (x / Real.sqrt y) * (r / D)
    rw [hlA, hlB]; dsimp [A, B]; field_simp [hD.ne']
    rw [hDsq]; linear_combination s * hdet_eq - s * hsgn_mul
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, mul_one,
      mul_zero, zero_mul, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change q = lam * Real.sqrt y * (-sgn * (r / D)) + lam * (x / Real.sqrt y) * (s / D)
    rw [hlA, hlB]; dsimp [A, B]; field_simp [hD.ne']
    rw [hDsq]; linear_combination (-r) * hdet_eq + r * hsgn_mul
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true, mul_one,
      mul_zero, zero_mul, zero_add, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change r = lam * (Real.sqrt y)⁻¹ * (r / D)
    rw [hlD]; field_simp [hD.ne']
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true, mul_one,
      mul_zero, zero_mul, zero_add, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change s = lam * (Real.sqrt y)⁻¹ * (s / D)
    rw [hlD]; field_simp [hD.ne']

/-- Scalar-plus-UHP reduction of any right translate `g ↦ sphericalInduced γ₁ γ₂ (g * h)`. -/
theorem sphericalInduced_right_eq_scalar_mul_uhpGL (γ₁ γ₂ : ℂ) (h : GL (Fin 2) ℝ) :
    ∃ (a : ℂ) (x y : ℝ) (_ : 0 < y),
      (fun g : GL (Fin 2) ℝ ↦ sphericalInduced γ₁ γ₂ (g * h)) =
        a • fun g : GL (Fin 2) ℝ ↦ sphericalInduced γ₁ γ₂ (g * uhpGL x y) := by
  obtain ⟨lam, hlam, x, y, hy, k, hk, h_eq⟩ := gl2R_eq_scalar_mul_uhpGL_mul_orthogonal h
  let s : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact pow_ne_zero 2 hlam.ne')
  have hs01 : (s : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp [s]
  refine ⟨borelChar γ₁ γ₂ s, x, y, hy, ?_⟩
  ext g
  have hs_comm : g * s = s * g := by
    apply Units.ext
    have hs_coe : (s : Matrix (Fin 2) (Fin 2) ℝ) = lam • 1 :=
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _
    rw [Units.val_mul, Units.val_mul, hs_coe, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul]
  rw [Pi.smul_apply, smul_eq_mul, h_eq, ← mul_assoc, sphericalInduced_mul_orthogonal _ _ _ k hk,
    ← mul_assoc g s (uhpGL x y), hs_comm, mul_assoc s g (uhpGL x y),
    isInPrincipalSeries_sphericalInduced γ₁ γ₂ s hs01]

/-! ### 2. Smooth upper-half-plane spherical family and hyperbolic Laplacian PDE -/

/-- Eisenstein eigenvalue parameter `s_E = (I * (γ₂ - γ₁) + 1) / 2`. -/
@[expose] def sEisenstein (γ₁ γ₂ : ℂ) : ℂ := (Complex.I * (γ₂ - γ₁) + 1) / 2

theorem sEisenstein_re (γ₁ γ₂ : ℂ) : (sEisenstein γ₁ γ₂).re = (1 + (γ₁ - γ₂).im) / 2 := by
  simp [sEisenstein]; ring

theorem two_sEisenstein_sub_one_ne_zero {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    2 * sEisenstein γ₁ γ₂ - 1 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.one_re, Complex.zero_re, sEisenstein_re] at hre
  linarith

/-- Quadratic form `a² y² + (a x + b)²` appearing in `sphericalInduced γ₁ γ₂ (g * uhpGL x y)`. -/
@[expose] def uhpQuad (x y a b : ℝ) : ℝ := a ^ 2 * y ^ 2 + (a * x + b) ^ 2

theorem uhpQuad_pos {x y : ℝ} (hy : 0 < y) {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    0 < uhpQuad x y a b := by
  have hQ : uhpQuad x y a b = (a * y) ^ 2 + (a * x + b) ^ 2 := by dsimp [uhpQuad]; ring
  by_contra hle
  have ha0 : a * y = 0 := by nlinarith [sq_nonneg (a * y), sq_nonneg (a * x + b), hQ]
  have hab0 : a * x + b = 0 := by nlinarith [sq_nonneg (a * y), sq_nonneg (a * x + b), hQ]
  have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right hy.ne'
  rw [ha, zero_mul, zero_add] at hab0
  rw [ha, hab0] at hab; norm_num at hab

private lemma uhpQuad_scale {x y a b r : ℝ} :
    uhpQuad x y (r * a) (r * b) = r ^ 2 * uhpQuad x y a b := by
  dsimp [uhpQuad]; ring

/-- Right translate `g ↦ sphericalInduced γ₁ γ₂ (g * uhpGL x y)`. -/
@[expose] def uhpSpherical (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  sphericalInduced γ₁ γ₂ (g * uhpGL x y)

theorem uhpSpherical_eq (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) (g : GL (Fin 2) ℝ) :
    uhpSpherical γ₁ γ₂ x y g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        (y : ℂ) ^ sEisenstein γ₁ γ₂ *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂) := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hdet : |((g * uhpGL x y : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
      |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, uhpGL_det hy, mul_one]
  have hsy0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hrow : ((g * uhpGL x y : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      ((g * uhpGL x y : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 =
      uhpQuad x y a b / y := by
    rw [Matrix.GeneralLinearGroup.coe_mul, uhpGL_coe hy]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, Fin.isValue, mul_zero, add_zero]
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    calc (a * Real.sqrt y) ^ 2 + (a * (x / Real.sqrt y) + b * (Real.sqrt y)⁻¹) ^ 2
        = a ^ 2 * Real.sqrt y ^ 2 + (a * x + b) ^ 2 * (Real.sqrt y ^ 2)⁻¹ := by
            field_simp [hsy0]
      _ = a ^ 2 * y + (a * x + b) ^ 2 * y⁻¹ := by rw [hsq]
      _ = uhpQuad x y a b / y := by dsimp [uhpQuad]; field_simp [hy.ne']
  have hQ_pos : 0 < uhpQuad x y a b := uhpQuad_pos hy (row_sq_sum_pos g)
  have hexp : (Complex.I * (γ₁ - γ₂) - 1) / 2 = -sEisenstein γ₁ γ₂ := by
    dsimp [sEisenstein]; ring
  rw [uhpSpherical, sphericalInduced_def, hdet, hrow, hexp, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hQ_pos.le hy.le, Complex.cpow_neg (y : ℂ) (sEisenstein γ₁ γ₂),
    div_inv_eq_mul]
  ring

private lemma isInPrincipalSeries_uhpHomog (γ₁ γ₂ : ℂ) (x y : ℝ) (hy : 0 < y) (m : ℕ)
    (P : ℝ → ℝ → ℂ) (hP : ∀ r a b : ℝ, P (r * a) (r * b) = (r : ℂ) ^ (2 * m) * P a b) :
    IsInPrincipalSeries γ₁ γ₂ (fun g ↦
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (m : ℂ)) *
        P ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) := by
  intro b hb g
  let r : ℝ := (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let s : ℝ := (b : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hr : r ≠ 0 := borel_zero_zero_ne_zero hb
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hs_pos : 0 < |s| := by
    refine abs_pos.mpr fun hs0 ↦ b.det_ne_zero ?_
    change (b : Matrix (Fin 2) (Fin 2) ℝ).det = 0
    rw [Matrix.det_fin_two]; simp [s, hs0, hb]
  obtain ⟨h00, h01⟩ := borel_mul_row0 hb g
  have hdet : |((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
      |r| * |s| * |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, abs_mul, Matrix.det_fin_two]
    simp [r, s, hb, abs_mul]
  have hQ_pos : 0 < uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) := uhpQuad_pos hy (row_sq_sum_pos g)
  have hQ_scale : ((uhpQuad x y (r * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
        (r * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^
        (-sEisenstein γ₁ γ₂ - (m : ℂ)) =
      ((|r| : ℝ) : ℂ) ^ (-2 * sEisenstein γ₁ γ₂ - 2 * (m : ℂ)) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (m : ℂ)) := by
    rw [uhpQuad_scale, ← sq_abs r, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) hQ_pos.le]
    congr 1
    rw [← Real.rpow_natCast |r| 2, ← Complex.cpow_mul_ofReal_nonneg hr_pos.le]
    congr 1; push_cast; ring
  have hr_pow : ((|r| : ℝ) : ℂ) ^ (-2 * sEisenstein γ₁ γ₂ - 2 * (m : ℂ)) * (r : ℂ) ^ (2 * m) =
      ((|r| : ℝ) : ℂ) ^ (-2 * sEisenstein γ₁ γ₂) := by
    have hr2 : (r : ℂ) ^ (2 * m) = ((|r| : ℝ) : ℂ) ^ (2 * (m : ℂ)) := by
      have h1 : (r : ℂ) ^ (2 * m) = ((|r| : ℝ) : ℂ) ^ (2 * m) := by
        rw [pow_mul, ← Complex.ofReal_pow, ← sq_abs r, Complex.ofReal_pow, ← pow_mul]
      rw [h1, ← Complex.cpow_natCast]; push_cast; rfl
    have hne : ((|r| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [hr2, ← Complex.cpow_add _ _ hne]
    congr 1; ring
  dsimp only
  rw [h00, h01, hdet, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg hr_pos.le hs_pos.le) (abs_nonneg _),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr_pos.le hs_pos.le,
    hQ_scale, hP, borelChar_def]
  have hchar : ((|r| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
      ((|r| : ℝ) : ℂ) ^ (-2 * sEisenstein γ₁ γ₂) =
      ((|r| : ℝ) : ℂ) ^ (Complex.I * γ₁ - 1 / 2) := by
    have hne : ((|r| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [← Complex.cpow_add _ _ hne]
    congr 1; dsimp [sEisenstein]; ring
  calc (((|r| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          ((|s| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) *
        (((|r| : ℝ) : ℂ) ^ (-2 * sEisenstein γ₁ γ₂ - 2 * (m : ℂ)) *
          ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
            ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (m : ℂ))) *
        ((r : ℂ) ^ (2 * m) *
          P ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
      = ((((|r| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            (((|r| : ℝ) : ℂ) ^ (-2 * sEisenstein γ₁ γ₂ - 2 * (m : ℂ)) * (r : ℂ) ^ (2 * m))) *
          ((|s| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) *
          (((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
              ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (m : ℂ)) *
            P ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) := by
          ring
    _ = _ := by rw [hr_pow, hchar]

/-- First `x`-partial derivative of `uhpSpherical γ₁ γ₂ x y`. -/
@[expose] def uhpSphericalX (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (y : ℂ) ^ s * ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1) *
    (-2 * s * (a : ℂ) * ((a * x + b : ℝ) : ℂ))

/-- Second `x`-partial derivative of `uhpSpherical γ₁ γ₂ x y`. -/
@[expose] def uhpSphericalXX (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let Q : ℝ := uhpQuad x y a b
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s - 2) *
    (2 * s * (a : ℂ) ^ 2 * (2 * (s + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (Q : ℂ)))

/-- First `y`-partial derivative of `uhpSpherical γ₁ γ₂ x y`. -/
@[expose] def uhpSphericalY (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (y : ℂ) ^ (s - 1) * ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1) *
    (s * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2))

/-- Second `y`-partial derivative of `uhpSpherical γ₁ γ₂ x y`. -/
@[expose] def uhpSphericalYY (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let Q : ℝ := uhpQuad x y a b
  let diff : ℂ := ((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (y : ℂ) ^ (s - 2) * ((Q : ℝ) : ℂ) ^ (-s - 2) *
    (s * (s - 1) * diff * (Q : ℂ) -
      2 * s * (s + 1) * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * diff -
      2 * s * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * (Q : ℂ))

private lemma isOpen_uhpDom :
    IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)

private lemma contDiff_uhpX : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst

private lemma contDiff_uhpY : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) :=
  contDiff_fst.comp contDiff_snd

private lemma contDiff_uhpTheta : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
  contDiff_snd.comp contDiff_snd

private lemma contDiff_uhpCos :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ (Real.cos p.2.2 : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_uhpTheta)

private lemma contDiff_uhpSin :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ (Real.sin p.2.2 : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_uhpTheta)

private lemma contDiff_uhpXC : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ (p.1 : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_uhpX

private lemma contDiff_uhpYC : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_uhpY

private lemma contDiffOn_uhpQuad_rot :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      uhpQuad p.1 p.2.1 (Real.cos p.2.2) (-Real.sin p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have hc : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.2.2) :=
    Real.contDiff_cos.comp contDiff_uhpTheta
  have hs : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ -Real.sin p.2.2) :=
    (Real.contDiff_sin.comp contDiff_uhpTheta).neg
  exact ((hc.pow 2).mul (contDiff_uhpY.pow 2)).add
    ((hc.mul contDiff_uhpX).add hs |>.pow 2) |>.contDiffOn

private lemma contDiffOn_ofReal_cpow_prod {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    (hf_pos : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), 0 < f p)
    (w : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ ((f p : ℝ) : ℂ) ^ w)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  rw [isOpen_uhpDom.contDiffOn_iff]
  exact fun p hp ↦
    contDiffAt_ofReal_cpow_const (hf.contDiffAt (isOpen_uhpDom.mem_nhds hp)) (hf_pos p hp) w

private lemma uhpQuad_rot_pos {x y θ : ℝ} (hy : 0 < y) :
    0 < uhpQuad x y (Real.cos θ) (-Real.sin θ) :=
  uhpQuad_pos hy (by rw [neg_sq, Real.cos_sq_add_sin_sq]; exact zero_lt_one)

private lemma contDiffOn_uhpTerm (w₁ w₂ : ℂ) {P : ℝ × ℝ × ℝ → ℂ} (hP : ContDiff ℝ ⊤ P) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      (p.2.1 : ℂ) ^ w₁ *
        ((uhpQuad p.1 p.2.1 (Real.cos p.2.2) (-Real.sin p.2.2) : ℝ) : ℂ) ^ w₂ * P p)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  ((contDiffOn_ofReal_cpow_prod contDiff_uhpY.contDiffOn (fun _ hp ↦ hp.2.1) w₁).mul
    (contDiffOn_ofReal_cpow_prod contDiffOn_uhpQuad_rot
      (fun _ hp ↦ uhpQuad_rot_pos hp.2.1) w₂)).mul hP.contDiffOn

private lemma abs_det_rotO2_false (θ : ℝ) :
    |((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  rw [rotO2_false_coe, Matrix.det_fin_two_of]
  simp only [neg_mul, sub_neg_eq_add, ← sq]
  rw [Real.cos_sq_add_sin_sq, abs_one]

private lemma rotO2_false_row0 (θ : ℝ) :
    ((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.cos θ ∧
      ((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -Real.sin θ := by
  simp [rotO2_false_coe]

theorem isSmoothPrincipalSeries_uhpSpherical (γ₁ γ₂ : ℂ) (x y : ℝ) :
    IsSmoothPrincipalSeries γ₁ γ₂ (uhpSpherical γ₁ γ₂ x y) :=
  isSmoothPrincipalSeries_right_mul (isSmoothPrincipalSeries_sphericalInduced γ₁ γ₂) (uhpGL x y)

theorem uhpSpherical_rotO2_contDiffOn (γ₁ γ₂ : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ uhpSpherical γ₁ γ₂ p.1 p.2.1 (rotO2 false p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  refine (contDiffOn_uhpTerm (sEisenstein γ₁ γ₂) (-sEisenstein γ₁ γ₂)
    (contDiff_const (c := (1 : ℂ)))).congr ?_
  rintro ⟨x, y, θ⟩ ⟨_, hy, _⟩
  rw [uhpSpherical_eq γ₁ γ₂ hy, abs_det_rotO2_false θ, Complex.ofReal_one, Complex.one_cpow,
    one_mul, mul_one, (rotO2_false_row0 θ).1, (rotO2_false_row0 θ).2]

theorem uhpSphericalX_rotO2_contDiffOn (γ₁ γ₂ : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ uhpSphericalX γ₁ γ₂ p.1 p.2.1 (rotO2 false p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have hP : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      -2 * sEisenstein γ₁ γ₂ * (Real.cos p.2.2 : ℂ) *
        ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ))) :=
    (contDiff_const.mul contDiff_uhpCos).mul
      ((contDiff_uhpCos.mul contDiff_uhpXC).sub contDiff_uhpSin)
  refine (contDiffOn_uhpTerm (sEisenstein γ₁ γ₂) (-sEisenstein γ₁ γ₂ - 1) hP).congr ?_
  rintro ⟨x, y, θ⟩ _
  dsimp only [uhpSphericalX]
  rw [abs_det_rotO2_false θ, Complex.ofReal_one, Complex.one_cpow, one_mul,
    (rotO2_false_row0 θ).1, (rotO2_false_row0 θ).2]
  push_cast; ring

theorem uhpSphericalXX_rotO2_contDiffOn (γ₁ γ₂ : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ uhpSphericalXX γ₁ γ₂ p.1 p.2.1 (rotO2 false p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have hZ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      (Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) :=
    (contDiff_uhpCos.mul contDiff_uhpXC).sub contDiff_uhpSin
  have hQ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2 +
        ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2) :=
    ((contDiff_uhpCos.pow 2).mul (contDiff_uhpYC.pow 2)).add (hZ.pow 2)
  have hP : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      2 * sEisenstein γ₁ γ₂ * (Real.cos p.2.2 : ℂ) ^ 2 *
        (2 * (sEisenstein γ₁ γ₂ + 1) *
          ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2 -
          ((Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2 +
            ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2))) :=
    (contDiff_const.mul (contDiff_uhpCos.pow 2)).mul ((contDiff_const.mul (hZ.pow 2)).sub hQ)
  refine (contDiffOn_uhpTerm (sEisenstein γ₁ γ₂) (-sEisenstein γ₁ γ₂ - 2) hP).congr ?_
  rintro ⟨x, y, θ⟩ _
  dsimp only [uhpSphericalXX]
  rw [abs_det_rotO2_false θ, Complex.ofReal_one, Complex.one_cpow, one_mul,
    (rotO2_false_row0 θ).1, (rotO2_false_row0 θ).2]
  dsimp only [uhpQuad]
  push_cast; ring

theorem uhpSphericalY_rotO2_contDiffOn (γ₁ γ₂ : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ uhpSphericalY γ₁ γ₂ p.1 p.2.1 (rotO2 false p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have hZ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      (Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) :=
    (contDiff_uhpCos.mul contDiff_uhpXC).sub contDiff_uhpSin
  have hP : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      sEisenstein γ₁ γ₂ * (((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2 -
        (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2)) :=
    contDiff_const.mul ((hZ.pow 2).sub ((contDiff_uhpCos.pow 2).mul (contDiff_uhpYC.pow 2)))
  refine (contDiffOn_uhpTerm (sEisenstein γ₁ γ₂ - 1) (-sEisenstein γ₁ γ₂ - 1) hP).congr ?_
  rintro ⟨x, y, θ⟩ _
  dsimp only [uhpSphericalY]
  rw [abs_det_rotO2_false θ, Complex.ofReal_one, Complex.one_cpow, one_mul,
    (rotO2_false_row0 θ).1, (rotO2_false_row0 θ).2]
  push_cast; ring

theorem uhpSphericalYY_rotO2_contDiffOn (γ₁ γ₂ : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ uhpSphericalYY γ₁ γ₂ p.1 p.2.1 (rotO2 false p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have hZ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      (Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) :=
    (contDiff_uhpCos.mul contDiff_uhpXC).sub contDiff_uhpSin
  have hDiff : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2 -
        (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2) :=
    (hZ.pow 2).sub ((contDiff_uhpCos.pow 2).mul (contDiff_uhpYC.pow 2))
  have hQ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2 +
        ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2) :=
    ((contDiff_uhpCos.pow 2).mul (contDiff_uhpYC.pow 2)).add (hZ.pow 2)
  have hAY : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2) :=
    (contDiff_uhpCos.pow 2).mul (contDiff_uhpYC.pow 2)
  have hP : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦
      sEisenstein γ₁ γ₂ * (sEisenstein γ₁ γ₂ - 1) *
          (((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2 -
            (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2) *
          ((Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2 +
            ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2) -
        2 * sEisenstein γ₁ γ₂ * (sEisenstein γ₁ γ₂ + 1) *
          ((Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2) *
          (((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2 -
            (Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2) -
        2 * sEisenstein γ₁ γ₂ * ((Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2) *
          ((Real.cos p.2.2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2 +
            ((Real.cos p.2.2 : ℂ) * (p.1 : ℂ) - (Real.sin p.2.2 : ℂ)) ^ 2)) :=
    (((contDiff_const.mul hDiff).mul hQ).sub ((contDiff_const.mul hAY).mul hDiff)).sub
      ((contDiff_const.mul hAY).mul hQ)
  refine (contDiffOn_uhpTerm (sEisenstein γ₁ γ₂ - 2) (-sEisenstein γ₁ γ₂ - 2) hP).congr ?_
  rintro ⟨x, y, θ⟩ _
  dsimp only [uhpSphericalYY]
  rw [abs_det_rotO2_false θ, Complex.ofReal_one, Complex.one_cpow, one_mul,
    (rotO2_false_row0 θ).1, (rotO2_false_row0 θ).2]
  dsimp only [uhpQuad]
  push_cast; ring

private lemma contDiff_of_uhpDom {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    {x y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ f (x, y, θ)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    fun _ _ ↦ ⟨trivial, hy, trivial⟩

theorem isSmoothPrincipalSeries_uhpSphericalX (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) :
    IsSmoothPrincipalSeries γ₁ γ₂ (uhpSphericalX γ₁ γ₂ x y) := by
  refine ⟨?_, contDiff_of_uhpDom (uhpSphericalX_rotO2_contDiffOn γ₁ γ₂) hy⟩
  have h := isInPrincipalSeries_uhpHomog γ₁ γ₂ x y hy 1
    (fun a b ↦ (y : ℂ) ^ sEisenstein γ₁ γ₂ * (-2 * sEisenstein γ₁ γ₂ * (a : ℂ) *
      ((a * x + b : ℝ) : ℂ)))
    fun r a b ↦ by push_cast; ring
  have heq : (fun g : GL (Fin 2) ℝ ↦
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (1 : ℕ)) *
        ((y : ℂ) ^ sEisenstein γ₁ γ₂ * (-2 * sEisenstein γ₁ γ₂ *
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) *
          (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ)))) =
      uhpSphericalX γ₁ γ₂ x y := by
    ext g; dsimp only [uhpSphericalX]; norm_num; ring
  rwa [heq] at h

theorem isSmoothPrincipalSeries_uhpSphericalXX (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) :
    IsSmoothPrincipalSeries γ₁ γ₂ (uhpSphericalXX γ₁ γ₂ x y) := by
  refine ⟨?_, contDiff_of_uhpDom (uhpSphericalXX_rotO2_contDiffOn γ₁ γ₂) hy⟩
  have h := isInPrincipalSeries_uhpHomog γ₁ γ₂ x y hy 2
    (fun a b ↦ (y : ℂ) ^ sEisenstein γ₁ γ₂ * (2 * sEisenstein γ₁ γ₂ * (a : ℂ) ^ 2 *
      (2 * (sEisenstein γ₁ γ₂ + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (uhpQuad x y a b : ℂ))))
    fun r a b ↦ by rw [uhpQuad_scale]; push_cast; ring
  have heq : (fun g : GL (Fin 2) ℝ ↦
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (2 : ℕ)) *
        ((y : ℂ) ^ sEisenstein γ₁ γ₂ * (2 * sEisenstein γ₁ γ₂ *
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 *
          (2 * (sEisenstein γ₁ γ₂ + 1) *
            (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
              (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) ^ 2 -
            (uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
              ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℂ))))) =
      uhpSphericalXX γ₁ γ₂ x y := by
    ext g; dsimp only [uhpSphericalXX]; norm_num; ring
  rwa [heq] at h

theorem isSmoothPrincipalSeries_uhpSphericalY (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) :
    IsSmoothPrincipalSeries γ₁ γ₂ (uhpSphericalY γ₁ γ₂ x y) := by
  refine ⟨?_, contDiff_of_uhpDom (uhpSphericalY_rotO2_contDiffOn γ₁ γ₂) hy⟩
  have h := isInPrincipalSeries_uhpHomog γ₁ γ₂ x y hy 1
    (fun a b ↦ (y : ℂ) ^ (sEisenstein γ₁ γ₂ - 1) * (sEisenstein γ₁ γ₂ *
      (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2)))
    fun r a b ↦ by push_cast; ring
  have heq : (fun g : GL (Fin 2) ℝ ↦
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (1 : ℕ)) *
        ((y : ℂ) ^ (sEisenstein γ₁ γ₂ - 1) * (sEisenstein γ₁ γ₂ *
          ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) ^ 2 -
            ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 * (y : ℂ) ^ 2)))) =
      uhpSphericalY γ₁ γ₂ x y := by
    ext g; dsimp only [uhpSphericalY]; norm_num; ring
  rwa [heq] at h

theorem isSmoothPrincipalSeries_uhpSphericalYY (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) :
    IsSmoothPrincipalSeries γ₁ γ₂ (uhpSphericalYY γ₁ γ₂ x y) := by
  refine ⟨?_, contDiff_of_uhpDom (uhpSphericalYY_rotO2_contDiffOn γ₁ γ₂) hy⟩
  have h := isInPrincipalSeries_uhpHomog γ₁ γ₂ x y hy 2
    (fun a b ↦ (y : ℂ) ^ (sEisenstein γ₁ γ₂ - 2) *
      (sEisenstein γ₁ γ₂ * (sEisenstein γ₁ γ₂ - 1) *
          (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * (uhpQuad x y a b : ℂ) -
        2 * sEisenstein γ₁ γ₂ * (sEisenstein γ₁ γ₂ + 1) * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 *
          (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) -
        2 * sEisenstein γ₁ γ₂ * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * (uhpQuad x y a b : ℂ)))
    fun r a b ↦ by rw [uhpQuad_scale]; push_cast; ring
  have heq : (fun g : GL (Fin 2) ℝ ↦
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - (2 : ℕ)) *
        ((y : ℂ) ^ (sEisenstein γ₁ γ₂ - 2) *
          (sEisenstein γ₁ γ₂ * (sEisenstein γ₁ γ₂ - 1) *
              ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
                (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) ^ 2 -
                ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 * (y : ℂ) ^ 2) *
              (uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
                ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℂ) -
            2 * sEisenstein γ₁ γ₂ * (sEisenstein γ₁ γ₂ + 1) *
              ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 * (y : ℂ) ^ 2 *
              ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
                (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) ^ 2 -
                ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 * (y : ℂ) ^ 2) -
            2 * sEisenstein γ₁ γ₂ * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 * (y : ℂ) ^ 2 *
              (uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
                ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℂ)))) =
      uhpSphericalYY γ₁ γ₂ x y := by
    ext g; dsimp only [uhpSphericalYY]; norm_num; ring
  rwa [heq] at h

private lemma hasDerivAt_ofReal_cpow_comp {u : ℝ → ℝ} {t u' : ℝ}
    (hu : HasDerivAt u u' t) (hu_pos : 0 < u t) (w : ℂ) :
    HasDerivAt (fun x : ℝ ↦ ((u x : ℝ) : ℂ) ^ w)
      (w * ((u t : ℝ) : ℂ) ^ (w - 1) * (u' : ℂ)) t := by
  by_cases hw : w = 0
  · simp only [hw, zero_mul]
    have hev : (fun x : ℝ ↦ ((u x : ℝ) : ℂ) ^ (0 : ℂ)) = fun _ ↦ 1 := by ext x; simp
    rw [hev]; exact hasDerivAt_const t 1
  · have hbase := hasDerivAt_ofReal_cpow_const hu_pos.ne' (r := w) hw
    refine (hbase.hasFDerivAt.comp_hasDerivAt t hu).congr_deriv ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]; ring

private lemma hasDerivAt_uhpQuad_x (x y a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ uhpQuad t y a b) (2 * a * (a * x + b)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 : HasDerivAt (fun t : ℝ ↦ (a * t + b) ^ 2) (2 * (a * x + b) * a) x := by
    have heq : (fun t : ℝ ↦ (a * t + b) ^ 2) = fun t ↦ (a * t + b) * (a * t + b) := by
      ext t; exact sq _
    rw [heq]
    exact (h1.mul h1).congr_deriv (by ring)
  have h3 := (hasDerivAt_const x (a ^ 2 * y ^ 2)).add h2
  refine h3.congr_deriv ?_
  ring

private lemma hasDerivAt_uhpQuad_y (x y a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ uhpQuad x t a b) (2 * a ^ 2 * y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t ^ 2) (a ^ 2 * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul (a ^ 2)
  exact (h1.add_const ((a * x + b) ^ 2)).congr_deriv (by ring)

theorem uhpSpherical_hasDerivAt_x (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ uhpSpherical γ₁ γ₂ t y g) (uhpSphericalX γ₁ γ₂ x y g) x := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let C₀ : ℂ := ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (y : ℂ) ^ s
  have hQ_pos : 0 < uhpQuad x y a b := uhpQuad_pos hy (row_sq_sum_pos g)
  have hcp := hasDerivAt_ofReal_cpow_comp (hasDerivAt_uhpQuad_x x y a b) hQ_pos (-s)
  have hfull := hcp.const_mul C₀
  have heq : (fun t ↦ uhpSpherical γ₁ γ₂ t y g) =
      fun t ↦ C₀ * ((uhpQuad t y a b : ℝ) : ℂ) ^ (-s) := by
    ext t; exact uhpSpherical_eq γ₁ γ₂ hy g
  rw [heq]
  refine hfull.congr_deriv ?_
  dsimp [uhpSphericalX, C₀, s]; push_cast; ring

theorem uhpSphericalX_hasDerivAt_x (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ uhpSphericalX γ₁ γ₂ t y g) (uhpSphericalXX γ₁ γ₂ x y g) x := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let C₀ : ℂ := ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (y : ℂ) ^ s
  have hQ_pos : 0 < uhpQuad x y a b := uhpQuad_pos hy (row_sq_sum_pos g)
  have hcp := hasDerivAt_ofReal_cpow_comp (hasDerivAt_uhpQuad_x x y a b) hQ_pos (-s - 1)
  have hlin : HasDerivAt (fun t : ℝ ↦ -2 * s * (a : ℂ) * ((a * t + b : ℝ) : ℂ))
      (-2 * s * (a : ℂ) ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((a * t + b : ℝ) : ℂ)) (a : ℂ) x := by
      simpa using (((hasDerivAt_id x).const_mul a).add_const b).ofReal_comp
    exact (h1.const_mul (-2 * s * (a : ℂ))).congr_deriv (by ring)
  have hprod := (hcp.mul hlin).const_mul C₀
  have heq : (fun t : ℝ ↦ uhpSphericalX γ₁ γ₂ t y g) =
      fun t ↦ C₀ * (((uhpQuad t y a b : ℝ) : ℂ) ^ (-s - 1) *
        (-2 * s * (a : ℂ) * ((a * t + b : ℝ) : ℂ))) := by
    ext t; dsimp [uhpSphericalX, C₀, s]; ring
  rw [heq]
  refine hprod.congr_deriv ?_
  have hexp : -s - 1 - 1 = -s - 2 := by ring
  have hQ_pow : ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1) =
      ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 2) * ((uhpQuad x y a b : ℝ) : ℂ) := by
    have hne : ((uhpQuad x y a b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
    calc ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1)
        = ((uhpQuad x y a b : ℝ) : ℂ) ^ ((-s - 2) + 1) := by congr 1; ring
      _ = ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 2) * ((uhpQuad x y a b : ℝ) : ℂ) ^ (1 : ℂ) :=
          Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  dsimp [uhpSphericalXX, C₀, s]
  rw [hexp, hQ_pow]
  push_cast; ring

theorem uhpSpherical_hasDerivAt_y (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ uhpSpherical γ₁ γ₂ x t g) (uhpSphericalY γ₁ γ₂ x y g) y := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let C₀ : ℂ := ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)
  have hQ_pos : 0 < uhpQuad x y a b := uhpQuad_pos hy (row_sq_sum_pos g)
  have hy_deriv : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1) * (1 : ℂ)) y :=
    hasDerivAt_ofReal_cpow_comp (hasDerivAt_id y) hy s
  have hcp := hasDerivAt_ofReal_cpow_comp (hasDerivAt_uhpQuad_y x y a b) hQ_pos (-s)
  have hev : (fun t : ℝ ↦ uhpSpherical γ₁ γ₂ x t g) =ᶠ[𝓝 y]
      fun t : ℝ ↦ C₀ * ((t : ℂ) ^ s * ((uhpQuad x t a b : ℝ) : ℂ) ^ (-s)) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [uhpSpherical_eq γ₁ γ₂ ht g, mul_assoc]
  refine ((hy_deriv.mul hcp).const_mul C₀).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hy_pow : (y : ℂ) ^ s = (y : ℂ) ^ (s - 1) * (y : ℂ) := by
    have hne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    calc (y : ℂ) ^ s = (y : ℂ) ^ ((s - 1) + 1) := by congr 1; ring
      _ = (y : ℂ) ^ (s - 1) * (y : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  have hQ_pow : ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s) =
      ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1) * ((uhpQuad x y a b : ℝ) : ℂ) := by
    have hne : ((uhpQuad x y a b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
    calc ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s)
        = ((uhpQuad x y a b : ℝ) : ℂ) ^ ((-s - 1) + 1) := by congr 1; ring
      _ = ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1) * ((uhpQuad x y a b : ℝ) : ℂ) ^ (1 : ℂ) :=
          Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  dsimp [uhpSphericalY, C₀, s]
  rw [hy_pow, hQ_pow]
  dsimp [uhpQuad]; push_cast; ring

theorem uhpSphericalY_hasDerivAt_y (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ uhpSphericalY γ₁ γ₂ x t g) (uhpSphericalYY γ₁ γ₂ x y g) y := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let C₀ : ℂ := ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)
  have hQ_pos : 0 < uhpQuad x y a b := uhpQuad_pos hy (row_sq_sum_pos g)
  have hy_deriv : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (s - 1))
      ((s - 1) * (y : ℂ) ^ (s - 1 - 1) * (1 : ℂ)) y :=
    hasDerivAt_ofReal_cpow_comp (hasDerivAt_id y) hy (s - 1)
  have hcp := hasDerivAt_ofReal_cpow_comp (hasDerivAt_uhpQuad_y x y a b) hQ_pos (-s - 1)
  have hdiff : HasDerivAt (fun t : ℝ ↦
      s * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (t : ℂ) ^ 2))
      (s * (-2 * (a : ℂ) ^ 2 * (y : ℂ))) y := by
    have ht2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (y : ℂ)) y := by
      have h1 : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * (y : ℂ) ^ 1) (y : ℂ) := hasDerivAt_pow 2 (y : ℂ)
      simpa using h1.comp_ofReal
    exact (((ht2.const_mul ((a : ℂ) ^ 2)).const_sub
      (((a * x + b : ℝ) : ℂ) ^ 2)).const_mul s).congr_deriv (by ring)
  have hprod := ((hy_deriv.mul hcp).mul hdiff).const_mul C₀
  have heq : (fun t : ℝ ↦ uhpSphericalY γ₁ γ₂ x t g) =
      fun t : ℝ ↦ C₀ * ((t : ℂ) ^ (s - 1) * ((uhpQuad x t a b : ℝ) : ℂ) ^ (-s - 1) *
        (s * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (t : ℂ) ^ 2))) := by
    ext t; dsimp [uhpSphericalY, C₀, s]; ring
  rw [heq]
  refine hprod.congr_deriv ?_
  have hy_pow : (y : ℂ) ^ (s - 1) = (y : ℂ) ^ (s - 2) * (y : ℂ) := by
    have hne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    calc (y : ℂ) ^ (s - 1) = (y : ℂ) ^ ((s - 2) + 1) := by congr 1; ring
      _ = (y : ℂ) ^ (s - 2) * (y : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  have hQ_pow : ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1) =
      ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 2) * ((uhpQuad x y a b : ℝ) : ℂ) := by
    have hne : ((uhpQuad x y a b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
    calc ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 1)
        = ((uhpQuad x y a b : ℝ) : ℂ) ^ ((-s - 2) + 1) := by congr 1; ring
      _ = ((uhpQuad x y a b : ℝ) : ℂ) ^ (-s - 2) * ((uhpQuad x y a b : ℝ) : ℂ) ^ (1 : ℂ) :=
          Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  have hexp1 : s - 1 - 1 = s - 2 := by ring
  have hexp2 : -s - 1 - 1 = -s - 2 := by ring
  dsimp [uhpSphericalYY, C₀, s]
  rw [hexp1, hexp2, hy_pow, hQ_pow]
  push_cast; ring

theorem uhpSpherical_laplacian (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y) (g : GL (Fin 2) ℝ) :
    -((y : ℂ) ^ 2) * (uhpSphericalXX γ₁ γ₂ x y g + uhpSphericalYY γ₁ γ₂ x y g) =
      sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂) * uhpSpherical γ₁ γ₂ x y g := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let Q : ℝ := uhpQuad x y a b
  have hQ_pos : 0 < Q := uhpQuad_pos hy (row_sq_sum_pos g)
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hQ_ne : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
  have hy_pow : (y : ℂ) ^ (s - 2) * (y : ℂ) ^ 2 = (y : ℂ) ^ s := by
    rw [← Complex.cpow_natCast (y : ℂ) 2, ← Complex.cpow_add _ _ hy_ne]
    congr 1; push_cast; ring
  have hQ_pow : (Q : ℂ) ^ (-s - 2) * (Q : ℂ) ^ 2 = (Q : ℂ) ^ (-s) := by
    rw [← Complex.cpow_natCast (Q : ℂ) 2, ← Complex.cpow_add _ _ hQ_ne]
    congr 1; push_cast; ring
  rw [uhpSpherical_eq γ₁ γ₂ hy g]
  dsimp only [uhpSphericalXX, uhpSphericalYY, a, b, s, Q]
  have halg : -((y : ℂ) ^ 2) *
      (((y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s - 2) *
          (2 * s * (a : ℂ) ^ 2 * (2 * (s + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (Q : ℂ)))) +
        ((y : ℂ) ^ (s - 2) * ((Q : ℝ) : ℂ) ^ (-s - 2) *
          (s * (s - 1) * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * (Q : ℂ) -
            2 * s * (s + 1) * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 *
              (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) -
            2 * s * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * (Q : ℂ)))) =
      ((y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s)) * (s * (1 - s)) := by
    calc -((y : ℂ) ^ 2) *
        (((y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s - 2) *
            (2 * s * (a : ℂ) ^ 2 * (2 * (s + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (Q : ℂ)))) +
          ((y : ℂ) ^ (s - 2) * ((Q : ℝ) : ℂ) ^ (-s - 2) *
            (s * (s - 1) * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * (Q : ℂ) -
              2 * s * (s + 1) * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 *
                (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) -
              2 * s * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * (Q : ℂ))))
        = ((y : ℂ) ^ (s - 2) * (y : ℂ) ^ 2) * ((Q : ℂ) ^ (-s - 2)) *
            (-(2 * s * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 *
                (2 * (s + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (Q : ℂ)) +
              (s * (s - 1) * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * (Q : ℂ) -
                2 * s * (s + 1) * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 *
                  (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) -
                2 * s * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * (Q : ℂ)))) +
          ((y : ℂ) ^ s - (y : ℂ) ^ (s - 2) * (y : ℂ) ^ 2) *
            (-(y : ℂ) ^ 2 * ((Q : ℝ) : ℂ) ^ (-s - 2) *
              (2 * s * (a : ℂ) ^ 2 * (2 * (s + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (Q : ℂ)))) := by
          ring
      _ = (y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s - 2) * (s * (1 - s) * (Q : ℂ) ^ 2) := by
          rw [hy_pow, sub_self, zero_mul, add_zero]
          congr 1
          dsimp [Q, uhpQuad]
          push_cast; ring
      _ = (y : ℂ) ^ s * (((Q : ℝ) : ℂ) ^ (-s - 2) * (Q : ℂ) ^ 2) * (s * (1 - s)) := by ring
      _ = _ := by rw [hQ_pow]
  calc -((y : ℂ) ^ 2) * _
      = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          (-((y : ℂ) ^ 2) * (((y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s - 2) *
            (2 * s * (a : ℂ) ^ 2 * (2 * (s + 1) * ((a * x + b : ℝ) : ℂ) ^ 2 - (Q : ℂ)))) +
            ((y : ℂ) ^ (s - 2) * ((Q : ℝ) : ℂ) ^ (-s - 2) *
              (s * (s - 1) * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * (Q : ℂ) -
                2 * s * (s + 1) * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 *
                  (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) -
                2 * s * (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * (Q : ℂ))))) := by ring
    _ = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          (((y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s)) * (s * (1 - s))) := by rw [halg]
    _ = _ := by ring

end HeckeBaxter
end Papers.arxiv_2507_09979
