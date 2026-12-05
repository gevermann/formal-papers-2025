module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Jesus Gutierrez,
   Mohammad Soleymani, Eduard Jorswieck, "Rate Analysis and Optimization of LoS Beyond Diagonal
   RIS-assisted MIMO Systems", arXiv:2504.07647 (v1), https://arxiv.org/abs/2504.07647v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2504_07647.ChannelModel

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Rank-One Determinant Perturbation and MIMO Covariance Absorption

This module formalizes Proposition 1, Appendix A, and the covariance-absorption / optimal-phase
reduction in Section 3 of Santamaria, Gutierrez, Soleymani, and Jorswieck (`arXiv:2504.07647v1`):

1. **Rank-one determinant expansion & Appendix A (`\label{prop1new}`, Eq. (5)–(6a–c),
   Eq. (15)–(19))**: `rankOneGamma1`, `rankOneGamma2`, `rankOneGamma3`, `rankOneZ`, `rankOneDelta`,
   `appendixA_det_auxMatrix` (Eq. (16)–(17)), `appendixA_inv_auxMatrix` (Eq. (18)),
   `rankOneCapacitanceMatrix_eq`, `det_one_add_mul_conjTranspose_add_smul_colOuterProduct`, and
   `prop1_rankOneDetExpansion`.
2. **MIMO covariance absorption & optimal common phase (Eq. (9)–(11))**:
   `absorpMatrix`, `absorpTxVec`, `mimoReceiveGram_eq_one_add_absorp`,
   `mimoReceiveGram_pureLoS_eq`, `optBdRisPhase`, `optBdRisPhase_eq_neg_arg_gamma3`, and
   `mimoAchievableRate_pureLoS_polar`.

## Source correspondence

- `Main.tex`, Section 3 and Appendix A:
  - Proposition 1 (`\label{prop1new}`, Eq. (5) & Eq. (6a)–(6c)) and Appendix A (Eq. (15)–(19)):
    `rankOneGamma1`, `rankOneGamma2`, `rankOneGamma3`, `rankOneZ`, `rankOneDelta`,
    `appendixA_det_auxMatrix`, `appendixA_inv_auxMatrix`, `rankOneCapacitanceMatrix_eq`,
    `det_one_add_mul_conjTranspose_add_smul_colOuterProduct`, `prop1_rankOneDetExpansion`.
  - Covariance absorption & Eq. (9)–(11): `absorpMatrix`, `absorpTxVec`,
    `mimoReceiveGram_eq_one_add_absorp`,
    `mimoReceiveGram_pureLoS_eq`, `optBdRisPhase`, `optBdRisPhase_eq_neg_arg_gamma3`,
    `mimoAchievableRate_pureLoS_polar`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on `Z ≥ 0` vs `Z > 0` when
`Rxx^{H/2} g_d = 0`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2504_07647

section Proposition1AndAppendixA

private lemma star_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℂ) (g : m → ℂ) (x : n → ℂ) :
    star (A *ᵥ g) ⬝ᵥ x = star g ⬝ᵥ (Aᴴ *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

private lemma herm_dotProduct_mulVec_conj {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (u v : n → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ u)) := by
  have hstar : ∀ x y : n → ℂ, star (x ⬝ᵥ y) = star y ⬝ᵥ star x := fun x y ↦ by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  calc star u ⬝ᵥ (M *ᵥ v)
      = (star u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec (star u) M v
    _ = star (star v ⬝ᵥ (Mᴴ *ᵥ u)) := by
        rw [hstar, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          star_star, dotProduct_comm]
    _ = star (star v ⬝ᵥ (M *ᵥ u)) := by rw [hM.eq]

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul3_apply_row_col {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (C : Matrix n p ℂ) (a : l) (b : p) :
    (A * B * C) a b = A.row a ⬝ᵥ (B *ᵥ C.col b) := by
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.row_apply, Matrix.col_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma add_smul_colOuterProduct_mul_conjTranspose {n m : Type*} [Fintype m]
    [DecidableEq n] (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) (z : ℂ) :
    let B := A + z • Matrix.colOuterProduct f g
    let p : n → ℂ := ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) • f + star z • (A *ᵥ g)
    let U : Matrix n (Fin 2) ℂ :=
      Matrix.of fun i k ↦ if k = 0 then f i else star z * (A *ᵥ g) i
    let V : Matrix (Fin 2) n ℂ :=
      Matrix.of fun k j ↦ if k = 0 then star (p j) else star (f j)
    (1 : Matrix n n ℂ) + B * Bᴴ = (1 + A * Aᴴ) + U * V := by
  intro B p U V
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self z
  have hgg : (∑ k : m, g k * star (g k)) = ((‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ k : m, g k * star (g k)) = ∑ k : m, ((‖g k‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ complex_mul_star_self (g k)
    rw [hsum]
    push_cast
    rfl
  ext i j
  simp only [B, U, V, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.colOuterProduct_apply, Fin.sum_univ_two,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, p, Pi.add_apply, Pi.smul_apply,
    star_add, star_mul', star_star]
  have h1 : (∑ x : m, (A i x + z * (f i * star (g x))) *
      (star (A j x) + star z * (star (f j) * g x))) =
      (∑ x : m, A i x * star (A j x)) +
      (f i * (((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * star (f j) +
        z * star ((A *ᵥ g) j)) + star z * (A *ᵥ g) i * star (f j)) := by
    have hsplit : (∑ x : m, (A i x + z * (f i * star (g x))) *
        (star (A j x) + star z * (star (f j) * g x))) =
        (∑ x : m, A i x * star (A j x)) +
        star z * star (f j) * (∑ x : m, A i x * g x) +
        z * f i * (∑ x : m, star (g x) * star (A j x)) +
        (z * star z) * (f i * star (f j)) * (∑ x : m, g x * star (g x)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have hAgi : (∑ x : m, A i x * g x) = (A *ᵥ g) i := rfl
    have hAgj : (∑ x : m, star (g x) * star (A j x)) = star ((A *ᵥ g) j) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [star_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [star_mul, mul_comm]
    rw [hsplit, hAgi, hAgj, hzz, hgg]
    push_cast
    ring
  have hs_real : star ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) =
      ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  rw [h1, hs_real, add_assoc]

/-- Real quadratic form `γ₁ = Re (fᴴ (I + A Aᴴ)⁻¹ f)`. -/
noncomputable def rankOneGamma1 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) : ℝ :=
  RCLike.re (star f ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ f))

/-- Definitional expansion of `rankOneGamma1`. -/
theorem rankOneGamma1_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) :
    rankOneGamma1 A f = RCLike.re (star f ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ f)) := rfl

/-- Real quadratic form `γ₂ = Re ((A g)ᴴ (I + A Aᴴ)⁻¹ (A g))`. -/
noncomputable def rankOneGamma2 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (g : m → ℂ) : ℝ :=
  RCLike.re (star (A *ᵥ g) ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ g)))

/-- Definitional expansion of `rankOneGamma2`. -/
theorem rankOneGamma2_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (g : m → ℂ) :
    rankOneGamma2 A g = RCLike.re (star (A *ᵥ g) ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ g))) := rfl

/-- Complex bilinear form `γ₃ = (A g)ᴴ (I + A Aᴴ)⁻¹ f`. -/
noncomputable def rankOneGamma3 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) : ℂ :=
  star (A *ᵥ g) ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ f)

/-- Definitional expansion of `rankOneGamma3`. -/
theorem rankOneGamma3_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) :
    rankOneGamma3 A f g = star (A *ᵥ g) ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ f) := rfl

/-- Equivalent adjoint form `γ₃ = gᴴ Aᴴ (I + A Aᴴ)⁻¹ f`. -/
theorem rankOneGamma3_eq_conjTranspose {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) :
    rankOneGamma3 A f g = star g ⬝ᵥ ((Aᴴ * (1 + A * Aᴴ)⁻¹) *ᵥ f) := by
  rw [rankOneGamma3_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Real capacitance term `Z = |γ₃|² + γ₁ (‖g‖₂² - γ₂)`. -/
noncomputable def rankOneZ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) : ℝ :=
  ‖rankOneGamma3 A f g‖ ^ 2 +
    rankOneGamma1 A f * (‖WithLp.toLp 2 g‖ ^ 2 - rankOneGamma2 A g)

/-- Definitional expansion of `rankOneZ`. -/
theorem rankOneZ_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) :
    rankOneZ A f g = ‖rankOneGamma3 A f g‖ ^ 2 +
      rankOneGamma1 A f * (‖WithLp.toLp 2 g‖ ^ 2 - rankOneGamma2 A g) := rfl

/-- Rank-one determinant increment `Δ = Z α² + 2 α Re (e^{j θ} γ₃)`. -/
noncomputable def rankOneDelta {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) (α θ : ℝ) : ℝ :=
  rankOneZ A f g * α ^ 2 +
    2 * α * RCLike.re (Complex.exp (Complex.I * θ) * rankOneGamma3 A f g)

/-- Definitional expansion of `rankOneDelta`. -/
theorem rankOneDelta_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) (α θ : ℝ) :
    rankOneDelta A f g α θ = rankOneZ A f g * α ^ 2 +
      2 * α * RCLike.re (Complex.exp (Complex.I * θ) * rankOneGamma3 A f g) := rfl

/-- The quadratic form `fᴴ (I + A Aᴴ)⁻¹ f` is purely real. -/
theorem im_dotProduct_inv_one_add_mul_conjTranspose_self {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] (A : Matrix n m ℂ) (f : n → ℂ) :
    (star f ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ f)).im = 0 := by
  have hE : (1 + A * Aᴴ).PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  simpa using hE.inv.isHermitian.im_star_dotProduct_mulVec_self f

/-- The quadratic form `(A g)ᴴ (I + A Aᴴ)⁻¹ (A g)` is purely real. -/
theorem im_dotProduct_mulVec_inv_one_add_mul_conjTranspose_self {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] (A : Matrix n m ℂ) (g : m → ℂ) :
    (star (A *ᵥ g) ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ g))).im = 0 :=
  im_dotProduct_inv_one_add_mul_conjTranspose_self A (A *ᵥ g)

/-- Auxiliary rank-one determinant expansion for `C = I + A Aᴴ + f pᴴ` with
`p = α² ‖g‖₂² f + α e^{-j θ} A g`. -/
theorem appendixA_det_auxMatrix {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) (α θ : ℝ) :
    let E : Matrix n n ℂ := 1 + A * Aᴴ
    let p : n → ℂ := ((α ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) • f +
      ((α : ℂ) * Complex.exp (-Complex.I * θ)) • (A *ᵥ g)
    let C : Matrix n n ℂ := E + Matrix.colOuterProduct f p
    C.det = E.det * (1 + star p ⬝ᵥ (E⁻¹ *ᵥ f)) ∧
      C.det = E.det * (1 + ((α ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * (rankOneGamma1 A f : ℂ) +
        (α : ℂ) * Complex.exp (Complex.I * θ) * rankOneGamma3 A f g) := by
  intro E p C
  have hE : E.PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  have hcol : Matrix.colOuterProduct f p = Matrix.vecMulVec f (star p) := rfl
  have hdet1 : C.det = E.det * (1 + star p ⬝ᵥ (E⁻¹ *ᵥ f)) := by
    change (E + Matrix.colOuterProduct f p).det = _
    rw [hcol]
    exact Matrix.det_add_vecMulVec hE.isUnit f (star p)
  have hfEf : star f ⬝ᵥ (E⁻¹ *ᵥ f) = (rankOneGamma1 A f : ℂ) := by
    have him : (star f ⬝ᵥ (E⁻¹ *ᵥ f)).im = 0 := im_dotProduct_inv_one_add_mul_conjTranspose_self A f
    exact Complex.ext rfl (by simpa using him)
  have hexp_star : star (((α : ℂ) * Complex.exp (-Complex.I * θ))) =
      (α : ℂ) * Complex.exp (Complex.I * θ) := by
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hp_star : star p = ((α ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) • star f +
      ((α : ℂ) * Complex.exp (Complex.I * θ)) • star (A *ᵥ g) := by
    dsimp only [p]
    rw [star_add, star_smul, star_smul, hexp_star, RCLike.star_def, Complex.conj_ofReal]
  refine ⟨hdet1, ?_⟩
  rw [hdet1, hp_star, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    hfEf, show star (A *ᵥ g) ⬝ᵥ (E⁻¹ *ᵥ f) = rankOneGamma3 A f g from rfl, ← add_assoc]

/-- Sherman–Morrison inverse formula `C⁻¹ = E⁻¹ - (1 + pᴴ E⁻¹ f)⁻¹ (E⁻¹ f)(pᴴ E⁻¹)` for
`C = E + f pᴴ` whenever `1 + pᴴ E⁻¹ f ≠ 0`. -/
theorem appendixA_inv_auxMatrix {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f p : n → ℂ)
    (hd : 1 + star p ⬝ᵥ ((1 + A * Aᴴ)⁻¹ *ᵥ f) ≠ 0) :
    let E : Matrix n n ℂ := 1 + A * Aᴴ
    let C : Matrix n n ℂ := E + Matrix.colOuterProduct f p
    C⁻¹ = E⁻¹ - (1 + star p ⬝ᵥ (E⁻¹ *ᵥ f))⁻¹ •
      Matrix.vecMulVec (E⁻¹ *ᵥ f) (star p ᵥ* E⁻¹) := by
  intro E C
  have hE : E.PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  exact Matrix.sherman_morrison_inv hE.isUnit hd

/-- Matrix inversion capacitance identity `I - Aᴴ (I + A Aᴴ)⁻¹ A = (I + Aᴴ A)⁻¹`. -/
theorem rankOneCapacitanceMatrix_eq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n m ℂ) :
    (1 : Matrix m m ℂ) - Aᴴ * (1 + A * Aᴴ)⁻¹ * A = (1 + Aᴴ * A)⁻¹ := by
  have hE : (1 + A * Aᴴ).PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  have hEA : A * (1 + Aᴴ * A) = (1 + A * Aᴴ) * A := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc ((1 : Matrix m m ℂ) - Aᴴ * (1 + A * Aᴴ)⁻¹ * A) * (1 + Aᴴ * A)
      = (1 + Aᴴ * A) - Aᴴ * (1 + A * Aᴴ)⁻¹ * (A * (1 + Aᴴ * A)) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = (1 + Aᴴ * A) - Aᴴ * ((1 + A * Aᴴ)⁻¹ * (1 + A * Aᴴ)) * A := by
        rw [hEA]; simp only [Matrix.mul_assoc]
    _ = (1 + Aᴴ * A) - Aᴴ * A := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit),
          Matrix.mul_one]
    _ = 1 := add_sub_cancel_right 1 (Aᴴ * A)

private lemma rankOneCapacitance_pos_aux {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) :
    (0 ≤ rankOneGamma1 A f ∧ 0 ≤ rankOneGamma2 A g ∧
      rankOneGamma2 A g ≤ ‖WithLp.toLp 2 g‖ ^ 2 ∧ 0 ≤ rankOneZ A f g) ∧
      (f ≠ 0 → g ≠ 0 → 0 < rankOneGamma1 A f ∧
        rankOneGamma2 A g < ‖WithLp.toLp 2 g‖ ^ 2 ∧ 0 < rankOneZ A f g) := by
  classical
  let E : Matrix n n ℂ := 1 + A * Aᴴ
  have hE : E.PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  have hF : (1 + Aᴴ * A).PosDef := (Matrix.PosDef.one (n := m) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self A)
  have hEinv : E⁻¹.PosDef := hE.inv
  have hFinv : (1 + Aᴴ * A)⁻¹.PosDef := hF.inv
  have hgg : RCLike.re (star g ⬝ᵥ g) = ‖WithLp.toLp 2 g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : star g ⬝ᵥ g = ∑ i : m, ((‖g i‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; exact complex_mul_star_self (g i)
    rw [hsum, map_sum, RCLike.re_eq_complex_re]
    simp only [Complex.ofReal_re]
  have hγ₂_eq : rankOneGamma2 A g = RCLike.re (star g ⬝ᵥ ((Aᴴ * E⁻¹ * A) *ᵥ g)) := by
    rw [rankOneGamma2_def, star_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hdiff : ‖WithLp.toLp 2 g‖ ^ 2 - rankOneGamma2 A g =
      RCLike.re (star g ⬝ᵥ ((1 + Aᴴ * A)⁻¹ *ᵥ g)) := by
    rw [← rankOneCapacitanceMatrix_eq A, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, map_sub, hgg, hγ₂_eq]
  have hγ₁_nn : 0 ≤ rankOneGamma1 A f := hEinv.posSemidef.re_dotProduct_nonneg f
  have hγ₂_nn : 0 ≤ rankOneGamma2 A g := hEinv.posSemidef.re_dotProduct_nonneg (A *ᵥ g)
  have hdiff_nn : 0 ≤ ‖WithLp.toLp 2 g‖ ^ 2 - rankOneGamma2 A g := by
    rw [hdiff]; exact hFinv.posSemidef.re_dotProduct_nonneg g
  have hZ_nn : 0 ≤ rankOneZ A f g := by
    rw [rankOneZ_def]; exact add_nonneg (sq_nonneg _) (mul_nonneg hγ₁_nn hdiff_nn)
  refine ⟨⟨hγ₁_nn, hγ₂_nn, sub_nonneg.mp hdiff_nn, hZ_nn⟩, fun hf hg ↦ ?_⟩
  have hγ₁_pos : 0 < rankOneGamma1 A f := hEinv.re_dotProduct_pos hf
  have hdiff_pos : 0 < ‖WithLp.toLp 2 g‖ ^ 2 - rankOneGamma2 A g := by
    rw [hdiff]; exact hFinv.re_dotProduct_pos hg
  have hZ_pos : 0 < rankOneZ A f g := by
    rw [rankOneZ_def]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hγ₁_pos hdiff_pos)
  exact ⟨hγ₁_pos, sub_pos.mp hdiff_pos, hZ_pos⟩

/-- Rank-one determinant perturbation expansion for complex scalar `z : ℂ`:
`det(I + (A + z f gᴴ)(A + z f gᴴ)ᴴ) = det(I + A Aᴴ) (1 + Z ‖z‖² + 2 Re(z γ₃))`. -/
theorem det_one_add_mul_conjTranspose_add_smul_colOuterProduct {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) (z : ℂ) :
    let B : Matrix n m ℂ := A + z • Matrix.colOuterProduct f g
    (1 + B * Bᴴ).det = (1 + A * Aᴴ).det *
      ((1 + rankOneZ A f g * ‖z‖ ^ 2 + 2 * RCLike.re (z * rankOneGamma3 A f g) : ℝ) : ℂ) := by
  intro B
  let E : Matrix n n ℂ := 1 + A * Aᴴ
  let γ₁ : ℝ := rankOneGamma1 A f
  let γ₂ : ℝ := rankOneGamma2 A g
  let γ₃ : ℂ := rankOneGamma3 A f g
  let Z : ℝ := rankOneZ A f g
  have hE_pd : E.PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  have hEinv_herm : E⁻¹.IsHermitian := hE_pd.inv.isHermitian
  let p : n → ℂ := ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) • f + star z • (A *ᵥ g)
  let U : Matrix n (Fin 2) ℂ :=
    Matrix.of fun i k ↦ if k = 0 then f i else star z * (A *ᵥ g) i
  let V : Matrix (Fin 2) n ℂ :=
    Matrix.of fun k j ↦ if k = 0 then star (p j) else star (f j)
  have hBBh : (1 : Matrix n n ℂ) + B * Bᴴ = E + U * V :=
    add_smul_colOuterProduct_mul_conjTranspose A f g z
  have hdet_lemma : (E + U * V).det =
      E.det * ((1 : Matrix (Fin 2) (Fin 2) ℂ) + V * E⁻¹ * U).det := by
    simpa only [Matrix.mul_one, Matrix.det_one, mul_one, inv_one] using
      Matrix.det_add_mul_mul_eq_mul_det U V hE_pd.isUnit
        (isUnit_one (M := Matrix (Fin 2) (Fin 2) ℂ))
  have hfEf : star f ⬝ᵥ (E⁻¹ *ᵥ f) = (γ₁ : ℂ) := by
    have him : (star f ⬝ᵥ (E⁻¹ *ᵥ f)).im = 0 := hEinv_herm.im_star_dotProduct_mulVec_self f
    exact Complex.ext rfl (by simpa using him)
  have hgEg : star (A *ᵥ g) ⬝ᵥ (E⁻¹ *ᵥ (A *ᵥ g)) = (γ₂ : ℂ) := by
    have him : (star (A *ᵥ g) ⬝ᵥ (E⁻¹ *ᵥ (A *ᵥ g))).im = 0 :=
      hEinv_herm.im_star_dotProduct_mulVec_self (A *ᵥ g)
    exact Complex.ext rfl (by simpa using him)
  have hfEg : star f ⬝ᵥ (E⁻¹ *ᵥ (A *ᵥ g)) = star γ₃ :=
    herm_dotProduct_mulVec_conj hEinv_herm f (A *ᵥ g)
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) + V * E⁻¹ * U
  have hU0 : U.col 0 = f := by ext i; simp [U]
  have hU1 : U.col 1 = star z • (A *ᵥ g) := by ext i; simp [U]
  have hV0 : V.row 0 = star p := by ext j; simp [V]
  have hV1 : V.row 1 = star f := by ext j; simp [V]
  have hp_star : star p =
      ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) • star f + z • star (A *ᵥ g) := by
    ext j; simp [p]
  have hM00 : M₂ 0 0 = 1 + ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * (γ₁ : ℂ) + z * γ₃ := by
    have hdot : (V * E⁻¹ * U) 0 0 = star p ⬝ᵥ (E⁻¹ *ᵥ f) := by
      rw [mul3_apply_row_col, hV0, hU0]
    rw [show M₂ 0 0 = 1 + (V * E⁻¹ * U) 0 0 from rfl, hdot, hp_star, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hfEf]
    change 1 + (((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * (γ₁ : ℂ) + z * γ₃) = _
    ring
  have hM10 : M₂ 1 0 = (γ₁ : ℂ) := by
    have hdot : (V * E⁻¹ * U) 1 0 = star f ⬝ᵥ (E⁻¹ *ᵥ f) := by
      rw [mul3_apply_row_col, hV1, hU0]
    rw [show M₂ 1 0 = 0 + (V * E⁻¹ * U) 1 0 from rfl, zero_add, hdot, hfEf]
  have hM01 : M₂ 0 1 =
      star z * ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * star γ₃ +
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (γ₂ : ℂ) := by
    have hdot : (V * E⁻¹ * U) 0 1 = star p ⬝ᵥ (E⁻¹ *ᵥ (star z • (A *ᵥ g))) := by
      rw [mul3_apply_row_col, hV0, hU1]
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self z
    rw [show M₂ 0 1 = 0 + (V * E⁻¹ * U) 0 1 from rfl, zero_add, hdot, hp_star, Matrix.mulVec_smul,
      dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hfEg, hgEg]
    calc star z * (((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * star γ₃ + z * (γ₂ : ℂ))
        = star z * ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * star γ₃ +
            (z * star z) * (γ₂ : ℂ) := by ring
      _ = star z * ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * star γ₃ +
            ((‖z‖ ^ 2 : ℝ) : ℂ) * (γ₂ : ℂ) := by rw [hzz]
  have hM11 : M₂ 1 1 = 1 + star z * star γ₃ := by
    have hdot : (V * E⁻¹ * U) 1 1 = star f ⬝ᵥ (E⁻¹ *ᵥ (star z • (A *ᵥ g))) := by
      rw [mul3_apply_row_col, hV1, hU1]
    rw [show M₂ 1 1 = 1 + (V * E⁻¹ * U) 1 1 from rfl, hdot, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, hfEg]
  have hM2_det : M₂.det = ((1 + Z * ‖z‖ ^ 2 + 2 * RCLike.re (z * γ₃) : ℝ) : ℂ) := by
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self z
    have hgg_conj : γ₃ * star γ₃ = ((‖γ₃‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self γ₃
    have hre_z : z * γ₃ + star (z * γ₃) = ((2 * RCLike.re (z * γ₃) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.add_conj, RCLike.re_eq_complex_re, Complex.ofReal_mul]
    rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
    calc (1 + ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * (γ₁ : ℂ) + z * γ₃) *
            (1 + star z * star γ₃) -
          (star z * ((‖z‖ ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) * star γ₃ +
            ((‖z‖ ^ 2 : ℝ) : ℂ) * (γ₂ : ℂ)) * (γ₁ : ℂ)
        = 1 + (z * γ₃ + star (z * γ₃)) +
            ((‖z‖ ^ 2 : ℝ) : ℂ) * ((γ₃ * star γ₃) +
              (γ₁ : ℂ) * (((‖WithLp.toLp 2 g‖ ^ 2 : ℝ) : ℂ) - (γ₂ : ℂ))) := by
          have hst : star (z * γ₃) = star z * star γ₃ := by rw [star_mul, mul_comm]
          rw [hst, Complex.ofReal_mul]
          linear_combination (γ₃ * star γ₃) * hzz
      _ = ((1 + Z * ‖z‖ ^ 2 + 2 * RCLike.re (z * γ₃) : ℝ) : ℂ) := by
          rw [hre_z, hgg_conj]
          dsimp only [Z]
          rw [rankOneZ_def]
          push_cast
          ring
  rw [hBBh, hdet_lemma, hM2_det]

private lemma det_one_add_mul_conjTranspose_pos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Matrix n m ℂ) :
    0 < (1 + A * Aᴴ).det.re ∧
      (((1 + A * Aᴴ).det.re : ℝ) : ℂ) = (1 + A * Aᴴ).det := by
  have hE : (1 + A * Aᴴ).PosDef := (Matrix.PosDef.one (n := n) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose A)
  have hpos := RCLike.pos_iff.mp hE.det_pos
  exact ⟨hpos.1, Complex.ext rfl (by simpa using hpos.2.symm)⟩

/-- Rank-one determinant expansion: for a polar rank-one perturbation
`B = A + (α e^{j θ}) f gᴴ`, `det(I + B Bᴴ) = det(I + A Aᴴ) (1 + Δ)` with `0 ≤ γ₁`,
`0 ≤ γ₂ ≤ ‖g‖₂²`, `0 ≤ Z` (strictly positive when `f ≠ 0` and `g ≠ 0`), `0 < 1 + Δ`, and
`log det(I + B Bᴴ) = log det(I + A Aᴴ) + log(1 + Δ)`. -/
theorem prop1_rankOneDetExpansion {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℂ) (f : n → ℂ) (g : m → ℂ) (α θ : ℝ) :
    let B : Matrix n m ℂ :=
      A + ((α : ℂ) * Complex.exp (Complex.I * θ)) • Matrix.colOuterProduct f g
    let γ₁ := rankOneGamma1 A f
    let γ₂ := rankOneGamma2 A g
    let Z := rankOneZ A f g
    let Δ := rankOneDelta A f g α θ
    (1 + B * Bᴴ).det = (1 + A * Aᴴ).det * ((1 + Δ : ℝ) : ℂ) ∧
      (0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ γ₂ ≤ ‖WithLp.toLp 2 g‖ ^ 2 ∧ 0 ≤ Z) ∧
      (f ≠ 0 → g ≠ 0 → 0 < γ₁ ∧ γ₂ < ‖WithLp.toLp 2 g‖ ^ 2 ∧ 0 < Z) ∧
      0 < 1 + Δ ∧ 0 < (1 + A * Aᴴ).det.re ∧
      Real.log (1 + B * Bᴴ).det.re = Real.log (1 + A * Aᴴ).det.re + Real.log (1 + Δ) := by
  intro B γ₁ γ₂ Z Δ
  let z : ℂ := (α : ℂ) * Complex.exp (Complex.I * θ)
  have hdet := det_one_add_mul_conjTranspose_add_smul_colOuterProduct A f g z
  dsimp only at hdet
  have hnorm_z : ‖z‖ ^ 2 = α ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hre_z : RCLike.re (z * rankOneGamma3 A f g) =
      α * RCLike.re (Complex.exp (Complex.I * θ) * rankOneGamma3 A f g) := by
    rw [show z = (α : ℂ) * Complex.exp (Complex.I * θ) from rfl, mul_assoc,
      RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re]
  have hdet' : (1 + B * Bᴴ).det = (1 + A * Aᴴ).det * ((1 + Δ : ℝ) : ℂ) := by
    rw [show B = A + z • Matrix.colOuterProduct f g from rfl, hdet, hnorm_z, hre_z]
    congr 2
    rw [show Δ = rankOneDelta A f g α θ from rfl, rankOneDelta_def]
    ring
  have hcap := rankOneCapacitance_pos_aux A f g
  have hA := det_one_add_mul_conjTranspose_pos A
  have hB := det_one_add_mul_conjTranspose_pos B
  have hdet_re : (1 + B * Bᴴ).det.re = (1 + A * Aᴴ).det.re * (1 + Δ) := by
    have hre := congrArg Complex.re hdet'
    rwa [← hA.2, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have h1Δ_pos : 0 < 1 + Δ := by nlinarith [hA.1, hB.1, hdet_re]
  exact ⟨hdet', hcap.1, hcap.2, h1Δ_pos, hA.1,
    by rw [hdet_re, Real.log_mul hA.1.ne' h1Δ_pos.ne']⟩

end Proposition1AndAppendixA

section CovarianceAbsorption

/-- Noise-normalized covariance-absorbed direct channel `A = H_d Rxx^{1/2} / σ`. -/
noncomputable def absorpMatrix {nR nT : Type*} [Fintype nT] [DecidableEq nT]
    (σ : ℝ) (Hd : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) : Matrix nR nT ℂ :=
  ((1 / σ : ℝ) : ℂ) • (Hd * CFC.sqrt Rxx)

/-- Definitional expansion of `absorpMatrix`. -/
theorem absorpMatrix_def {nR nT : Type*} [Fintype nT] [DecidableEq nT]
    (σ : ℝ) (Hd : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) :
    absorpMatrix σ Hd Rxx = ((1 / σ : ℝ) : ℂ) • (Hd * CFC.sqrt Rxx) := rfl

/-- Noise-normalized covariance-absorbed transmit steering vector `g = Rxx^{H/2} g_d / σ`. -/
noncomputable def absorpTxVec {nT : Type*} [Fintype nT] [DecidableEq nT]
    (σ : ℝ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) : nT → ℂ :=
  ((1 / σ : ℝ) : ℂ) • (CFC.sqrt Rxx *ᵥ gd)

/-- Definitional expansion of `absorpTxVec`. -/
theorem absorpTxVec_def {nT : Type*} [Fintype nT] [DecidableEq nT]
    (σ : ℝ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) :
    absorpTxVec σ gd Rxx = ((1 / σ : ℝ) : ℂ) • (CFC.sqrt Rxx *ᵥ gd) := rfl

/-- For `0 < σ` and positive-semidefinite `Rxx`, `σ • A = H_d Rxx^{1/2}` and the receive Gram
matrix without BD-RIS satisfies `mimoReceiveGram σ Hd Rxx = 1 + A Aᴴ`. -/
theorem mimoReceiveGram_eq_one_add_absorp {nR nT : Type*} [Fintype nT] [DecidableEq nR]
    [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) {Rxx : Matrix nT nT ℂ}
    (hRxx : Rxx.PosSemidef) :
    let A := absorpMatrix σ Hd Rxx
    ((σ : ℝ) : ℂ) • A = Hd * CFC.sqrt Rxx ∧ mimoReceiveGram σ Hd Rxx = 1 + A * Aᴴ := by
  intro A
  have hmul : ((σ : ℝ) : ℂ) * ((1 / σ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel hσ.ne', Complex.ofReal_one]
  have hσA : ((σ : ℝ) : ℂ) • A = Hd * CFC.sqrt Rxx := by
    rw [show A = ((1 / σ : ℝ) : ℂ) • (Hd * CFC.sqrt Rxx) from rfl, smul_smul, hmul, one_smul]
  have hsqrt_h : (CFC.sqrt Rxx)ᴴ = CFC.sqrt Rxx :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Rxx)).isHermitian.eq
  have hsqrt_sq : CFC.sqrt Rxx * CFC.sqrt Rxx = Rxx :=
    CFC.sqrt_mul_sqrt_self Rxx (Matrix.nonneg_iff_posSemidef.mpr hRxx)
  have hsc : ((1 / σ : ℝ) : ℂ) * ((1 / σ : ℝ) : ℂ) = ((1 / σ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hAAh : A * Aᴴ = ((1 / σ ^ 2 : ℝ) : ℂ) • (Hd * Rxx * Hdᴴ) := by
    rw [show A = ((1 / σ : ℝ) : ℂ) • (Hd * CFC.sqrt Rxx) from rfl, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hsqrt_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal, hsc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt Rxx) (CFC.sqrt Rxx), hsqrt_sq, ← Matrix.mul_assoc]
  exact ⟨hσA, by rw [mimoReceiveGram_def, hAAh]⟩

/-- Covariance-absorbed receive Gram matrix identity for a rank-one pure-LoS perturbation
`H = Hd + z (fa * gdᴴ)` with `0 < σ`. -/
theorem mimoReceiveGram_pureLoS_eq {nR nT : Type*} [Fintype nT] [DecidableEq nR] [DecidableEq nT]
    {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) (z : ℂ) :
    let A := absorpMatrix σ Hd Rxx
    let g := absorpTxVec σ gd Rxx
    let B := A + z • Matrix.colOuterProduct fa g
    ((σ : ℝ) : ℂ) • g = CFC.sqrt Rxx *ᵥ gd ∧
      mimoReceiveGram σ (Hd + z • Matrix.colOuterProduct fa gd) Rxx = 1 + B * Bᴴ := by
  intro A g B
  have hmul : ((σ : ℝ) : ℂ) * ((1 / σ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel hσ.ne', Complex.ofReal_one]
  have hσg : ((σ : ℝ) : ℂ) • g = CFC.sqrt Rxx *ᵥ gd := by
    rw [show g = ((1 / σ : ℝ) : ℂ) • (CFC.sqrt Rxx *ᵥ gd) from rfl, smul_smul, hmul, one_smul]
  have hsqrt_h : (CFC.sqrt Rxx)ᴴ = CFC.sqrt Rxx :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Rxx)).isHermitian.eq
  have hcol_mul : Matrix.colOuterProduct fa gd * CFC.sqrt Rxx =
      Matrix.colOuterProduct fa (CFC.sqrt Rxx *ᵥ gd) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.colOuterProduct_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : star (CFC.sqrt Rxx k j) = CFC.sqrt Rxx j k := congrFun (congrFun hsqrt_h j) k
    rw [← hkj, star_star]; ring
  have hscale : ((1 / σ : ℝ) : ℂ) • (z • Matrix.colOuterProduct fa (CFC.sqrt Rxx *ᵥ gd)) =
      z • Matrix.colOuterProduct fa g := by
    ext i j
    change ((1 / σ : ℝ) : ℂ) * (z * (fa i * star ((CFC.sqrt Rxx *ᵥ gd) j))) =
      z * (fa i * star (((1 / σ : ℝ) : ℂ) * (CFC.sqrt Rxx *ᵥ gd) j))
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
  have hB : B = absorpMatrix σ (Hd + z • Matrix.colOuterProduct fa gd) Rxx := by
    rw [absorpMatrix_def, Matrix.add_mul, Matrix.smul_mul, hcol_mul, smul_add,
      ← absorpMatrix_def, hscale]
  refine ⟨hσg, ?_⟩
  rw [hB]
  exact (mimoReceiveGram_eq_one_add_absorp hσ (Hd + z • Matrix.colOuterProduct fa gd) hRxx).2

/-- Optimal common BD-RIS phase `-arg(g_dᴴ Rxx H_dᴴ (I + σ⁻² H_d Rxx H_dᴴ)⁻¹ f_a)`. -/
noncomputable def optBdRisPhase {nR nT : Type*} [Fintype nR] [Fintype nT] [DecidableEq nR]
    (σ : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) : ℝ :=
  -Complex.arg (star gd ⬝ᵥ ((Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹) *ᵥ fa))

/-- Definitional expansion of `optBdRisPhase`. -/
theorem optBdRisPhase_def {nR nT : Type*} [Fintype nR] [Fintype nT] [DecidableEq nR]
    (σ : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) :
    optBdRisPhase σ Hd fa gd Rxx =
      -Complex.arg (star gd ⬝ᵥ ((Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹) *ᵥ fa)) := rfl

/-- The absorbed `γ₃` scalar scales `g_dᴴ Rxx H_dᴴ (I + σ⁻² H_d Rxx H_dᴴ)⁻¹ f_a` by `σ⁻² > 0`,
so `optBdRisPhase` equals `-arg(γ₃)` and aligns `Re(e^{j θ_opt} γ₃) = |γ₃|`. -/
theorem optBdRisPhase_eq_neg_arg_gamma3 {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ)
    (fa : nR → ℂ) (gd : nT → ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    let A := absorpMatrix σ Hd Rxx
    let g := absorpTxVec σ gd Rxx
    let γ₃ := rankOneGamma3 A fa g
    let θopt := optBdRisPhase σ Hd fa gd Rxx
    star gd ⬝ᵥ ((Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹) *ᵥ fa) =
        ((σ ^ 2 : ℝ) : ℂ) * γ₃ ∧
      θopt = -Complex.arg γ₃ ∧
      RCLike.re (Complex.exp (Complex.I * θopt) * γ₃) = ‖γ₃‖ := by
  intro A g γ₃ θopt
  have hsqrt_h : (CFC.sqrt Rxx)ᴴ = CFC.sqrt Rxx :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Rxx)).isHermitian.eq
  have hsqrt_sq : CFC.sqrt Rxx * CFC.sqrt Rxx = Rxx :=
    CFC.sqrt_mul_sqrt_self Rxx (Matrix.nonneg_iff_posSemidef.mpr hRxx)
  have hgram : mimoReceiveGram σ Hd Rxx = 1 + A * Aᴴ :=
    (mimoReceiveGram_eq_one_add_absorp hσ Hd hRxx).2
  have hγ₃_eq : γ₃ = ((1 / σ ^ 2 : ℝ) : ℂ) *
      (star gd ⬝ᵥ ((Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹) *ᵥ fa)) := by
    dsimp only [γ₃]
    rw [rankOneGamma3_eq_conjTranspose, ← hgram]
    have hg_star : star g = ((1 / σ : ℝ) : ℂ) • (star gd ᵥ* CFC.sqrt Rxx) := by
      rw [show g = ((1 / σ : ℝ) : ℂ) • (CFC.sqrt Rxx *ᵥ gd) from rfl, star_smul,
        RCLike.star_def, Complex.conj_ofReal, Matrix.star_mulVec, hsqrt_h]
    have hA_conj : Aᴴ = ((1 / σ : ℝ) : ℂ) • (CFC.sqrt Rxx * Hdᴴ) := by
      rw [show A = ((1 / σ : ℝ) : ℂ) • (Hd * CFC.sqrt Rxx) from rfl, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, hsqrt_h, RCLike.star_def, Complex.conj_ofReal]
    have hsc : ((1 / σ : ℝ) : ℂ) * ((1 / σ : ℝ) : ℂ) = ((1 / σ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hsq_mul : CFC.sqrt Rxx * (CFC.sqrt Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹) =
        Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsqrt_sq]
    rw [hg_star, smul_dotProduct, hA_conj, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hsc, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hsq_mul, ← Matrix.dotProduct_mulVec]
  have hscale : star gd ⬝ᵥ ((Rxx * Hdᴴ * (mimoReceiveGram σ Hd Rxx)⁻¹) *ᵥ fa) =
      ((σ ^ 2 : ℝ) : ℂ) * γ₃ := by
    rw [hγ₃_eq, ← mul_assoc, ← Complex.ofReal_mul, show σ ^ 2 * (1 / σ ^ 2) = 1 by
      field_simp [hσ.ne'], Complex.ofReal_one, one_mul]
  have harg : θopt = -Complex.arg γ₃ := by
    dsimp only [θopt]
    rw [optBdRisPhase_def, hscale, Complex.arg_real_mul _ (sq_pos_of_pos hσ)]
  have halign : RCLike.re (Complex.exp (Complex.I * θopt) * γ₃) = ‖γ₃‖ := by
    have hγ : γ₃ = ((‖γ₃‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg γ₃ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I γ₃).symm
    have hnorm : Complex.exp (Complex.I * θopt) * γ₃ = ((‖γ₃‖ : ℝ) : ℂ) := by
      rw [harg, Complex.ofReal_neg, mul_neg]
      conv_lhs => rhs; rw [hγ]
      rw [mul_left_comm, ← Complex.exp_add, mul_comm (Complex.arg γ₃ : ℂ) Complex.I,
        neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hnorm]; simp
  exact ⟨hscale, harg, halign⟩

/-- Polar-factored achievable rate formula: for `0 < σ`, if `Θ = e^{j θ} Θ̃` and `f_dᴴ Θ̃ g_a = α`,
then `mimoAchievableRate σ H Rxx = mimoAchievableRate σ Hd Rxx + log(1 + Δ)`. -/
theorem mimoAchievableRate_pureLoS_polar {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : M → ℂ) (gd : nT → ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef)
    {Θ Θtilde : Matrix M M ℂ} {α θ : ℝ}
    (hΘ : Θ = Complex.exp (Complex.I * θ) • Θtilde)
    (hα : star fd ⬝ᵥ (Θtilde *ᵥ ga) = (α : ℂ)) :
    let H := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
      (pureLoSForwardChannel gd ga)
    let A := absorpMatrix σ Hd Rxx
    let g := absorpTxVec σ gd Rxx
    mimoAchievableRate σ H Rxx =
      mimoAchievableRate σ Hd Rxx + Real.log (1 + rankOneDelta A fa g α θ) := by
  intro H A g
  have hH : H = Hd + ((α : ℂ) * Complex.exp (Complex.I * θ)) • Matrix.colOuterProduct fa gd :=
    mimoEquivalentChannel_pureLoS_polar Hd fa fd ga gd hΘ hα
  have hgram_H :=
    (mimoReceiveGram_pureLoS_eq hσ Hd fa gd hRxx ((α : ℂ) * Complex.exp (Complex.I * θ))).2
  have hgram_Hd := (mimoReceiveGram_eq_one_add_absorp hσ Hd hRxx).2
  rw [mimoAchievableRate_def, mimoAchievableRate_def, hH, hgram_H, hgram_Hd]
  exact (prop1_rankOneDetExpansion A fa g α θ).2.2.2.2.2

end CovarianceAbsorption

end Papers.arxiv_2504_07647
