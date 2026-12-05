module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Auffarth, Jorge Duque Franco, "On
   the Picard number and the extension degree of period matrices of complex tori",
   arXiv:2503.21642, https://arxiv.org/abs/2503.21642, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108097. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PoincareReducibility
import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.SimplePicardBounds
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# Quaternionic Abelian Surface Witness and Disproof of Unamended Remark 3.4

Constructs the explicit simple abelian surface `qmSurface` with quaternionic multiplication by
`B = (2, 3 / ℚ)` at `z = 2 i`, computes `dim = 2`, `picardNumber = 3`, and `finrank ℤ End = 4`,
shows `qmSurface` and its positive powers contain no elliptic subtori and are not isogenous to
powers of elliptic curves, and formally refutes unamended Remark 3.4 (`s3.tex:159-161`) in every
even dimension `g = 2 * k ≥ 2` under standard Lean axioms.

## Main declarations

- `qmV0`, `qmGen`, `qmGen_linearIndependent`, `qmBasis`, `qmLattice`, `qmSurface`, `qmSurface_dim`:
  lattice generators, `ℝ`-basis, and complex surface.
- `qmForm₀`, `qmForm₁`, `qmForm₂`, `qmForm₀_isPositiveDef`, `qmSurface_isPolarizable`,
  `three_le_picardNumber_qmSurface`: polarization and three independent Néron–Severi forms.
- `qmNorm`, `qmConj`, `qmMul`, `qmMat`, `qmSurface_isSimple`: quaternion algebra `(2, 3 / ℚ)` and
  simplicity of `qmSurface`.
- `picardNumber_qmSurface`, `finrank_end_qmSurface`, `qmSurface_no_elliptic_subtorus`,
  `qmSurface_not_areIsogenous_elliptic_pow`, `picardNumber_qmSurface_pow`,
  `qmSurface_pow_no_elliptic_subtorus`, `qmSurface_pow_no_hom_from_elliptic`,
  `qmSurface_pow_not_areIsogenous_elliptic_pow`, `remark_3_4_counterexample`,
  `remark_3_4_counterexample_even_dim`, `not_remark_3_4`: invariants and refutation of Remark 3.4.

## Source correspondence

- `arXiv:2503.21642`, `s3.tex`, lines 159–161 (Remark 3.4).

## Formalization Notes

- Remark 3.4 (`s3.tex`, lines 159–161) claims that any abelian
  variety `X` of dimension `g ≥ 2` with `ρ(X) = g(g + 1)/2` containing no CM elliptic curve is
  isogenous to `E^g` for an elliptic curve `E`. This omits the `A^{g/2}` quaternionic surface
  branch from the proof of Theorem 1.1 (`s3.tex:152`) and is false in every even dimension
  `g = 2 * k ≥ 2`, witnessed explicitly by `qmSurface.pow k`.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_21642

open PaperLib.AlgebraicGeometry PaperLib.AlgebraicGeometry.ComplexTorus Function Module
open scoped Matrix

/-! ### 1. Lattice generators, `ℝ`-basis, and the quaternionic abelian surface -/

/-- Base vector `v₀ = (2 i, 1) ∈ ℂ²` used to generate the quaternionic period lattice. -/
def qmV0 : Fin 2 → ℂ := ![2 * Complex.I, 1]

theorem qmV0_def : qmV0 = ![2 * Complex.I, 1] := by rfl

@[simp] theorem qmV0_zero : qmV0 0 = 2 * Complex.I := by rfl
@[simp] theorem qmV0_one : qmV0 1 = 1 := by rfl

/-- The four `ℤ`-lattice generators `ι(1) v₀, ι(i) v₀, ι(j) v₀, ι(ij) v₀` in `ℂ²`. -/
def qmGen : Fin 4 → (Fin 2 → ℂ)
  | 0 => ![2 * Complex.I, 1]
  | 1 => ![(Real.sqrt 2 : ℂ) * (2 * Complex.I), -(Real.sqrt 2 : ℂ)]
  | 2 => ![(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ) * (2 * Complex.I)]
  | 3 => ![(Real.sqrt 6 : ℂ), -(Real.sqrt 6 : ℂ) * (2 * Complex.I)]

theorem qmGen_def :
    qmGen = fun
      | (0 : Fin 4) => ![2 * Complex.I, 1]
      | 1 => ![(Real.sqrt 2 : ℂ) * (2 * Complex.I), -(Real.sqrt 2 : ℂ)]
      | 2 => ![(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ) * (2 * Complex.I)]
      | 3 => ![(Real.sqrt 6 : ℂ), -(Real.sqrt 6 : ℂ) * (2 * Complex.I)] := by rfl

@[simp] theorem qmGen_zero : qmGen 0 = ![2 * Complex.I, 1] := by rfl
@[simp] theorem qmGen_one :
    qmGen 1 = ![(Real.sqrt 2 : ℂ) * (2 * Complex.I), -(Real.sqrt 2 : ℂ)] := by rfl
@[simp] theorem qmGen_two :
    qmGen 2 = ![(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ) * (2 * Complex.I)] := by rfl
@[simp] theorem qmGen_three :
    qmGen 3 = ![(Real.sqrt 6 : ℂ), -(Real.sqrt 6 : ℂ) * (2 * Complex.I)] := by rfl

private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_six_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 3]; norm_num

/-- The four generators `qmGen` are `ℝ`-linearly independent in `Fin 2 → ℂ`. -/
theorem qmGen_linearIndependent : LinearIndependent ℝ qmGen := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0im : ((∑ a : Fin 4, c a • qmGen a) 0).im = 0 := by rw [hc]; rfl
  have h1re : ((∑ a : Fin 4, c a • qmGen a) 1).re = 0 := by rw [hc]; rfl
  have h0re : ((∑ a : Fin 4, c a • qmGen a) 0).re = 0 := by rw [hc]; rfl
  have h1im : ((∑ a : Fin 4, c a • qmGen a) 1).im = 0 := by rw [hc]; rfl
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
    qmGen_zero, qmGen_one, qmGen_two, qmGen_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, sub_zero, add_zero, zero_add,
    mul_one, neg_zero] at h0im h1re h0re h1im
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (show c 1 * Real.sqrt 2 = 0 by linarith)).resolve_right
    sqrt_two_pos.ne'
  have hc0 : c 0 = 0 := by linarith
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (show c 2 * Real.sqrt 3 = 0 by linarith)).resolve_right
    sqrt_three_pos.ne'
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (show c 3 * Real.sqrt 6 = 0 by linarith)).resolve_right
    sqrt_six_pos.ne'
  intro i; fin_cases i <;> assumption

private lemma finrank_real_fin_two_complex : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
  have hC : Module.finrank ℝ ℂ = 2 := by simpa using Module.finrank_eq_card_basis Complex.basisOneI
  rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hC]

/-- The `ℝ`-basis of `Fin 2 → ℂ` formed by `qmGen`. -/
def qmBasis : Module.Basis (Fin 4) ℝ (Fin 2 → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank qmGen_linearIndependent
    (by rw [Fintype.card_fin, finrank_real_fin_two_complex])

@[simp] theorem coe_qmBasis : ⇑qmBasis = qmGen :=
  coe_basisOfLinearIndependentOfCardEqFinrank qmGen_linearIndependent _

/-- The period `ℤ`-lattice `Λ = span ℤ {qmGen 0, qmGen 1, qmGen 2, qmGen 3}` in `ℂ²`. -/
def qmLattice : Submodule ℤ (Fin 2 → ℂ) :=
  Submodule.span ℤ (Set.range qmGen)

theorem qmLattice_def : qmLattice = Submodule.span ℤ (Set.range qmGen) := by rfl

@[simp] theorem qmGen_mem_qmLattice (a : Fin 4) : qmGen a ∈ qmLattice :=
  Submodule.subset_span ⟨a, rfl⟩

/-- The simple quaternionic abelian surface `ℂ² / Λ` for `B = (2, 3 / ℚ)` at `z = 2 i`. -/
@[expose] def qmSurface : ComplexTorus.{0} :=
  have hlat : qmLattice = Submodule.span ℤ (Set.range qmBasis) := by
    rw [qmLattice_def, coe_qmBasis]
  let _ : DiscreteTopology qmLattice :=
    hlat ▸ (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range qmBasis)))
  { space := Fin 2 → ℂ
    lattice := qmLattice
    isZLattice := ⟨by rw [hlat, Submodule.span_span_of_tower, qmBasis.span_eq]⟩ }

@[simp] theorem qmSurface_space : qmSurface.space = (Fin 2 → ℂ) := by rfl
@[simp] theorem qmSurface_lattice : qmSurface.lattice = qmLattice := by rfl

/-- The quaternionic surface `qmSurface` has complex dimension `2`. -/
@[simp] theorem qmSurface_dim : qmSurface.dim = 2 := by
  simp [ComplexTorus.dim_def, qmSurface]

/-! ### 2. Polarization, three Néron–Severi forms, and `3 ≤ ρ(qmSurface)` -/

/-- The polarization Hermitian form `H₀(w, w') = (w₀ w̄'₀ + w₁ w̄'₁) / (4 √6)`. -/
def qmForm₀ : HermitianForm (Fin 2 → ℂ) where
  toFun w w' := ((1 / (4 * Real.sqrt 6) : ℝ) : ℂ) * (w 0 * star (w' 0) + w 1 * star (w' 1))
  map_add_left' _ _ _ := by simp only [Pi.add_apply]; ring
  map_smul_left' _ _ _ := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  symm' _ _ := by
    simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring

@[simp] theorem qmForm₀_apply (w w' : Fin 2 → ℂ) :
    qmForm₀ w w' =
      ((1 / (4 * Real.sqrt 6) : ℝ) : ℂ) * (w 0 * star (w' 0) + w 1 * star (w' 1)) := by rfl

/-- Second independent Hermitian form `H₁(w, w') = (w₀ w̄'₀ - w₁ w̄'₁) / (4 √3)`. -/
def qmForm₁ : HermitianForm (Fin 2 → ℂ) where
  toFun w w' := ((1 / (4 * Real.sqrt 3) : ℝ) : ℂ) * (w 0 * star (w' 0) - w 1 * star (w' 1))
  map_add_left' _ _ _ := by simp only [Pi.add_apply]; ring
  map_smul_left' _ _ _ := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  symm' _ _ := by
    simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring

@[simp] theorem qmForm₁_apply (w w' : Fin 2 → ℂ) :
    qmForm₁ w w' =
      ((1 / (4 * Real.sqrt 3) : ℝ) : ℂ) * (w 0 * star (w' 0) - w 1 * star (w' 1)) := by rfl

/-- Third independent Hermitian form `H₂(w, w') = (w₀ w̄'₁ + w₁ w̄'₀) / (4 √2)`. -/
def qmForm₂ : HermitianForm (Fin 2 → ℂ) where
  toFun w w' := ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (w 0 * star (w' 1) + w 1 * star (w' 0))
  map_add_left' _ _ _ := by simp only [Pi.add_apply]; ring
  map_smul_left' _ _ _ := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  symm' _ _ := by
    simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring

@[simp] theorem qmForm₂_apply (w w' : Fin 2 → ℂ) :
    qmForm₂ w w' =
      ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) * (w 0 * star (w' 1) + w 1 * star (w' 0)) := by rfl

/-- `qmForm₀` is positive-definite on `ℂ²`. -/
theorem qmForm₀_isPositiveDef : qmForm₀.IsPositiveDef := by
  intro w hw
  have hne : (w 0).re ≠ 0 ∨ (w 0).im ≠ 0 ∨ (w 1).re ≠ 0 ∨ (w 1).im ≠ 0 := by
    by_contra h; push Not at h
    exact hw (funext fun i ↦ by fin_cases i <;> exact Complex.ext (by tauto) (by tauto))
  have hpos_sum : 0 < (w 0).re ^ 2 + (w 0).im ^ 2 + (w 1).re ^ 2 + (w 1).im ^ 2 := by
    rcases hne with h | h | h | h <;> positivity
  have hre : (qmForm₀ w w).re =
      (1 / (4 * Real.sqrt 6)) *
        ((w 0).re ^ 2 + (w 0).im ^ 2 + (w 1).re ^ 2 + (w 1).im ^ 2) := by
    simp only [qmForm₀_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, zero_mul,
      sub_zero, ← sq]
    ring
  rw [hre]
  exact mul_pos (div_pos one_pos (mul_pos (by norm_num) sqrt_six_pos)) hpos_sum

private lemma mem_int_span (f : (Fin 2 → ℂ) → ℂ) (h0 : f 0 = 0)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hzsmul : ∀ (c : ℤ) x, f (c • x) = (c : ℂ) * f x)
    (hgen : ∀ a : Fin 4, ∃ n : ℤ, (f (qmGen a)).im = (n : ℝ)) :
    ∀ v ∈ qmLattice, ∃ n : ℤ, (f v).im = (n : ℝ) := by
  intro v hv; rw [qmLattice_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hgen a
  | zero => exact ⟨0, by simp [h0]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨nx, hnx⟩ := ihx; obtain ⟨ny, hny⟩ := ihy
    exact ⟨nx + ny, by rw [hadd, Complex.add_im, hnx, hny, Int.cast_add]⟩
  | smul c x _ ihx =>
    obtain ⟨nx, hnx⟩ := ihx
    exact ⟨c * nx, by
      rw [hzsmul, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, hnx,
        Int.cast_mul]⟩

private lemma mem_neronSeveri_of_lt {H : HermitianForm (Fin 2 → ℂ)}
    (hlt : ∀ a b : Fin 4, a < b → ∃ n : ℤ, (H (qmGen a) (qmGen b)).im = (n : ℝ)) :
    H ∈ qmSurface.NeronSeveri := by
  have hgen : ∀ a b : Fin 4, ∃ n : ℤ, (H (qmGen a) (qmGen b)).im = (n : ℝ) := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt a b hab
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := hlt b a hba
      exact ⟨-n, by rw [H.im_symm (qmGen b) (qmGen a), hn, Int.cast_neg]⟩
  intro v hv w hw
  refine mem_int_span (fun y ↦ H v y) (H.map_zero_right v) (H.map_add_right v)
    (fun c x ↦ H.map_zsmul_right c v x)
    (fun b ↦ mem_int_span (fun x ↦ H x (qmGen b)) (H.map_zero_left _)
      (fun x y ↦ H.map_add_left x y _) (fun c x ↦ H.map_zsmul_left c x _)
      (fun a ↦ hgen a b) v hv) w hw

private lemma qm_fin4_lt {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ a b : Fin 4, a < b → P a b := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | assumption

private lemma ofReal_mul_im_eq {r t : ℝ} {z : ℂ} (n : ℤ)
    (hz : z.im = t) (ht : r * t = (n : ℝ)) : ∃ m : ℤ, (((r : ℂ) * z)).im = (m : ℝ) :=
  ⟨n, by simp [hz, ht]⟩

/-- `qmForm₀` lies in `qmSurface.NeronSeveri`. -/
theorem qmForm₀_mem_neronSeveri : qmForm₀ ∈ qmSurface.NeronSeveri := by
  refine mem_neronSeveri_of_lt (qm_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_)
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩
  · exact ofReal_mul_im_eq 0 (t := 2 * Real.sqrt 3 + -(Real.sqrt 3 * 2))
      (by simp [Complex.mul_im, Complex.mul_re]) (by rw [Int.cast_zero]; ring)
  · exact ofReal_mul_im_eq 1 (t := 2 * Real.sqrt 6 + Real.sqrt 6 * 2)
      (by simp [Complex.mul_im, Complex.mul_re])
      (by rw [Int.cast_one]; field_simp [sqrt_six_pos.ne']; ring)
  · exact ofReal_mul_im_eq 1
      (t := Real.sqrt 2 * 2 * Real.sqrt 3 + Real.sqrt 2 * (Real.sqrt 3 * 2))
      (by simp [Complex.mul_im, Complex.mul_re])
      (by rw [sqrt_six_eq, Int.cast_one]; field_simp [sqrt_two_pos.ne', sqrt_three_pos.ne']; ring)
  · exact ofReal_mul_im_eq 0
      (t := Real.sqrt 2 * 2 * Real.sqrt 6 + -(Real.sqrt 2 * (Real.sqrt 6 * 2)))
      (by simp [Complex.mul_im, Complex.mul_re]) (by rw [Int.cast_zero]; ring)
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩

/-- `qmForm₀` is a polarization on `qmSurface`. -/
theorem qmForm₀_isPolarization : qmSurface.IsPolarization qmForm₀ :=
  ⟨qmForm₀_mem_neronSeveri, qmForm₀_isPositiveDef⟩

/-- The quaternionic surface `qmSurface` is polarizable (an abelian surface). -/
theorem qmSurface_isPolarizable : qmSurface.IsPolarizable :=
  ⟨qmForm₀, qmForm₀_isPolarization⟩

/-- `qmForm₁` lies in `qmSurface.NeronSeveri`. -/
theorem qmForm₁_mem_neronSeveri : qmForm₁ ∈ qmSurface.NeronSeveri := by
  refine mem_neronSeveri_of_lt (qm_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_)
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩
  · exact ofReal_mul_im_eq 1 (t := 2 * Real.sqrt 3 + Real.sqrt 3 * 2)
      (by simp [Complex.mul_im, Complex.mul_re])
      (by rw [Int.cast_one]; field_simp [sqrt_three_pos.ne']; ring)
  · exact ofReal_mul_im_eq 0 (t := 2 * Real.sqrt 6 - Real.sqrt 6 * 2)
      (by simp [Complex.mul_im, Complex.mul_re]) (by rw [Int.cast_zero]; ring)
  · exact ofReal_mul_im_eq 0
      (t := Real.sqrt 2 * 2 * Real.sqrt 3 - Real.sqrt 2 * (Real.sqrt 3 * 2))
      (by simp [Complex.mul_im, Complex.mul_re]) (by rw [Int.cast_zero]; ring)
  · exact ofReal_mul_im_eq 2
      (t := Real.sqrt 2 * 2 * Real.sqrt 6 + Real.sqrt 2 * (Real.sqrt 6 * 2))
      (by simp [Complex.mul_im, Complex.mul_re])
      (by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq, Real.sq_sqrt (by norm_num)]
        rw [sqrt_six_eq, Int.cast_ofNat]; field_simp [sqrt_three_pos.ne']; nlinarith)
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩

/-- `qmForm₂` lies in `qmSurface.NeronSeveri`. -/
theorem qmForm₂_mem_neronSeveri : qmForm₂ ∈ qmSurface.NeronSeveri := by
  refine mem_neronSeveri_of_lt (qm_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_)
  · exact ofReal_mul_im_eq (-1) (t := -(2 * Real.sqrt 2) + -(Real.sqrt 2 * 2))
      (by simp [Complex.mul_im, Complex.mul_re])
      (by rw [Int.cast_neg, Int.cast_one]; field_simp [sqrt_two_pos.ne']; ring)
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩
  · exact ⟨0, by simp [Complex.mul_im, Complex.mul_re]⟩
  · exact ofReal_mul_im_eq 3
      (t := Real.sqrt 3 * (Real.sqrt 6 * 2) + Real.sqrt 3 * 2 * Real.sqrt 6)
      (by simp [Complex.mul_im, Complex.mul_re])
      (by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq, Real.sq_sqrt (by norm_num)]
        rw [sqrt_six_eq, Int.cast_ofNat]; field_simp [sqrt_two_pos.ne']; nlinarith)

private lemma int_eq_zero_of_mul_inv_four {c : ℤ} {r : ℝ} (hr : 0 < r)
    (h : (c : ℝ) * (1 / (4 * r)) = 0) : c = 0 := by
  exact_mod_cast (mul_eq_zero.mp h).resolve_right
    (one_div_ne_zero (mul_ne_zero (by norm_num) hr.ne'))

/-- The Picard number of `qmSurface` is at least `3`, witnessed by `qmForm₀`, `qmForm₁`, `qmForm₂`.
-/
theorem three_le_picardNumber_qmSurface : 3 ≤ qmSurface.picardNumber := by
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] qmSurface.NeronSeveri :=
    { toFun c := c 0 • ⟨qmForm₀, qmForm₀_mem_neronSeveri⟩ +
        c 1 • ⟨qmForm₁, qmForm₁_mem_neronSeveri⟩ + c 2 • ⟨qmForm₂, qmForm₂_mem_neronSeveri⟩
      map_add' _ _ := by simp [add_smul]; abel
      map_smul' _ _ := by simp [mul_smul, smul_add] }
  have hinj : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hval : ∀ v w : Fin 2 → ℂ,
        (c 0 : ℂ) * qmForm₀ v w + (c 1 : ℂ) * qmForm₁ v w + (c 2 : ℂ) * qmForm₂ v w = 0 := by
      intro v w
      have hS : (c 0 • qmForm₀ + c 1 • qmForm₁ + c 2 • qmForm₂) v w = 0 :=
        show (φ c).1 v w = 0 by rw [hc]; rfl
      simpa only [HermitianForm.add_apply, HermitianForm.zsmul_apply, zsmul_eq_mul] using hS
    have e0 := congrArg Complex.re (hval ![1, 0] ![1, 0])
    have e1 := congrArg Complex.re (hval ![0, 1] ![0, 1])
    have e2 := congrArg Complex.re (hval ![1, 0] ![0, 1])
    simp only [qmForm₀_apply, qmForm₁_apply, qmForm₂_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_zero, mul_one, mul_zero, add_zero, zero_add, sub_zero,
      zero_sub, mul_neg, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at e0 e1 e2
    have hc0 : c 0 = 0 := int_eq_zero_of_mul_inv_four sqrt_six_pos (by linarith)
    have hc1 : c 1 = 0 := int_eq_zero_of_mul_inv_four sqrt_three_pos (by
      rw [hc0, Int.cast_zero, zero_mul, zero_add] at e0; linarith)
    have hc2 : c 2 = 0 := int_eq_zero_of_mul_inv_four sqrt_two_pos (by linarith)
    ext i; fin_cases i <;> assumption
  simpa [ComplexTorus.picardNumber_def] using LinearMap.finrank_le_finrank_of_injective hinj

/-! ### 3. Quaternion algebra `(2, 3 / ℚ)`, norm descent, and simplicity of `qmSurface` -/

/-- The reduced norm `x² - 2 y² - 3 z² + 6 w²` on `ℤ⁴`. -/
def qmNorm (a : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  a.1 ^ 2 - 2 * a.2.1 ^ 2 - 3 * a.2.2.1 ^ 2 + 6 * a.2.2.2 ^ 2

@[simp] theorem qmNorm_apply (x y z w : ℤ) :
    qmNorm (x, y, z, w) = x ^ 2 - 2 * y ^ 2 - 3 * z ^ 2 + 6 * w ^ 2 := by rfl

/-- Quaternion conjugation `(x, y, z, w) ↦ (x, -y, -z, -w)`. -/
def qmConj (a : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

@[simp] theorem qmConj_apply (x y z w : ℤ) : qmConj (x, y, z, w) = (x, -y, -z, -w) := by rfl

/-- Multiplication in the integral order `ℤ ⊕ ℤ i ⊕ ℤ j ⊕ ℤ ij` of `(2, 3 / ℚ)`. -/
def qmMul (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1 * b.1 + 2 * a.2.1 * b.2.1 + 3 * a.2.2.1 * b.2.2.1 - 6 * a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 - 3 * a.2.2.1 * b.2.2.2 + 3 * a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 + a.2.2.1 * b.1 + 2 * a.2.1 * b.2.2.2 - 2 * a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.2.2 * b.1 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1)

@[simp] theorem qmMul_apply (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : ℤ) :
    qmMul (x₁, y₁, z₁, w₁) (x₂, y₂, z₂, w₂) =
      (x₁ * x₂ + 2 * y₁ * y₂ + 3 * z₁ * z₂ - 6 * w₁ * w₂,
       x₁ * y₂ + y₁ * x₂ - 3 * z₁ * w₂ + 3 * w₁ * z₂,
       x₁ * z₂ + z₁ * x₂ + 2 * y₁ * w₂ - 2 * w₁ * y₂,
       x₁ * w₂ + w₁ * x₂ + y₁ * z₂ - z₁ * y₂) := by rfl

/-- Representation `ι : ℤ⁴ → M₂(ℂ)` of the quaternion order `ℤ ⊕ ℤ i ⊕ ℤ j ⊕ ℤ ij`. -/
def qmMat (a : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(a.1 : ℂ) + (a.2.1 : ℂ) * (Real.sqrt 2 : ℂ),
      (a.2.2.1 : ℂ) * (Real.sqrt 3 : ℂ) + (a.2.2.2 : ℂ) * (Real.sqrt 6 : ℂ)],
    ![(a.2.2.1 : ℂ) * (Real.sqrt 3 : ℂ) - (a.2.2.2 : ℂ) * (Real.sqrt 6 : ℂ),
      (a.1 : ℂ) - (a.2.1 : ℂ) * (Real.sqrt 2 : ℂ)]]

@[simp] theorem qmMat_apply (x y z w : ℤ) :
    qmMat (x, y, z, w) =
      ![![(x : ℂ) + (y : ℂ) * (Real.sqrt 2 : ℂ),
          (z : ℂ) * (Real.sqrt 3 : ℂ) + (w : ℂ) * (Real.sqrt 6 : ℂ)],
        ![(z : ℂ) * (Real.sqrt 3 : ℂ) - (w : ℂ) * (Real.sqrt 6 : ℂ),
          (x : ℂ) - (y : ℂ) * (Real.sqrt 2 : ℂ)]] := by rfl

private lemma int_sq_sub_two_sq_mod_three {a b m : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 3 * m) :
    ∃ a' b' : ℤ, a = 3 * a' ∧ b = 3 * b' := by
  have ha : a = 3 * (a / 3) + a % 3 := by omega
  have hb : b = 3 * (b / 3) + b % 3 := by omega
  have hdiv : (3 * (a / 3) + a % 3) ^ 2 - 2 * (3 * (b / 3) + b % 3) ^ 2 = 3 * m := by
    rwa [← ha, ← hb]
  have hmod : (a % 3) ^ 2 - 2 * (b % 3) ^ 2 = 3 * (m - 3 * (a / 3) ^ 2 - 2 * (a / 3) * (a % 3) +
      6 * (b / 3) ^ 2 + 4 * (b / 3) * (b % 3)) := by linear_combination hdiv
  have hr : a % 3 = 0 ∧ b % 3 = 0 := by
    rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h1 | h1 | h1 <;>
      rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega) with h2 | h2 | h2
    · exact ⟨h1, h2⟩
    all_goals rw [h1, h2] at hmod; omega
  exact ⟨a / 3, b / 3, by omega, by omega⟩

private lemma qmNorm_eq_zero_aux :
    ∀ n : ℕ, ∀ x y z w : ℤ, x.natAbs + y.natAbs + z.natAbs + w.natAbs = n →
      x ^ 2 - 2 * y ^ 2 - 3 * z ^ 2 + 6 * w ^ 2 = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z w hn hnorm
    by_cases hn0 : n = 0
    · omega
    · obtain ⟨x', y', rfl, rfl⟩ := int_sq_sub_two_sq_mod_three (a := x) (b := y)
        (m := z ^ 2 - 2 * w ^ 2) (by linear_combination hnorm)
      have hdiv1 : z ^ 2 - 2 * w ^ 2 = 3 * (x' ^ 2 - 2 * y' ^ 2) := by
        have : 3 * (z ^ 2 - 2 * w ^ 2) = 3 * (3 * (x' ^ 2 - 2 * y' ^ 2)) := by
          linear_combination -hnorm
        omega
      obtain ⟨z', w', rfl, rfl⟩ := int_sq_sub_two_sq_mod_three hdiv1
      have hdiv2 : x' ^ 2 - 2 * y' ^ 2 - 3 * z' ^ 2 + 6 * w' ^ 2 = 0 := by
        have : 9 * (x' ^ 2 - 2 * y' ^ 2 - 3 * z' ^ 2 + 6 * w' ^ 2) = 0 := by
          linear_combination hnorm
        omega
      have hsum_lt : x'.natAbs + y'.natAbs + z'.natAbs + w'.natAbs < n := by
        have : (3 * x').natAbs = 3 * x'.natAbs ∧ (3 * y').natAbs = 3 * y'.natAbs ∧
            (3 * z').natAbs = 3 * z'.natAbs ∧ (3 * w').natAbs = 3 * w'.natAbs := by
          simp [Int.natAbs_mul]
        omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ hsum_lt x' y' z' w' rfl hdiv2
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- The reduced norm on `B = (2, 3 / ℚ)` is anisotropic over `ℤ` (so `B` is a division algebra). -/
theorem qmNorm_eq_zero_iff (a : ℤ × ℤ × ℤ × ℤ) : qmNorm a = 0 ↔ a = (0, 0, 0, 0) := by
  rcases a with ⟨x, y, z, w⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj h; simp [qmNorm]⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := qmNorm_eq_zero_aux _ x y z w rfl h; rfl

/-- `qmMat` is multiplicative with respect to `qmMul`. -/
theorem qmMat_mul (a b : ℤ × ℤ × ℤ × ℤ) : qmMat (qmMul a b) = qmMat a * qmMat b := by
  rcases a with ⟨x₁, y₁, z₁, w₁⟩; rcases b with ⟨x₂, y₂, z₂, w₂⟩
  have hs6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast sqrt_six_eq
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [qmMul_apply, qmMat_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] <;>
    rw [hs6] <;> ring_nf <;> simp only [hs2, hs3] <;> ring

/-- `qmMat (qmConj a) * qmMat a = (qmNorm a : ℂ) • 1`. -/
theorem qmMat_conj_mul (a : ℤ × ℤ × ℤ × ℤ) :
    qmMat (qmConj a) * qmMat a = (qmNorm a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases a with ⟨x, y, z, w⟩; rw [← qmMat_mul]
  have hmul : qmMul (qmConj (x, y, z, w)) (x, y, z, w) = (qmNorm (x, y, z, w), 0, 0, 0) := by
    ext <;> simp [qmConj, qmMul, qmNorm] <;> ring
  rw [hmul]; ext i j; fin_cases i <;> fin_cases j <;> simp [qmMat_apply]

/-- `qmMat a * qmMat (qmConj a) = (qmNorm a : ℂ) • 1`. -/
theorem qmMat_mul_conj (a : ℤ × ℤ × ℤ × ℤ) :
    qmMat a * qmMat (qmConj a) = (qmNorm a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases a with ⟨x, y, z, w⟩; rw [← qmMat_mul]
  have hmul : qmMul (x, y, z, w) (qmConj (x, y, z, w)) = (qmNorm (x, y, z, w), 0, 0, 0) := by
    ext <;> simp [qmConj, qmMul, qmNorm] <;> ring
  rw [hmul]; ext i j; fin_cases i <;> fin_cases j <;> simp [qmMat_apply]

/-- Action of `qmMat (x, y, z, w)` on `qmV0` as the integral combination of `qmGen`. -/
theorem qmMat_mulVec_qmV0 (a : ℤ × ℤ × ℤ × ℤ) :
    qmMat a *ᵥ qmV0 = a.1 • qmGen 0 + a.2.1 • qmGen 1 + a.2.2.1 • qmGen 2 + a.2.2.2 • qmGen 3 := by
  rcases a with ⟨x, y, z, w⟩; ext i
  fin_cases i <;>
    simp [qmMat_apply, qmV0_def, qmGen_zero, qmGen_one, qmGen_two, qmGen_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul] <;> ring

/-- Every vector in `qmLattice` has the form `qmMat a *ᵥ qmV0` for some `a : ℤ⁴`. -/
theorem mem_qmLattice_iff {v : Fin 2 → ℂ} :
    v ∈ qmLattice ↔ ∃ a : ℤ × ℤ × ℤ × ℤ, qmMat a *ᵥ qmV0 = v := by
  constructor
  · intro hv; rw [qmLattice_def] at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      fin_cases i
      · exact ⟨(1, 0, 0, 0), by rw [qmMat_mulVec_qmV0]; simp⟩
      · exact ⟨(0, 1, 0, 0), by rw [qmMat_mulVec_qmV0]; simp⟩
      · exact ⟨(0, 0, 1, 0), by rw [qmMat_mulVec_qmV0]; simp⟩
      · exact ⟨(0, 0, 0, 1), by rw [qmMat_mulVec_qmV0]; simp⟩
    | zero => exact ⟨(0, 0, 0, 0), by rw [qmMat_mulVec_qmV0]; simp⟩
    | add u w _ _ ihu ihw =>
      obtain ⟨a, ha⟩ := ihu; obtain ⟨b, hb⟩ := ihw
      refine ⟨(a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2), ?_⟩
      rw [← ha, ← hb, qmMat_mulVec_qmV0, qmMat_mulVec_qmV0, qmMat_mulVec_qmV0]
      simp only [add_zsmul]; abel
    | smul c u _ ihu =>
      obtain ⟨a, ha⟩ := ihu
      refine ⟨(c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2), ?_⟩
      rw [← ha, qmMat_mulVec_qmV0, qmMat_mulVec_qmV0]; simp only [mul_zsmul, smul_add]
  · rintro ⟨a, rfl⟩; rw [qmMat_mulVec_qmV0]
    exact add_mem (add_mem (add_mem (qmLattice.smul_mem _ (qmGen_mem_qmLattice 0))
      (qmLattice.smul_mem _ (qmGen_mem_qmLattice 1)))
      (qmLattice.smul_mem _ (qmGen_mem_qmLattice 2)))
      (qmLattice.smul_mem _ (qmGen_mem_qmLattice 3))

private lemma qm_stabilizer_scalar {γ : ℤ × ℤ × ℤ × ℤ} {μ' : ℂ}
    (h : qmMat γ *ᵥ qmV0 = μ' • qmV0) :
    γ.2.1 = 0 ∧ γ.2.2.1 = 0 ∧ γ.2.2.2 = 0 := by
  rcases γ with ⟨x, y, z₀, w₀⟩
  have h1 := congrFun h 1; have h0 := congrFun h 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qmMat_apply, qmV0_zero, qmV0_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one] at h1 h0
  rw [← h1] at h0
  have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one] at him hre
  have hy : y = 0 := by
    exact_mod_cast (mul_eq_zero.mp (show (y : ℝ) * Real.sqrt 2 = 0 by linarith)).resolve_right
      sqrt_two_pos.ne'
  have hzw' : 5 * (z₀ : ℝ) = 3 * (w₀ : ℝ) * Real.sqrt 2 :=
    mul_right_cancel₀ sqrt_three_pos.ne' (by rw [sqrt_six_eq] at hre; linarith)
  have hw0 : w₀ = 0 := by
    by_contra hne
    have hden : (3 * w₀ : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) hne
    have heq : ((((5 * z₀ : ℤ) / (3 * w₀ : ℤ) : ℚ) : ℝ)) = Real.sqrt 2 := by
      push_cast; field_simp [hden]; linarith
    exact irrational_sqrt_two.ne_rat ((5 * z₀ : ℤ) / (3 * w₀ : ℤ)) heq.symm
  have hz0 : z₀ = 0 := by
    rw [hw0, Int.cast_zero, mul_zero, zero_mul] at hzw'
    exact_mod_cast (show (z₀ : ℝ) = 0 by linarith)
  exact ⟨hy, hz0, hw0⟩

/-- The quaternionic abelian surface `qmSurface` is simple (no proper nonzero complex subtori). -/
theorem qmSurface_isSimple : qmSurface.IsSimple := by
  rw [ComplexTorus.isSimple_iff_dim, qmSurface_dim]
  refine ⟨by norm_num, fun W hW ⟨hW_pos, hW_lt⟩ ↦ ?_⟩
  have hW_one : Module.finrank ℂ W = 1 := by omega
  let S := qmSurface.subtorus W hW
  have hS_rank : Module.finrank ℤ S.lattice = 2 := by rw [S.finrank_lattice]; simp [S, hW_one]
  let bZ : Module.Basis (Fin 2) ℤ S.lattice := Module.finBasisOfFinrankEq ℤ S.lattice hS_rank
  let bR : Module.Basis (Fin 2) ℝ S.space := bZ.ofZLatticeBasis ℝ S.lattice
  let v₁ : W := (bZ 0).1; let v₂ : W := (bZ 1).1
  have hv₁_ne : v₁ ≠ 0 := by
    change (bZ 0).1 ≠ 0; rw [← bZ.ofZLatticeBasis_apply ℝ S.lattice 0]; exact bR.ne_zero 0
  have hv_nolin : ∀ r : ℝ, v₂ ≠ r • v₁ := fun r hr ↦ by
    have h0 : (-r) • bR 0 + (1 : ℝ) • bR 1 = 0 := by
      rw [bZ.ofZLatticeBasis_apply ℝ S.lattice 0, bZ.ofZLatticeBasis_apply ℝ S.lattice 1]
      change (-r) • v₁ + (1 : ℝ) • v₂ = 0; rw [hr, one_smul, neg_smul, neg_add_cancel]
    have hc1 := Fintype.linearIndependent_iff.mp bR.linearIndependent
      (fun i : Fin 2 ↦ if i = 0 then -r else 1) (by simpa [Fin.sum_univ_two] using h0) 1
    simp at hc1
  have hspan : Submodule.span ℂ ({v₁} : Set W) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hW_one]; exact finrank_span_singleton hv₁_ne)
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : v₂ ∈ _)
  let w₁ : Fin 2 → ℂ := v₁.1; let w₂ : Fin 2 → ℂ := v₂.1
  have hw_smul : w₂ = μ • w₁ := congrArg Subtype.val hμ.symm
  have hw₁_lat : w₁ ∈ qmLattice := (bZ 0).2
  have hw₂_lat : w₂ ∈ qmLattice := (bZ 1).2
  obtain ⟨α, hα⟩ := mem_qmLattice_iff.mp hw₁_lat
  obtain ⟨β, hβ⟩ := mem_qmLattice_iff.mp hw₂_lat
  have hα_ne : α ≠ (0, 0, 0, 0) := fun h0 ↦ hv₁_ne <| Subtype.ext <| by
    change w₁ = 0; rw [← hα, h0, qmMat_mulVec_qmV0]; simp
  have hN_ne : qmNorm α ≠ 0 := fun h0 ↦ hα_ne ((qmNorm_eq_zero_iff α).mp h0)
  let γ := qmMul (qmConj α) β
  have hγ_eig : qmMat γ *ᵥ qmV0 = (μ * (qmNorm α : ℂ)) • qmV0 := by
    calc qmMat γ *ᵥ qmV0
        = qmMat (qmConj α) *ᵥ (qmMat β *ᵥ qmV0) := by rw [qmMat_mul, Matrix.mulVec_mulVec]
      _ = μ • ((qmMat (qmConj α) * qmMat α) *ᵥ qmV0) := by
          rw [hβ, hw_smul, ← hα, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = (μ * (qmNorm α : ℂ)) • qmV0 := by
          rw [qmMat_conj_mul]; simp [Matrix.smul_mulVec, smul_smul]
  obtain ⟨hy, hz0, hw0⟩ := qm_stabilizer_scalar hγ_eig
  have hγ_mul : qmMat γ *ᵥ qmV0 = (γ.1 : ℂ) • qmV0 := by
    rcases γ with ⟨x, y, z₀, w₀⟩; dsimp only at hy hz0 hw0 ⊢; subst hy hz0 hw0
    rw [qmMat_mulVec_qmV0]; simp [qmGen_zero, qmV0_def]
  have hrel : (qmNorm α : ℂ) • w₂ = (γ.1 : ℂ) • w₁ := by
    calc (qmNorm α : ℂ) • w₂
        = (qmMat α * qmMat (qmConj α)) *ᵥ (qmMat β *ᵥ qmV0) := by
          rw [qmMat_mul_conj]; simp [hβ, Matrix.smul_mulVec]
      _ = qmMat α *ᵥ (qmMat γ *ᵥ qmV0) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← qmMat_mul]
      _ = (γ.1 : ℂ) • w₁ := by rw [hγ_mul, Matrix.mulVec_smul, hα]
  let r : ℝ := (γ.1 : ℝ) / (qmNorm α : ℝ)
  have hN_C : (qmNorm α : ℂ) ≠ 0 := by exact_mod_cast hN_ne
  have hr_eq : (qmNorm α : ℂ) • (r • w₁) = (qmNorm α : ℂ) • w₂ := by
    rw [hrel, ← algebraMap_smul ℂ r w₁, smul_smul]
    have hmul : (qmNorm α : ℂ) * algebraMap ℝ ℂ r = (γ.1 : ℂ) := by
      have hR : (qmNorm α : ℝ) * r = (γ.1 : ℝ) := mul_div_cancel₀ _ (by exact_mod_cast hN_ne)
      change (qmNorm α : ℂ) * (r : ℂ) = (γ.1 : ℂ)
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, hR, Complex.ofReal_intCast]
    rw [hmul]
  exact hv_nolin r (Subtype.ext (smul_right_injective (Fin 2 → ℂ) hN_C hr_eq.symm))

/-! ### 4. Invariants of `qmSurface` and `qmSurface.pow k`, and refutation of Remark 3.4 -/

/-- The quaternionic abelian surface `qmSurface` has Picard number `3`. -/
theorem picardNumber_qmSurface : qmSurface.picardNumber = 3 := by
  have hle := qmSurface_isSimple.two_mul_picardNumber_le_three_mul_dim qmSurface_isPolarizable
  rw [qmSurface_dim] at hle; have hge := three_le_picardNumber_qmSurface; omega

private def qmEnd (a : ℤ × ℤ × ℤ × ℤ) : qmSurface.End :=
  Hom.ofAnalytic (Matrix.mulVecLin (qmMat a)) fun v hv ↦ by
    obtain ⟨b, rfl⟩ := mem_qmLattice_iff.mp hv
    refine mem_qmLattice_iff.mpr ⟨qmMul a b, ?_⟩
    change qmMat (qmMul a b) *ᵥ qmV0 = qmMat a *ᵥ (qmMat b *ᵥ qmV0)
    rw [qmMat_mul, Matrix.mulVec_mulVec]

private lemma analyticRep_qmEnd (a : ℤ × ℤ × ℤ × ℤ) :
    (qmEnd a).analyticRep = Matrix.mulVecLin (qmMat a) :=
  ComplexTorus.analyticRep_ofAnalytic (X := qmSurface) (Y := qmSurface)
    (Matrix.mulVecLin (qmMat a)) _

/-- The quaternionic abelian surface `qmSurface` has endomorphism rank `4`. -/
theorem finrank_end_qmSurface : Module.finrank ℤ qmSurface.End = 4 := by
  have hle := qmSurface_isSimple.finrank_end_le_two_mul_dim
  rw [qmSurface_dim] at hle
  let Φ : (Fin 4 → ℤ) →ₗ[ℤ] qmSurface.End :=
    { toFun c := c 0 • qmEnd (1, 0, 0, 0) + c 1 • qmEnd (0, 1, 0, 0) +
        c 2 • qmEnd (0, 0, 1, 0) + c 3 • qmEnd (0, 0, 0, 1)
      map_add' _ _ := by simp [add_smul]; abel
      map_smul' _ _ := by simp [mul_smul, smul_add] }
  have hinj : Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hlin : c 0 • (qmMat (1, 0, 0, 0)).mulVecLin + c 1 • (qmMat (0, 1, 0, 0)).mulVecLin +
        c 2 • (qmMat (0, 0, 1, 0)).mulVecLin + c 3 • (qmMat (0, 0, 0, 1)).mulVecLin = 0 := by
      have h0 : (Φ c).analyticRep = 0 := by rw [hc, map_zero]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul,
        analyticRep_qmEnd] at h0
      exact h0
    have heval0 : c 0 • (qmMat (1, 0, 0, 0) *ᵥ qmV0) + c 1 • (qmMat (0, 1, 0, 0) *ᵥ qmV0) +
        c 2 • (qmMat (0, 0, 1, 0) *ᵥ qmV0) + c 3 • (qmMat (0, 0, 0, 1) *ᵥ qmV0) = 0 := by
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.mulVecLin_apply,
        LinearMap.zero_apply] using LinearMap.congr_fun hlin qmV0
    have heval : (c 0 : ℝ) • qmGen 0 + (c 1 : ℝ) • qmGen 1 +
        (c 2 : ℝ) • qmGen 2 + (c 3 : ℝ) • qmGen 3 = 0 := by
      simp only [qmMat_mulVec_qmV0, zero_smul, one_smul, add_zero, zero_add] at heval0
      simpa only [Int.cast_smul_eq_zsmul ℝ] using heval0
    have hc_zero := Fintype.linearIndependent_iff.mp qmGen_linearIndependent
      (fun i ↦ (c i : ℝ)) (by simpa [Fin.sum_univ_four] using heval)
    ext i; exact_mod_cast hc_zero i
  have hge : 4 ≤ Module.finrank ℤ qmSurface.End := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- `qmSurface` contains no elliptic curve as a complex subtorus. -/
theorem qmSurface_no_elliptic_subtorus :
    ¬ ∃ (W : Submodule ℂ qmSurface.space) (hW : qmSurface.IsSubtorusSubspace W),
      (qmSurface.subtorus W hW).IsEllipticCurve := by
  rintro ⟨W, hW, hE⟩
  rcases qmSurface_isSimple.2 W hW with rfl | rfl
  · rw [ComplexTorus.isEllipticCurve_iff, ComplexTorus.dim_subtorus, finrank_bot] at hE; omega
  · rw [ComplexTorus.isEllipticCurve_iff, ComplexTorus.dim_subtorus, finrank_top,
      ← ComplexTorus.dim_def, qmSurface_dim] at hE; omega

/-- For every `k : ℕ`, `qmSurface.pow k` has complex dimension `2 * k`. -/
theorem qmSurface_pow_dim (k : ℕ) : (qmSurface.pow k).dim = 2 * k := by
  simp [ComplexTorus.dim_pow, mul_comm]

/-- For every `k : ℕ`, `qmSurface.pow k` is polarizable (an abelian variety). -/
theorem qmSurface_pow_isPolarizable (k : ℕ) : (qmSurface.pow k).IsPolarizable :=
  qmSurface_isPolarizable.pow k

/-- For every `k : ℕ`, `(qmSurface.pow k).picardNumber = k * (2 * k + 1)`. -/
theorem picardNumber_qmSurface_pow (k : ℕ) :
    (qmSurface.pow k).picardNumber = k * (2 * k + 1) := by
  have h2 := ComplexTorus.two_mul_picardNumber_pow qmSurface_isPolarizable k
  rw [picardNumber_qmSurface, finrank_end_qmSurface] at h2
  rcases k with _ | m
  · simp at h2 ⊢; omega
  · simp only [Nat.add_sub_cancel] at h2; linarith

/-- For every `k ≥ 1`, `qmSurface.pow k` contains no elliptic curve as a complex subtorus. -/
theorem qmSurface_pow_no_elliptic_subtorus {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (W : Submodule ℂ (qmSurface.pow k).space) (hW : (qmSurface.pow k).IsSubtorusSubspace W),
      ((qmSurface.pow k).subtorus W hW).IsEllipticCurve := by
  rintro ⟨W, hW, hE⟩
  have hiso : (qmSurface.pow k).AreIsogenous (ComplexTorus.finPi fun _ : Fin 1 ↦ qmSurface.pow k) :=
    (ComplexTorus.finPiOneIso fun _ : Fin 1 ↦ qmSurface.pow k).symm.areIsogenous
  obtain ⟨_, hi⟩ := (ComplexTorus.exists_subtorus_areIsogenous_iff_exists_factor
    hE.isSimple (fun _ ↦ qmSurface_isSimple) (fun _ ↦ hk) hiso).mp
      ⟨W, hW, ComplexTorus.AreIsogenous.refl _⟩
  have hdim := hi.dim_eq
  rw [qmSurface_dim, (ComplexTorus.isEllipticCurve_iff _).mp hE] at hdim; omega

/-- For every `k ≥ 1`, there is no nonzero homomorphism from any elliptic curve to
`qmSurface.pow k`. -/
theorem qmSurface_pow_no_hom_from_elliptic {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (E : ComplexTorus.{0}) (f : E.Hom (qmSurface.pow k)), E.IsEllipticCurve ∧ f ≠ 0 := by
  rintro ⟨E, f, hE, hf⟩
  have hA_ne : f.analyticRep ≠ 0 := fun h0 ↦
    hf (ComplexTorus.analyticRep_injective E (qmSurface.pow k) (h0.trans (map_zero _).symm))
  have hker : LinearMap.ker f.analyticRep = ⊥ :=
    (hE.isSimple.2 _ f.isSubtorusSubspace_ker).resolve_right fun htop ↦
      hA_ne (LinearMap.ker_eq_top.mp htop)
  have hdim_range : Module.finrank ℂ (LinearMap.range f.analyticRep) = 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker f.analyticRep
    rwa [hker, finrank_bot, add_zero, ← ComplexTorus.dim_def, E.isEllipticCurve_iff.mp hE] at hrank
  exact qmSurface_pow_no_elliptic_subtorus hk
    ⟨LinearMap.range f.analyticRep, f.isSubtorusSubspace_range,
      by simp [ComplexTorus.isEllipticCurve_iff, hdim_range]⟩

/-- For every `k ≥ 1`, `qmSurface.pow k` is not isogenous to `E ^ (2 * k)` for any elliptic
curve `E`. -/
theorem qmSurface_pow_not_areIsogenous_elliptic_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ E : ComplexTorus.{0},
      E.IsEllipticCurve ∧ (qmSurface.pow k).AreIsogenous (E.pow (qmSurface.pow k).dim) := by
  rintro ⟨E, hE, hiso⟩
  have hiso' : (qmSurface.pow k).AreIsogenous
      (ComplexTorus.finPi fun _ : Fin 1 ↦ E.pow (qmSurface.pow k).dim) :=
    hiso.trans
      (ComplexTorus.finPiOneIso fun _ : Fin 1 ↦ E.pow (qmSurface.pow k).dim).symm.areIsogenous
  have hdim_pos : 1 ≤ (qmSurface.pow k).dim := by rw [qmSurface_pow_dim]; omega
  obtain ⟨W, hW, hWE⟩ := (ComplexTorus.exists_subtorus_areIsogenous_iff_exists_factor
    hE.isSimple (fun _ ↦ hE.isSimple) (fun _ ↦ hdim_pos) hiso').mpr
      ⟨0, ComplexTorus.AreIsogenous.refl E⟩
  exact qmSurface_pow_no_elliptic_subtorus hk
    ⟨W, hW, by rw [ComplexTorus.isEllipticCurve_iff, hWE.dim_eq, E.isEllipticCurve_iff.mp hE]⟩

/-- `qmSurface` is not isogenous to the square of any elliptic curve. -/
theorem qmSurface_not_areIsogenous_elliptic_pow :
    ¬ ∃ E : ComplexTorus.{0}, E.IsEllipticCurve ∧ qmSurface.AreIsogenous (E.pow 2) := by
  rintro ⟨E, hE, hiso⟩
  have hiso1 : (qmSurface.pow 1).AreIsogenous (E.pow (qmSurface.pow 1).dim) := by
    rw [qmSurface_pow_dim, mul_one]
    exact (ComplexTorus.finPiOneIso fun _ : Fin 1 ↦ qmSurface).areIsogenous.trans hiso
  exact qmSurface_pow_not_areIsogenous_elliptic_pow le_rfl ⟨E, hE, hiso1⟩

/-- Dimension-`2` counterexample showing that a polarizable abelian surface with maximal
non-CM Picard number `ρ = 3 = g(g + 1) / 2` and no CM elliptic subtorus need not be isogenous
to the square of an elliptic curve. -/
theorem remark_3_4_counterexample :
    ∃ X : ComplexTorus.{0},
      X.IsPolarizable ∧ X.dim = 2 ∧ X.picardNumber = X.dim * (X.dim + 1) / 2 ∧
      (¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
        (X.subtorus W hW).HasComplexMultiplication) ∧
      (¬ ∃ E : ComplexTorus.{0}, E.IsEllipticCurve ∧ ¬ E.HasComplexMultiplication ∧
        X.AreIsogenous (E.pow X.dim)) := by
  refine ⟨qmSurface, qmSurface_isPolarizable, qmSurface_dim,
    by rw [picardNumber_qmSurface, qmSurface_dim], ?_, ?_⟩
  · rintro ⟨W, hW, hCM⟩; exact qmSurface_no_elliptic_subtorus ⟨W, hW, hCM.1⟩
  · rintro ⟨E, hE, _, hiso⟩
    exact qmSurface_not_areIsogenous_elliptic_pow ⟨E, hE, qmSurface_dim ▸ hiso⟩

/-- Even-dimension counterexample family: for every `k ≥ 1`, `qmSurface.pow k` is a polarizable
abelian variety of dimension `g = 2 * k` with `ρ = g(g + 1) / 2` containing no CM elliptic
subtorus, yet not isogenous to `E^g` for any elliptic curve `E`. -/
theorem remark_3_4_counterexample_even_dim (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : ComplexTorus.{0},
      X.IsPolarizable ∧ X.dim = 2 * k ∧ X.picardNumber = X.dim * (X.dim + 1) / 2 ∧
      (¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
        (X.subtorus W hW).HasComplexMultiplication) ∧
      (¬ ∃ E : ComplexTorus.{0}, E.IsEllipticCurve ∧ ¬ E.HasComplexMultiplication ∧
        X.AreIsogenous (E.pow X.dim)) := by
  refine ⟨qmSurface.pow k, qmSurface_pow_isPolarizable k, qmSurface_pow_dim k, ?_, ?_, ?_⟩
  · rw [picardNumber_qmSurface_pow, qmSurface_pow_dim,
      show 2 * k * (2 * k + 1) = k * (2 * k + 1) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  · rintro ⟨W, hW, hCM⟩; exact qmSurface_pow_no_elliptic_subtorus hk ⟨W, hW, hCM.1⟩
  · rintro ⟨E, hE, _, hiso⟩; exact qmSurface_pow_not_areIsogenous_elliptic_pow hk ⟨E, hE, hiso⟩

/-- Direct negation of the claim that every polarizable abelian variety of dimension `g ≥ 2` with
`ρ(X) = g(g + 1) / 2` and no CM elliptic subtorus is isogenous to `E^g` for a non-CM elliptic
curve `E`. -/
theorem not_remark_3_4 :
    ¬ (∀ X : ComplexTorus.{0},
      X.IsPolarizable → 2 ≤ X.dim → X.picardNumber = X.dim * (X.dim + 1) / 2 →
      (¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
        (X.subtorus W hW).HasComplexMultiplication) →
      ∃ E : ComplexTorus.{0}, E.IsEllipticCurve ∧ ¬ E.HasComplexMultiplication ∧
        X.AreIsogenous (E.pow X.dim)) := by
  intro hall
  obtain ⟨X, hpol, hdim, hpic, hnoCM, hnot⟩ := remark_3_4_counterexample
  exact hnot (hall X hpol (by omega) hpic hnoCM)

end Papers.arxiv_2503_21642

