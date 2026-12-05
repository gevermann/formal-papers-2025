module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.CyclotomicGolden
public import Papers.arxiv_2509_06036.ModularPresentation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Parametric `PGL(2, F)` Quantization Algebra

Shared field-parametric projective `2 × 2` algebra for the Morier-Genoud–Ovsienko quantization
generators and their sixth-root-of-unity conjugates (`arXiv:2509.06036v1`, Sections 2–4), together
with cyclotomic rational-function helpers over `RatFunc K`.

## Main declarations

* `ModularGroup.QuantAux`: parametric `PGL(2, F)` quantization generators (`mgoTAux`, `mgoSAux`,
  `mgoLAux`, `mgoVAux`, `mgoUAux`, `mgoKAux`, `conjSAux`, `conjLAux`, `conjNAux`, `conjVAux`,
  `conjUAux`, `conjKAux`), their defining group relations, inner-conjugation laws, and Möbius
  actions on `OnePoint F`.
* `ModularGroup.QuantAux.ratFunc_X_sq_sub_X_add_one_ne_zero`,
  `ModularGroup.QuantAux.ratFunc_X_ne_C`: polynomial nonvanishing facts in `RatFunc K`.

## Source correspondence

* `arXiv:2509.06036v1`, Sections 2–4: algebraic identities for the generators `T_q`, `S_q`, `L`,
  `U_q`, `V_q`, `K_q`, `S_q^±`, `L_q^±`, `U_q^±`, `V_q^±`, `K_q^±` and the inner conjugators
  over any field `F`.
-/

@[expose] public section

open OnePoint
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_def mkFinTwo_mul
  mkFinTwo_inv mkFinTwo_eq_mkFinTwo_iff mkFinTwo_smul_coe mkFinTwo_smul_infty)

namespace ModularGroup.QuantAux

lemma mkFinTwo_eq_one_of_diag {R : Type*} [CommRing R] {a b c d : R}
    (h : IsUnit (a * d - b * c)) (hb : b = 0) (hc : c = 0) (had : a = d) :
    mkFinTwo a b c d h = 1 := by
  rw [mkFinTwo_def, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries]
  simp [hb, hc, had]

lemma mkFinTwo_eq_of_scale {F : Type*} [Field F] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ u : F}
    (h₁ : IsUnit (a₁ * d₁ - b₁ * c₁)) (h₂ : IsUnit (a₂ * d₂ - b₂ * c₂)) (hu : u ≠ 0)
    (ha : a₁ * u = a₂) (hb : b₁ * u = b₂) (hc : c₁ * u = c₂) (hd : d₁ * u = d₂) :
    mkFinTwo a₁ b₁ c₁ d₁ h₁ = mkFinTwo a₂ b₂ c₂ d₂ h₂ :=
  (mkFinTwo_eq_mkFinTwo_iff h₁ h₂).mpr ⟨Units.mk0 u hu, ha, hb, hc, hd⟩

section ParametricField

variable {F : Type*} [Field F]

lemma isUnit_det_mgoV {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    IsUnit (q * (-q) - (1 - q) * (q - q ^ 2)) := by
  rw [show q * (-q) - (1 - q) * (q - q ^ 2) = -q * (q ^ 2 - q + 1) by ring]
  exact (mul_ne_zero (neg_ne_zero.mpr hq) hcyc).isUnit

lemma isUnit_det_mgoU {q : F} (hcyc : q ^ 2 - q + 1 ≠ 0) :
    IsUnit ((q - 1) * (1 - q) - 1 * q) := by
  rw [show (q - 1) * (1 - q) - 1 * q = -(q ^ 2 - q + 1) by ring]
  exact (neg_ne_zero.mpr hcyc).isUnit

lemma isUnit_det_mgoK {q : F} (hcyc : q ^ 2 - q + 1 ≠ 0) :
    IsUnit (1 * (-1) - (-q) * (1 - q)) := by
  rw [show 1 * (-1) - (-q) * (1 - q) = -(q ^ 2 - q + 1) by ring]
  exact (neg_ne_zero.mpr hcyc).isUnit

/-- Parametric Morier-Genoud–Ovsienko translation generator `[[q, 1], [0, 1]]` over a field. -/
noncomputable def mgoTAux (q : F) (hq : q ≠ 0) : PGL(2, F) :=
  mkFinTwo q 1 0 1 (by simpa using hq.isUnit)

theorem mgoTAux_def (q : F) (hq : q ≠ 0) :
    mgoTAux q hq = mkFinTwo q 1 0 1 (by simpa using hq.isUnit) := by rfl

/-- Parametric Morier-Genoud–Ovsienko inversion generator `[[0, -1], [q, 0]]` over a field. -/
noncomputable def mgoSAux (q : F) (hq : q ≠ 0) : PGL(2, F) :=
  mkFinTwo 0 (-1) q 0 (by simpa using hq.isUnit)

theorem mgoSAux_def (q : F) (hq : q ≠ 0) :
    mgoSAux q hq = mkFinTwo 0 (-1) q 0 (by simpa using hq.isUnit) := by rfl

/-- Parametric order-three generator `[[1, -1], [1, 0]]` over a field. -/
noncomputable def mgoLAux : PGL(2, F) := mkFinTwo (1 : F) (-1) 1 0 (by norm_num)

theorem mgoLAux_def : (mgoLAux : PGL(2, F)) = mkFinTwo (1 : F) (-1) 1 0 (by norm_num) := by rfl

/-- Parametric sign involution `[[q, 1 - q], [q - q², -q]]` over a field. -/
noncomputable def mgoVAux (q : F) (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) : PGL(2, F) :=
  mkFinTwo q (1 - q) (q - q ^ 2) (-q) (isUnit_det_mgoV hq hcyc)

theorem mgoVAux_def (q : F) (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoVAux q hq hcyc = mkFinTwo q (1 - q) (q - q ^ 2) (-q) (isUnit_det_mgoV hq hcyc) := by rfl

/-- Parametric reciprocal involution `[[q - 1, 1], [q, 1 - q]]` over a field. -/
noncomputable def mgoUAux (q : F) (hcyc : q ^ 2 - q + 1 ≠ 0) : PGL(2, F) :=
  mkFinTwo (q - 1) 1 q (1 - q) (isUnit_det_mgoU hcyc)

theorem mgoUAux_def (q : F) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoUAux q hcyc = mkFinTwo (q - 1) 1 q (1 - q) (isUnit_det_mgoU hcyc) := by rfl

/-- Parametric reflection involution `[[1, -q], [1 - q, -1]]` over a field. -/
noncomputable def mgoKAux (q : F) (hcyc : q ^ 2 - q + 1 ≠ 0) : PGL(2, F) :=
  mkFinTwo 1 (-q) (1 - q) (-1) (isUnit_det_mgoK hcyc)

theorem mgoKAux_def (q : F) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoKAux q hcyc = mkFinTwo 1 (-q) (1 - q) (-1) (isUnit_det_mgoK hcyc) := by rfl

lemma mgoSAux_sq {q : F} (hq : q ≠ 0) : mgoSAux q hq ^ 2 = 1 := by
  rw [mgoSAux, mkFinTwo_def, Matrix.ProjGenLinGroup.mk_sq_eq_one_iff]
  right; simp [Matrix.trace_fin_two]

lemma mgoTAux_mul_mgoSAux {q : F} (hq : q ≠ 0) :
    mgoTAux q hq * mgoSAux q hq = mgoLAux := by
  rw [mgoTAux, mgoSAux, mgoLAux, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ (inv_ne_zero hq)
    (by field_simp [hq]; ring) (by field_simp [hq]; ring) (by field_simp [hq]; ring) (by ring)

lemma mgoLAux_pow_three : (mgoLAux : PGL(2, F)) ^ 3 = 1 := by
  rw [mgoLAux, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq, mkFinTwo_mul, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring) (by ring) (by ring)

lemma mgoVAux_eq_div {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoVAux q hq hcyc = mkFinTwo 1 ((1 - q) / q) (1 - q) (-1) (by
      have hdet : 1 * (-1) - (1 - q) / q * (1 - q) = -(q ^ 2 - q + 1) / q := by
        field_simp [hq]; ring
      rw [hdet]; exact (div_ne_zero (neg_ne_zero.mpr hcyc) hq).isUnit) := by
  rw [mgoVAux]
  exact mkFinTwo_eq_of_scale _ _ (inv_ne_zero hq)
    (by field_simp [hq]) (by field_simp [hq]) (by field_simp [hq]) (by field_simp [hq])

lemma mgoVAux_sq {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoVAux q hq hcyc ^ 2 = 1 := by
  rw [mgoVAux, mkFinTwo_def, Matrix.ProjGenLinGroup.mk_sq_eq_one_iff]
  right; simp [Matrix.trace_fin_two]

lemma mgoTAux_mul_mgoVAux {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoTAux q hq * mgoVAux q hq hcyc = mgoKAux q hcyc := by
  rw [mgoTAux, mgoVAux, mgoKAux, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ (inv_ne_zero hq) (by field_simp [hq]; ring)
    (by field_simp [hq]; ring) (by field_simp [hq]; ring) (by field_simp [hq]; ring)

lemma mgoSAux_mul_mgoVAux {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoSAux q hq * mgoVAux q hq hcyc = mgoUAux q hcyc := by
  rw [mgoSAux, mgoVAux, mgoUAux, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ (inv_ne_zero hq) (by field_simp [hq]; ring)
    (by field_simp [hq]; ring) (by field_simp [hq]; ring) (by field_simp [hq]; ring)

lemma mgoUAux_sq {q : F} (hcyc : q ^ 2 - q + 1 ≠ 0) : mgoUAux q hcyc ^ 2 = 1 := by
  rw [mgoUAux, mkFinTwo_def, Matrix.ProjGenLinGroup.mk_sq_eq_one_iff]
  right; simp [Matrix.trace_fin_two]

lemma mgoKAux_sq {q : F} (hcyc : q ^ 2 - q + 1 ≠ 0) : mgoKAux q hcyc ^ 2 = 1 := by
  rw [mgoKAux, mkFinTwo_def, Matrix.ProjGenLinGroup.mk_sq_eq_one_iff]
  right; simp [Matrix.trace_fin_two]

lemma mgoVAux_mul_mgoSAux {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoVAux q hq hcyc * mgoSAux q hq = mgoUAux q hcyc := by
  have hU : (mgoUAux q hcyc)⁻¹ = mgoUAux q hcyc :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, mgoUAux_sq])
  have hS : (mgoSAux q hq)⁻¹ = mgoSAux q hq :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, mgoSAux_sq])
  have hV : (mgoVAux q hq hcyc)⁻¹ = mgoVAux q hq hcyc :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, mgoVAux_sq])
  calc
    mgoVAux q hq hcyc * mgoSAux q hq = (mgoSAux q hq * mgoVAux q hq hcyc)⁻¹ := by
      rw [mul_inv_rev, hS, hV]
    _ = mgoUAux q hcyc := by rw [mgoSAux_mul_mgoVAux, hU]

lemma mgoKAux_mul_mgoUAux {q : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0) :
    mgoKAux q hcyc * mgoUAux q hcyc = mgoLAux := by
  rw [← mgoTAux_mul_mgoVAux hq hcyc, ← mgoVAux_mul_mgoSAux hq hcyc, mul_assoc,
    ← mul_assoc (mgoVAux q hq hcyc), ← sq, mgoVAux_sq, one_mul, mgoTAux_mul_mgoSAux]

lemma cyc_ne_zero {z : F} (hz : z ^ 2 - z + 1 = 0) : z ≠ 0 := by rintro rfl; norm_num at hz

lemma cyc_one_sub_ne_zero {z : F} (hz : z ^ 2 - z + 1 = 0) : 1 - z ≠ 0 := by
  intro h; rw [(sub_eq_zero.mp h).symm] at hz; norm_num at hz

lemma cyc_sub_ne_zero {q z : F} (hcyc : q ^ 2 - q + 1 ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    q - z ≠ 0 := fun h ↦ hcyc (by rw [sub_eq_zero.mp h]; exact hz)

lemma cyc_mul_sub_one_ne_zero {q z : F} (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : z * q - 1 ≠ 0 := by
  have hfac : (z * q - 1) * ((1 - z) * q - 1) = q ^ 2 - q + 1 := by
    linear_combination -q ^ 2 * hz
  exact fun h ↦ hcyc (by rw [← hfac, h, zero_mul])

lemma isUnit_det_conjS {q z : F} (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    IsUnit (1 * (-1) - q⁻¹ * (-q + z)) := by
  have hd : 1 * (-1) - q⁻¹ * (-q + z) = -z / q := by field_simp [hq]; ring
  rw [hd]; exact (div_ne_zero (neg_ne_zero.mpr (cyc_ne_zero hz)) hq).isUnit

lemma isUnit_det_conjL {q z : F} (hz : z ^ 2 - z + 1 = 0) :
    IsUnit (z * (-1) - 0 * (-q + z)) := by
  rw [show z * (-1) - 0 * (-q + z) = -z by ring]
  exact (neg_ne_zero.mpr (cyc_ne_zero hz)).isUnit

lemma isUnit_det_conjN {q z : F} (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    IsUnit ((q - z) * (1 - z) - 1 * 0) := by
  rw [mul_zero, sub_zero]
  exact (mul_ne_zero (sub_ne_zero.mpr hqz) (cyc_one_sub_ne_zero hz)).isUnit

lemma isUnit_det_conjV {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : IsUnit (1 * (-1) - (1 + q⁻¹) / (q - z) * (1 - q)) := by
  have hqz : q - z ≠ 0 := cyc_sub_ne_zero hcyc hz
  have hd : 1 * (-1) - (1 + q⁻¹) / (q - z) * (1 - q) = (z * q - 1) / (q * (q - z)) := by
    field_simp [hq, hqz]; ring
  rw [hd]; exact (div_ne_zero (cyc_mul_sub_one_ne_zero hcyc hz) (mul_ne_zero hq hqz)).isUnit

lemma isUnit_det_conjU {q z : F} (hcyc : q ^ 2 - q + 1 ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    IsUnit ((q - z) * (-q + z) - (z + 1) * (q ^ 2 * z ^ 2 + q)) := by
  have hfac : (q - z) * (-q + z) - (z + 1) * (q ^ 2 * z ^ 2 + q) =
      -(q - z) * z * (z * q - 1) := by
    linear_combination (-q ^ 2 * z - q ^ 2 - q * z - q) * hz
  rw [hfac]
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (cyc_sub_ne_zero hcyc hz)) (cyc_ne_zero hz))
    (cyc_mul_sub_one_ne_zero hcyc hz)).isUnit

lemma isUnit_det_conjK {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    IsUnit (1 * (-1) - (-1 + q * (1 + 1 / q) / (q - z)) * (1 - q)) := by
  have hqz : q - z ≠ 0 := cyc_sub_ne_zero hcyc hz
  have hd : 1 * (-1) - (-1 + q * (1 + 1 / q) / (q - z)) * (1 - q) = (z * q - 1) / (q - z) := by
    field_simp [hq, hqz]; ring
  rw [hd]; exact (div_ne_zero (cyc_mul_sub_one_ne_zero hcyc hz) hqz).isUnit

/-- Parametric conjugate inversion `[[1, q⁻¹], [-q + z, -1]]` at a root `z² - z + 1 = 0`. -/
noncomputable def conjSAux (q z : F) (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0) : PGL(2, F) :=
  mkFinTwo 1 q⁻¹ (-q + z) (-1) (isUnit_det_conjS hq hz)

theorem conjSAux_def (q z : F) (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    conjSAux q z hq hz = mkFinTwo 1 q⁻¹ (-q + z) (-1) (isUnit_det_conjS hq hz) := by rfl

/-- Parametric conjugate order-three element `[[z, 0], [-q + z, -1]]` at `z² - z + 1 = 0`. -/
noncomputable def conjLAux (q z : F) (hz : z ^ 2 - z + 1 = 0) : PGL(2, F) :=
  mkFinTwo z 0 (-q + z) (-1) (isUnit_det_conjL hz)

theorem conjLAux_def (q z : F) (hz : z ^ 2 - z + 1 = 0) :
    conjLAux q z hz = mkFinTwo z 0 (-q + z) (-1) (isUnit_det_conjL hz) := by rfl

/-- Parametric upper-triangular conjugator `[[q - z, 1], [0, 1 - z]]` for `q ≠ z`. -/
noncomputable def conjNAux (q z : F) (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) : PGL(2, F) :=
  mkFinTwo (q - z) 1 0 (1 - z) (isUnit_det_conjN hqz hz)

theorem conjNAux_def (q z : F) (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    conjNAux q z hqz hz = mkFinTwo (q - z) 1 0 (1 - z) (isUnit_det_conjN hqz hz) := by rfl

/-- Parametric conjugate sign involution `[[1, (1 + q⁻¹) / (q - z)], [1 - q, -1]]`. -/
noncomputable def conjVAux (q z : F) (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : PGL(2, F) :=
  mkFinTwo 1 ((1 + q⁻¹) / (q - z)) (1 - q) (-1) (isUnit_det_conjV hq hcyc hz)

theorem conjVAux_def (q z : F) (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjVAux q z hq hcyc hz =
      mkFinTwo 1 ((1 + q⁻¹) / (q - z)) (1 - q) (-1) (isUnit_det_conjV hq hcyc hz) := by rfl

/-- Parametric conjugate reciprocal involution `[[q - z, z + 1], [q² z² + q, -q + z]]`. -/
noncomputable def conjUAux (q z : F) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : PGL(2, F) :=
  mkFinTwo (q - z) (z + 1) (q ^ 2 * z ^ 2 + q) (-q + z) (isUnit_det_conjU hcyc hz)

theorem conjUAux_def (q z : F) (hcyc : q ^ 2 - q + 1 ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    conjUAux q z hcyc hz =
      mkFinTwo (q - z) (z + 1) (q ^ 2 * z ^ 2 + q) (-q + z) (isUnit_det_conjU hcyc hz) := by rfl

/-- Parametric conjugate reflection involution `[[1, -1 + q (1 + 1 / q) / (q - z)], [1 - q, -1]]`.
-/
noncomputable def conjKAux (q z : F) (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : PGL(2, F) :=
  mkFinTwo 1 (-1 + q * (1 + 1 / q) / (q - z)) (1 - q) (-1) (isUnit_det_conjK hq hcyc hz)

theorem conjKAux_def (q z : F) (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjKAux q z hq hcyc hz =
      mkFinTwo 1 (-1 + q * (1 + 1 / q) / (q - z)) (1 - q) (-1)
        (isUnit_det_conjK hq hcyc hz) := by rfl

lemma conjSAux_sq {q z : F} (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    conjSAux q z hq hz ^ 2 = 1 := by
  rw [conjSAux, mkFinTwo_def, Matrix.ProjGenLinGroup.mk_sq_eq_one_iff]
  right; simp [Matrix.trace_fin_two]

lemma mgoTAux_mul_conjSAux {q z : F} (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0) :
    mgoTAux q hq * conjSAux q z hq hz = conjLAux q z hz := by
  rw [mgoTAux, conjSAux, conjLAux, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by field_simp [hq]; ring)
    (by ring) (by ring)

lemma conjLAux_pow_three {q z : F} (hz : z ^ 2 - z + 1 = 0) :
    conjLAux q z hz ^ 3 = 1 := by
  rw [conjLAux, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq, mkFinTwo_mul, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring) (by linear_combination (-q + z) * hz)
    (by linear_combination (z + 1) * hz)

lemma conj_conjNAux_mgoTAux {q z : F} (hq : q ≠ 0) (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    MulAut.conj (conjNAux q z hqz hz) (mgoTAux q hq) = mgoTAux q hq := by
  have hqz' : q - z ≠ 0 := sub_ne_zero.mpr hqz
  have h1z : 1 - z ≠ 0 := cyc_one_sub_ne_zero hz
  have h1 : (q - z) * (1 - z) ≠ 0 := mul_ne_zero hqz' h1z
  rw [MulAut.conj_apply, conjNAux, mgoTAux, mkFinTwo_inv, mkFinTwo_mul, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ (inv_ne_zero h1)
    (by field_simp [hqz', h1z, h1]; ring) (by field_simp [hqz', h1z, h1]; ring) (by ring)
    (by field_simp [hqz', h1z, h1]; ring)

lemma conj_conjNAux_conjSAux {q z : F} (hq : q ≠ 0) (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    MulAut.conj (conjNAux q z hqz hz) (conjSAux q z hq hz) = mgoSAux q hq := by
  have hz0 : z ≠ 0 := cyc_ne_zero hz
  have hqz' : q - z ≠ 0 := sub_ne_zero.mpr hqz
  have hu : q * (z * (q - z))⁻¹ ≠ 0 :=
    mul_ne_zero hq (inv_ne_zero (mul_ne_zero hz0 hqz'))
  rw [MulAut.conj_apply, conjNAux, conjSAux, mgoSAux, mkFinTwo_inv, mkFinTwo_mul, mkFinTwo_mul]
  refine mkFinTwo_eq_of_scale _ _ hu ?_ ?_ ?_ ?_
  · field_simp [hq, hz0, hqz']; ring
  · field_simp [hq, hz0, hqz']; ring
  · field_simp [hq, hz0, hqz']; linear_combination (-q ^ 2 + q * z) * hz
  · field_simp [hq, hz0, hqz']; ring

lemma conj_conjNAux_conjVAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    MulAut.conj (conjNAux q z hqz hz) (conjVAux q z hq hcyc hz) = mgoVAux q hq hcyc := by
  have hz0 : z ≠ 0 := cyc_ne_zero hz
  have hqz' : q - z ≠ 0 := sub_ne_zero.mpr hqz
  have hu : (-q) * z⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) (inv_ne_zero hz0)
  rw [MulAut.conj_apply, conjNAux, conjVAux, mgoVAux, mkFinTwo_inv, mkFinTwo_mul, mkFinTwo_mul]
  refine mkFinTwo_eq_of_scale _ _ hu ?_ ?_ ?_ ?_
  · field_simp [hq, hz0, hqz']; linear_combination -q * hz
  · field_simp [hq, hz0, hqz']; ring
  · field_simp [hq, hz0, hqz']; linear_combination -(-q ^ 3 + q ^ 2 * z + q ^ 2 - q * z) * hz
  · field_simp [hq, hz0, hqz']; linear_combination q * hz

lemma conjVAux_sq {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : conjVAux q z hq hcyc hz ^ 2 = 1 := by
  have hqz : q ≠ z := sub_ne_zero.mp (cyc_sub_ne_zero hcyc hz)
  refine (MulAut.conj (conjNAux q z hqz hz)).injective ?_
  rw [map_pow, map_one, conj_conjNAux_conjVAux, mgoVAux_sq]

lemma mgoTAux_mul_conjVAux_sq {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : (mgoTAux q hq * conjVAux q z hq hcyc hz) ^ 2 = 1 := by
  have hqz : q ≠ z := sub_ne_zero.mp (cyc_sub_ne_zero hcyc hz)
  refine (MulAut.conj (conjNAux q z hqz hz)).injective ?_
  rw [map_pow, map_mul, map_one, conj_conjNAux_mgoTAux, conj_conjNAux_conjVAux,
    mgoTAux_mul_mgoVAux, mgoKAux_sq]

lemma conjSAux_mul_conjVAux_sq {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : (conjSAux q z hq hz * conjVAux q z hq hcyc hz) ^ 2 = 1 := by
  have hqz : q ≠ z := sub_ne_zero.mp (cyc_sub_ne_zero hcyc hz)
  refine (MulAut.conj (conjNAux q z hqz hz)).injective ?_
  rw [map_pow, map_mul, map_one, conj_conjNAux_conjSAux, conj_conjNAux_conjVAux,
    mgoSAux_mul_mgoVAux, mgoUAux_sq]

lemma conjVAux_mul_conjSAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjVAux q z hq hcyc hz * conjSAux q z hq hz = conjUAux q z hcyc hz := by
  have hqz : q - z ≠ 0 := cyc_sub_ne_zero hcyc hz
  have hu : -q * (q - z) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) hqz
  rw [conjVAux, conjSAux, conjUAux, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ hu (by field_simp [hq, hqz]; ring)
    (by field_simp [hq, hqz]; ring) (by field_simp [hq, hqz]; linear_combination (-q - 1) * hz)
    (by field_simp [hq]; ring)

lemma conjSAux_mul_conjVAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjSAux q z hq hz * conjVAux q z hq hcyc hz = conjUAux q z hcyc hz := by
  have hinvSV : (conjSAux q z hq hz * conjVAux q z hq hcyc hz)⁻¹ =
      conjSAux q z hq hz * conjVAux q z hq hcyc hz :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, conjSAux_mul_conjVAux_sq])
  have hS : (conjSAux q z hq hz)⁻¹ = conjSAux q z hq hz :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, conjSAux_sq])
  have hV : (conjVAux q z hq hcyc hz)⁻¹ = conjVAux q z hq hcyc hz :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, conjVAux_sq])
  rw [← hinvSV, mul_inv_rev, hV, hS, conjVAux_mul_conjSAux]

lemma mgoTAux_mul_conjVAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    mgoTAux q hq * conjVAux q z hq hcyc hz = conjKAux q z hq hcyc hz := by
  have hqz : q - z ≠ 0 := cyc_sub_ne_zero hcyc hz
  rw [mgoTAux, conjVAux, conjKAux, mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by field_simp [hq, hqz]; ring)
    (by ring) (by ring)

lemma conj_conjNAux_conjUAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    MulAut.conj (conjNAux q z hqz hz) (conjUAux q z hcyc hz) = mgoUAux q hcyc := by
  rw [← conjSAux_mul_conjVAux hq hcyc hz, map_mul, conj_conjNAux_conjSAux,
    conj_conjNAux_conjVAux, mgoSAux_mul_mgoVAux]

lemma conj_conjNAux_conjKAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    MulAut.conj (conjNAux q z hqz hz) (conjKAux q z hq hcyc hz) = mgoKAux q hcyc := by
  rw [← mgoTAux_mul_conjVAux hq hcyc hz, map_mul, conj_conjNAux_mgoTAux,
    conj_conjNAux_conjVAux, mgoTAux_mul_mgoVAux]

lemma conjUAux_sq {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : conjUAux q z hcyc hz ^ 2 = 1 := by
  rw [← conjSAux_mul_conjVAux hq hcyc hz, conjSAux_mul_conjVAux_sq]

lemma conjKAux_sq {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) : conjKAux q z hq hcyc hz ^ 2 = 1 := by
  rw [← mgoTAux_mul_conjVAux hq hcyc hz, mgoTAux_mul_conjVAux_sq]

lemma conjKAux_mul_conjUAux {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjKAux q z hq hcyc hz * conjUAux q z hcyc hz = conjLAux q z hz := by
  rw [← mgoTAux_mul_conjVAux hq hcyc hz, ← conjVAux_mul_conjSAux hq hcyc hz, mul_assoc,
    ← mul_assoc (conjVAux q z hq hcyc hz), ← sq, conjVAux_sq, one_mul, mgoTAux_mul_conjSAux]

lemma conjUAux_c_factored {q z : F} (hz : z ^ 2 - z + 1 = 0) :
    q ^ 2 * z ^ 2 + q = q * (z - 1) * (q - z) := by
  linear_combination (q ^ 2 + q) * hz

lemma conjKAux_eq_cleared {q z : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjKAux q z hq hcyc hz =
      mkFinTwo (q - z) (1 + z) ((q - z) * (1 - q)) (-q + z) (by
        have hqz : q - z ≠ 0 := cyc_sub_ne_zero hcyc hz
        rw [show (q - z) * (-q + z) - (1 + z) * ((q - z) * (1 - q)) = (q - z) * (z * q - 1) by ring]
        exact (mul_ne_zero hqz (cyc_mul_sub_one_ne_zero hcyc hz)).isUnit) := by
  have hqz : q - z ≠ 0 := cyc_sub_ne_zero hcyc hz
  rw [conjKAux]
  exact mkFinTwo_eq_of_scale _ _ hqz (by ring) (by field_simp [hq, hqz]; ring) (by ring) (by ring)

end ParametricField

section ParametricMobius

variable {F : Type*} [Field F] [DecidableEq F]

lemma mgoTAux_smul_coe {q : F} (hq : q ≠ 0) (x : F) :
    mgoTAux q hq • (x : OnePoint F) = ((1 + q * x : F) : OnePoint F) := by
  rw [mgoTAux, mkFinTwo_smul_coe]; simp [add_comm]

lemma mgoTAux_smul_infty {q : F} (hq : q ≠ 0) : mgoTAux q hq • (∞ : OnePoint F) = ∞ := by
  rw [mgoTAux, mkFinTwo_smul_infty]; simp

lemma mgoSAux_smul_coe {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) :
    mgoSAux q hq • (x : OnePoint F) = ((-1 / (q * x) : F) : OnePoint F) := by
  rw [mgoSAux, mkFinTwo_smul_coe]; simp [mul_ne_zero hq hx]

lemma mgoSAux_smul_zero {q : F} (hq : q ≠ 0) :
    mgoSAux q hq • ((0 : F) : OnePoint F) = ∞ := by
  rw [mgoSAux, mkFinTwo_smul_coe]; simp

lemma mgoSAux_smul_infty {q : F} (hq : q ≠ 0) :
    mgoSAux q hq • (∞ : OnePoint F) = ((0 : F) : OnePoint F) := by
  rw [mgoSAux, mkFinTwo_smul_infty]; simp [hq]

lemma mgoLAux_smul_coe {x : F} (hx : x ≠ 0) :
    (mgoLAux : PGL(2, F)) • (x : OnePoint F) = ((1 - 1 / x : F) : OnePoint F) := by
  rw [mgoLAux, mkFinTwo_smul_coe]
  simp only [one_mul, add_zero, hx, ↓reduceIte, OnePoint.coe_eq_coe]; field_simp; ring

lemma mgoLAux_smul_zero : (mgoLAux : PGL(2, F)) • ((0 : F) : OnePoint F) = ∞ := by
  rw [mgoLAux, mkFinTwo_smul_coe]; simp

lemma mgoLAux_smul_infty : (mgoLAux : PGL(2, F)) • (∞ : OnePoint F) = ((1 : F) : OnePoint F) := by
  rw [mgoLAux, mkFinTwo_smul_infty]; simp

lemma mgoUAux_smul_coe {q x : F} (hcyc : q ^ 2 - q + 1 ≠ 0) (hx : q * x + (1 - q) ≠ 0) :
    mgoUAux q hcyc • (x : OnePoint F) =
      ((((q - 1) * x + 1) / (q * x + (1 - q)) : F) : OnePoint F) := by
  rw [mgoUAux, mkFinTwo_smul_coe, ite_eq_right hx]

lemma mgoVAux_smul_coe {q x : F} (hq : q ≠ 0) (hcyc : q ^ 2 - q + 1 ≠ 0)
    (hx : (q - q ^ 2) * x - q ≠ 0) :
    mgoVAux q hq hcyc • (x : OnePoint F) =
      (((q * x + (1 - q)) / ((q - q ^ 2) * x - q) : F) : OnePoint F) := by
  have hx' : (q - q ^ 2) * x + -q ≠ 0 := by rwa [← sub_eq_add_neg]
  rw [mgoVAux, mkFinTwo_smul_coe, ite_eq_right hx']; congr 1; rw [← sub_eq_add_neg]

lemma mgoKAux_smul_coe {q x : F} (hcyc : q ^ 2 - q + 1 ≠ 0) (hx : (1 - q) * x - 1 ≠ 0) :
    mgoKAux q hcyc • (x : OnePoint F) = (((x - q) / ((1 - q) * x - 1) : F) : OnePoint F) := by
  have hx' : (1 - q) * x + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
  rw [mgoKAux, mkFinTwo_smul_coe, ite_eq_right hx']
  congr 1; rw [one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]

lemma conjNAux_smul_infty {q z : F} (hqz : q ≠ z) (hz : z ^ 2 - z + 1 = 0) :
    conjNAux q z hqz hz • (∞ : OnePoint F) = ∞ := by rw [conjNAux, mkFinTwo_smul_infty]; simp

lemma conjSAux_smul_coe {q z x : F} (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0)
    (hx : (-q + z) * x - 1 ≠ 0) :
    conjSAux q z hq hz • (x : OnePoint F) =
      (((x + q⁻¹) / ((-q + z) * x - 1) : F) : OnePoint F) := by
  have hx' : (-q + z) * x + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
  rw [conjSAux, mkFinTwo_smul_coe, ite_eq_right hx']; congr 1; rw [one_mul, ← sub_eq_add_neg]

lemma conjSAux_smul_infty {q z : F} (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0) (hqz : q ≠ z) :
    conjSAux q z hq hz • (∞ : OnePoint F) = ((1 / (-q + z) : F) : OnePoint F) := by
  have hc : -q + z ≠ 0 := fun h ↦ hqz (by linear_combination -h)
  rw [conjSAux, mkFinTwo_smul_infty, ite_eq_right hc]

lemma conjLAux_smul_coe {q z x : F} (hz : z ^ 2 - z + 1 = 0) (hx : (-q + z) * x - 1 ≠ 0) :
    conjLAux q z hz • (x : OnePoint F) = (((z * x) / ((-q + z) * x - 1) : F) : OnePoint F) := by
  have hx' : (-q + z) * x + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
  rw [conjLAux, mkFinTwo_smul_coe, ite_eq_right hx']; congr 1; rw [add_zero, ← sub_eq_add_neg]

lemma conjLAux_smul_infty {q z : F} (hz : z ^ 2 - z + 1 = 0) (hqz : q ≠ z) :
    conjLAux q z hz • (∞ : OnePoint F) = ((z / (-q + z) : F) : OnePoint F) := by
  have hc : -q + z ≠ 0 := fun h ↦ hqz (by linear_combination -h)
  rw [conjLAux, mkFinTwo_smul_infty, ite_eq_right hc]

end ParametricMobius

section RatFuncHelpers

lemma ratFunc_X_sq_sub_X_add_one_ne_zero (K : Type*) [Field K] :
    (RatFunc.X : RatFunc K) ^ 2 - RatFunc.X + 1 ≠ 0 := by
  have hmap : (RatFunc.X : RatFunc K) ^ 2 - RatFunc.X + 1 =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ 2 - Polynomial.X + 1) := by
    simp [RatFunc.algebraMap_X]
  rw [hmap, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  intro h0
  have h1 : (1 : K) = 0 := by simpa using congrArg (Polynomial.eval (0 : K)) h0
  exact one_ne_zero h1

lemma ratFunc_C_sixthRootOmega_sq_sub_add_one :
    (RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) ^ 2 -
      RatFunc.C Complex.sixthRootOmega + 1 = 0 := by
  rw [← map_pow, ← map_sub, ← map_one RatFunc.C, ← map_add,
    Complex.sixthRootOmega_sq_sub_add_one, map_zero]

lemma ratFunc_C_sixthRootOmega_inv_sq_sub_add_one :
    (RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) ^ 2 -
      RatFunc.C Complex.sixthRootOmega⁻¹ + 1 = 0 := by
  rw [← map_pow, ← map_sub, ← map_one RatFunc.C, ← map_add,
    Complex.sixthRootOmega_inv_sq_sub_add_one, map_zero]

lemma ratFunc_X_ne_C (K : Type*) [Field K] (c : K) :
    (RatFunc.X : RatFunc K) ≠ RatFunc.C c := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, Ne, (RatFunc.algebraMap_injective K).eq_iff]
  intro h
  have h1 : (1 : K) = 0 := by
    simpa using congrArg (Polynomial.eval (c + 1)) (sub_eq_zero.mpr h)
  exact one_ne_zero h1

end RatFuncHelpers

end ModularGroup.QuantAux

end Papers.arxiv_2509_06036
