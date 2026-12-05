module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yelda Gülfırat, Mehmet Ünver, "New
   generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators",
   arXiv:2510.15605 (v1), https://arxiv.org/abs/2510.15605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.TriangularNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_15605.Archimedean
public import Papers.arxiv_2510_15605.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Gaussian Generators and Algebraic Operations on CC$q$-ROFVs

This module formalizes the Gaussian additive generators (Ünver 2025), their $q$-rung extensions,
and the repaired algebraic operations on circular complex $q$-rung orthopair fuzzy values
(Definition 9, Remark 2, and Proposition 1) from Section 3 of Gülfırat and Ünver
(arXiv:2510.15605v1):
- Base Gaussian generator `gaussianGen`, inverse `gaussianGenInv`, Gaussian t-norm
  `gaussianTNorm`, and dual t-conorm `gaussianSNorm`,
- $q$-rung Gaussian generators `qGaussianGen` and `qGaussianDualGen`, their exact pseudo-inverses,
  and the orthopair duality inequalities,
- Scalar Gaussian coordinate operations (`qGaussConorm`, `qGaussNorm`, `qGaussConormSmul`,
  `qGaussNormSmul`) and their closed-form `erf`/`erfInv` formulas,
- Repaired CC$q$-ROFV operations (`ccAdd`, `ccMul`, `ccSmul`, `ccPow`), identity elements
  (`ccZero`, `ccOne`), algebraic laws for `Finset.fold`, Remark 2 generator forms, and
  Proposition 1 closure.

All theorems are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2510_15605

open unitInterval ENNReal
open TauCeti.Real (erf)

/-! ### Base Gaussian Generator (`q = 1`), `gaussianTNorm`, and `gaussianSNorm` -/

private lemma erf_one_pos : 0 < erf 1 := TauCeti.Real.erf_pos zero_lt_one

private lemma erf_div_erf_one_mem_Icc (x : I) : erf (x : ℝ) / erf 1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (TauCeti.Real.erf_nonneg x.2.1) erf_one_pos.le,
    (div_le_one erf_one_pos).mpr (TauCeti.Real.strictMono_erf.monotone x.2.2)⟩

private lemma erf_one_mul_mem_Ioo (y : I) : erf 1 * (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [mul_nonneg erf_one_pos.le y.2.1],
    lt_of_le_of_lt (mul_le_of_le_one_right erf_one_pos.le y.2.2) (TauCeti.Real.erf_lt_one 1)⟩

private lemma erfInv_erf_one_mul_mem_Icc (y : I) :
    Real.erfInv (erf 1 * (y : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := erf_one_mul_mem_Ioo y
  exact ⟨(Real.le_erfInv_iff hm).mpr
      (by rw [TauCeti.Real.erf_zero]; exact mul_nonneg erf_one_pos.le y.2.1),
    (Real.erfInv_le_iff hm).mpr (mul_le_of_le_one_right erf_one_pos.le y.2.2)⟩

private lemma erfInv_erf_one_exp_mem_Icc (y : ℝ≥0∞) :
    Real.erfInv (erf 1 * Real.exp (-y.toReal)) ∈ Set.Icc (0 : ℝ) 1 :=
  erfInv_erf_one_mul_mem_Icc ⟨Real.exp (-y.toReal), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

private noncomputable def erfUnitOrderIso : I ≃o I where
  toFun x := ⟨erf (x : ℝ) / erf 1, erf_div_erf_one_mem_Icc x⟩
  invFun y := ⟨Real.erfInv (erf 1 * (y : ℝ)), erfInv_erf_one_mul_mem_Icc y⟩
  left_inv x := Subtype.ext <| by
    change Real.erfInv (erf 1 * (erf (x : ℝ) / erf 1)) = (x : ℝ)
    rw [mul_div_cancel₀ _ erf_one_pos.ne', Real.erfInv_erf]
  right_inv y := Subtype.ext <| by
    change erf (Real.erfInv (erf 1 * (y : ℝ))) / erf 1 = (y : ℝ)
    rw [Real.erf_erfInv (erf_one_mul_mem_Ioo y), mul_div_cancel_left₀ _ erf_one_pos.ne']
  map_rel_iff' {x y} := by
    change erf (x : ℝ) / erf 1 ≤ erf (y : ℝ) / erf 1 ↔ (x : ℝ) ≤ (y : ℝ)
    rw [div_le_div_iff_of_pos_right erf_one_pos, TauCeti.Real.strictMono_erf.le_iff_le]

private lemma erfUnitOrderIso_eq_zero_iff (x : I) : erfUnitOrderIso x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have herf : erf (x : ℝ) = erf 0 := by
      rw [TauCeti.Real.erf_zero]
      exact (div_eq_zero_iff.mp (congrArg Subtype.val h)).resolve_right erf_one_pos.ne'
    exact Subtype.ext (TauCeti.Real.strictMono_erf.injective herf)
  · rintro rfl
    exact Subtype.ext (by change erf 0 / erf 1 = 0; rw [TauCeti.Real.erf_zero, zero_div])

/-- Base Gaussian additive generator (Ünver 2025): `g(x) = -log(erf x / erf 1)` for `x ∈ (0, 1]`
and `g(0) = ∞`. -/
noncomputable def gaussianGen (x : I) : ℝ≥0∞ :=
  if x = 0 then ⊤ else ENNReal.ofReal (-Real.log (erf (x : ℝ) / erf 1))

/-- Exact inverse of the base Gaussian additive generator:
`g⁻¹(y) = erf⁻¹(erf(1) · exp(-y))` for `y < ∞` and `g⁻¹(∞) = 0`. -/
noncomputable def gaussianGenInv (y : ℝ≥0∞) : I :=
  if y = ⊤ then 0 else ⟨Real.erfInv (erf 1 * Real.exp (-y.toReal)), erfInv_erf_one_exp_mem_Icc y⟩

private lemma gaussianGen_eq_negLogUnit (x : I) :
    gaussianGen x = ProbabilityTheory.negLogUnit (erfUnitOrderIso x) := by
  rw [gaussianGen, ProbabilityTheory.negLogUnit_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ((erfUnitOrderIso_eq_zero_iff x).mpr h1)).elim
  · exact (h1 ((erfUnitOrderIso_eq_zero_iff x).mp h2)).elim
  · rfl

private lemma gaussianGenInv_eq_expNegUnit (y : ℝ≥0∞) :
    gaussianGenInv y = erfUnitOrderIso.symm (ProbabilityTheory.expNegUnit y) := by
  rw [gaussianGenInv, ProbabilityTheory.expNegUnit_def]
  split_ifs with hy
  · exact Subtype.ext (by change (0 : ℝ) = Real.erfInv (erf 1 * 0); rw [mul_zero, Real.erfInv_zero])
  · rfl

theorem gaussianGen_of_ne_zero {x : I} (hx : x ≠ 0) :
    gaussianGen x = ENNReal.ofReal (-Real.log (erf (x : ℝ) / erf 1)) := by
  rw [gaussianGen]; exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim

@[simp] theorem gaussianGen_zero : gaussianGen 0 = ⊤ := by
  rw [gaussianGen_eq_negLogUnit, (erfUnitOrderIso_eq_zero_iff 0).mpr rfl,
    ProbabilityTheory.negLogUnit_zero]
@[simp] theorem gaussianGen_one : gaussianGen 1 = 0 := by
  rw [gaussianGen_eq_negLogUnit, show erfUnitOrderIso 1 = 1 from erfUnitOrderIso.map_top,
    ProbabilityTheory.negLogUnit_one]
@[simp] theorem gaussianGenInv_top : gaussianGenInv ⊤ = 0 := by
  rw [gaussianGenInv]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
@[simp] theorem gaussianGenInv_zero : gaussianGenInv 0 = 1 := by
  rw [gaussianGenInv_eq_expNegUnit, ProbabilityTheory.expNegUnit_zero]
  exact erfUnitOrderIso.symm.map_top

theorem coe_gaussianGenInv_of_ne_top {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    (gaussianGenInv y : ℝ) = Real.erfInv (erf 1 * Real.exp (-y.toReal)) := by
  rw [gaussianGenInv]; split_ifs with h
  · exact (hy h).elim
  · rfl

theorem gaussianGen_ne_top_iff {x : I} : gaussianGen x ≠ ⊤ ↔ x ≠ 0 := by
  rw [gaussianGen_eq_negLogUnit, ProbabilityTheory.negLogUnit_ne_top_iff]
  exact not_congr (erfUnitOrderIso_eq_zero_iff x)

/-- The base Gaussian generator `gaussianGen` is a continuous additive t-norm generator. -/
theorem isTNormGenerator_gaussianGen : IsTNormGenerator gaussianGen := by
  rw [show gaussianGen = ProbabilityTheory.negLogUnit ∘ erfUnitOrderIso from
    funext gaussianGen_eq_negLogUnit]
  exact (isTNormGenerator_iff.mpr ⟨ProbabilityTheory.continuous_negLogUnit,
    ProbabilityTheory.strictAnti_negLogUnit, ProbabilityTheory.negLogUnit_one⟩).comp_orderIso
    erfUnitOrderIso

@[simp] theorem gaussianGen_gaussianGenInv (y : ℝ≥0∞) : gaussianGen (gaussianGenInv y) = y := by
  rw [gaussianGen_eq_negLogUnit, gaussianGenInv_eq_expNegUnit, erfUnitOrderIso.apply_symm_apply,
    ProbabilityTheory.negLogUnit_expNegUnit]
@[simp] theorem gaussianGenInv_gaussianGen (x : I) : gaussianGenInv (gaussianGen x) = x := by
  rw [gaussianGen_eq_negLogUnit, gaussianGenInv_eq_expNegUnit,
    ProbabilityTheory.expNegUnit_negLogUnit, erfUnitOrderIso.symm_apply_apply]

theorem strictAnti_gaussianGenInv : StrictAnti gaussianGenInv := fun _ _ hy ↦ by
  rw [gaussianGenInv_eq_expNegUnit, gaussianGenInv_eq_expNegUnit]
  exact erfUnitOrderIso.symm.strictMono (ProbabilityTheory.strictAnti_expNegUnit hy)

/-- The pseudo-inverse of `gaussianGen` coincides everywhere with `gaussianGenInv`. -/
theorem tnormPseudoInv_gaussianGen (y : ℝ≥0∞) :
    tnormPseudoInv gaussianGen y = gaussianGenInv y := by
  conv_lhs => rw [← gaussianGen_gaussianGenInv y]
  exact tnormPseudoInv_apply_self isTNormGenerator_gaussianGen _

private lemma coe_gaussianGenInv_add (u v : I) :
    (gaussianGenInv (gaussianGen u + gaussianGen v) : ℝ) =
      Real.erfInv (erf (u : ℝ) * erf (v : ℝ) / erf 1) := by
  by_cases hu : u = 0
  · subst hu; rw [gaussianGen_zero, top_add, gaussianGenInv_top, Set.Icc.coe_zero,
      TauCeti.Real.erf_zero, zero_mul, zero_div, Real.erfInv_zero]
  · by_cases hv : v = 0
    · subst hv; rw [gaussianGen_zero, add_top, gaussianGenInv_top, Set.Icc.coe_zero,
        TauCeti.Real.erf_zero, mul_zero, zero_div, Real.erfInv_zero]
    · have hu_d : 0 < erf (u : ℝ) / erf 1 := div_pos (TauCeti.Real.erf_pos
        (lt_of_le_of_ne u.2.1 (fun h ↦ hu (Subtype.ext h.symm)))) erf_one_pos
      have hv_d : 0 < erf (v : ℝ) / erf 1 := div_pos (TauCeti.Real.erf_pos
        (lt_of_le_of_ne v.2.1 (fun h ↦ hv (Subtype.ext h.symm)))) erf_one_pos
      have hlu : 0 ≤ -Real.log (erf (u : ℝ) / erf 1) :=
        neg_nonneg.mpr (Real.log_nonpos hu_d.le (erf_div_erf_one_mem_Icc u).2)
      have hlv : 0 ≤ -Real.log (erf (v : ℝ) / erf 1) :=
        neg_nonneg.mpr (Real.log_nonpos hv_d.le (erf_div_erf_one_mem_Icc v).2)
      rw [gaussianGen_of_ne_zero hu, gaussianGen_of_ne_zero hv, ← ENNReal.ofReal_add hlu hlv,
        coe_gaussianGenInv_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (add_nonneg hlu hlv)]
      congr 1
      rw [neg_add, neg_neg, neg_neg, Real.exp_add, Real.exp_log hu_d, Real.exp_log hv_d]
      field_simp [erf_one_pos.ne']

private lemma coe_gaussianGenInv_mul {l : ℝ} (hl : 0 ≤ l) (u : I) :
    (gaussianGenInv (ENNReal.ofReal l * gaussianGen u) : ℝ) =
      Real.erfInv ((erf (u : ℝ)) ^ l / (erf 1) ^ (l - 1)) := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · rw [ENNReal.ofReal_zero, zero_mul, gaussianGenInv_zero, Set.Icc.coe_one, Real.rpow_zero,
      zero_sub, Real.rpow_neg_one, div_inv_eq_mul, one_mul, Real.erfInv_erf]
  · by_cases hu : u = 0
    · subst hu; rw [gaussianGen_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl_pos).ne',
        gaussianGenInv_top, Set.Icc.coe_zero, TauCeti.Real.erf_zero,
        Real.zero_rpow hl_pos.ne', zero_div, Real.erfInv_zero]
    · have hu_pos : 0 < erf (u : ℝ) :=
        TauCeti.Real.erf_pos (lt_of_le_of_ne u.2.1 (fun h ↦ hu (Subtype.ext h.symm)))
      have hu_d : 0 < erf (u : ℝ) / erf 1 := div_pos hu_pos erf_one_pos
      have hlu : 0 ≤ -Real.log (erf (u : ℝ) / erf 1) :=
        neg_nonneg.mpr (Real.log_nonpos hu_d.le (erf_div_erf_one_mem_Icc u).2)
      rw [gaussianGen_of_ne_zero hu, ← ENNReal.ofReal_mul hl_pos.le,
        coe_gaussianGenInv_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hl_pos.le hlu)]
      congr 1
      have hpow : Real.exp (-(l * -Real.log (erf (u : ℝ) / erf 1))) =
          (erf (u : ℝ) / erf 1) ^ l := by
        rw [Real.rpow_def_of_pos hu_d]; congr 1; ring
      rw [hpow, Real.div_rpow hu_pos.le erf_one_pos.le, Real.rpow_sub erf_one_pos, Real.rpow_one]
      have h1 : (erf 1) ^ l ≠ 0 := (Real.rpow_pos_of_pos erf_one_pos l).ne'
      field_simp [erf_one_pos.ne', h1]

/-- The Gaussian t-norm (Ünver 2025): `T_G(x, y) = g⁻¹(g(x) + g(y))`. -/
noncomputable def gaussianTNorm : TNorm where
  toFun x y := gaussianGenInv (gaussianGen x + gaussianGen y)
  assoc' x y z := by simp only [gaussianGen_gaussianGenInv, add_assoc]
  comm' x y := by simp only [add_comm]
  mono' x₁ x₂ y₁ y₂ hx hy := by
    have hanti := (isTNormGenerator_iff.mp isTNormGenerator_gaussianGen).2.1.antitone
    exact strictAnti_gaussianGenInv.antitone (add_le_add (hanti hx) (hanti hy))
  one_left' x := by simp only [gaussianGen_one, zero_add, gaussianGenInv_gaussianGen]

theorem gaussianTNorm_apply (x y : I) :
    gaussianTNorm x y = gaussianGenInv (gaussianGen x + gaussianGen y) := by rfl

/-- The dual Gaussian t-conorm `S_G = T_G.toSNorm`. -/
noncomputable def gaussianSNorm : SNorm := gaussianTNorm.toSNorm

theorem gaussianSNorm_def : gaussianSNorm = gaussianTNorm.toSNorm := by rfl

/-- Closed-form formula for the base Gaussian t-norm:
`T_G(x, y) = erf⁻¹(erf(x) · erf(y) / erf(1))`. -/
theorem coe_gaussianTNorm (x y : I) :
    (gaussianTNorm x y : ℝ) = Real.erfInv (erf (x : ℝ) * erf (y : ℝ) / erf 1) := by
  rw [gaussianTNorm_apply, coe_gaussianGenInv_add]

/-- Closed-form formula for the dual Gaussian t-conorm:
`S_G(x, y) = 1 - erf⁻¹(erf(1 - x) · erf(1 - y) / erf(1))`. -/
theorem coe_gaussianSNorm (x y : I) :
    (gaussianSNorm x y : ℝ) =
      1 - Real.erfInv (erf (1 - (x : ℝ)) * erf (1 - (y : ℝ)) / erf 1) := by
  rw [gaussianSNorm_def, TNorm.toSNorm_apply, coe_symm_eq, coe_gaussianTNorm, coe_symm_eq,
    coe_symm_eq]

theorem continuous_gaussianTNorm : Continuous (Function.uncurry (⇑gaussianTNorm)) :=
  ((theorem1_continuous_archimedean_iff_exists_generator gaussianTNorm).mpr
    ⟨gaussianGen, isTNormGenerator_gaussianGen,
      fun x y ↦ by rw [gaussianTNorm_apply, tnormPseudoInv_gaussianGen]⟩).1

theorem isArchimedeanTNorm_gaussianTNorm : IsArchimedeanTNorm gaussianTNorm :=
  ((theorem1_continuous_archimedean_iff_exists_generator gaussianTNorm).mpr
    ⟨gaussianGen, isTNormGenerator_gaussianGen,
      fun x y ↦ by rw [gaussianTNorm_apply, tnormPseudoInv_gaussianGen]⟩).2

/-! ### $q$-Rung Gaussian Generators and Orthopair Duality -/

private lemma rpow_mem_Icc {q : ℝ} (hq : 0 < q) (x : I) : (x : ℝ) ^ q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg x.2.1 q, Real.rpow_le_one x.2.1 x.2.2 hq.le⟩

/-- Power map `x ↦ x^q` on the unit interval `[0, 1]` for `q > 0`. -/
noncomputable def powUnit {q : ℝ} (hq : 0 < q) (x : I) : I := ⟨(x : ℝ) ^ q, rpow_mem_Icc hq x⟩

@[simp] theorem coe_powUnit {q : ℝ} (hq : 0 < q) (x : I) :
    (powUnit hq x : ℝ) = (x : ℝ) ^ q := by rfl
@[simp] theorem powUnit_zero {q : ℝ} (hq : 0 < q) : powUnit hq 0 = 0 :=
  Subtype.ext (by rw [coe_powUnit, Set.Icc.coe_zero, Real.zero_rpow hq.ne'])
@[simp] theorem powUnit_one {q : ℝ} (hq : 0 < q) : powUnit hq 1 = 1 :=
  Subtype.ext (by rw [coe_powUnit, Set.Icc.coe_one, Real.one_rpow])

private noncomputable def powUnitOrderIso {q : ℝ} (hq : 0 < q) : I ≃o I where
  toFun := powUnit hq
  invFun := powUnit (one_div_pos.mpr hq)
  left_inv x := Subtype.ext <| by
    rw [coe_powUnit, coe_powUnit, ← Real.rpow_mul x.2.1, mul_one_div_cancel hq.ne', Real.rpow_one]
  right_inv x := Subtype.ext <| by
    rw [coe_powUnit, coe_powUnit, ← Real.rpow_mul x.2.1, one_div_mul_cancel hq.ne', Real.rpow_one]
  map_rel_iff' {x y} := Real.rpow_le_rpow_iff x.2.1 y.2.1 hq

/-- The $q$-rung Gaussian t-norm additive generator `g_q(x) = g(x^q)`. -/
noncomputable def qGaussianGen (q : ℝ) (hq : 0 < q) (x : I) : ℝ≥0∞ := gaussianGen (powUnit hq x)

/-- The $q$-rung Gaussian dual t-conorm additive generator `h_q(x) = g(1 - x^q)`. -/
noncomputable def qGaussianDualGen (q : ℝ) (hq : 0 < q) (x : I) : ℝ≥0∞ :=
  gaussianGen (σ (powUnit hq x))

theorem qGaussianGen_def (q : ℝ) (hq : 0 < q) (x : I) :
    qGaussianGen q hq x = gaussianGen (powUnit hq x) := by rfl
theorem qGaussianDualGen_def (q : ℝ) (hq : 0 < q) (x : I) :
    qGaussianDualGen q hq x = gaussianGen (σ (powUnit hq x)) := by rfl

section QRungLemmas

variable {q : ℝ} (hq : 0 < q)

@[simp] theorem qGaussianGen_zero : qGaussianGen q hq 0 = ⊤ := by
  rw [qGaussianGen_def, powUnit_zero, gaussianGen_zero]
@[simp] theorem qGaussianGen_one : qGaussianGen q hq 1 = 0 := by
  rw [qGaussianGen_def, powUnit_one, gaussianGen_one]
@[simp] theorem qGaussianDualGen_zero : qGaussianDualGen q hq 0 = 0 := by
  rw [qGaussianDualGen_def, powUnit_zero, symm_zero, gaussianGen_one]
@[simp] theorem qGaussianDualGen_one : qGaussianDualGen q hq 1 = ⊤ := by
  rw [qGaussianDualGen_def, powUnit_one, symm_one, gaussianGen_zero]

theorem isTNormGenerator_qGaussianGen : IsTNormGenerator (qGaussianGen q hq) := by
  rw [show qGaussianGen q hq = gaussianGen ∘ powUnitOrderIso hq from funext fun _ ↦ rfl]
  exact isTNormGenerator_gaussianGen.comp_orderIso (powUnitOrderIso hq)

theorem isTConormGenerator_qGaussianDualGen : IsTConormGenerator (qGaussianDualGen q hq) := by
  have hdual := isTConormGenerator_iff.mp isTNormGenerator_gaussianGen.dual
  exact isTConormGenerator_iff.mpr
    ⟨hdual.1.comp (powUnitOrderIso hq).toHomeomorph.continuous,
      hdual.2.1.comp (powUnitOrderIso hq).strictMono, qGaussianDualGen_zero hq⟩

theorem tnormPseudoInv_qGaussianGen (y : ℝ≥0∞) :
    tnormPseudoInv (qGaussianGen q hq) y = powUnit (one_div_pos.mpr hq) (gaussianGenInv y) := by
  rw [show qGaussianGen q hq = gaussianGen ∘ powUnitOrderIso hq from funext fun _ ↦ rfl,
    tnormPseudoInv_comp_orderIso isTNormGenerator_gaussianGen, tnormPseudoInv_gaussianGen]; rfl

theorem tconormPseudoInv_qGaussianDualGen (y : ℝ≥0∞) :
    tconormPseudoInv (qGaussianDualGen q hq) y =
      powUnit (one_div_pos.mpr hq) (σ (gaussianGenInv y)) := by
  have hgen : qGaussianDualGen q hq (powUnit (one_div_pos.mpr hq) (σ (gaussianGenInv y))) = y := by
    rw [qGaussianDualGen_def]
    change gaussianGen (σ ((powUnitOrderIso hq) ((powUnitOrderIso hq).symm
      (σ (gaussianGenInv y))))) = y
    rw [(powUnitOrderIso hq).apply_symm_apply, symm_symm, gaussianGen_gaussianGenInv]
  conv_lhs => rw [← hgen]
  exact tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq) _

theorem coe_tnormPseudoInv_qGaussianGen (y : ℝ≥0∞) :
    (tnormPseudoInv (qGaussianGen q hq) y : ℝ) = (gaussianGenInv y : ℝ) ^ (1 / q) := by
  rw [tnormPseudoInv_qGaussianGen, coe_powUnit]
theorem coe_tconormPseudoInv_qGaussianDualGen (y : ℝ≥0∞) :
    (tconormPseudoInv (qGaussianDualGen q hq) y : ℝ) =
      (1 - (gaussianGenInv y : ℝ)) ^ (1 / q) := by
  rw [tconormPseudoInv_qGaussianDualGen, coe_powUnit, coe_symm_eq]
@[simp] theorem qGaussianGen_tnormPseudoInv (y : ℝ≥0∞) :
    qGaussianGen q hq (tnormPseudoInv (qGaussianGen q hq) y) = y := by
  rw [apply_tnormPseudoInv (isTNormGenerator_qGaussianGen hq), qGaussianGen_zero, min_top_right]
@[simp] theorem qGaussianDualGen_tconormPseudoInv (y : ℝ≥0∞) :
    qGaussianDualGen q hq (tconormPseudoInv (qGaussianDualGen q hq) y) = y := by
  rw [apply_tconormPseudoInv (isTConormGenerator_qGaussianDualGen hq), qGaussianDualGen_one,
    min_top_right]

/-- Orthopair duality: `(a : ℝ)^q + (b : ℝ)^q ≤ 1` implies `h_q(a) ≤ g_q(b)`. -/
theorem qGaussianDualGen_le_qGaussianGen {a b : I} (hab : (a : ℝ) ^ q + (b : ℝ) ^ q ≤ 1) :
    qGaussianDualGen q hq a ≤ qGaussianGen q hq b := by
  rw [qGaussianDualGen_def, qGaussianGen_def]
  refine (isTNormGenerator_iff.mp isTNormGenerator_gaussianGen).2.1.antitone ?_
  change (b : ℝ) ^ q ≤ 1 - (a : ℝ) ^ q; linarith

/-- Converse orthopair duality: `y₁ ≤ y₂` in `[0, ∞]` implies
`(h_q^{(-1)}(y₁))^q + (g_q^{(-1)}(y₂))^q ≤ 1`. -/
theorem rung_le_one_of_le {y₁ y₂ : ℝ≥0∞} (hy : y₁ ≤ y₂) :
    (tconormPseudoInv (qGaussianDualGen q hq) y₁ : ℝ) ^ q +
      (tnormPseudoInv (qGaussianGen q hq) y₂ : ℝ) ^ q ≤ 1 := by
  rw [coe_tconormPseudoInv_qGaussianDualGen, coe_tnormPseudoInv_qGaussianGen]
  have h1 : 0 ≤ 1 - (gaussianGenInv y₁ : ℝ) := sub_nonneg.mpr (gaussianGenInv y₁).2.2
  rw [← Real.rpow_mul h1, one_div_mul_cancel hq.ne', Real.rpow_one,
    ← Real.rpow_mul (gaussianGenInv y₂).2.1, one_div_mul_cancel hq.ne', Real.rpow_one]
  linarith [show (gaussianGenInv y₂ : ℝ) ≤ (gaussianGenInv y₁ : ℝ) from
    strictAnti_gaussianGenInv.antitone hy]

end QRungLemmas

/-! ### Scalar Coordinate Gaussian Operations and Closed-Form `erf` Formulas -/

/-- $q$-rung Gaussian conorm coordinate operation `h_q^{(-1)}(h_q(a) + h_q(b))`. -/
noncomputable def qGaussConorm (q : ℝ) (hq : 0 < q) (a b : I) : I :=
  tconormPseudoInv (qGaussianDualGen q hq) (qGaussianDualGen q hq a + qGaussianDualGen q hq b)
/-- $q$-rung Gaussian norm coordinate operation `g_q^{(-1)}(g_q(a) + g_q(b))`. -/
noncomputable def qGaussNorm (q : ℝ) (hq : 0 < q) (a b : I) : I :=
  tnormPseudoInv (qGaussianGen q hq) (qGaussianGen q hq a + qGaussianGen q hq b)
/-- $q$-rung Gaussian conorm scalar action `h_q^{(-1)}(l · h_q(a))`. -/
noncomputable def qGaussConormSmul (q : ℝ) (hq : 0 < q) (l : ℝ) (a : I) : I :=
  tconormPseudoInv (qGaussianDualGen q hq) (ENNReal.ofReal l * qGaussianDualGen q hq a)
/-- $q$-rung Gaussian norm scalar action `g_q^{(-1)}(l · g_q(a))`. -/
noncomputable def qGaussNormSmul (q : ℝ) (hq : 0 < q) (l : ℝ) (a : I) : I :=
  tnormPseudoInv (qGaussianGen q hq) (ENNReal.ofReal l * qGaussianGen q hq a)

theorem qGaussConorm_def (q : ℝ) (hq : 0 < q) (a b : I) :
    qGaussConorm q hq a b = tconormPseudoInv (qGaussianDualGen q hq)
      (qGaussianDualGen q hq a + qGaussianDualGen q hq b) := by rfl
theorem qGaussNorm_def (q : ℝ) (hq : 0 < q) (a b : I) :
    qGaussNorm q hq a b =
      tnormPseudoInv (qGaussianGen q hq) (qGaussianGen q hq a + qGaussianGen q hq b) := by rfl
theorem qGaussConormSmul_def (q : ℝ) (hq : 0 < q) (l : ℝ) (a : I) :
    qGaussConormSmul q hq l a = tconormPseudoInv (qGaussianDualGen q hq)
      (ENNReal.ofReal l * qGaussianDualGen q hq a) := by rfl
theorem qGaussNormSmul_def (q : ℝ) (hq : 0 < q) (l : ℝ) (a : I) :
    qGaussNormSmul q hq l a =
      tnormPseudoInv (qGaussianGen q hq) (ENNReal.ofReal l * qGaussianGen q hq a) := by rfl

theorem coe_qGaussConorm {q : ℝ} (hq : 0 < q) (a b : I) : (qGaussConorm q hq a b : ℝ) =
    (1 - Real.erfInv (erf (1 - (a : ℝ) ^ q) * erf (1 - (b : ℝ) ^ q) / erf 1)) ^ (1 / q) := by
  rw [qGaussConorm_def, coe_tconormPseudoInv_qGaussianDualGen, qGaussianDualGen_def,
    qGaussianDualGen_def, coe_gaussianGenInv_add, coe_symm_eq, coe_symm_eq, coe_powUnit,
    coe_powUnit]
theorem coe_qGaussNorm {q : ℝ} (hq : 0 < q) (a b : I) : (qGaussNorm q hq a b : ℝ) =
    (Real.erfInv (erf ((a : ℝ) ^ q) * erf ((b : ℝ) ^ q) / erf 1)) ^ (1 / q) := by
  rw [qGaussNorm_def, coe_tnormPseudoInv_qGaussianGen, qGaussianGen_def, qGaussianGen_def,
    coe_gaussianGenInv_add, coe_powUnit, coe_powUnit]
theorem coe_qGaussConormSmul {q : ℝ} (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) (a : I) :
    (qGaussConormSmul q hq l a : ℝ) =
      (1 - Real.erfInv ((erf (1 - (a : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by
  rw [qGaussConormSmul_def, coe_tconormPseudoInv_qGaussianDualGen, qGaussianDualGen_def,
    coe_gaussianGenInv_mul hl, coe_symm_eq, coe_powUnit]
theorem coe_qGaussNormSmul {q : ℝ} (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) (a : I) :
    (qGaussNormSmul q hq l a : ℝ) =
      (Real.erfInv ((erf ((a : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by
  rw [qGaussNormSmul_def, coe_tnormPseudoInv_qGaussianGen, qGaussianGen_def,
    coe_gaussianGenInv_mul hl, coe_powUnit]

/-! ### Repaired Definition 9, Identity Elements, Algebraic Laws, Remark 2, and Proposition 1 -/

section CCQROFVOps

variable {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)

/-- Definition 9(i) (repaired, `Paperlatex.tex:395-427`): Gaussian summation `A₁ ⊕_q A₂` of two
CC`q`-ROFVs with respect to an Archimedean radius generator `Z`. -/
noncomputable def ccAdd (A₁ A₂ : CCQROFV q) : CCQROFV q where
  μRe := qGaussConorm q hq A₁.μRe A₂.μRe; μIm := qGaussConorm q hq A₁.μIm A₂.μIm
  νRe := qGaussNorm q hq A₁.νRe A₂.νRe; νIm := qGaussNorm q hq A₁.νIm A₂.νIm
  r := Z.op A₁.r A₂.r
  re_rung := rung_le_one_of_le hq (add_le_add (qGaussianDualGen_le_qGaussianGen hq A₁.re_rung)
    (qGaussianDualGen_le_qGaussianGen hq A₂.re_rung))
  im_rung := rung_le_one_of_le hq (add_le_add (qGaussianDualGen_le_qGaussianGen hq A₁.im_rung)
    (qGaussianDualGen_le_qGaussianGen hq A₂.im_rung))

/-- Definition 9(ii) (repaired, `Paperlatex.tex:428-457`): Gaussian multiplication `A₁ ⊗_q A₂` of
two CC`q`-ROFVs with respect to an Archimedean radius generator `Z`. -/
noncomputable def ccMul (A₁ A₂ : CCQROFV q) : CCQROFV q where
  μRe := qGaussNorm q hq A₁.μRe A₂.μRe; μIm := qGaussNorm q hq A₁.μIm A₂.μIm
  νRe := qGaussConorm q hq A₁.νRe A₂.νRe; νIm := qGaussConorm q hq A₁.νIm A₂.νIm
  r := Z.op A₁.r A₂.r
  re_rung := by
    rw [add_comm]; exact rung_le_one_of_le hq (add_le_add
      (qGaussianDualGen_le_qGaussianGen hq (by rw [add_comm]; exact A₁.re_rung))
      (qGaussianDualGen_le_qGaussianGen hq (by rw [add_comm]; exact A₂.re_rung)))
  im_rung := by
    rw [add_comm]; exact rung_le_one_of_le hq (add_le_add
      (qGaussianDualGen_le_qGaussianGen hq (by rw [add_comm]; exact A₁.im_rung))
      (qGaussianDualGen_le_qGaussianGen hq (by rw [add_comm]; exact A₂.im_rung)))

/-- Definition 9(iii) (repaired, `Paperlatex.tex:458-485`): Gaussian scalar multiplication `l ·_q A`
of a CC`q`-ROFV for `0 ≤ l` and an Archimedean radius generator `Z`. -/
noncomputable def ccSmul {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : CCQROFV q where
  μRe := qGaussConormSmul q hq l A.μRe; μIm := qGaussConormSmul q hq l A.μIm
  νRe := qGaussNormSmul q hq l A.νRe; νIm := qGaussNormSmul q hq l A.νIm
  r := Z.scale l A.r
  re_rung := rung_le_one_of_le hq (by
    rw [ENNReal.ofReal_eq_coe_nnreal hl]
    exact mul_le_mul_right (qGaussianDualGen_le_qGaussianGen hq A.re_rung) _)
  im_rung := rung_le_one_of_le hq (by
    rw [ENNReal.ofReal_eq_coe_nnreal hl]
    exact mul_le_mul_right (qGaussianDualGen_le_qGaussianGen hq A.im_rung) _)

/-- Definition 9(iv) (repaired, `Paperlatex.tex:486-507`): Gaussian power `A^{l_q}` of a
CC`q`-ROFV for `0 ≤ l` and an Archimedean radius generator `Z`. -/
noncomputable def ccPow {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : CCQROFV q where
  μRe := qGaussNormSmul q hq l A.μRe; μIm := qGaussNormSmul q hq l A.μIm
  νRe := qGaussConormSmul q hq l A.νRe; νIm := qGaussConormSmul q hq l A.νIm
  r := Z.scale l A.r
  re_rung := by
    rw [add_comm]; refine rung_le_one_of_le hq ?_; rw [ENNReal.ofReal_eq_coe_nnreal hl]
    exact mul_le_mul_right
      (qGaussianDualGen_le_qGaussianGen hq (by rw [add_comm]; exact A.re_rung)) _
  im_rung := by
    rw [add_comm]; refine rung_le_one_of_le hq ?_; rw [ENNReal.ofReal_eq_coe_nnreal hl]
    exact mul_le_mul_right
      (qGaussianDualGen_le_qGaussianGen hq (by rw [add_comm]; exact A.im_rung)) _

/-- Neutral element `⟨(0, 0), (1, 1), Z^{(-1)}(0)⟩` for Gaussian summation `ccAdd`. -/
noncomputable def ccZero : CCQROFV q where
  μRe := 0; μIm := 0; νRe := 1; νIm := 1; r := Z.id
  re_rung := by simp [Real.zero_rpow hq.ne']
  im_rung := by simp [Real.zero_rpow hq.ne']

/-- Neutral element `⟨(1, 1), (0, 0), Z^{(-1)}(0)⟩` for Gaussian multiplication `ccMul`. -/
noncomputable def ccOne : CCQROFV q where
  μRe := 1; μIm := 1; νRe := 0; νIm := 0; r := Z.id
  re_rung := by simp [Real.zero_rpow hq.ne']
  im_rung := by simp [Real.zero_rpow hq.ne']

/-! #### Coordinate Accessors -/

@[simp] theorem ccAdd_μRe (A₁ A₂ : CCQROFV q) :
    (ccAdd hq Z A₁ A₂).μRe = qGaussConorm q hq A₁.μRe A₂.μRe := by rfl
@[simp] theorem ccAdd_μIm (A₁ A₂ : CCQROFV q) :
    (ccAdd hq Z A₁ A₂).μIm = qGaussConorm q hq A₁.μIm A₂.μIm := by rfl
@[simp] theorem ccAdd_νRe (A₁ A₂ : CCQROFV q) :
    (ccAdd hq Z A₁ A₂).νRe = qGaussNorm q hq A₁.νRe A₂.νRe := by rfl
@[simp] theorem ccAdd_νIm (A₁ A₂ : CCQROFV q) :
    (ccAdd hq Z A₁ A₂).νIm = qGaussNorm q hq A₁.νIm A₂.νIm := by rfl
@[simp] theorem ccAdd_r (A₁ A₂ : CCQROFV q) : (ccAdd hq Z A₁ A₂).r = Z.op A₁.r A₂.r := by rfl
@[simp] theorem ccMul_μRe (A₁ A₂ : CCQROFV q) :
    (ccMul hq Z A₁ A₂).μRe = qGaussNorm q hq A₁.μRe A₂.μRe := by rfl
@[simp] theorem ccMul_μIm (A₁ A₂ : CCQROFV q) :
    (ccMul hq Z A₁ A₂).μIm = qGaussNorm q hq A₁.μIm A₂.μIm := by rfl
@[simp] theorem ccMul_νRe (A₁ A₂ : CCQROFV q) :
    (ccMul hq Z A₁ A₂).νRe = qGaussConorm q hq A₁.νRe A₂.νRe := by rfl
@[simp] theorem ccMul_νIm (A₁ A₂ : CCQROFV q) :
    (ccMul hq Z A₁ A₂).νIm = qGaussConorm q hq A₁.νIm A₂.νIm := by rfl
@[simp] theorem ccMul_r (A₁ A₂ : CCQROFV q) : (ccMul hq Z A₁ A₂).r = Z.op A₁.r A₂.r := by rfl
@[simp] theorem ccSmul_μRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccSmul hq Z hl A).μRe = qGaussConormSmul q hq l A.μRe := by rfl
@[simp] theorem ccSmul_μIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccSmul hq Z hl A).μIm = qGaussConormSmul q hq l A.μIm := by rfl
@[simp] theorem ccSmul_νRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccSmul hq Z hl A).νRe = qGaussNormSmul q hq l A.νRe := by rfl
@[simp] theorem ccSmul_νIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccSmul hq Z hl A).νIm = qGaussNormSmul q hq l A.νIm := by rfl
@[simp] theorem ccSmul_r {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccSmul hq Z hl A).r = Z.scale l A.r := by rfl
@[simp] theorem ccPow_μRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccPow hq Z hl A).μRe = qGaussNormSmul q hq l A.μRe := by rfl
@[simp] theorem ccPow_μIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccPow hq Z hl A).μIm = qGaussNormSmul q hq l A.μIm := by rfl
@[simp] theorem ccPow_νRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccPow hq Z hl A).νRe = qGaussConormSmul q hq l A.νRe := by rfl
@[simp] theorem ccPow_νIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccPow hq Z hl A).νIm = qGaussConormSmul q hq l A.νIm := by rfl
@[simp] theorem ccPow_r {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccPow hq Z hl A).r = Z.scale l A.r := by rfl
@[simp] theorem ccZero_μRe : (ccZero hq Z).μRe = 0 := by rfl
@[simp] theorem ccZero_μIm : (ccZero hq Z).μIm = 0 := by rfl
@[simp] theorem ccZero_νRe : (ccZero hq Z).νRe = 1 := by rfl
@[simp] theorem ccZero_νIm : (ccZero hq Z).νIm = 1 := by rfl
@[simp] theorem ccZero_r : (ccZero hq Z).r = Z.id := by rfl
@[simp] theorem ccOne_μRe : (ccOne hq Z).μRe = 1 := by rfl
@[simp] theorem ccOne_μIm : (ccOne hq Z).μIm = 1 := by rfl
@[simp] theorem ccOne_νRe : (ccOne hq Z).νRe = 0 := by rfl
@[simp] theorem ccOne_νIm : (ccOne hq Z).νIm = 0 := by rfl
@[simp] theorem ccOne_r : (ccOne hq Z).r = Z.id := by rfl

/-! #### Algebraic Laws for `ccAdd`, `ccMul`, `ccSmul`, and `ccPow` -/

theorem ccAdd_comm (A₁ A₂ : CCQROFV q) : ccAdd hq Z A₁ A₂ = ccAdd hq Z A₂ A₁ := by
  ext <;> simp only [ccAdd_μRe, ccAdd_μIm, ccAdd_νRe, ccAdd_νIm, ccAdd_r, qGaussConorm_def,
    qGaussNorm_def, add_comm, Z.op_comm]
theorem ccAdd_assoc (A₁ A₂ A₃ : CCQROFV q) :
    ccAdd hq Z (ccAdd hq Z A₁ A₂) A₃ = ccAdd hq Z A₁ (ccAdd hq Z A₂ A₃) := by
  ext <;> simp only [ccAdd_μRe, ccAdd_μIm, ccAdd_νRe, ccAdd_νIm, ccAdd_r, qGaussConorm_def,
    qGaussNorm_def, qGaussianDualGen_tconormPseudoInv, qGaussianGen_tnormPseudoInv, add_assoc,
    Z.op_assoc]
instance instCommutativeCcAdd : Std.Commutative (ccAdd hq Z) := ⟨ccAdd_comm hq Z⟩
instance instAssociativeCcAdd : Std.Associative (ccAdd hq Z) := ⟨ccAdd_assoc hq Z⟩
@[simp] theorem ccZero_ccAdd (A : CCQROFV q) : ccAdd hq Z (ccZero hq Z) A = A := by
  ext <;> simp [qGaussConorm_def, qGaussNorm_def,
    tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq),
    tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
@[simp] theorem ccAdd_ccZero (A : CCQROFV q) : ccAdd hq Z A (ccZero hq Z) = A := by
  rw [ccAdd_comm, ccZero_ccAdd]

theorem ccMul_comm (A₁ A₂ : CCQROFV q) : ccMul hq Z A₁ A₂ = ccMul hq Z A₂ A₁ := by
  ext <;> simp only [ccMul_μRe, ccMul_μIm, ccMul_νRe, ccMul_νIm, ccMul_r, qGaussConorm_def,
    qGaussNorm_def, add_comm, Z.op_comm]
theorem ccMul_assoc (A₁ A₂ A₃ : CCQROFV q) :
    ccMul hq Z (ccMul hq Z A₁ A₂) A₃ = ccMul hq Z A₁ (ccMul hq Z A₂ A₃) := by
  ext <;> simp only [ccMul_μRe, ccMul_μIm, ccMul_νRe, ccMul_νIm, ccMul_r, qGaussConorm_def,
    qGaussNorm_def, qGaussianDualGen_tconormPseudoInv, qGaussianGen_tnormPseudoInv, add_assoc,
    Z.op_assoc]
instance instCommutativeCcMul : Std.Commutative (ccMul hq Z) := ⟨ccMul_comm hq Z⟩
instance instAssociativeCcMul : Std.Associative (ccMul hq Z) := ⟨ccMul_assoc hq Z⟩
@[simp] theorem ccOne_ccMul (A : CCQROFV q) : ccMul hq Z (ccOne hq Z) A = A := by
  ext <;> simp [qGaussConorm_def, qGaussNorm_def,
    tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq),
    tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
@[simp] theorem ccMul_ccOne (A : CCQROFV q) : ccMul hq Z A (ccOne hq Z) = A := by
  rw [ccMul_comm, ccOne_ccMul]

@[simp] theorem ccSmul_zero (A : CCQROFV q) : ccSmul hq Z le_rfl A = ccZero hq Z := by
  ext <;> simp [qGaussConormSmul_def, qGaussNormSmul_def,
    tconormPseudoInv_zero (isTConormGenerator_qGaussianDualGen hq),
    tnormPseudoInv_zero (isTNormGenerator_qGaussianGen hq)]
@[simp] theorem ccSmul_one (A : CCQROFV q) : ccSmul hq Z zero_le_one A = A := by
  ext <;> simp [qGaussConormSmul_def, qGaussNormSmul_def,
    tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq),
    tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
theorem ccSmul_add {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (A : CCQROFV q) :
    ccAdd hq Z (ccSmul hq Z hl₁ A) (ccSmul hq Z hl₂ A) = ccSmul hq Z (add_nonneg hl₁ hl₂) A := by
  ext <;> simp only [ccAdd_μRe, ccAdd_μIm, ccAdd_νRe, ccAdd_νIm, ccAdd_r, ccSmul_μRe, ccSmul_μIm,
    ccSmul_νRe, ccSmul_νIm, ccSmul_r, qGaussConorm_def, qGaussNorm_def, qGaussConormSmul_def,
    qGaussNormSmul_def, qGaussianDualGen_tconormPseudoInv, qGaussianGen_tnormPseudoInv,
    ← add_mul, ENNReal.ofReal_add hl₁ hl₂, Z.scale_add hl₁ hl₂]

@[simp] theorem ccPow_zero (A : CCQROFV q) : ccPow hq Z le_rfl A = ccOne hq Z := by
  ext <;> simp [qGaussConormSmul_def, qGaussNormSmul_def,
    tconormPseudoInv_zero (isTConormGenerator_qGaussianDualGen hq),
    tnormPseudoInv_zero (isTNormGenerator_qGaussianGen hq)]
@[simp] theorem ccPow_one (A : CCQROFV q) : ccPow hq Z zero_le_one A = A := by
  ext <;> simp [qGaussConormSmul_def, qGaussNormSmul_def,
    tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq),
    tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
theorem ccPow_add {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (A : CCQROFV q) :
    ccMul hq Z (ccPow hq Z hl₁ A) (ccPow hq Z hl₂ A) = ccPow hq Z (add_nonneg hl₁ hl₂) A := by
  ext <;> simp only [ccMul_μRe, ccMul_μIm, ccMul_νRe, ccMul_νIm, ccMul_r, ccPow_μRe, ccPow_μIm,
    ccPow_νRe, ccPow_νIm, ccPow_r, qGaussConorm_def, qGaussNorm_def, qGaussConormSmul_def,
    qGaussNormSmul_def, qGaussianDualGen_tconormPseudoInv, qGaussianGen_tnormPseudoInv,
    ← add_mul, ENNReal.ofReal_add hl₁ hl₂, Z.scale_add hl₁ hl₂]

/-! #### Remark 2: Generator Representation of All Four Operations -/

/-- Remark 2(i) (`Paperlatex.tex:517-527`): generator representation of `ccAdd`. -/
theorem remark2_ccAdd (A₁ A₂ : CCQROFV q) :
    (ccAdd hq Z A₁ A₂).μRe = tconormPseudoInv (qGaussianDualGen q hq)
      (qGaussianDualGen q hq A₁.μRe + qGaussianDualGen q hq A₂.μRe) ∧
    (ccAdd hq Z A₁ A₂).μIm = tconormPseudoInv (qGaussianDualGen q hq)
      (qGaussianDualGen q hq A₁.μIm + qGaussianDualGen q hq A₂.μIm) ∧
    (ccAdd hq Z A₁ A₂).νRe = tnormPseudoInv (qGaussianGen q hq)
      (qGaussianGen q hq A₁.νRe + qGaussianGen q hq A₂.νRe) ∧
    (ccAdd hq Z A₁ A₂).νIm = tnormPseudoInv (qGaussianGen q hq)
      (qGaussianGen q hq A₁.νIm + qGaussianGen q hq A₂.νIm) ∧
    (ccAdd hq Z A₁ A₂).r = Z.pseudoInv (Z.toFun A₁.r + Z.toFun A₂.r) := by
  exact ⟨rfl, rfl, rfl, rfl, Z.op_def A₁.r A₂.r⟩

/-- Remark 2(ii) (`Paperlatex.tex:533-543`): generator representation of `ccMul`. -/
theorem remark2_ccMul (A₁ A₂ : CCQROFV q) :
    (ccMul hq Z A₁ A₂).μRe = tnormPseudoInv (qGaussianGen q hq)
      (qGaussianGen q hq A₁.μRe + qGaussianGen q hq A₂.μRe) ∧
    (ccMul hq Z A₁ A₂).μIm = tnormPseudoInv (qGaussianGen q hq)
      (qGaussianGen q hq A₁.μIm + qGaussianGen q hq A₂.μIm) ∧
    (ccMul hq Z A₁ A₂).νRe = tconormPseudoInv (qGaussianDualGen q hq)
      (qGaussianDualGen q hq A₁.νRe + qGaussianDualGen q hq A₂.νRe) ∧
    (ccMul hq Z A₁ A₂).νIm = tconormPseudoInv (qGaussianDualGen q hq)
      (qGaussianDualGen q hq A₁.νIm + qGaussianDualGen q hq A₂.νIm) ∧
    (ccMul hq Z A₁ A₂).r = Z.pseudoInv (Z.toFun A₁.r + Z.toFun A₂.r) := by
  exact ⟨rfl, rfl, rfl, rfl, Z.op_def A₁.r A₂.r⟩

/-- Remark 2(iii) (repaired, `Paperlatex.tex:549-557`): generator representation of `ccSmul`. -/
theorem remark2_ccSmul {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccSmul hq Z hl A).μRe = tconormPseudoInv (qGaussianDualGen q hq)
      (ENNReal.ofReal l * qGaussianDualGen q hq A.μRe) ∧
    (ccSmul hq Z hl A).μIm = tconormPseudoInv (qGaussianDualGen q hq)
      (ENNReal.ofReal l * qGaussianDualGen q hq A.μIm) ∧
    (ccSmul hq Z hl A).νRe = tnormPseudoInv (qGaussianGen q hq)
      (ENNReal.ofReal l * qGaussianGen q hq A.νRe) ∧
    (ccSmul hq Z hl A).νIm = tnormPseudoInv (qGaussianGen q hq)
      (ENNReal.ofReal l * qGaussianGen q hq A.νIm) ∧
    (ccSmul hq Z hl A).r = Z.pseudoInv (ENNReal.ofReal l * Z.toFun A.r) := by
  exact ⟨rfl, rfl, rfl, rfl, Z.scale_def l A.r⟩

/-- Remark 2(iv) (repaired, `Paperlatex.tex:563-571`): generator representation of `ccPow`. -/
theorem remark2_ccPow {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) :
    (ccPow hq Z hl A).μRe = tnormPseudoInv (qGaussianGen q hq)
      (ENNReal.ofReal l * qGaussianGen q hq A.μRe) ∧
    (ccPow hq Z hl A).μIm = tnormPseudoInv (qGaussianGen q hq)
      (ENNReal.ofReal l * qGaussianGen q hq A.μIm) ∧
    (ccPow hq Z hl A).νRe = tconormPseudoInv (qGaussianDualGen q hq)
      (ENNReal.ofReal l * qGaussianDualGen q hq A.νRe) ∧
    (ccPow hq Z hl A).νIm = tconormPseudoInv (qGaussianDualGen q hq)
      (ENNReal.ofReal l * qGaussianDualGen q hq A.νIm) ∧
    (ccPow hq Z hl A).r = Z.pseudoInv (ENNReal.ofReal l * Z.toFun A.r) := by
  exact ⟨rfl, rfl, rfl, rfl, Z.scale_def l A.r⟩

/-! #### Closed-Form `erf` Coordinates (Repaired Definition 9) -/

theorem coe_ccAdd_μRe (A₁ A₂ : CCQROFV q) : ((ccAdd hq Z A₁ A₂).μRe : ℝ) = (1 - Real.erfInv
    (erf (1 - (A₁.μRe : ℝ) ^ q) * erf (1 - (A₂.μRe : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussConorm hq A₁.μRe A₂.μRe
theorem coe_ccAdd_μIm (A₁ A₂ : CCQROFV q) : ((ccAdd hq Z A₁ A₂).μIm : ℝ) = (1 - Real.erfInv
    (erf (1 - (A₁.μIm : ℝ) ^ q) * erf (1 - (A₂.μIm : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussConorm hq A₁.μIm A₂.μIm
theorem coe_ccAdd_νRe (A₁ A₂ : CCQROFV q) : ((ccAdd hq Z A₁ A₂).νRe : ℝ) =
    (Real.erfInv (erf ((A₁.νRe : ℝ) ^ q) * erf ((A₂.νRe : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussNorm hq A₁.νRe A₂.νRe
theorem coe_ccAdd_νIm (A₁ A₂ : CCQROFV q) : ((ccAdd hq Z A₁ A₂).νIm : ℝ) =
    (Real.erfInv (erf ((A₁.νIm : ℝ) ^ q) * erf ((A₂.νIm : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussNorm hq A₁.νIm A₂.νIm

theorem coe_ccMul_μRe (A₁ A₂ : CCQROFV q) : ((ccMul hq Z A₁ A₂).μRe : ℝ) =
    (Real.erfInv (erf ((A₁.μRe : ℝ) ^ q) * erf ((A₂.μRe : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussNorm hq A₁.μRe A₂.μRe
theorem coe_ccMul_μIm (A₁ A₂ : CCQROFV q) : ((ccMul hq Z A₁ A₂).μIm : ℝ) =
    (Real.erfInv (erf ((A₁.μIm : ℝ) ^ q) * erf ((A₂.μIm : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussNorm hq A₁.μIm A₂.μIm
theorem coe_ccMul_νRe (A₁ A₂ : CCQROFV q) : ((ccMul hq Z A₁ A₂).νRe : ℝ) = (1 - Real.erfInv
    (erf (1 - (A₁.νRe : ℝ) ^ q) * erf (1 - (A₂.νRe : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussConorm hq A₁.νRe A₂.νRe
theorem coe_ccMul_νIm (A₁ A₂ : CCQROFV q) : ((ccMul hq Z A₁ A₂).νIm : ℝ) = (1 - Real.erfInv
    (erf (1 - (A₁.νIm : ℝ) ^ q) * erf (1 - (A₂.νIm : ℝ) ^ q) / erf 1)) ^ (1 / q) :=
  coe_qGaussConorm hq A₁.νIm A₂.νIm

theorem coe_ccSmul_μRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccSmul hq Z hl A).μRe : ℝ) =
    (1 - Real.erfInv ((erf (1 - (A.μRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussConormSmul hq hl A.μRe
theorem coe_ccSmul_μIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccSmul hq Z hl A).μIm : ℝ) =
    (1 - Real.erfInv ((erf (1 - (A.μIm : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussConormSmul hq hl A.μIm
theorem coe_ccSmul_νRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccSmul hq Z hl A).νRe : ℝ) =
    (Real.erfInv ((erf ((A.νRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussNormSmul hq hl A.νRe
theorem coe_ccSmul_νIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccSmul hq Z hl A).νIm : ℝ) =
    (Real.erfInv ((erf ((A.νIm : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussNormSmul hq hl A.νIm

theorem coe_ccPow_μRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccPow hq Z hl A).μRe : ℝ) =
    (Real.erfInv ((erf ((A.μRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussNormSmul hq hl A.μRe
theorem coe_ccPow_μIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccPow hq Z hl A).μIm : ℝ) =
    (Real.erfInv ((erf ((A.μIm : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussNormSmul hq hl A.μIm
theorem coe_ccPow_νRe {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccPow hq Z hl A).νRe : ℝ) =
    (1 - Real.erfInv ((erf (1 - (A.νRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussConormSmul hq hl A.νRe
theorem coe_ccPow_νIm {l : ℝ} (hl : 0 ≤ l) (A : CCQROFV q) : ((ccPow hq Z hl A).νIm : ℝ) =
    (1 - Real.erfInv ((erf (1 - (A.νIm : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) :=
  coe_qGaussConormSmul hq hl A.νIm

/-! #### Proposition 1: Closure of CC$q$-ROFVs under All Four Repaired Operations -/

/-- Proposition 1 (repaired, `Paperlatex.tex:580-584`): the four repaired operations `ccAdd`,
`ccMul`, `ccSmul`, and `ccPow` preserve the real and imaginary `q`-rung orthopair bounds and keep
the radius in `[0, 1]`. -/
theorem proposition1_closure (A₁ A₂ : CCQROFV q) {l : ℝ} (hl : 0 ≤ l) :
    (((ccAdd hq Z A₁ A₂).μRe : ℝ) ^ q + ((ccAdd hq Z A₁ A₂).νRe : ℝ) ^ q ≤ 1 ∧
      ((ccAdd hq Z A₁ A₂).μIm : ℝ) ^ q + ((ccAdd hq Z A₁ A₂).νIm : ℝ) ^ q ≤ 1 ∧
      ((ccAdd hq Z A₁ A₂).r : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
    (((ccMul hq Z A₁ A₂).μRe : ℝ) ^ q + ((ccMul hq Z A₁ A₂).νRe : ℝ) ^ q ≤ 1 ∧
      ((ccMul hq Z A₁ A₂).μIm : ℝ) ^ q + ((ccMul hq Z A₁ A₂).νIm : ℝ) ^ q ≤ 1 ∧
      ((ccMul hq Z A₁ A₂).r : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
    (((ccSmul hq Z hl A₁).μRe : ℝ) ^ q + ((ccSmul hq Z hl A₁).νRe : ℝ) ^ q ≤ 1 ∧
      ((ccSmul hq Z hl A₁).μIm : ℝ) ^ q + ((ccSmul hq Z hl A₁).νIm : ℝ) ^ q ≤ 1 ∧
      ((ccSmul hq Z hl A₁).r : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
    (((ccPow hq Z hl A₁).μRe : ℝ) ^ q + ((ccPow hq Z hl A₁).νRe : ℝ) ^ q ≤ 1 ∧
      ((ccPow hq Z hl A₁).μIm : ℝ) ^ q + ((ccPow hq Z hl A₁).νIm : ℝ) ^ q ≤ 1 ∧
      ((ccPow hq Z hl A₁).r : ℝ) ∈ Set.Icc (0 : ℝ) 1) :=
  ⟨⟨(ccAdd hq Z A₁ A₂).re_rung, (ccAdd hq Z A₁ A₂).im_rung, (ccAdd hq Z A₁ A₂).r.2⟩,
   ⟨(ccMul hq Z A₁ A₂).re_rung, (ccMul hq Z A₁ A₂).im_rung, (ccMul hq Z A₁ A₂).r.2⟩,
   ⟨(ccSmul hq Z hl A₁).re_rung, (ccSmul hq Z hl A₁).im_rung, (ccSmul hq Z hl A₁).r.2⟩,
   ⟨(ccPow hq Z hl A₁).re_rung, (ccPow hq Z hl A₁).im_rung, (ccPow hq Z hl A₁).r.2⟩⟩

end CCQROFVOps

end Papers.arxiv_2510_15605
