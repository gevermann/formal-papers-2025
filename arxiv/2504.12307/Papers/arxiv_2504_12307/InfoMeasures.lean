module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Gauthami, V M Chacko, "On a new PGDUS
   transformed model using Inverse Weibull distribution", arXiv:2504.12307 (v1),
   https://arxiv.org/abs/2504.12307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Differential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2504_12307.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rényi Entropy, Extropy, and Source Counterexamples for `PGDUS-IW(λ, θ, γ)`

Formalizes information measures of `PGDUS-IW(λ, θ, γ)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): `L^δ` integrability `1 / (λ + 1) < δ`, double-series expansion
of `∫ f^δ`, closed-form `renyiDiffEntropy`, finite-sum reductions, Lebesgue `extropy`, and errata.

## Main declarations

* `integrable_rpow_pgdusIWPDFReal_iff`, `not_integrable_rpow_pgdusIWPDFReal_of_le`: `L^δ`
  integrability characterization `1 / (λ + 1) < δ`.
* `pgdusIWRenyiInnerTerm`, `pgdusIWRenyiInnerSeries`, `integral_rpow_pgdusIWPDFReal`,
  `renyiDiffEntropy_pgdusIWPDFReal`, `renyiDiffEntropy_pgdusIWPDFReal_nat`: Rényi integral,
  positivity, summability, closed form, and finite-sum reduction (`main.tex:263–268`).
* `integrable_sq_rnDeriv_pgdusIWMeasure`, `extropy_pgdusIWMeasure_nonpos`,
  `extropy_pgdusIWMeasure_neg`, `pgdusIWExtropyTerm`, `extropy_pgdusIWMeasure_eq`,
  `extropy_pgdusIWMeasure_nat`: extropy existence, negativity, and series (`main.tex:269–275`).
* `not_integrable_rpow_pgdusIWPDFReal_half`, `pgdusIWRenyiInnerSeriesPaper_neg`,
  `pgdusIWExtropyPaper_pos_ne`: counterexamples to literal source discrepancies (`main.tex:266,
  273`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2504_12307

private lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

private lemma one_div_add_one_lt_two {lam : ℝ} (hlam : 0 < lam) : 1 / (lam + 1) < (2 : ℝ) :=
  lt_trans ((div_lt_one (by linarith)).mpr (by linarith)) (by norm_num)

private lemma invWeibullSubst_props {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    let φ : ℝ → ℝ := fun t ↦ (t / θ) ^ (-lam)
    let φ' : ℝ → ℝ := fun t ↦ -(lam / θ) * (t / θ) ^ (-(lam + 1))
    (∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t) ∧ InjOn φ (Ioi 0) ∧
      φ '' Ioi 0 = Ioi 0 ∧ ∀ t : ℝ, 0 < t → |φ' t| = lam * θ ^ lam * t ^ (-(lam + 1)) := by
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · refine (((hasDerivAt_id t).div_const θ).rpow_const (p := -lam)
      (Or.inl (div_pos ht hθ).ne')).hasDerivWithinAt.congr_deriv ?_
    simp only [id_eq, show -lam - 1 = -(lam + 1) by ring]; ring
  · have hinv := congrArg (fun x ↦ x ^ (-lam⁻¹)) h12
    rw [← Real.rpow_mul (div_nonneg ht₁.le hθ.le), ← Real.rpow_mul (div_nonneg ht₂.le hθ.le),
      neg_mul_neg, mul_inv_cancel₀ hlam.ne', Real.rpow_one, Real.rpow_one] at hinv
    exact (div_left_inj₀ hθ.ne').mp hinv
  · ext u; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (div_pos ht hθ) _, fun hu ↦
      ⟨θ * u ^ (-lam⁻¹), mul_pos hθ (Real.rpow_pos_of_pos hu _), ?_⟩⟩
    rw [mul_div_cancel_left₀ _ hθ.ne', ← Real.rpow_mul hu.le,
      neg_mul_neg, inv_mul_cancel₀ hlam.ne', Real.rpow_one]
  · dsimp only
    have hpos : 0 < (lam / θ) * (t / θ) ^ (-(lam + 1)) :=
      mul_pos (div_pos hlam hθ) (Real.rpow_pos_of_pos (div_pos ht hθ) _)
    rw [abs_of_neg (by linarith), neg_mul, neg_neg, Real.div_rpow ht.le hθ.le,
      Real.rpow_neg hθ.le, Real.rpow_add hθ, Real.rpow_one]; field_simp [hθ.ne']

/-! ### Rényi power integral and integrability characterization -/

private noncomputable def renyiCoreIntegrand (lam γ δ u : ℝ) : ℝ :=
  u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) *
    Real.exp (δ * Real.exp (-u)) * (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1))

private lemma renyiCoreIntegrand_nonneg {lam γ δ u : ℝ} (hu : 0 < u) :
    0 ≤ renyiCoreIntegrand lam γ δ u := by
  have hsub_nn : 0 ≤ Real.exp (Real.exp (-u)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
  dsimp only [renyiCoreIntegrand]; positivity

private lemma measurable_renyiCoreIntegrand (lam γ δ : ℝ) :
    Measurable (renyiCoreIntegrand lam γ δ) := by
  change Measurable fun u : ℝ ↦ u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) *
    Real.exp (δ * Real.exp (-u)) * (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1))
  fun_prop

private lemma pgdusIW_rpow_subst_integrand_eq {lam θ γ δ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : 0 < t) :
    (pgdusIWPDFReal lam θ γ t) ^ δ = (lam * θ ^ lam * t ^ (-(lam + 1))) •
      ((γ ^ δ * lam ^ (δ - 1) * θ ^ (1 - δ) / (Real.exp 1 - 1) ^ (δ * γ)) *
        renyiCoreIntegrand lam γ δ ((t / θ) ^ (-lam))) := by
  set u := (t / θ) ^ (-lam)
  have he1 : 0 < Real.exp 1 - 1 := exp_one_sub_one_pos
  have hE_nn : 0 ≤ Real.exp (Real.exp (-u)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
  rw [smul_eq_mul, pgdusIWPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hlam, hθ, hγ⟩ h,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hE_nn _),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
    Real.div_rpow (by positivity) (Real.rpow_nonneg he1.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hθ.le _),
    Real.mul_rpow hγ.le hlam.le, ← Real.rpow_mul hθ.le, ← Real.rpow_mul he1.le, mul_comm γ δ,
    ← Real.rpow_mul ht.le, ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_mul hE_nn,
    mul_comm (γ - 1)]
  have hu_pow : u ^ (δ + (δ - 1) / lam - 1) =
      t ^ (-(lam + 1) * (δ - 1)) * θ ^ ((lam + 1) * (δ - 1)) := by
    dsimp only [u]; rw [← Real.rpow_mul (div_nonneg ht.le hθ.le),
      show (-lam) * (δ + (δ - 1) / lam - 1) = -(lam + 1) * (δ - 1) by
        field_simp [hlam.ne']; ring,
      Real.div_rpow ht.le hθ.le, div_eq_mul_inv, ← Real.rpow_neg hθ.le]; congr 2; ring
  have hlam_pow : lam * lam ^ (δ - 1) = lam ^ δ := by
    conv_lhs => arg 1; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam, add_sub_cancel]
  have ht_pow : t ^ (-(lam + 1)) * t ^ (-(lam + 1) * (δ - 1)) = t ^ (-(lam + 1) * δ) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hθ_pow : θ ^ lam * θ ^ (1 - δ) * θ ^ ((lam + 1) * (δ - 1)) = θ ^ (lam * δ) := by
    rw [← Real.rpow_add hθ, ← Real.rpow_add hθ]; congr 1; ring
  dsimp only [renyiCoreIntegrand]; rw [hu_pow, ← hlam_pow, ← ht_pow, ← hθ_pow]
  rw [show -u * δ = -δ * u by ring, show Real.exp (-u) * δ = δ * Real.exp (-u) by ring]; ring

private lemma change_var_pgdusIW_rpow_integrable {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ (pgdusIWPDFReal lam θ γ t) ^ δ) volume ↔
      IntegrableOn (renyiCoreIntegrand lam γ δ) (Ioi 0) := by
  have hsupp : Integrable (fun t : ℝ ↦ (pgdusIWPDFReal lam θ γ t) ^ δ) volume ↔
      IntegrableOn (fun t : ℝ ↦ (pgdusIWPDFReal lam θ γ t) ^ δ) (Ioi 0) :=
    (integrableOn_iff_integrable_of_support_subset fun t ht ↦ by
      by_contra ht0; apply ht; dsimp only
      rw [pgdusIWPDFReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht0,
        Real.zero_rpow hδ.ne']).symm
  obtain ⟨hderiv, hinj, himg, habs⟩ := invWeibullSubst_props hlam hθ
  let C : ℝ := γ ^ δ * lam ^ (δ - 1) * θ ^ (1 - δ) / (Real.exp 1 - 1) ^ (δ * γ)
  have hC_pos : 0 < C := by have he1 := exp_one_sub_one_pos; positivity
  have hcv := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun u ↦ C * renyiCoreIntegrand lam γ δ u)
  rw [himg] at hcv
  have hcongr := integrableOn_congr_fun (μ := volume) (s := Ioi (0 : ℝ))
    (f := fun t ↦ (pgdusIWPDFReal lam θ γ t) ^ δ)
    (g := fun x ↦ |-(lam / θ) * (x / θ) ^ (-(lam + 1))| •
      (C * renyiCoreIntegrand lam γ δ ((x / θ) ^ (-lam))))
    (fun t ht ↦ by
      dsimp only; rw [habs t ht]; exact pgdusIW_rpow_subst_integrand_eq hlam hθ hγ ht)
    measurableSet_Ioi
  rw [hsupp, hcongr, ← hcv]
  exact ⟨fun h ↦ (h.const_mul C⁻¹).congr (ae_of_all _ fun u ↦ inv_mul_cancel_left₀ hC_pos.ne' _),
    fun h ↦ h.const_mul C⟩

private lemma change_var_pgdusIW_rpow_integral {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∫ t : ℝ, (pgdusIWPDFReal lam θ γ t) ^ δ =
      (γ ^ δ * lam ^ (δ - 1) * θ ^ (1 - δ) / (Real.exp 1 - 1) ^ (δ * γ)) *
        ∫ u in Ioi 0, renyiCoreIntegrand lam γ δ u := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t (ht : t ∉ Ioi (0 : ℝ)) ↦ by
    rw [pgdusIWPDFReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht, Real.zero_rpow hδ.ne']]
  obtain ⟨hderiv, hinj, himg, habs⟩ := invWeibullSubst_props hlam hθ
  let C : ℝ := γ ^ δ * lam ^ (δ - 1) * θ ^ (1 - δ) / (Real.exp 1 - 1) ^ (δ * γ)
  have hcv := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun u ↦ C * renyiCoreIntegrand lam γ δ u)
  rw [himg] at hcv; rw [← integral_const_mul C, hcv]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [habs t ht]; exact pgdusIW_rpow_subst_integrand_eq hlam hθ hγ ht

private lemma renyiCoreIntegrand_Ioo_bounds {lam γ δ : ℝ} (hδ : 0 < δ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
      c₁ * u ^ (δ + (δ - 1) / lam - 1) ≤ renyiCoreIntegrand lam γ δ u ∧
        renyiCoreIntegrand lam γ δ u ≤ c₂ * u ^ (δ + (δ - 1) / lam - 1) := by
  set a := Real.exp (Real.exp (-1)) - 1; set b := Real.exp 1 - 1
  have ha0 : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos (-1)))
  have hb0 : 0 < b := exp_one_sub_one_pos
  let c₁ := Real.exp (-δ) * Real.exp (δ * Real.exp (-1)) *
    min (a ^ (δ * (γ - 1))) (b ^ (δ * (γ - 1)))
  let c₂ := Real.exp δ * max (a ^ (δ * (γ - 1))) (b ^ (δ * (γ - 1)))
  refine ⟨c₁, c₂, by positivity, by positivity, fun u hu ↦ ?_⟩
  have hexp_lo : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hu.2.le)
  have hexp_hi : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)
  have hA_lo : a ≤ Real.exp (Real.exp (-u)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hexp_lo) 1
  have hA_hi : Real.exp (Real.exp (-u)) - 1 ≤ b :=
    sub_le_sub_right (Real.exp_le_exp.mpr hexp_hi) 1
  have hpow : min (a ^ (δ * (γ - 1))) (b ^ (δ * (γ - 1))) ≤
        (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1)) ∧
      (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1)) ≤
        max (a ^ (δ * (γ - 1))) (b ^ (δ * (γ - 1))) := by
    rcases le_or_gt 0 (δ * (γ - 1)) with hge | hlt
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha0.le hA_lo hge),
        (Real.rpow_le_rpow (ha0.le.trans hA_lo) hA_hi hge).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha0.trans_le hA_lo)
          hA_hi hlt.le), (Real.rpow_le_rpow_of_nonpos ha0 hA_lo hlt.le).trans (le_max_left _ _)⟩
  have hmin_nn : 0 ≤ min (a ^ (δ * (γ - 1))) (b ^ (δ * (γ - 1))) :=
    le_min (Real.rpow_nonneg ha0.le _) (Real.rpow_nonneg hb0.le _)
  have hδu_lo : Real.exp (-δ) ≤ Real.exp (-δ * u) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
  have hδu_hi : Real.exp (-δ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
  have hδez_lo : Real.exp (δ * Real.exp (-1)) ≤ Real.exp (δ * Real.exp (-u)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_lo hδ.le)
  have hδez_hi : Real.exp (δ * Real.exp (-u)) ≤ Real.exp δ := Real.exp_le_exp.mpr (by nlinarith)
  have hW_lo : c₁ ≤ Real.exp (-δ * u) * Real.exp (δ * Real.exp (-u)) *
      (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1)) :=
    mul_le_mul (mul_le_mul hδu_lo hδez_lo (Real.exp_pos _).le (Real.exp_pos _).le)
      hpow.1 hmin_nn (by positivity)
  have hW_hi : Real.exp (-δ * u) * Real.exp (δ * Real.exp (-u)) *
      (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1)) ≤ c₂ :=
    mul_le_mul ((mul_le_mul hδu_hi hδez_hi (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
      hpow.2 (Real.rpow_nonneg (ha0.le.trans hA_lo) _) (Real.exp_pos _).le
  have hu_nn := Real.rpow_nonneg hu.1.le (δ + (δ - 1) / lam - 1)
  rw [show renyiCoreIntegrand lam γ δ u = (Real.exp (-δ * u) * Real.exp (δ * Real.exp (-u)) *
      (Real.exp (Real.exp (-u)) - 1) ^ (δ * (γ - 1))) * u ^ (δ + (δ - 1) / lam - 1) by
    dsimp only [renyiCoreIntegrand]; ring]
  exact ⟨mul_le_mul_of_nonneg_right hW_lo hu_nn, mul_le_mul_of_nonneg_right hW_hi hu_nn⟩

private lemma integrableOn_Ioi_one_renyiCoreIntegrand {lam γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    IntegrableOn (renyiCoreIntegrand lam γ δ) (Ioi 1) := by
  let α : ℝ := δ + (δ - 1) / lam
  let C : ℝ := Real.exp δ * max (Real.exp (δ * (γ - 1))) 1
  have hδγ : 0 < δ * γ := mul_pos hδ hγ
  have hbound : ∀ u ∈ Ioi (1 : ℝ),
      ‖renyiCoreIntegrand lam γ δ u‖ ≤ C * (u ^ (α - 1) * Real.exp (-(δ * γ) * u)) :=
    fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [Real.norm_of_nonneg (renyiCoreIntegrand_nonneg hu0)]
      set z := Real.exp (-u)
      have hz0 : 0 < z := Real.exp_pos (-u)
      have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)
      have hb1 : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
      have h1z : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
      have h2 : (1 - z) * Real.exp z ≤ 1 := by
        simpa [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos z).ne'] using
          mul_le_mul_of_nonneg_right h1z (Real.exp_pos z).le
      have hb2 : Real.exp z - 1 ≤ Real.exp 1 * z :=
        (show Real.exp z - 1 ≤ z * Real.exp z by linarith).trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz1) hz0.le).trans_eq (mul_comm _ _))
      have hpow_z : (Real.exp z - 1) ^ (δ * (γ - 1)) ≤
          max (Real.exp (δ * (γ - 1))) 1 * z ^ (δ * (γ - 1)) := by
        rcases le_or_gt 0 (δ * (γ - 1)) with hge | hlt
        · refine (Real.rpow_le_rpow (sub_nonneg.mpr (Real.one_le_exp hz0.le)) hb2 hge).trans ?_
          rw [Real.mul_rpow (Real.exp_pos 1).le hz0.le, ← Real.exp_mul, one_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz0.le _)
        · exact (Real.rpow_le_rpow_of_nonpos hz0 hb1 hlt.le).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg hz0.le _) (le_max_right _ _))
      have hz_pow : z ^ δ * z ^ (δ * (γ - 1)) = Real.exp (-(δ * γ) * u) := by
        rw [← Real.rpow_add hz0, show δ + δ * (γ - 1) = δ * γ by ring, ← Real.exp_mul]
        congr 1; ring
      have heδu : Real.exp (-δ * u) = z ^ δ := by rw [← Real.exp_mul]; congr 1; ring
      have hexp_δz : Real.exp (δ * z) ≤ Real.exp δ :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right hδ.le hz1)
      have hA_nn : 0 ≤ (Real.exp z - 1) ^ (δ * (γ - 1)) :=
        Real.rpow_nonneg (sub_nonneg.mpr (Real.one_le_exp hz0.le)) _
      calc renyiCoreIntegrand lam γ δ u
          = u ^ (α - 1) * z ^ δ * Real.exp (δ * z) * (Real.exp z - 1) ^ (δ * (γ - 1)) := by
              dsimp only [renyiCoreIntegrand, α]; rw [heδu]
        _ ≤ u ^ (α - 1) * z ^ δ * Real.exp δ *
              (max (Real.exp (δ * (γ - 1))) 1 * z ^ (δ * (γ - 1))) := by gcongr
        _ = C * (u ^ (α - 1) * Real.exp (-(δ * γ) * u)) := by rw [← hz_pow]; dsimp only [C]; ring
  have hcont_maj : ContinuousOn (fun u : ℝ ↦ C * (u ^ (α - 1) * Real.exp (-(δ * γ) * u)))
      (Ici 1) := ContinuousOn.mul continuousOn_const (ContinuousOn.mul (continuousOn_id.rpow_const
    fun u hu ↦ Or.inl (lt_of_lt_of_le zero_lt_one hu).ne') (by fun_prop))
  have hlo : (fun u : ℝ ↦ C * (u ^ (α - 1) * Real.exp (-(δ * γ) * u))) =o[atTop]
      fun u : ℝ ↦ Real.exp (-(δ * γ / 2) * u) := by
    refine Asymptotics.isLittleO_of_tendsto (fun u hu ↦ absurd hu (Real.exp_pos _).ne') ?_
    rw [show (fun u : ℝ ↦ (C * (u ^ (α - 1) * Real.exp (-(δ * γ) * u))) /
          Real.exp (-(δ * γ / 2) * u)) =
        fun u : ℝ ↦ C * (Real.exp ((δ * γ / 2) * u) / u ^ (α - 1))⁻¹ by
      ext u; have he : Real.exp (-(δ * γ) * u) / Real.exp (-(δ * γ / 2) * u) =
          (Real.exp ((δ * γ / 2) * u))⁻¹ := by rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; ring
      rw [mul_div_assoc, mul_div_assoc, he, inv_div]; ring]
    simpa only [mul_zero, Pi.inv_apply] using ((tendsto_exp_mul_div_rpow_atTop (α - 1)
      (δ * γ / 2) (half_pos hδγ)).inv_tendsto_atTop).const_mul C
  exact (integrable_of_isBigO_exp_neg (half_pos hδγ) hcont_maj hlo.isBigO).mono'
    (measurable_renyiCoreIntegrand lam γ δ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono hbound)

private lemma alpha_pos_iff {lam δ : ℝ} (hlam : 0 < lam) :
    0 < δ + (δ - 1) / lam ↔ 1 / (lam + 1) < δ := by
  have hlam1 : 0 < lam + 1 := by linarith
  rw [one_div, inv_lt_iff_one_lt_mul₀ hlam1]
  have heq : δ + (δ - 1) / lam = (δ * (lam + 1) - 1) / lam := by field_simp [hlam.ne']; ring
  rw [heq, div_pos_iff_of_pos_right hlam, sub_pos]

/-- Integrability of `t ↦ (pgdusIWPDFReal lam θ γ t) ^ δ` over `ℝ` holds iff
`1 / (lam + 1) < δ`. -/
theorem integrable_rpow_pgdusIWPDFReal_iff {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ (pgdusIWPDFReal lam θ γ t) ^ δ) volume ↔ 1 / (lam + 1) < δ := by
  rw [change_var_pgdusIW_rpow_integrable hlam hθ hγ hδ]
  obtain ⟨c₁, c₂, hc₁, _, hbounds⟩ :=
    renyiCoreIntegrand_Ioo_bounds (lam := lam) (γ := γ) hδ
  have hsplit : IntegrableOn (renyiCoreIntegrand lam γ δ) (Ioi 0) ↔
      IntegrableOn (renyiCoreIntegrand lam γ δ) (Ioo 0 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, integrableOn_Ioi_one_renyiCoreIntegrand hγ hδ⟩⟩
  have hrpow : IntegrableOn (renyiCoreIntegrand lam γ δ) (Ioo 0 1) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ (δ + (δ - 1) / lam - 1)) (Ioo 0 1) := by
    refine ⟨fun h ↦ (h.const_mul c₁⁻¹).mono' (measurable_id.pow_const _).aestronglyMeasurable ?_,
      fun h ↦ (h.const_mul c₂).mono'
        (measurable_renyiCoreIntegrand lam γ δ).aestronglyMeasurable ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact le_trans (by field_simp [hc₁.ne']; rfl)
        (mul_le_mul_of_nonneg_left (hbounds u hu).1 (inv_nonneg.mpr hc₁.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (renyiCoreIntegrand_nonneg hu.1)]; exact (hbounds u hu).2
  rw [hsplit, hrpow, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one,
    show (-1 : ℝ) < δ + (δ - 1) / lam - 1 ↔ 0 < δ + (δ - 1) / lam by
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, alpha_pos_iff hlam]

/-- Non-integrability of `t ↦ (pgdusIWPDFReal lam θ γ t) ^ δ` when `0 < δ ≤ 1 / (lam + 1)`. -/
theorem not_integrable_rpow_pgdusIWPDFReal_of_le {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hle : δ ≤ 1 / (lam + 1)) :
    ¬ Integrable (fun t : ℝ ↦ (pgdusIWPDFReal lam θ γ t) ^ δ) volume := by
  rw [integrable_rpow_pgdusIWPDFReal_iff hlam hθ hγ hδ]
  exact not_lt.mpr hle

/-! ### Double-series expansion and Rényi differential entropy -/

/-- Individual term `(k, m)` in the double-series expansion of the `δ`-th power integral of the
`PGDUS-IW(λ, θ, γ)` density. -/
def pgdusIWRenyiInnerTerm (lam γ δ : ℝ) (k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k * ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
    (Real.Gamma (δ + (δ - 1) / lam) / ((m : ℝ) + δ) ^ (δ + (δ - 1) / lam))

/-- Function-level unfolding of `pgdusIWRenyiInnerTerm`. -/
theorem pgdusIWRenyiInnerTerm_def (lam γ δ : ℝ) (k : ℕ) :
    pgdusIWRenyiInnerTerm lam γ δ k = fun m : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k *
      ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (δ + (δ - 1) / lam) / ((m : ℝ) + δ) ^ (δ + (δ - 1) / lam)) := by
  unfold pgdusIWRenyiInnerTerm; rfl

/-- Pointwise evaluation of `pgdusIWRenyiInnerTerm`. -/
@[simp] theorem pgdusIWRenyiInnerTerm_apply (lam γ δ : ℝ) (k m : ℕ) :
    pgdusIWRenyiInnerTerm lam γ δ k m = (-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k *
      ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (δ + (δ - 1) / lam) / ((m : ℝ) + δ) ^ (δ + (δ - 1) / lam)) := by
  unfold pgdusIWRenyiInnerTerm; rfl

/-- Inner double series appearing in the `δ`-th power integral and Rényi differential entropy of
`PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWRenyiInnerSeries (lam γ δ : ℝ) : ℝ :=
  ∑' k : ℕ, ∑' m : ℕ, pgdusIWRenyiInnerTerm lam γ δ k m

/-- Unfolding of `pgdusIWRenyiInnerSeries`. -/
theorem pgdusIWRenyiInnerSeries_def (lam γ δ : ℝ) : pgdusIWRenyiInnerSeries lam γ δ =
    ∑' k : ℕ, ∑' m : ℕ, pgdusIWRenyiInnerTerm lam γ δ k m := by
  unfold pgdusIWRenyiInnerSeries; rfl

/-- Pointwise evaluation of `pgdusIWRenyiInnerSeries`. -/
@[simp] theorem pgdusIWRenyiInnerSeries_apply (lam γ δ : ℝ) : pgdusIWRenyiInnerSeries lam γ δ =
    ∑' k : ℕ, ∑' m : ℕ, pgdusIWRenyiInnerTerm lam γ δ k m := by
  unfold pgdusIWRenyiInnerSeries; rfl

private lemma neg_one_pow_mul_choose_eq (r : ℝ) (k : ℕ) : (-1 : ℝ) ^ k * Ring.choose r k =
    (∏ j ∈ Finset.range k, ((j : ℝ) - r)) / (k.factorial : ℝ) := by
  have hdesc : ∀ n : ℕ, (-1 : ℝ) ^ n * (descPochhammer ℤ n).smeval r =
      ∏ j ∈ Finset.range n, ((j : ℝ) - r) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one,
        pow_succ, Finset.prod_range_succ, ← ih]; ring
  rw [Ring.choose_eq_smul, smul_eq_mul, mul_left_comm, hdesc k, div_eq_inv_mul]

private lemma choose_tail_const_sign (r : ℝ) : ∃ (N : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
    ∀ j : ℕ, 0 ≤ σ * ((-1 : ℝ) ^ (j + N) * Ring.choose r (j + N)) := by
  let N := ⌈r⌉₊; let C₀ := ∏ i ∈ Finset.range N, ((i : ℝ) - r)
  let σ : ℝ := if 0 ≤ C₀ then 1 else -1
  refine ⟨N, σ, by dsimp only [σ]; split_ifs <;> simp, fun j ↦ ?_⟩
  rw [add_comm j N, neg_one_pow_mul_choose_eq, show ∏ i ∈ Finset.range (N + j), ((i : ℝ) - r) =
      C₀ * ∏ i ∈ Finset.range j, (((N + i : ℕ) : ℝ) - r) from Finset.prod_range_add _ N j,
    mul_div_assoc, ← mul_assoc]
  exact mul_nonneg (by dsimp only [σ]; split_ifs with h <;> linarith) (div_nonneg
    (Finset.prod_nonneg fun i _ ↦ by
      push_cast; linarith [Nat.le_ceil r, Nat.cast_nonneg (α := ℝ) i])
    (Nat.cast_nonneg _))

private noncomputable def renyiPiece (lam γ δ : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k * u ^ (δ + (δ - 1) / lam - 1) *
    Real.exp (-δ * u) * Real.exp ((δ * γ - (k : ℝ)) * Real.exp (-u))

private lemma measurable_renyiPiece (lam γ δ : ℝ) (k : ℕ) :
    Measurable (renyiPiece lam γ δ k) := by
  change Measurable fun u : ℝ ↦ (-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k *
    u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) *
    Real.exp ((δ * γ - (k : ℝ)) * Real.exp (-u)); fun_prop

private lemma integrableOn_exp_neg_mul_rpow {α δ : ℝ} (ha : 0 < α) (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-δ * u) * u ^ (α - 1)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(δ * u)) * (δ * u) ^ (α - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v ↦ Real.exp (-v) * v ^ (α - 1)) 0 hδ).mpr
      (by simpa only [mul_zero] using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (hcomp.const_mul (δ ^ (1 - α))) (fun u (hu0 : 0 < u) ↦ ?_)
    measurableSet_Ioi
  have hδpow : δ ^ (1 - α) * δ ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hδ, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
  rw [Real.mul_rpow hδ.le hu0.le, show -(δ * u) = -δ * u by ring]
  linear_combination (Real.exp (-δ * u) * u ^ (α - 1)) * hδpow

private lemma hasSum_renyiPiece (lam γ δ u : ℝ) :
    HasSum (fun k : ℕ ↦ renyiPiece lam γ δ k u) (renyiCoreIntegrand lam γ δ u) := by
  set z := Real.exp (-u); have hz_pos : 0 < z := Real.exp_pos (-u)
  have hball : -Real.exp (-z) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hz_pos
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := δ * (γ - 1))).hasSum hball
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    neg_pow (Real.exp (-z)), ← sub_eq_add_neg] at hbin
  rw [show 1 + (0 - Real.exp (-z)) = 1 - Real.exp (-z) by ring] at hbin
  have h1z : 0 < 1 - Real.exp (-z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_pos))
  have hez : Real.exp z - 1 = Real.exp z * (1 - Real.exp (-z)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hγz : Real.exp (δ * z) * (Real.exp z) ^ (δ * (γ - 1)) = Real.exp (δ * γ * z) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hfac : u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) * Real.exp (δ * γ * z) *
      (1 - Real.exp (-z)) ^ (δ * (γ - 1)) = renyiCoreIntegrand lam γ δ u := by
    dsimp only [renyiCoreIntegrand]; rw [hez, Real.mul_rpow (Real.exp_pos z).le h1z.le]
    linear_combination (u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) *
      (1 - Real.exp (-z)) ^ (δ * (γ - 1))) * hγz.symm
  rw [← hfac]
  refine (hbin.mul_left (u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) *
    Real.exp (δ * γ * z))).congr_fun fun k ↦ ?_
  have hexp_k : Real.exp (δ * γ * z) * Real.exp (-z) ^ k = Real.exp ((δ * γ - (k : ℝ)) * z) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  dsimp only [renyiPiece]; rw [← hexp_k]; ring

private lemma integrableOn_renyiPiece {lam γ δ : ℝ}
    (hlam : 0 < lam) (hδ : 1 / (lam + 1) < δ) (k : ℕ) :
    IntegrableOn (renyiPiece lam γ δ k) (Ioi 0) := by
  have ha : 0 < δ + (δ - 1) / lam := (alpha_pos_iff hlam).mpr hδ
  have hδpos : 0 < δ := lt_trans (one_div_pos.mpr (by linarith)) hδ
  let C := |(-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k| * Real.exp |δ * γ - (k : ℝ)|
  refine ((integrableOn_exp_neg_mul_rpow ha hδpos).const_mul C).mono'
    (measurable_renyiPiece lam γ δ k).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu0 : 0 < u)
  have hexp_le : Real.exp ((δ * γ - (k : ℝ)) * Real.exp (-u)) ≤ Real.exp |δ * γ - (k : ℝ)| :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le))))
  dsimp only [renyiPiece]
  rw [Real.norm_eq_abs, abs_mul (_ * u ^ _ * _), abs_mul (_ * u ^ _), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by dsimp only [C]; ring)

private lemma integral_renyiPiece_eq {lam γ δ : ℝ}
    (hlam : 0 < lam) (hδ : 1 / (lam + 1) < δ) (k : ℕ) :
    HasSum (pgdusIWRenyiInnerTerm lam γ δ k) (∫ u in Ioi 0, renyiPiece lam γ δ k u) := by
  let α := δ + (δ - 1) / lam
  have ha : 0 < α := (alpha_pos_iff hlam).mpr hδ
  have hδpos : 0 < δ := lt_trans (one_div_pos.mpr (by linarith)) hδ
  let c := (-1 : ℝ) ^ k * Ring.choose (δ * (γ - 1)) k
  let F : ℕ → ℝ → ℝ := fun m u ↦ c * ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
    (u ^ (α - 1) * Real.exp (-(((m : ℝ) + δ) * u)))
  have hgam_eq (m : ℕ) : ∫ u in Ioi 0, u ^ (α - 1) * Real.exp (-(((m : ℝ) + δ) * u)) =
      Real.Gamma α / ((m : ℝ) + δ) ^ α := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + δ := by positivity
    simpa only [_root_.one_div, Real.inv_rpow hm_pos.le, inv_mul_eq_div] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hm_pos
  have hF_int (m : ℕ) : IntegrableOn (F m) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_rpow ha hδpos).const_mul
      |c * ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ))|).mono' (by dsimp only [F]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hexp : Real.exp (-(((m : ℝ) + δ) * u)) ≤ Real.exp (-δ * u) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul (c * _), abs_mul (u ^ _),
      abs_of_nonneg (Real.rpow_nonneg hu.le _), abs_of_pos (Real.exp_pos _),
      mul_comm (Real.exp (-δ * u))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu.le _))
      (abs_nonneg _)
  have hF_norm_sum : Summable fun m : ℕ ↦ ∫ u in Ioi 0, ‖F m u‖ := by
    refine .of_nonneg_of_le (fun m ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((Real.summable_pow_div_factorial |δ * γ - (k : ℝ)|).mul_left
        (|c| * (Real.Gamma α / δ ^ α)))
    have hnorm_eq : ∀ u ∈ Ioi (0 : ℝ), ‖F m u‖ =
        (|c| * (|δ * γ - (k : ℝ)| ^ m / (m.factorial : ℝ))) *
          (u ^ (α - 1) * Real.exp (-(((m : ℝ) + δ) * u))) := fun u hu ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul (c * _), abs_mul c, abs_div, abs_pow,
        abs_of_nonneg (a := (m.factorial : ℝ)) (Nat.cast_nonneg _), abs_mul (u ^ _),
        abs_of_nonneg (Real.rpow_nonneg hu.le _), abs_of_pos (Real.exp_pos _), mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul, hgam_eq m]
    have hdiv_le : Real.Gamma α / ((m : ℝ) + δ) ^ α ≤ Real.Gamma α / δ ^ α := by
      have := Real.Gamma_pos_of_pos ha
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring)
  have htsum_eq : ∫ u in Ioi 0, (∑' m : ℕ, F m u) = ∫ u in Ioi 0, renyiPiece lam γ δ k u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Real.exp ((δ * γ - (k : ℝ)) * Real.exp (-u)) =
        ∑' m : ℕ, ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(m : ℝ) * u) := by
      rw [congrFun Real.exp_eq_exp_ℝ ((δ * γ - (k : ℝ)) * Real.exp (-u)),
        NormedSpace.exp_eq_tsum_div]
      exact tsum_congr fun m ↦ by
        rw [mul_pow, ← Real.exp_nat_mul, show (m : ℝ) * (-u) = -(m : ℝ) * u by ring,
          mul_div_right_comm]
    dsimp only [renyiPiece]; rw [hexp, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [F, c, α]
    rw [← show Real.exp (-δ * u) * Real.exp (-(m : ℝ) * u) = Real.exp (-(((m : ℝ) + δ) * u)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  exact (htsum_eq ▸ hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum).congr_fun
    fun m ↦ by dsimp only [F]; rw [integral_const_mul, hgam_eq m, pgdusIWRenyiInnerTerm_apply]

/-- Summability of `m ↦ pgdusIWRenyiInnerTerm lam γ δ k m` (`0 < lam`, `1 / (lam + 1) < δ`). -/
theorem summable_pgdusIWRenyiInnerTerm {lam γ δ : ℝ}
    (hlam : 0 < lam) (hδ : 1 / (lam + 1) < δ) (k : ℕ) :
    Summable (pgdusIWRenyiInnerTerm lam γ δ k) :=
  (integral_renyiPiece_eq hlam hδ k).summable

private lemma tsum_integral_renyiPiece {lam γ δ : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hδ : 1 / (lam + 1) < δ) :
    Summable (fun k : ℕ ↦ ∫ u in Ioi 0, renyiPiece lam γ δ k u) ∧
      ∑' k : ℕ, ∫ u in Ioi 0, renyiPiece lam γ δ k u =
        ∫ u in Ioi 0, renyiCoreIntegrand lam γ δ u := by
  have hδpos : 0 < δ := lt_trans (one_div_pos.mpr (by linarith)) hδ
  have hint_core := (change_var_pgdusIW_rpow_integrable (θ := 1) hlam zero_lt_one hγ hδpos).mp
    ((integrable_rpow_pgdusIWPDFReal_iff hlam zero_lt_one hγ hδpos).mpr hδ)
  have hint_k := integrableOn_renyiPiece (lam := lam) (γ := γ) (δ := δ) hlam hδ
  obtain ⟨N, σ, hσ, hsign⟩ := choose_tail_const_sign (δ * (γ - 1))
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let R : ℝ → ℝ := fun u ↦ σ * (renyiCoreIntegrand lam γ δ u -
    ∑ k ∈ Finset.range N, renyiPiece lam γ δ k u)
  let φ : ℕ → ℝ → ℝ := fun j u ↦ σ * renyiPiece lam γ δ (j + N) u
  have hR_int : IntegrableOn R (Ioi 0) :=
    (hint_core.sub (integrable_finsetSum _ fun k _ ↦ hint_k k)).const_mul σ
  have hφ_nn (j : ℕ) {u : ℝ} (hu0 : 0 < u) : 0 ≤ φ j u := by
    rw [show φ j u = (σ * ((-1 : ℝ) ^ (j + N) * Ring.choose (δ * (γ - 1)) (j + N))) *
        (u ^ (δ + (δ - 1) / lam - 1) * Real.exp (-δ * u) *
          Real.exp ((δ * γ - ((j + N : ℕ) : ℝ)) * Real.exp (-u))) by
      dsimp only [φ, renyiPiece]; ring]
    exact mul_nonneg (hsign j) (by positivity)
  have hφ_sum (u : ℝ) : HasSum (fun j : ℕ ↦ φ j u) (R u) := by
    simpa only [R, φ, mul_sub] using
      ((hasSum_nat_add_iff' N).mpr (hasSum_renyiPiece lam γ δ u)).mul_left σ
  have hR_nn {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ R u :=
    (hφ_sum u).tsum_eq ▸ tsum_nonneg fun j ↦ hφ_nn j hu
  have hlin_eq : ENNReal.ofReal (∫ u in Ioi 0, R u) =
      ∑' j : ℕ, ENNReal.ofReal (∫ u in Ioi 0, φ j u) := by
    have hae : (fun u ↦ ENNReal.ofReal (R u)) =ᵐ[volume.restrict (Ioi 0)]
        fun u ↦ ∑' j : ℕ, ENNReal.ofReal (φ j u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [← (hφ_sum u).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hφ_nn j hu) (hφ_sum u).summable]
    rw [ofReal_integral_eq_lintegral_ofReal hR_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ hR_nn hu),
      lintegral_congr_ae hae, lintegral_tsum fun j ↦ by dsimp only [φ, renyiPiece]; fun_prop]
    exact tsum_congr fun j ↦ (ofReal_integral_eq_lintegral_ofReal ((hint_k (j + N)).const_mul σ)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ hφ_nn j hu)).symm
  have hφ_int_nn (j : ℕ) : 0 ≤ ∫ u in Ioi 0, φ j u :=
    setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ hφ_nn j hu
  have hsumm_φ : Summable fun j : ℕ ↦ ∫ u in Ioi 0, φ j u :=
    (ENNReal.summable_toReal (hlin_eq ▸ ENNReal.ofReal_ne_top)).congr
      fun j ↦ ENNReal.toReal_ofReal (hφ_int_nn j)
  have htsum_φ : ∑' j : ℕ, ∫ u in Ioi 0, φ j u = ∫ u in Ioi 0, R u := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hφ_int_nn)
        (setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ hR_nn hu),
      ENNReal.ofReal_tsum_of_nonneg hφ_int_nn hsumm_φ, hlin_eq]
  have hφ_unmul (j : ℕ) :
      σ * ∫ u in Ioi 0, φ j u = ∫ u in Ioi 0, renyiPiece lam γ δ (j + N) u := by
    dsimp only [φ]; rw [integral_const_mul, ← mul_assoc, hσ_sq, one_mul]
  have hsumm_all : Summable fun k : ℕ ↦ ∫ u in Ioi 0, renyiPiece lam γ δ k u :=
    (summable_nat_add_iff N).mp ((hsumm_φ.mul_left σ).congr hφ_unmul)
  have htsum_shift : ∑' j : ℕ, ∫ u in Ioi 0, renyiPiece lam γ δ (j + N) u =
      (∫ u in Ioi 0, renyiCoreIntegrand lam γ δ u) -
        ∑ k ∈ Finset.range N, ∫ u in Ioi 0, renyiPiece lam γ δ k u := by
    have hmul := congrArg (σ * ·) htsum_φ
    rw [← tsum_mul_left, tsum_congr hφ_unmul] at hmul; dsimp only [R] at hmul
    rwa [integral_const_mul, integral_sub hint_core (integrable_finsetSum _ fun k _ ↦ hint_k k),
      integral_finsetSum _ fun k _ ↦ hint_k k, ← mul_assoc, hσ_sq, one_mul] at hmul
  exact ⟨hsumm_all, by rw [← hsumm_all.sum_add_tsum_nat_add N, htsum_shift, add_sub_cancel]⟩

/-- Summability of the outer Rényi series for `0 < lam, γ` and `1 / (lam + 1) < δ`. -/
theorem summable_tsum_pgdusIWRenyiInnerTerm {lam γ δ : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hδ : 1 / (lam + 1) < δ) :
    Summable fun k : ℕ ↦ ∑' m : ℕ, pgdusIWRenyiInnerTerm lam γ δ k m :=
  (tsum_integral_renyiPiece hlam hγ hδ).1.congr fun k ↦
    (integral_renyiPiece_eq (γ := γ) hlam hδ k).tsum_eq.symm

/-- Double-series formula for `∫ t, (pgdusIWPDFReal lam θ γ t) ^ δ` (`1 / (lam + 1) < δ`). -/
theorem integral_rpow_pgdusIWPDFReal {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 1 / (lam + 1) < δ) :
    ∫ t : ℝ, (pgdusIWPDFReal lam θ γ t) ^ δ =
      (γ ^ δ * lam ^ (δ - 1) * θ ^ (1 - δ) / (Real.exp 1 - 1) ^ (δ * γ)) *
        pgdusIWRenyiInnerSeries lam γ δ := by
  have hδpos : 0 < δ := lt_trans (one_div_pos.mpr (by linarith)) hδ
  rw [change_var_pgdusIW_rpow_integral hlam hθ hγ hδpos, pgdusIWRenyiInnerSeries_apply,
    ← (tsum_integral_renyiPiece hlam hγ hδ).2]
  exact congrArg _ (tsum_congr fun k ↦ (integral_renyiPiece_eq (γ := γ) hlam hδ k).tsum_eq.symm)

/-- Strict positivity of `∫ t, (pgdusIWPDFReal lam θ γ t) ^ δ` for `1 / (lam + 1) < δ`. -/
theorem integral_rpow_pgdusIWPDFReal_pos {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 1 / (lam + 1) < δ) :
    0 < ∫ t : ℝ, (pgdusIWPDFReal lam θ γ t) ^ δ := by
  have hδpos : 0 < δ := lt_trans (one_div_pos.mpr (by linarith)) hδ
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ Real.rpow_nonneg (pgdusIWPDFReal_nonneg lam θ γ t) δ)
    ((integrable_rpow_pgdusIWPDFReal_iff hlam hθ hγ hδpos).mpr hδ)]
  refine lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)))
    (measure_mono fun t (ht0 : 0 < t) ↦ ?_)
  have he1 := exp_one_sub_one_pos
  have hexp_sub : 0 < Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos _))
  rw [Function.mem_support, pgdusIWPDFReal_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht0, hlam, hθ, hγ⟩ h)]
  exact (Real.rpow_pos_of_pos (by positivity) δ).ne'

/-- Strict positivity of `pgdusIWRenyiInnerSeries lam γ δ` for `1 / (lam + 1) < δ`. -/
theorem pgdusIWRenyiInnerSeries_pos {lam γ δ : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hδ : 1 / (lam + 1) < δ) :
    0 < pgdusIWRenyiInnerSeries lam γ δ := by
  have he1 := exp_one_sub_one_pos
  have hδpos : 0 < δ := lt_trans (one_div_pos.mpr (by linarith)) hδ
  have hpref : 0 < γ ^ δ * lam ^ (δ - 1) / (Real.exp 1 - 1) ^ (δ * γ) := by positivity
  have hpos := integral_rpow_pgdusIWPDFReal_pos hlam zero_lt_one hγ hδ
  rw [integral_rpow_pgdusIWPDFReal hlam zero_lt_one hγ hδ, Real.one_rpow, mul_one] at hpos
  exact pos_of_mul_pos_right hpos hpref.le

/-- Closed-form Rényi differential entropy of `pgdusIWPDFReal lam θ γ` (`1 / (lam + 1) < δ`). -/
theorem renyiDiffEntropy_pgdusIWPDFReal {lam θ γ δ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hδ : 1 / (lam + 1) < δ) (hδ1 : δ ≠ 1) :
    renyiDiffEntropy δ (pgdusIWPDFReal lam θ γ) =
      (δ / (1 - δ)) * Real.log γ - Real.log lam + Real.log θ -
        (δ * γ / (1 - δ)) * Real.log (Real.exp 1 - 1) +
        (1 - δ)⁻¹ * Real.log (pgdusIWRenyiInnerSeries lam γ δ) := by
  have he1 := exp_one_sub_one_pos
  have hS := pgdusIWRenyiInnerSeries_pos hlam hγ hδ
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
  let pref := γ ^ δ * lam ^ (δ - 1) * θ ^ (1 - δ) / (Real.exp 1 - 1) ^ (δ * γ)
  have hpref_pos : 0 < pref := by positivity
  have hlog_pref : Real.log pref = δ * Real.log γ + (δ - 1) * Real.log lam +
      (1 - δ) * Real.log θ - (δ * γ) * Real.log (Real.exp 1 - 1) := by
    dsimp only [pref]
    rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos he1 _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hθ _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hγ _).ne' (Real.rpow_pos_of_pos hlam _).ne',
      Real.log_rpow hγ, Real.log_rpow hlam, Real.log_rpow hθ, Real.log_rpow he1]
  rw [renyiDiffEntropy_of_ne_one hδ1, integral_rpow_pgdusIWPDFReal hlam hθ hγ hδ,
    Real.log_mul hpref_pos.ne' hS.ne', hlog_pref]
  field_simp [h1δ]; ring

/-- Finite-sum reduction of Rényi differential entropy when `δ * (γ - 1) = (N : ℝ)`. -/
theorem renyiDiffEntropy_pgdusIWPDFReal_nat {lam θ γ δ : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ)
    (hδ : 1 / (lam + 1) < δ) (hδ1 : δ ≠ 1) (hN : δ * (γ - 1) = (N : ℝ)) :
    renyiDiffEntropy δ (pgdusIWPDFReal lam θ γ) =
      (δ / (1 - δ)) * Real.log γ - Real.log lam + Real.log θ -
        (δ * γ / (1 - δ)) * Real.log (Real.exp 1 - 1) +
        (1 - δ)⁻¹ * Real.log (∑ k ∈ Finset.range (N + 1), ∑' m : ℕ,
          (-1 : ℝ) ^ k * ((N.choose k : ℕ) : ℝ) *
            ((δ * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
            (Real.Gamma (δ + (δ - 1) / lam) / ((m : ℝ) + δ) ^ (δ + (δ - 1) / lam))) := by
  have hchoose (k : ℕ) : Ring.choose (δ * (γ - 1)) k = ((N.choose k : ℕ) : ℝ) := by
    rw [hN, Ring.choose_natCast]
  rw [renyiDiffEntropy_pgdusIWPDFReal hlam hθ hγ hδ hδ1, pgdusIWRenyiInnerSeries_apply,
    tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
      have hk' : N < k := by have := Finset.mem_range.not.mp hk; omega
      simp [pgdusIWRenyiInnerTerm_apply, hchoose k, Nat.choose_eq_zero_of_lt hk']]
  congr 3
  exact Finset.sum_congr rfl fun k _ ↦ tsum_congr fun m ↦ by
    rw [pgdusIWRenyiInnerTerm_apply, hchoose k]

/-! ### Extropy of `PGDUS-IW(λ, θ, γ)` -/

/-- Differential extropy of a measure `μ` on `ℝ` with respect to Lebesgue measure `volume`:
`J(μ) = -(1 / 2) * ∫ t, ((μ.rnDeriv volume t).toReal) ^ 2 ∂volume`. -/
def extropy (μ : Measure ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ t : ℝ, ((μ.rnDeriv volume t).toReal) ^ 2

private lemma rnDeriv_toReal_ae_eq_of_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) :
    (fun t : ℝ ↦ (μ.rnDeriv volume t).toReal) =ᵐ[volume] f := by
  let g₁ : ℝ → ℝ≥0∞ := μ.rnDeriv volume
  let g₂ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f t)
  have hμ_ac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous volume _
  have hg₁_meas : AEMeasurable g₁ volume := (Measure.measurable_rnDeriv μ volume).aemeasurable
  have hg₂_meas : AEMeasurable g₂ volume := hf_meas.ennreal_ofReal
  have hset : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ t in s, g₁ t ∂volume = ∫⁻ t in s, g₂ t ∂volume := fun s hs ↦ by
    rw [Measure.setLIntegral_rnDeriv hμ_ac s, hμ, withDensity_apply _ hs]
  have hg₁_top : ∫⁻ t, g₁ t ∂volume < ⊤ := by
    rw [← setLIntegral_univ, Measure.setLIntegral_rnDeriv hμ_ac Set.univ, measure_univ]
    exact ENNReal.one_lt_top
  have hg₂_top : ∫⁻ t, g₂ t ∂volume < ⊤ := by
    rw [← setLIntegral_univ, ← hset Set.univ MeasurableSet.univ, setLIntegral_univ]
    exact hg₁_top
  have hle : ∀ {a b : ℝ → ℝ≥0∞}, AEMeasurable a volume → AEMeasurable b volume →
      (∀ s : Set ℝ, MeasurableSet s → ∫⁻ t in s, a t ∂volume = ∫⁻ t in s, b t ∂volume) →
      ∫⁻ t, a t ∂volume < ⊤ → a ≤ᵐ[volume] b := by
    intro a b ha hb hset_eq htop
    let a' := ha.mk a
    let b' := hb.mk b
    have ha' : a =ᵐ[volume] a' := ha.ae_eq_mk
    have hb' : b =ᵐ[volume] b' := hb.ae_eq_mk
    have hset' : ∀ s : Set ℝ, MeasurableSet s →
        ∫⁻ t in s, a' t ∂volume = ∫⁻ t in s, b' t ∂volume := fun s hs ↦ by
      calc ∫⁻ t in s, a' t ∂volume
          = ∫⁻ t in s, a t ∂volume := lintegral_congr_ae (ae_restrict_of_ae ha'.symm)
        _ = ∫⁻ t in s, b t ∂volume := hset_eq s hs
        _ = ∫⁻ t in s, b' t ∂volume := lintegral_congr_ae (ae_restrict_of_ae hb')
    let S : ℕ → Set ℝ := fun n ↦
      {t : ℝ | b' t + ((n : ℝ≥0∞) + 1)⁻¹ ≤ a' t ∧ b' t ≤ (n : ℝ≥0∞)}
    have hSn_null : ∀ n : ℕ, volume (S n) = 0 := fun n ↦ by
      have hSn : MeasurableSet (S n) :=
        (measurableSet_le (hb.measurable_mk.add measurable_const) ha.measurable_mk).inter
          (measurableSet_le hb.measurable_mk measurable_const)
      have hadd : ∫⁻ t in S n, b' t ∂volume + ((n : ℝ≥0∞) + 1)⁻¹ * volume (S n) ≤
          ∫⁻ t in S n, b' t ∂volume := by
        calc ∫⁻ t in S n, b' t ∂volume + ((n : ℝ≥0∞) + 1)⁻¹ * volume (S n)
            = ∫⁻ t in S n, b' t ∂volume + ∫⁻ _ in S n, ((n : ℝ≥0∞) + 1)⁻¹ ∂volume := by
              rw [setLIntegral_const]
          _ = ∫⁻ t in S n, (b' t + ((n : ℝ≥0∞) + 1)⁻¹) ∂volume :=
              (lintegral_add_right _ measurable_const).symm
          _ ≤ ∫⁻ t in S n, a' t ∂volume := setLIntegral_mono' hSn fun t ht ↦ ht.1
          _ = ∫⁻ t in S n, b' t ∂volume := hset' (S n) hSn
      have hfin : ∫⁻ t in S n, b' t ∂volume ≠ ⊤ := by
        have hle_univ : ∫⁻ t in S n, b' t ∂volume ≤ ∫⁻ t, a t ∂volume := by
          rw [← hset' (S n) hSn, lintegral_congr_ae ha']
          exact setLIntegral_le_lintegral (S n) a'
        exact (hle_univ.trans_lt htop).ne
      have hmul_zero : ((n : ℝ≥0∞) + 1)⁻¹ * volume (S n) = 0 := by
        have hle0 : ((n : ℝ≥0∞) + 1)⁻¹ * volume (S n) ≤ 0 := by
          rw [← ENNReal.add_le_add_iff_left hfin, add_zero]
          exact hadd
        exact le_antisymm hle0 zero_le
      have hinv_ne : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by
        rw [ENNReal.inv_ne_zero]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
      exact (mul_eq_zero.mp hmul_zero).resolve_left hinv_ne
    have hsub : {t : ℝ | b' t < a' t} ⊆ ⋃ n : ℕ, S n := by
      intro t ht
      have hb_lt_top : b' t < ⊤ := lt_of_lt_of_le ht le_top
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge (b' t).toReal
      have hb_le : ∀ n, n₁ ≤ n → b' t ≤ (n : ℝ≥0∞) := fun n hn ↦ by
        rw [← ENNReal.ofReal_toReal hb_lt_top.ne]
        exact (ENNReal.ofReal_le_ofReal (hn₁.trans (Nat.cast_le.mpr hn))).trans_eq
          (ENNReal.ofReal_natCast n)
      rcases eq_or_lt_of_le (le_top : a' t ≤ ⊤) with ha_top | ha_lt_top
      · refine Set.mem_iUnion.mpr ⟨n₁, ?_, hb_le n₁ le_rfl⟩
        rw [ha_top]; exact le_top
      · have hd_pos : 0 < (a' t).toReal - (b' t).toReal :=
          sub_pos.mpr ((ENNReal.toReal_lt_toReal hb_lt_top.ne ha_lt_top.ne).mpr ht)
        obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((a' t).toReal - (b' t).toReal)⁻¹
        let n := max n₁ n₂
        refine Set.mem_iUnion.mpr ⟨n, ?_, hb_le n (le_max_left _ _)⟩
        have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ (a' t).toReal - (b' t).toReal := by
          have h1 : ((a' t).toReal - (b' t).toReal)⁻¹ < (n : ℝ) + 1 :=
            hn₂.trans_lt (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right n₁ n₂)) (lt_add_one _))
          exact (inv_le_comm₀ hd_pos (Nat.cast_add_one_pos n)).mp h1.le
        have hsum_le : (b' t).toReal + ((n : ℝ) + 1)⁻¹ ≤ (a' t).toReal := by linarith
        calc b' t + ((n : ℝ≥0∞) + 1)⁻¹
            = ENNReal.ofReal (b' t).toReal + ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
              rw [ENNReal.ofReal_toReal hb_lt_top.ne, ENNReal.ofReal_inv_of_pos (by positivity),
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
          _ = ENNReal.ofReal ((b' t).toReal + ((n : ℝ) + 1)⁻¹) :=
              (ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)).symm
          _ ≤ ENNReal.ofReal (a' t).toReal := ENNReal.ofReal_le_ofReal hsum_le
          _ = a' t := ENNReal.ofReal_toReal ha_lt_top.ne
    have hle' : a' ≤ᵐ[volume] b' :=
      ae_iff.mpr
        (by simpa only [not_le] using measure_mono_null hsub (measure_iUnion_null hSn_null))
    filter_upwards [ha', hb', hle'] with t hat hbt hlt
    rw [hat, hbt]; exact hlt
  have h12 : g₁ ≤ᵐ[volume] g₂ := hle hg₁_meas hg₂_meas hset hg₁_top
  have h21 : g₂ ≤ᵐ[volume] g₁ := hle hg₂_meas hg₁_meas (fun s hs ↦ (hset s hs).symm) hg₂_top
  filter_upwards [h12, h21, hf_nn] with t ht12 ht21 hft
  change (g₁ t).toReal = f t
  rw [le_antisymm ht12 ht21, ENNReal.toReal_ofReal hft]

private lemma local_extropy_eq_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) :
    extropy μ = -(1 / 2 : ℝ) * ∫ t : ℝ, f t ^ 2 := by
  unfold extropy
  have hae := rnDeriv_toReal_ae_eq_of_withDensity hμ hf_meas hf_nn
  rw [integral_congr_ae (hae.mono fun t ht ↦ congrArg (· ^ 2) ht)]

/-- Squared Radon--Nikodym derivative of `pgdusIWMeasure lam θ γ` is Lebesgue integrable. -/
theorem integrable_sq_rnDeriv_pgdusIWMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Integrable (fun t : ℝ ↦ ((pgdusIWMeasure lam θ γ).rnDeriv volume t).toReal ^ 2) volume := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  have hae := rnDeriv_toReal_ae_eq_of_withDensity (pgdusIWMeasure_eq_withDensity hlam hθ hγ)
    (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
    (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ))
  rw [integrable_congr (hae.mono fun t ht ↦ congrArg (· ^ 2) ht),
    show (fun t : ℝ ↦ pgdusIWPDFReal lam θ γ t ^ 2) = fun t ↦ pgdusIWPDFReal lam θ γ t ^ (2 : ℝ)
      from funext fun t ↦ (Real.rpow_two _).symm]
  exact (integrable_rpow_pgdusIWPDFReal_iff hlam hθ hγ (by norm_num)).mpr
    (one_div_add_one_lt_two hlam)

/-- Lebesgue extropy of `pgdusIWMeasure lam θ γ` is always nonpositive. -/
theorem extropy_pgdusIWMeasure_nonpos (lam θ γ : ℝ) :
    extropy (pgdusIWMeasure lam θ γ) ≤ 0 := by
  unfold extropy
  have hnn : 0 ≤ ∫ t : ℝ, ((pgdusIWMeasure lam θ γ).rnDeriv volume t).toReal ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Strict negativity of `extropy (pgdusIWMeasure lam θ γ)` for `0 < lam, θ, γ`. -/
theorem extropy_pgdusIWMeasure_neg {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    extropy (pgdusIWMeasure lam θ γ) < 0 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [local_extropy_eq_of_eq_withDensity (pgdusIWMeasure_eq_withDensity hlam hθ hγ)
    (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
    (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ))]
  have hpos : 0 < ∫ t : ℝ, pgdusIWPDFReal lam θ γ t ^ 2 := by
    simpa only [Real.rpow_two] using
      integral_rpow_pgdusIWPDFReal_pos hlam hθ hγ (one_div_add_one_lt_two hlam)
  linarith

/-- Individual term `(k, m)` in the double-series expansion of `pgdusIWMeasure` extropy. -/
def pgdusIWExtropyTerm (lam γ : ℝ) (k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose (2 * (γ - 1)) k * ((2 * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
    (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam))

/-- Function-level unfolding of `pgdusIWExtropyTerm`. -/
theorem pgdusIWExtropyTerm_def (lam γ : ℝ) (k : ℕ) : pgdusIWExtropyTerm lam γ k = fun m : ℕ ↦
    (-1 : ℝ) ^ k * Ring.choose (2 * (γ - 1)) k * ((2 * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam)) := by
  unfold pgdusIWExtropyTerm; rfl

/-- Pointwise evaluation of `pgdusIWExtropyTerm`. -/
@[simp] theorem pgdusIWExtropyTerm_apply (lam γ : ℝ) (k m : ℕ) :
    pgdusIWExtropyTerm lam γ k m = (-1 : ℝ) ^ k * Ring.choose (2 * (γ - 1)) k *
      ((2 * γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam)) := by
  unfold pgdusIWExtropyTerm; rfl

private lemma pgdusIWRenyiInnerTerm_two_eq {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) (k m : ℕ) :
    pgdusIWRenyiInnerTerm lam γ 2 k m = ((lam + 1) / lam) * pgdusIWExtropyTerm lam γ k m := by
  have hs_pos : 0 < 1 + 1 / lam := by positivity
  have hgam : Real.Gamma (2 + (2 - 1) / lam) = ((lam + 1) / lam) * Real.Gamma (1 + 1 / lam) := by
    rw [show (2 : ℝ) + (2 - 1) / lam = (1 + 1 / lam) + 1 by ring, Real.Gamma_add_one hs_pos.ne',
      show (1 : ℝ) + 1 / lam = (lam + 1) / lam by field_simp [hlam.ne']]
  rw [pgdusIWRenyiInnerTerm_apply, pgdusIWExtropyTerm_apply, hgam,
    show ((m : ℝ) + (2 : ℝ)) ^ ((2 : ℝ) + ((2 : ℝ) - 1) / lam) =
      ((m : ℝ) + 2) ^ (2 + 1 / lam) by norm_num]; ring

/-- Summability of `m ↦ pgdusIWExtropyTerm lam γ k m` for `0 < lam`. -/
theorem summable_pgdusIWExtropyTerm {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) (k : ℕ) :
    Summable (pgdusIWExtropyTerm lam γ k) := by
  have hfac_ne : ((lam + 1) / lam) ≠ 0 := by positivity
  refine ((summable_pgdusIWRenyiInnerTerm (γ := γ) hlam
    (one_div_add_one_lt_two hlam) k).mul_left ((lam + 1) / lam)⁻¹).congr fun m ↦ ?_
  rw [pgdusIWRenyiInnerTerm_two_eq hlam, inv_mul_cancel_left₀ hfac_ne]

/-- Summability of `k ↦ ∑' m, pgdusIWExtropyTerm lam γ k m` for `0 < lam, γ`. -/
theorem summable_tsum_pgdusIWExtropyTerm {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) :
    Summable fun k : ℕ ↦ ∑' m : ℕ, pgdusIWExtropyTerm lam γ k m := by
  have hfac_ne : ((lam + 1) / lam) ≠ 0 := by positivity
  refine ((summable_tsum_pgdusIWRenyiInnerTerm hlam hγ
    (one_div_add_one_lt_two hlam)).mul_left ((lam + 1) / lam)⁻¹).congr fun k ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [pgdusIWRenyiInnerTerm_two_eq hlam, inv_mul_cancel_left₀ hfac_ne]

/-- Double-series expansion of `extropy (pgdusIWMeasure lam θ γ)` for `0 < lam, θ, γ`. -/
theorem extropy_pgdusIWMeasure_eq {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    extropy (pgdusIWMeasure lam θ γ) =
      (-(lam + 1) * γ ^ 2 / (2 * θ * (Real.exp 1 - 1) ^ (2 * γ))) *
        ∑' k : ℕ, ∑' m : ℕ, pgdusIWExtropyTerm lam γ k m := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [local_extropy_eq_of_eq_withDensity (pgdusIWMeasure_eq_withDensity hlam hθ hγ)
      (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
      (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ)),
    show (fun t : ℝ ↦ pgdusIWPDFReal lam θ γ t ^ 2) = fun t ↦ pgdusIWPDFReal lam θ γ t ^ (2 : ℝ)
      from funext fun t ↦ (Real.rpow_two _).symm,
    integral_rpow_pgdusIWPDFReal hlam hθ hγ (one_div_add_one_lt_two hlam),
    pgdusIWRenyiInnerSeries_apply]
  have hseries : ∑' k : ℕ, ∑' m : ℕ, pgdusIWRenyiInnerTerm lam γ 2 k m =
      ((lam + 1) / lam) * ∑' k : ℕ, ∑' m : ℕ, pgdusIWExtropyTerm lam γ k m := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ pgdusIWRenyiInnerTerm_two_eq hlam γ k m
  rw [hseries, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; field_simp [hlam.ne', hθ.ne']

/-- Finite-sum specialization of `extropy (pgdusIWMeasure lam θ (n : ℝ))` for `1 ≤ n`. -/
theorem extropy_pgdusIWMeasure_nat {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    {n : ℕ} (hn : 1 ≤ n) :
    extropy (pgdusIWMeasure lam θ (n : ℝ)) =
      (-(lam + 1) * (n : ℝ) ^ 2 / (2 * θ * (Real.exp 1 - 1) ^ (2 * n))) *
        ∑ k ∈ Finset.range (2 * n - 1), ∑' m : ℕ,
          (-1 : ℝ) ^ k * (((2 * n - 2).choose k : ℕ) : ℝ) *
            ((2 * (n : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
            (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam)) := by
  have hchoose (k : ℕ) :
      Ring.choose (2 * ((n : ℝ) - 1)) k = (((2 * n - 2).choose k : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 * n := by omega
    rw [show (2 : ℝ) * ((n : ℝ) - 1) = ((2 * n - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub h2, Nat.cast_mul]; norm_num; ring, Ring.choose_natCast]
  rw [extropy_pgdusIWMeasure_eq hlam hθ (Nat.cast_pos.mpr hn),
    tsum_eq_sum (s := Finset.range (2 * n - 1)) fun k hk ↦ by
      have hk' : 2 * n - 2 < k := by have := Finset.mem_range.not.mp hk; omega
      simp [pgdusIWExtropyTerm_apply, hchoose k, Nat.choose_eq_zero_of_lt hk']]
  conv_lhs =>
    arg 1; arg 2; rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ tsum_congr fun m ↦ by
    rw [pgdusIWExtropyTerm_apply, hchoose k]

/-! ### Source discrepancy counterexamples -/

/-- Counterexample showing non-integrability at `lam = 1, θ = 1, γ = 1, δ = 1/2`. -/
theorem not_integrable_rpow_pgdusIWPDFReal_half :
    ¬ Integrable (fun t : ℝ ↦ (pgdusIWPDFReal 1 1 1 t) ^ (1 / 2 : ℝ)) volume :=
  not_integrable_rpow_pgdusIWPDFReal_of_le zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num)

/-- Literal paper Rényi inner series with alternating sign `(-1 : ℝ) ^ ((k : ℤ) - 1)`. -/
def pgdusIWRenyiInnerSeriesPaper (lam : ℝ) (γ δ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (δ * (γ - 1) + 1), ∑' m : ℕ,
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (((δ * (γ - 1)).choose k : ℕ) : ℝ) *
      (((δ : ℝ) * (γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma ((δ : ℝ) + ((δ : ℝ) - 1) / lam) /
        ((m : ℝ) + (δ : ℝ)) ^ ((δ : ℝ) + ((δ : ℝ) - 1) / lam))

/-- Unfolding of `pgdusIWRenyiInnerSeriesPaper`. -/
theorem pgdusIWRenyiInnerSeriesPaper_def (lam : ℝ) (γ δ : ℕ) :
    pgdusIWRenyiInnerSeriesPaper lam γ δ = ∑ k ∈ Finset.range (δ * (γ - 1) + 1), ∑' m : ℕ,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (((δ * (γ - 1)).choose k : ℕ) : ℝ) *
        (((δ : ℝ) * (γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
        (Real.Gamma ((δ : ℝ) + ((δ : ℝ) - 1) / lam) /
          ((m : ℝ) + (δ : ℝ)) ^ ((δ : ℝ) + ((δ : ℝ) - 1) / lam)) := by
  unfold pgdusIWRenyiInnerSeriesPaper; rfl

/-- Pointwise evaluation of `pgdusIWRenyiInnerSeriesPaper`. -/
@[simp] theorem pgdusIWRenyiInnerSeriesPaper_apply (lam : ℝ) (γ δ : ℕ) :
    pgdusIWRenyiInnerSeriesPaper lam γ δ = ∑ k ∈ Finset.range (δ * (γ - 1) + 1), ∑' m : ℕ,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (((δ * (γ - 1)).choose k : ℕ) : ℝ) *
        (((δ : ℝ) * (γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
        (Real.Gamma ((δ : ℝ) + ((δ : ℝ) - 1) / lam) /
          ((m : ℝ) + (δ : ℝ)) ^ ((δ : ℝ) + ((δ : ℝ) - 1) / lam)) := by
  unfold pgdusIWRenyiInnerSeriesPaper; rfl

/-- Counterexample showing `pgdusIWRenyiInnerSeriesPaper 1 1 2 < 0` vs positive true series. -/
theorem pgdusIWRenyiInnerSeriesPaper_neg :
    pgdusIWRenyiInnerSeriesPaper 1 1 2 < 0 ∧ 0 < pgdusIWRenyiInnerSeries 1 1 2 ∧
      pgdusIWRenyiInnerSeriesPaper 1 1 2 ≠ pgdusIWRenyiInnerSeries 1 1 2 := by
  have hpos := pgdusIWRenyiInnerSeries_pos zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) / (1 + 1) < 2)
  have hS : pgdusIWRenyiInnerSeries 1 1 2 =
      ∑' m : ℕ, ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.Gamma 3 / ((m : ℝ) + 2) ^ (3 : ℝ)) := by
    rw [pgdusIWRenyiInnerSeries_apply, tsum_eq_single 0 fun k hk ↦ by
      simp only [pgdusIWRenyiInnerTerm_apply, sub_self, mul_zero]
      rw [← Nat.cast_zero (R := ℝ), Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]; simp]
    refine tsum_congr fun m ↦ ?_
    simp only [pgdusIWRenyiInnerTerm_apply, pow_zero, one_mul, sub_self, mul_zero]
    rw [← Nat.cast_zero (R := ℝ), Ring.choose_natCast, Nat.choose_self]; norm_num
  have hP : pgdusIWRenyiInnerSeriesPaper 1 1 2 = -pgdusIWRenyiInnerSeries 1 1 2 := by
    rw [pgdusIWRenyiInnerSeriesPaper_apply, hS, ← tsum_neg]; norm_num [Finset.sum_range_one]
  have hneg : pgdusIWRenyiInnerSeriesPaper 1 1 2 < 0 := by rw [hP]; linarith
  exact ⟨hneg, hpos, ne_of_lt (hneg.trans hpos)⟩

/-- Literal paper extropy series with alternating sign `(-1 : ℝ) ^ ((k : ℤ) - 1)`. -/
def pgdusIWExtropyPaper (lam θ : ℝ) (γ : ℕ) : ℝ :=
  (-(lam + 1) * (γ : ℝ) ^ 2 / (2 * θ * (Real.exp 1 - 1) ^ (2 * γ))) *
    ∑ k ∈ Finset.range (2 * γ - 1), ∑' m : ℕ,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (((2 * (γ - 1)).choose k : ℕ) : ℝ) *
        ((2 * (γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
        (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam))

/-- Unfolding of `pgdusIWExtropyPaper`. -/
theorem pgdusIWExtropyPaper_def (lam θ : ℝ) (γ : ℕ) : pgdusIWExtropyPaper lam θ γ =
    (-(lam + 1) * (γ : ℝ) ^ 2 / (2 * θ * (Real.exp 1 - 1) ^ (2 * γ))) *
      ∑ k ∈ Finset.range (2 * γ - 1), ∑' m : ℕ,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((2 * (γ - 1)).choose k : ℕ) : ℝ) *
          ((2 * (γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
          (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam)) := by
  unfold pgdusIWExtropyPaper; rfl

/-- Pointwise evaluation of `pgdusIWExtropyPaper`. -/
@[simp] theorem pgdusIWExtropyPaper_apply (lam θ : ℝ) (γ : ℕ) : pgdusIWExtropyPaper lam θ γ =
    (-(lam + 1) * (γ : ℝ) ^ 2 / (2 * θ * (Real.exp 1 - 1) ^ (2 * γ))) *
      ∑ k ∈ Finset.range (2 * γ - 1), ∑' m : ℕ,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((2 * (γ - 1)).choose k : ℕ) : ℝ) *
          ((2 * (γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
          (Real.Gamma (1 + 1 / lam) / ((m : ℝ) + 2) ^ (2 + 1 / lam)) := by
  unfold pgdusIWExtropyPaper; rfl

/-- Counterexample showing `0 < pgdusIWExtropyPaper 1 1 1`, contradicting `extropy < 0`. -/
theorem pgdusIWExtropyPaper_pos_ne :
    0 < pgdusIWExtropyPaper 1 1 1 ∧ extropy (pgdusIWMeasure 1 1 1) < 0 ∧
      pgdusIWExtropyPaper 1 1 1 ≠ extropy (pgdusIWMeasure 1 1 1) := by
  have hext_neg := extropy_pgdusIWMeasure_neg zero_lt_one zero_lt_one zero_lt_one
  have hext_eq := extropy_pgdusIWMeasure_nat (n := 1) zero_lt_one zero_lt_one (le_refl 1)
  rw [Nat.cast_one] at hext_eq
  have hP : pgdusIWExtropyPaper 1 1 1 = -extropy (pgdusIWMeasure 1 1 1) := by
    rw [pgdusIWExtropyPaper_apply, hext_eq]; norm_num [Finset.sum_range_one]
    rw [tsum_neg, mul_neg]
  have hpos : 0 < pgdusIWExtropyPaper 1 1 1 := by rw [hP, neg_pos]; exact hext_neg
  exact ⟨hpos, hext_neg, ne_of_gt (hext_neg.trans hpos)⟩

end Papers.arxiv_2504_12307
