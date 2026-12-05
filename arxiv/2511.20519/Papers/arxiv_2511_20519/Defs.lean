module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Bühler, Daniel Hug, Christoph
   Thäle, "High-dimensional limits arising from hyperbolic Poisson k-plane processes",
   arXiv:2511.20519, https://arxiv.org/abs/2511.20519, DOI: https://doi.org/10.1214/26-ecp794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.RealExponentialMoments
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density

/-!
# Definitions and Core Identities for Hyperbolic Poisson $k$-Plane Limits

Defines the admissible dimension-codimension pairs, Lévy measures $\nu_{d,k}$, normalized laws
$Z^*_{d,k} = Z_{d,k} / \sigma_{d,k}$, tail second moment $J(d, k, \varepsilon)$, rescaled Lévy
measures $\widetilde{\nu}_{d,k} = \nu_{d,k} / \sigma_{d,k}^2$, and limiting non-Gaussian
infinitely divisible distributions $\widetilde{Z}^{(b)}$ from `arXiv:2511.20519`.

## Main declarations

* `Papers.arxiv_2511_20519.IsAdmissible`, `Papers.arxiv_2511_20519.sphereArea`: admissible
  pairs $(d, k)$ and Euclidean sphere surface area $\omega_b$.
* `Papers.arxiv_2511_20519.levyDensity`, `Papers.arxiv_2511_20519.levyMeasure`: density and
  Lévy measure $\nu_{d,k}$ (`eq:levy_measure_Z`).
* `Papers.arxiv_2511_20519.sigmaSq`, `Papers.arxiv_2511_20519.sigma`,
  `Papers.arxiv_2511_20519.sigmaSq_eq_gamma`: variance formula (`eq:sigma`).
* `Papers.arxiv_2511_20519.zTriplet`, `Papers.arxiv_2511_20519.zLaw`,
  `Papers.arxiv_2511_20519.nuStar`, `Papers.arxiv_2511_20519.zStarLaw`: laws of $Z_{d,k}$
  and $Z^*_{d,k}$.
* `Papers.arxiv_2511_20519.tailSecondMoment`,
  `Papers.arxiv_2511_20519.tailSecondMoment_eq_one_sub_incompleteBeta`,
  `Papers.arxiv_2511_20519.tailSecondMoment_eq_incompleteBeta`: tail second moment
  $J(d,k,\varepsilon)$ (`eq:J_identity_1`, `eq:J_identity_2`).
* `Papers.arxiv_2511_20519.tildeLevyMeasure`, `Papers.arxiv_2511_20519.tildeZLaw`,
  `Papers.arxiv_2511_20519.levyDensity_div_sigmaSq_eq`: rescaled measures and normalized
  density formula (`eq:representation_f_normalized`).
* `Papers.arxiv_2511_20519.limitLevyDensity`, `Papers.arxiv_2511_20519.limitLevyMeasure`,
  `Papers.arxiv_2511_20519.limitZLaw`,
  `Papers.arxiv_2511_20519.integral_pow_limitLevyMeasure`: limiting Lévy measure
  $\widetilde{\nu}^{(b)}$, law $\widetilde{Z}^{(b)}$, and raw moments $\ge 2$.

## Source correspondence

* `main.tex`:
  * Section 1 (`eq:char_fct_Z`, `eq:levy_measure_Z`, L159–170; L203–225).
  * Section 4 (`L437–471`, `eq:J_identity_1`, `eq:J_identity_2`, `eq:sigma`,
    `eq:representation_f_normalized`, `L696–715`).

## Formalization Notes

None for the definitions and identities recorded here.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Admissible dimension pairs and sphere surface area -/

/-- A pair `(d, k)` of natural numbers is admissible if `1 ≤ k ≤ d - 1` and `2 * k > d + 1`. -/
def IsAdmissible (d k : ℕ) : Prop :=
  1 ≤ k ∧ k < d ∧ d + 1 < 2 * k

theorem isAdmissible_iff (d k : ℕ) :
    IsAdmissible d k ↔ 1 ≤ k ∧ k < d ∧ d + 1 < 2 * k := Iff.rfl

theorem isAdmissible_iff_lt (d k : ℕ) :
    IsAdmissible d k ↔ k < d ∧ d + 1 < 2 * k := by
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨?_, h.1, h.2⟩⟩
  omega

theorem IsAdmissible.one_le_right {d k : ℕ} (h : IsAdmissible d k) : 1 ≤ k := h.1

theorem IsAdmissible.lt {d k : ℕ} (h : IsAdmissible d k) : k < d := h.2.1

theorem IsAdmissible.two_mul_gt {d k : ℕ} (h : IsAdmissible d k) : d + 1 < 2 * k := h.2.2

theorem IsAdmissible.four_le_left {d k : ℕ} (h : IsAdmissible d k) : 4 ≤ d := by
  have := h.2.1; have := h.2.2; omega

theorem IsAdmissible.three_le_right {d k : ℕ} (h : IsAdmissible d k) : 3 ≤ k := by
  have := h.2.1; have := h.2.2; omega

theorem IsAdmissible.one_le_sub {d k : ℕ} (h : IsAdmissible d k) : 1 ≤ d - k := by
  have := h.2.1; omega

theorem IsAdmissible.one_le_two_mul_sub {d k : ℕ} (h : IsAdmissible d k) :
    1 ≤ 2 * k - d - 1 := by
  have := h.2.2; omega

theorem IsAdmissible.sub_pos_real {d k : ℕ} (h : IsAdmissible d k) :
    (0 : ℝ) < (d : ℝ) - (k : ℝ) := by
  have hlt : (k : ℝ) < d := Nat.cast_lt.mpr h.2.1
  linarith

theorem IsAdmissible.two_mul_sub_pos_real {d k : ℕ} (h : IsAdmissible d k) :
    (0 : ℝ) < 2 * (k : ℝ) - (d : ℝ) - 1 := by
  have hcast : ((d + 1 : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_lt.mpr h.2.2
  push_cast at hcast
  linarith

theorem IsAdmissible.sub_one_pos_real {d k : ℕ} (h : IsAdmissible d k) :
    (0 : ℝ) < (k : ℝ) - 1 := by
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast h.three_le_right
  linarith

/-- Concrete non-vacuity witness: `(5, 4)` is an admissible pair. -/
theorem isAdmissible_five_four : IsAdmissible 5 4 := by
  rw [isAdmissible_iff]; decide

/-- Surface area `ω_b = 2 * π^(b/2) / Γ(b/2)` of the unit sphere in `ℝ^b`. -/
def sphereArea (b : ℕ) : ℝ :=
  2 * Real.pi ^ ((b : ℝ) / 2) / Real.Gamma ((b : ℝ) / 2)

/-- Defining formula for `sphereArea`. -/
theorem sphereArea_def (b : ℕ) :
    sphereArea b = 2 * Real.pi ^ ((b : ℝ) / 2) / Real.Gamma ((b : ℝ) / 2) := by
  rw [sphereArea]

/-- Positivity of `sphereArea b` for `1 ≤ b`. -/
theorem sphereArea_pos {b : ℕ} (hb : 1 ≤ b) : 0 < sphereArea b := by
  rw [sphereArea_def]
  have hbpos : (0 : ℝ) < (b : ℝ) / 2 := by positivity
  exact div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos hbpos)

/-! ### Lévy measure `ν_{d,k}` and second moment `σ_{d,k}^2` -/

/-- Density of the Lévy measure `ν_{d,k}` on `(0, 1)`. -/
def levyDensity (d k : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (0 : ℝ) 1)
    (fun x ↦ (sphereArea (d - k) / ((k : ℝ) - 1)) *
      x ^ (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)) *
      (1 - x ^ ((2 : ℝ) / ((k : ℝ) - 1))) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)) x

/-- Defining formula for `levyDensity`. -/
theorem levyDensity_def (d k : ℕ) (x : ℝ) :
    levyDensity d k x =
      Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun x ↦ (sphereArea (d - k) / ((k : ℝ) - 1)) *
          x ^ (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)) *
          (1 - x ^ ((2 : ℝ) / ((k : ℝ) - 1))) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)) x := by
  rw [levyDensity]

theorem levyDensity_of_mem_Ioo {d k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    levyDensity d k x =
      (sphereArea (d - k) / ((k : ℝ) - 1)) *
        x ^ (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)) *
        (1 - x ^ ((2 : ℝ) / ((k : ℝ) - 1))) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1) := by
  rw [levyDensity_def, Set.indicator_of_mem hx]

@[simp]
theorem levyDensity_of_notMem_Ioo {d k : ℕ} {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    levyDensity d k x = 0 := by
  rw [levyDensity_def, Set.indicator_of_notMem hx]

theorem measurable_levyDensity (d k : ℕ) : Measurable (levyDensity d k) := by
  have hfun : levyDensity d k = Set.indicator (Set.Ioo (0 : ℝ) 1)
      (fun x ↦ (sphereArea (d - k) / ((k : ℝ) - 1)) *
        x ^ (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)) *
        (1 - x ^ ((2 : ℝ) / ((k : ℝ) - 1))) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)) := by
    ext x; exact levyDensity_def d k x
  rw [hfun]
  refine Measurable.indicator ?_ measurableSet_Ioo
  fun_prop

theorem levyDensity_nonneg {d k : ℕ} (h : IsAdmissible d k) (x : ℝ) :
    0 ≤ levyDensity d k x := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [levyDensity_of_mem_Ioo hx]
    have hω : 0 < sphereArea (d - k) := sphereArea_pos h.one_le_sub
    have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
    have hxr : x ^ ((2 : ℝ) / ((k : ℝ) - 1)) ≤ 1 :=
      Real.rpow_le_one hx.1.le hx.2.le (by positivity)
    exact mul_nonneg (mul_nonneg (div_pos hω hk1).le (Real.rpow_nonneg hx.1.le _))
      (Real.rpow_nonneg (sub_nonneg.mpr hxr) _)
  · rw [levyDensity_of_notMem_Ioo hx]

theorem levyDensity_pos {d k : ℕ} (h : IsAdmissible d k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < levyDensity d k x := by
  rw [levyDensity_of_mem_Ioo hx]
  have hω : 0 < sphereArea (d - k) := sphereArea_pos h.one_le_sub
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have hxr : x ^ ((2 : ℝ) / ((k : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one hx.1.le hx.2 (by positivity)
  exact mul_pos (mul_pos (div_pos hω hk1) (Real.rpow_pos_of_pos hx.1 _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hxr) _)

/-- The Lévy measure `ν_{d,k}` of `Z_{d,k}` on `ℝ`, concentrated on `(0, 1)`. -/
def levyMeasure (d k : ℕ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (levyDensity d k x))

/-- Defining formula for `levyMeasure`. -/
theorem levyMeasure_def (d k : ℕ) :
    levyMeasure d k = volume.withDensity (fun x ↦ ENNReal.ofReal (levyDensity d k x)) := by
  rw [levyMeasure]

theorem integrable_levyMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d k : ℕ} (h : IsAdmissible d k) {g : ℝ → E} :
    Integrable g (levyMeasure d k) ↔ Integrable (fun x ↦ levyDensity d k x • g x) volume := by
  rw [levyMeasure_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_levyDensity d k).aemeasurable (ae_of_all _ (levyDensity_nonneg h))

theorem integral_levyMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d k : ℕ} (h : IsAdmissible d k) (g : ℝ → E) :
    ∫ x, g x ∂levyMeasure d k = ∫ x, levyDensity d k x • g x := by
  rw [levyMeasure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_levyDensity d k).aemeasurable (ae_of_all _ (levyDensity_nonneg h)) g

theorem levyMeasure_compl_Ioo (d k : ℕ) :
    levyMeasure d k (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [levyMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun x hx ↦ ?_
  simp [levyDensity_of_notMem_Ioo hx]

theorem ae_mem_Ioo_levyMeasure (d k : ℕ) :
    ∀ᵐ x ∂levyMeasure d k, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  exact levyMeasure_compl_Ioo d k

@[simp]
theorem levyMeasure_singleton_zero (d k : ℕ) :
    levyMeasure d k {0} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (levyMeasure_compl_Ioo d k)
  simp only [Set.mem_singleton_iff] at hx
  simp [hx]

theorem levyMeasure_abs_gt_one (d k : ℕ) :
    levyMeasure d k {x : ℝ | 1 < |x|} = 0 := by
  refine measure_mono_null (fun x (hx : 1 < |x|) ↦ ?_) (levyMeasure_compl_Ioo d k)
  simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
  intro hx0
  rw [abs_of_pos hx0] at hx
  exact hx.le

private lemma subst_sq_mul_levyDensity {d k : ℕ} (h : IsAdmissible d k) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let β : ℝ := ((k : ℝ) - 1) / 2
    |β * u ^ (β - 1)| • ((u ^ β) ^ 2 * levyDensity d k (u ^ β)) =
      (sphereArea (d - k) / 2) *
        (u ^ ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 - 1) *
          (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)) := by
  intro β
  have hu0 : 0 < u := hu.1
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have hβ : 0 < β := by dsimp [β]; positivity
  have hmem : u ^ β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu.2 hβ⟩
  rw [levyDensity_of_mem_Ioo hmem, smul_eq_mul,
    abs_of_pos (mul_pos hβ (Real.rpow_pos_of_pos hu0 _))]
  have hpow1 : (u ^ β) ^ (2 : ℕ) = u ^ (β * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_cast
  have hpow2 : (u ^ β) ^ ((2 : ℝ) / ((k : ℝ) - 1)) = u := by
    rw [← Real.rpow_mul hu0.le]
    have hexp : β * ((2 : ℝ) / ((k : ℝ) - 1)) = 1 := by
      dsimp [β]; field_simp [hk1.ne']
    rw [hexp, Real.rpow_one]
  have hpow3 : (u ^ β) ^ (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)) =
      u ^ (β * (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1))) :=
    (Real.rpow_mul hu0.le _ _).symm
  rw [hpow1, hpow2, hpow3]
  have hcomb : u ^ (β - 1) * (u ^ (β * 2) * u ^ (β * (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)))) =
      u ^ ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 - 1) := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
    congr 1
    dsimp [β]
    field_simp [hk1.ne']
    ring
  calc β * u ^ (β - 1) *
        (u ^ (β * 2) * (sphereArea (d - k) / ((k : ℝ) - 1) *
          u ^ (β * (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1))) *
          (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)))
      = (β * (sphereArea (d - k) / ((k : ℝ) - 1))) *
          (u ^ (β - 1) * (u ^ (β * 2) * u ^ (β * (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1))))) *
          (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1) := by ring
    _ = (sphereArea (d - k) / 2) *
          (u ^ ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 - 1) *
            (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)) := by
        rw [hcomb]
        have hcoeff : β * (sphereArea (d - k) / ((k : ℝ) - 1)) = sphereArea (d - k) / 2 := by
          dsimp [β]; field_simp [hk1.ne']
        rw [hcoeff]; ring

private lemma image_rpow_Ioo_tail {β a : ℝ} (hβ : 0 < β) (ha0 : 0 ≤ a) :
    (fun u : ℝ ↦ u ^ β) '' Set.Ioo (a ^ β⁻¹) 1 = Set.Ioo a 1 := by
  ext x
  constructor
  · rintro ⟨u, ⟨hau, hu1⟩, rfl⟩
    have hu0 : 0 ≤ u := (Real.rpow_nonneg ha0 _).trans hau.le
    refine ⟨?_, Real.rpow_lt_one hu0 hu1 hβ⟩
    calc a = (a ^ β⁻¹) ^ β := by
            rw [← Real.rpow_mul ha0, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
      _ < u ^ β := Real.rpow_lt_rpow (Real.rpow_nonneg ha0 _) hau hβ
  · rintro ⟨hax, hx1⟩
    have hx0 : 0 < x := ha0.trans_lt hax
    refine ⟨x ^ β⁻¹, ⟨?_, Real.rpow_lt_one hx0.le hx1 (inv_pos.mpr hβ)⟩, ?_⟩
    · exact Real.rpow_lt_rpow ha0 hax (inv_pos.mpr hβ)
    · dsimp only
      rw [← Real.rpow_mul hx0.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]

private lemma integrableOn_Ioo_sq_mul_levyDensity_tail {d k : ℕ} (h : IsAdmissible d k)
    {a : ℝ} (ha0 : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * levyDensity d k x) (Set.Ioo a 1) volume := by
  let β : ℝ := ((k : ℝ) - 1) / 2
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have hβ : 0 < β := by dsimp [β]; positivity
  rw [← image_rpow_Ioo_tail hβ ha0,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (Real.hasDerivAt_rpow_const
        (Or.inl ((Real.rpow_nonneg ha0 _).trans_lt hu.1).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn hβ.ne').mono fun u hu ↦ (Real.rpow_nonneg ha0 _).trans hu.1.le)]
  have hsub : Set.Ioo (a ^ β⁻¹) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (Real.rpow_nonneg ha0 _) le_rfl
  have hker : IntegrableOn (fun u : ℝ ↦ (sphereArea (d - k) / 2) *
      (u ^ ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 - 1) *
        (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1))) (Set.Ioo (0 : ℝ) 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith [h.two_mul_sub_pos_real], by linarith [h.sub_pos_real]⟩).const_mul _
  refine (hker.mono_set hsub).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  exact (subst_sq_mul_levyDensity h (hsub hu)).symm

private lemma integral_Ioo_sq_mul_levyDensity_tail {d k : ℕ} (h : IsAdmissible d k)
    {a : ℝ} (ha0 : 0 ≤ a) :
    ∫ x in Set.Ioo a 1, x ^ 2 * levyDensity d k x =
      (sphereArea (d - k) / 2) *
        ∫ u in Set.Ioo (a ^ ((2 : ℝ) / ((k : ℝ) - 1))) 1,
          u ^ ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 - 1) *
            (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1) := by
  let β : ℝ := ((k : ℝ) - 1) / 2
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβinv : β⁻¹ = (2 : ℝ) / ((k : ℝ) - 1) := by dsimp [β]; field_simp [hk1.ne']
  rw [← hβinv, ← image_rpow_Ioo_tail hβ ha0,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (Real.hasDerivAt_rpow_const
        (Or.inl ((Real.rpow_nonneg ha0 _).trans_lt hu.1).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn hβ.ne').mono fun u hu ↦ (Real.rpow_nonneg ha0 _).trans hu.1.le),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨(Real.rpow_nonneg ha0 _).trans_lt hu.1, hu.2⟩
  exact subst_sq_mul_levyDensity h hu01

theorem integrable_sq_levyMeasure {d k : ℕ} (h : IsAdmissible d k) :
    Integrable (fun x : ℝ ↦ x ^ 2) (levyMeasure d k) := by
  rw [integrable_levyMeasure_iff h]
  have hIoo := integrableOn_Ioo_sq_mul_levyDensity_tail h (a := 0) le_rfl
  rw [← integrableOn_univ]
  have hcompl : IntegrableOn (fun x ↦ levyDensity d k x • x ^ 2)
      (Set.Ioo (0 : ℝ) 1)ᶜ volume := by
    refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo.compl
    simp [levyDensity_of_notMem_Ioo hx]
  have hIoo' : IntegrableOn (fun x : ℝ ↦ levyDensity d k x • x ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    hIoo.congr_fun (fun x _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_Ioo
  rw [← Set.union_compl_self (Set.Ioo (0 : ℝ) 1)]
  exact hIoo'.union hcompl

theorem integral_sq_levyMeasure_eq_beta {d k : ℕ} (h : IsAdmissible d k) :
    ∫ x, x ^ 2 ∂levyMeasure d k =
      (sphereArea (d - k) / 2) *
        ProbabilityTheory.beta ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) (((d : ℝ) - (k : ℝ)) / 2) := by
  rw [integral_levyMeasure_eq h]
  have hset : ∫ x : ℝ, levyDensity d k x • x ^ 2 =
      ∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * levyDensity d k x := by
    rw [← setIntegral_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) 1),
      setIntegral_union disjoint_compl_right measurableSet_Ioo.compl]
    · have hz : ∫ x in (Set.Ioo (0 : ℝ) 1)ᶜ, levyDensity d k x • x ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [levyDensity_of_notMem_Ioo hx]
      rw [hz, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [smul_eq_mul, mul_comm]
    · exact (integrableOn_Ioo_sq_mul_levyDensity_tail h (a := 0) le_rfl).congr_fun
        (fun x _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_Ioo
    · refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo.compl
      simp [levyDensity_of_notMem_Ioo hx]
  rw [hset, integral_Ioo_sq_mul_levyDensity_tail h (a := 0) le_rfl]
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have h0pow : (0 : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) = 0 :=
    Real.zero_rpow (by positivity)
  rw [h0pow, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow
      (by linarith [h.two_mul_sub_pos_real]) (by linarith [h.sub_pos_real])]

theorem isLevyMeasure_levyMeasure {d k : ℕ} (h : IsAdmissible d k) :
    IsLevyMeasure (levyMeasure d k) := by
  refine ⟨levyMeasure_singleton_zero d k, ?_⟩
  have hint := integrable_sq_levyMeasure h
  have hle : ∫⁻ x : ℝ, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂levyMeasure d k ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂levyMeasure d k := by
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hfin : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂levyMeasure d k < ⊤ := by
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) = fun x : ℝ ↦ ‖x ^ 2‖ₑ := by
      ext x; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact hint.2
  exact hle.trans_lt hfin

/-! ### Variance `σ_{d,k}^2` and standard deviation `σ_{d,k}` -/

/-- Variance `σ_{d,k}^2 = ∫ x^2 ν_{d,k}(dx)` of `Z_{d,k}`. -/
def sigmaSq (d k : ℕ) : ℝ :=
  ∫ x, x ^ 2 ∂levyMeasure d k

/-- Defining formula for `sigmaSq`. -/
theorem sigmaSq_def (d k : ℕ) :
    sigmaSq d k = ∫ x, x ^ 2 ∂levyMeasure d k := by
  rw [sigmaSq]

/-- Beta-function formula for `σ_{d,k}^2` (`eq:sigma`). -/
theorem sigmaSq_eq_beta {d k : ℕ} (h : IsAdmissible d k) :
    sigmaSq d k = (sphereArea (d - k) / 2) *
      ProbabilityTheory.beta ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) (((d : ℝ) - (k : ℝ)) / 2) := by
  rw [sigmaSq_def]; exact integral_sq_levyMeasure_eq_beta h

/-- Gamma-function formula for `σ_{d,k}^2` (`eq:sigma`):
`σ_{d,k}^2 = π^((d-k)/2) * Γ((2k - d - 1)/2) / Γ((k - 1)/2)`. -/
theorem sigmaSq_eq_gamma {d k : ℕ} (h : IsAdmissible d k) :
    sigmaSq d k = Real.pi ^ (((d : ℝ) - (k : ℝ)) / 2) *
      Real.Gamma ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) / Real.Gamma (((k : ℝ) - 1) / 2) := by
  rw [sigmaSq_eq_beta h, sphereArea_def, ProbabilityTheory.beta]
  have hbpos : (0 : ℝ) < (d : ℝ) - (k : ℝ) := h.sub_pos_real
  have hΓdk : Real.Gamma (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsub : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub h.lt.le
  have hsum : (2 * (k : ℝ) - (d : ℝ) - 1) / 2 + ((d : ℝ) - (k : ℝ)) / 2 =
      ((k : ℝ) - 1) / 2 := by ring
  rw [hsub, hsum]
  field_simp [hΓdk]

theorem sigmaSq_pos {d k : ℕ} (h : IsAdmissible d k) : 0 < sigmaSq d k := by
  rw [sigmaSq_eq_gamma h]
  have h1 : 0 < Real.pi ^ (((d : ℝ) - (k : ℝ)) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2 : 0 < Real.Gamma ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [h.two_mul_sub_pos_real])
  have h3 : 0 < Real.Gamma (((k : ℝ) - 1) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [h.sub_one_pos_real])
  exact div_pos (mul_pos h1 h2) h3

/-- Standard deviation `σ_{d,k} = √(σ_{d,k}^2)` of `Z_{d,k}`. -/
def sigma (d k : ℕ) : ℝ := Real.sqrt (sigmaSq d k)

/-- Defining formula for `sigma`. -/
theorem sigma_def (d k : ℕ) : sigma d k = Real.sqrt (sigmaSq d k) := by
  rw [sigma]

@[simp]
theorem sigma_sq {d k : ℕ} (h : IsAdmissible d k) : sigma d k ^ 2 = sigmaSq d k := by
  rw [sigma_def]; exact Real.sq_sqrt (sigmaSq_pos h).le

theorem sigma_pos {d k : ℕ} (h : IsAdmissible d k) : 0 < sigma d k := by
  rw [sigma_def]; exact Real.sqrt_pos.mpr (sigmaSq_pos h)

theorem sigmaSq_five_four_pos : 0 < sigmaSq 5 4 := sigmaSq_pos isAdmissible_five_four

theorem sigma_five_four_pos : 0 < sigma 5 4 := sigma_pos isAdmissible_five_four

/-! ### Kolmogorov triplet bridge and the laws `Z_{d,k}`, `Z^*_{d,k}`, `Z̃_{d,k}`, `Z̃^{(b)}` -/

/-- For a Lévy measure `ν` on `ℝ` with finite second moment, construct the `RealLevyTriplet`
whose characteristic function has Kolmogorov representation `exp (∫ (e^{itx} - 1 - itx) ν(dx))`. -/
def kolmogorovTriplet (ν : Measure ℝ) (hν : IsLevyMeasure ν) : RealLevyTriplet where
  drift := - ∫ x in {y : ℝ | 1 < |y|}, x ∂ν
  var := 0
  var_nonneg := le_rfl
  levyMeasure := ν
  isLevyMeasure := hν

theorem kolmogorovTriplet_drift (ν : Measure ℝ) (hν : IsLevyMeasure ν) :
    (kolmogorovTriplet ν hν).drift = - ∫ x in {y : ℝ | 1 < |y|}, x ∂ν := by
  rw [kolmogorovTriplet]

theorem kolmogorovTriplet_var (ν : Measure ℝ) (hν : IsLevyMeasure ν) :
    (kolmogorovTriplet ν hν).var = 0 := by
  rw [kolmogorovTriplet]

theorem kolmogorovTriplet_levyMeasure (ν : Measure ℝ) (hν : IsLevyMeasure ν) :
    (kolmogorovTriplet ν hν).levyMeasure = ν := by
  rw [kolmogorovTriplet]

theorem integrable_cexp_sub_one_sub_id_of_sq {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) (t : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ν := by
  have hbig_meas : MeasurableSet {y : ℝ | 1 < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hx_big : IntegrableOn (fun x : ℝ ↦ x) {y : ℝ | 1 < |y|} ν := by
    refine hsq.integrableOn.mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hbig_meas] with x (hx : 1 < |x|)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs x, abs_nonneg x]
  have hind : Integrable (fun x : ℝ ↦
      ((t * Set.indicator {y : ℝ | 1 < |y|} id x : ℝ) : ℂ) * Complex.I) ν :=
    ((hx_big.integrable_indicator hbig_meas).const_mul t).ofReal.mul_const Complex.I
  have hker := integrable_realLevyKernel hν t
  refine (hker.sub hind).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [realLevyKernel_def, mul_comm x t]
  by_cases hx : |x| ≤ 1
  · have hmem : x ∈ {y : ℝ | |y| ≤ 1} := hx
    have hnot : x ∉ {y : ℝ | 1 < |y|} := not_lt.mpr hx
    simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
  · have hnot : x ∉ {y : ℝ | |y| ≤ 1} := hx
    have hmem : x ∈ {y : ℝ | 1 < |y|} := not_le.mp hx
    simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]

theorem realLevyExponent_kolmogorovTriplet {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) (t : ℝ) :
    realLevyExponent (kolmogorovTriplet ν hν) t =
      ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ∂ν := by
  have hbig_meas : MeasurableSet {y : ℝ | 1 < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hx_big : IntegrableOn (fun x : ℝ ↦ x) {y : ℝ | 1 < |y|} ν := by
    refine hsq.integrableOn.mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hbig_meas] with x (hx : 1 < |x|)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs x, abs_nonneg x]
  have hind : Integrable (fun x : ℝ ↦
      ((t * Set.indicator {y : ℝ | 1 < |y|} (fun x ↦ x) x : ℝ) : ℂ) * Complex.I) ν :=
    ((hx_big.integrable_indicator hbig_meas).const_mul t).ofReal.mul_const Complex.I
  have hker := integrable_realLevyKernel hν t
  rw [realLevyExponent_def, kolmogorovTriplet_drift, kolmogorovTriplet_var,
    kolmogorovTriplet_levyMeasure]
  have h0 : (((0 : ℝ) * t ^ 2 / 2 : ℝ) : ℂ) = 0 := by norm_num
  rw [h0, sub_zero, ← integral_indicator hbig_meas]
  have hcast : (((-∫ x : ℝ, Set.indicator {y : ℝ | 1 < |y|} (fun x ↦ x) x ∂ν) * t : ℝ) : ℂ) *
        Complex.I =
      - ∫ x : ℝ, ((t * Set.indicator {y : ℝ | 1 < |y|} (fun x ↦ x) x : ℝ) : ℂ) *
        Complex.I ∂ν := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]
    push_cast; ring
  rw [hcast, neg_add_eq_sub, ← integral_sub hker hind]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [realLevyKernel_def, mul_comm x t]
  by_cases hx : |x| ≤ 1
  · have hmem : x ∈ {y : ℝ | |y| ≤ 1} := hx
    have hnot : x ∉ {y : ℝ | 1 < |y|} := not_lt.mpr hx
    simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
  · have hnot : x ∉ {y : ℝ | |y| ≤ 1} := hx
    have hmem : x ∈ {y : ℝ | 1 < |y|} := not_le.mp hx
    simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]

/-- Real Lévy triplet `(0, 0, ν_{d,k})` of `Z_{d,k}`. -/
def zTriplet (d k : ℕ) (h : IsAdmissible d k) : RealLevyTriplet where
  drift := 0
  var := 0
  var_nonneg := le_rfl
  levyMeasure := levyMeasure d k
  isLevyMeasure := isLevyMeasure_levyMeasure h

@[simp]
theorem zTriplet_drift (d k : ℕ) (h : IsAdmissible d k) : (zTriplet d k h).drift = 0 := by
  rw [zTriplet]

@[simp]
theorem zTriplet_var (d k : ℕ) (h : IsAdmissible d k) : (zTriplet d k h).var = 0 := by
  rw [zTriplet]

@[simp]
theorem zTriplet_levyMeasure (d k : ℕ) (h : IsAdmissible d k) :
    (zTriplet d k h).levyMeasure = levyMeasure d k := by
  rw [zTriplet]

/-- The infinitely divisible probability law of `Z_{d,k}`. -/
def zLaw (d k : ℕ) (h : IsAdmissible d k) : Measure ℝ :=
  realLevyMeasure (zTriplet d k h)

theorem zLaw_def (d k : ℕ) (h : IsAdmissible d k) :
    zLaw d k h = realLevyMeasure (zTriplet d k h) := by
  rw [zLaw]

instance isProbabilityMeasure_zLaw (d k : ℕ) (h : IsAdmissible d k) :
    IsProbabilityMeasure (zLaw d k h) := by
  rw [zLaw_def]; infer_instance

theorem isInfinitelyDivisible_zLaw (d k : ℕ) (h : IsAdmissible d k) :
    IsInfinitelyDivisible (zLaw d k h) := by
  rw [zLaw_def]
  exact isInfinitelyDivisible_realLevyMeasure (zTriplet d k h)

theorem charFun_zLaw {d k : ℕ} (h : IsAdmissible d k) (t : ℝ) :
    charFun (zLaw d k h) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂levyMeasure d k) := by
  rw [zLaw_def, charFun_realLevyMeasure]
  congr 1
  have htr : zTriplet d k h =
      kolmogorovTriplet (levyMeasure d k) (isLevyMeasure_levyMeasure h) := by
    ext : 1
    · rw [zTriplet_drift, kolmogorovTriplet_drift,
        Measure.restrict_eq_zero.mpr (levyMeasure_abs_gt_one d k), integral_zero_measure, neg_zero]
    · rfl
    · rfl
  rw [htr]
  exact realLevyExponent_kolmogorovTriplet (isLevyMeasure_levyMeasure h)
    (integrable_sq_levyMeasure h) t

private lemma measurable_div_sigma (d k : ℕ) : Measurable (fun x : ℝ ↦ x / sigma d k) := by
  fun_prop

/-- Normalized Lévy measure `ν^*_{d,k}(A) = ν_{d,k}(σ_{d,k} A)`. -/
def nuStar (d k : ℕ) : Measure ℝ :=
  (levyMeasure d k).map (fun x ↦ x / sigma d k)

theorem nuStar_def (d k : ℕ) :
    nuStar d k = (levyMeasure d k).map (fun x ↦ x / sigma d k) := by
  rw [nuStar]

theorem nuStar_apply {d k : ℕ} (h : IsAdmissible d k) {A : Set ℝ} (hA : MeasurableSet A) :
    nuStar d k A = levyMeasure d k ((fun y ↦ sigma d k * y) '' A) := by
  rw [nuStar_def, Measure.map_apply (measurable_div_sigma d k) hA]
  congr 1
  ext x
  have hσ : sigma d k ≠ 0 := (sigma_pos h).ne'
  constructor
  · intro hx
    refine ⟨x / sigma d k, hx, by field_simp [hσ]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_div_cancel_left₀ _ hσ] using hy

theorem nuStar_compl_Ioi_zero (d k : ℕ) (h : IsAdmissible d k) :
    nuStar d k (Set.Ioi (0 : ℝ))ᶜ = 0 := by
  rw [nuStar_def, Measure.map_apply (measurable_div_sigma d k) measurableSet_Ioi.compl]
  refine measure_mono_null (fun x hx ↦ ?_) (levyMeasure_compl_Ioo d k)
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi, not_lt, Set.mem_Ioo,
    not_and] at hx ⊢
  intro hx0
  exact absurd (div_pos hx0 (sigma_pos h)) (not_lt.mpr hx)

theorem ae_pos_nuStar {d k : ℕ} (h : IsAdmissible d k) :
    ∀ᵐ x ∂nuStar d k, 0 < x := by
  rw [ae_iff]
  exact nuStar_compl_Ioi_zero d k h

@[simp]
theorem nuStar_singleton_zero {d k : ℕ} (h : IsAdmissible d k) :
    nuStar d k {0} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (nuStar_compl_Ioi_zero d k h)
  simp only [Set.mem_singleton_iff] at hx
  simp [hx]

theorem integrable_sq_nuStar {d k : ℕ} (h : IsAdmissible d k) :
    Integrable (fun x : ℝ ↦ x ^ 2) (nuStar d k) := by
  rw [nuStar_def,
    integrable_map_measure (by fun_prop) (measurable_div_sigma d k).aemeasurable]
  simpa [Function.comp_def, div_pow] using (integrable_sq_levyMeasure h).div_const (sigma d k ^ 2)

theorem integral_sq_nuStar {d k : ℕ} (h : IsAdmissible d k) :
    ∫ x, x ^ 2 ∂nuStar d k = 1 := by
  rw [nuStar_def, integral_map (measurable_div_sigma d k).aemeasurable (by fun_prop)]
  simp_rw [div_pow]
  rw [integral_div, ← sigmaSq_def, sigma_sq h, div_self (sigmaSq_pos h).ne']

theorem isLevyMeasure_nuStar {d k : ℕ} (h : IsAdmissible d k) :
    IsLevyMeasure (nuStar d k) := by
  refine ⟨nuStar_singleton_zero h, ?_⟩
  have hint := integrable_sq_nuStar h
  have hle : ∫⁻ x : ℝ, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂nuStar d k ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂nuStar d k := by
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hfin : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂nuStar d k < ⊤ := by
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) = fun x : ℝ ↦ ‖x ^ 2‖ₑ := by
      ext x; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact hint.2
  exact hle.trans_lt hfin

/-- The variance-normalized probability law of `Z^*_{d,k} = Z_{d,k} / σ_{d,k}`. -/
def zStarLaw (d k : ℕ) (h : IsAdmissible d k) : Measure ℝ :=
  (zLaw d k h).map (fun x ↦ x / sigma d k)

theorem zStarLaw_def (d k : ℕ) (h : IsAdmissible d k) :
    zStarLaw d k h = (zLaw d k h).map (fun x ↦ x / sigma d k) := by
  rw [zStarLaw]

instance isProbabilityMeasure_zStarLaw (d k : ℕ) (h : IsAdmissible d k) :
    IsProbabilityMeasure (zStarLaw d k h) := by
  rw [zStarLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_div_sigma d k).aemeasurable).mpr inferInstance

theorem charFun_zStarLaw {d k : ℕ} (h : IsAdmissible d k) (t : ℝ) :
    charFun (zStarLaw d k h) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂nuStar d k) := by
  rw [zStarLaw_def, charFun_apply_real,
    integral_map (measurable_div_sigma d k).aemeasurable (by fun_prop)]
  have harg : ∀ x : ℝ, (t : ℂ) * ((x / sigma d k : ℝ) : ℂ) * Complex.I =
      (((t / sigma d k : ℝ) : ℂ) * (x : ℂ) * Complex.I) := fun x ↦ by
    push_cast; ring
  simp_rw [harg, ← charFun_apply_real, charFun_zLaw h (t / sigma d k)]
  congr 1
  rw [nuStar_def, integral_map (measurable_div_sigma d k).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hmul : t / sigma d k * x = t * (x / sigma d k) := by ring
  rw [hmul]

/-! ### Tail second moment `J(d, k, ε)` and incomplete Beta identities -/

/-- Tail second moment `J(d, k, ε) = ∫_{|x| > ε} x^2 ν^*_{d,k}(dx)`. -/
def tailSecondMoment (d k : ℕ) (ε : ℝ) : ℝ :=
  ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂nuStar d k

theorem tailSecondMoment_def (d k : ℕ) (ε : ℝ) :
    tailSecondMoment d k ε = ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂nuStar d k := by
  rw [tailSecondMoment]

theorem tailSecondMoment_eq_integral_Ioi {d k : ℕ} (h : IsAdmissible d k) {ε : ℝ} :
    tailSecondMoment d k ε = ∫ x in Set.Ioi ε, x ^ 2 ∂nuStar d k := by
  rw [tailSecondMoment_def]
  refine setIntegral_congr_set ?_
  filter_upwards [ae_pos_nuStar h] with x hx
  simp [abs_of_pos hx]

theorem tailSecondMoment_nonneg (d k : ℕ) (ε : ℝ) : 0 ≤ tailSecondMoment d k ε := by
  rw [tailSecondMoment_def]
  exact setIntegral_nonneg (isOpen_lt continuous_const continuous_abs).measurableSet
    fun _ _ ↦ sq_nonneg _

theorem tailSecondMoment_le_one {d k : ℕ} (h : IsAdmissible d k) (ε : ℝ) :
    tailSecondMoment d k ε ≤ 1 := by
  rw [tailSecondMoment_def, ← integral_sq_nuStar h]
  exact setIntegral_le_integral (integrable_sq_nuStar h) (ae_of_all _ fun _ ↦ sq_nonneg _)

theorem tailSecondMoment_eq_zero_of_one_le_sigma_mul {d k : ℕ} (h : IsAdmissible d k) {ε : ℝ}
    (hle : 1 ≤ sigma d k * ε) :
    tailSecondMoment d k ε = 0 := by
  rw [tailSecondMoment_eq_integral_Ioi h]
  have hnull : nuStar d k (Set.Ioi ε) = 0 := by
    rw [nuStar_apply h measurableSet_Ioi]
    refine measure_mono_null (fun x hx ↦ ?_) (levyMeasure_compl_Ioo d k)
    rcases hx with ⟨y, hy, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
    intro _
    exact hle.trans (mul_le_mul_of_nonneg_left hy.le (sigma_pos h).le)
  rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]

private lemma tailSecondMoment_eq_integral_beta_kernel {d k : ℕ} (h : IsAdmissible d k)
    {ε : ℝ} (hε : 0 < ε) :
    tailSecondMoment d k ε =
      (∫ u in Set.Ioo ((sigma d k * ε) ^ ((2 : ℝ) / ((k : ℝ) - 1))) 1,
          u ^ ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 - 1) *
            (1 - u) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1)) /
        ProbabilityTheory.beta ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) (((d : ℝ) - (k : ℝ)) / 2) := by
  have hσ : 0 < sigma d k := sigma_pos h
  have hε' : 0 ≤ sigma d k * ε := mul_nonneg hσ.le hε.le
  rw [tailSecondMoment_eq_integral_Ioi h, nuStar_def,
    setIntegral_map measurableSet_Ioi
      (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable
      (measurable_div_sigma d k).aemeasurable]
  have hpre : (fun x ↦ x / sigma d k) ⁻¹' Set.Ioi ε = Set.Ioi (sigma d k * ε) := by
    ext x; simp [lt_div_iff₀ hσ, mul_comm]
  rw [hpre]
  have hlevy_int : ∫ x in Set.Ioi (sigma d k * ε), (x / sigma d k) ^ 2 ∂levyMeasure d k =
      (sigmaSq d k)⁻¹ * ∫ x in Set.Ioo (sigma d k * ε) 1, x ^ 2 * levyDensity d k x := by
    have hae_set : Set.Ioi (sigma d k * ε) =ᵐ[levyMeasure d k] Set.Ioo (sigma d k * ε) 1 := by
      filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx
      simp [hx.2]
    rw [setIntegral_congr_set hae_set, levyMeasure_def, restrict_withDensity measurableSet_Ioo,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_levyDensity d k).aemeasurable.restrict
        (ae_of_all _ (levyDensity_nonneg h))]
    simp_rw [smul_eq_mul, div_pow, ← sigma_sq h, ← mul_div_assoc, integral_div]
    have hcomm : ∫ x in Set.Ioo (sigma d k * ε) 1, levyDensity d k x * x ^ 2 =
        ∫ x in Set.Ioo (sigma d k * ε) 1, x ^ 2 * levyDensity d k x :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
    rw [hcomm, div_eq_inv_mul]
  rw [hlevy_int, integral_Ioo_sq_mul_levyDensity_tail h hε', sigmaSq_eq_beta h]
  have hω : sphereArea (d - k) ≠ 0 := (sphereArea_pos h.one_le_sub).ne'
  have hB : ProbabilityTheory.beta ((2 * (k : ℝ) - (d : ℝ) - 1) / 2)
      (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by linarith [h.two_mul_sub_pos_real])
      (by linarith [h.sub_pos_real])).ne'
  field_simp [hω, hB]

/-- Identity (`eq:J_identity_1`): for `ε > 0`,
`J(d, k, ε) = 1 - I((2k - d - 1)/2, (d - k)/2; (σ_{d,k} * ε)^{2/(k - 1)})`. -/
theorem tailSecondMoment_eq_one_sub_incompleteBeta {d k : ℕ} (h : IsAdmissible d k)
    {ε : ℝ} (hε : 0 < ε) :
    tailSecondMoment d k ε =
      1 - TauCeti.regularizedIncompleteBeta
        ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) (((d : ℝ) - (k : ℝ)) / 2)
        ((sigma d k * ε) ^ ((2 : ℝ) / ((k : ℝ) - 1))) := by
  have hσ : 0 < sigma d k := sigma_pos h
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have ha : 0 < (2 * (k : ℝ) - (d : ℝ) - 1) / 2 := by linarith [h.two_mul_sub_pos_real]
  have hb : 0 < ((d : ℝ) - (k : ℝ)) / 2 := by linarith [h.sub_pos_real]
  by_cases hle : sigma d k * ε ≤ 1
  · rw [tailSecondMoment_eq_integral_beta_kernel h hε,
      TauCeti.integral_Ioo_rpow_one_sub_rpow_tail_eq ha hb
        (Real.rpow_nonneg (mul_nonneg hσ.le hε.le) _)]
    have hB : ProbabilityTheory.beta ((2 * (k : ℝ) - (d : ℝ) - 1) / 2)
        (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos ha hb).ne'
    field_simp [hB]
  · have hge : 1 ≤ sigma d k * ε := (not_le.mp hle).le
    rw [tailSecondMoment_eq_zero_of_one_le_sigma_mul h hge,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb
        (Real.one_le_rpow hge (by positivity)), sub_self]

/-- Identity (`eq:J_identity_2`): for `ε > 0`,
`J(d, k, ε) = I((d - k)/2, (2k - d - 1)/2; 1 - (σ_{d,k} * ε)^{2/(k - 1)})`. -/
theorem tailSecondMoment_eq_incompleteBeta {d k : ℕ} (h : IsAdmissible d k)
    {ε : ℝ} (hε : 0 < ε) :
    tailSecondMoment d k ε =
      TauCeti.regularizedIncompleteBeta
        (((d : ℝ) - (k : ℝ)) / 2) ((2 * (k : ℝ) - (d : ℝ) - 1) / 2)
        (1 - (sigma d k * ε) ^ ((2 : ℝ) / ((k : ℝ) - 1))) := by
  have ha : 0 < (2 * (k : ℝ) - (d : ℝ) - 1) / 2 := by linarith [h.two_mul_sub_pos_real]
  have hb : 0 < ((d : ℝ) - (k : ℝ)) / 2 := by linarith [h.sub_pos_real]
  rw [tailSecondMoment_eq_one_sub_incompleteBeta h hε,
    TauCeti.regularizedIncompleteBeta_symm hb ha, sub_sub_cancel]

/-! ### Rescaled Lévy measure `ν_{d,k} / σ_{d,k}^2` and limiting law `Z̃^{(b)}` -/

/-- Rescaled Lévy measure `ν̃_{d,k} = ν_{d,k} / σ_{d,k}^2`. -/
def tildeLevyMeasure (d k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (sigmaSq d k)⁻¹ • levyMeasure d k

theorem tildeLevyMeasure_def (d k : ℕ) :
    tildeLevyMeasure d k = ENNReal.ofReal (sigmaSq d k)⁻¹ • levyMeasure d k := by
  rw [tildeLevyMeasure]

theorem tildeLevyMeasure_eq_withDensity {d k : ℕ} (h : IsAdmissible d k) :
    tildeLevyMeasure d k =
      volume.withDensity (fun x ↦ ENNReal.ofReal (levyDensity d k x / sigmaSq d k)) := by
  rw [tildeLevyMeasure_def, levyMeasure_def]
  have hwd : (ENNReal.ofReal (sigmaSq d k)⁻¹ •
        volume.withDensity fun x ↦ ENNReal.ofReal (levyDensity d k x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaSq d k)⁻¹ *
        ENNReal.ofReal (levyDensity d k x)) :=
    (withDensity_smul (μ := volume) (ENNReal.ofReal (sigmaSq d k)⁻¹)
      (ENNReal.measurable_ofReal.comp (measurable_levyDensity d k))).symm
  rw [hwd]
  congr 1
  ext x
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sigmaSq_pos h).le), div_eq_inv_mul]

theorem tildeLevyMeasure_compl_Ioo (d k : ℕ) :
    tildeLevyMeasure d k (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [tildeLevyMeasure_def, smul_apply, smul_eq_mul, levyMeasure_compl_Ioo, mul_zero]

theorem tildeLevyMeasure_abs_gt_one (d k : ℕ) :
    tildeLevyMeasure d k {x : ℝ | 1 < |x|} = 0 := by
  rw [tildeLevyMeasure_def, smul_apply, smul_eq_mul, levyMeasure_abs_gt_one, mul_zero]

@[simp]
theorem tildeLevyMeasure_singleton_zero (d k : ℕ) :
    tildeLevyMeasure d k {0} = 0 := by
  rw [tildeLevyMeasure_def, smul_apply, smul_eq_mul, levyMeasure_singleton_zero, mul_zero]

theorem integrable_sq_tildeLevyMeasure {d k : ℕ} (h : IsAdmissible d k) :
    Integrable (fun x : ℝ ↦ x ^ 2) (tildeLevyMeasure d k) := by
  rw [tildeLevyMeasure_def]
  exact (integrable_sq_levyMeasure h).smul_measure ENNReal.ofReal_ne_top

theorem integral_sq_tildeLevyMeasure {d k : ℕ} (h : IsAdmissible d k) :
    ∫ x, x ^ 2 ∂tildeLevyMeasure d k = 1 := by
  rw [tildeLevyMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sigmaSq_pos h).le),
    smul_eq_mul, ← sigmaSq_def, inv_mul_cancel₀ (sigmaSq_pos h).ne']

theorem isLevyMeasure_tildeLevyMeasure {d k : ℕ} (h : IsAdmissible d k) :
    IsLevyMeasure (tildeLevyMeasure d k) := by
  rw [tildeLevyMeasure_def]
  refine ⟨by rw [smul_apply, smul_eq_mul, levyMeasure_singleton_zero, mul_zero], ?_⟩
  rw [lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isLevyMeasure_levyMeasure h).2

/-- Normalized density formula (`eq:representation_f_normalized`) for `x ∈ (0, 1)`. -/
theorem levyDensity_div_sigmaSq_eq {d k : ℕ} (h : IsAdmissible d k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    levyDensity d k x / sigmaSq d k =
      (2 / ((k : ℝ) - 1)) * x ^ (-1 - ((d : ℝ) - 1) / ((k : ℝ) - 1)) *
        (1 - x ^ ((2 : ℝ) / ((k : ℝ) - 1))) ^ (((d : ℝ) - (k : ℝ)) / 2 - 1) *
        (Real.Gamma ((2 * (k : ℝ) - (d : ℝ) - 1) / 2 + ((d : ℝ) - (k : ℝ)) / 2) /
          (Real.Gamma ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) *
            Real.Gamma (((d : ℝ) - (k : ℝ)) / 2))) := by
  rw [levyDensity_of_mem_Ioo hx, sigmaSq_eq_gamma h, sphereArea_def]
  have hsub : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub h.lt.le
  have hsum : (2 * (k : ℝ) - (d : ℝ) - 1) / 2 + ((d : ℝ) - (k : ℝ)) / 2 =
      ((k : ℝ) - 1) / 2 := by ring
  have hk1 : (k : ℝ) - 1 ≠ 0 := h.sub_one_pos_real.ne'
  have hpi : Real.pi ^ (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hG1 : Real.Gamma ((2 * (k : ℝ) - (d : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [h.two_mul_sub_pos_real])).ne'
  have hG2 : Real.Gamma (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [h.sub_pos_real])).ne'
  have hG3 : Real.Gamma (((k : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [h.sub_one_pos_real])).ne'
  rw [hsub, hsum]
  field_simp [hk1, hpi, hG1, hG2, hG3]

/-- Tail second moment of `tildeLevyMeasure d k` for `ε > 0` (`main.tex:713`). -/
theorem integral_sq_gt_tildeLevyMeasure_eq_incompleteBeta {d k : ℕ} (h : IsAdmissible d k)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂tildeLevyMeasure d k =
      TauCeti.regularizedIncompleteBeta
        (((d : ℝ) - (k : ℝ)) / 2) ((2 * (k : ℝ) - (d : ℝ) - 1) / 2)
        (1 - ε ^ ((2 : ℝ) / ((k : ℝ) - 1))) := by
  have hk1 : 0 < (k : ℝ) - 1 := h.sub_one_pos_real
  have ha : 0 < (2 * (k : ℝ) - (d : ℝ) - 1) / 2 := by linarith [h.two_mul_sub_pos_real]
  have hb : 0 < ((d : ℝ) - (k : ℝ)) / 2 := by linarith [h.sub_pos_real]
  have hae : ∀ᵐ x ∂tildeLevyMeasure d k, 0 < x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (tildeLevyMeasure_compl_Ioo d k)
    simp only [Set.mem_compl_iff, not_lt, Set.mem_Ioo, not_and] at hx ⊢
    exact fun hx0 ↦ absurd hx0 hx.not_gt
  have hset : ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂tildeLevyMeasure d k =
      ∫ x in Set.Ioi ε, x ^ 2 ∂tildeLevyMeasure d k := by
    refine setIntegral_congr_set ?_
    filter_upwards [hae] with x hx
    simp [abs_of_pos hx]
  rw [hset]
  by_cases hle : ε ≤ 1
  · have hae_Ioo : ∀ᵐ x ∂tildeLevyMeasure d k, x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact tildeLevyMeasure_compl_Ioo d k
    have hae_set : Set.Ioi ε =ᵐ[tildeLevyMeasure d k] Set.Ioo ε 1 := by
      filter_upwards [hae_Ioo] with x hx
      simp [hx.2]
    have hsmul : ∫ x in Set.Ioi ε, x ^ 2 ∂tildeLevyMeasure d k =
        (sigmaSq d k)⁻¹ * ∫ x in Set.Ioo ε 1, x ^ 2 * levyDensity d k x := by
      rw [setIntegral_congr_set hae_set, tildeLevyMeasure_eq_withDensity h,
        restrict_withDensity measurableSet_Ioo,
        TauCeti.Probability.integral_withDensity_ofReal
          ((measurable_levyDensity d k).div_const _).aemeasurable.restrict
          (ae_of_all _ fun x ↦ div_nonneg (levyDensity_nonneg h x) (sigmaSq_pos h).le)]
      simp_rw [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
    rw [hsmul, integral_Ioo_sq_mul_levyDensity_tail h hε.le, sigmaSq_eq_beta h,
      TauCeti.integral_Ioo_rpow_one_sub_rpow_tail_eq ha hb (Real.rpow_nonneg hε.le _),
      TauCeti.regularizedIncompleteBeta_symm hb ha, sub_sub_cancel]
    have hω : sphereArea (d - k) ≠ 0 := (sphereArea_pos h.one_le_sub).ne'
    have hB : ProbabilityTheory.beta ((2 * (k : ℝ) - (d : ℝ) - 1) / 2)
        (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos ha hb).ne'
    field_simp [hω, hB]
  · have hge : 1 ≤ ε := (not_le.mp hle).le
    have hnull : tildeLevyMeasure d k (Set.Ioi ε) = 0 := by
      refine measure_mono_null (fun x (hx : ε < x) ↦ ?_) (tildeLevyMeasure_compl_Ioo d k)
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
      intro _; linarith
    rw [Measure.restrict_eq_zero.mpr hnull]
    simp only [integral_zero_measure]
    have h1 : 1 - ε ^ ((2 : ℝ) / ((k : ℝ) - 1)) ≤ 0 := by
      linarith [Real.one_le_rpow hge (by positivity : (0 : ℝ) ≤ 2 / ((k : ℝ) - 1))]
    exact (TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hb.ne' _ h1).symm

/-- Real Lévy triplet `(0, 0, ν̃_{d,k})` of `Z̃_{d,k}`. -/
def tildeZTriplet (d k : ℕ) (h : IsAdmissible d k) : RealLevyTriplet where
  drift := 0
  var := 0
  var_nonneg := le_rfl
  levyMeasure := tildeLevyMeasure d k
  isLevyMeasure := isLevyMeasure_tildeLevyMeasure h

@[simp]
theorem tildeZTriplet_drift (d k : ℕ) (h : IsAdmissible d k) :
    (tildeZTriplet d k h).drift = 0 := by
  rw [tildeZTriplet]

@[simp]
theorem tildeZTriplet_var (d k : ℕ) (h : IsAdmissible d k) :
    (tildeZTriplet d k h).var = 0 := by
  rw [tildeZTriplet]

@[simp]
theorem tildeZTriplet_levyMeasure (d k : ℕ) (h : IsAdmissible d k) :
    (tildeZTriplet d k h).levyMeasure = tildeLevyMeasure d k := by
  rw [tildeZTriplet]

/-- The rescaled infinitely divisible probability law of `Z̃_{d,k}`. -/
def tildeZLaw (d k : ℕ) (h : IsAdmissible d k) : Measure ℝ :=
  realLevyMeasure (tildeZTriplet d k h)

theorem tildeZLaw_def (d k : ℕ) (h : IsAdmissible d k) :
    tildeZLaw d k h = realLevyMeasure (tildeZTriplet d k h) := by
  rw [tildeZLaw]

instance isProbabilityMeasure_tildeZLaw (d k : ℕ) (h : IsAdmissible d k) :
    IsProbabilityMeasure (tildeZLaw d k h) := by
  rw [tildeZLaw_def]; infer_instance

theorem charFun_tildeZLaw {d k : ℕ} (h : IsAdmissible d k) (t : ℝ) :
    charFun (tildeZLaw d k h) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂tildeLevyMeasure d k) := by
  rw [tildeZLaw_def, charFun_realLevyMeasure]
  congr 1
  have htr : tildeZTriplet d k h =
      kolmogorovTriplet (tildeLevyMeasure d k) (isLevyMeasure_tildeLevyMeasure h) := by
    ext : 1
    · rw [tildeZTriplet_drift, kolmogorovTriplet_drift,
        Measure.restrict_eq_zero.mpr (tildeLevyMeasure_abs_gt_one d k),
        integral_zero_measure, neg_zero]
    · rfl
    · rfl
  rw [htr]
  exact realLevyExponent_kolmogorovTriplet (isLevyMeasure_tildeLevyMeasure h)
    (integrable_sq_tildeLevyMeasure h) t

/-- Density of the limiting Lévy measure `ν̃^{(b)}` on `(0, 1)`. -/
def limitLevyDensity (b : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (0 : ℝ) 1)
    (fun x ↦ (Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-2 : ℝ) *
      (-Real.log x) ^ (((b : ℝ) - 2) / 2)) x

theorem limitLevyDensity_def (b : ℕ) (x : ℝ) :
    limitLevyDensity b x =
      Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun x ↦ (Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-2 : ℝ) *
          (-Real.log x) ^ (((b : ℝ) - 2) / 2)) x := by
  rw [limitLevyDensity]

theorem limitLevyDensity_of_mem_Ioo {b : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    limitLevyDensity b x =
      (Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-2 : ℝ) * (-Real.log x) ^ (((b : ℝ) - 2) / 2) := by
  rw [limitLevyDensity_def, Set.indicator_of_mem hx]

@[simp]
theorem limitLevyDensity_of_notMem_Ioo {b : ℕ} {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    limitLevyDensity b x = 0 := by
  rw [limitLevyDensity_def, Set.indicator_of_notMem hx]

theorem measurable_limitLevyDensity (b : ℕ) : Measurable (limitLevyDensity b) := by
  have hfun : limitLevyDensity b = Set.indicator (Set.Ioo (0 : ℝ) 1)
      (fun x ↦ (Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-2 : ℝ) *
        (-Real.log x) ^ (((b : ℝ) - 2) / 2)) := by
    ext x; exact limitLevyDensity_def b x
  rw [hfun]
  refine Measurable.indicator ?_ measurableSet_Ioo
  fun_prop

theorem limitLevyDensity_nonneg {b : ℕ} (hb : 1 ≤ b) (x : ℝ) :
    0 ≤ limitLevyDensity b x := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [limitLevyDensity_of_mem_Ioo hx]
    have hbpos : (0 : ℝ) < (b : ℝ) / 2 := by positivity
    have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hbpos).le)
      (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg hlog _)
  · rw [limitLevyDensity_of_notMem_Ioo hx]

theorem limitLevyDensity_pos {b : ℕ} (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < limitLevyDensity b x := by
  rw [limitLevyDensity_of_mem_Ioo hx]
  have hbpos : (0 : ℝ) < (b : ℝ) / 2 := by positivity
  have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  exact mul_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hbpos))
    (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlog _)

/-- Limiting Lévy measure `ν̃^{(b)}` on `ℝ`, concentrated on `(0, 1)`. -/
def limitLevyMeasure (b : ℕ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (limitLevyDensity b x))

theorem limitLevyMeasure_def (b : ℕ) :
    limitLevyMeasure b = volume.withDensity (fun x ↦ ENNReal.ofReal (limitLevyDensity b x)) := by
  rw [limitLevyMeasure]

theorem integrable_limitLevyMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℕ} (hb : 1 ≤ b) {g : ℝ → E} :
    Integrable g (limitLevyMeasure b) ↔ Integrable (fun x ↦ limitLevyDensity b x • g x) volume := by
  rw [limitLevyMeasure_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_limitLevyDensity b).aemeasurable (ae_of_all _ (limitLevyDensity_nonneg hb))

theorem integral_limitLevyMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℕ} (hb : 1 ≤ b) (g : ℝ → E) :
    ∫ x, g x ∂limitLevyMeasure b = ∫ x, limitLevyDensity b x • g x := by
  rw [limitLevyMeasure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_limitLevyDensity b).aemeasurable (ae_of_all _ (limitLevyDensity_nonneg hb)) g

theorem limitLevyMeasure_compl_Ioo (b : ℕ) :
    limitLevyMeasure b (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [limitLevyMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun x hx ↦ ?_
  simp [limitLevyDensity_of_notMem_Ioo hx]

theorem ae_mem_Ioo_limitLevyMeasure (b : ℕ) :
    ∀ᵐ x ∂limitLevyMeasure b, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  exact limitLevyMeasure_compl_Ioo b

@[simp]
theorem limitLevyMeasure_singleton_zero (b : ℕ) :
    limitLevyMeasure b {0} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (limitLevyMeasure_compl_Ioo b)
  simp only [Set.mem_singleton_iff] at hx
  simp [hx]

theorem limitLevyMeasure_abs_gt_one (b : ℕ) :
    limitLevyMeasure b {x : ℝ | 1 < |x|} = 0 := by
  refine measure_mono_null (fun x (hx : 1 < |x|) ↦ ?_) (limitLevyMeasure_compl_Ioo b)
  simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
  intro hx0
  rw [abs_of_pos hx0] at hx
  exact hx.le

theorem real_integrableOn_rpow_mul_neg_log_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (-Real.log t) ^ (α - 1)) (Set.Ioo 0 1) volume := by
  have hc := (Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc (z := (p : ℂ)) (α := (α : ℂ))
    (by simpa) (by simpa)).mono_set Ioo_subset_Ioc_self
  refine hc.re.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  have e1 : ((t : ℂ) ^ ((p : ℂ) - 1)) = ((t ^ (p - 1) : ℝ) : ℂ) := by
    rw [show ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow ht.1.le]
  have e2 : (((-Real.log t : ℝ) : ℂ) ^ ((α : ℂ) - 1)) =
      (((-Real.log t) ^ (α - 1) : ℝ) : ℂ) := by
    rw [show ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hlog]
  dsimp only
  rw [RCLike.re_to_complex, e1, e2, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem real_integral_Ioo_rpow_mul_neg_log_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (p - 1) * (-Real.log t) ^ (α - 1) =
      Real.Gamma α * p ^ (-α) := by
  have hc := Complex.integral_Ioc_cpow_mul_neg_log_cpow (z := (p : ℂ)) (α := (α : ℂ))
    (by simpa) (by simpa)
  have hint := Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc (z := (p : ℂ)) (α := (α : ℂ))
    (by simpa) (by simpa)
  have hre := congrArg Complex.re hc
  rw [← RCLike.re_to_complex, ← integral_re hint, integral_Ioc_eq_integral_Ioo] at hre
  have hL : ∫ t in Set.Ioo (0 : ℝ) 1,
      RCLike.re ((t : ℂ) ^ ((p : ℂ) - 1) * ((-Real.log t : ℝ) : ℂ) ^ ((α : ℂ) - 1)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (p - 1) * (-Real.log t) ^ (α - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have e1 : ((t : ℂ) ^ ((p : ℂ) - 1)) = ((t ^ (p - 1) : ℝ) : ℂ) := by
      rw [show ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow ht.1.le]
    have e2 : (((-Real.log t : ℝ) : ℂ) ^ ((α : ℂ) - 1)) =
        (((-Real.log t) ^ (α - 1) : ℝ) : ℂ) := by
      rw [show ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow hlog]
    rw [RCLike.re_to_complex, e1, e2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR : (Complex.Gamma (α : ℂ) * (p : ℂ) ^ (-(α : ℂ))).re = Real.Gamma α * p ^ (-α) := by
    rw [Complex.Gamma_ofReal, show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hp.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hL, hre, hR]

theorem integrable_pow_limitLevyMeasure {b m : ℕ} (hb : 1 ≤ b) (hm : 2 ≤ m) :
    Integrable (fun x : ℝ ↦ x ^ m) (limitLevyMeasure b) := by
  rw [integrable_limitLevyMeasure_iff hb]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb2 : (0 : ℝ) < (b : ℝ) / 2 := by positivity
  have hIoo : IntegrableOn
      (fun x : ℝ ↦ (Real.Gamma ((b : ℝ) / 2))⁻¹ * (x ^ (((m : ℝ) - 1) - 1) *
        (-Real.log x) ^ ((b : ℝ) / 2 - 1))) (Set.Ioo 0 1) volume :=
    (real_integrableOn_rpow_mul_neg_log_rpow hm1 hb2).const_mul (Real.Gamma ((b : ℝ) / 2))⁻¹
  have hIoo' : IntegrableOn (fun x : ℝ ↦ limitLevyDensity b x • x ^ m)
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine hIoo.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [limitLevyDensity_of_mem_Ioo hx, smul_eq_mul]
    have hpow : x ^ (-2 : ℝ) * x ^ m = x ^ (((m : ℝ) - 1) - 1) := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx.1]
      congr 1; ring
    calc (Real.Gamma ((b : ℝ) / 2))⁻¹ *
          (x ^ (((m : ℝ) - 1) - 1) * (-Real.log x) ^ ((b : ℝ) / 2 - 1))
        = (Real.Gamma ((b : ℝ) / 2))⁻¹ * (x ^ (-2 : ℝ) * x ^ m) *
            (-Real.log x) ^ (((b : ℝ) - 2) / 2) := by
          rw [hpow]; ring_nf
      _ = ((Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-2 : ℝ) *
            (-Real.log x) ^ (((b : ℝ) - 2) / 2)) * x ^ m := by ring
  have hcompl : IntegrableOn (fun x : ℝ ↦ limitLevyDensity b x • x ^ m)
      (Set.Ioo (0 : ℝ) 1)ᶜ volume := by
    refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo.compl
    simp [limitLevyDensity_of_notMem_Ioo hx]
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) 1)]
  exact hIoo'.union hcompl

theorem integral_pow_limitLevyMeasure {b m : ℕ} (hb : 1 ≤ b) (hm : 2 ≤ m) :
    ∫ x, x ^ m ∂limitLevyMeasure b = (1 / ((m : ℝ) - 1)) ^ ((b : ℝ) / 2) := by
  rw [integral_limitLevyMeasure_eq hb]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb2 : (0 : ℝ) < (b : ℝ) / 2 := by positivity
  have hint_vol : Integrable (fun x : ℝ ↦ limitLevyDensity b x • x ^ m) volume :=
    (integrable_limitLevyMeasure_iff hb).mp (integrable_pow_limitLevyMeasure hb hm)
  rw [← setIntegral_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) 1),
    setIntegral_union disjoint_compl_right measurableSet_Ioo.compl
      hint_vol.integrableOn hint_vol.integrableOn]
  have hz : ∫ x in (Set.Ioo (0 : ℝ) 1)ᶜ, limitLevyDensity b x • x ^ m = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [limitLevyDensity_of_notMem_Ioo hx]
  rw [hz, add_zero]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, limitLevyDensity b x • x ^ m =
      (Real.Gamma ((b : ℝ) / 2))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (((m : ℝ) - 1) - 1) * (-Real.log x) ^ ((b : ℝ) / 2 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [limitLevyDensity_of_mem_Ioo hx, smul_eq_mul]
    have hpow : x ^ (-2 : ℝ) * x ^ m = x ^ (((m : ℝ) - 1) - 1) := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx.1]
      congr 1; ring
    calc ((Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-2 : ℝ) *
          (-Real.log x) ^ (((b : ℝ) - 2) / 2)) * x ^ m
        = (Real.Gamma ((b : ℝ) / 2))⁻¹ *
            ((x ^ (-2 : ℝ) * x ^ m) * (-Real.log x) ^ (((b : ℝ) - 2) / 2)) := by ring
      _ = (Real.Gamma ((b : ℝ) / 2))⁻¹ *
            (x ^ (((m : ℝ) - 1) - 1) * (-Real.log x) ^ ((b : ℝ) / 2 - 1)) := by
          rw [hpow]; ring_nf
  rw [hcongr, real_integral_Ioo_rpow_mul_neg_log_rpow hm1 hb2]
  have hΓ : Real.Gamma ((b : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb2).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hΓ, one_mul, Real.rpow_neg hm1.le, one_div,
    Real.inv_rpow hm1.le]

theorem integrable_sq_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b) :
    Integrable (fun x : ℝ ↦ x ^ 2) (limitLevyMeasure b) :=
  integrable_pow_limitLevyMeasure hb (le_refl 2)

@[simp]
theorem integral_sq_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b) :
    ∫ x, x ^ 2 ∂limitLevyMeasure b = 1 := by
  have h := integral_pow_limitLevyMeasure hb (le_refl 2)
  norm_num at h
  exact h

theorem isLevyMeasure_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b) :
    IsLevyMeasure (limitLevyMeasure b) := by
  refine ⟨limitLevyMeasure_singleton_zero b, ?_⟩
  have hint := integrable_sq_limitLevyMeasure hb
  have hle : ∫⁻ x : ℝ, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂limitLevyMeasure b ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂limitLevyMeasure b := by
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hfin : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂limitLevyMeasure b < ⊤ := by
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) = fun x : ℝ ↦ ‖x ^ 2‖ₑ := by
      ext x; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact hint.2
  exact hle.trans_lt hfin

/-- Real Lévy triplet `(0, 0, ν̃^{(b)})` of the limiting random variable `Z̃^{(b)}`. -/
def limitZTriplet (b : ℕ) (hb : 1 ≤ b) : RealLevyTriplet where
  drift := 0
  var := 0
  var_nonneg := le_rfl
  levyMeasure := limitLevyMeasure b
  isLevyMeasure := isLevyMeasure_limitLevyMeasure hb

@[simp]
theorem limitZTriplet_drift (b : ℕ) (hb : 1 ≤ b) : (limitZTriplet b hb).drift = 0 := by
  rw [limitZTriplet]

@[simp]
theorem limitZTriplet_var (b : ℕ) (hb : 1 ≤ b) : (limitZTriplet b hb).var = 0 := by
  rw [limitZTriplet]

@[simp]
theorem limitZTriplet_levyMeasure (b : ℕ) (hb : 1 ≤ b) :
    (limitZTriplet b hb).levyMeasure = limitLevyMeasure b := by
  rw [limitZTriplet]

/-- Limiting non-Gaussian infinitely divisible law of `Z̃^{(b)}`. -/
def limitZLaw (b : ℕ) (hb : 1 ≤ b) : Measure ℝ :=
  realLevyMeasure (limitZTriplet b hb)

theorem limitZLaw_def (b : ℕ) (hb : 1 ≤ b) :
    limitZLaw b hb = realLevyMeasure (limitZTriplet b hb) := by
  rw [limitZLaw]

instance isProbabilityMeasure_limitZLaw (b : ℕ) (hb : 1 ≤ b) :
    IsProbabilityMeasure (limitZLaw b hb) := by
  rw [limitZLaw_def]; infer_instance

theorem isInfinitelyDivisible_limitZLaw (b : ℕ) (hb : 1 ≤ b) :
    IsInfinitelyDivisible (limitZLaw b hb) := by
  rw [limitZLaw_def]
  exact isInfinitelyDivisible_realLevyMeasure (limitZTriplet b hb)

theorem charFun_limitZLaw {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    charFun (limitZLaw b hb) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂limitLevyMeasure b) := by
  rw [limitZLaw_def, charFun_realLevyMeasure]
  congr 1
  have htr : limitZTriplet b hb =
      kolmogorovTriplet (limitLevyMeasure b) (isLevyMeasure_limitLevyMeasure hb) := by
    ext : 1
    · rw [limitZTriplet_drift, kolmogorovTriplet_drift,
        Measure.restrict_eq_zero.mpr (limitLevyMeasure_abs_gt_one b),
        integral_zero_measure, neg_zero]
    · rfl
    · rfl
  rw [htr]
  exact realLevyExponent_kolmogorovTriplet (isLevyMeasure_limitLevyMeasure hb)
    (integrable_sq_limitLevyMeasure hb) t

end Papers.arxiv_2511_20519
