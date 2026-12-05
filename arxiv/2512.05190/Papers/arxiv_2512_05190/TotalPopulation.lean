module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_05190.BellmanHarrisMoments

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Total Population Mass and Long-Time Convergence

Formalization of the Feller total population mass PDE, its time-dependent Laplace transform and
exact compound Poisson–exponential / Bessel density solution, and the long-time convergence of the
mean-rescaled total population mass to the stationary Bellman–Harris law from Farshid Jafarpour,
"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"
(`arXiv:2512.05190v2`).

## Source correspondence

- `main.tex`, Section 3.3 (`\label{eq:MRD}` Eq. 26,
  `\label{eq:tot_pop_mass}` Eq. 27, Eqs. 28–31).
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

public section

/-! ### Total Population Mass Laplace Transform -/

/-- Time-dependent Laplace transform `\tilde p(x, t) = \exp(-x e^t / (1 + (e^t - 1) x \sigma^2))`
of the Feller total population mass `M_t`. -/
noncomputable def massLaplace (σ x t : ℝ) : ℝ :=
  Real.exp (-x * Real.exp t / (1 + (Real.exp t - 1) * x * σ ^ 2))

@[simp]
lemma massLaplace_apply (σ x t : ℝ) :
    massLaplace σ x t = Real.exp (-x * Real.exp t / (1 + (Real.exp t - 1) * x * σ ^ 2)) := by
  unfold massLaplace; rfl

/-- Initial condition `\tilde p(x, 0) = e^{-x}` corresponding to unit initial mass. -/
theorem massLaplace_zero (σ x : ℝ) : massLaplace σ x 0 = Real.exp (-x) := by
  simp [massLaplace_apply]

/-- Characteristic first-order PDE `∂_t \tilde p + (x^2 \sigma^2 - x) ∂_x \tilde p = 0` satisfied
by `massLaplace`. -/
theorem massLaplace_pde {σ x t : ℝ} (hden : 1 + (Real.exp t - 1) * x * σ ^ 2 ≠ 0) :
    deriv (fun s ↦ massLaplace σ x s) t +
      (x ^ 2 * σ ^ 2 - x) * deriv (fun y ↦ massLaplace σ y t) x = 0 := by
  have hdt : HasDerivAt (fun s ↦ massLaplace σ x s)
      (Real.exp (-x * Real.exp t / (1 + (Real.exp t - 1) * x * σ ^ 2)) *
        (((-x * Real.exp t) * (1 + (Real.exp t - 1) * x * σ ^ 2) -
          (-x * Real.exp t) * (Real.exp t * x * σ ^ 2)) /
          (1 + (Real.exp t - 1) * x * σ ^ 2) ^ 2)) t :=
    (((Real.hasDerivAt_exp t).const_mul (-x)).div
      (by simpa using (((Real.hasDerivAt_exp t).sub_const 1).mul_const x
        |>.mul_const (σ ^ 2)).const_add 1)
      hden).exp
  have hdx : HasDerivAt (fun y ↦ massLaplace σ y t)
      (Real.exp (-x * Real.exp t / (1 + (Real.exp t - 1) * x * σ ^ 2)) *
        (((-Real.exp t) * (1 + (Real.exp t - 1) * x * σ ^ 2) -
          (-x * Real.exp t) * ((Real.exp t - 1) * σ ^ 2)) /
          (1 + (Real.exp t - 1) * x * σ ^ 2) ^ 2)) x := by
    have hnum : HasDerivAt (fun y : ℝ ↦ -y * Real.exp t) (-Real.exp t) x :=
      ((hasDerivAt_id' x).neg.mul_const (Real.exp t)).congr_deriv (by ring)
    have hden' : HasDerivAt (fun y ↦ 1 + (Real.exp t - 1) * y * σ ^ 2)
        ((Real.exp t - 1) * σ ^ 2) x :=
      ((((hasDerivAt_id' x).const_mul (Real.exp t - 1)).mul_const
        (σ ^ 2)).const_add 1).congr_deriv (by ring)
    exact (hnum.div hden' hden).exp
  rw [hdt.deriv, hdx.deriv]; field_simp [hden]; ring

/-- Long-time convergence of the rescaled total-mass Laplace transform `\tilde p(x e^{-t}, t)` to
`\exp(-x / (1 + \sigma^2 x))`, matching the compound Poisson–exponential MGF at `-x`. -/
theorem tendsto_massLaplace_rescaled {σ x : ℝ} (hx : 1 + σ ^ 2 * x ≠ 0) :
    Tendsto (fun t : ℝ ↦ massLaplace σ (x * Real.exp (-t)) t) atTop
      (𝓝 (Real.exp (-x / (1 + σ ^ 2 * x)))) := by
  have heq : (fun t : ℝ ↦ massLaplace σ (x * Real.exp (-t)) t) =
      fun t : ℝ ↦ Real.exp (-x / (1 + (1 - Real.exp (-t)) * x * σ ^ 2)) := by
    ext t; simp only [massLaplace_apply]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show -(x * Real.exp (-t)) * Real.exp t = -x by linear_combination -x * hexp,
      show 1 + (Real.exp t - 1) * (x * Real.exp (-t)) * σ ^ 2 =
        1 + (1 - Real.exp (-t)) * x * σ ^ 2 by linear_combination x * σ ^ 2 * hexp]
  rw [heq]
  have hden_lim : Tendsto (fun t : ℝ ↦ 1 + (1 - Real.exp (-t)) * x * σ ^ 2) atTop
      (𝓝 (1 + σ ^ 2 * x)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero).mul_const x
        |>.mul_const (σ ^ 2) |>.const_add (1 : ℝ))
  exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div hden_lim hx)

/-! ### Total Population Mass Density and Measure -/

/-- Continuous density part on `(0, ∞)` of the time-dependent total population mass `M_t`. -/
noncomputable def massDensity (σ s t : ℝ) : ℝ :=
  Real.exp (-(1 + s * Real.exp (-t)) / (σ ^ 2 * (1 - Real.exp (-t)))) *
    (√(Real.exp t) / (σ ^ 2 * (Real.exp t - 1)) *
      Real.besselI 1 (2 * √(Real.exp t * s) / (σ ^ 2 * (Real.exp t - 1))) / √s)

@[simp]
lemma massDensity_apply (σ s t : ℝ) :
    massDensity σ s t =
      Real.exp (-(1 + s * Real.exp (-t)) / (σ ^ 2 * (1 - Real.exp (-t)))) *
        (√(Real.exp t) / (σ ^ 2 * (Real.exp t - 1)) *
          Real.besselI 1 (2 * √(Real.exp t * s) / (σ ^ 2 * (Real.exp t - 1))) / √s) := by
  unfold massDensity; rfl

/-- Full time-dependent law of the total population mass `M_t` combining the extinction atom at
`0` and the continuous Bessel density on `(0, ∞)`. -/
noncomputable def massMeasure (σ t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-(1 : ℝ) / (σ ^ 2 * (1 - Real.exp (-t))))) • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (massDensity σ s t)

@[simp]
lemma massMeasure_apply (σ t : ℝ) :
    massMeasure σ t =
      ENNReal.ofReal (Real.exp (-(1 : ℝ) / (σ ^ 2 * (1 - Real.exp (-t))))) • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (massDensity σ s t) := by
  unfold massMeasure; rfl

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

private lemma exp_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < Real.exp t - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)

private lemma exp_mul_one_sub_exp_neg (t : ℝ) :
    Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma inv_one_sub_exp_neg_eq {K t : ℝ} :
    (K * (1 - Real.exp (-t)))⁻¹ = Real.exp t * (K * (Real.exp t - 1))⁻¹ := by
  have hexp : K * (Real.exp t - 1) = Real.exp t * (K * (1 - Real.exp (-t))) := by
    rw [← exp_mul_one_sub_exp_neg t]; ring
  rw [hexp, mul_inv (Real.exp t), ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero t), one_mul]

private lemma massDensity_eq_bessel {σ u τ : ℝ} (hu : 0 < u) (hτ : 0 < τ) :
    let a : ℝ := (σ ^ 2 * (1 - Real.exp (-τ)))⁻¹
    let b : ℝ := (σ ^ 2 * (Real.exp τ - 1))⁻¹
    massDensity σ u τ =
      Real.exp (-(a + b * u)) * √(a * b) / √u * Real.besselI 1 (2 * √(a * b * u)) := by
  intro a b
  have he1 : 0 < Real.exp τ - 1 := exp_sub_one_pos hτ
  have ha_eq : a = Real.exp τ * b := inv_one_sub_exp_neg_eq
  have hab : a * b = Real.exp τ / (σ ^ 2 * (Real.exp τ - 1)) ^ 2 := by
    rw [ha_eq]; dsimp [b]; rw [mul_assoc, ← sq, div_eq_mul_inv, inv_pow]
  have hsqrt_ab : √(a * b) = √(Real.exp τ) / (σ ^ 2 * (Real.exp τ - 1)) := by
    rw [hab, Real.sqrt_div (Real.exp_pos τ).le,
      Real.sqrt_sq (mul_nonneg (sq_nonneg σ) he1.le)]
  have hsqrt_abu : √(a * b * u) = √(Real.exp τ * u) / (σ ^ 2 * (Real.exp τ - 1)) := by
    rw [hab, div_mul_eq_mul_div, Real.sqrt_div (mul_nonneg (Real.exp_pos τ).le hu.le),
      Real.sqrt_sq (mul_nonneg (sq_nonneg σ) he1.le)]
  have hexp_arg : -(a + b * u) = -(1 + u * Real.exp (-τ)) / (σ ^ 2 * (1 - Real.exp (-τ))) := by
    have hb_eq : b = Real.exp (-τ) * a := by
      rw [ha_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hb_eq, div_eq_mul_inv]; dsimp [a]; ring
  rw [massDensity_apply, hexp_arg, hsqrt_ab, hsqrt_abu,
    show 2 * (√(Real.exp τ * u) / (σ ^ 2 * (Real.exp τ - 1))) =
      2 * √(Real.exp τ * u) / (σ ^ 2 * (Real.exp τ - 1)) by ring]; ring

/-- Identification of `massMeasure σ t` with a compound Poisson–exponential measure for `σ ≠ 0`
and `t > 0`. -/
theorem massMeasure_eq_compoundPoisson {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) :
    massMeasure σ t =
      TauCeti.Probability.compoundPoissonMeasure
        ⟨(σ ^ 2 * (1 - Real.exp (-t)))⁻¹,
          inv_nonneg.mpr (mul_nonneg (sq_nonneg σ)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))))⟩
        (gammaMeasure 1 (σ ^ 2 * (Real.exp t - 1))⁻¹) := by
  let a : ℝ := (σ ^ 2 * (1 - Real.exp (-t)))⁻¹
  let b : ℝ := (σ ^ 2 * (Real.exp t - 1))⁻¹
  let r : ℝ≥0 := ⟨a, inv_nonneg.mpr (mul_nonneg (sq_nonneg σ) (one_sub_exp_neg_pos ht).le)⟩
  have hb : 0 < b := inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hσ) (exp_sub_one_pos ht))
  let μ := TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b)
  have _ : IsProbabilityMeasure (gammaMeasure 1 b) := isProbabilityMeasure_gammaMeasure one_pos hb
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure _ _
  have hμ_null : μ (Set.Iio 0) = 0 := by
    have hae := ae_iff.mp (ae_nonneg_compoundPoisson_gammaMeasure_one r hb)
    change μ {x : ℝ | ¬0 ≤ x} = 0 at hae
    rwa [show {x : ℝ | ¬0 ≤ x} = Set.Iio 0 by ext; simp] at hae
  have hμ_zero : μ {0} = ENNReal.ofReal (Real.exp (-a)) := by
    have hreal := compoundPoisson_gammaMeasure_one_real_singleton_zero r hb
    rw [measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {0}), hreal]; rfl
  have hμ_Ioi : μ.restrict (Set.Ioi 0) =
      (volume.restrict (Set.Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (massDensity σ s t) := by
    rw [compoundPoisson_gammaMeasure_one_restrict_Ioi r hb]
    ext S hS
    rw [withDensity_apply _ hS, withDensity_apply _ hS, Measure.restrict_restrict hS]
    refine setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun s hs ↦ ?_
    exact congrArg ENNReal.ofReal (massDensity_eq_bessel hs.2 ht).symm
  ext S hS
  have hpart : S ∩ Set.Ici 0 = (S ∩ {0}) ∪ (S ∩ Set.Ioi 0) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Ioi]; constructor
    · rintro ⟨hx, hx0⟩; rcases eq_or_lt_of_le hx0 with rfl | hlt
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (⟨hx, rfl⟩ | ⟨hx, hlt⟩) <;> exact ⟨hx, by linarith⟩
  have hdisj : Disjoint (S ∩ {0}) (S ∩ Set.Ioi 0) :=
    Set.disjoint_left.mpr fun x ⟨_, hx0⟩ ⟨_, hxp⟩ ↦ by rw [hx0] at hxp; exact lt_irrefl 0 hxp
  have hS_split : μ S = μ (S ∩ {0}) + μ (S ∩ Set.Ioi 0) := by
    have hdiff : μ (S \ Set.Ici 0) = 0 :=
      measure_mono_null (fun x hx ↦ lt_of_not_ge hx.2) hμ_null
    have hS_eq : S = (S ∩ Set.Ici 0) ∪ (S \ Set.Ici 0) :=
      (Set.inter_union_sdiff S (Set.Ici 0)).symm
    calc μ S = μ (S ∩ Set.Ici 0) + μ (S \ Set.Ici 0) := by
          conv_lhs => rw [hS_eq]
          exact measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
            (hS.diff measurableSet_Ici)
      _ = μ ((S ∩ {0}) ∪ (S ∩ Set.Ioi 0)) := by rw [hpart, hdiff, add_zero]
      _ = μ (S ∩ {0}) + μ (S ∩ Set.Ioi 0) :=
          measure_union hdisj (hS.inter measurableSet_Ioi)
  rw [massMeasure_apply, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hS, hS_split]
  have hIoi_eq : ((volume.restrict (Set.Ioi 0)).withDensity fun s ↦
        ENNReal.ofReal (massDensity σ s t)) S = μ (S ∩ Set.Ioi 0) := by
    rw [← Measure.restrict_apply hS, hμ_Ioi]
  rw [hIoi_eq]; congr 1
  by_cases h0 : (0 : ℝ) ∈ S
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one, show S ∩ {0} = {0} from by
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨h0, rfl⟩⟩, hμ_zero]
    congr 1; dsimp [a]; rw [neg_div, one_div]
  · rw [Set.indicator_of_notMem h0, mul_zero, show S ∩ {0} = ∅ from by
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨hx, rfl⟩; exact h0 hx, measure_empty]

/-- `massMeasure σ t` is a probability measure for every `σ ≠ 0` and `t > 0`. -/
theorem isProbabilityMeasure_massMeasure {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) :
    IsProbabilityMeasure (massMeasure σ t) := by
  rw [massMeasure_eq_compoundPoisson hσ ht]
  have _ : IsProbabilityMeasure (gammaMeasure 1 (σ ^ 2 * (Real.exp t - 1))⁻¹) :=
    isProbabilityMeasure_gammaMeasure one_pos
      (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hσ) (exp_sub_one_pos ht)))
  exact TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure _ _

/-- The Laplace transform of `massMeasure σ t` equals `massLaplace σ x t` whenever
`-(1 / (σ ^ 2 * (Real.exp t - 1))) < x`. -/
theorem integral_exp_neg_mul_massMeasure {σ x t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t)
    (hx : -(1 / (σ ^ 2 * (Real.exp t - 1))) < x) :
    ∫ s, Real.exp (-x * s) ∂massMeasure σ t = massLaplace σ x t := by
  rw [massMeasure_eq_compoundPoisson hσ ht]
  let b : ℝ := (σ ^ 2 * (Real.exp t - 1))⁻¹
  let a : ℝ := (σ ^ 2 * (1 - Real.exp (-t)))⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hσ) (exp_sub_one_pos ht))
  have hpx : -x < b := by dsimp [b]; rw [← one_div]; exact neg_lt.mp hx
  have hmgf := mgf_id_compoundPoisson_gammaMeasure_one
    ⟨a, inv_nonneg.mpr (mul_nonneg (sq_nonneg σ) (one_sub_exp_neg_pos ht).le)⟩ hb hpx
  change ∫ s, Real.exp ((-x) * s) ∂_ = _
  rw [show ∫ s, Real.exp ((-x) * s) ∂TauCeti.Probability.compoundPoissonMeasure ⟨a, _⟩
      (gammaMeasure 1 b) = mgf id _ (-x) from by rw [mgf]; rfl, hmgf, massLaplace_apply]
  have ha_eq : a = Real.exp t * b := inv_one_sub_exp_neg_eq
  have hden2 : σ ^ 2 * (Real.exp t - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ) (exp_sub_one_pos ht).ne'
  have hden_lap : 1 + (Real.exp t - 1) * x * σ ^ 2 ≠ 0 := by
    have h1 := mul_lt_mul_of_pos_left hx (mul_pos (sq_pos_of_ne_zero hσ) (exp_sub_one_pos ht))
    rw [mul_neg, mul_one_div_cancel hden2] at h1; linarith
  have hb_inv : b⁻¹ = σ ^ 2 * (Real.exp t - 1) := inv_inv _
  have hsub_ne : b + x ≠ 0 := by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hpx.ne'
  have hden_inv : 1 + b⁻¹ * x ≠ 0 := by
    rw [hb_inv]; convert hden_lap using 1; ring
  change Real.exp (a * -x / (b - -x)) = _
  rw [ha_eq, sub_neg_eq_add]
  congr 1
  rw [show Real.exp t * b * -x / (b + x) = -x * Real.exp t / (1 + b⁻¹ * x) by
    field_simp [hb.ne', hsub_ne, hden_inv], hb_inv]
  ring

/-- Mean `∫ s, s ∂massMeasure σ t = Real.exp t` of the Feller total population mass `M_t`. -/
theorem integral_id_massMeasure {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) :
    ∫ s, s ∂massMeasure σ t = Real.exp t := by
  let r : ℝ≥0 := ⟨(σ ^ 2 * (1 - Real.exp (-t)))⁻¹,
    inv_nonneg.mpr (mul_nonneg (sq_nonneg σ) (one_sub_exp_neg_pos ht).le)⟩
  have hmass : massMeasure σ t =
      TauCeti.Probability.compoundPoissonMeasure r
        (gammaMeasure 1 (σ ^ 2 * (Real.exp t - 1))⁻¹) :=
    massMeasure_eq_compoundPoisson hσ ht
  rw [hmass, integral_id_compoundPoisson_gammaMeasure_one r
    (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hσ) (exp_sub_one_pos ht)))]
  have hb : (σ ^ 2 * (Real.exp t - 1))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ) (exp_sub_one_pos ht).ne')
  change (σ ^ 2 * (1 - Real.exp (-t)))⁻¹ / (σ ^ 2 * (Real.exp t - 1))⁻¹ = Real.exp t
  rw [inv_one_sub_exp_neg_eq (K := σ ^ 2) (t := t), mul_div_cancel_right₀ _ hb]

/-! ### Feller Total-Mass Fokker–Planck PDE -/

private lemma hasDerivAt_besselI_zero {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 z) z := by
  simpa using Real.hasDerivAt_besselI 0 hz

private lemma hasDerivAt_mul_besselI_one {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun x ↦ x * Real.besselI 1 x) (z * Real.besselI 0 z) z := by
  have hrec := Real.besselI_sub_besselI 1 hz
  norm_num at hrec
  have hd := (hasDerivAt_id' z).mul (Real.hasDerivAt_besselI 1 hz)
  refine hd.congr_deriv ?_
  have h2 : Real.besselI 2 z = Real.besselI 0 z - 2 / z * Real.besselI 1 z := by linarith
  rw [show (1 + 1 : ℝ) = 2 by norm_num, h2, one_mul]; field_simp [hz]; ring

private lemma massDensity_pde_alg {K a b p s w E I0 I1 : ℝ}
    (hab : a - b = K⁻¹) (hp : p = a * b) (hws : w ^ 2 = p * s)
    (hK : K ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0) :
    E * (K * p * (1 + s⁻¹) * w * I1 - K * p * (a + b) * I0) =
      -(E * (-b * w * I1 + p * I0)) +
        K * (E * ((b ^ 2 * w + p ^ 2 / w) * I1 - 2 * b * p * I0)) := by
  have hKb : b + K * b ^ 2 = K * p := by
    rw [hp]; field_simp [hK] at hab ⊢; linear_combination -b * hab
  have hKI0 : p + 2 * K * b * p = K * p * (a + b) := by
    field_simp [hK] at hab ⊢; linear_combination -p * hab
  field_simp [hs, hw]
  linear_combination -E * I1 * s * w ^ 2 * hKb + E * I1 * K * p * hws + E * I0 * s * w * hKI0

/-- Feller total-mass Fokker–Planck PDE `∂_t f_M = -∂_s (s f_M) + \sigma^2 ∂_{ss} (s f_M)`
satisfied by `massDensity` on `(0, ∞) × (0, ∞)`. -/
theorem massDensity_pde {σ s t : ℝ} (hσ : σ ≠ 0) (hs : 0 < s) (ht : 0 < t) :
    deriv (fun τ ↦ massDensity σ s τ) t =
      -deriv (fun u ↦ u * massDensity σ u t) s +
        σ ^ 2 * deriv (deriv (fun u ↦ u * massDensity σ u t)) s := by
  let K : ℝ := σ ^ 2
  let aFn : ℝ → ℝ := fun τ ↦ (K * (1 - Real.exp (-τ)))⁻¹
  let bFn : ℝ → ℝ := fun τ ↦ (K * (Real.exp τ - 1))⁻¹
  have hK : 0 < K := sq_pos_of_ne_zero hσ
  have ha_pos : ∀ {τ}, 0 < τ → 0 < aFn τ := fun hτ ↦
    inv_pos.mpr (mul_pos hK (one_sub_exp_neg_pos hτ))
  have hb_pos : ∀ {τ}, 0 < τ → 0 < bFn τ := fun hτ ↦
    inv_pos.mpr (mul_pos hK (exp_sub_one_pos hτ))
  have ha_sub_b : ∀ {τ}, 0 < τ → aFn τ - bFn τ = K⁻¹ := fun {τ} hτ ↦ by
    have he1 : Real.exp τ - 1 ≠ 0 := (exp_sub_one_pos hτ).ne'
    dsimp [aFn, bFn]; rw [inv_one_sub_exp_neg_eq]; field_simp [hK.ne', he1]
  let a := aFn t; let b := bFn t; let p := a * b
  have ha : 0 < a := ha_pos ht; have hb : 0 < b := hb_pos ht; have hp : 0 < p := mul_pos ha hb
  -- Step 1: spatial derivatives in u on Ioi 0 at fixed t
  let wFn : ℝ → ℝ := fun u ↦ √(p * u)
  let G1 : ℝ → ℝ := fun u ↦ Real.exp (-(a + b * u)) *
    (-b * wFn u * Real.besselI 1 (2 * wFn u) + p * Real.besselI 0 (2 * wFn u))
  have hE_u : ∀ {u : ℝ}, HasDerivAt (fun v ↦ Real.exp (-(a + b * v)))
      (-b * Real.exp (-(a + b * u))) u := fun {u} ↦ by
    have hd := ((hasDerivAt_id' u).const_mul (-b) |>.const_add (-a)).exp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
      dsimp; rw [show -(a + b * v) = -a + -b * v by ring])).congr_deriv ?_
    rw [show -(a + b * u) = -a + -b * u by ring]; ring
  have hB_u : ∀ {u : ℝ}, 0 < u → HasDerivAt (fun v ↦ wFn v * Real.besselI 1 (2 * wFn v))
      (p * Real.besselI 0 (2 * wFn u)) u := fun {u} hu_pos ↦ by
    have hw_pos : 0 < wFn u := Real.sqrt_pos.mpr (mul_pos hp hu_pos)
    have hz_ne : 2 * wFn u ≠ 0 := mul_ne_zero two_ne_zero hw_pos.ne'
    have hw_d : HasDerivAt wFn (p / (2 * wFn u)) u :=
      (((hasDerivAt_id' u).const_mul p).sqrt (mul_pos hp hu_pos).ne').congr_deriv (by ring)
    have hz_d : HasDerivAt (fun v ↦ 2 * wFn v) (p / wFn u) u :=
      (hw_d.const_mul 2).congr_deriv (by field_simp [hw_pos.ne'])
    have hc := ((hasDerivAt_mul_besselI_one hz_ne).comp u hz_d).const_mul (1 / 2 : ℝ)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
      dsimp [Function.comp_apply]; ring)).congr_deriv ?_
    field_simp [hw_pos.ne']
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun v ↦ v * massDensity σ v t) (G1 u) u := fun u hu ↦ by
    have hu_pos : 0 < u := hu
    refine ((hE_u.mul (hB_u hu_pos)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hu_pos] with v hv
      have hv_pos : 0 < v := hv
      rw [massDensity_eq_bessel hv_pos ht]
      have ha_def : (σ ^ 2 * (1 - Real.exp (-t)))⁻¹ = aFn t := rfl
      have hb_def : (σ ^ 2 * (Real.exp t - 1))⁻¹ = bFn t := rfl
      rw [ha_def, hb_def]
      dsimp [a, b, p, wFn]
      rw [show v * (Real.exp (-(aFn t + bFn t * v)) * √(aFn t * bFn t) / √v *
          Real.besselI 1 (2 * √(aFn t * bFn t * v))) =
          Real.exp (-(aFn t + bFn t * v)) * (√(aFn t * bFn t) * (v / √v)) *
            Real.besselI 1 (2 * √(aFn t * bFn t * v)) by ring,
        show v / √v = √v by rw [div_eq_iff (Real.sqrt_pos.mpr hv_pos).ne',
          Real.mul_self_sqrt hv_pos.le],
        ← Real.sqrt_mul (mul_pos (ha_pos ht) (hb_pos ht)).le]; ring
    · dsimp [G1]; ring
  have hs1 : deriv (fun u ↦ u * massDensity σ u t) s = G1 s := (hg_deriv s hs).deriv
  let w := wFn s
  let G2s : ℝ := Real.exp (-(a + b * s)) *
    ((b ^ 2 * w + p ^ 2 / w) * Real.besselI 1 (2 * w) - 2 * b * p * Real.besselI 0 (2 * w))
  have hs2 : deriv (deriv (fun u ↦ u * massDensity σ u t)) s = G2s := by
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (mul_pos hp hs)
    have hz_ne : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw_pos.ne'
    have hw_d : HasDerivAt wFn (p / (2 * w)) s :=
      (((hasDerivAt_id' s).const_mul p).sqrt (mul_pos hp hs).ne').congr_deriv (by ring)
    have hz_d : HasDerivAt (fun v ↦ 2 * wFn v) (p / w) s :=
      (hw_d.const_mul 2).congr_deriv (by field_simp [hw_pos.ne'])
    have hI0_d : HasDerivAt (fun v ↦ Real.besselI 0 (2 * wFn v))
        (Real.besselI 1 (2 * w) * (p / w)) s := (hasDerivAt_besselI_zero hz_ne).comp s hz_d
    have hG1_d : HasDerivAt G1 G2s s := by
      have hcomb := hE_u.mul (((hB_u hs).const_mul (-b)).add (hI0_d.const_mul p))
      refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
        dsimp [G1]; ring)).congr_deriv ?_
      dsimp [G2s, w]; ring
    have hev : (fun v ↦ deriv (fun u ↦ u * massDensity σ u t) v) =ᶠ[𝓝 s] G1 := by
      filter_upwards [Ioi_mem_nhds hs] with v hv
      exact (hg_deriv v hv).deriv
    exact (hG1_d.congr_of_eventuallyEq hev).deriv
  -- Step 2: time derivative in τ at t for fixed s
  have hb_d : HasDerivAt bFn (-K * a * b) t := by
    have he1 : Real.exp t - 1 ≠ 0 := (exp_sub_one_pos ht).ne'
    have hd_den : HasDerivAt (fun τ ↦ K * (Real.exp τ - 1)) (K * Real.exp t) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).const_mul K |>.congr_deriv (by ring)
    refine (hd_den.inv (mul_ne_zero hK.ne' he1)).congr_deriv ?_
    have ha_eq : a = Real.exp t * b := inv_one_sub_exp_neg_eq
    rw [ha_eq]; dsimp [b, bFn]; field_simp [hK.ne', he1]
  have ha_d : HasDerivAt aFn (-K * a * b) t := by
    refine (hb_d.const_add K⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have := ha_sub_b hτ; linarith
  let htRHS : ℝ := Real.exp (-(a + b * s)) *
    (K * p * (1 + s⁻¹) * w * Real.besselI 1 (2 * w) - K * p * (a + b) * Real.besselI 0 (2 * w))
  have ht_deriv : deriv (fun τ ↦ massDensity σ s τ) t = htRHS := by
    have hp_d : HasDerivAt (fun τ ↦ aFn τ * bFn τ) (-K * p * (a + b)) t := by
      refine (ha_d.mul hb_d).congr_deriv ?_; dsimp [a, b, p]; ring
    let wt : ℝ → ℝ := fun τ ↦ √(aFn τ * bFn τ * s)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (mul_pos hp hs)
    have hzt_ne : 2 * wt t ≠ 0 := mul_ne_zero two_ne_zero hw_pos.ne'
    have hwt_d : HasDerivAt wt (-K * (a + b) * w / 2) t := by
      have hd := (hp_d.mul_const s).sqrt (mul_pos hp hs).ne'
      refine hd.congr_deriv ?_
      have hws : w ^ 2 = p * s := Real.sq_sqrt (mul_pos hp hs).le
      change (-K * p * (a + b) * s) / (2 * w) = -K * (a + b) * w / 2
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hw_pos.ne') two_ne_zero]
      linear_combination 2 * K * (a + b) * hws
    have hEt_d : HasDerivAt (fun τ ↦ Real.exp (-(aFn τ + bFn τ * s)))
        (K * p * (1 + s) * Real.exp (-(a + b * s))) t := by
      have hd := (ha_d.add (hb_d.mul_const s)).neg.exp
      refine hd.congr_deriv ?_; dsimp [a, b, p]; ring
    have hBt_d : HasDerivAt (fun τ ↦ wt τ * Real.besselI 1 (2 * wt τ))
        (-K * p * s * (a + b) * Real.besselI 0 (2 * w)) t := by
      have hzt_d : HasDerivAt (fun τ ↦ 2 * wt τ) (-K * (a + b) * w) t :=
        (hwt_d.const_mul 2).congr_deriv (by ring)
      have hc := ((hasDerivAt_mul_besselI_one hzt_ne).comp t hzt_d).const_mul (1 / 2 : ℝ)
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        dsimp [Function.comp_apply]; ring)).congr_deriv ?_
      have hws : w ^ 2 = p * s := Real.sq_sqrt (mul_pos hp hs).le
      change 1 / 2 * (2 * w * Real.besselI 0 (2 * w) * (-K * (a + b) * w)) = _
      linear_combination -K * (a + b) * Real.besselI 0 (2 * w) * hws
    have hev_t : (fun τ ↦ massDensity σ s τ) =ᶠ[𝓝 t]
        fun τ ↦ s⁻¹ * (Real.exp (-(aFn τ + bFn τ * s)) *
          (wt τ * Real.besselI 1 (2 * wt τ))) := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      have hτ_pos : 0 < τ := hτ
      rw [massDensity_eq_bessel hs hτ_pos]
      have ha_def : (σ ^ 2 * (1 - Real.exp (-τ)))⁻¹ = aFn τ := rfl
      have hb_def : (σ ^ 2 * (Real.exp τ - 1))⁻¹ = bFn τ := rfl
      rw [ha_def, hb_def]
      dsimp [wt]
      rw [Real.sqrt_mul (mul_pos (ha_pos hτ_pos) (hb_pos hτ_pos)).le s]
      field_simp [(Real.sqrt_pos.mpr hs).ne']; rw [Real.sq_sqrt hs.le]; ring
    have hprod := ((hEt_d.mul hBt_d).const_mul s⁻¹).congr_of_eventuallyEq hev_t
    refine (hprod.congr_deriv ?_).deriv
    dsimp [htRHS, wt, w, wFn, a, b, p]; field_simp [hs.ne']; ring
  rw [ht_deriv, hs1, hs2]
  exact massDensity_pde_alg (ha_sub_b ht) rfl (Real.sq_sqrt (mul_pos hp hs).le)
    hK.ne' hs.ne' (Real.sqrt_pos.mpr (mul_pos hp hs)).ne'

/-! ### Mean-Rescaled Density and Long-Time Convergence -/

/-- Mean-rescaled total population mass density `f_U(u, t) = e^t f_M(e^t u, t)` for
`U(t) = e^{-t} M_t`. -/
noncomputable def rescaledMassDensity (σ u t : ℝ) : ℝ :=
  Real.exp t * massDensity σ (Real.exp t * u) t

@[simp]
lemma rescaledMassDensity_apply (σ u t : ℝ) :
    rescaledMassDensity σ u t = Real.exp t * massDensity σ (Real.exp t * u) t := by
  unfold rescaledMassDensity; rfl

/-- Closed-form formula for the mean-rescaled density `f_U(u, t)` in terms of `1 - e^{-t}`. -/
theorem rescaledMassDensity_eq {σ u t : ℝ} (hu : 0 ≤ u) :
    rescaledMassDensity σ u t =
      Real.exp (-(1 + u) / (σ ^ 2 * (1 - Real.exp (-t)))) *
        (1 / (σ ^ 2 * (1 - Real.exp (-t))) *
          Real.besselI 1 (2 * √u / (σ ^ 2 * (1 - Real.exp (-t)))) / √u) := by
  rw [rescaledMassDensity_apply, massDensity_apply]
  have hexp_inv : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show Real.exp t * u * Real.exp (-t) = u by linear_combination u * hexp_inv]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have het : 0 < Real.exp t := Real.exp_pos t
    have hsq_et : √(Real.exp t * u) = √(Real.exp t) * √u := Real.sqrt_mul het.le u
    have hsq_etu : √(Real.exp t * (Real.exp t * u)) = Real.exp t * √u := by
      rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _) u, Real.sqrt_sq het.le]
    rw [hsq_et, hsq_etu]
    by_cases hden : σ ^ 2 * (Real.exp t - 1) = 0
    · have h1m : σ ^ 2 * (1 - Real.exp (-t)) = 0 := by
        rw [← exp_mul_one_sub_exp_neg t] at hden
        have := congrArg (· * Real.exp (-t)) hden
        rw [mul_assoc (σ ^ 2), mul_assoc (Real.exp t), mul_comm (1 - Real.exp (-t)),
          ← mul_assoc (Real.exp t), hexp_inv, one_mul, zero_mul] at this
        exact this
      simp [hden, h1m]
    · have hden' : σ ^ 2 * (1 - Real.exp (-t)) ≠ 0 := by
        intro h0; apply hden; rw [← exp_mul_one_sub_exp_neg t]; linear_combination Real.exp t * h0
      have hsq_pos : 0 < √(Real.exp t) := Real.sqrt_pos.mpr het
      have hu_sq_pos : 0 < √u := Real.sqrt_pos.mpr hu_pos
      rw [← exp_mul_one_sub_exp_neg t]
      rw [show 2 * (Real.exp t * √u) / (σ ^ 2 * (Real.exp t * (1 - Real.exp (-t)))) =
          2 * √u / (σ ^ 2 * (1 - Real.exp (-t))) by
        field_simp [het.ne', hden']]
      field_simp [het.ne', hden', hsq_pos.ne', hu_sq_pos.ne']

/-- Pointwise convergence as `t → ∞` of `rescaledMassDensity σ u t` to the stationary compound
Poisson–exponential Bessel density on `(0, ∞)`. -/
theorem tendsto_rescaledMassDensity_atTop {σ u : ℝ} (hσ : σ ≠ 0) (hu : 0 < u) :
    Tendsto (fun t ↦ rescaledMassDensity σ u t) atTop
      (𝓝 (Real.exp (-(1 + u) / σ ^ 2) / (σ ^ 2 * √u) *
        Real.besselI 1 (2 * √u / σ ^ 2))) := by
  simp_rw [rescaledMassDensity_eq hu.le]
  have h1m : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hden : Tendsto (fun t : ℝ ↦ σ ^ 2 * (1 - Real.exp (-t))) atTop (𝓝 (σ ^ 2)) := by
    simpa using h1m.const_mul (σ ^ 2)
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(1 + u) / (σ ^ 2 * (1 - Real.exp (-t)))))
      atTop (𝓝 (Real.exp (-(1 + u) / σ ^ 2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div hden hσ2)
  have hcoef_lim : Tendsto (fun t : ℝ ↦ 1 / (σ ^ 2 * (1 - Real.exp (-t))))
      atTop (𝓝 (1 / σ ^ 2)) := tendsto_const_nhds.div hden hσ2
  have hbessel_lim : Tendsto (fun t : ℝ ↦ Real.besselI 1 (2 * √u / (σ ^ 2 * (1 - Real.exp (-t)))))
      atTop (𝓝 (Real.besselI 1 (2 * √u / σ ^ 2))) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.besselI 1 x) := by
      simpa only [Nat.cast_one] using Real.continuous_besselI_natCast 1
    exact hcont.continuousAt.tendsto.comp (tendsto_const_nhds.div hden hσ2)
  have hlim := hexp_lim.mul ((hcoef_lim.mul hbessel_lim).div_const (√u))
  rw [show Real.exp (-(1 + u) / σ ^ 2) * (1 / σ ^ 2 * Real.besselI 1 (2 * √u / σ ^ 2) / √u) =
      Real.exp (-(1 + u) / σ ^ 2) / (σ ^ 2 * √u) *
        Real.besselI 1 (2 * √u / σ ^ 2) by ring] at hlim
  exact hlim

/-- Convergence as `t → ∞` of the extinction probability `(massMeasure σ t).real {0}` to
`exp (-σ⁻¹ ^ 2) = (compoundPoissonExpMeasure σ).real {0}`. -/
theorem tendsto_massMeasure_real_singleton_zero_atTop {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun t ↦ (massMeasure σ t).real {0}) atTop (𝓝 (Real.exp (-σ⁻¹ ^ 2))) := by
  have heq : (fun t ↦ (massMeasure σ t).real {0}) =ᶠ[atTop]
      fun t ↦ Real.exp (-(σ ^ 2 * (1 - Real.exp (-t)))⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let r : ℝ≥0 := ⟨(σ ^ 2 * (1 - Real.exp (-t)))⁻¹,
      inv_nonneg.mpr (mul_nonneg (sq_nonneg σ) (one_sub_exp_neg_pos ht).le)⟩
    have hmass : massMeasure σ t =
        TauCeti.Probability.compoundPoissonMeasure r
          (gammaMeasure 1 (σ ^ 2 * (Real.exp t - 1))⁻¹) :=
      massMeasure_eq_compoundPoisson hσ ht
    rw [hmass, compoundPoisson_gammaMeasure_one_real_singleton_zero r
      (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hσ) (exp_sub_one_pos ht)))]
    rfl
  have h1m : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hden : Tendsto (fun t : ℝ ↦ σ ^ 2 * (1 - Real.exp (-t))) atTop (𝓝 (σ ^ 2)) := by
    simpa using h1m.const_mul (σ ^ 2)
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp (hden.inv₀ (pow_ne_zero 2 hσ)).neg
  rw [show -(σ ^ 2)⁻¹ = -σ⁻¹ ^ 2 by rw [inv_pow]] at hlim
  exact hlim.congr' heq.symm

end

end Papers.arxiv_2512_05190
