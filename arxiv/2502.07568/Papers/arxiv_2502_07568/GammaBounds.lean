module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07568.Mollification
public import Papers.arxiv_2502_07568.Spaces

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Truncation and Upper Energy Bounds for Fractional Orlicz Functionals (`arXiv:2502.07568v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of polar
radial integral identities, `Lemma \ref{lema.truncar}`, and `Lemma \ref{lema.cota}` from
`arXiv:2502.07568v2` (`CFBS_arxiv.tex`, lines 482–490, 672–678).

## Main declarations

* `lintegral_ball_rpow_one_sub_sub_finrank`, `lintegral_compl_ball_rpow_neg_add_finrank`:
  polar radial integral identities on `Metric.ball 0 1` and `(Metric.ball 0 1)ᶜ`.
* `fracEnergy_one_sub_mul_trunc_le`: truncation bound (`Lemma \ref{lema.truncar}`).
* `fracEnergy_le_limitEnergyClassical_add`, `fracEnergy_le_limitEnergy_add`,
  `limsup_fracEnergy_le_limitEnergy`, `limsup_seq_fracEnergy_le_limitEnergy`:
  global upper energy bounds and `limsup` inequalities (`Lemma \ref{lema.cota}`).
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

section PolarIdentities

private lemma mem_ball_smul_sphere_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Metric.sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    r • (ω : E) ∈ Metric.ball (0 : E) 1 ↔ r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
    norm_eq_of_mem_sphere ω, mul_one]
  exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩

private lemma lintegral_radialSet_eq_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S)
    {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Set.Ioi 0)
    (hiff : ∀ (ω : Metric.sphere (0 : E) 1) {r : ℝ}, 0 < r → (r • (ω : E) ∈ S ↔ r ∈ I))
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h in S, F h ∂μ = ∫⁻ ω : Metric.sphere (0 : E) 1, (∫⁻ r in I,
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * F (r • (ω : E))) ∂μ.toSphere := by
  rw [← lintegral_indicator hS,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hF.indicator hS)]
  refine lintegral_congr fun ω ↦ ?_
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * S.indicator F (r • (ω : E)) =
        I.indicator (fun r : ℝ ↦
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * F (r • (ω : E))) r := fun r hr ↦ by
    by_cases hmem : r ∈ I
    · simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hiff ω hr).2 hmem)]
    · simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt (hiff ω hr).1 hmem)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator hI,
    Measure.restrict_restrict hI, Set.inter_eq_left.2 hI0]

private lemma lintegral_radial_rpow_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hI0 : I ⊆ Set.Ioi 0)
    (hIJ : Measure.restrict volume I = Measure.restrict volume J)
    (hiff : ∀ (ω : Metric.sphere (0 : E) 1) {r : ℝ}, 0 < r → (r • (ω : E) ∈ S ↔ r ∈ I))
    {p q c : ℝ} (hpq : (Module.finrank ℝ E : ℝ) - 1 + p = q)
    (hq_int : IntegrableOn (fun r : ℝ ↦ r ^ q) J) (hq_nn : ∀ r ∈ J, 0 ≤ r ^ q)
    (hq_val : ∫ r in J, r ^ q = c) :
    ∫⁻ h in S, ENNReal.ofReal (‖h‖ ^ p) ∂μ =
      ENNReal.ofReal (c * ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) := by
  have hd_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hm : Measurable fun h : E ↦ ENNReal.ofReal (‖h‖ ^ p) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_norm.pow_const _)
  rw [lintegral_radialSet_eq_toSphere μ hS hI hI0 hiff hm]
  have hray : ∀ ω : Metric.sphere (0 : E) 1, (∫⁻ r in I,
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (‖r • (ω : E)‖ ^ p)) =
      ENNReal.ofReal c := fun ω ↦ by
    have hcongr : ∀ r ∈ I, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal (‖r • (ω : E)‖ ^ p) = ENNReal.ofReal (r ^ q) := fun r hr ↦ by
      have hr0 : 0 < r := hI0 hr
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one,
        ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← Real.rpow_natCast r _,
        Nat.cast_sub hd_pos, Nat.cast_one, ← Real.rpow_add hr0, hpq]
    rw [setLIntegral_congr_fun hI hcongr, hIJ, ← ofReal_integral_eq_lintegral_ofReal hq_int
      (by filter_upwards [ae_restrict_mem hJ] with r hr; exact hq_nn r hr), hq_val]
  rw [lintegral_congr hray, lintegral_const, mul_comm (ENNReal.ofReal c),
    toSphere_univ_eq_finrank_mul_ball (μ := μ), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← Measure.real_def, ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg),
    mul_comm]

private lemma integral_Ioo_zero_one_rpow_neg {s : ℝ} (hs1 : s < 1) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (-s) = (1 - s)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.one_rpow,
    sub_zero, one_div, show -s + 1 = 1 - s by ring]

/-- Polar radial integral identity on the unit ball: for `0 < s < 1`,
`(1 - s) * ∫⁻ h in ball 0 1, ‖h‖ ^ (1 - s - d) ∂μ = d * μ.real (ball 0 1)`,
where `d = Module.finrank ℝ E`. -/
theorem lintegral_ball_rpow_one_sub_sub_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : ℝ} (_hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
        ENNReal.ofReal (‖h‖ ^ (1 - s - (Module.finrank ℝ E : ℝ))) ∂μ =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1)) := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  by_cases hE : Subsingleton E
  · have hd0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    simp_rw [fun h : E ↦ show ‖h‖ ^ (1 - s - (Module.finrank ℝ E : ℝ)) = 0 by
      rw [Subsingleton.elim h 0, norm_zero, hd0, Nat.cast_zero, sub_zero, Real.zero_rpow h1s.ne'],
      ENNReal.ofReal_zero, lintegral_zero, mul_zero, hd0, Nat.cast_zero, zero_mul,
        ENNReal.ofReal_zero]
  · rw [not_subsingleton_iff_nontrivial] at hE
    rw [lintegral_radial_rpow_eq μ measurableSet_ball measurableSet_Ioo measurableSet_Ioo
      Set.Ioo_subset_Ioi_self rfl (fun ω _ hr ↦ mem_ball_smul_sphere_iff ω hr) (by ring)
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith))
      (fun r hr ↦ Real.rpow_nonneg hr.1.le _) (integral_Ioo_zero_one_rpow_neg hs1),
      ← ENNReal.ofReal_mul h1s.le, ← mul_assoc, mul_inv_cancel₀ h1s.ne', one_mul]

/-- Polar radial integral identity on the complement of the unit ball: for `0 < s < 1`,
`(1 - s) * ∫⁻ h in (ball 0 1)ᶜ, ‖h‖ ^ (-(d + s)) ∂μ = ((1 - s) / s) * (d * μ.real (ball 0 1))`,
where `d = Module.finrank ℝ E`. -/
theorem lintegral_compl_ball_rpow_neg_add_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (1 - s) * ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
        ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) ∂μ =
      ENNReal.ofReal (((1 - s) / s) *
        ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  by_cases hE : Subsingleton E
  · have hd0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hcompl : (Metric.ball (0 : E) 1)ᶜ = ∅ :=
      Set.compl_empty_iff.2 (Set.eq_univ_iff_forall.2 fun x ↦ by simp [Subsingleton.elim x 0])
    simp [hd0, hcompl]
  · rw [not_subsingleton_iff_nontrivial] at hE
    have h_ici_ioi : Measure.restrict (volume : Measure ℝ) (Set.Ici 1) =
        Measure.restrict volume (Set.Ioi 1) := by
      rw [← Set.Ioi_union_left, Measure.restrict_union (Set.disjoint_singleton_right.2
        (lt_irrefl (1 : ℝ))) (measurableSet_singleton 1),
        Measure.restrict_eq_zero.2 (measure_singleton 1), add_zero]
    have hval : ∫ r in Set.Ioi (1 : ℝ), r ^ (-1 - s) = 1 / s := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -1 - s + 1 = -s by ring]; field_simp [hs0.ne']
    have hiff : ∀ (ω : Metric.sphere (0 : E) 1) {r : ℝ}, 0 < r →
        (r • (ω : E) ∈ (Metric.ball (0 : E) 1)ᶜ ↔ r ∈ Set.Ici (1 : ℝ)) := fun ω r hr ↦ by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one, not_lt, Set.mem_Ici]
    rw [lintegral_radial_rpow_eq μ measurableSet_ball.compl measurableSet_Ici measurableSet_Ioi
      (Set.Ici_subset_Ioi.2 zero_lt_one) h_ici_ioi hiff (by ring)
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      (fun r hr ↦ Real.rpow_nonneg (zero_lt_one.trans hr).le _) hval,
      ← ENNReal.ofReal_mul h1s.le, ← mul_assoc, mul_one_div]

end PolarIdentities

section TruncationBound

private lemma lintegral_prod_mul_rpow_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) {S : Set E} (hS : MeasurableSet S) (F : E → E → ℝ≥0∞)
    (G : E → ℝ≥0∞) {p q : ℝ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hpt : ∀ h ∈ S, ∀ x : E, F h x * ENNReal.ofReal (‖h‖ ^ p) ≤
      c * G x * ENNReal.ofReal (‖h‖ ^ q)) :
    ∫⁻ h in S, (∫⁻ x, F h x ∂μ) * ENNReal.ofReal (‖h‖ ^ p) ∂μ ≤
      (c * ∫⁻ x, G x ∂μ) * ∫⁻ h in S, ENNReal.ofReal (‖h‖ ^ q) ∂μ := by
  calc
    ∫⁻ h in S, (∫⁻ x, F h x ∂μ) * ENNReal.ofReal (‖h‖ ^ p) ∂μ
        = ∫⁻ h in S, (∫⁻ x, F h x * ENNReal.ofReal (‖h‖ ^ p) ∂μ) ∂μ :=
          setLIntegral_congr_fun hS fun h _ ↦ (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ h in S, (∫⁻ x, c * G x * ENNReal.ofReal (‖h‖ ^ q) ∂μ) ∂μ :=
          setLIntegral_mono' hS fun h hh ↦ lintegral_mono (hpt h hh)
    _ = ∫⁻ h in S, (c * ∫⁻ x, G x ∂μ) * ENNReal.ofReal (‖h‖ ^ q) ∂μ :=
          setLIntegral_congr_fun hS fun h _ ↦ by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hc]
    _ = (c * ∫⁻ x, G x ∂μ) * ∫⁻ h in S, ENNReal.ofReal (‖h‖ ^ q) ∂μ := lintegral_const_mul _
          (ENNReal.continuous_ofReal.measurable.comp (measurable_norm.pow_const _))

private lemma trunc_pointwise_convex_le {E : Type*} [NormedAddCommGroup E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {w η : E → ℝ} (hη_range : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {lam s : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hs0 : 0 < s) (h x : E) :
    ENNReal.ofReal (A (|((1 - lam) * (w (x + h) * η (x + h))) -
        ((1 - lam) * (w x * η x))| / ‖h‖ ^ s)) ≤
      ENNReal.ofReal (1 - lam) * ENNReal.ofReal (A (|w (x + h) - w x| / ‖h‖ ^ s)) +
        ENNReal.ofReal lam * ENNReal.ofReal (A (|w x| * |η (x + h) - η x| / (lam * ‖h‖ ^ s))) := by
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  rw [← ENNReal.ofReal_mul h1lam.le, ← ENNReal.ofReal_mul hlam0.le,
    ← ENNReal.ofReal_add (mul_nonneg h1lam.le (hA.nonneg _)) (mul_nonneg hlam0.le (hA.nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne h 0 with rfl | hh
  · simp [hs0.ne', hA.map_zero]
  have hnrs : 0 < ‖h‖ ^ s := Real.rpow_pos_of_pos (norm_pos_iff.2 hh) s
  have h1 : |(1 - lam) * (w (x + h) * η (x + h)) - (1 - lam) * (w x * η x)| ≤
      (1 - lam) * |w (x + h) - w x| + (1 - lam) * (|w x| * |η (x + h) - η x|) := by
    rw [show (1 - lam) * (w (x + h) * η (x + h)) - (1 - lam) * (w x * η x) =
        (1 - lam) * (η (x + h) * (w (x + h) - w x)) +
          lam * (((1 - lam) / lam) * w x * (η (x + h) - η x)) by field_simp [hlam0.ne']; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos h1lam, abs_of_nonneg (hη_range _).1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (hη_range _).2) h1lam.le
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam0, abs_div, abs_of_pos h1lam,
        abs_of_pos hlam0]; exact le_of_eq (by field_simp [hlam0.ne'])
  have h_abs : |(1 - lam) * (w (x + h) * η (x + h)) - (1 - lam) * (w x * η x)| / ‖h‖ ^ s ≤
      (1 - lam) * (|w (x + h) - w x| / ‖h‖ ^ s) +
        lam * (|w x| * |η (x + h) - η x| / (lam * ‖h‖ ^ s)) :=
    (div_le_div_of_nonneg_right (h1.trans (add_le_add le_rfl (mul_le_of_le_one_left
      (by positivity) (by linarith)))) hnrs.le).trans_eq (by field_simp [hlam0.ne', hnrs.ne'])
  have hconv := hA.convexOn.2 (mem_univ (|w (x + h) - w x| / ‖h‖ ^ s))
    (mem_univ (|w x| * |η (x + h) - η x| / (lam * ‖h‖ ^ s))) h1lam.le hlam0.le (by ring)
  simp only [smul_eq_mul] at hconv
  exact (hA.strictMonoOn_Ici.monotoneOn
    (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) h_abs).trans hconv

private lemma nFunction_trunc_rem_pt_le {A : ℝ → ℝ} (hA : IsNFunction A)
    {wx dη lam r s d δ τ k q : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hδ0 : 0 ≤ δ) (hτ0 : 0 ≤ τ)
    (hδτ1 : δ * τ ≤ 1) (hk : 0 ≤ k) (hdη0 : 0 ≤ dη) (hdη : dη ≤ k * δ * τ * r ^ s)
    (hpow : τ * r ^ (-d) = r ^ q) :
    ENNReal.ofReal (A (|wx| * dη / (lam * r ^ s))) * ENNReal.ofReal (r ^ (-d)) ≤
      ENNReal.ofReal δ * ENNReal.ofReal (A (k * |wx| / lam)) * ENNReal.ofReal (r ^ q) := by
  rw [← ENNReal.ofReal_mul (hA.nonneg _), ← ENNReal.ofReal_mul hδ0,
    ← ENNReal.ofReal_mul (mul_nonneg hδ0 (hA.nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr s
  have harg : |wx| * dη / (lam * r ^ s) ≤ (δ * τ) * (k * |wx| / lam) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdη (abs_nonneg _))
      (mul_pos hlam hrs).le).trans_eq (by field_simp [hlam.ne', hrs.ne'])
  have hA_le := (hA.strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by positivity))
    (Set.mem_Ici.2 (by positivity)) harg).trans
    (isNFunction_mul_le_of_le_one hA (mul_nonneg hδ0 hτ0) hδτ1 (by positivity))
  exact (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hr.le _)).trans_eq
    (by rw [← hpow]; ring)

/-- **`Lemma \ref{lema.truncar}` (`arXiv:2502.07568v2`, Section 3, lines 482–490)**:
truncation with damping factor `1 - lam` for `u ∈ E^A(E)`, `0 ≤ η ≤ 1` with
`‖gradient η x‖ ≤ 2`, `0 < δ ≤ 1`, `0 < lam < 1`, and `0 < s < 1`. -/
theorem fracEnergy_one_sub_mul_trunc_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemOrliczHeart A u μ) {η : E → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_range : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_grad : ∀ x, ‖gradient η x‖ ≤ 2)
    {δ lam s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hs0 : 0 < s) (hs1 : s < 1) :
    fracEnergy A μ s (fun x ↦ (1 - lam) * (u x * η (δ • x))) ≤
      ENNReal.ofReal (1 - lam) * fracEnergy A μ s u +
        ENNReal.ofReal (lam * ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) *
          (ENNReal.ofReal δ * ∫⁻ x, ENNReal.ofReal (A (2 * |u x| / lam)) ∂μ +
            ENNReal.ofReal ((1 - s) / s) * ∫⁻ x, ENNReal.ofReal (A (|u x| / lam)) ∂μ) := by
  let w : E → ℝ := hu.aestronglyMeasurable.mk u
  have hw_meas : Measurable w := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : u =ᵐ[μ] w := hu.aestronglyMeasurable.ae_eq_mk
  let v : E → ℝ := fun x ↦ (1 - lam) * (w x * η (δ • x))
  have hv_meas : Measurable v :=
    measurable_const.mul (hw_meas.mul (hη_cd.continuous.measurable.comp (measurable_const_smul δ)))
  have hv_ae : (fun x ↦ (1 - lam) * (u x * η (δ • x))) =ᵐ[μ] v :=
    hw_ae.mono fun x hx ↦ by dsimp only [v]; rw [hx]
  have hw_int : ∀ c : ℝ, ∫⁻ x, ENNReal.ofReal (A (c * |u x| / lam)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (A (c * |w x| / lam)) ∂μ :=
    fun c ↦ lintegral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hw_int1 := hw_int 1; simp only [one_mul] at hw_int1
  rw [fracEnergy_congr_ae A μ s hv_ae, fracEnergy_congr_ae A μ s hw_ae, hw_int 2, hw_int1]
  have hη_lip : ∀ a b : E, |η a - η b| ≤ 2 * ‖a - b‖ := fun a b ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hη_cd.differentiable (by simp)) z)
      (fun z _ ↦ by have h := hη_grad z; rwa [gradient, LinearIsometryEquiv.norm_map] at h)
      (mem_univ b) (mem_univ a)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let F₁ : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (A (|w (p.1 + p.2) - w p.1| / ‖p.2‖ ^ s))
  let F₂ : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (A (|w p.1| * |η (δ • (p.1 + p.2)) - η (δ • p.1)| / (lam * ‖p.2‖ ^ s)))
  have hF₁_meas : Measurable F₁ := ENNReal.continuous_ofReal.measurable.comp
    (hA.continuous.measurable.comp ((continuous_abs.measurable.comp ((hw_meas.comp
      measurable_add).sub (hw_meas.comp measurable_fst))).div
      ((measurable_norm.comp measurable_snd).pow_const s)))
  have hF₂_meas : Measurable F₂ := ENNReal.continuous_ofReal.measurable.comp
    (hA.continuous.measurable.comp (((continuous_abs.measurable.comp (hw_meas.comp
      measurable_fst)).mul ((((hη_cd.continuous.comp (continuous_const_smul δ |>.comp
        continuous_add)).sub (hη_cd.continuous.comp (continuous_const_smul δ |>.comp
          continuous_fst))).abs).measurable)).div
      (measurable_const.mul ((measurable_norm.comp measurable_snd).pow_const s))))
  have h_ball_pt : ∀ h ∈ Metric.ball (0 : E) 1, ∀ x : E,
      F₂ (x, h) * ENNReal.ofReal (‖h‖ ^ (-d)) ≤
        ENNReal.ofReal δ * ENNReal.ofReal (A (2 * |w x| / lam)) *
          ENNReal.ofReal (‖h‖ ^ (1 - s - d)) := fun h hh x ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hh
    rcases eq_or_ne h 0 with rfl | hne
    · simp [F₂, hs0.ne', hA.map_zero]
    have hnr : 0 < ‖h‖ := norm_pos_iff.2 hne
    have hdiff : |η (δ • (x + h)) - η (δ • x)| ≤ 2 * δ * ‖h‖ ^ (1 - s) * ‖h‖ ^ s := by
      have h1 := hη_lip (δ • (x + h)) (δ • x)
      rw [show δ • (x + h) - δ • x = δ • h by rw [smul_add, add_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg hδ0.le, ← mul_assoc] at h1
      exact h1.trans_eq (by rw [mul_assoc (2 * δ), ← Real.rpow_add hnr, sub_add_cancel,
        Real.rpow_one])
    exact nFunction_trunc_rem_pt_le hA hlam0 hnr hδ0.le (by positivity)
      ((mul_le_mul hδ1 (Real.rpow_le_one hnr.le hh.le h1s.le) (by positivity)
        zero_le_one).trans_eq (one_mul 1)) zero_le_two (abs_nonneg _) hdiff
      (by rw [← Real.rpow_add hnr, show 1 - s + -d = 1 - s - d by ring])
  have h_compl_pt : ∀ h ∈ (Metric.ball (0 : E) 1)ᶜ, ∀ x : E,
      F₂ (x, h) * ENNReal.ofReal (‖h‖ ^ (-d)) ≤
        1 * ENNReal.ofReal (A (|w x| / lam)) * ENNReal.ofReal (‖h‖ ^ (-(d + s))) := fun h hh x ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hh
    have hnr : 0 < ‖h‖ := zero_lt_one.trans_le hh
    have hη1 := hη_range (δ • (x + h)); have hη2 := hη_range (δ • x)
    have hdiff : |η (δ • (x + h)) - η (δ • x)| ≤ 1 * 1 * ‖h‖ ^ (-s) * ‖h‖ ^ s := by
      rw [one_mul, one_mul, ← Real.rpow_add hnr, neg_add_cancel, Real.rpow_zero]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [one_mul, ENNReal.ofReal_one] using nFunction_trunc_rem_pt_le hA hlam0 hnr
      zero_le_one (by positivity) (by rw [one_mul]; exact
        Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.2 hs0.le)) zero_le_one
      (abs_nonneg _) hdiff
      (by rw [← Real.rpow_add hnr, show -s + -d = -(d + s) by ring])
  have h_ball_bd : ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
        (∫⁻ x, F₂ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d)) ∂μ ≤
      ENNReal.ofReal (d * μ.real (Metric.ball (0 : E) 1)) *
        (ENNReal.ofReal δ * ∫⁻ x, ENNReal.ofReal (A (2 * |w x| / lam)) ∂μ) := by
    have h1 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (1 - s))
      (lintegral_prod_mul_rpow_le μ measurableSet_ball (fun h x ↦ F₂ (x, h))
        (fun x ↦ ENNReal.ofReal (A (2 * |w x| / lam))) (ENNReal.ofReal δ) ENNReal.ofReal_ne_top
        h_ball_pt) zero_le
    rw [mul_left_comm, lintegral_ball_rpow_one_sub_sub_finrank hs0 hs1] at h1
    exact h1.trans_eq (mul_comm _ _)
  have h_compl_bd : ENNReal.ofReal (1 - s) * ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
        (∫⁻ x, F₂ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d)) ∂μ ≤
      ENNReal.ofReal (d * μ.real (Metric.ball (0 : E) 1)) *
        (ENNReal.ofReal ((1 - s) / s) * ∫⁻ x, ENNReal.ofReal (A (|w x| / lam)) ∂μ) := by
    have h1 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (1 - s))
      (lintegral_prod_mul_rpow_le μ measurableSet_ball.compl (fun h x ↦ F₂ (x, h))
        (fun x ↦ ENNReal.ofReal (A (|w x| / lam))) 1 ENNReal.one_ne_top h_compl_pt) zero_le
    rw [one_mul, mul_left_comm, lintegral_compl_ball_rpow_neg_add_finrank hs0 hs1] at h1
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_mul (div_nonneg h1s.le hs0.le), mul_comm (ENNReal.ofReal ((1 - s) / s)),
      mul_left_comm, mul_comm (∫⁻ x, ENNReal.ofReal (A (|w x| / lam)) ∂μ)]
  have h_x_bound : ∀ h : E, (∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ) *
        ENNReal.ofReal (‖h‖ ^ (-d)) ≤
      ENNReal.ofReal (1 - lam) * ((∫⁻ x, F₁ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d))) +
      ENNReal.ofReal lam * ((∫⁻ x, F₂ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d))) := fun h ↦ by
    have hm1 : Measurable (fun a : E ↦ ENNReal.ofReal (1 - lam) * F₁ (a, h)) :=
      measurable_const.mul (hF₁_meas.comp measurable_prodMk_right)
    have h1 : ∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ ≤
        ENNReal.ofReal (1 - lam) * ∫⁻ x, F₁ (x, h) ∂μ +
          ENNReal.ofReal lam * ∫⁻ x, F₂ (x, h) ∂μ := by
      refine (lintegral_mono fun x ↦ trunc_pointwise_convex_le hA
        (fun z ↦ hη_range (δ • z)) hlam0 hlam1 hs0 h x).trans_eq ?_
      change ∫⁻ a, ENNReal.ofReal (1 - lam) * F₁ (a, h) + ENNReal.ofReal lam * F₂ (a, h) ∂μ = _
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_eq (by ring)
  have hm_normd : Measurable (fun h : E ↦ ENNReal.ofReal (‖h‖ ^ (-d))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_norm.pow_const _)
  have hm_g₁ : Measurable (fun h : E ↦ (∫⁻ x, F₁ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d))) :=
    (hF₁_meas.lintegral_prod_left' (μ := μ)).mul hm_normd
  have hm_g₂ : Measurable (fun h : E ↦ (∫⁻ x, F₂ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d))) :=
    (hF₂_meas.lintegral_prod_left' (μ := μ)).mul hm_normd
  have hm_int1 : Measurable (fun h : E ↦ ENNReal.ofReal (1 - lam) *
      ((∫⁻ x, F₁ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d)))) := measurable_const.mul hm_g₁
  rw [fracEnergy_eq_lintegral_shift hA hv_meas.aemeasurable,
    fracEnergy_eq_lintegral_shift hA hw_meas.aemeasurable]
  refine (mul_le_mul_of_nonneg_left (lintegral_mono h_x_bound) zero_le).trans ?_
  rw [lintegral_add_left hm_int1, lintegral_const_mul _ hm_g₁, lintegral_const_mul _ hm_g₂,
    mul_add, mul_left_comm (ENNReal.ofReal (1 - s)), mul_left_comm (ENNReal.ofReal (1 - s))]
  have h_F₂_split : ENNReal.ofReal (1 - s) * ∫⁻ h, (∫⁻ x, F₂ (x, h) ∂μ) *
        ENNReal.ofReal (‖h‖ ^ (-d)) ∂μ = (ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
        (∫⁻ x, F₂ (x, h) ∂μ) * ENNReal.ofReal (‖h‖ ^ (-d)) ∂μ) + (ENNReal.ofReal (1 - s) *
        ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ, (∫⁻ x, F₂ (x, h) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-d)) ∂μ) := by
    rw [← lintegral_add_compl _ measurableSet_ball, mul_add]
  rw [h_F₂_split]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (a := ENNReal.ofReal lam)
    (add_le_add h_ball_bd h_compl_bd) zero_le).trans_eq ?_)
  rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hlam0.le]

end TruncationBound

section UpperBounds

private lemma exists_standardMollifier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ ρ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ∫ x, ρ x ∂μ = 1 := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hpos : 0 < ∫ x, φ x ∂μ := integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E))
    φ.continuous (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (fun _ ↦ φ.nonneg)
    (by simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)])
  refine ⟨fun x ↦ (∫ y, φ y ∂μ)⁻¹ * φ x, contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.comp_left (g := fun y ↦ (∫ y, φ y ∂μ)⁻¹ * y) (mul_zero _),
    fun _ ↦ mul_nonneg (inv_nonneg.2 hpos.le) φ.nonneg, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

private lemma one_sub_mul_integral_Ioo_rpow_div_self {f : ℝ → ℝ} {s : ℝ} (hs1 : s < 1) :
    (1 - s) * ∫ r in Set.Ioo (0 : ℝ) 1, f (r ^ (1 - s)) / r =
      ∫ ρ in Set.Ioo (0 : ℝ) 1, f ρ / ρ := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  let φ : ℝ → ℝ := fun r ↦ r ^ (1 - s)
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ ((1 - s) * r ^ (-s)) (Set.Ioo (0 : ℝ) 1) r := fun r hr ↦ by
    have hd := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hr.1.ne')
    rw [show 1 - s - 1 = -s by ring] at hd; exact hd.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have h1 := congrArg (fun x : ℝ ↦ x ^ (1 - s)⁻¹) heq
    dsimp only [φ] at h1
    rwa [Real.rpow_rpow_inv hr₁.1.le h1s.ne', Real.rpow_rpow_inv hr₂.1.le h1s.ne'] at h1
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext ρ; refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨Real.rpow_pos_of_pos hr.1 _,
      Real.rpow_lt_one hr.1.le hr.2 h1s⟩, fun hρ ↦ ⟨ρ ^ (1 - s)⁻¹, ⟨Real.rpow_pos_of_pos hρ.1 _,
        Real.rpow_lt_one hρ.1.le hρ.2 (inv_pos.2 h1s)⟩, Real.rpow_inv_rpow hρ.1.le h1s.ne'⟩⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun ρ ↦ f ρ / ρ)
  rw [himg] at hchg; rw [hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hpow : r ^ (-s) / r ^ (1 - s) = r⁻¹ := by
    rw [← Real.rpow_sub hr.1, show -s - (1 - s) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  simp only [φ, smul_eq_mul, abs_of_pos (mul_pos h1s (Real.rpow_pos_of_pos hr.1 _))]
  calc
    (1 - s) * (f (r ^ (1 - s)) / r) = (1 - s) * f (r ^ (1 - s)) * (r ^ (-s) / r ^ (1 - s)) := by
        rw [hpow]; ring
    _ = (1 - s) * r ^ (-s) * (f (r ^ (1 - s)) / r ^ (1 - s)) := by ring

private lemma one_sub_mul_lintegral_ball_linearized_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : ℝ} (hs1 : s < 1) (ξ : E) :
    ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
        ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ ξ (‖h‖⁻¹ • h)|)) *
          ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ =
      ENNReal.ofReal (limitYoungFuncVec A μ ξ) := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  by_cases hE : Subsingleton E
  · have hξ : ξ = 0 := Subsingleton.elim ξ 0
    simp [hξ, limitYoungFuncVec_zero A μ hA.map_zero, hA.map_zero]
  rw [not_subsingleton_iff_nontrivial] at hE
  have hd_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hg_meas : Measurable fun h : E ↦
      ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ ξ (‖h‖⁻¹ • h)|)) *
        ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) :=
    (ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
      ((measurable_norm.pow_const _).mul (continuous_abs.measurable.comp
        ((innerSL ℝ ξ).continuous.measurable.comp
          (measurable_norm.inv.smul measurable_id)))))).mul
      (ENNReal.continuous_ofReal.measurable.comp (measurable_norm.pow_const _))
  have hray_bd : ∀ (ω : Metric.sphere (0 : E) 1) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
      A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r ≤ A ‖ξ‖ * r ^ (-s) := fun ω r hr ↦ by
    have h1 := isNFunction_mul_le_of_le_one hA (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_le_one hr.1.le hr.2.le h1s.le) (abs_nonneg (inner ℝ (ω : E) ξ))
    have h2 := hA.strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (abs_nonneg _))
      (Set.mem_Ici.2 (norm_nonneg ξ))
      ((abs_real_inner_le_norm (ω : E) ξ).trans (by rw [norm_eq_of_mem_sphere ω, one_mul]))
    exact ((div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg hr.1.le _))) hr.1.le).trans_eq (by
      rw [mul_div_right_comm, ← Real.rpow_sub_one hr.1.ne', show 1 - s - 1 = -s by ring]; ring))
  have hdom : IntegrableOn (fun r : ℝ ↦ A ‖ξ‖ * r ^ (-s)) (Set.Ioo (0 : ℝ) 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul _
  have hray_int : ∀ ω : Metric.sphere (0 : E) 1,
      IntegrableOn (fun r : ℝ ↦ A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r) (Set.Ioo (0 : ℝ) 1) :=
    fun ω ↦ by
      have hcont : ContinuousOn (fun r : ℝ ↦ A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r)
          (Set.Ioo (0 : ℝ) 1) := fun r hr ↦ ((hA.continuous.continuousAt.comp
        ((Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).mul continuousAt_const)).div
          continuousAt_id hr.1.ne').continuousWithinAt
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (div_nonneg (hA.nonneg _) hr.1.le)]; exact hray_bd ω r hr
  have h_toReal : ∀ ω : Metric.sphere (0 : E) 1,
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r)) =
        ENNReal.ofReal (∫ r in Set.Ioo (0 : ℝ) 1, A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r) :=
    fun ω ↦ (ofReal_integral_eq_lintegral_ofReal (hray_int ω) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact div_nonneg (hA.nonneg _) hr.1.le)).symm
  have h_sph_int : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦
      ∫ r in Set.Ioo (0 : ℝ) 1, A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r) μ.toSphere := by
    refine Integrable.mono' (integrable_const (A ‖ξ‖ / (1 - s))) ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hm_prod : Measurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
          ENNReal.ofReal (A (p.2 ^ (1 - s) * |inner ℝ (p.1 : E) ξ|) / p.2) :=
        ENNReal.continuous_ofReal.measurable.comp ((hA.continuous.measurable.comp
          ((measurable_snd.pow_const _).mul (continuous_abs.comp ((continuous_subtype_val.comp
            continuous_fst).inner continuous_const)).measurable)).div measurable_snd)
      have h_eq : (fun ω : Metric.sphere (0 : E) 1 ↦
          ∫ r in Set.Ioo (0 : ℝ) 1, A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r) =
          fun ω : Metric.sphere (0 : E) 1 ↦ (∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r)).toReal := by
        ext ω; rw [h_toReal ω, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
          fun r hr ↦ div_nonneg (hA.nonneg _) hr.1.le)]
      rw [h_eq]
      exact (Measurable.lintegral_prod_right' hm_prod).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        div_nonneg (hA.nonneg _) hr.1.le)]
      exact (setIntegral_mono_on (hray_int ω) hdom measurableSet_Ioo (hray_bd ω)).trans_eq
        (by rw [integral_const_mul, integral_Ioo_zero_one_rpow_neg hs1, div_eq_mul_inv])
  rw [lintegral_radialSet_eq_toSphere μ measurableSet_ball measurableSet_Ioo
    Set.Ioo_subset_Ioi_self (fun ω _ hr ↦ mem_ball_smul_sphere_iff ω hr) hg_meas]
  trans ENNReal.ofReal (1 - s) * ∫⁻ ω : Metric.sphere (0 : E) 1, (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (A (r ^ (1 - s) * |inner ℝ (ω : E) ξ|) / r)) ∂μ.toSphere
  · congr 1
    refine lintegral_congr fun ω ↦ setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hnorm : ‖r • (ω : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere ω, mul_one]
    have hpow : r ^ (Module.finrank ℝ E - 1) * r ^ (-(Module.finrank ℝ E : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_natCast r _, Nat.cast_sub hd_pos, Nat.cast_one, ← Real.rpow_add hr.1,
        show (Module.finrank ℝ E : ℝ) - 1 + -(Module.finrank ℝ E : ℝ) = (-1 : ℝ) by ring,
        Real.rpow_neg_one]
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul, ← ENNReal.ofReal_mul (hA.nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _), real_inner_comm ξ (ω : E)]
    congr 1; rw [mul_left_comm, hpow, ← div_eq_mul_inv]
  · simp_rw [h_toReal]
    rw [← ofReal_integral_eq_lintegral_ofReal h_sph_int (ae_of_all _ fun ω ↦
        setIntegral_nonneg measurableSet_Ioo fun r hr ↦ div_nonneg (hA.nonneg _) hr.1.le),
      ← ENNReal.ofReal_mul h1s.le, limitYoungFuncVec_eq_integral_toSphere_Ioo hA ξ,
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      one_sub_mul_integral_Ioo_rpow_div_self (f := fun ρ ↦ A (ρ * |inner ℝ (ω : E) ξ|)) hs1)

private lemma lintegral_shift_le_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) {s : ℝ} (hs0 : 0 < s) (h : E) :
    ∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v x) (‖h‖⁻¹ • h)|)) ∂μ := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [hs0.ne', hA.map_zero]
  have hnr : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hv_grad_cont : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)
  let ω : E := ‖h‖⁻¹ • h
  have h_ftc : ∀ x : E, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v (x + t • h)) ω|)) := fun x ↦ by
    let g : ℝ → ℝ := fun t ↦ ‖h‖ ^ (1 - s) * |inner ℝ (gradient v (x + t • h)) ω|
    have hg_cont : Continuous g := continuous_const.mul (continuous_abs.comp
      ((hv_grad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
        continuous_const))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ v (x + τ • h)) (inner ℝ (gradient v (x + t • h)) h) t :=
      fun t _ ↦ by
        have hl : HasDerivAt (fun τ : ℝ ↦ x + τ • h) h t := by
          simpa using ((hasDerivAt_id t).smul_const h).const_add x
        simpa only [Function.comp_def, gradient, InnerProductSpace.toDual_symm_apply] using
          (hv.differentiable one_ne_zero (x + t • h)).hasFDerivAt.comp_hasDerivAt t hl
    have hint_d : IntervalIntegrable (fun t ↦ inner ℝ (gradient v (x + t • h)) h) volume 0 1 :=
      ((hv_grad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
        continuous_const).intervalIntegrable 0 1
    have h_eq : v (x + h) - v x =
        ‖h‖ * ∫ t in (0 : ℝ)..1, inner ℝ (gradient v (x + t • h)) ω := by
      have h1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d).symm
      simp only [zero_smul, add_zero, one_smul] at h1
      rw [h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← real_inner_smul_right, show ‖h‖ • ω = h by simp [ω, smul_smul, mul_inv_cancel₀ hnr.ne']]
    have hpow : ‖h‖ / ‖h‖ ^ s = ‖h‖ ^ (1 - s) :=
      ((Real.rpow_sub hnr 1 s).trans (by rw [Real.rpow_one])).symm
    have h_quot : |v (x + h) - v x| / ‖h‖ ^ s ≤ ∫ t in Set.Ioc (0 : ℝ) 1, g t := by
      rw [h_eq, abs_mul, abs_of_nonneg hnr.le, mul_div_right_comm, hpow,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
        (by positivity)).trans_eq (intervalIntegral.integral_const_mul _ _).symm
    have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hAg_int : Integrable (fun t ↦ A (g t)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ((hA.continuous.comp hg_cont).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have h_jen := ConvexOn.map_integral_le
      (hA.convexOn.subset (Set.subset_univ _) (convex_Ici 0)) hA.continuous.continuousOn
      isClosed_Ici (ae_of_all _ fun t ↦ Set.mem_Ici.2 (by positivity))
      ((hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) hAg_int
    have hmono := hA.strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by positivity))
      (Set.mem_Ici.2 (integral_nonneg fun _ ↦ by positivity)) h_quot
    exact (ENNReal.ofReal_le_ofReal (hmono.trans h_jen)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hAg_int (ae_of_all _ fun _ ↦ hA.nonneg _))
  let Φ : E × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v (p.1 + p.2 • h)) ω|))
  have hΦ_meas : AEMeasurable Φ (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp ((hv_grad_cont.comp
        (continuous_fst.add (continuous_snd.smul continuous_const))).inner
          continuous_const).measurable)))).aemeasurable
  calc
    ∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ
        ≤ ∫⁻ x, (∫⁻ t in Set.Ioc (0 : ℝ) 1, Φ (x, t)) ∂μ := lintegral_mono h_ftc
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, (∫⁻ x, Φ (x, t) ∂μ) := lintegral_lintegral_swap hΦ_meas
    _ = ∫⁻ _ in Set.Ioc (0 : ℝ) 1,
          (∫⁻ x, ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v x) ω|)) ∂μ) :=
        setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ lintegral_add_right_eq_self
          (fun y ↦ ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v y) ω|))) (t • h)
    _ = ∫⁻ x, ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v x) ω|)) ∂μ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma lintegral_ball_fracEnergy_le_classical {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
        (∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ≤
      limitEnergyClassical A μ v := by
  have hv_grad_cont : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)
  have hΨ_meas : AEMeasurable (fun p : E × E ↦
      ENNReal.ofReal (A (‖p.1‖ ^ (1 - s) * |inner ℝ (gradient v p.2) (‖p.1‖⁻¹ • p.1)|)) *
        ENNReal.ofReal (‖p.1‖ ^ (-(Module.finrank ℝ E : ℝ))))
      ((μ.restrict (Metric.ball (0 : E) 1)).prod μ) :=
    ((ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
      (((measurable_norm.comp measurable_fst).pow_const _).mul
        (continuous_abs.measurable.comp (continuous_inner.measurable.comp
          ((hv_grad_cont.measurable.comp measurable_snd).prodMk
            ((measurable_norm.comp measurable_fst).inv.smul measurable_fst))))))).mul
      (ENNReal.continuous_ofReal.measurable.comp
        ((measurable_norm.comp measurable_fst).pow_const _))).aemeasurable
  calc
    ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
        (∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ
        ≤ ENNReal.ofReal (1 - s) * ∫⁻ h in Metric.ball (0 : E) 1,
            (∫⁻ x, ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v x) (‖h‖⁻¹ • h)|)) *
              ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ) ∂μ :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun h _ ↦
            (mul_le_mul_of_nonneg_right (lintegral_shift_le_gradient hA hv hs0 h) zero_le).trans_eq
              (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm) zero_le
    _ = ENNReal.ofReal (1 - s) * ∫⁻ x, (∫⁻ h in Metric.ball (0 : E) 1,
            ENNReal.ofReal (A (‖h‖ ^ (1 - s) * |inner ℝ (gradient v x) (‖h‖⁻¹ • h)|)) *
              ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ) ∂μ := by
          rw [lintegral_lintegral_swap hΨ_meas]
    _ = ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (gradient v x)) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x ↦
            one_sub_mul_lintegral_ball_linearized_eq hA hs1 (gradient v x)
    _ = limitEnergyClassical A μ v := (limitEnergyClassical_def A μ v).symm

private lemma lintegral_compl_ball_fracEnergy_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (1 - s) * ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
        (∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ≤
      ENNReal.ofReal (((1 - s) / s) *
        ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) *
        ∫⁻ x, ENNReal.ofReal (A (2 * |v x|)) ∂μ := by
  have h_compl : ∀ h ∈ (Metric.ball (0 : E) 1)ᶜ,
      (∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ E : ℝ))) ≤
        (∫⁻ x, ENNReal.ofReal (A (2 * |v x|)) ∂μ) *
          ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) := fun h hh ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hh
    have hnr : 0 < ‖h‖ := zero_lt_one.trans_le hh
    have hτ1 : ‖h‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.2 hs0.le)
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hpt : ∀ x : E, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ≤
        ENNReal.ofReal (‖h‖ ^ (-s)) * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (A (2 * |v (x +
          h)|)) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (A (2 * |v x|))) := fun x ↦ by
      rw [← ENNReal.ofReal_mul hhalf, ← ENNReal.ofReal_mul hhalf,
        ← ENNReal.ofReal_add (mul_nonneg hhalf (hA.nonneg _)) (mul_nonneg hhalf (hA.nonneg _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hnr.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_tri : |v (x + h) - v x| ≤
        (1 / 2 : ℝ) * (2 * |v (x + h)|) + (1 / 2 : ℝ) * (2 * |v x|) :=
        (abs_sub (v (x + h)) (v x)).trans_eq (by ring)
      have harg : |v (x + h) - v x| / ‖h‖ ^ s ≤
          ‖h‖ ^ (-s) * ((1 / 2 : ℝ) * (2 * |v (x + h)|) + (1 / 2 : ℝ) * (2 * |v x|)) :=
        (div_le_div_of_nonneg_right h_tri (by positivity)).trans_eq
          (by rw [div_eq_inv_mul, Real.rpow_neg hnr.le])
      have hconv := hA.convexOn.2 (mem_univ (2 * |v (x + h)|)) (mem_univ (2 * |v x|))
        hhalf hhalf (by norm_num)
      simp only [smul_eq_mul] at hconv
      exact ((hA.strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by positivity))
        (Set.mem_Ici.2 (by positivity)) harg).trans (isNFunction_mul_le_of_le_one hA (by positivity)
          hτ1 (by positivity))).trans (mul_le_mul_of_nonneg_left hconv (by positivity))
    have hm_shift : Measurable fun x : E ↦
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (A (2 * |v (x + h)|)) :=
      measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp (hv.continuous.measurable.comp
          (measurable_id.add_const h))))))
    have h_int_x : ∫⁻ x, ENNReal.ofReal (A (|v (x + h) - v x| / ‖h‖ ^ s)) ∂μ ≤
        ENNReal.ofReal (‖h‖ ^ (-s)) * ∫⁻ x, ENNReal.ofReal (A (2 * |v x|)) ∂μ := by
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_shift,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right_eq_self (fun y ↦ ENNReal.ofReal (A (2 * |v y|))) h, ← add_mul,
        ← ENNReal.ofReal_add hhalf hhalf, add_halves, ENNReal.ofReal_one, one_mul]
    refine (mul_le_mul_of_nonneg_right h_int_x zero_le).trans_eq ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hnr.le _), ← Real.rpow_add hnr,
      show -s + -(Module.finrank ℝ E : ℝ) = -((Module.finrank ℝ E : ℝ) + s) by ring, mul_comm]
  have hm_rpow : Measurable (fun h : E ↦
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + s)))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_norm.pow_const _)
  refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball.compl h_compl)
    zero_le).trans_eq ?_
  rw [lintegral_const_mul _ hm_rpow, mul_left_comm,
    lintegral_compl_ball_rpow_neg_add_finrank hs0 hs1,
    mul_comm]

/-- **Upper bound for `C¹` functions (`Lemma \ref{lema.cota}` smooth case)**: for any
`v ∈ C^1(E)` and `0 < s < 1`, `fracEnergy A μ s v` is bounded above by
`limitEnergyClassical A μ v +`
`ENNReal.ofReal (((1 - s) / s) * (d * μ.real (ball 0 1))) *`
`∫⁻ x, ENNReal.ofReal (A (2 * |v x|)) ∂μ`. -/
theorem fracEnergy_le_limitEnergyClassical_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fracEnergy A μ s v ≤
      limitEnergyClassical A μ v +
        ENNReal.ofReal (((1 - s) / s) *
          ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) *
          ∫⁻ x, ENNReal.ofReal (A (2 * |v x|)) ∂μ := by
  by_cases hE : Subsingleton E
  · have hconst : ∀ y z : E, v y - v z = 0 := fun y z ↦
      sub_eq_zero.2 (congrArg v (Subsingleton.elim y z))
    have h0 : fracEnergy A μ s v = 0 := by
      simp [fracEnergy_def, fracEnergyDensity_def, hconst, hA.map_zero]
    rw [h0]; exact zero_le
  rw [fracEnergy_eq_lintegral_shift hA hv.continuous.aemeasurable,
    ← lintegral_add_compl (s := Metric.ball (0 : E) 1) _ measurableSet_ball, mul_add]
  exact add_le_add (lintegral_ball_fracEnergy_le_classical hA hv hs0 hs1)
    (lintegral_compl_ball_fracEnergy_le hA hv hs0 hs1)

private lemma fracEnergy_eq_lintegral_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    (s : ℝ) {u : E → ℝ} (hu : AEMeasurable u μ) :
    fracEnergy A μ s u =
      ENNReal.ofReal (1 - s) * ∫⁻ p : E × E,
        ENNReal.ofReal (A (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ s) *
          ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂(μ.prod μ) := by
  have hm_prod : AEMeasurable (fun p : E × E ↦
      ENNReal.ofReal (A (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ s) *
        ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))) (μ.prod μ) :=
    ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hA.continuous.measurable.comp_aemeasurable ((continuous_abs.measurable.comp_aemeasurable
        ((hu.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))).sub
          (hu.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))))).div
        ((continuous_norm.comp (continuous_fst.sub
          continuous_snd)).measurable.pow_const s).aemeasurable))).mul
      (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.pow_const _)).aemeasurable).congr
      (Eventually.of_forall fun p ↦ (ENNReal.ofReal_mul (hA.nonneg _)).symm)
  rw [fracEnergy_def, lintegral_prod _ hm_prod, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ by dsimp only; exact fracEnergyDensity_def A μ s u x

/-- **`Lemma \ref{lema.cota}` (`arXiv:2502.07568v2`, Section 3, lines 672–678)**:
global upper bound `fracEnergy A μ s u ≤ limitEnergy A μ u + ((1 - s) / s) * d * ω_d * ∫ A(2|u|)`
for every `u ∈ E^A(E)` and `0 < s < 1`. -/
theorem fracEnergy_le_limitEnergy_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemOrliczHeart A u μ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fracEnergy A μ s u ≤
      limitEnergy A μ u +
        ENNReal.ofReal (((1 - s) / s) *
          ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) *
          ∫⁻ x, ENNReal.ofReal (A (2 * |u x|)) ∂μ := by
  obtain ⟨ρ, hρ_cd, hρ_cpt, hρ_nn, hρ_int⟩ := exists_standardMollifier μ
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_loc : LocallyIntegrable u μ := MemOrlicz.locallyIntegrable hA (hu.memOrlicz hA)
  have h_moll_cd : ∀ m : ℕ, ContDiff ℝ 1 (mollify μ ρ (ε m) u) := fun m ↦ by
    rw [mollify_def]
    exact ((hasCompactSupport_mollifierKernel hρ_cpt (hε_pos m).ne').contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip hu_loc
      (contDiff_mollifierKernel hρ_cd (ε m))).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)
  let B : ℝ≥0∞ := limitEnergy A μ u + ENNReal.ofReal (((1 - s) / s) *
      ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1))) *
      ∫⁻ x, ENNReal.ofReal (A (2 * |u x|)) ∂μ
  have h_moll_bd : ∀ m : ℕ, fracEnergy A μ s (mollify μ ρ (ε m) u) ≤ B := fun m ↦
    (fracEnergy_le_limitEnergyClassical_add hA (h_moll_cd m) hs0 hs1).trans
      (add_le_add (limitEnergyClassical_mollify_le_limitEnergy hA hρ_cd hρ_cpt hρ_nn hρ_int hu_loc
          (hε_pos m))
        (mul_le_mul_of_nonneg_left (lintegral_nFunction_mollify_le hA hρ_cd hρ_nn hρ_int hu_loc
          (hε_pos m) zero_le_two) zero_le))
  have h_ex : ∀ j : ℕ, ∃ m : ℕ, ∫⁻ x in Metric.closedBall (0 : E) ((j : ℝ) + 1),
        ‖mollify μ ρ (ε m) u x - u x‖ₑ ∂μ ≤ (2 : ℝ≥0∞)⁻¹ ^ j := fun j ↦ by
    obtain ⟨m, hm⟩ := ((tendsto_setLIntegral_enorm_mollify_sub hρ_cd hρ_cpt hρ_nn hρ_int hu_loc
      hε_pos hε_tend (isCompact_closedBall (0 : E) ((j : ℝ) + 1))).eventually (Iio_mem_nhds
        (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) j))).exists
    exact ⟨m, hm.le⟩
  choose φ hφ using h_ex
  let u_sub : ℕ → E → ℝ := fun j ↦ mollify μ ρ (ε (φ j)) u
  have h_ae_conv : ∀ᵐ x ∂μ, Tendsto (fun j ↦ u_sub j x) atTop (𝓝 (u x)) := by
    have h_ball_ae : ∀ R : ℕ, ∀ᵐ x ∂(μ.restrict (Metric.closedBall (0 : E) ((R : ℝ) + 1))),
        Tendsto (fun j ↦ u_sub j x) atTop (𝓝 (u x)) := fun R ↦ by
      have h_sum : ∀ j : ℕ, AEMeasurable (fun x ↦ ‖u_sub (j + R) x - u x‖ₑ)
          (μ.restrict (Metric.closedBall (0 : E) ((R : ℝ) + 1))) := fun j ↦
        ((h_moll_cd (φ (j + R))).continuous.aestronglyMeasurable.sub
          hu.aestronglyMeasurable).restrict.eNorm
      have hS_lt : ∫⁻ x in Metric.closedBall (0 : E) ((R : ℝ) + 1),
          (∑' j : ℕ, ‖u_sub (j + R) x - u x‖ₑ) ∂μ < ∞ := by
        rw [lintegral_tsum h_sum]
        calc
          ∑' j : ℕ, ∫⁻ x in Metric.closedBall (0 : E) ((R : ℝ) + 1), ‖u_sub (j + R) x - u x‖ₑ ∂μ
              ≤ ∑' j : ℕ, ∫⁻ x in Metric.closedBall (0 : E) (((j + R : ℕ) : ℝ) + 1),
                  ‖u_sub (j + R) x - u x‖ₑ ∂μ := tsum_le_tsum fun j ↦
                lintegral_mono_set (Metric.closedBall_subset_closedBall (by push_cast; linarith))
          _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j := (tsum_le_tsum fun j ↦ hφ (j + R)).trans
                (tsum_le_tsum fun j ↦ pow_le_pow_of_le_one (by positivity)
                  (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) (Nat.le_add_right j R))
          _ < ∞ := by rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.2 (by norm_num)
      filter_upwards [ae_lt_top' (AEMeasurable.tsum h_sum) hS_lt.ne] with x hx
      exact (tendsto_add_atTop_iff_nat R).1 (tendsto_iff_norm_sub_tendsto_zero.2
        (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)).congr fun j ↦ toReal_eNorm _))
    rw [ae_iff, show {x : E | ¬ Tendsto (fun j ↦ u_sub j x) atTop (𝓝 (u x))} =
        ⋃ R : ℕ, Metric.closedBall (0 : E) ((R : ℝ) + 1) ∩
          {x : E | ¬ Tendsto (fun j ↦ u_sub j x) atTop (𝓝 (u x))} from by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hx ↦ let ⟨R, hR⟩ := exists_nat_gt ‖x‖; ⟨R, by linarith, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩]
    refine measure_iUnion_null fun R ↦ ?_
    have h1 := ae_iff.1 (h_ball_ae R)
    rwa [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet, Set.inter_comm] at h1
  let F : ℕ → E × E → ℝ≥0∞ := fun j p ↦ ENNReal.ofReal
    (A (|u_sub j p.1 - u_sub j p.2| / ‖p.1 - p.2‖ ^ s) * ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))
  let F_lim : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (A (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ s) * ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦ ENNReal.continuous_ofReal.measurable.comp
    ((hA.continuous.measurable.comp ((continuous_abs.measurable.comp
      (((h_moll_cd (φ j)).continuous.measurable.comp measurable_fst).sub
        ((h_moll_cd (φ j)).continuous.measurable.comp measurable_snd))).div
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const s))).mul
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _))
  have hF_ae : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun j ↦ F j p) atTop (𝓝 (F_lim p)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae h_ae_conv,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h_ae_conv] with p hp1 hp2
    rcases eq_or_ne p.1 p.2 with hpeq | _
    · simp [F, F_lim, hpeq, hs0.ne', hA.map_zero]
    · exact (ENNReal.continuous_ofReal.comp ((hA.continuous.comp
        (continuous_abs.div_const _)).mul continuous_const)).continuousAt.tendsto.comp (hp1.sub hp2)
  have h_fatou : ∫⁻ p : E × E, F_lim p ∂(μ.prod μ) ≤
      liminf (fun j ↦ ∫⁻ p : E × E, F j p ∂(μ.prod μ)) atTop :=
    (lintegral_congr_ae (hF_ae.mono fun p hp ↦ hp.liminf_eq.symm)).trans_le
      (lintegral_liminf_le hF_meas)
  have h_c0 : ENNReal.ofReal (1 - s) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hs1)).ne'
  have h_liminf_le : liminf (fun j ↦ ∫⁻ p : E × E, F j p ∂(μ.prod μ)) atTop ≤
      B / ENNReal.ofReal (1 - s) := by
    refine (liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)).trans_eq (liminf_const _)
    rw [ENNReal.le_div_iff_mul_le (Or.inl h_c0) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ← fracEnergy_eq_lintegral_prod hA s (h_moll_cd (φ j)).continuous.aemeasurable]
    exact h_moll_bd (φ j)
  rw [fracEnergy_eq_lintegral_prod hA s hu.aestronglyMeasurable.aemeasurable]
  exact (mul_le_mul_of_nonneg_left (h_fatou.trans h_liminf_le) zero_le).trans_eq
    (ENNReal.mul_div_cancel h_c0 ENNReal.ofReal_ne_top)

private lemma limsup_fracEnergy_le_limitEnergy_filter {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemOrliczHeart A u μ) {l : Filter α} [l.NeBot] {s : α → ℝ}
    (hs01 : ∀ᶠ a in l, 0 < s a ∧ s a < 1) (hs_tend : Tendsto s l (𝓝 1)) :
    limsup (fun a ↦ fracEnergy A μ (s a) u) l ≤ limitEnergy A μ u := by
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (A (2 * |u x|)) ∂μ
  have hM_lt : M < ∞ := lt_of_eq_of_lt (lintegral_congr fun x ↦ by
    rw [Real.norm_eq_abs, div_eq_mul_inv, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num, mul_comm])
    ((memOrliczHeart_iff.1 hu).2 (1 / 2) (by norm_num))
  let C : ℝ := (Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1)
  have h_err : Tendsto (fun a ↦ ENNReal.ofReal (((1 - s a) / s a) * C) * M) l (𝓝 0) := by
    have h2 : Tendsto (fun a ↦ ((1 - s a) / s a) * C) l (𝓝 0) := by
      simpa [Pi.div_def] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_tend).div
        hs_tend one_ne_zero).mul tendsto_const_nhds
    simpa [zero_mul] using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (Or.inr hM_lt.ne)
  have h_rhs : Tendsto (fun a ↦ limitEnergy A μ u + ENNReal.ofReal (((1 - s a) / s a) * C) * M)
      l (𝓝 (limitEnergy A μ u)) := by simpa using tendsto_const_nhds.add h_err
  exact (limsup_le_limsup (hs01.mono fun a ha ↦
    fracEnergy_le_limitEnergy_add hA hu ha.1 ha.2)).trans_eq h_rhs.limsup_eq

/-- **Continuous `limsup` inequality (`Lemma \ref{lema.cota}`, `arXiv:2502.07568v2`)**:
for every $N$-function `A` and `u ∈ E^A(E)`,
`limsup_{s ↗ 1} fracEnergy A μ s u ≤ limitEnergy A μ u`. -/
theorem limsup_fracEnergy_le_limitEnergy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemOrliczHeart A u μ) :
    limsup (fun s ↦ fracEnergy A μ s u) (𝓝[<] 1) ≤ limitEnergy A μ u :=
  limsup_fracEnergy_le_limitEnergy_filter hA hu (Ioo_mem_nhdsLT zero_lt_one)
    continuousWithinAt_id.tendsto

/-- **Sequential `limsup` inequality (`Lemma \ref{lema.cota}`, `arXiv:2502.07568v2`)**:
for every $N$-function `A`, `u ∈ E^A(E)`, and sequence `s k ∈ (0, 1)` with `s k → 1`,
`limsup_{k → ∞} fracEnergy A μ (s k) u ≤ limitEnergy A μ u`. -/
theorem limsup_seq_fracEnergy_le_limitEnergy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemOrliczHeart A u μ) {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k)
    (hs1 : ∀ k, s k < 1) (hs_tend : Tendsto s atTop (𝓝 1)) :
    limsup (fun k ↦ fracEnergy A μ (s k) u) atTop ≤ limitEnergy A μ u :=
  limsup_fracEnergy_le_limitEnergy_filter hA hu (Eventually.of_forall fun k ↦ ⟨hs0 k, hs1 k⟩)
    hs_tend

end UpperBounds

end Papers.arxiv_2502_07568
