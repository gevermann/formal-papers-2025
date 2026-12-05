module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2501_08657.OperatorCalculus

/-!
# One-Dimensional Conformal Profile and Möbius Identity

Defines the one-dimensional conformal profile $g(t) = (1 + t^2)^{-1/4}$ and proves the exact
fractional operator identity $(-\Delta)^{1/4} g(t) = c_0 (1 + t^2)^{-3/4}$ via Möbius change of
variables, used in the counterexample to literal `Lemma \ref{stability}` without global lower
semicontinuity.

## Main declarations

* `Papers.«arxiv-2501.08657».g1D`: one-dimensional conformal profile $(1 + t^2)^{-1/4}$.
* `Papers.«arxiv-2501.08657».g1DIntegrand`, `Papers.«arxiv-2501.08657».g1DIntegral`,
  `Papers.«arxiv-2501.08657».c0Val`: $1/2$-fractional difference integrand, integral, and positive
  constant $c_0$.
* `Papers.«arxiv-2501.08657».g1DIntegral_eq`: conformal Möbius identity
  `g1DIntegral t = -c0Val * (1 + t ^ 2) ^ (-(3 / 4 : ℝ))`.

## Source correspondence

Supports the erratum counterexample for `arXiv:2501.08657` (`main.tex`): Appendix A
(`Lemma \ref{stability}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Set Topology

/-! ### One-dimensional conformal profile `g1D` -/

section ConformalProfile

/-- One-dimensional conformal profile $g(t) = (1 + t^2)^{-1/4}$. -/
def g1D (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(1 / 4 : ℝ))

theorem g1D_def : g1D = fun t : ℝ ↦ (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) := by rfl

theorem g1D_apply (t : ℝ) : g1D t = (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) := by rfl

/-- Evenness of `g1D`. -/
theorem g1D_even (t : ℝ) : g1D (-t) = g1D t := by
  simp only [g1D_apply, neg_sq]

/-- Strict positivity of `g1D`. -/
theorem g1D_pos (t : ℝ) : 0 < g1D t := by
  rw [g1D_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Value of `g1D` at zero. -/
theorem g1D_zero : g1D 0 = 1 := by simp [g1D_apply]

/-- Global upper bound `g1D t ≤ 1`. -/
theorem g1D_le_one (t : ℝ) : g1D t ≤ 1 := by
  rw [g1D_apply]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) (by norm_num)

/-- $C^2$ regularity of `g1D`. -/
theorem contDiff_g1D : ContDiff ℝ 2 g1D := by
  rw [g1D_def]
  exact ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_id.pow 2))
    fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

end ConformalProfile

/-! ### Conformal / Möbius identity for `g1D` -/

section MobiusIdentity

/-- Second-difference integrand $(g(t + \tau) + g(t - \tau) - 2 g(t)) / \tau^{3/2}$ for
$s = 1/4$. -/
def g1DIntegrand (t τ : ℝ) : ℝ :=
  (g1D (t + τ) + g1D (t - τ) - 2 * g1D t) / τ ^ (3 / 2 : ℝ)

theorem g1DIntegrand_def (t τ : ℝ) :
    g1DIntegrand t τ = (g1D (t + τ) + g1D (t - τ) - 2 * g1D t) / τ ^ (3 / 2 : ℝ) := by rfl

/-- Principal one-dimensional $1/2$-fractional integral of `g1D` at $t$. -/
def g1DIntegral (t : ℝ) : ℝ := ∫ τ in Set.Ioi (0 : ℝ), g1DIntegrand t τ

theorem g1DIntegral_def (t : ℝ) :
    g1DIntegral t = ∫ τ in Set.Ioi (0 : ℝ), g1DIntegrand t τ := by rfl

/-- Positive normalizing constant $c_0 = -\mathrm{g1DIntegral}\,0$. -/
def c0Val : ℝ := -g1DIntegral 0

theorem c0Val_def : c0Val = -g1DIntegral 0 := by rfl

private def g1DCut (t ε : ℝ) : ℝ := ∫ τ in Set.Ioi ε, g1DIntegrand t τ

private lemma lastCoord_fin2_local (x : EuclideanSpace ℝ (Fin 2)) : lastCoord x = x 1 := by
  rw [lastCoord_apply (by norm_num)]; rfl

private lemma contDiff_coord2_local (i : Fin 2) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma integrableOn_g1DIntegrand (t : ℝ) :
    IntegrableOn (g1DIntegrand t) (Set.Ioi 0) := by
  let gLift : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ g1D (x 0)
  have hgLift_cd : ContDiff ℝ 2 gLift := contDiff_g1D.comp (contDiff_coord2_local 0)
  have hgLiftS : MemGrowthSpace (1 / 4) gLift :=
    MemGrowthSpaceOn.of_bounded (by norm_num) (halfSpacePos 2) hgLift_cd.continuous.measurable
      (M := 1) fun x ↦ by rw [abs_of_pos (g1D_pos _)]; exact g1D_le_one _
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 1]
  have hx : x ∈ halfSpacePos 2 := by rw [mem_halfSpacePos_iff, lastCoord_fin2_local]; simp [x]
  obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt (hgLift_cd.contDiffAt (x := x))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hint := integrableOn_secondDiffIntegrand (by norm_num) (by norm_num) hgLiftS hx hq
    (by simp [e0] : ‖e0‖ = 1)
  refine hint.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  simp only [secondDiffIntegrand_def, g1DIntegrand_def, gLift, x, e0, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  norm_num

/-- Strict positivity of `c0Val`. -/
theorem c0Val_pos : 0 < c0Val := by
  have heq : c0Val = ∫ τ in Set.Ioi (0 : ℝ), (2 * (1 - g1D τ)) / τ ^ (3 / 2 : ℝ) := by
    rw [c0Val_def, g1DIntegral_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    simp only [g1DIntegrand_def, zero_add, zero_sub, g1D_even, g1D_zero, mul_one]; ring
  have hint : IntegrableOn (fun τ : ℝ ↦ (2 * (1 - g1D τ)) / τ ^ (3 / 2 : ℝ)) (Set.Ioi 0) := by
    refine (integrableOn_g1DIntegrand 0).neg.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, g1DIntegrand_def, zero_add, zero_sub, g1D_even, g1D_zero, mul_one]
    ring
  rw [heq]
  have hnn : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ (2 * (1 - g1D τ)) / τ ^ (3 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (g1D_le_one τ)))
      (Real.rpow_nonneg hτ.le _)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hτ ↦ lt_of_lt_of_le zero_lt_one hτ.1
  have hmono := setIntegral_mono_set hint hnn hsub.eventuallySubset
  let c_lo : ℝ := (2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) / (2 : ℝ) ^ (3 / 2 : ℝ)
  have hc_lo_pos : 0 < c_lo :=
    div_pos (mul_pos zero_lt_two (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))))
      (Real.rpow_pos_of_pos zero_lt_two _)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c_lo) (Set.Icc 1 2) :=
    integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hle_icc : ∫ _ in Set.Icc (1 : ℝ) 2, c_lo ≤
      ∫ τ in Set.Icc (1 : ℝ) 2, (2 * (1 - g1D τ)) / τ ^ (3 / 2 : ℝ) := by
    refine setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Icc fun τ hτ ↦ ?_
    have hg_le : g1D τ ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [g1D_apply]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_two (by nlinarith [hτ.1]) (by norm_num)
    have hnum_ge : (2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 2 * (1 - g1D τ) := by linarith
    have hnum_ub : 0 ≤ 2 * (1 - g1D τ) := by linarith [g1D_le_one τ]
    exact div_le_div₀ hnum_ub hnum_ge (Real.rpow_pos_of_pos (by linarith [hτ.1]) _)
      (Real.rpow_le_rpow (by linarith [hτ.1]) hτ.2 (by norm_num))
  have hconst_val : ∫ _ in Set.Icc (1 : ℝ) 2, c_lo = c_lo := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
  linarith

private lemma g1DIntegral_neg (t : ℝ) : g1DIntegral (-t) = g1DIntegral t := by
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  simp only [g1DIntegrand_def]
  have h1 : g1D (-t + τ) = g1D (t - τ) := by rw [← g1D_even]; congr 1; ring
  have h2 : g1D (-t - τ) = g1D (t + τ) := by rw [← g1D_even]; congr 1; ring
  rw [h1, h2, g1D_even]; ring

private lemma tendsto_g1DCut (t : ℝ) :
    Tendsto (g1DCut t) (𝓝[>] 0) (𝓝 (g1DIntegral t)) := by
  have hint := integrableOn_g1DIntegrand t
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂volume.restrict (Set.Ioi 0),
      ‖(Set.Ioi ε).indicator (g1DIntegrand t) τ‖ ≤ ‖g1DIntegrand t τ‖ :=
    Eventually.of_forall fun ε ↦ Eventually.of_forall fun τ ↦ by
      by_cases hτ : τ ∈ Set.Ioi ε <;> simp [hτ]
  have hlim : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun ε : ℝ ↦ (Set.Ioi ε).indicator (g1DIntegrand t) τ) (𝓝[>] 0)
        (𝓝 (g1DIntegrand t τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (Set.Ioi ε).indicator (g1DIntegrand t) τ = g1DIntegrand t τ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ)] with ε (hε : ε < τ)
      exact Set.indicator_of_mem hε _
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  have ht := tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖g1DIntegrand t τ‖)
    (Eventually.of_forall fun ε ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
    hbd hint.norm hlim
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hε.le)]
  rfl

private lemma integrableOn_g1D_div_rpow {a ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun τ : ℝ ↦ g1D (a + τ) / τ ^ (3 / 2 : ℝ)) (Set.Ioi ε) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hε).mono' ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (ContinuousOn.div
      (contDiff_g1D.continuous.comp (continuous_const.add continuous_id)).continuousOn
      (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (hε.trans hτ).ne')
      fun τ hτ ↦ (Real.rpow_pos_of_pos (hε.trans hτ) _).ne') measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : ε < τ)
    have hτ0 : 0 < τ := hε.trans hτ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (g1D_pos _), abs_of_pos (Real.rpow_pos_of_pos hτ0 _),
      Real.rpow_neg hτ0.le, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (g1D_le_one _) (Real.rpow_nonneg hτ0.le _)

private lemma integral_image_changeVar {f f' g : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hf : InjOn f s) (him : f '' s = t) :
    ∫ y in t, g y = ∫ x in s, |f' x| * g (f x) := by
  rw [← him, integral_image_eq_integral_abs_deriv_smul hs hf' hf g]; simp only [smul_eq_mul]

private lemma setIntegral_split_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Set.Ioi a)) :
    ∫ x in Set.Ioi a, f x = (∫ x in Set.Ioo a b, f x) + ∫ x in Set.Ioi b, f x := by
  have heq : Set.Ioi a = Set.Ioo a b ∪ Set.Ici b := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hx ↦ (lt_or_ge x b).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left hab.trans_le⟩
  have hae : Set.Ioi a =ᵐ[volume] Set.Ioo a b ∪ Set.Ioi b := by
    rw [heq]; exact .union .rfl Ioi_ae_eq_Ici.symm
  have hdisj : Disjoint (Set.Ioo a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2).false
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Set.Ioo_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hab.le))]

private lemma setIntegral_split_Iio {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Set.Iio b)) :
    ∫ x in Set.Iio b, f x = (∫ x in Set.Iio a, f x) + ∫ x in Set.Ioo a b, f x := by
  have heq : Set.Iio b = Set.Iic a ∪ Set.Ioo a b := by
    ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    exact ⟨fun hx ↦ (le_or_gt x a).imp id fun h ↦ ⟨h, hx⟩,
      fun h ↦ h.elim (fun ha ↦ ha.trans_lt hab) And.right⟩
  have hae : Set.Iio b =ᵐ[volume] Set.Iio a ∪ Set.Ioo a b := by
    rw [heq]; exact Iio_ae_eq_Iic.symm.union .rfl
  have hdisj : Disjoint (Set.Iio a) (Set.Ioo a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.trans h2.1).false
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo
    (hf.mono_set fun _ hy ↦ hy.trans hab) (hf.mono_set fun _ hy ↦ hy.2)]

private lemma integrableOn_g1D_sub_left {t ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ ↦ g1D y / (t - y) ^ (3 / 2 : ℝ)) (Set.Iio (t - ε)) := by
  have hcongr : IntegrableOn (fun τ : ℝ ↦ g1D (t - τ) / τ ^ (3 / 2 : ℝ)) (Set.Ioi ε) := by
    refine (integrableOn_g1D_div_rpow (a := -t) hε).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    rw [show t - τ = -(-t + τ) by ring, g1D_even]
  have him : (fun τ : ℝ ↦ t - τ) '' Set.Ioi ε = Set.Iio (t - ε) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun ⟨τ, hτ, hy⟩ ↦ by linarith, fun hy ↦ ⟨t - y, by linarith, by ring⟩⟩
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun τ ↦ t - τ)
    measurableSet_Ioi (fun τ _ ↦ ((hasDerivAt_id τ).const_sub t).hasDerivWithinAt)
    (fun a _ b _ h ↦ by linarith)]
  simpa [abs_neg, abs_one, smul_eq_mul] using hcongr

private lemma g1DCut_split (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    g1DCut t ε =
      (∫ y in Set.Ioi (t + ε), g1D y / (y - t) ^ (3 / 2 : ℝ)) +
      (∫ y in Set.Iio (t - ε), g1D y / (t - y) ^ (3 / 2 : ℝ)) -
      4 * g1D t / ε ^ (1 / 2 : ℝ) := by
  have h1 : IntegrableOn (fun τ : ℝ ↦ g1D (t + τ) / τ ^ (3 / 2 : ℝ)) (Set.Ioi ε) :=
    integrableOn_g1D_div_rpow hε
  have h2 : IntegrableOn (fun τ : ℝ ↦ g1D (t - τ) / τ ^ (3 / 2 : ℝ)) (Set.Ioi ε) := by
    refine (integrableOn_g1D_div_rpow (a := -t) hε).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    rw [show t - τ = -(-t + τ) by ring, g1D_even]
  have h3 : IntegrableOn (fun τ : ℝ ↦ 2 * g1D t * τ ^ (-(3 / 2 : ℝ))) (Set.Ioi ε) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hε).const_mul _
  have hsplit : g1DCut t ε =
      (∫ τ in Set.Ioi ε, g1D (t + τ) / τ ^ (3 / 2 : ℝ)) +
      (∫ τ in Set.Ioi ε, g1D (t - τ) / τ ^ (3 / 2 : ℝ)) -
      ∫ τ in Set.Ioi ε, 2 * g1D t * τ ^ (-(3 / 2 : ℝ)) := by
    have heq : g1DCut t ε = ∫ τ in Set.Ioi ε,
        (g1D (t + τ) / τ ^ (3 / 2 : ℝ) + g1D (t - τ) / τ ^ (3 / 2 : ℝ)) -
        2 * g1D t * τ ^ (-(3 / 2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : ε < τ) ↦ ?_
      simp only [g1DIntegrand_def, Real.rpow_neg (hε.trans hτ).le, ← div_eq_mul_inv]; ring
    have h12 : IntegrableOn
        (fun τ : ℝ ↦ g1D (t + τ) / τ ^ (3 / 2 : ℝ) + g1D (t - τ) / τ ^ (3 / 2 : ℝ))
        (Set.Ioi ε) := h1.add h2
    rw [heq,
      integral_sub (f := fun τ ↦ g1D (t + τ) / τ ^ (3 / 2 : ℝ) + g1D (t - τ) / τ ^ (3 / 2 : ℝ))
        (g := fun τ ↦ 2 * g1D t * τ ^ (-(3 / 2 : ℝ))) h12 h3,
      integral_add (f := fun τ ↦ g1D (t + τ) / τ ^ (3 / 2 : ℝ))
        (g := fun τ ↦ g1D (t - τ) / τ ^ (3 / 2 : ℝ)) h1 h2]
  have hp1 : ∫ τ in Set.Ioi ε, g1D (t + τ) / τ ^ (3 / 2 : ℝ) =
      ∫ y in Set.Ioi (t + ε), g1D y / (y - t) ^ (3 / 2 : ℝ) := by
    symm
    refine (integral_image_changeVar (s := Set.Ioi ε) (f := fun τ ↦ t + τ) (f' := fun _ ↦ 1)
      measurableSet_Ioi (fun τ _ ↦ ((hasDerivAt_id τ).const_add t).hasDerivWithinAt)
      (fun a _ b _ h ↦ by linarith) ?_).trans ?_
    · ext y; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨τ, hτ, hy⟩ ↦ by linarith, fun hy ↦ ⟨y - t, by linarith, by ring⟩⟩
    · exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp [abs_one]
  have hp2 : ∫ τ in Set.Ioi ε, g1D (t - τ) / τ ^ (3 / 2 : ℝ) =
      ∫ y in Set.Iio (t - ε), g1D y / (t - y) ^ (3 / 2 : ℝ) := by
    symm
    refine (integral_image_changeVar (s := Set.Ioi ε) (f := fun τ ↦ t - τ) (f' := fun _ ↦ -1)
      measurableSet_Ioi (fun τ _ ↦ ((hasDerivAt_id τ).const_sub t).hasDerivWithinAt)
      (fun a _ b _ h ↦ by linarith) ?_).trans ?_
    · ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨τ, hτ, hy⟩ ↦ by linarith, fun hy ↦ ⟨t - y, by linarith, by ring⟩⟩
    · exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp [abs_neg, abs_one]
  have hp3 : ∫ τ in Set.Ioi ε, 2 * g1D t * τ ^ (-(3 / 2 : ℝ)) = 4 * g1D t / ε ^ (1 / 2 : ℝ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hε,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hε.le]
    have hep : ε ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    field_simp [hep]; ring
  rw [hsplit, hp1, hp2, hp3]

private lemma mobius_hasDerivAt {t u : ℝ} (hu : 1 - t * u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (t + x) / (1 - t * x)) ((1 + t ^ 2) / (1 - t * u) ^ 2) u := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ t + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add t
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - t * x) (-t) u := by
    simpa using ((hasDerivAt_id u).const_mul t).const_sub 1
  exact (hd1.div hd2 hu).congr_deriv (by field_simp [hu]; ring)

private lemma mobius_injOn (t : ℝ) :
    InjOn (fun u : ℝ ↦ (t + u) / (1 - t * u)) {u | 1 - t * u ≠ 0} := by
  intro u₁ hu₁ u₂ hu₂ h
  rw [div_eq_div_iff hu₁ hu₂] at h
  have hdiff : (1 + t ^ 2) * (u₁ - u₂) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by positivity))

private lemma mobius_inv_eq {t y : ℝ} (h1 : 1 + t * y ≠ 0) :
    1 - t * ((y - t) / (1 + t * y)) = (1 + t ^ 2) / (1 + t * y) ∧
    (t + (y - t) / (1 + t * y)) / (1 - t * ((y - t) / (1 + t * y))) = y := by
  have ht2 : 1 + t ^ 2 ≠ 0 := by positivity
  have hd : 1 - t * ((y - t) / (1 + t * y)) = (1 + t ^ 2) / (1 + t * y) := by
    field_simp [h1]; ring
  refine ⟨hd, ?_⟩
  rw [hd]
  field_simp [h1, ht2]; ring

private lemma mobius_integrand_pos {t u : ℝ} (ht2 : 1 - t * u ≠ 0) (hu : u ≠ 0) :
    ((1 + t ^ 2) / (1 - t * u) ^ 2) * g1D ((t + u) / (1 - t * u)) /
        |((t + u) / (1 - t * u) - t)| ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (g1D u / |u| ^ (3 / 2 : ℝ)) := by
  have ht0 : 0 < 1 + t ^ 2 := by positivity
  have hden : 0 < |1 - t * u| := abs_pos.mpr ht2
  have hsq : 1 + ((t + u) / (1 - t * u)) ^ 2 = (1 + t ^ 2) * (1 + u ^ 2) / (1 - t * u) ^ 2 := by
    field_simp [ht2]; ring
  have hsub : (t + u) / (1 - t * u) - t = (1 + t ^ 2) * u / (1 - t * u) := by
    field_simp [ht2]; ring
  have hg : g1D ((t + u) / (1 - t * u)) =
      (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * g1D u * |1 - t * u| ^ (1 / 2 : ℝ) := by
    rw [g1D_apply, hsq, ← sq_abs (1 - t * u), Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow ht0.le (by positivity), ← Real.rpow_natCast |1 - t * u| 2,
      ← Real.rpow_mul hden.le, show ((2 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hden.le, div_inv_eq_mul, g1D_apply]
  have habs_sub : |((t + u) / (1 - t * u) - t)| ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (3 / 2 : ℝ) * |u| ^ (3 / 2 : ℝ) / |1 - t * u| ^ (3 / 2 : ℝ) := by
    rw [hsub, abs_div, abs_mul, abs_of_pos ht0,
      Real.div_rpow (by positivity) hden.le, Real.mul_rpow ht0.le (abs_nonneg u)]
  have h1 : |1 - t * u| ^ (1 / 2 : ℝ) * |1 - t * u| ^ (3 / 2 : ℝ) = |1 - t * u| ^ (2 : ℝ) := by
    rw [← Real.rpow_add hden]; norm_num
  have h2 : (1 + t ^ 2) * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) / (1 + t ^ 2) ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_add ht0, ← Real.rpow_sub ht0]; congr 1; norm_num
  have hc1 : |1 - t * u| ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
  have hc2 : (1 + t ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  have hc3 : |u| ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hu) _).ne'
  rw [hg, habs_sub, ← sq_abs (1 - t * u), ← Real.rpow_natCast |1 - t * u| 2]
  calc ((1 + t ^ 2) / |1 - t * u| ^ (2 : ℝ)) *
        ((1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * g1D u * |1 - t * u| ^ (1 / 2 : ℝ)) /
        ((1 + t ^ 2) ^ (3 / 2 : ℝ) * |u| ^ (3 / 2 : ℝ) / |1 - t * u| ^ (3 / 2 : ℝ))
      = ((1 + t ^ 2) * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) / (1 + t ^ 2) ^ (3 / 2 : ℝ)) *
          (g1D u / |u| ^ (3 / 2 : ℝ)) *
          ((|1 - t * u| ^ (1 / 2 : ℝ) * |1 - t * u| ^ (3 / 2 : ℝ)) /
            |1 - t * u| ^ (2 : ℝ)) := by field_simp [hc1, hc2, hc3]
    _ = (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (g1D u / |u| ^ (3 / 2 : ℝ)) := by
        rw [h1, h2, div_self hc1, mul_one]

private lemma mobius_changeVar_abs {t : ℝ} {s tgt : Set ℝ} (hs : MeasurableSet s)
    (hne : ∀ u ∈ s, 1 - t * u ≠ 0) (hu0 : ∀ u ∈ s, u ≠ 0)
    (him : (fun u : ℝ ↦ (t + u) / (1 - t * u)) '' s = tgt) :
    ∫ y in tgt, g1D y / |y - t| ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * ∫ u in s, g1D u / |u| ^ (3 / 2 : ℝ) := by
  rw [integral_image_changeVar hs (fun u hu ↦ (mobius_hasDerivAt (hne u hu)).hasDerivWithinAt)
    ((mobius_injOn t).mono fun _ hu ↦ hne _ hu) him, ← integral_const_mul]
  refine setIntegral_congr_fun hs fun u hu ↦ ?_
  rw [abs_of_pos (div_pos (by positivity) (sq_pos_iff.mpr (hne u hu))), ← mul_div_assoc]
  exact mobius_integrand_pos (hne u hu) (hu0 u hu)

private lemma mobius_image_Ioo_right {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    (fun u : ℝ ↦ (t + u) / (1 - t * u)) ''
        Set.Ioo (ε / (1 + t ^ 2 + t * ε)) (1 / t) =
      Set.Ioi (t + ε) := by
  have hd : 0 < 1 + t ^ 2 + t * ε := by positivity
  ext y; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hden : 0 < 1 - t * u := by have := (lt_div_iff₀' ht).mp hu2; linarith
    have h1 : ε < u * (1 + t ^ 2 + t * ε) := (div_lt_iff₀ hd).mp hu1
    rw [lt_div_iff₀ hden]; nlinarith
  · intro hy
    have hden : 0 < 1 + t * y := by nlinarith
    refine ⟨(y - t) / (1 + t * y), ⟨?_, ?_⟩, (mobius_inv_eq hden.ne').2⟩
    · rw [div_lt_div_iff₀ hd hden]
      have : 0 < (y - (t + ε)) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
      linarith
    · rw [div_lt_div_iff₀ hden ht]; nlinarith

private lemma mobius_image_Ioi_right {t : ℝ} (ht : 0 < t) :
    (fun u : ℝ ↦ (t + u) / (1 - t * u)) '' Set.Ioi (1 / t) = Set.Iio (-1 / t) := by
  ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : 1 < t * u := (div_lt_iff₀' ht).mp hu
    have hden : 1 - t * u < 0 := by linarith
    rw [div_lt_iff_of_neg hden,
      show (-1 / t) * (1 - t * u) = u - 1 / t by field_simp [ht.ne']; ring]
    linarith [add_pos ht (div_pos one_pos ht)]
  · intro hy
    have hden : 1 + t * y < 0 := by
      have : t * y < -1 := by calc t * y < t * (-1 / t) := mul_lt_mul_of_pos_left hy ht
        _ = -1 := by field_simp [ht.ne']
      linarith
    refine ⟨(y - t) / (1 + t * y), ?_, (mobius_inv_eq hden.ne).2⟩
    rw [lt_div_iff_of_neg hden, show (1 / t) * (1 + t * y) = y + 1 / t by field_simp [ht.ne']; ring]
    linarith [add_pos ht (div_pos one_pos ht)]

private lemma mobius_image_Iio_left {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (fun u : ℝ ↦ (t + u) / (1 - t * u)) '' Set.Iio (-(ε / (1 + t ^ 2 - t * ε))) =
      Set.Ioo (-1 / t) (t - ε) := by
  have hd : 0 < 1 + t ^ 2 - t * ε := by nlinarith [sq_nonneg (t - 1 / 2)]
  ext y; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_neg : u < 0 := hu.trans (neg_lt_zero.mpr (div_pos hε0 hd))
    have hden : 0 < 1 - t * u := by nlinarith
    refine ⟨(div_lt_div_iff₀ ht hden).mpr (by nlinarith [sq_nonneg t]), ?_⟩
    have h2 : ε < (-u) * (1 + t ^ 2 - t * ε) := (div_lt_iff₀ hd).mp (lt_neg.mp hu)
    rw [div_lt_iff₀ hden]; nlinarith
  · intro ⟨hy1, hy2⟩
    have hden : 0 < 1 + t * y := by
      have : -1 < t * y := by calc -1 = t * (-1 / t) := by field_simp [ht.ne']
        _ < t * y := mul_lt_mul_of_pos_left hy1 ht
      linarith
    refine ⟨(y - t) / (1 + t * y), ?_, (mobius_inv_eq hden.ne').2⟩
    rw [lt_neg, div_lt_iff₀ hd, ← neg_div, div_mul_eq_mul_div, lt_div_iff₀ hden]
    have hsub : 0 < ((t - ε) - y) * (1 + t ^ 2) := mul_pos (by linarith) (by positivity)
    linarith

private lemma g1DCut_mobius {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    g1DCut t ε = (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) *
      (g1DCut 0 (ε / (1 + t ^ 2)) +
        (∫ u in Set.Ioc (ε / (1 + t ^ 2 + t * ε)) (ε / (1 + t ^ 2)),
          g1D u / u ^ (3 / 2 : ℝ)) -
        (∫ u in Set.Ioc (ε / (1 + t ^ 2)) (ε / (1 + t ^ 2 - t * ε)),
          g1D u / u ^ (3 / 2 : ℝ))) := by
  let uP := ε / (1 + t ^ 2 + t * ε)
  let uM := ε / (1 + t ^ 2 - t * ε)
  let uT := ε / (1 + t ^ 2)
  have hdP : 0 < 1 + t ^ 2 + t * ε := by positivity
  have hdM : 0 < 1 + t ^ 2 - t * ε := by nlinarith [sq_nonneg (t - 1 / 2)]
  have huP_pos : 0 < uP := div_pos hε0 hdP
  have huT_pos : 0 < uT := div_pos hε0 (by positivity)
  have huM_pos : 0 < uM := div_pos hε0 hdM
  have huP_lt_inv : uP < 1 / t := (div_lt_div_iff₀ hdP ht).mpr (by nlinarith)
  have hinv_lt_sub : -1 / t < t - ε := by
    have : 2 * t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
    rw [div_lt_iff₀ ht]; nlinarith
  have huP_lt_uT : uP < uT := div_lt_div_of_pos_left hε0 (by positivity) (by nlinarith)
  have huT_lt_uM : uT < uM := div_lt_div_of_pos_left hε0 hdM (by nlinarith)
  have hp1 : ∫ y in Set.Ioi (t + ε), g1D y / (y - t) ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * ∫ u in Set.Ioo uP (1 / t), g1D u / u ^ (3 / 2 : ℝ) := by
    have hL : ∫ y in Set.Ioi (t + ε), g1D y / (y - t) ^ (3 / 2 : ℝ) =
        ∫ y in Set.Ioi (t + ε), g1D y / |y - t| ^ (3 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [abs_of_pos (by linarith [mem_Ioi.mp hy])]
    have hR : ∫ u in Set.Ioo uP (1 / t), g1D u / |u| ^ (3 / 2 : ℝ) =
        ∫ u in Set.Ioo uP (1 / t), g1D u / u ^ (3 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [abs_of_pos (huP_pos.trans hu.1)]
    rw [hL, mobius_changeVar_abs measurableSet_Ioo
      (fun u hu ↦ (sub_pos.mpr ((lt_div_iff₀' ht).mp hu.2)).ne')
      (fun u hu ↦ (huP_pos.trans hu.1).ne') (mobius_image_Ioo_right ht hε0), hR]
  have hp2 : ∫ y in Set.Iio (-1 / t), g1D y / (t - y) ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * ∫ u in Set.Ioi (1 / t), g1D u / u ^ (3 / 2 : ℝ) := by
    have hL : ∫ y in Set.Iio (-1 / t), g1D y / (t - y) ^ (3 / 2 : ℝ) =
        ∫ y in Set.Iio (-1 / t), g1D y / |y - t| ^ (3 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Iio fun y hy ↦ by
        have hneg : -1 / t < 0 := div_neg_of_neg_of_pos (by norm_num) ht
        rw [abs_sub_comm, abs_of_pos (by linarith [mem_Iio.mp hy])]
    have hR : ∫ u in Set.Ioi (1 / t), g1D u / |u| ^ (3 / 2 : ℝ) =
        ∫ u in Set.Ioi (1 / t), g1D u / u ^ (3 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [abs_of_pos ((div_pos one_pos ht).trans hu)]
    rw [hL, mobius_changeVar_abs measurableSet_Ioi
      (fun u hu ↦ (sub_neg.mpr ((div_lt_iff₀' ht).mp hu)).ne)
      (fun u hu ↦ ((div_pos one_pos ht).trans hu).ne') (mobius_image_Ioi_right ht), hR]
  have hp3 : ∫ y in Set.Ioo (-1 / t) (t - ε), g1D y / (t - y) ^ (3 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * ∫ u in Set.Ioi uM, g1D u / u ^ (3 / 2 : ℝ) := by
    have hL : ∫ y in Set.Ioo (-1 / t) (t - ε), g1D y / (t - y) ^ (3 / 2 : ℝ) =
        ∫ y in Set.Ioo (-1 / t) (t - ε), g1D y / |y - t| ^ (3 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [abs_sub_comm, abs_of_pos (by linarith [hy.2])]
    have hneg : ∫ u in Set.Iio (-uM), g1D u / |u| ^ (3 / 2 : ℝ) =
        ∫ τ in Set.Ioi uM, g1D τ / τ ^ (3 / 2 : ℝ) := by
      have him : (fun τ : ℝ ↦ -τ) '' Set.Ioi uM = Set.Iio (-uM) := by
        ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨τ, hτ, hu⟩ ↦ by linarith, fun hu ↦ ⟨-u, by linarith, by ring⟩⟩
      rw [integral_image_changeVar measurableSet_Ioi
        (fun τ _ ↦ (hasDerivAt_neg τ).hasDerivWithinAt) (fun a _ b _ h ↦ by linarith) him]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [abs_neg, abs_one, one_mul, g1D_even, abs_neg, abs_of_pos (huM_pos.trans hτ)]
    rw [hL, mobius_changeVar_abs measurableSet_Iio
      (fun u hu ↦ (by
        have hu0 : u < 0 := lt_trans hu (neg_lt_zero.mpr huM_pos); nlinarith : 1 - t * u ≠ 0))
      (fun u hu ↦ (lt_trans hu (neg_lt_zero.mpr huM_pos)).ne) (mobius_image_Iio_left ht hε0 hε1),
      hneg]
  have hint_uP : IntegrableOn (fun u : ℝ ↦ g1D u / u ^ (3 / 2 : ℝ)) (Set.Ioi uP) := by
    simpa using integrableOn_g1D_div_rpow (a := 0) huP_pos
  have hmerge_right : (∫ u in Set.Ioo uP (1 / t), g1D u / u ^ (3 / 2 : ℝ)) +
      (∫ u in Set.Ioi (1 / t), g1D u / u ^ (3 / 2 : ℝ)) =
      ∫ u in Set.Ioi uP, g1D u / u ^ (3 / 2 : ℝ) :=
    (setIntegral_split_Ioi huP_lt_inv hint_uP).symm
  have hcut0 : g1DCut 0 uT =
      2 * (∫ u in Set.Ioi uT, g1D u / u ^ (3 / 2 : ℝ)) - 4 / uT ^ (1 / 2 : ℝ) := by
    rw [g1DCut_split 0 huT_pos, zero_add, zero_sub, g1D_zero, mul_one]
    have him : (fun y : ℝ ↦ -y) '' Set.Ioi uT = Set.Iio (-uT) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨τ, hτ, hy⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, by ring⟩⟩
    have hp_symm : ∫ y in Set.Iio (-uT), g1D y / (-y) ^ (3 / 2 : ℝ) =
        ∫ y in Set.Ioi uT, g1D y / y ^ (3 / 2 : ℝ) := by
      rw [integral_image_changeVar measurableSet_Ioi
        (fun y _ ↦ (hasDerivAt_neg y).hasDerivWithinAt) (fun a _ b _ h ↦ by linarith) him]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp [abs_neg, abs_one, g1D_even]
    simpa [zero_sub] using by rw [hp_symm]; ring
  have hsqrt_rel : 4 * g1D t / ε ^ (1 / 2 : ℝ) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (4 / uT ^ (1 / 2 : ℝ)) := by
    have ht0 : 0 < 1 + t ^ 2 := by positivity
    have huT_pow : uT ^ (1 / 2 : ℝ) = ε ^ (1 / 2 : ℝ) / (1 + t ^ 2) ^ (1 / 2 : ℝ) :=
      Real.div_rpow hε0.le ht0.le _
    have hrpow : (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + t ^ 2) ^ (1 / 2 : ℝ) =
        (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    rw [g1D_apply, huT_pow, div_div_eq_mul_div]
    calc 4 * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) / ε ^ (1 / 2 : ℝ)
        = 4 * ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + t ^ 2) ^ (1 / 2 : ℝ)) / ε ^ (1 / 2 : ℝ) := by
          rw [hrpow]
      _ = (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (4 * (1 + t ^ 2) ^ (1 / 2 : ℝ) / ε ^ (1 / 2 : ℝ)) := by
          ring
  have hd_uP : ∫ u in Set.Ioi uP, g1D u / u ^ (3 / 2 : ℝ) =
      (∫ u in Set.Ioc uP uT, g1D u / u ^ (3 / 2 : ℝ)) +
      ∫ u in Set.Ioi uT, g1D u / u ^ (3 / 2 : ℝ) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi huP_lt_uT.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_uP.mono_set Set.Ioc_subset_Ioi_self)
        (hint_uP.mono_set (Set.Ioi_subset_Ioi huP_lt_uT.le))]
  have hd_uM : ∫ u in Set.Ioi uM, g1D u / u ^ (3 / 2 : ℝ) =
      (∫ u in Set.Ioi uT, g1D u / u ^ (3 / 2 : ℝ)) -
      ∫ u in Set.Ioc uT uM, g1D u / u ^ (3 / 2 : ℝ) := by
    have hint_uT := hint_uP.mono_set (Set.Ioi_subset_Ioi huP_lt_uT.le)
    have hsum : ∫ u in Set.Ioi uT, g1D u / u ^ (3 / 2 : ℝ) =
        (∫ u in Set.Ioc uT uM, g1D u / u ^ (3 / 2 : ℝ)) +
        ∫ u in Set.Ioi uM, g1D u / u ^ (3 / 2 : ℝ) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi huT_lt_uM.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_uT.mono_set Set.Ioc_subset_Ioi_self)
          (hint_uT.mono_set (Set.Ioi_subset_Ioi huT_lt_uM.le))]
    linarith
  rw [g1DCut_split t hε0, setIntegral_split_Iio hinv_lt_sub (integrableOn_g1D_sub_left hε0),
    hp1, hp2, hp3, hsqrt_rel]
  have hcomb_int :
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (∫ u in Set.Ioo uP (1 / t), g1D u / u ^ (3 / 2 : ℝ)) +
      ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (∫ u in Set.Ioi (1 / t), g1D u / u ^ (3 / 2 : ℝ)) +
        (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) * (∫ u in Set.Ioi uM, g1D u / u ^ (3 / 2 : ℝ))) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) *
        ((∫ u in Set.Ioi uP, g1D u / u ^ (3 / 2 : ℝ)) +
          ∫ u in Set.Ioi uM, g1D u / u ^ (3 / 2 : ℝ)) := by
    rw [← mul_add, ← mul_add, ← add_assoc, hmerge_right]
  rw [hcomb_int, hd_uP, hd_uM, hcut0]
  ring

private lemma tendsto_integral_Ioc_g1D_div {a b : ℝ → ℝ} {C : ℝ}
    (hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε ∧ a ε ≤ b ε ∧
      (a ε) ^ (-(3 / 2 : ℝ)) * (b ε - a ε) ≤ C * ε ^ (1 / 2 : ℝ)) :
    Tendsto (fun ε ↦ ∫ u in Set.Ioc (a ε) (b ε), g1D u / u ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hnorm : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ u in Set.Ioc (a ε) (b ε), g1D u / u ^ (3 / 2 : ℝ)‖ ≤ C * ε ^ (1 / 2 : ℝ) := by
    filter_upwards [hbd] with ε ⟨ha0, hab, hle⟩
    have hnorm_le : ∀ u ∈ Set.Ioc (a ε) (b ε),
        ‖g1D u / u ^ (3 / 2 : ℝ)‖ ≤ (a ε) ^ (-(3 / 2 : ℝ)) := fun u hu ↦ by
      have hu0 : 0 < u := ha0.trans hu.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (g1D_pos u),
        abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
      calc g1D u / u ^ (3 / 2 : ℝ) ≤ 1 / u ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (g1D_le_one u) (Real.rpow_nonneg hu0.le _)
        _ = u ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_neg hu0.le, inv_eq_one_div]
        _ ≤ (a ε) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos ha0 hu.1.le (by norm_num)
    have hni := norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hnorm_le
    rw [Real.volume_real_Ioc_of_le hab] at hni
    exact hni.trans hle
  have hC : Tendsto (fun ε : ℝ ↦ C * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun ε : ℝ ↦ C * ε ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (1 / 2 : ℝ))) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).continuousAt
    simpa using ht0.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hnorm hC

/-- Conformal Möbius identity: `g1DIntegral t = -c0Val * (1 + t ^ 2) ^ (-(3 / 4 : ℝ))`
for all $t \in \mathbb{R}$. -/
theorem g1DIntegral_eq (t : ℝ) :
    g1DIntegral t = -c0Val * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
  have hpos : ∀ s : ℝ, 0 < s → g1DIntegral s = -c0Val * (1 + s ^ 2) ^ (-(3 / 4 : ℝ)) := by
    intro s hs
    let uP := fun ε : ℝ ↦ ε / (1 + s ^ 2 + s * ε)
    let uM := fun ε : ℝ ↦ ε / (1 + s ^ 2 - s * ε)
    let uT := fun ε : ℝ ↦ ε / (1 + s ^ 2)
    have h_uT_lim : Tendsto uT (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun ε : ℝ ↦ ε / (1 + s ^ 2)) (𝓝 0) (𝓝 (0 / (1 + s ^ 2))) :=
          tendsto_id.div_const _
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact div_pos hε (by positivity)
    have herr1 : Tendsto (fun ε : ℝ ↦
        ∫ u in Set.Ioc (uP ε) (uT ε), g1D u / u ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_integral_Ioc_g1D_div
        (C := s * (1 + s ^ 2 + s) ^ (3 / 2 : ℝ) / (1 + s ^ 2) ^ 2) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hdP : 0 < 1 + s ^ 2 + s * ε := by positivity
      have huP_pos : 0 < uP ε := div_pos hε0 hdP
      have hsub : uT ε - uP ε = s * ε ^ 2 / ((1 + s ^ 2) * (1 + s ^ 2 + s * ε)) := by
        dsimp only [uP, uT]
        rw [div_sub_div _ _ (by positivity) hdP.ne']
        congr 1
        ring
      have hupow : (uP ε) ^ (-(3 / 2 : ℝ)) ≤
          (1 + s ^ 2 + s) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
        calc (uP ε) ^ (-(3 / 2 : ℝ)) = ((1 + s ^ 2 + s * ε) / ε) ^ (3 / 2 : ℝ) := by
              dsimp only [uP]; rw [Real.rpow_neg huP_pos.le, ← Real.inv_rpow huP_pos.le, inv_div]
          _ ≤ ((1 + s ^ 2 + s) / ε) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hε0.le)
                (by norm_num)
          _ = (1 + s ^ 2 + s) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
              rw [Real.div_rpow (by positivity) hε0.le, Real.rpow_neg hε0.le, div_eq_mul_inv]
      have hden_le : s * ε ^ 2 / ((1 + s ^ 2) * (1 + s ^ 2 + s * ε)) ≤
          s * ε ^ 2 / ((1 + s ^ 2) * (1 + s ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs.le hε0.le]) (by positivity))
      have heps2 : ε ^ 2 * ε ^ (-(3 / 2 : ℝ)) = ε ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε0]; congr 1; norm_num
      refine ⟨huP_pos, (div_lt_div_of_pos_left hε0 (by positivity) (by nlinarith)).le, ?_⟩
      rw [hsub]
      calc (uP ε) ^ (-(3 / 2 : ℝ)) * (s * ε ^ 2 / ((1 + s ^ 2) * (1 + s ^ 2 + s * ε)))
          ≤ ((1 + s ^ 2 + s) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ))) *
              (s * ε ^ 2 / ((1 + s ^ 2) * (1 + s ^ 2))) :=
            mul_le_mul hupow hden_le (by positivity) (by positivity)
        _ = (s * (1 + s ^ 2 + s) ^ (3 / 2 : ℝ) / (1 + s ^ 2) ^ 2) *
              (ε ^ 2 * ε ^ (-(3 / 2 : ℝ))) := by ring
        _ = _ := by rw [heps2]
    have herr2 : Tendsto (fun ε : ℝ ↦
        ∫ u in Set.Ioc (uT ε) (uM ε), g1D u / u ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_integral_Ioc_g1D_div
        (C := s * (1 + s ^ 2) ^ (3 / 2 : ℝ) / ((1 + s ^ 2) * (1 / 2))) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hdM : 1 / 2 ≤ 1 + s ^ 2 - s * ε := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hdM_pos : 0 < 1 + s ^ 2 - s * ε := by linarith
      have huT_pos : 0 < uT ε := div_pos hε0 (by positivity)
      have hsub : uM ε - uT ε = s * ε ^ 2 / ((1 + s ^ 2 - s * ε) * (1 + s ^ 2)) := by
        dsimp only [uT, uM]
        rw [div_sub_div _ _ hdM_pos.ne' (by positivity)]
        congr 1
        ring
      have hutpow : (uT ε) ^ (-(3 / 2 : ℝ)) = (1 + s ^ 2) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
        dsimp only [uT]
        rw [Real.rpow_neg huT_pos.le, ← Real.inv_rpow huT_pos.le, inv_div,
          Real.div_rpow (by positivity) hε0.le, Real.rpow_neg hε0.le, div_eq_mul_inv]
      have hden_le : s * ε ^ 2 / ((1 + s ^ 2 - s * ε) * (1 + s ^ 2)) ≤
          s * ε ^ 2 / ((1 + s ^ 2) * (1 / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have heps2 : ε ^ 2 * ε ^ (-(3 / 2 : ℝ)) = ε ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε0]; congr 1; norm_num
      refine ⟨huT_pos, (div_lt_div_of_pos_left hε0 hdM_pos (by nlinarith)).le, ?_⟩
      rw [hsub, hutpow]
      calc ((1 + s ^ 2) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ))) *
            (s * ε ^ 2 / ((1 + s ^ 2 - s * ε) * (1 + s ^ 2)))
          ≤ ((1 + s ^ 2) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ))) *
              (s * ε ^ 2 / ((1 + s ^ 2) * (1 / 2))) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (s * (1 + s ^ 2) ^ (3 / 2 : ℝ) / ((1 + s ^ 2) * (1 / 2))) *
              (ε ^ 2 * ε ^ (-(3 / 2 : ℝ))) := by ring
        _ = _ := by rw [heps2]
    have hmob_lim : Tendsto (g1DCut s) (𝓝[>] 0)
        (𝓝 ((1 + s ^ 2) ^ (-(3 / 4 : ℝ)) * g1DIntegral 0)) := by
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g1DCut s ε = (1 + s ^ 2) ^ (-(3 / 4 : ℝ)) *
          (g1DCut 0 (uT ε) + (∫ u in Set.Ioc (uP ε) (uT ε), g1D u / u ^ (3 / 2 : ℝ)) -
            (∫ u in Set.Ioc (uT ε) (uM ε), g1D u / u ^ (3 / 2 : ℝ))) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
        exact g1DCut_mobius hs hε0 hε1
      have hlim_rhs : Tendsto (fun ε : ℝ ↦ (1 + s ^ 2) ^ (-(3 / 4 : ℝ)) *
          (g1DCut 0 (uT ε) + (∫ u in Set.Ioc (uP ε) (uT ε), g1D u / u ^ (3 / 2 : ℝ)) -
            (∫ u in Set.Ioc (uT ε) (uM ε), g1D u / u ^ (3 / 2 : ℝ))))
          (𝓝[>] 0) (𝓝 ((1 + s ^ 2) ^ (-(3 / 4 : ℝ)) * (g1DIntegral 0 + 0 - 0))) :=
        ((((tendsto_g1DCut 0).comp h_uT_lim).add herr1).sub herr2).const_mul _
      simpa using hlim_rhs.congr' (EventuallyEq.symm hev)
    rw [tendsto_nhds_unique (tendsto_g1DCut s) hmob_lim,
      show g1DIntegral 0 = -c0Val by rw [c0Val_def]; ring]
    ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [← g1DIntegral_neg t, hpos (-t) (neg_pos.mpr ht), neg_sq]
  · simp [c0Val_def]
  · exact hpos t ht

end MobiusIdentity

end Papers.arxiv_2501_08657

end
