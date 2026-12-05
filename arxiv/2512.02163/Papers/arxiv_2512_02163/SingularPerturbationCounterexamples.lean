module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.ODE.GlobalRay
public import Papers.arxiv_2512_02163.ContinuousControl
public import Papers.arxiv_2512_02163.VoronoiCoverage

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2512_02163.TikhonovTheorem

/-! # Counterexamples for Literal Singular Perturbation Hypotheses and Nonlinear Witness
Counterexamples for the literal statements of `th:Tikhonov` (`arxiv.tex` lines 345–370: the
boundary-layer initial sign `y₀ = h(p₀, t₀) + u₀`, and the unaugmented Lyapunov-stability /
global-attractivity hypotheses without quantitative contraction/variation bounds, both globally and
on every neighborhood `r > 0` in `tikhonov_attractivity_neighborhood_counterexample`) and
`th: main result` (`arxiv.tex` lines 512–523, together with the 1D Voronoi centroid realization
`uniform_c_eq_voronoiCentroid`) in `arXiv:2512.02163`, plus a joint non-vacuity witness for
`tikhonov_singularPerturbation_existsUnique`. -/

public section

open Filter Matrix MeasureTheory Metric Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section Counterexamples

private lemma arctan_lip (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have hle : ∀ x y : ℝ, x ≤ y → |arctan y - arctan x| ≤ y - x := fun x y hxy ↦ by
    simpa [Real.norm_eq_abs, one_mul] using norm_image_sub_le_of_norm_deriv_le_segment'
      (f := Real.arctan) (f' := fun t ↦ 1 / (1 + t ^ 2)) (C := 1)
      (fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt) (fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)) y ⟨hxy, le_rfl⟩
  rcases le_total a b with h | h
  · simpa only [abs_sub_comm (arctan a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]
      using hle a b h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hle b a h

private lemma init_sign_exists_sols {ε : ℝ} (hε : 0 < ε) :
    ∃ p u p_bar y_hat : ℝ → ℝ, p 0 = 0 ∧ u 0 = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (-p t + (u t - 1)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (ε⁻¹ • (-arctan (u t - 1))) (Ici 0) t) ∧
      p_bar 0 = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p_bar (-p_bar t + ((1 : ℝ) - 1)) (Ici 0) t) ∧
      y_hat 0 = (1 : ℝ) + 0 ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (-arctan ((y_hat η + 1) - 1)) (Ici 0) η) := by
  obtain ⟨u, hu, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun _ v ↦ ε⁻¹ • (-arctan (v - 1))) (L := fun _ ↦ ε⁻¹) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ v₁ v₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hε), neg_sub_neg]
      exact mul_le_mul_of_nonneg_left ((arctan_lip _ _).trans_eq (by
        rw [show (v₂ - 1) - (v₁ - 1) = -(v₁ - v₂) by ring, abs_neg])) (inv_nonneg.mpr hε.le)) 0
  obtain ⟨p, hp, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun t x ↦ -x + (u t - 1)) (L := fun _ ↦ 1) continuousOn_const
    (fun _ ↦ continuousOn_const.add (hu.continuousOn.sub continuousOn_const)) (fun _ _ x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show (-x₁ + (u _ - 1)) - (-x₂ + (u _ - 1)) = -(x₁ - x₂) by ring, abs_neg]) 0
  obtain ⟨y_hat, hy, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun _ y ↦ -arctan ((y + 1) - 1)) (L := fun _ ↦ 1) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ y₁ y₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, neg_sub_neg]
      exact (arctan_lip _ _).trans_eq (by
        rw [show (y₂ + 1 - 1) - (y₁ + 1 - 1) = -(y₁ - y₂) by ring, abs_neg])) 1
  exact ⟨p, u, fun _ ↦ 0, y_hat, hp.apply_zero, hu.apply_zero, fun t ht ↦ hp.hasDerivWithinAt ht,
    fun t ht ↦ hu.hasDerivWithinAt ht, rfl,
    fun t _ ↦ by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ),
    hy.apply_zero.trans (add_zero 1).symm, fun η hη ↦ hy.hasDerivWithinAt hη⟩

/-- Counterexample to `y₀ = h(p₀, t₀) + u₀` at `arxiv.tex` L364: `y_hat 0 = 1` gives initial
mismatch `|u₀ - h(p₀, 0) - y_hat 0| = 2`, ruling out any `O(ε)` bound. -/
theorem tikhonov_init_sign_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun p u _ ↦ -p + (u - 1)
    let g : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ -arctan (u - 1)
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let p₀ : ℝ := 0; let u₀ : ℝ := 0
    (∀ p t, g p (h p t) t = 0) ∧
    (∀ t p₁ p₂ u₁ u₂, |f p₁ u₁ t - f p₂ u₂ t| ≤ |p₁ - p₂| + |u₁ - u₂|) ∧
    (∀ p₁ p₂ u₁ u₂ t₁ t₂, |g p₁ u₁ t₁ - g p₂ u₂ t₂| ≤ |u₁ - u₂|) ∧
    (∀ p₁ p₂ t₁ t₂, |h p₁ t₁ - h p₂ t₂| ≤ 0) ∧
    (∀ p u t, |g p u t| < π / 2) ∧
    (∀ t p₁ p₂, (f p₁ (h p₁ t) t - f p₂ (h p₂ t) t) * (p₁ - p₂) ≤ -(|p₁ - p₂| ^ 2)) ∧
    (∀ p t y, y ≠ 0 → g p (y + h p t) t * y < 0) ∧
    (∀ C ≥ (0 : ℝ), ∀ ε_star > (0 : ℝ), ∃ ε ∈ Ioo (0 : ℝ) ε_star,
      ∃ p u p_bar y_hat : ℝ → ℝ, p 0 = p₀ ∧ u 0 = u₀ ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (f (p t) (u t) t) (Ici 0) t) ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici 0) t) ∧
        p_bar 0 = p₀ ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici 0) t) ∧
        y_hat 0 = h p₀ 0 + u₀ ∧
        (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ 0) 0) (Ici 0) η) ∧
        |u 0 - h (p_bar 0) 0 - y_hat ((0 - 0) / ε)| = 2 ∧
        C * ε < |u 0 - h (p_bar 0) 0 - y_hat ((0 - 0) / ε)|) := by
  intro f g h p₀ u₀
  refine ⟨fun p t ↦ by simp [g, h], fun t p₁ p₂ u₁ u₂ ↦ ?_, fun _ _ u₁ u₂ _ _ ↦ ?_,
    fun _ _ _ _ ↦ by simp [h], fun p u t ↦ ?_, fun t p₁ p₂ ↦ ?_, fun p t y hy ↦ ?_,
    fun C hC ε_star hε_star ↦ ?_⟩
  · rw [show f p₁ u₁ t - f p₂ u₂ t = -(p₁ - p₂) + (u₁ - u₂) by dsimp [f]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  · dsimp [g]; rw [neg_sub_neg]
    exact (arctan_lip _ _).trans_eq (by rw [show (u₂ - 1) - (u₁ - 1) = -(u₁ - u₂) by ring, abs_neg])
  · dsimp [g]; rw [abs_neg, abs_lt]; exact ⟨Real.neg_pi_div_two_lt_arctan _,
    Real.arctan_lt_pi_div_two _⟩
  · dsimp [f, h]
    rw [show (-p₁ + (1 - 1) - (-p₂ + (1 - 1))) * (p₁ - p₂) = -(p₁ - p₂) ^ 2 by ring, sq_abs]
  · dsimp [g, h]; rw [add_sub_cancel_right]; rcases lt_or_gt_of_ne hy with hy' | hy'
    · exact mul_neg_of_pos_of_neg (neg_pos.mpr (Real.arctan_zero ▸ Real.arctan_strictMono hy')) hy'
    · exact mul_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.arctan_zero ▸ Real.arctan_strictMono hy')) hy'
  · let ε : ℝ := min (ε_star / 2) (1 / (C + 1))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨p, u, p_bar, y_hat, hp0, hu0, hp_d, hu_d, hpbar0, hpbar_d, hy0, hy_d⟩ :=
      init_sign_exists_sols hε_pos
    refine ⟨ε, ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩, p, u, p_bar, y_hat, hp0, hu0,
      hp_d, hu_d, hpbar0, hpbar_d, hy0, hy_d,
      by rw [sub_self, zero_div, hu0, hy0]; norm_num [h], ?_⟩
    rw [sub_self, zero_div, hu0, hy0]
    have hCε : C * ε ≤ C / (C + 1) := by
      dsimp [ε]; rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    have hlt1 : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    norm_num [h]; linarith

private lemma nonpos_of_hasDerivWithinAt_le_zero_of_nonneg
    {φ φ' : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0)) (hφ0 : φ 0 ≤ 0)
    (hφ_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hφ_le : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t → φ' t ≤ 0) :
    ∀ t ≥ (0 : ℝ), φ t ≤ 0 := by
  intro t ht
  by_contra! ht_pos
  let S : Set ℝ := Icc 0 t ∩ φ ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    (hφ_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hφ0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
  let s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs0 : 0 ≤ s := hs_mem.1.1
  have hst : s ≤ t := hs_mem.1.2
  have hφs : φ s ≤ 0 := hs_mem.2
  have hst_lt : s < t := lt_of_le_of_ne hst (fun h ↦ by linarith [h ▸ hφs])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hst_lt
    (hφ_cont.mono (fun _ h ↦ hs0.trans h.1))
    (fun x hx ↦ (hφ_d x (hs0.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (hs0.trans_lt hx.1)))
  have hξ_not_mem : ξ ∉ S := fun h ↦ not_lt_of_ge (le_csSup hS_bdd h) hξ.1
  have hφξ_nn : 0 ≤ φ ξ := by
    by_contra! hlt
    exact hξ_not_mem ⟨⟨hs0.trans hξ.1.le, hξ.2.le⟩, hlt.le⟩
  have hφ'ξ_le : φ' ξ ≤ 0 := hφ_le ξ (hs0.trans hξ.1.le) hφξ_nn
  have hslope_pos : 0 < (φ t - φ s) / (t - s) := div_pos (by linarith) (sub_pos.mpr hst_lt)
  linarith

private lemma arctan_cube_lip (a b : ℝ) : |arctan (a ^ 3) - arctan (b ^ 3)| ≤ 2 * |a - b| := by
  have hle : ∀ x y : ℝ, x ≤ y → |arctan (y ^ 3) - arctan (x ^ 3)| ≤ 2 * (y - x) :=
    fun x y hxy ↦ by
      have hd : ∀ t ∈ Icc x y, HasDerivWithinAt (fun u : ℝ ↦ arctan (u ^ 3))
          (3 * t ^ 2 / (1 + t ^ 6)) (Icc x y) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ arctan (u ^ 3)) (3 * t ^ 2 / (1 + t ^ 6)) t :=
          ((Real.hasDerivAt_arctan (t ^ 3)).comp (h₂ := Real.arctan) t
            (hasDerivAt_pow 3 t)).congr_deriv (by simp [div_eq_mul_inv]; ring)
        exact h1.hasDerivWithinAt
      have hbd : ∀ t ∈ Ico x y, ‖3 * t ^ 2 / (1 + t ^ 6)‖ ≤ 2 := fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
        have h1 : 0 ≤ 2 * t ^ 2 * (t ^ 2 - 1) ^ 2 := by positivity
        have h2 : 0 ≤ (2 * t ^ 2 - 5 / 4) ^ 2 := sq_nonneg _
        linarith
      simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun u : ℝ ↦ arctan (u ^ 3)) (f' := fun t : ℝ ↦ 3 * t ^ 2 / (1 + t ^ 6))
        hd hbd y ⟨hxy, le_rfl⟩
  rcases le_total a b with h | h
  · simpa only [abs_sub_comm (arctan (a ^ 3)), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr h)] using hle a b h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hle b a h

private lemma mul_arctan_cube_nonneg (y : ℝ) : 0 ≤ y * arctan (y ^ 3) := by
  rcases le_total 0 y with hy | hy
  · exact mul_nonneg hy (Real.arctan_nonneg.mpr (pow_nonneg hy 3))
  · have h1 : 0 ≤ arctan ((-y) ^ 3) := Real.arctan_nonneg.mpr (pow_nonneg (neg_nonneg.mpr hy) 3)
    have h2 : arctan (y ^ 3) ≤ 0 := by
      rw [show y ^ 3 = -((-y) ^ 3) by ring, Real.arctan_neg]; linarith
    exact mul_nonneg_of_nonpos_of_nonpos hy h2

private lemma pow_four_le_mul_arctan_cube {y M : ℝ} (hyM : y ^ 2 ≤ M ^ 2) :
    y ^ 4 ≤ (1 + M ^ 6) * (y * arctan (y ^ 3)) := by
  have hpos_case : ∀ z : ℝ, 0 < z → z ^ 2 ≤ M ^ 2 →
      z ^ 4 ≤ (1 + M ^ 6) * (z * arctan (z ^ 3)) := fun z hz hzM ↦ by
    have hz3 : 0 < z ^ 3 := pow_pos hz 3
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun x ↦ 1 / (1 + x ^ 2)) hz3 Real.continuous_arctan.continuousOn
      (fun x _ ↦ Real.hasDerivAt_arctan x)
    rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
    have hξ_sq : ξ ^ 2 ≤ M ^ 6 := by
      have h1 : ξ ^ 2 ≤ (z ^ 3) ^ 2 := sq_le_sq' (by linarith [hξ.1, hξ.2]) hξ.2.le
      have h2 : (z ^ 3) ^ 2 = (z ^ 2) ^ 3 := by ring
      have h3 : (z ^ 2) ^ 3 ≤ (M ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg z) hzM 3
      nlinarith [show (M ^ 2) ^ 3 = M ^ 6 by ring]
    have harctan : arctan (z ^ 3) = z ^ 3 / (1 + ξ ^ 2) := by
      rw [eq_div_iff hz3.ne'] at hslope
      rw [← hslope]; ring
    rw [harctan, show (1 + M ^ 6) * (z * (z ^ 3 / (1 + ξ ^ 2))) =
      ((1 + M ^ 6) / (1 + ξ ^ 2)) * z ^ 4 by ring]
    exact le_mul_of_one_le_left (by positivity)
      ((one_le_div (by positivity : 0 < 1 + ξ ^ 2)).mpr (by linarith))
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h1 := hpos_case (-y) (neg_pos.mpr hy) (by simpa only [neg_sq] using hyM)
    have h2 : (-y) ^ 4 = y ^ 4 := by ring
    have h3 : (-y) * arctan ((-y) ^ 3) = y * arctan (y ^ 3) := by
      rw [show (-y) ^ 3 = -(y ^ 3) by ring, Real.arctan_neg]; ring
    rwa [h2, h3] at h1
  · simp
  · exact hpos_case y hy hyM

private lemma attractivity_boundaryLayer_tendsto_zero {y₀ : ℝ} {y_hat : ℝ → ℝ}
    (hy0 : y_hat 0 = y₀)
    (hy_d : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (-arctan (y_hat η ^ 3)) (Ici 0) η) :
    Tendsto y_hat atTop (𝓝 0) := by
  have hy_cont : ContinuousOn y_hat (Ici 0) := fun η hη ↦ (hy_d η hη).continuousWithinAt
  let V : ℝ → ℝ := fun η ↦ y_hat η ^ 2
  have hV_d : ∀ η ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (-(2 * (y_hat η * arctan (y_hat η ^ 3)))) (Ici 0) η := fun η hη ↦
    ((hy_d η hη).pow 2).congr_deriv (by ring)
  have hV_le0 : ∀ η ≥ (0 : ℝ), V η ≤ y₀ ^ 2 := fun η hη ↦ by
    have hdiff : ∀ τ ≥ (0 : ℝ), V τ - y₀ ^ 2 ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg
        ((hy_cont.pow 2).sub continuousOn_const) (by simp [V, hy0])
        (fun τ hτ ↦ (hV_d τ hτ).sub (hasDerivWithinAt_const τ (Ici 0) (y₀ ^ 2)))
        (fun τ _ _ ↦ by linarith [mul_arctan_cube_nonneg (y_hat τ)])
    linarith [hdiff η hη]
  let c : ℝ := 2 / (1 + y₀ ^ 6)
  have hc_pos : 0 < c := by positivity
  let W : ℝ → ℝ := fun η ↦ y₀ ^ 2 / (1 + c * y₀ ^ 2 * η)
  have hW_denom_pos : ∀ η ∈ Ici (0 : ℝ), 0 < 1 + c * y₀ ^ 2 * η := fun η (hη : 0 ≤ η) ↦ by
    positivity
  have hW_cont : ContinuousOn W (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun η hη ↦ (hW_denom_pos η hη).ne'
  have hW_d : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt W (-c * W η ^ 2) (Ici 0) η := fun η hη ↦ by
    have hpos : 1 + c * y₀ ^ 2 * η ≠ 0 := (hW_denom_pos η hη).ne'
    have hd := ((((hasDerivAt_id η).const_mul (c * y₀ ^ 2)).const_add 1).inv hpos).const_mul
      (y₀ ^ 2)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp [W]; field_simp [hpos]
  have hVW : ∀ η ≥ (0 : ℝ), V η ≤ W η := fun η hη ↦ by
    have hdiff : ∀ τ ≥ (0 : ℝ), V τ - W τ ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg
        ((hy_cont.pow 2).sub hW_cont) (by simp [V, W, hy0])
        (fun τ hτ ↦ (hV_d τ hτ).sub (hW_d τ hτ))
        (fun τ hτ hle ↦ by
          have h4 := pow_four_le_mul_arctan_cube (hV_le0 τ hτ)
          have hV_bd : -(2 * (y_hat τ * arctan (y_hat τ ^ 3))) ≤ -c * V τ ^ 2 := by
            have h2 : c * V τ ^ 2 = (2 * y_hat τ ^ 4) / (1 + y₀ ^ 6) := by
              dsimp [c, V]; ring
            rw [show -c * V τ ^ 2 = -(c * V τ ^ 2) by ring, h2, neg_le_neg_iff,
              div_le_iff₀ (by positivity)]
            linarith
          have hW_nn : 0 ≤ W τ := div_nonneg (sq_nonneg y₀) (hW_denom_pos τ hτ).le
          have hV_nn : 0 ≤ V τ := sq_nonneg _
          have hsq_le : W τ ^ 2 ≤ V τ ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith)
    linarith [hdiff η hη]
  rcases eq_or_ne y₀ 0 with rfl | hy₀_ne
  · have h_zero : ∀ η ≥ (0 : ℝ), y_hat η = 0 := fun η hη ↦ by
      have h1 : y_hat η ^ 2 ≤ 0 := by simpa [V, W] using hVW η hη
      exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    exact tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun η hη ↦ (h_zero η hη).symm)
  · have hy₀_sq : 0 < y₀ ^ 2 := sq_pos_iff.mpr hy₀_ne
    have hW_tendsto : Tendsto W atTop (𝓝 0) := by
      have h_lin : Tendsto (fun η : ℝ ↦ 1 + c * y₀ ^ 2 * η) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (by positivity))
      simpa [W, div_eq_mul_inv] using tendsto_const_nhds.mul h_lin.inv_tendsto_atTop
    have hV_tendsto : Tendsto V atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_tendsto
        (Eventually.of_forall fun η ↦ sq_nonneg (y_hat η))
        ((eventually_ge_atTop 0).mono hVW)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun η ↦ |y_hat η|) atTop (𝓝 0)
    have habs : (fun η ↦ |y_hat η|) = fun η ↦ sqrt (V η) := by
      ext η; exact (Real.sqrt_sq_eq_abs (y_hat η)).symm
    rw [habs]
    have hsqrt0 : Tendsto (fun η ↦ sqrt (V η)) atTop (𝓝 (sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hV_tendsto
    simpa only [Real.sqrt_zero] using hsqrt0

private lemma attractivity_counterexample_sol_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ p u p_bar y_hat : ℝ → ℝ, p 0 = 0 ∧ u 0 = 1 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (-p t + u t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (ε⁻¹ • (-arctan (u t ^ 3))) (Ici 0) t) ∧
      p_bar 0 = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p_bar (-p_bar t + 0) (Ici 0) t) ∧
      y_hat 0 = 1 - 0 ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (-arctan ((y_hat η + 0) ^ 3)) (Ici 0) η) ∧
      exp (-1) * ε * log (1 + ε⁻¹) ≤ p 1 := by
  obtain ⟨u, hu, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun _ v ↦ ε⁻¹ • (-arctan (v ^ 3))) (L := fun _ ↦ 2 * ε⁻¹) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ v₁ v₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hε), neg_sub_neg]
      exact (mul_le_mul_of_nonneg_left ((arctan_cube_lip _ _).trans_eq (by
        rw [abs_sub_comm])) (inv_nonneg.mpr hε.le)).trans_eq (by ring)) 1
  obtain ⟨p, hp, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun t x ↦ -x + u t) (L := fun _ ↦ 1) continuousOn_const
    (fun _ ↦ continuousOn_const.add hu.continuousOn) (fun _ _ x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show (-x₁ + u _) - (-x₂ + u _) = -(x₁ - x₂) by ring, abs_neg]) 0
  obtain ⟨y_hat, hy, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun _ y ↦ -arctan ((y + 0) ^ 3)) (L := fun _ ↦ 2) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ y₁ y₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero, add_zero, neg_sub_neg]
      exact (arctan_cube_lip _ _).trans_eq (by rw [abs_sub_comm])) 1
  let v : ℝ → ℝ := fun t ↦ (1 + t / ε)⁻¹
  have hv_denom_pos : ∀ t ∈ Ici (0 : ℝ), 0 < 1 + t / ε := fun t (ht : 0 ≤ t) ↦ by positivity
  have hv_cont : ContinuousOn v (Ici 0) :=
    (continuousOn_const.add (continuousOn_id.div_const ε)).inv₀
      fun t ht ↦ (hv_denom_pos t ht).ne'
  have hv_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (-(ε⁻¹ * v t ^ 2)) (Ici 0) t := fun t ht ↦ by
    have hpos : 1 + t / ε ≠ 0 := (hv_denom_pos t ht).ne'
    refine (((hasDerivAt_id t).div_const ε).const_add 1 |>.inv hpos).hasDerivWithinAt.congr_deriv
      ?_
    dsimp [v]; field_simp [hpos, hε.ne']
  have hvu : ∀ t ≥ (0 : ℝ), v t ≤ u t := fun t ht ↦ by
    have hdiff : ∀ τ ≥ (0 : ℝ), v τ - u τ ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg (hv_cont.sub hu.continuousOn)
        (by simp [v, hu.apply_zero])
        (fun τ hτ ↦ (hv_d τ hτ).sub (hu.hasDerivWithinAt hτ))
        (fun τ hτ hle ↦ by
          have huv : u τ ≤ v τ := by linarith
          have hv_pos : 0 < v τ := inv_pos.mpr (hv_denom_pos τ hτ)
          have hv_le1 : v τ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [div_nonneg hτ hε.le])
          have hv3_le : v τ ^ 3 ≤ v τ ^ 2 := by nlinarith [sq_nonneg (v τ)]
          have harctan_v : arctan (v τ ^ 3) ≤ v τ ^ 3 := by
            have h := arctan_lip (v τ ^ 3) 0
            rw [Real.arctan_zero, sub_zero, sub_zero,
              abs_of_nonneg (pow_nonneg hv_pos.le 3)] at h
            exact (le_abs_self _).trans h
          have hu3_le : u τ ^ 3 ≤ v τ ^ 3 := by
            have h1 : 0 ≤ (2 * v τ + u τ) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ u τ ^ 2 := sq_nonneg _
            nlinarith
          have harctan_u : arctan (u τ ^ 3) ≤ v τ ^ 2 :=
            (Real.arctan_strictMono.monotone hu3_le).trans (harctan_v.trans hv3_le)
          rw [smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_left harctan_u (inv_nonneg.mpr hε.le)])
    linarith [hdiff t ht]
  let G : ℝ → ℝ := fun t ↦ ε * log (1 + t / ε) - exp t * p t
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuousOn_const.mul ((continuousOn_const.add (continuousOn_id.div_const ε)).log
      fun t ht ↦ (hv_denom_pos t ht).ne')).sub
      (Real.continuous_exp.continuousOn.mul hp.continuousOn)
  have hG_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt G (v t - exp t * u t) (Ici 0) t := fun t ht ↦ by
    have hpos : 1 + t / ε ≠ 0 := (hv_denom_pos t ht).ne'
    have hlog : HasDerivWithinAt (fun τ ↦ ε * log (1 + τ / ε)) (v t) (Ici 0) t := by
      refine (((((hasDerivAt_id t).div_const ε).const_add 1).log hpos).const_mul
        ε).hasDerivWithinAt.congr_deriv ?_
      dsimp [v]; field_simp [hpos, hε.ne']
    have hexp : HasDerivWithinAt (fun τ ↦ exp τ * p τ) (exp t * u t) (Ici 0) t := by
      refine ((Real.hasDerivAt_exp t).hasDerivWithinAt.mul
        (hp.hasDerivWithinAt ht)).congr_deriv ?_
      ring
    exact hlog.sub hexp
  have hG_le : ∀ t ≥ (0 : ℝ), G t ≤ 0 :=
    nonpos_of_hasDerivWithinAt_le_zero_of_nonneg hG_cont (by simp [G, hp.apply_zero]) hG_d
      (fun t ht _ ↦ by
        have hv_pos : 0 < v t := inv_pos.mpr (hv_denom_pos t ht)
        have hexp_ge1 : 1 ≤ exp t := Real.one_le_exp ht
        have h1 : v t ≤ exp t * v t := le_mul_of_one_le_left hv_pos.le hexp_ge1
        have h2 : exp t * v t ≤ exp t * u t :=
          mul_le_mul_of_nonneg_left (hvu t ht) (Real.exp_pos t).le
        linarith)
  have hp1 : exp (-1) * ε * log (1 + ε⁻¹) ≤ p 1 := by
    have hG1 := hG_le 1 zero_le_one
    dsimp [G] at hG1
    rw [one_div] at hG1
    have hmul := mul_le_mul_of_nonneg_left (by linarith : ε * log (1 + ε⁻¹) ≤ exp 1 * p 1)
      (Real.exp_pos (-1)).le
    have hexp_cancel : exp (-1) * (exp 1 * p 1) = p 1 := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨p, u, fun _ ↦ 0, y_hat, hp.apply_zero, hu.apply_zero,
    fun t ht ↦ hp.hasDerivWithinAt ht, fun t ht ↦ hu.hasDerivWithinAt ht, rfl,
    fun t _ ↦ by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ),
    by simpa using hy.apply_zero, fun η hη ↦ hy.hasDerivWithinAt hη, hp1⟩

/-- Counterexample to the literal asymptotic-stability and global-attractivity hypotheses of
`th:Tikhonov` (`arxiv.tex` L345–370) without quantitative contraction/variation bounds: for
`f(p, u, t) = -p + u`, `g(p, u, t) = -arctan(u^3)`, `h(p, t) = 0`, `p₀ = 0`, `u₀ = 1` (with the
repaired initial condition `y₀ = u₀ - h(p₀, t₀) = 1` and time shift `(t - t₀) / ε`), `f, g, h`
are globally Lipschitz and `g` is globally bounded with unique root `u = h(p, t)`, the reduced
origin is uniformly exponentially stable, and the boundary-layer origin is globally attractive
(`y_hat η → 0` as `η → ∞` for every `(p, t₀, y₀)`), yet `p(1) - p_bar(1)` decays only like
`Ω(ε log(1/ε))`, violating `O(ε)` tracking (even on `[t_b, ∞)` with `t_b = 1`). -/
theorem tikhonov_attractivity_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun p u _ ↦ -p + u
    let g : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ -arctan (u ^ 3)
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let p₀ : ℝ := 0; let u₀ : ℝ := 1
    (∀ p u t, g p u t = 0 ↔ u = h p t) ∧
    (∀ t p₁ p₂ u₁ u₂, |f p₁ u₁ t - f p₂ u₂ t| ≤ |p₁ - p₂| + |u₁ - u₂|) ∧
    (∀ p₁ p₂ u₁ u₂ t₁ t₂, |g p₁ u₁ t₁ - g p₂ u₂ t₂| ≤ 2 * |u₁ - u₂|) ∧
    (∀ p₁ p₂ t₁ t₂, |h p₁ t₁ - h p₂ t₂| ≤ 0) ∧
    (∀ p u t, |g p u t| < π / 2) ∧
    (∀ t, f 0 (h 0 t) t = 0) ∧
    (∀ t p₁ p₂, (f p₁ (h p₁ t) t - f p₂ (h p₂ t) t) * (p₁ - p₂) ≤ -(|p₁ - p₂| ^ 2)) ∧
    (∀ t₀ p_init : ℝ, ∀ p_bar : ℝ → ℝ, p_bar t₀ = p_init →
      (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) →
      ∀ t ≥ t₀, |p_bar t| ≤ |p_init| * exp (-(t - t₀))) ∧
    (∀ p t y, y ≠ 0 → g p (y + h p t) t * y < 0) ∧
    (∀ p t₀ y₀ : ℝ, ∀ y_hat : ℝ → ℝ, y_hat 0 = y₀ →
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p (y_hat η + h p t₀) t₀) (Ici 0) η) →
      Tendsto y_hat atTop (𝓝 0)) ∧
    (∀ C ≥ (0 : ℝ), ∀ ε_star > (0 : ℝ), ∃ ε ∈ Ioo (0 : ℝ) ε_star,
      ∃ p u p_bar y_hat : ℝ → ℝ, p 0 = p₀ ∧ u 0 = u₀ ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (f (p t) (u t) t) (Ici 0) t) ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici 0) t) ∧
        p_bar 0 = p₀ ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici 0) t) ∧
        y_hat 0 = u₀ - h p₀ 0 ∧
        (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ 0) 0) (Ici 0) η) ∧
        C * ε < |p 1 - p_bar 1|) := by
  intro f g h p₀ u₀
  refine ⟨fun p u t ↦ ?_, fun t p₁ p₂ u₁ u₂ ↦ ?_, fun _ _ u₁ u₂ _ _ ↦ ?_,
    fun _ _ _ _ ↦ by simp [h], fun p u t ↦ ?_, fun t ↦ by simp [f, h], fun t p₁ p₂ ↦ ?_,
    fun t₀ p_init p_bar hpbar0 hpbar_d t ht ↦ ?_, fun p t y hy ↦ ?_,
    fun p t₀ y₀ y_hat hy0 hy_d ↦ ?_, fun C hC ε_star hε_star ↦ ?_⟩
  · dsimp [g, h]
    rw [neg_eq_zero]
    exact ⟨fun hu ↦ (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp
        (Real.arctan_strictMono.injective (hu.trans Real.arctan_zero.symm)),
      fun hu ↦ by rw [hu]; simp⟩
  · rw [show f p₁ u₁ t - f p₂ u₂ t = -(p₁ - p₂) + (u₁ - u₂) by dsimp [f]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  · dsimp [g]; rw [neg_sub_neg, abs_sub_comm]
    exact arctan_cube_lip u₁ u₂
  · dsimp [g]; rw [abs_neg, abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · dsimp [f, h]
    rw [show (-p₁ + 0 - (-p₂ + 0)) * (p₁ - p₂) = -(p₁ - p₂) ^ 2 by ring, sq_abs]
  · let p_s : ℝ → ℝ := fun s ↦ p_bar (t₀ + s)
    let H : ℝ → ℝ := fun s ↦ (p_s s - p_init * exp (-s)) ^ 2
    have hm : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun _ hs ↦ le_add_of_nonneg_right hs
    have hp_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt p_s (-p_s s) (Ici 0) s := fun s hs ↦ by
      have h1 := (hpbar_d (t₀ + s) (hm hs)).scomp s
        ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt hm
      simpa [p_s, f, h, Function.comp_def] using h1
    have hH_cont : ContinuousOn H (Ici 0) :=
      ContinuousOn.pow (ContinuousOn.sub (fun s hs ↦ (hp_sd s hs).continuousWithinAt)
        (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)) 2
    have hH_d : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt H (-2 * (p_s s - p_init * exp (-s)) ^ 2) (Ici 0) s := fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun τ ↦ p_init * exp (-τ)) (-p_init * exp (-s)) (Ici 0) s := by
        refine ((Real.hasDerivAt_exp (-s)).comp s
          (hasDerivAt_id s).neg |>.const_mul p_init).hasDerivWithinAt.congr_deriv ?_
        ring
      exact (((hp_sd s hs).sub hexp).pow 2).congr_deriv (by dsimp; ring)
    have hH_le : ∀ s ≥ (0 : ℝ), H s ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg hH_cont (by simp [H, p_s, hpbar0]) hH_d
        (fun s _ _ ↦ by nlinarith [sq_nonneg (p_s s - p_init * exp (-s))])
    have hs0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    have hsq0 := hH_le (t - t₀) hs0
    have heq : p_bar t = p_init * exp (-(t - t₀)) := by
      have hsub0 : p_s (t - t₀) - p_init * exp (-(t - t₀)) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      dsimp [p_s] at hsub0; rw [add_sub_cancel] at hsub0; exact sub_eq_zero.mp hsub0
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  · dsimp [g, h]; rw [add_zero]
    rcases lt_or_gt_of_ne hy with hy' | hy'
    · have hy3 : y ^ 3 < 0 := Odd.pow_neg (by decide) hy'
      exact mul_neg_of_pos_of_neg (neg_pos.mpr (Real.arctan_zero ▸ Real.arctan_strictMono hy3)) hy'
    · have hy3 : 0 < y ^ 3 := pow_pos hy' 3
      exact mul_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.arctan_zero ▸ Real.arctan_strictMono hy3)) hy'
  · dsimp [g, h] at hy_d; simp only [add_zero] at hy_d
    exact attractivity_boundaryLayer_tendsto_zero hy0 hy_d
  · let ε : ℝ := min (ε_star / 2) (1 / exp (exp 1 * C))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨p, u, p_bar, y_hat, hp0, hu0, hp_d, hu_d, hpbar0, hpbar_d, hy0, hy_d, hp1⟩ :=
      attractivity_counterexample_sol_bound hε_pos
    refine ⟨ε, ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩, p, u, p_bar, y_hat, hp0, hu0,
      hp_d, hu_d, hpbar0, hpbar_d, hy0, hy_d, ?_⟩
    have hpbar1 : p_bar 1 = 0 := by
      let H : ℝ → ℝ := fun t ↦ p_bar t ^ 2
      have hH_cont : ContinuousOn H (Ici 0) :=
        ContinuousOn.pow (fun t ht ↦ (hpbar_d t ht).continuousWithinAt) 2
      have hH_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt H (-2 * p_bar t ^ 2) (Ici 0) t :=
        fun t ht ↦ ((hpbar_d t ht).pow 2).congr_deriv (by dsimp [f, h]; ring)
      have hH_le : ∀ t ≥ (0 : ℝ), H t ≤ 0 :=
        nonpos_of_hasDerivWithinAt_le_zero_of_nonneg hH_cont (by simp [H, hpbar0]) hH_d
          (fun t _ _ ↦ by nlinarith [sq_nonneg (p_bar t)])
      exact sq_eq_zero_iff.mp (le_antisymm (hH_le 1 zero_le_one) (sq_nonneg _))
    have hexp_le : exp (exp 1 * C) ≤ ε⁻¹ := by
      have hmin : ε ≤ 1 / exp (exp 1 * C) := min_le_right _ _
      rw [one_div] at hmin
      exact le_inv_of_le_inv₀ (by positivity) hmin
    have hlog_lt : exp 1 * C < log (1 + ε⁻¹) := by
      rw [← Real.log_exp (exp 1 * C)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hmul_lt : exp (-1) * ε * (exp 1 * C) < exp (-1) * ε * log (1 + ε⁻¹) :=
      mul_lt_mul_of_pos_left hlog_lt (by positivity)
    have hCε_eq : exp (-1) * ε * (exp 1 * C) = C * ε := by
      rw [show exp (-1) * ε * (exp 1 * C) = (exp (-1) * exp 1) * (C * ε) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hp1_gt : C * ε < p 1 := by linarith
    rw [hpbar1, sub_zero]
    exact hp1_gt.trans_le (le_abs_self _)

private lemma attractivity_boundaryLayer_abs_le {y₀ : ℝ} {y_hat : ℝ → ℝ}
    (hy0 : y_hat 0 = y₀)
    (hy_d : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (-arctan (y_hat η ^ 3)) (Ici 0) η) :
    ∀ η ≥ (0 : ℝ), |y_hat η| ≤ |y₀| := by
  have hy_cont : ContinuousOn y_hat (Ici 0) := fun η hη ↦ (hy_d η hη).continuousWithinAt
  let V : ℝ → ℝ := fun η ↦ y_hat η ^ 2
  have hV_d : ∀ η ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (-(2 * (y_hat η * arctan (y_hat η ^ 3)))) (Ici 0) η := fun η hη ↦
    ((hy_d η hη).pow 2).congr_deriv (by ring)
  have hV_le0 : ∀ η ≥ (0 : ℝ), V η ≤ y₀ ^ 2 := fun η hη ↦ by
    have hdiff : ∀ τ ≥ (0 : ℝ), V τ - y₀ ^ 2 ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg
        ((hy_cont.pow 2).sub continuousOn_const) (by simp [V, hy0])
        (fun τ hτ ↦ (hV_d τ hτ).sub (hasDerivWithinAt_const τ (Ici 0) (y₀ ^ 2)))
        (fun τ _ _ ↦ by linarith [mul_arctan_cube_nonneg (y_hat τ)])
    linarith [hdiff η hη]
  exact fun η hη ↦ sq_le_sq.mp (hV_le0 η hη)

private lemma attractivity_neighborhood_sol_bound {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) :
    ∃ p u p_bar y_hat : ℝ → ℝ, p 0 = 0 ∧ u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (-p t + u t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (ε⁻¹ • (-arctan (u t ^ 3))) (Ici 0) t) ∧
      p_bar 0 = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p_bar (-p_bar t + 0) (Ici 0) t) ∧
      y_hat 0 = u₀ - 0 ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (-arctan ((y_hat η + 0) ^ 3)) (Ici 0) η) ∧
      exp (-1) * (ε / u₀) * log (1 + u₀ ^ 2 / ε) ≤ p 1 := by
  obtain ⟨u, hu, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun _ v ↦ ε⁻¹ • (-arctan (v ^ 3))) (L := fun _ ↦ 2 * ε⁻¹) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ v₁ v₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hε), neg_sub_neg]
      exact (mul_le_mul_of_nonneg_left ((arctan_cube_lip _ _).trans_eq (by
        rw [abs_sub_comm])) (inv_nonneg.mpr hε.le)).trans_eq (by ring)) u₀
  obtain ⟨p, hp, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun t x ↦ -x + u t) (L := fun _ ↦ 1) continuousOn_const
    (fun _ ↦ continuousOn_const.add hu.continuousOn) (fun _ _ x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show (-x₁ + u _) - (-x₂ + u _) = -(x₁ - x₂) by ring, abs_neg]) 0
  obtain ⟨y_hat, hy, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := ℝ)
    (f := fun _ y ↦ -arctan ((y + 0) ^ 3)) (L := fun _ ↦ 2) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ y₁ y₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero, add_zero, neg_sub_neg]
      exact (arctan_cube_lip _ _).trans_eq (by rw [abs_sub_comm])) u₀
  let v : ℝ → ℝ := fun t ↦ u₀ * (1 + u₀ ^ 2 * t / ε)⁻¹
  have hv_denom_pos : ∀ t ∈ Ici (0 : ℝ), 0 < 1 + u₀ ^ 2 * t / ε :=
    fun t (ht : 0 ≤ t) ↦ by positivity
  have hv_cont : ContinuousOn v (Ici 0) :=
    continuousOn_const.mul ((continuousOn_const.add
      ((continuousOn_const.mul continuousOn_id).div_const ε)).inv₀
        fun t ht ↦ (hv_denom_pos t ht).ne')
  have hv_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (-(ε⁻¹ * u₀ * v t ^ 2)) (Ici 0) t :=
    fun t ht ↦ by
      have hpos : 1 + u₀ ^ 2 * t / ε ≠ 0 := (hv_denom_pos t ht).ne'
      refine ((((((hasDerivAt_id t).const_mul (u₀ ^ 2)).div_const ε).const_add 1).inv hpos
        |>.const_mul u₀)).hasDerivWithinAt.congr_deriv ?_
      dsimp [v]; field_simp [hpos, hε.ne']
  have hvu : ∀ t ≥ (0 : ℝ), v t ≤ u t := fun t ht ↦ by
    have hdiff : ∀ τ ≥ (0 : ℝ), v τ - u τ ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg (hv_cont.sub hu.continuousOn)
        (by simp [v, hu.apply_zero])
        (fun τ hτ ↦ (hv_d τ hτ).sub (hu.hasDerivWithinAt hτ))
        (fun τ hτ hle ↦ by
          have huv : u τ ≤ v τ := by linarith
          have hv_pos : 0 < v τ := mul_pos hu₀_pos (inv_pos.mpr (hv_denom_pos τ hτ))
          have hv_le_u₀ : v τ ≤ u₀ := mul_le_of_le_one_right hu₀_pos.le
            (inv_le_one_of_one_le₀ (by linarith [div_nonneg (mul_nonneg (sq_nonneg u₀) hτ) hε.le]))
          have hv3_le : v τ ^ 3 ≤ u₀ * v τ ^ 2 := by nlinarith [sq_nonneg (v τ)]
          have harctan_v : arctan (v τ ^ 3) ≤ v τ ^ 3 := by
            have h := arctan_lip (v τ ^ 3) 0
            rw [Real.arctan_zero, sub_zero, sub_zero,
              abs_of_nonneg (pow_nonneg hv_pos.le 3)] at h
            exact (le_abs_self _).trans h
          have hu3_le : u τ ^ 3 ≤ v τ ^ 3 := by
            have h1 : 0 ≤ (2 * v τ + u τ) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ u τ ^ 2 := sq_nonneg _
            nlinarith
          have harctan_u : arctan (u τ ^ 3) ≤ u₀ * v τ ^ 2 :=
            (Real.arctan_strictMono.monotone hu3_le).trans (harctan_v.trans hv3_le)
          rw [smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_left harctan_u (inv_nonneg.mpr hε.le)])
    linarith [hdiff t ht]
  let G : ℝ → ℝ := fun t ↦ (ε / u₀) * log (1 + u₀ ^ 2 * t / ε) - exp t * p t
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuousOn_const.mul ((continuousOn_const.add
      ((continuousOn_const.mul continuousOn_id).div_const ε)).log
        fun t ht ↦ (hv_denom_pos t ht).ne')).sub
      (Real.continuous_exp.continuousOn.mul hp.continuousOn)
  have hG_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt G (v t - exp t * u t) (Ici 0) t := fun t ht ↦ by
    have hpos : 1 + u₀ ^ 2 * t / ε ≠ 0 := (hv_denom_pos t ht).ne'
    have hlog : HasDerivWithinAt (fun τ ↦ (ε / u₀) * log (1 + u₀ ^ 2 * τ / ε)) (v t) (Ici 0) t :=
      by
        refine ((((((hasDerivAt_id t).const_mul (u₀ ^ 2)).div_const ε).const_add 1).log hpos
          |>.const_mul (ε / u₀))).hasDerivWithinAt.congr_deriv ?_
        dsimp [v]; field_simp [hpos, hε.ne', hu₀_pos.ne']
    have hexp : HasDerivWithinAt (fun τ ↦ exp τ * p τ) (exp t * u t) (Ici 0) t := by
      refine ((Real.hasDerivAt_exp t).hasDerivWithinAt.mul
        (hp.hasDerivWithinAt ht)).congr_deriv ?_
      ring
    exact hlog.sub hexp
  have hG_le : ∀ t ≥ (0 : ℝ), G t ≤ 0 :=
    nonpos_of_hasDerivWithinAt_le_zero_of_nonneg hG_cont (by simp [G, hp.apply_zero]) hG_d
      (fun t ht _ ↦ by
        have hv_pos : 0 < v t := mul_pos hu₀_pos (inv_pos.mpr (hv_denom_pos t ht))
        have hexp_ge1 : 1 ≤ exp t := Real.one_le_exp ht
        have h1 : v t ≤ exp t * v t := le_mul_of_one_le_left hv_pos.le hexp_ge1
        have h2 : exp t * v t ≤ exp t * u t :=
          mul_le_mul_of_nonneg_left (hvu t ht) (Real.exp_pos t).le
        linarith)
  have hp1 : exp (-1) * (ε / u₀) * log (1 + u₀ ^ 2 / ε) ≤ p 1 := by
    have hG1 := hG_le 1 zero_le_one
    dsimp [G] at hG1
    rw [mul_one] at hG1
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (ε / u₀) * log (1 + u₀ ^ 2 / ε) ≤ exp 1 * p 1) (Real.exp_pos (-1)).le
    have hexp_cancel : exp (-1) * (exp 1 * p 1) = p 1 := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨p, u, fun _ ↦ 0, y_hat, hp.apply_zero, hu.apply_zero,
    fun t ht ↦ hp.hasDerivWithinAt ht, fun t ht ↦ hu.hasDerivWithinAt ht, rfl,
    fun t _ ↦ by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ),
    by simpa using hy.apply_zero, fun η hη ↦ hy.hasDerivWithinAt hη, hp1⟩

/-- Neighborhood refinement of `tikhonov_attractivity_counterexample`: on the same globally
Lipschitz/bounded system `f(p, u, t) = -p + u`, `g(p, u, t) = -arctan(u^3)`, `h(p, t) = 0`, the
reduced origin is uniformly exponentially stable and the boundary-layer origin is both uniformly
Lyapunov stable (`|y_hat η| ≤ |y₀|`) and globally attractive, yet uniform `O(ε)` tracking fails
even inside every neighborhood `u₀ ∈ closedBall 0 r` (`r > 0`). -/
theorem tikhonov_attractivity_neighborhood_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun p u _ ↦ -p + u
    let g : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ -arctan (u ^ 3)
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (∀ p u t, g p u t = 0 ↔ u = h p t) ∧
    (∀ t p₁ p₂ u₁ u₂, |f p₁ u₁ t - f p₂ u₂ t| ≤ |p₁ - p₂| + |u₁ - u₂|) ∧
    (∀ p₁ p₂ u₁ u₂ t₁ t₂, |g p₁ u₁ t₁ - g p₂ u₂ t₂| ≤ 2 * |u₁ - u₂|) ∧
    (∀ p₁ p₂ t₁ t₂, |h p₁ t₁ - h p₂ t₂| ≤ 0) ∧
    (∀ p u t, |g p u t| < π / 2) ∧
    (∀ t, f 0 (h 0 t) t = 0) ∧
    (∀ t p₁ p₂, (f p₁ (h p₁ t) t - f p₂ (h p₂ t) t) * (p₁ - p₂) ≤ -(|p₁ - p₂| ^ 2)) ∧
    (∀ t₀ p_init : ℝ, ∀ p_bar : ℝ → ℝ, p_bar t₀ = p_init →
      (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) →
      ∀ t ≥ t₀, |p_bar t| ≤ |p_init| * exp (-(t - t₀))) ∧
    (∀ p t y, y ≠ 0 → g p (y + h p t) t * y < 0) ∧
    (∀ p t₀ y₀ : ℝ, ∀ y_hat : ℝ → ℝ, y_hat 0 = y₀ →
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p (y_hat η + h p t₀) t₀) (Ici 0) η) →
      (∀ η ≥ (0 : ℝ), |y_hat η| ≤ |y₀|) ∧ Tendsto y_hat atTop (𝓝 0)) ∧
    (∀ r > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∀ ε_star > (0 : ℝ),
      ∃ u₀ ∈ Metric.closedBall (0 : ℝ) r, ∃ ε ∈ Ioo (0 : ℝ) ε_star,
        ∃ p u p_bar y_hat : ℝ → ℝ, p 0 = 0 ∧ u 0 = u₀ ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (f (p t) (u t) t) (Ici 0) t) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici 0) t) ∧
          p_bar 0 = 0 ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici 0) t) ∧
          y_hat 0 = u₀ - h 0 0 ∧
          (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g 0 (y_hat η + h 0 0) 0) (Ici 0) η) ∧
          C * ε < |p 1 - p_bar 1|) := by
  intro f g h
  refine ⟨fun p u t ↦ ?_, fun t p₁ p₂ u₁ u₂ ↦ ?_, fun _ _ u₁ u₂ _ _ ↦ ?_,
    fun _ _ _ _ ↦ by simp [h], fun p u t ↦ ?_, fun t ↦ by simp [f, h], fun t p₁ p₂ ↦ ?_,
    fun t₀ p_init p_bar hpbar0 hpbar_d t ht ↦ ?_, fun p t y hy ↦ ?_,
    fun p t₀ y₀ y_hat hy0 hy_d ↦ ?_, fun r hr C hC ε_star hε_star ↦ ?_⟩
  · dsimp [g, h]
    rw [neg_eq_zero]
    exact ⟨fun hu ↦ (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp
        (Real.arctan_strictMono.injective (hu.trans Real.arctan_zero.symm)),
      fun hu ↦ by rw [hu]; simp⟩
  · rw [show f p₁ u₁ t - f p₂ u₂ t = -(p₁ - p₂) + (u₁ - u₂) by dsimp [f]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  · dsimp [g]; rw [neg_sub_neg, abs_sub_comm]
    exact arctan_cube_lip u₁ u₂
  · dsimp [g]; rw [abs_neg, abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · dsimp [f, h]
    rw [show (-p₁ + 0 - (-p₂ + 0)) * (p₁ - p₂) = -(p₁ - p₂) ^ 2 by ring, sq_abs]
  · let p_s : ℝ → ℝ := fun s ↦ p_bar (t₀ + s)
    let H : ℝ → ℝ := fun s ↦ (p_s s - p_init * exp (-s)) ^ 2
    have hm : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun _ hs ↦ le_add_of_nonneg_right hs
    have hp_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt p_s (-p_s s) (Ici 0) s := fun s hs ↦ by
      have h1 := (hpbar_d (t₀ + s) (hm hs)).scomp s
        ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt hm
      simpa [p_s, f, h, Function.comp_def] using h1
    have hH_cont : ContinuousOn H (Ici 0) :=
      ContinuousOn.pow (ContinuousOn.sub (fun s hs ↦ (hp_sd s hs).continuousWithinAt)
        (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)) 2
    have hH_d : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt H (-2 * (p_s s - p_init * exp (-s)) ^ 2) (Ici 0) s := fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun τ ↦ p_init * exp (-τ)) (-p_init * exp (-s)) (Ici 0) s := by
        refine ((Real.hasDerivAt_exp (-s)).comp s
          (hasDerivAt_id s).neg |>.const_mul p_init).hasDerivWithinAt.congr_deriv ?_
        ring
      exact (((hp_sd s hs).sub hexp).pow 2).congr_deriv (by dsimp; ring)
    have hH_le : ∀ s ≥ (0 : ℝ), H s ≤ 0 :=
      nonpos_of_hasDerivWithinAt_le_zero_of_nonneg hH_cont (by simp [H, p_s, hpbar0]) hH_d
        (fun s _ _ ↦ by nlinarith [sq_nonneg (p_s s - p_init * exp (-s))])
    have hs0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    have hsq0 := hH_le (t - t₀) hs0
    have heq : p_bar t = p_init * exp (-(t - t₀)) := by
      have hsub0 : p_s (t - t₀) - p_init * exp (-(t - t₀)) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      dsimp [p_s] at hsub0; rw [add_sub_cancel] at hsub0; exact sub_eq_zero.mp hsub0
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  · dsimp [g, h]; rw [add_zero]
    rcases lt_or_gt_of_ne hy with hy' | hy'
    · have hy3 : y ^ 3 < 0 := Odd.pow_neg (by decide) hy'
      exact mul_neg_of_pos_of_neg (neg_pos.mpr (Real.arctan_zero ▸ Real.arctan_strictMono hy3)) hy'
    · have hy3 : 0 < y ^ 3 := pow_pos hy' 3
      exact mul_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.arctan_zero ▸ Real.arctan_strictMono hy3)) hy'
  · dsimp [g, h] at hy_d; simp only [add_zero] at hy_d
    exact ⟨attractivity_boundaryLayer_abs_le hy0 hy_d,
      attractivity_boundaryLayer_tendsto_zero hy0 hy_d⟩
  · let u₀ : ℝ := min r 1
    have hu₀_pos : 0 < u₀ := lt_min hr zero_lt_one
    have hu₀_mem : u₀ ∈ Metric.closedBall (0 : ℝ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu₀_pos]
      exact min_le_left r 1
    let ε : ℝ := min (ε_star / 2) (u₀ ^ 2 / exp (exp 1 * u₀ * C))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨p, u, p_bar, y_hat, hp0, hu0, hp_d, hu_d, hpbar0, hpbar_d, hy0, hy_d, hp1⟩ :=
      attractivity_neighborhood_sol_bound hε_pos hu₀_pos
    refine ⟨u₀, hu₀_mem, ε, ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩, p, u, p_bar,
      y_hat, hp0, hu0, hp_d, hu_d, hpbar0, hpbar_d, hy0, hy_d, ?_⟩
    have hpbar1 : p_bar 1 = 0 := by
      let H : ℝ → ℝ := fun t ↦ p_bar t ^ 2
      have hH_cont : ContinuousOn H (Ici 0) :=
        ContinuousOn.pow (fun t ht ↦ (hpbar_d t ht).continuousWithinAt) 2
      have hH_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt H (-2 * p_bar t ^ 2) (Ici 0) t :=
        fun t ht ↦ ((hpbar_d t ht).pow 2).congr_deriv (by dsimp [f, h]; ring)
      have hH_le : ∀ t ≥ (0 : ℝ), H t ≤ 0 :=
        nonpos_of_hasDerivWithinAt_le_zero_of_nonneg hH_cont (by simp [H, hpbar0]) hH_d
          (fun t _ _ ↦ by nlinarith [sq_nonneg (p_bar t)])
      exact sq_eq_zero_iff.mp (le_antisymm (hH_le 1 zero_le_one) (sq_nonneg _))
    have hexp_le : exp (exp 1 * u₀ * C) ≤ u₀ ^ 2 / ε := by
      have hmin : ε ≤ u₀ ^ 2 / exp (exp 1 * u₀ * C) := min_le_right _ _
      rw [le_div_iff₀ (Real.exp_pos _)] at hmin
      exact (le_div_iff₀ hε_pos).mpr (by linarith only [hmin])
    have hlog_lt : exp 1 * u₀ * C < log (1 + u₀ ^ 2 / ε) := by
      rw [← Real.log_exp (exp 1 * u₀ * C)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hmul_lt : exp (-1) * (ε / u₀) * (exp 1 * u₀ * C) <
        exp (-1) * (ε / u₀) * log (1 + u₀ ^ 2 / ε) :=
      mul_lt_mul_of_pos_left hlog_lt (by positivity)
    have hCε_eq : exp (-1) * (ε / u₀) * (exp 1 * u₀ * C) = C * ε := by
      have hexp1 : exp (-1) * exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [show exp (-1) * (ε / u₀) * (exp 1 * u₀ * C) =
        (exp (-1) * exp 1) * (u₀ / u₀) * (C * ε) by ring, hexp1, div_self hu₀_pos.ne',
        one_mul, one_mul]
    have hp1_gt : C * ε < p 1 := by linarith
    rw [hpbar1, sub_zero]
    exact hp1_gt.trans_le (le_abs_self _)

private noncomputable def e₀_11 : JointState 1 1 := WithLp.toLp 2 (fun _ ↦ 1)
private lemma norm_e₀_11 : ‖e₀_11‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀_11]
private lemma eq_apply_smul_e₀ (v : JointState 1 1) : v = v (0, 0) • e₀_11 := by
  ext i; fin_cases i; simp [e₀_11]
private lemma norm_11 (v : JointState 1 1) : ‖v‖ = |v (0, 0)| := by
  conv_lhs => rw [eq_apply_smul_e₀ v]
  rw [norm_smul, Real.norm_eq_abs, norm_e₀_11, mul_one]
private lemma toEuclideanLin_11 (A : JointMatrix 1 1) (v : JointState 1 1) :
    A.toEuclideanLin v = (A (0, 0) (0, 0) * v (0, 0)) • e₀_11 := by
  ext i; fin_cases i; simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, e₀_11]
private lemma one_toEuclideanLin_11 (v : JointState 1 1) :
    (1 : JointMatrix 1 1).toEuclideanLin v = v := by
  rw [toEuclideanLin_11, Matrix.one_apply_eq, one_mul]; exact (eq_apply_smul_e₀ v).symm

private noncomputable def blowup_c (p : JointState 1 1) (t : ℝ) : JointState 1 1 :=
  p - (exp (-2 * t) / (1 + exp (p (0, 0)))) • e₀_11
private noncomputable def blowup_Jp (p : JointState 1 1) (t : ℝ) : JointMatrix 1 1 :=
  Matrix.of fun _ _ ↦ 1 + exp (-2 * t + p (0, 0)) / (1 + exp (p (0, 0))) ^ 2
private noncomputable def blowup_Jt (p : JointState 1 1) (t : ℝ) : JointState 1 1 :=
  (2 * exp (-2 * t) / (1 + exp (p (0, 0)))) • e₀_11

private lemma blowup_hasFDerivAt (x : JointState 1 1) (t : ℝ) :
    HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ blowup_c q.1 q.2)
      (((blowup_Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (blowup_Jt x t))) (x, t) := by
  let L_fst := ContinuousLinearMap.fst ℝ (JointState 1 1) ℝ
  let L_t := ContinuousLinearMap.snd ℝ (JointState 1 1) ℝ
  let L_p : JointState 1 1 × ℝ →L[ℝ] ℝ := (EuclideanSpace.proj (0, 0)).comp L_fst
  have h1 : HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ exp (-2 * q.2)) ((exp (-2 * t) * (-2)) • L_t)
      (x, t) := ((Real.hasDerivAt_exp (-2 * t)).comp_hasFDerivAt (x, t)
    (L_t.hasFDerivAt.const_mul (-2))).congr_fderiv (ContinuousLinearMap.ext fun ⟨_,
      _⟩ ↦ by simp [L_t]; ring)
  have h2_inv : HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ (1 + exp (q.1 (0, 0)))⁻¹)
      ((-(exp (x (0, 0)) / (1 + exp (x (0, 0))) ^ 2)) • L_p) (x, t) :=
    (((((Real.hasDerivAt_exp (x (0, 0))).const_add 1).inv (by positivity)).congr_deriv
      (neg_div _ _)).comp_hasFDerivAt (x, t) L_p.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [L_p])
  have hdiv : HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ exp (-2 * q.2) / (1 + exp (q.1 (0, 0))))
      (exp (-2 * t) • (-(exp (x (0, 0)) / (1 + exp (x (0, 0))) ^ 2) • L_p) +
        (1 + exp (x (0, 0)))⁻¹ • ((exp (-2 * t) * (-2)) • L_t)) (x, t) := by
    simpa only [div_eq_mul_inv, Pi.mul_def] using h1.mul h2_inv
  refine (L_fst.hasFDerivAt.sub (hdiv.smul_const e₀_11)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_)
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    L_fst, L_t, L_p, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  change dx - _ = (blowup_Jp x t).toEuclideanLin dx + dt • blowup_Jt x t
  rw [toEuclideanLin_11, blowup_Jp, Matrix.of_apply, blowup_Jt]
  conv_lhs => lhs; rw [eq_apply_smul_e₀ dx]
  rw [smul_smul, ← add_smul, ← sub_smul]; congr 1; rw [Real.exp_add]
  have hne : 1 + exp (x (0, 0)) ≠ 0 := by positivity
  change dx (0, 0) - (exp (-2 * t) * (-(exp (x (0, 0)) / (1 + exp (x (0, 0))) ^ 2) * dx (0, 0))
    + (1 + exp (x (0, 0)))⁻¹ * (exp (-2 * t) * -2 * dt)) =
    (1 + exp (-2 * t) * exp (x (0, 0)) / (1 + exp (x (0, 0))) ^ 2) * dx (0, 0) +
      dt * (2 * exp (-2 * t) / (1 + exp (x (0, 0))))
  field_simp [hne]; ring

private lemma blowup_inv_locLip : LocallyLipschitz (fun q : JointState 1 1 × ℝ ↦
    (1 - blowup_Jp q.1 q.2)⁻¹.toEuclideanLin.toContinuousLinearMap) := by
  let φ : JointState 1 1 × ℝ → ℝ :=
    fun q ↦ -(exp (2 * q.2 - q.1 (0, 0)) * (1 + exp (q.1 (0, 0))) ^ 2)
  have heq : (fun q : JointState 1 1 × ℝ ↦ (1 -
    blowup_Jp q.1 q.2)⁻¹.toEuclideanLin.toContinuousLinearMap) =
      fun q ↦ φ q • ContinuousLinearMap.id ℝ (JointState 1 1) := by
    ext1 ⟨p, t⟩; have hmat : (1 - blowup_Jp p t)⁻¹ = φ (p, t) • (1 : JointMatrix 1 1) := by
      refine Matrix.inv_eq_right_inv ?_
      have hM : 1 - blowup_Jp p t = (-(exp (-2 * t + p (0, 0)) / (1 + exp (p (0, 0))) ^ 2)) •
          (1 : JointMatrix 1 1) := by ext i j; fin_cases i; fin_cases j; simp [blowup_Jp]
      rw [hM, smul_mul_smul_comm, mul_one]; have hpos : (1 + exp (p (0, 0))) ^ 2 ≠ 0 := by
        positivity
      have hsc : exp (-2 * t + p (0, 0)) / (1 + exp (p (0, 0))) ^ 2 *
          (exp (2 * t - p (0, 0)) * (1 + exp (p (0, 0))) ^ 2) = 1 := by
        field_simp [hpos]; rw [← Real.exp_add, show -(2 * t) + p (0, 0) + (2 * t - p (0, 0)) = 0
          by ring, Real.exp_zero]
      dsimp [φ]; rw [neg_mul_neg, hsc, one_smul]
    refine ContinuousLinearMap.ext fun v ↦ ?_; rw [smul_apply, ContinuousLinearMap.id_apply, hmat]
    change (φ (p, t) • (1 : JointMatrix 1 1)).toEuclideanLin v = φ (p, t) • v
    rw [toEuclideanLin_11, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_comm,
      ← smul_smul, smul_comm, ← eq_apply_smul_e₀ v]
  rw [heq]; have h_proj : ContDiff ℝ 1 (fun q : JointState 1 1 × ℝ ↦ q.1 (0, 0)) :=
    ((EuclideanSpace.proj (0, 0)).comp (ContinuousLinearMap.fst ℝ (JointState 1 1) ℝ)).contDiff
  exact (((((contDiff_const (c := (2 : ℝ))).mul
    (ContinuousLinearMap.snd ℝ (JointState 1 1) ℝ).contDiff).sub h_proj).exp.mul
    (((contDiff_const (c := (1 : ℝ))).add h_proj.exp).pow 2)).neg.smul
    (contDiff_const (c := ContinuousLinearMap.id ℝ (JointState 1 1)))).locallyLipschitz

/-- Counterexample to global existence in `th: main result` (`arxiv.tex` L512–523): even when `c`
is smooth with `1 - Jp` everywhere invertible and locally Lipschitz inverse, `TVD-C` blows up
before `t = log 2`. -/
theorem main_result_blowup_counterexample :
    let e₀ : JointState 1 1 := WithLp.toLp 2 (fun _ ↦ 1)
    let c : JointState 1 1 → ℝ → JointState 1 1 :=
      fun p t ↦ p - (exp (-2 * t) / (1 + exp (p (0, 0)))) • e₀
    let Jp : JointState 1 1 → ℝ → JointMatrix 1 1 := fun p t ↦ Matrix.of fun _ _ ↦
      1 + exp (-2 * t + p (0, 0)) / (1 + exp (p (0, 0))) ^ 2
    let Jt : JointState 1 1 → ℝ → JointState 1 1 :=
      fun p t ↦ (2 * exp (-2 * t) / (1 + exp (p (0, 0)))) • e₀
    (∀ x t, HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ c q.1 q.2)
      (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t)) ∧
    (∀ p t, (1 - Jp p t) (0, 0) (0, 0) = -(exp (-2 * t + p (0, 0)) / (1 + exp (p (0, 0))) ^ 2) ∧
      0 < -(1 - Jp p t) (0, 0) (0, 0) ∧ IsUnit (1 - Jp p t).det) ∧
    LocallyLipschitz (fun q : JointState 1 1 × ℝ ↦
      (1 - Jp q.1 q.2)⁻¹.toEuclideanLin.toContinuousLinearMap) ∧
    ¬ ∃ p : ℝ → JointState 1 1, IsTvdCSolution c Jp Jt 1 0 p := by
  intro e₀ c Jp Jt; refine ⟨blowup_hasFDerivAt, fun p t ↦ ?_, blowup_inv_locLip, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hsub : (1 - Jp p t) (0, 0) (0, 0) =
    -(exp (-2 * t + p (0, 0)) / (1 + exp (p (0, 0))) ^ 2) :=
      by simp [Jp]
    refine ⟨hsub, by rw [hsub, neg_neg]; positivity, ?_⟩
    let u : Unique (Fin 1 × Fin 1) :=
      ⟨⟨(0, 0)⟩, fun ⟨a, b⟩ ↦ Prod.ext (Fin.eq_zero a) (Fin.eq_zero b)⟩
    rw [@Matrix.det_unique ℝ _ (Fin 1 × Fin 1) u _ _ _]
    exact Ne.isUnit (by change (1 - Jp p t) (0, 0) (0, 0) ≠ 0; rw [hsub, neg_ne_zero]; positivity)
  · have h0 := congrArg (fun v : JointState 1 1 ↦ v (0, 0)) (tvdC_error_eq_exp_smul_of_hasFDerivAt
      hp blowup_hasFDerivAt (t := log 2) (Real.log_nonneg (by norm_num)))
    change p (log 2) (0, 0) - (p (log 2) (0, 0) - exp (-2 * log 2) / (1 + exp (p (log 2) (0, 0)))
      * 1) = exp (-1 * log 2) * (0 - (0 - exp (-2 * 0) / (1 + exp 0) * 1)) at h0
    have hexp1 : exp (-log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hexp2 : exp (-2 * log 2) = 1 / 4 := by
      rw [show -2 * log 2 = -(log 2 + log 2) by ring, Real.exp_neg, Real.exp_add,
        Real.exp_log (by norm_num)]; norm_num
    rw [sub_sub_cancel, mul_one, neg_one_mul, hexp1, mul_zero, Real.exp_zero,
      show (1 : ℝ) + 1 = 2 by norm_num, mul_one, zero_sub, zero_sub, neg_neg, hexp2] at h0
    have hpos : 0 < 1 + exp (p (log 2) (0, 0)) := by positivity
    have heq1 : 1 + exp (p (log 2) (0, 0)) = 1 := by field_simp [hpos.ne'] at h0; linarith
    exact (Real.exp_pos _).ne' (by linarith)

private noncomputable def uniform_c (_ : JointState 1 1) (t : ℝ) : JointState 1 1 :=
  ((1 / 2 : ℝ) * sin (t ^ 2)) • e₀_11
private noncomputable def uniform_Jp (_ : JointState 1 1) (_ : ℝ) : JointMatrix 1 1 := 0
private noncomputable def uniform_Jt (_ : JointState 1 1) (t : ℝ) : JointState 1 1 :=
  (t * cos (t ^ 2)) • e₀_11
private noncomputable def uniform_pbar (t : ℝ) : JointState 1 1 :=
  ((1 / 2 : ℝ) * sin (t ^ 2)) • e₀_11

private lemma uniform_hasFDerivAt (x : JointState 1 1) (t : ℝ) :
    HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ uniform_c q.1 q.2)
      (((uniform_Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (uniform_Jt x t))) (x, t) := by
  let L_t := ContinuousLinearMap.snd ℝ (JointState 1 1) ℝ
  have hsq : HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ q.2 ^ 2) ((2 * t) • L_t) (x, t) :=
    (L_t.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, dt⟩ ↦ by simp [L_t])
  have hsin : HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ (1 / 2 : ℝ) * sin (q.2 ^ 2))
      ((t * cos (t ^ 2)) • L_t) (x, t) :=
    (((Real.hasDerivAt_sin (t ^ 2)).comp_hasFDerivAt (x, t) hsq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, dt⟩ ↦ by simp [L_t]; ring)
  refine (hsin.smul_const e₀_11).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, dt⟩ ↦ ?_)
  simp [uniform_Jp, uniform_Jt, L_t, smul_smul, mul_comm]

private lemma leastSquaresGrad_one_eq (r u : JointState 1 1) :
    leastSquaresGrad (1 : JointMatrix 1 1) r u = u - r := by
  rw [leastSquaresGrad_def, Matrix.transpose_one, one_mul, one_toEuclideanLin_11,
    one_toEuclideanLin_11]

private lemma uniform_sp_existsUnique {ε : ℝ} (hε : 0 < ε) :
    ∃ p u, IsTvdSPSolution uniform_c uniform_Jp uniform_Jt 1 ε 0 0 p u ∧
      ∀ p' u', IsTvdSPSolution uniform_c uniform_Jp uniform_Jt 1 ε 0 0 p' u' →
        EqOn p' p (Ici 0) ∧ EqOn u' u (Ici 0) := by
  let F : ℝ → JointState 1 1 × JointState 1 1 → JointState 1 1 × JointState 1 1 :=
    fun t z ↦ (z.2, -(ε⁻¹ • (z.2 + z.1 - uniform_pbar t - uniform_Jt 0 t)))
  have hgrad_eq : ∀ t p u, -(ε⁻¹ • leastSquaresGrad (1 - uniform_Jp p t)
      (-(1 : ℝ) • (p - uniform_c p t) + uniform_Jt p t) u) =
      -(ε⁻¹ • (u + p - uniform_pbar t - uniform_Jt 0 t)) := fun t p u ↦ by
    rw [uniform_Jp, sub_zero, leastSquaresGrad_one_eq, neg_smul, one_smul]
    dsimp [uniform_c, uniform_pbar, uniform_Jt]; congr 2; abel
  have hF_cont : ∀ z, ContinuousOn (fun t ↦ F t z) (Ici 0) := fun ⟨_, _⟩ ↦
    (continuous_const.prodMk (((continuous_const.sub ((continuous_const.mul
      (Real.continuous_sin.comp (continuous_pow 2))).smul continuous_const)).sub
      ((continuous_id.mul (Real.continuous_cos.comp (continuous_pow 2))).smul
      continuous_const)).const_smul ε⁻¹).neg).continuousOn
  have hF_lip : ∀ t ∈ Ici (0 : ℝ), ∀ z₁ z₂,
      ‖F t z₁ - F t z₂‖ ≤ max 1 (2 * ε⁻¹) * ‖z₁ - z₂‖ := fun t _ ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ ↦ by
    simp only [F, Prod.norm_def, max_le_iff]
    have h1 : ‖u₁ - u₂‖ ≤ ‖(p₁, u₁) - (p₂, u₂)‖ := le_max_right _ _
    have h0 : ‖p₁ - p₂‖ ≤ ‖(p₁, u₁) - (p₂, u₂)‖ := le_max_left _ _
    refine ⟨h1.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)), ?_⟩
    rw [Prod.snd_sub, show -(ε⁻¹ • (u₁ + p₁ - uniform_pbar t - uniform_Jt 0 t)) -
        -(ε⁻¹ • (u₂ + p₂ - uniform_pbar t - uniform_Jt 0 t)) = -(ε⁻¹ • ((u₁ - u₂) + (p₁ - p₂)))
      by module, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    have hle2 : ε⁻¹ * ‖(u₁ - u₂) + (p₁ - p₂)‖ ≤ (2 * ε⁻¹) * ‖(p₁, u₁) - (p₂, u₂)‖ := by
      have := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h0))
        (inv_nonneg.mpr hε.le); linarith
    exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨z, hz, hz_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci continuousOn_const hF_cont
    hF_lip ((0 : JointState 1 1), (0 : JointState 1 1))
  refine ⟨fun t ↦ (z t).1, fun t ↦ (z t).2, ?_, fun p' u' hsp' ↦ ?_⟩
  · exact isTvdSPSolution_iff.mpr ⟨continuous_fst.comp_continuousOn hz.continuousOn,
      continuous_snd.comp_continuousOn hz.continuousOn, congrArg Prod.fst hz.apply_zero,
      congrArg Prod.snd hz.apply_zero, fun t ht ↦ ⟨(ContinuousLinearMap.fst ℝ (JointState 1 1)
        (JointState 1 1)).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht),
        ((ContinuousLinearMap.snd ℝ (JointState 1 1)
          (JointState 1 1)).hasFDerivAt.comp_hasDerivWithinAt
          t (hz.hasDerivWithinAt ht)).congr_deriv (hgrad_eq t (z t).1 (z t).2).symm⟩⟩
  · rcases isTvdSPSolution_iff.mp hsp' with ⟨hp'_c, hu'_c, hp'0, hu'0, hderiv⟩
    have hz' := hz_uniq (fun t ↦ (p' t, u' t)) ⟨hp'_c.prodMk hu'_c, Prod.ext hp'0 hu'0, fun t ht ↦
      (hderiv t ht).1.prodMk ((hderiv t ht).2.congr_deriv (hgrad_eq t (p' t) (u' t)))⟩
    exact ⟨fun t ht ↦ congrArg Prod.fst (hz' ht), fun t ht ↦ congrArg Prod.snd (hz' ht)⟩

private lemma uniform_mvt_derivs {ε : ℝ} (hε : 0 < ε) {p u : ℝ → JointState 1 1}
    (hsp : IsTvdSPSolution uniform_c uniform_Jp uniform_Jt 1 ε 0 0 p u) :
    let p0 : ℝ → ℝ := fun t ↦ p t (0, 0); let u0 : ℝ → ℝ := fun t ↦ u t (0, 0)
    let pb0 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * sin (t ^ 2)
    let w0 : ℝ → ℝ := fun t ↦ ε * u0 t + p0 t - pb0 t
    ∀ t > (0 : ℝ), HasDerivAt p0 (u0 t) t ∧ HasDerivAt w0 (-(p0 t - pb0 t)) t := by
  intro p0 u0 pb0 w0 t ht
  rcases (isTvdSPSolution_smul_deriv_u hε.ne').mp hsp with ⟨_, _, _, _, hderiv⟩
  have hp_d := ((EuclideanSpace.proj (0, 0)).hasFDerivAt.comp_hasDerivWithinAt t
    (hderiv t ht.le).1).hasDerivAt (Ici_mem_nhds ht)
  have hsu_d := ((EuclideanSpace.proj (0, 0)).hasFDerivAt.comp_hasDerivWithinAt t
    (hderiv t ht.le).2).hasDerivAt (Ici_mem_nhds ht)
  have hpb_d : HasDerivAt pb0 (t * cos (t ^ 2)) t :=
    (((Real.hasDerivAt_sin (t ^ 2)).comp t (hasDerivAt_pow 2 t)).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  have hsu_eq : (EuclideanSpace.proj (0, 0)) (-leastSquaresGrad (1 - uniform_Jp (p t) t)
      (-(1 : ℝ) • (p t - uniform_c (p t) t) + uniform_Jt (p t) t) (u t)) =
      -u0 t - (p0 t - pb0 t) + t * cos (t ^ 2) := by
    rw [show (1 : JointMatrix 1 1) - uniform_Jp (p t) t = 1 from sub_zero _,
      leastSquaresGrad_one_eq]; simp [uniform_c, uniform_Jt, u0, p0, pb0, e₀_11]; ring
  refine ⟨hp_d, (((hsu_d.congr_deriv hsu_eq).add hp_d).sub hpb_d).congr_deriv ?_⟩
  change (-u0 t - (p0 t - pb0 t) + t * cos (t ^ 2)) + u0 t - t * cos (t ^ 2) = -(p0 t - pb0 t); ring

private lemma uniform_mvt_contradiction {ε : ℝ} (hε : 0 < ε) {p u : ℝ → JointState 1 1}
    (hsp : IsTvdSPSolution uniform_c uniform_Jp uniform_Jt 1 ε 0 0 p u)
    {M : ℝ} (hM_lt : M < 1 / 2) (hbd : ∀ t ≥ (0 : ℝ), ‖p t - uniform_pbar t‖ ≤ M) : False := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbd 0 le_rfl)
  let p0 : ℝ → ℝ := fun t ↦ p t (0, 0); let u0 : ℝ → ℝ := fun t ↦ u t (0, 0)
  let pb0 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * sin (t ^ 2); let w0 : ℝ → ℝ :=
    fun t ↦ ε * u0 t + p0 t - pb0 t
  have hbd_pt : ∀ t ≥ (0 : ℝ), -M ≤ p0 t - pb0 t ∧ p0 t - pb0 t ≤ M := fun t ht ↦ abs_le.mp (by
    rw [show pb0 t = uniform_pbar t (0, 0) by simp [uniform_pbar, e₀_11, pb0],
      show p0 t - uniform_pbar t (0, 0) = (p t - uniform_pbar t) (0, 0) by rfl, ← norm_11]
    exact hbd t ht)
  have hderiv_pos :=
    uniform_mvt_derivs hε hsp; rcases isTvdSPSolution_iff.mp hsp with ⟨hp_c, hu_c, _, _, _⟩
  let B : ℝ := max π (3 * M * π / (2 * ε * (1 - 2 * M)) + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le Real.pi_pos (le_max_left _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (B ^ 2 / (2 * π))
  have hk_gt : B ^ 2 < 2 * π * k := by
    rw [mul_comm (2 * π)]; rwa [div_lt_iff₀ (by positivity)] at hk
  let tm : ℕ → ℝ := fun m ↦ sqrt (2 * π * k + m * π / 2)
  have hsq : ∀ m, tm m ^ 2 = 2 * π * k + m * π / 2 := fun m ↦ Real.sq_sqrt (by positivity)
  let t₁ := tm 1; let t₃ := tm 3; let t₅ := tm 5
  have hBt₁ : B < t₁ := (Real.sqrt_sq hB_pos.le).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _)
    (by push_cast; linarith only [hk_gt, Real.pi_pos])
  have ht₁₃ : t₁ < t₃ :=
    Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith only [Real.pi_pos])
  have ht₃₅ : t₃ < t₅ :=
    Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith only [Real.pi_pos])
  have ht₁_pos : 0 < t₁ := hB_pos.trans hBt₁
  have hpb₁ : pb0 t₁ = 1 / 2 := by dsimp [pb0]; rw [hsq 1, show 2 * π * k + ((1 : ℕ) : ℝ) * π / 2 =
    π / 2 + k * (2 * π) by push_cast; ring, Real.sin_periodic.nat_mul k _, Real.sin_pi_div_two,
      mul_one]
  have hpb₃ : pb0 t₃ = -(1 / 2) := by
    dsimp [pb0]; rw [hsq 3, show 2 * π * k + ((3 : ℕ) : ℝ) * π / 2 = (π / 2 + π) + k * (2 * π) by
      push_cast; ring, Real.sin_periodic.nat_mul k _, Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hpb₅ : pb0 t₅ = 1 / 2 := by
    dsimp [pb0]; rw [hsq 5, show 2 * π * k + ((5 : ℕ) : ℝ) * π / 2 =
      π / 2 + ((k + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_periodic.nat_mul (k + 1) _, Real.sin_pi_div_two, mul_one]
  have hp_c0 : ContinuousOn p0 (Ici 0) :=
    (EuclideanSpace.proj (0, 0)).continuous.comp_continuousOn hp_c
  have hu_c0 : ContinuousOn u0 (Ici 0) :=
    (EuclideanSpace.proj (0, 0)).continuous.comp_continuousOn hu_c
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope p0 u0 ht₁₃
    (hp_c0.mono fun _ hs ↦ ht₁_pos.le.trans hs.1) fun s hs ↦ (hderiv_pos s (ht₁_pos.trans hs.1)).1
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope p0 u0 ht₃₅
    (hp_c0.mono fun _ hs ↦ (ht₁_pos.trans ht₁₃).le.trans hs.1)
    fun s hs ↦ (hderiv_pos s ((ht₁_pos.trans ht₁₃).trans hs.1)).1
  have hξη : ξ < η := hξ.2.trans hη.1
  obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope w0 (fun s ↦ -(p0 s - pb0 s)) hξη
    ((((continuousOn_const.mul hu_c0).add hp_c0).sub (continuous_const.mul
      (Real.continuous_sin.comp (continuous_pow 2))).continuousOn).mono fun _ hs ↦
      (ht₁_pos.trans hξ.1).le.trans hs.1) fun s hs ↦
        (hderiv_pos s ((ht₁_pos.trans hξ.1).trans hs.1)).2
  have hΔ_pos : 0 < t₅ - t₁ := sub_pos.mpr (ht₁₃.trans ht₃₅)
  have huξ_le : u0 ξ ≤ -(1 - 2 * M) / (t₅ - t₁) := by
    rw [hξ_eq, div_le_div_iff₀ (sub_pos.mpr ht₁₃) hΔ_pos]
    exact (mul_le_mul_of_nonneg_right (by linarith only [(hbd_pt t₁ ht₁_pos.le).1,
      (hbd_pt t₃ (ht₁_pos.trans ht₁₃).le).2, hpb₁, hpb₃]) hΔ_pos.le).trans
      (mul_le_mul_of_nonpos_left (by linarith only [ht₃₅]) (by linarith only [hM_lt]))
  have huη_ge : (1 - 2 * M) / (t₅ - t₁) ≤ u0 η := by
    rw [hη_eq, div_le_div_iff₀ hΔ_pos (sub_pos.mpr ht₃₅)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [ht₁₃]) (by linarith only [hM_lt])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [(hbd_pt t₃ (ht₁_pos.trans ht₁₃).le).2,
        (hbd_pt t₅ (ht₁_pos.trans (ht₁₃.trans ht₃₅)).le).1, hpb₃, hpb₅]) hΔ_pos.le)
  have hw_le : w0 η - w0 ξ ≤ M * (t₅ - t₁) := by
    rw [show w0 η - w0 ξ =
      -(p0 ζ - pb0 ζ) * (η - ξ) by rw [hζ_eq]; field_simp [(sub_pos.mpr hξη).ne']]
    exact (mul_le_mul_of_nonneg_right (by linarith only [(hbd_pt ζ ((ht₁_pos.trans hξ.1).trans
      hζ.1).le).1]) (sub_pos.mpr hξη).le).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hξ.1, hη.2]) hM_nn)
  have hlower : 2 * ε * (1 - 2 * M) ≤ (M * (t₅ - t₁) + 2 * M) * (t₅ - t₁) := by
    have hdu : 2 * (1 - 2 * M) / (t₅ - t₁) ≤ u0 η - u0 ξ := by
      rw [two_mul, add_div]; rw [neg_div] at huξ_le; linarith only [huξ_le, huη_ge]
    have hεu : 2 * ε * (1 - 2 * M) / (t₅ - t₁) ≤ ε * (u0 η - u0 ξ) :=
      (mul_le_mul_of_nonneg_left hdu hε.le).trans_eq' (by ring)
    have hp_bdξ := hbd_pt ξ (ht₁_pos.trans hξ.1).le; have hp_bdη :=
      hbd_pt η (ht₁_pos.trans (ht₁₃.trans hη.1)).le
    have hupper : ε * (u0 η - u0 ξ) ≤ M * (t₅ - t₁) + 2 * M := by
      have : ε * (u0 η - u0 ξ) = (w0 η - w0 ξ) - ((p0 η - pb0 η) - (p0 ξ - pb0 ξ)) := by
        dsimp [w0]; ring
      linarith only [this, hw_le, hp_bdξ.1, hp_bdξ.2, hp_bdη.1, hp_bdη.2]
    exact (div_le_iff₀ hΔ_pos).mp (hεu.trans hupper)
  have hΔ_lt : t₅ - t₁ < π / B := by
    have hsq' : (t₅ - t₁) * (t₅ + t₁) = 2 * π := by
      rw [mul_comm, ← sq_sub_sq, hsq 5, hsq 1]; push_cast; ring
    have hmul := mul_lt_mul_of_pos_left (by linarith only [hBt₁, ht₁₃, ht₃₅] : B < (t₅ +
      t₁) / 2) hΔ_pos
    rw [show (t₅ - t₁) * ((t₅ + t₁) / 2) = π by linarith only [hsq']] at hmul
    exact (lt_div_iff₀ hB_pos).mpr hmul
  have hΔ_le1 : t₅ - t₁ ≤ 1 := hΔ_lt.le.trans ((div_le_one hB_pos).mpr (le_max_left _ _))
  have hquad : (M * (t₅ - t₁) + 2 * M) * (t₅ - t₁) ≤ 3 * M * (t₅ - t₁) :=
    mul_le_mul_of_nonneg_right (by linarith only [mul_le_of_le_one_right hM_nn hΔ_le1]) hΔ_pos.le
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · simp only [zero_mul] at hlower; linarith only [hlower, hε]
  · have hB_gt : 3 * M * π / (2 * ε * (1 - 2 * M)) < B :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have h3M : 3 * M * (t₅ - t₁) < 2 * ε * (1 - 2 * M) :=
      calc 3 * M * (t₅ - t₁) < 3 * M * (π / B) := by gcongr
        _ = (3 * M * π) / B := by ring
        _ < 2 * ε * (1 - 2 * M) := by
            rw [div_lt_iff₀ hB_pos, mul_comm (2 * ε * (1 - 2 * M))]
            rwa [div_lt_iff₀ (mul_pos (mul_pos zero_lt_two hε) (by linarith only [hM_lt]))] at hB_gt
    linarith only [hlower, hquad, h3M]

/-- Counterexample to uniform-in-time `O(ε)` tracking in `th: main result` (`arxiv.tex`
L512–523): for `c(p, t) = ((1/2) * sin(t^2)) • e₀`, `‖c‖ ≤ 1/2` and `1 - Jp = 1`, yet no `TVD-SP_ε`
solution remains within any distance `M < 1/2` of the unique `TVD-C` solution `p̄`. -/
theorem main_result_uniform_counterexample :
    let e₀ : JointState 1 1 := WithLp.toLp 2 (fun _ ↦ 1)
    let c : JointState 1 1 → ℝ → JointState 1 1 := fun _ t ↦ ((1 / 2 : ℝ) * sin (t ^ 2)) • e₀
    let Jp : JointState 1 1 → ℝ → JointMatrix 1 1 := fun _ _ ↦ 0
    let Jt : JointState 1 1 → ℝ → JointState 1 1 := fun _ t ↦ (t * cos (t ^ 2)) • e₀
    let p_bar : ℝ → JointState 1 1 := fun t ↦ ((1 / 2 : ℝ) * sin (t ^ 2)) • e₀
    (∀ p t, ‖c p t‖ ≤ 1 / 2) ∧
    (∀ x t, HasFDerivAt (fun q : JointState 1 1 × ℝ ↦ c q.1 q.2)
      (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t)) ∧
    (∀ p t, 1 - Jp p t = 1) ∧
    (IsTvdCSolution c Jp Jt 1 0 p_bar ∧
      ∀ p, IsTvdCSolution c Jp Jt 1 0 p → EqOn p p_bar (Ici 0)) ∧
    (∀ ε > (0 : ℝ), ∃ p u, IsTvdSPSolution c Jp Jt 1 ε 0 0 p u ∧
      ∀ p' u', IsTvdSPSolution c Jp Jt 1 ε 0 0 p' u' → EqOn p' p (Ici 0) ∧ EqOn u' u (Ici 0)) ∧
    (∀ ε > (0 : ℝ), ∀ p u, IsTvdSPSolution c Jp Jt 1 ε 0 0 p u →
      ¬ ∃ M < (1 / 2 : ℝ), ∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ M) := by
  intro e₀ c Jp Jt p_bar
  refine ⟨fun p t ↦ ?_, uniform_hasFDerivAt, fun p t ↦ by simp [Jp], ⟨?_,
    fun p hp t ht ↦ ?_⟩, fun ε hε ↦ uniform_sp_existsUnique hε,
    fun ε hε p u hsp ⟨M, hM, hbd⟩ ↦ uniform_mvt_contradiction hε hsp hM hbd⟩
  · change ‖uniform_c p t‖ ≤ 1 / 2; rw [uniform_c, norm_smul, norm_e₀_11, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num)]; nlinarith [Real.abs_sin_le_one (t ^ 2)]
  · rw [isTvdCSolution_iff]
    refine ⟨((continuous_const.mul (Real.continuous_sin.comp (continuous_pow 2))).smul
      continuous_const).continuousOn, by simp [p_bar], fun t ↦ Jt 0 t, fun t _ ↦ ⟨?_, ?_⟩⟩
    · refine ((((Real.hasDerivAt_sin (t ^ 2)).comp t (hasDerivAt_pow 2 t)).const_mul
        (1 / 2 : ℝ)).smul_const e₀).hasDerivWithinAt.congr_deriv ?_
      change (1 / 2 * (cos (t ^ 2) * (↑2 * t ^ (2 - 1)))) • e₀ = (t * cos (t ^ 2)) • e₀
      congr 1; norm_num; ring
    · change (1 - (0 : JointMatrix 1 1)).toEuclideanLin (Jt 0 t) = -1 • (p_bar t - p_bar t) + Jt 0 t
      rw [sub_zero, one_toEuclideanLin_11, sub_self, smul_zero, zero_add]
  · have herr := tvdC_error_eq_exp_smul_of_hasFDerivAt hp uniform_hasFDerivAt ht
    have h0 : (0 : JointState 1 1) - c 0 0 = 0 := by simp [c]
    rw [h0, smul_zero, sub_eq_zero] at herr; simpa [c, p_bar] using herr

/-- Explicit 1D Voronoi realization of the counterexample centroid `uniform_c` from
`main_result_uniform_counterexample`: on `Q = closedBall 0 1 ⊆ ℝ¹` with uniformly positive
density `ϕ q t = (q 0)^2 + 1/15 + (q 0)^3 * sin (t^2)` (`ϕ ≥ 1/15` everywhere on `Q`), the single
agent's Voronoi mass is constant `4/5` and its Voronoi centroid equals
`((1/2) * sin (t^2)) • WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)` for every `p` and `t`. -/
theorem uniform_c_eq_voronoiCentroid :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun q t ↦ (q 0) ^ 2 + (1 / 15 : ℝ) + (q 0) ^ 3 * Real.sin (t ^ 2)
    (∀ q ∈ Q, ∀ t : ℝ, (1 / 15 : ℝ) ≤ ϕ q t) ∧
    (∀ (p : AgentConfig 1 1) (t : ℝ), voronoiMass Q ϕ p t 0 = (4 / 5 : ℝ)) ∧
    (∀ (p : AgentConfig 1 1) (t : ℝ),
      voronoiCentroid Q ϕ p t 0 =
        ((1 / 2 : ℝ) * Real.sin (t ^ 2)) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  intro Q ϕ
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hvec_eq : ∀ v : EuclideanSpace ℝ (Fin 1), v = (v 0) • u₀ := fun v ↦ by
    ext i; rw [Fin.eq_zero i]; simp [u₀]
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have he_apply : ∀ q : EuclideanSpace ℝ (Fin 1), e q = q 0 := fun _ ↦ rfl
  have hQ_preimage : Q = e ⁻¹' Icc (-1 : ℝ) 1 := by
    ext q
    simp only [Q, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, Set.mem_preimage, Set.mem_Icc, he_apply]
    exact abs_le
  have hϕ_ge : ∀ q ∈ Q, ∀ t : ℝ, (1 / 15 : ℝ) ≤ ϕ q t := fun q hq t ↦ by
    rw [hQ_preimage] at hq
    have hq_abs : |q 0| ≤ 1 := abs_le.mpr (by simpa [he_apply] using hq)
    have hprod : |q 0 * Real.sin (t ^ 2)| ≤ 1 := by
      calc |q 0 * Real.sin (t ^ 2)| = |q 0| * |Real.sin (t ^ 2)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hq_abs (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hge : 0 ≤ (q 0) ^ 2 * (1 + q 0 * Real.sin (t ^ 2)) :=
      mul_nonneg (sq_nonneg _) (by linarith [neg_le_of_abs_le hprod])
    dsimp [ϕ]; linarith
  have hreg : ∀ p : AgentConfig 1 1, voronoiRegion Q p 0 = Q := fun p ↦ by
    ext q; simp [Fin.eq_zero]
  have hmass : ∀ (p : AgentConfig 1 1) (t : ℝ), voronoiMass Q ϕ p t 0 = (4 / 5 : ℝ) := by
    intro p t
    change (∫ q in voronoiRegion Q p 0, ϕ q t) = (4 / 5 : ℝ)
    rw [hreg p, hQ_preimage]
    have hcomp : ∫ q in e ⁻¹' Icc (-1 : ℝ) 1, ϕ q t =
        ∫ x in Icc (-1 : ℝ) 1, (x ^ 2 + (1 / 15 : ℝ) + x ^ 3 * Real.sin (t ^ 2)) := by
      simpa [ϕ, he_apply] using
        (he_mp.setIntegral_preimage_emb e.measurableEmbedding
          (fun x : ℝ ↦ x ^ 2 + (1 / 15 : ℝ) + x ^ 3 * Real.sin (t ^ 2)) (Icc (-1 : ℝ) 1))
    rw [hcomp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * y ^ 3 + (1 / 15 : ℝ) * y +
            (1 / 4 : ℝ) * Real.sin (t ^ 2) * y ^ 4)
          (x ^ 2 + (1 / 15 : ℝ) + x ^ 3 * Real.sin (t ^ 2)) x := fun x _ ↦ by
      have hd := (((hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ)).add
        ((hasDerivAt_id' x).const_mul (1 / 15 : ℝ))).add
        ((hasDerivAt_pow 4 x).const_mul ((1 / 4 : ℝ) * Real.sin (t ^ 2)))
      exact hd.congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hcent : ∀ (p : AgentConfig 1 1) (t : ℝ),
      voronoiCentroid Q ϕ p t 0 = ((1 / 2 : ℝ) * Real.sin (t ^ 2)) • u₀ := by
    intro p t
    have h_int : (∫ q in Q, ϕ q t • q) = ((2 / 5 : ℝ) * Real.sin (t ^ 2)) • u₀ := by
      have hfun : (fun q : EuclideanSpace ℝ (Fin 1) ↦ ϕ q t • q) =
          fun q ↦ (ϕ q t * q 0) • u₀ := by
        funext q
        conv_lhs => rhs; rw [hvec_eq q]
        rw [smul_smul]
      rw [hfun, integral_smul_const, hQ_preimage]
      have hcomp : ∫ q in e ⁻¹' Icc (-1 : ℝ) 1, ϕ q t * q 0 =
          ∫ x in Icc (-1 : ℝ) 1, ((x ^ 2 + (1 / 15 : ℝ) + x ^ 3 * Real.sin (t ^ 2)) * x) := by
        simpa [ϕ, he_apply] using
          (he_mp.setIntegral_preimage_emb e.measurableEmbedding
            (fun x : ℝ ↦ (x ^ 2 + (1 / 15 : ℝ) + x ^ 3 * Real.sin (t ^ 2)) * x)
            (Icc (-1 : ℝ) 1))
      rw [hcomp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 4 + (1 / 30 : ℝ) * y ^ 2 +
              (1 / 5 : ℝ) * Real.sin (t ^ 2) * y ^ 5)
            ((x ^ 2 + (1 / 15 : ℝ) + x ^ 3 * Real.sin (t ^ 2)) * x) x := fun x _ ↦ by
        have hd := (((hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 30 : ℝ))).add
          ((hasDerivAt_pow 5 x).const_mul ((1 / 5 : ℝ) * Real.sin (t ^ 2)))
        exact hd.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      congr 1; ring
    change (voronoiMass Q ϕ p t 0)⁻¹ • ∫ q in voronoiRegion Q p 0, ϕ q t • q = _
    rw [hmass p t, hreg p, h_int, smul_smul]
    congr 1; ring
  exact ⟨hϕ_ge, hmass, hcent⟩

end Counterexamples

section Witnesses

/-- Non-vacuity witness verifying all joint hypotheses and conclusions of
`tikhonov_singularPerturbation_existsUnique` and `tikhonov_singularPerturbation` on the
coupled nonlinear time-varying system `f(p, u, t) = -p + (u - h(p, t))`,
`g(p, u, t) = -(2 + sin t) * (u - h(p, t))`, `h(p, t) = (1 / 4) * arctan p + (1 / 4) * sin t`. -/
theorem tikhonov_nonvacuity_witness :
    let h : ℝ → ℝ → ℝ := fun p t ↦ (1 / 4 : ℝ) * arctan p + (1 / 4 : ℝ) * sin t
    let f : ℝ → ℝ → ℝ → ℝ := fun p u t ↦ -p + (u - h p t)
    let g : ℝ → ℝ → ℝ → ℝ := fun p u t ↦ -(2 + sin t) * (u - h p t)
    let c_slow : ℝ := 1; let c_fast : ℝ := 1
    let L_f : ℝ := 2; let L_gu : ℝ := 3
    let L_hp : ℝ := 1 / 4; let B_ht : ℝ := 1 / 4; let L_gp : ℝ := 1
    0 < c_slow ∧ 0 < c_fast ∧ 0 ≤ L_f ∧ 0 ≤ L_gu ∧ 0 ≤ L_hp ∧ 0 ≤ B_ht ∧ 0 ≤ L_gp ∧
    (∀ p t, g p (h p t) t = 0) ∧
    (∀ t ∈ Ici (0 : ℝ), f 0 (h 0 t) t = 0) ∧
    (∀ p u, ContinuousOn (fun t ↦ f p u t) (Ici 0)) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖)) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂,
      ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2)) ∧
    (∀ p u, ContinuousOn (fun t ↦ g p u t) (Ici 0)) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ p u₁ u₂, ‖g p u₁ t - g p u₂ t‖ ≤ L_gu * ‖u₁ - u₂‖) ∧
    (∀ p t, t ∈ Ici (0 : ℝ) → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2)) ∧
    (∀ p₁ p₂ t₁ t₂ y,
      ‖g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂‖ ≤
        L_gp * (‖p₁ - p₂‖ + |t₁ - t₂|) * ‖y‖) ∧
    (∀ p t, ∃ (hp : ℝ →L[ℝ] ℝ) (ht : ℝ),
      HasFDerivAt (fun q : ℝ × ℝ ↦ h q.1 q.2)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (p, t) ∧
      ‖hp‖ ≤ L_hp ∧ ‖ht‖ ≤ B_ht) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_hp * ‖p₁ - p₂‖) ∧
    (∃ ε_star > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ p₀ u₀ : ℝ,
      ∃ p_bar : ℝ → ℝ, ContinuousOn p_bar (Ici t₀) ∧ p_bar t₀ = p₀ ∧
        (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) ∧
      ∃ y_hat : ℝ → ℝ, ContinuousOn y_hat (Ici 0) ∧ y_hat 0 = u₀ - h p₀ t₀ ∧
        (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ t₀) t₀) (Ici 0) η) ∧
      ∃ C_p ≥ (0 : ℝ), ∃ C_y ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
        ∀ ε ∈ Ioo (0 : ℝ) ε_star, ∃ p u : ℝ → ℝ,
          ContinuousOn p (Ici t₀) ∧ ContinuousOn u (Ici t₀) ∧ p t₀ = p₀ ∧ u t₀ = u₀ ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt p (f (p t) (u t) t) (Ici t₀) t) ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici t₀) t) ∧
          (∀ t ≥ t₀, ‖p t - p_bar t‖ ≤ C_p * ε) ∧
          (∀ t ≥ t₀, ‖u t - h (p_bar t) t - y_hat ((t - t₀) / ε)‖ ≤ C_y * ε) ∧
          (∀ t_b > t₀, ∀ t ≥ t_b, ‖u t - h (p_bar t) t‖ ≤
            ((2 * ‖u₀ - h p₀ t₀‖) / (c_fast * (t_b - t₀)) + C_u + L_hp * C_p) * ε)) := by
  intro h f g c_slow c_fast L_f L_gu L_hp B_ht L_gp
  have hh_lip : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_hp * ‖p₁ - p₂‖ :=
    fun t _ p₁ p₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show h p₁ t - h p₂ t = (1 / 4 : ℝ) * (arctan p₁ - arctan p₂) by dsimp [h]; ring,
        abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (arctan_lip p₁ p₂) (by norm_num)
  have hf_lip : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) := fun t ht p₁ p₂ u₁ u₂ ↦ by
    have hh := hh_lip t ht p₁ p₂; rw [Real.norm_eq_abs, Real.norm_eq_abs] at hh ⊢
    rw [show f p₁ u₁ t - f p₂ u₂ t = -(p₁ - p₂) + (u₁ - u₂) + -(h p₁ t - h p₂ t) by dsimp [f]; ring]
    have htri := (abs_add_le (-(p₁ - p₂) + (u₁ - u₂)) (-(h p₁ t - h p₂ t))).trans
      (add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_neg])) ((abs_neg _).le.trans hh))
    dsimp [L_f, L_hp] at htri ⊢; linarith only [htri, abs_nonneg (p₁ - p₂), abs_nonneg (u₁ - u₂)]
  have hslow : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂,
      ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2) :=
    fun t _ p₁ p₂ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      rw [show (p₁ - p₂) * (f p₁ (h p₁ t) t - f p₂ (h p₂ t) t) = -(p₁ - p₂) ^ 2 by
        dsimp [f]; ring, show c_slow = 1 from rfl, one_mul]
  have hg_lip_u : ∀ t ∈ Ici (0 : ℝ), ∀ p u₁ u₂, ‖g p u₁ t - g p u₂ t‖ ≤ L_gu * ‖u₁ - u₂‖ :=
    fun t _ p u₁ u₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show g p u₁ t - g p u₂ t = -(2 + sin t) * (u₁ - u₂) by dsimp [g]; ring, abs_mul, abs_neg,
        abs_of_pos (by linarith only [Real.neg_one_le_sin t])]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.sin_le_one t]) (abs_nonneg _)
  have hfast : ∀ p t, t ∈ Ici (0 : ℝ) → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2) := fun p t _ u₁ u₂ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [show (u₁ - u₂) * (g p u₁ t - g p u₂ t) = -(2 + sin t) * (u₁ - u₂) ^ 2 by
      dsimp [g]; ring, show c_fast = 1 from rfl, one_mul]
    linarith only [mul_le_mul_of_nonneg_right
      (by linarith only [Real.neg_one_le_sin t] : 1 ≤ 2 + sin t) (sq_nonneg (u₁ - u₂))]
  have hg_var : ∀ p₁ p₂ t₁ t₂ y, ‖g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂‖ ≤
      L_gp * (‖p₁ - p₂‖ + |t₁ - t₂|) * ‖y‖ := fun p₁ p₂ t₁ t₂ y ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      show g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂ = (sin t₂ - sin t₁) * y by
        dsimp [g]; ring, abs_mul, one_mul]
    exact mul_le_mul_of_nonneg_right ((Real.abs_sin_sub_sin_le t₂ t₁).trans
      (by rw [abs_sub_comm]; exact le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg y)
  have hh_fderiv : ∀ p t, ∃ (hp : ℝ →L[ℝ] ℝ) (ht : ℝ),
      HasFDerivAt (fun q : ℝ × ℝ ↦ h q.1 q.2)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (p, t) ∧
      ‖hp‖ ≤ L_hp ∧ ‖ht‖ ≤ B_ht := fun p t ↦ by
    refine ⟨((1 / 4 : ℝ) * (1 / (1 + p ^ 2))) • ContinuousLinearMap.id ℝ ℝ,
      (1 / 4 : ℝ) * cos t, ?_, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun dp ↦ ?_, ?_⟩
    · exact (((Real.hasDerivAt_arctan p).comp_hasFDerivAt (p, t)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul (1 / 4 : ℝ) |>.add
        (((Real.hasDerivAt_sin t).comp_hasFDerivAt (p, t)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul (1 / 4 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dp, dt⟩ ↦ by simp; ring)
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) * (1 / (1 + p ^ 2)))]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
        (div_le_one_of_le₀ (by linarith only [sq_nonneg p] : 1 ≤ 1 + p ^ 2) (by positivity)))
        (abs_nonneg _)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
      dsimp [B_ht]; exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)
  have hf_cont : ∀ p u, ContinuousOn (fun t ↦ f p u t) (Ici 0) :=
    fun p u ↦ (by fun_prop : Continuous fun t ↦ f p u t).continuousOn
  have hg_cont : ∀ p u, ContinuousOn (fun t ↦ g p u t) (Ici 0) :=
    fun p u ↦ (by fun_prop : Continuous fun t ↦ g p u t).continuousOn
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun p t ↦ by simp [g], fun t _ ↦ by simp [f], hf_cont, hf_lip, hslow, hg_cont, hg_lip_u,
    hfast, hg_var, hh_fderiv, hh_lip, ?_⟩
  obtain ⟨ε_star, hε_star, hsol_all⟩ :=
    tikhonov_singularPerturbation_existsUnique (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun p t ↦ by simp [g])
      (fun t _ ↦ by simp [f]) hf_cont hf_lip hslow hg_cont hg_lip_u hfast hg_var hh_fderiv
  refine ⟨ε_star, hε_star, fun t₀ ht₀ p₀ u₀ ↦ ?_⟩
  obtain ⟨p_bar, hpbar_c, hpbar0, hpbar_d, _, y_hat, hy_c, hy0, hy_d, _,
    C_p, hC_p, C_y, hC_y, C_u, hC_u, hsol⟩ := hsol_all t₀ ht₀ p₀ u₀
  refine ⟨p_bar, hpbar_c, hpbar0, hpbar_d, y_hat, hy_c, hy0, hy_d,
    C_p, hC_p, C_y, hC_y, C_u, hC_u, fun ε hε ↦ ?_⟩
  obtain ⟨p, u, hp_c, hu_c, hp0, hu0, hp_d, hu_d, _, hbd_p, hbd_u, hbd_tb⟩ := hsol ε hε
  exact ⟨p, u, hp_c, hu_c, hp0, hu0, hp_d, hu_d, hbd_p, hbd_u, hbd_tb⟩

end Witnesses

end Papers.arxiv_2512_02163
