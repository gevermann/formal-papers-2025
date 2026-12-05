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

public import Papers.arxiv_2501_08657.HalfSpacePowBarrier
public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional Fractional Torsion Identity

Formalizes the one-dimensional fractional torsion bump `torsion1DBump` and its exact fractional
Laplacian evaluation `\eqref{eq3}` from Galise–Ishii (`arXiv:2501.08657`):

* `Papers.«arxiv-2501.08657».torsion1DBump`: compactly supported $C^{0,s}$ profile
  $u_{\varepsilon, n}(t) = (\varepsilon^2 - (t - n - \varepsilon)^2)_+^s$.
* `Papers.«arxiv-2501.08657».torsion1D_unit_eq`, `Papers.«arxiv-2501.08657».torsion1D_eq3`:
  exact evaluation $(-\Delta)^s (1 - t^2)_+^s = C_s B(1 - s, s)$ on $(-1, 1)$ via one-sided IBP,
  Möbius change of variables, geometric series, Euler's beta integral, and the negative binomial
  series, rescaled to $(n, n + 2\varepsilon)$.
* `Papers.«arxiv-2501.08657».dirFracOp_torsion1D_coord`: lifting to $\mathbb{R}^N$ along $x_N$.

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### One-dimensional fractional torsion identity (`\eqref{eq3}`) -/

section Torsion1D

/-- The one-dimensional fractional torsion bump
$u_{\varepsilon, n}(t) = (\varepsilon^2 - (t - n - \varepsilon)^2)_+^s$ (`main.tex:1310`). -/
@[expose] def torsion1DBump (s ε n t : ℝ) : ℝ := (max (ε ^ 2 - (t - n - ε) ^ 2) 0) ^ s

theorem torsion1DBump_def (s ε n t : ℝ) :
    torsion1DBump s ε n t = (max (ε ^ 2 - (t - n - ε) ^ 2) 0) ^ s := rfl

theorem torsion1DBump_nonneg (s ε n t : ℝ) : 0 ≤ torsion1DBump s ε n t :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem torsion1DBump_pos_of_mem {s ε n t : ℝ} (ht : t ∈ Ioo n (n + 2 * ε)) :
    0 < torsion1DBump s ε n t := by
  have hsq : 0 < ε ^ 2 - (t - n - ε) ^ 2 := by nlinarith [ht.1, ht.2]
  rw [torsion1DBump_def, max_eq_left hsq.le]; exact Real.rpow_pos_of_pos hsq s

theorem torsion1DBump_eq_zero_of_notMem {s ε n t : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (ht : t ∉ Ioo n (n + 2 * ε)) : torsion1DBump s ε n t = 0 := by
  have hle : ε ^ 2 - (t - n - ε) ^ 2 ≤ 0 := by
    by_contra hpos; push Not at hpos; exact ht ⟨by nlinarith, by nlinarith⟩
  rw [torsion1DBump_def, max_eq_right hle, Real.zero_rpow hs.ne']

theorem torsion1DBump_support {s ε n : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Function.support (torsion1DBump s ε n) = Ioo n (n + 2 * ε) ∧
    tsupport (torsion1DBump s ε n) = Icc n (n + 2 * ε) := by
  have hsupp : Function.support (torsion1DBump s ε n) = Ioo n (n + 2 * ε) := by
    ext t; simp only [Function.mem_support]
    exact ⟨fun h ↦ by by_contra hm; exact h (torsion1DBump_eq_zero_of_notMem hs hε.le hm),
      fun h ↦ (torsion1DBump_pos_of_mem h).ne'⟩
  exact ⟨hsupp, by rw [tsupport, hsupp, closure_Ioo (by linarith : n ≠ n + 2 * ε)]⟩

theorem torsion1DBump_le {s ε n t : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    torsion1DBump s ε n t ≤ ε ^ (2 * s) := by
  rw [torsion1DBump_def, show ε ^ (2 * s) = (ε ^ 2) ^ s by
    rw [← Real.rpow_two ε, ← Real.rpow_mul hε, mul_comm]]
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le (by nlinarith [sq_nonneg (t - n - ε)]) (sq_nonneg ε)) hs

theorem torsion1DBump_eq_rescale {s ε n t : ℝ} (hε : 0 < ε) :
    torsion1DBump s ε n t = ε ^ (2 * s) * torsion1DBump s 1 (-1) ((t - n - ε) / ε) := by
  rw [torsion1DBump_def, torsion1DBump_def, sub_neg_eq_add, add_sub_cancel_right, one_pow]
  have hmax : max (ε ^ 2 - (t - n - ε) ^ 2) 0 = ε ^ 2 * max (1 - ((t - n - ε) / ε) ^ 2) 0 := by
    rw [show ε ^ 2 - (t - n - ε) ^ 2 = ε ^ 2 * (1 - ((t - n - ε) / ε) ^ 2) by
      field_simp [hε.ne']]
    simpa [mul_zero] using (mul_max_of_nonneg _ 0 (sq_nonneg ε)).symm
  rw [hmax, Real.mul_rpow (sq_nonneg ε) (le_max_right _ _), ← Real.rpow_two ε,
    ← Real.rpow_mul hε.le]

theorem continuous_torsion1DBump {s : ℝ} (hs : 0 < s) (ε n : ℝ) :
    Continuous (torsion1DBump s ε n) :=
  ((continuous_const.sub (((continuous_id.sub continuous_const).sub
    continuous_const).pow 2)).max continuous_const).rpow_const fun _ ↦ Or.inr hs.le

theorem torsion1DBump_holder {s ε n : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hε : 0 ≤ ε)
    (t₁ t₂ : ℝ) :
    |torsion1DBump s ε n t₁ - torsion1DBump s ε n t₂| ≤ (2 * ε) ^ s * |t₁ - t₂| ^ s := by
  rcases hs₀.eq_or_lt with rfl | hs_pos
  · simp [torsion1DBump_def]
  let c : ℝ → ℝ := fun t ↦ max n (min t (n + 2 * ε))
  have hc_mem : ∀ t, c t ∈ Icc n (n + 2 * ε) := fun t ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hc_eq : ∀ t, torsion1DBump s ε n (c t) = torsion1DBump s ε n t := fun t ↦ by
    rcases lt_or_ge t n with hlt | hge
    · rw [show c t = n from max_eq_left ((min_le_left _ _).trans hlt.le),
        torsion1DBump_eq_zero_of_notMem hs_pos hε (fun h ↦ lt_irrefl n h.1),
        torsion1DBump_eq_zero_of_notMem hs_pos hε (fun h ↦ not_lt.mpr hlt.le h.1)]
    · rcases le_or_gt t (n + 2 * ε) with hle | hgt
      · dsimp only [c]; rw [min_eq_left hle, max_eq_right hge]
      · rw [show c t = n + 2 * ε by
          dsimp only [c]; rw [min_eq_right hgt.le, max_eq_right (by linarith)],
          torsion1DBump_eq_zero_of_notMem hs_pos hε (fun h ↦ lt_irrefl _ h.2),
          torsion1DBump_eq_zero_of_notMem hs_pos hε (fun h ↦ not_lt.mpr hgt.le h.2)]
  have hc_lip : |c t₁ - c t₂| ≤ |t₁ - t₂| := by
    dsimp only [c]; rw [max_comm n, max_comm n]
    exact (abs_max_sub_max_le_abs _ _ n).trans ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le le_rfl (by rw [sub_self, abs_zero]; exact abs_nonneg _)))
  let q : ℝ → ℝ := fun t ↦ ε ^ 2 - (t - n - ε) ^ 2
  have hq_nn : ∀ t ∈ Icc n (n + 2 * ε), 0 ≤ q t := fun t ht ↦ by
    dsimp only [q]; nlinarith [ht.1, ht.2]
  have hq_lip : |q (c t₁) - q (c t₂)| ≤ 2 * ε * |c t₁ - c t₂| := by
    rw [show q (c t₁) - q (c t₂) = -((c t₁ - n - ε) + (c t₂ - n - ε)) * (c t₁ - c t₂) by
      dsimp only [q]; ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hc_mem t₁).1, (hc_mem t₂).1],
      by linarith [(hc_mem t₁).2, (hc_mem t₂).2]⟩) (abs_nonneg _)
  have hrpow_diff : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |a ^ s - b ^ s| ≤ |a - b| ^ s := by
    have hle : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → |a ^ s - b ^ s| ≤ |a - b| ^ s := fun {a b} hb hab ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hs_pos.le)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hs_pos.le hs₁
      rw [sub_add_cancel] at hadd; linarith
    intro a b ha hb
    rcases le_total b a with hab | hba
    · exact hle hb hab
    · rw [abs_sub_comm, abs_sub_comm a b]; exact hle ha hba
  rw [← hc_eq t₁, ← hc_eq t₂, torsion1DBump_def, torsion1DBump_def,
    max_eq_left (hq_nn _ (hc_mem t₁)), max_eq_left (hq_nn _ (hc_mem t₂))]
  exact (hrpow_diff (hq_nn _ (hc_mem t₁)) (hq_nn _ (hc_mem t₂))).trans
    ((Real.rpow_le_rpow (abs_nonneg _) (hq_lip.trans (mul_le_mul_of_nonneg_left hc_lip
      (by positivity))) hs_pos.le).trans_eq (Real.mul_rpow (by positivity) (abs_nonneg _)))

theorem holderWith_torsion1DBump {s ε : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hε : 0 ≤ ε) (n : ℝ) :
    HolderWith (Real.toNNReal ((2 * ε) ^ s)) (Real.toNNReal s) (torsion1DBump s ε n) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hs₀,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs₀]
  change ENNReal.ofReal |torsion1DBump s ε n t₁ - torsion1DBump s ε n t₂| ≤
    ENNReal.ofReal ((2 * ε) ^ s) * ENNReal.ofReal (|t₁ - t₂| ^ s)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) s)]
  exact ENNReal.ofReal_le_ofReal (torsion1DBump_holder hs₀ hs₁ hε t₁ t₂)

theorem contDiffAt_torsion1DBump (s ε n : ℝ) {t : ℝ} (ht : t ∈ Ioo n (n + 2 * ε)) :
    ContDiffAt ℝ 2 (torsion1DBump s ε n) t := by
  have hpoly : ContDiffAt ℝ 2 (fun y : ℝ ↦ ε ^ 2 - (y - n - ε) ^ 2) t :=
    contDiffAt_const.sub (((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).pow 2)
  refine (hpoly.rpow_const_of_ne (p := s) (by nlinarith [ht.1, ht.2])).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  rw [torsion1DBump_def, max_eq_left (by nlinarith [hy.1, hy.2])]

theorem memGrowthSpace_torsion1DBump {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (_hs₁ : s < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℝ) :
    MemGrowthSpaceOn s univ
      (fun x : EuclideanSpace ℝ (Fin N) ↦ torsion1DBump s ε n (lastCoord x)) :=
  MemGrowthSpaceOn.of_bounded hs₀ univ
    ((continuous_torsion1DBump hs₀ ε n).comp (continuous_lastCoord N)).measurable
    (M := ε ^ (2 * s) + 1) fun x ↦ by
      rw [abs_of_nonneg (torsion1DBump_nonneg s ε n _)]
      linarith [torsion1DBump_le hs₀.le hε (n := n) (t := lastCoord x)]

theorem contDiffAt_torsion1DBump_coord {N : ℕ} (s ε n : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : lastCoord x ∈ Ioo n (n + 2 * ε)) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ torsion1DBump s ε n (lastCoord y)) x := by
  have hclm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord y) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord y) = lastCoordCLM N from
      funext fun y ↦ (lastCoordCLM_apply y).symm]
    exact (lastCoordCLM N).contDiff.contDiffAt
  exact (contDiffAt_torsion1DBump s ε n hx).comp x hclm

theorem integrableOn_torsion1D_unit {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn
      (fun τ : ℝ ↦ ((max (1 - (t + τ) ^ 2) 0) ^ s + (max (1 - (t - τ) ^ 2) 0) ^ s -
        2 * (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s)) (Ioi 0) := by
  let x : EuclideanSpace ℝ (Fin 1) := t • eLast 1
  have hlc : lastCoord x = t := by
    dsimp only [x]; rw [lastCoord_smul, lastCoord_eLast one_pos, mul_one]
  obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt
    (contDiffAt_torsion1DBump_coord s 1 (-1) (x := x)
      (by rw [hlc]; exact ⟨ht.1, by linarith [ht.2]⟩))
  refine (integrableOn_secondDiffIntegrand hs₀ hs₁
    (memGrowthSpace_torsion1DBump (N := 1) hs₀ hs₁ zero_le_one (-1)) (mem_univ x) hq
    (norm_eLast one_pos)).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  rw [secondDiffIntegrand_def, torsion1DBump_def, torsion1DBump_def, torsion1DBump_def,
    lastCoord_add, lastCoord_sub, hlc, lastCoord_smul, lastCoord_eLast one_pos]
  simp only [mul_one, sub_neg_eq_add, add_sub_cancel_right, one_pow,
    max_eq_left (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)]

private lemma image_sq_Ioo_zero_one : (fun u : ℝ ↦ u ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext v; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1, hu.2]⟩,
    fun hv ↦ ⟨Real.sqrt v, ⟨Real.sqrt_pos.2 hv.1, by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hv.2⟩, Real.sq_sqrt hv.1.le⟩⟩

private lemma integrableOn_rpow_one_sub_sq_mul {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (1 - 2 * s) * (1 - u ^ 2) ^ (s - 1)) (Ioo 0 1) := by
  have hi : IntegrableOn (fun v : ℝ ↦ v ^ (1 - s - 1) * (1 - v) ^ (s - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨sub_pos.mpr hs₁, hs₀⟩
  rw [← image_sq_Ioo_zero_one, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun u _ ↦
      (show HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) ((fun x : ℝ ↦ 2 * x) u) (Ioo 0 1) u from
        ((hasDerivAt_pow 2 u).congr_deriv (by simp)).hasDerivWithinAt))
    (fun u₁ hu₁ u₂ hu₂ h ↦ by nlinarith [hu₁.1, hu₂.1])] at hi
  exact IntegrableOn.congr_fun (hi.const_mul (1 / 2)) (fun u hu ↦ by
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by linarith [hu.1] : 0 < 2 * u), show 1 - s - 1 = -s by ring,
      show (1 / 2 : ℝ) * (2 * u * ((u ^ 2) ^ (-s) * (1 - u ^ 2) ^ (s - 1))) =
        (u * (u ^ 2) ^ (-s)) * (1 - u ^ 2) ^ (s - 1) by ring, rpow_one_sub_sq_mul hu.1])
    measurableSet_Ioo

private lemma integrableOn_torsion1D_right {s t ε : ℝ} (hs₀ : 0 < s)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε) (hε_mt : ε < 1 - t) :
    IntegrableOn
      (fun τ : ℝ ↦ ((max (1 - (t + τ) ^ 2) 0) ^ s - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s))
      (Ioi ε) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
  have h1 : IntegrableOn
      (fun τ : ℝ ↦ ((max (1 - (t + τ) ^ 2) 0) ^ s - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s))
      (Icc ε (1 - t)) :=
    ContinuousOn.integrableOn_Icc (ContinuousOn.div
      (((((continuous_const.sub ((continuous_const.add continuous_id).pow 2)).max
        continuous_const).rpow_const fun _ ↦ Or.inr hs₀.le).sub continuous_const).continuousOn)
      (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (lt_of_lt_of_le hε hτ.1).ne')
      fun τ hτ ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le hε hτ.1) _).ne')
  have h2m : IntegrableOn (fun τ : ℝ ↦ -((1 - t ^ 2) ^ s) * τ ^ (-(1 + 2 * s))) (Ioi (1 - t)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) h1mt).const_mul _
  have h2 : IntegrableOn
      (fun τ : ℝ ↦ ((max (1 - (t + τ) ^ 2) 0) ^ s - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s))
      (Ioi (1 - t)) :=
    h2m.congr_fun (fun τ (hτ : 1 - t < τ) ↦ by
      dsimp only; rw [max_eq_right (by nlinarith [ht.1] : 1 - (t + τ) ^ 2 ≤ 0),
        Real.zero_rpow hs₀.ne', zero_sub, Real.rpow_neg (by linarith : 0 ≤ τ), div_eq_mul_inv])
      measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hε_mt.le]; exact (h1.mono_set Ioc_subset_Icc_self).union h2

/-- Evaluates $\int_0^1 u^{1-2s}(1-u^2)^{s-1}(1-t^2 u^2)^{-1} du = \frac12 (1-t^2)^{s-1}
B(1-s, s)$ via $v = u^2$, geometric series, Euler's beta integral, and the negative binomial
series. -/
private lemma integral_beta_series {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∫ u in Ioo (0 : ℝ) 1,
      u ^ (1 - 2 * s) * (1 - u ^ 2) ^ (s - 1) / (1 - t ^ 2 * u ^ 2) =
      (1 - t ^ 2) ^ (s - 1) * ProbabilityTheory.beta (1 - s) s / 2 := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁; have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1t2 : 0 < 1 - t ^ 2 := sub_pos.mpr ht2_lt
  let K : ℝ → ℝ := fun v ↦ v ^ (-s) * (1 - v) ^ (s - 1) / (1 - t ^ 2 * v)
  have hsub : ∫ u in Ioo (0 : ℝ) 1,
        u ^ (1 - 2 * s) * (1 - u ^ 2) ^ (s - 1) / (1 - t ^ 2 * u ^ 2) =
      (1 / 2) * ∫ v in Ioo (0 : ℝ) 1, K v := by
    calc ∫ u in Ioo (0 : ℝ) 1,
          u ^ (1 - 2 * s) * (1 - u ^ 2) ^ (s - 1) / (1 - t ^ 2 * u ^ 2)
        = ∫ u in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (|2 * u| • K (u ^ 2)) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            dsimp only [K]
            rw [smul_eq_mul, abs_of_pos (by linarith [hu.1] : 0 < 2 * u),
              show (1 / 2 : ℝ) * (2 * u * ((u ^ 2) ^ (-s) * (1 - u ^ 2) ^ (s - 1) /
                (1 - t ^ 2 * u ^ 2))) =
                (u * (u ^ 2) ^ (-s)) * (1 - u ^ 2) ^ (s - 1) / (1 - t ^ 2 * u ^ 2) by ring,
              rpow_one_sub_sq_mul hu.1]
      _ = (1 / 2 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, |2 * u| • K (u ^ 2) := integral_const_mul _ _
      _ = (1 / 2 : ℝ) * ∫ v in Ioo (0 : ℝ) 1, K v := by
            rw [integral_image_eq_of_eqOn measurableSet_Ioo image_sq_Ioo_zero_one
              (fun u _ ↦ (((hasDerivAt_id' u).pow 2).congr_deriv (by ring)).hasDerivWithinAt)
              (fun u₁ hu₁ u₂ hu₂ _ ↦ by nlinarith [hu₁.1, hu₂.1]) (fun _ _ ↦ rfl)]
  have hK_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ K v := fun v hv ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (by linarith [hv.2]) _))
      (by nlinarith [hv.1, hv.2, ht2_nn, ht2_lt])
  have hK_int : IntegrableOn K (Ioo 0 1) := by
    refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨h1s, hs₀⟩).const_mul
      ((1 - t ^ 2)⁻¹)).mono'
      (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).div
        (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_)
    rw [Real.norm_of_nonneg (hK_nn v hv)]; dsimp only [K]
    rw [show (1 - s) - 1 = -s by ring, div_eq_mul_inv, mul_comm _ (1 - t ^ 2 * v)⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1t2 (by nlinarith [hv.1, hv.2, ht2_nn]))
      (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (by linarith [hv.2]) _))
  let term : ℕ → ℝ → ℝ≥0∞ := fun m v ↦
    ENNReal.ofReal ((t ^ 2) ^ m * (v ^ ((1 - s + m) - 1) * (1 - v) ^ (s - 1)))
  have hK_tsum : ∀ v ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (K v) = ∑' m : ℕ, term m v := fun v hv ↦ by
    have hmul := (hasSum_geometric_of_lt_one (mul_nonneg ht2_nn hv.1.le)
      (by nlinarith [hv.1, hv.2, ht2_nn, ht2_lt])).mul_left (v ^ (-s) * (1 - v) ^ (s - 1))
    rw [show (fun m : ℕ ↦ v ^ (-s) * (1 - v) ^ (s - 1) * (t ^ 2 * v) ^ m) =
        fun m : ℕ ↦ (t ^ 2) ^ m * (v ^ ((1 - s + m) - 1) * (1 - v) ^ (s - 1)) from
        funext fun m ↦ by
          rw [mul_pow, ← Real.rpow_natCast v m, show v ^ ((1 - s + m) - 1) =
            v ^ (-s) * v ^ (m : ℝ) by rw [← Real.rpow_add hv.1]; congr 1; ring]; ring] at hmul
    rw [show K v = v ^ (-s) * (1 - v) ^ (s - 1) * (1 - t ^ 2 * v)⁻¹ by dsimp [K]; ring,
      ← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (pow_nonneg ht2_nn m)
        (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (by linarith [hv.2]) _)))
        hmul.summable]
  have hlint : ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (K v) =
      ENNReal.ofReal ((1 - t ^ 2) ^ (s - 1) * (Real.Gamma (1 - s) * Real.Gamma s)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hK_tsum,
      lintegral_tsum (f := term) fun m ↦ (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_id.pow_const _).mul
          ((measurable_const.sub measurable_id).pow_const _)))).aemeasurable]
    have hterm_int : ∀ m : ℕ, ∫⁻ v in Ioo (0 : ℝ) 1, term m v =
        ENNReal.ofReal ((Real.Gamma (1 - s) * Real.Gamma s) *
          ((Real.Gamma ((1 - s) + m) / (Real.Gamma (1 - s) * (m.factorial : ℝ))) *
            (t ^ 2) ^ m)) := fun m ↦ by
      dsimp only [term]
      have hfm : Measurable (fun v : ℝ ↦
          ENNReal.ofReal (v ^ ((1 - s + (m : ℝ)) - 1) * (1 - v) ^ (s - 1))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
      rw [show (fun v : ℝ ↦ ENNReal.ofReal
            ((t ^ 2) ^ m * (v ^ ((1 - s + m) - 1) * (1 - v) ^ (s - 1)))) =
          fun v ↦ ENNReal.ofReal ((t ^ 2) ^ m) *
            ENNReal.ofReal (v ^ ((1 - s + m) - 1) * (1 - v) ^ (s - 1)) from
          funext fun _ ↦ ENNReal.ofReal_mul (pow_nonneg ht2_nn m),
        lintegral_const_mul _ hfm, Real.lintegral_beta_eq_gamma_div (by positivity) hs₀,
        ← ENNReal.ofReal_mul (pow_nonneg ht2_nn m)]
      congr 1
      rw [show Real.Gamma ((1 - s + (m : ℝ)) + s) = (m.factorial : ℝ) by
        rw [show (1 - s + (m : ℝ)) + s = (m : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]]
      field_simp [(Real.Gamma_pos_of_pos h1s).ne', Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    simp_rw [hterm_int]
    have hnb :=
      (Real.hasSum_negBinom h1s ht2_nn ht2_lt).mul_left (Real.Gamma (1 - s) * Real.Gamma s)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦
      mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos h1s).le (Real.Gamma_pos_of_pos hs₀).le)
        (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
          (mul_nonneg (Real.Gamma_pos_of_pos h1s).le (Nat.cast_nonneg _)))
          (pow_nonneg ht2_nn m))) hnb.summable, hnb.tsum_eq,
      show -(1 - s) = s - 1 by ring, mul_comm]
  have hK_val : ∫ v in Ioo (0 : ℝ) 1, K v =
      (1 - t ^ 2) ^ (s - 1) * (Real.Gamma (1 - s) * Real.Gamma s) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hK_int
      (ae_restrict_of_forall_mem measurableSet_Ioo hK_nn)
    rw [hlint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo hK_nn))
      (mul_nonneg (Real.rpow_nonneg h1t2.le _)
        (mul_nonneg (Real.Gamma_pos_of_pos h1s).le (Real.Gamma_pos_of_pos hs₀).le))).1 h1
  have hbeta_eq : Real.Gamma (1 - s) * Real.Gamma s = ProbabilityTheory.beta (1 - s) s := by
    have hb1 := TauCeti.integral_rpow_mul_one_sub_rpow h1s hs₀
    rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div h1s hs₀, show (1 - s) + s = 1 by ring, Real.Gamma_one,
      div_one] at hb1
  rw [hsub, hK_val, hbeta_eq]; ring

/-- One-sided IBP + Möbius reduction for $\int_\varepsilon^\infty
(w(t+\tau) - w(t))/\tau^{1+2s} d\tau$. -/
private lemma torsion1D_right_ibp_mobius {s t ε : ℝ} (hs₀ : 0 < s) (_hs₁ : s < 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε) (hε_mt : ε < 1 - t) :
    ∫ τ in Ioi ε, ((max (1 - (t + τ) ^ 2) 0) ^ s - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s) =
      ((max (1 - (t + ε) ^ 2) 0) ^ s - (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)) -
      ∫ u in Ioo (ε / (1 - t ^ 2 - t * ε)) 1,
        (1 - t ^ 2) ^ (-s) *
          ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u))) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hdR : 0 < 1 - t ^ 2 - t * ε := by
    have : 1 - t ^ 2 - t * ε = (1 + t) * (1 - t - ε) + ε := by ring
    nlinarith [ht.1]
  have hδR_pos : 0 < ε / (1 - t ^ 2 - t * ε) := div_pos hε hdR
  let w : ℝ → ℝ := fun y ↦ (max (1 - y ^ 2) 0) ^ s
  let fR : ℝ → ℝ := fun τ ↦ (w (t + τ) - w t) / τ ^ (1 + 2 * s)
  let gR : ℝ → ℝ := fun y ↦ y * (1 - y ^ 2) ^ (s - 1) / (y - t) ^ (2 * s)
  have hwt : w t = (1 - t ^ 2) ^ s := by dsimp only [w]; rw [max_eq_left h1t2.le]
  have hfR_int : IntegrableOn fR (Ioi ε) := by
    simpa only [fR, w, hwt] using integrableOn_torsion1D_right hs₀ ht hε hε_mt
  have hR_tail : ∫ τ in Ioi (1 - t), fR τ = -w t / (2 * s * (1 - t) ^ (2 * s)) := by
    have heq : EqOn fR (fun τ : ℝ ↦ (-w t) * τ ^ (-(1 + 2 * s))) (Ioi (1 - t)) :=
      fun τ (hτ : 1 - t < τ) ↦ by
        dsimp only [fR, w]
        rw [max_eq_right (by nlinarith [ht.1] : 1 - (t + τ) ^ 2 ≤ 0), Real.zero_rpow hs₀.ne',
          zero_sub, Real.rpow_neg (by linarith : 0 ≤ τ), div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
    have h1 := integral_Ioi_rpow_neg_sub_one h1mt (show 0 < 2 * s by linarith)
    rw [show -1 - 2 * s = -(1 + 2 * s) by ring] at h1; rw [h1, Real.rpow_neg h1mt.le]; ring
  have hgR_int : IntegrableOn gR (Ioo (t + ε) 1) := by
    refine (((TauCeti.integrableOn_Ioo_one_sub_sq_rpow hs₀).mono_set
      (Ioo_subset_Ioo (by linarith [ht.1] : -1 ≤ t + ε) le_rfl)).const_mul
      (ε ^ (-(2 * s)))).mono'
      (((measurable_id.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))).div
        ((measurable_id.sub measurable_const).pow_const _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
    have hy_sub : ε < y - t := by linarith [hy.1]
    have hrp_nn : 0 ≤ (1 - y ^ 2) ^ (s - 1) :=
      Real.rpow_nonneg (by nlinarith [hy.1, hy.2, ht.1]) _
    rw [Real.norm_eq_abs]; dsimp only [gR]
    rw [abs_div, abs_mul, abs_of_nonneg hrp_nn,
      abs_of_pos (Real.rpow_pos_of_pos (hε.trans hy_sub) _), div_eq_mul_inv,
      ← Real.rpow_neg (hε.trans hy_sub).le, mul_comm _ ((y - t) ^ (-(2 * s)))]
    have hy_abs : |y| * (1 - y ^ 2) ^ (s - 1) ≤ (1 - y ^ 2) ^ (s - 1) := by
      simpa using mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hy.1, ht.1], hy.2.le⟩ : |y| ≤ 1) hrp_nn
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε hy_sub.le (show -(2 * s) ≤ 0 by linarith))
      hy_abs (mul_nonneg (abs_nonneg _) hrp_nn) (Real.rpow_nonneg hε.le _)
  have him_sh : (fun τ : ℝ ↦ t + τ) '' Ioo ε (1 - t) = Ioo (t + ε) 1 := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨τ, hτ, he⟩ ↦ he ▸ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      fun hy ↦ ⟨y - t, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩
  have hd_sh : ∀ τ ∈ Ioo ε (1 - t), HasDerivWithinAt (fun x : ℝ ↦ t + x) 1 (Ioo ε (1 - t)) τ :=
    fun τ _ ↦ ((hasDerivAt_id' τ).const_add t).hasDerivWithinAt
  have hinj_sh : InjOn (fun x : ℝ ↦ t + x) (Ioo ε (1 - t)) := fun _ _ _ _ h ↦ by linarith
  have hgR_shift : IntegrableOn (fun τ : ℝ ↦ gR (t + τ)) (Ioo ε (1 - t)) := by
    have hi := hgR_int
    rw [← him_sh, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd_sh
      hinj_sh] at hi
    exact hi.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  have hgR_eq : ∫ τ in Ioo ε (1 - t), gR (t + τ) = ∫ y in Ioo (t + ε) 1, gR y :=
    integral_image_eq_of_eqOn measurableSet_Ioo him_sh hd_sh hinj_sh (fun _ _ ↦ by simp)
  have hR_IBP : (∫ τ in Ioo ε (1 - t), fR τ) + ∫ y in Ioo (t + ε) 1, gR y =
      w t / (2 * s * (1 - t) ^ (2 * s)) + (w (t + ε) - w t) / (2 * s * ε ^ (2 * s)) := by
    let FR : ℝ → ℝ := fun τ ↦ -((1 - (t + τ) ^ 2) ^ s - w t) / (2 * s * τ ^ (2 * s))
    have hFR_d : ∀ τ ∈ Ioo ε (1 - t), HasDerivAt FR (fR τ + gR (t + τ)) τ := fun τ hτ ↦ by
      have h1y : 0 < 1 - (t + τ) ^ 2 := by nlinarith [hτ.1, hτ.2, ht.1]
      have hτ0 : 0 < τ := hε.trans hτ.1
      have dy : HasDerivAt (fun x : ℝ ↦ 1 - (t + x) ^ 2) (-2 * (t + τ)) τ :=
        ((hasDerivAt_const τ 1).sub (((hasDerivAt_id' τ).const_add t).pow 2)).congr_deriv
          (by ring)
      have dpow : HasDerivAt (fun x : ℝ ↦ (1 - (t + x) ^ 2) ^ s)
          (-2 * s * (t + τ) * (1 - (t + τ) ^ 2) ^ (s - 1)) τ :=
        (dy.rpow_const (Or.inl h1y.ne')).congr_deriv (by ring)
      have dw : HasDerivAt (fun x : ℝ ↦ -((1 - (t + x) ^ 2) ^ s - w t))
          (2 * s * (t + τ) * (1 - (t + τ) ^ 2) ^ (s - 1)) τ :=
        (dpow.sub_const (w t)).neg.congr_deriv (by ring)
      refine (hasDerivAt_div_rpow hs₀.ne' hτ0 dw).congr_deriv ?_
      dsimp only [fR, gR, w]; rw [max_eq_left h1y.le, add_sub_cancel_left,
        show τ ^ (1 + 2 * s) = τ * τ ^ (2 * s) by rw [Real.rpow_add hτ0, Real.rpow_one]]
      field_simp [hs₀.ne', hτ0.ne', (Real.rpow_pos_of_pos hτ0 (2 * s)).ne']; ring
    have h1te : 0 < 1 - (t + ε) ^ 2 := by nlinarith [ht.1, hε, hε_mt]
    have hid := integral_Ioo_eq_sub (L₀ := -(w (t + ε) - w t) / (2 * s * ε ^ (2 * s)))
      (L₁ := w t / (2 * s * (1 - t) ^ (2 * s))) hε_mt hFR_d
      ((hfR_int.mono_set Ioo_subset_Ioi_self).add hgR_shift)
      (by
        rw [show -(w (t + ε) - w t) / (2 * s * ε ^ (2 * s)) = FR ε by
          dsimp only [FR, w]; rw [max_eq_left h1te.le]]
        exact (((((continuousAt_const.sub ((continuousAt_const.add continuousAt_id).pow 2)
          ).rpow_const (Or.inl h1te.ne')).sub continuousAt_const).neg).div
          (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hε.ne')))
          ((mul_pos (by linarith) (Real.rpow_pos_of_pos hε _)).ne')).continuousWithinAt.tendsto)
      (by
        rw [show w t / (2 * s * (1 - t) ^ (2 * s)) = FR (1 - t) by
          dsimp only [FR]; rw [add_sub_cancel, one_pow, sub_self, Real.zero_rpow hs₀.ne']; ring]
        exact (((((continuousAt_const.sub ((continuousAt_const.add continuousAt_id).pow 2)
          ).rpow_const (Or.inr hs₀.le)).sub continuousAt_const).neg).div
          (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl h1mt.ne')))
          ((mul_pos (by linarith)
            (Real.rpow_pos_of_pos h1mt _)).ne')).continuousWithinAt.tendsto)
    rw [integral_add (hfR_int.mono_set Ioo_subset_Ioi_self) hgR_shift, hgR_eq] at hid
    rw [hid]; ring
  let mobR : ℝ → ℝ := fun u ↦ (t + u) / (1 + t * u)
  have hmobR_eq : ∫ y in Ioo (t + ε) 1, gR y =
      ∫ u in Ioo (ε / (1 - t ^ 2 - t * ε)) 1,
        (1 - t ^ 2) ^ (-s) * ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u))) := by
    refine (integral_image_eq_of_eqOn measurableSet_Ioo (φ := mobR) (φ' := fun u ↦
      (1 - t ^ 2) / (1 + t * u) ^ 2) ?_ ?_ ?_ fun u hu ↦ ?_).symm
    · ext y; simp only [mem_image, mem_Ioo, mobR]
      refine ⟨fun ⟨u, hu, he⟩ ↦ he ▸ ?_, fun hy ↦ ?_⟩
      · have h1tu : 0 < 1 + t * u := by nlinarith [ht.1, ht.2, hδR_pos.trans hu.1, hu.2]
        refine ⟨(lt_div_iff₀ h1tu).2 ?_, (div_lt_one h1tu).2 (by nlinarith [ht.2, hu.2])⟩
        have hmul := (div_lt_iff₀ hdR).mp hu.1; nlinarith
      · have h1ty : 0 < 1 - t * y := by nlinarith [ht.1, ht.2, hy.1, hy.2, hε]
        refine ⟨(y - t) / (1 - t * y), ⟨?_, (div_lt_one h1ty).2 (by nlinarith [hy.2, ht.1])⟩, ?_⟩
        · rw [div_lt_div_iff₀ hdR h1ty]; nlinarith [hy.1]
        · rw [show t + (y - t) / (1 - t * y) = y * (1 - t ^ 2) / (1 - t * y) by
                field_simp [h1ty.ne']; ring,
              show 1 + t * ((y - t) / (1 - t * y)) = (1 - t ^ 2) / (1 - t * y) by
                field_simp [h1ty.ne']; ring,
              div_div_div_cancel_right₀ h1ty.ne', mul_div_cancel_right₀ y h1t2.ne']
    · intro u hu
      have h1tu : 1 + t * u ≠ 0 := by nlinarith [ht.1, ht.2, hδR_pos.trans hu.1, hu.2]
      refine ((((hasDerivAt_id' u).const_add t).div
        (((hasDerivAt_id' u).const_mul t).const_add 1) h1tu).congr_deriv ?_).hasDerivWithinAt
      field_simp [h1tu]; ring
    · intro u₁ hu₁ u₂ hu₂ heq
      have d1 : 0 < 1 + t * u₁ := by nlinarith [ht.1, ht.2, hδR_pos.trans hu₁.1, hu₁.2]
      have d2 : 0 < 1 + t * u₂ := by nlinarith [ht.1, ht.2, hδR_pos.trans hu₂.1, hu₂.2]
      dsimp only [mobR] at heq; rw [div_eq_div_iff d1.ne' d2.ne'] at heq; nlinarith [h1t2]
    · have hu0 : 0 < u := hδR_pos.trans hu.1
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu0, hu.2]
      have h1tu : 0 < 1 + t * u := by nlinarith [ht.1, ht.2, hu0, hu.2]
      rw [smul_eq_mul, abs_of_pos (div_pos h1t2 (sq_pos_of_pos h1tu))]
      dsimp only [gR, mobR]
      rw [show 1 - ((t + u) / (1 + t * u)) ^ 2 = (1 - t ^ 2) * (1 - u ^ 2) / (1 + t * u) ^ 2 by
            field_simp [h1tu.ne']; ring,
          show (t + u) / (1 + t * u) - t = (1 - t ^ 2) * u / (1 + t * u) by
            field_simp [h1tu.ne']; ring,
          Real.div_rpow (mul_nonneg h1t2.le h1u2.le) (sq_nonneg _), Real.mul_rpow h1t2.le h1u2.le,
          Real.div_rpow (mul_nonneg h1t2.le hu0.le) h1tu.le, Real.mul_rpow h1t2.le hu0.le,
          ← Real.rpow_two (1 + t * u), ← Real.rpow_mul h1tu.le]
      have hexp1 : (1 - t ^ 2) * (1 - t ^ 2) ^ (s - 1) / (1 - t ^ 2) ^ (2 * s) =
          (1 - t ^ 2) ^ (-s) := by
        nth_rw 1 [← Real.rpow_one (1 - t ^ 2)]
        rw [← Real.rpow_add h1t2, ← Real.rpow_sub h1t2]; congr 1; ring
      have hexp2 : (1 + t * u) ^ (2 * s) /
          ((1 + t * u) ^ (2 : ℝ) * (1 + t * u) ^ (2 * (s - 1))) = 1 := by
        rw [← Real.rpow_add h1tu, show (2 : ℝ) + 2 * (s - 1) = 2 * s by ring,
          div_self (Real.rpow_pos_of_pos h1tu _).ne']
      rw [← hexp1, show (1 - t ^ 2) / (1 + t * u) ^ (2 : ℝ) * ((t + u) / (1 + t * u) *
            ((1 - t ^ 2) ^ (s - 1) * (1 - u ^ 2) ^ (s - 1) / (1 + t * u) ^ (2 * (s - 1))) /
            ((1 - t ^ 2) ^ (2 * s) * u ^ (2 * s) / (1 + t * u) ^ (2 * s))) =
          ((1 - t ^ 2) * (1 - t ^ 2) ^ (s - 1) / (1 - t ^ 2) ^ (2 * s)) *
            ((1 + t * u) ^ (2 * s) / ((1 + t * u) ^ (2 : ℝ) * (1 + t * u) ^ (2 * (s - 1)))) *
            ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u))) by
          field_simp [h1tu.ne', (Real.rpow_pos_of_pos h1tu (2 * s)).ne',
            (Real.rpow_pos_of_pos h1tu (2 * (s - 1))).ne',
            (Real.rpow_pos_of_pos h1t2 (2 * s)).ne', (Real.rpow_pos_of_pos hu0 (2 * s)).ne'],
        hexp2, mul_one]
  have hneg : -w t / (2 * s * (1 - t) ^ (2 * s)) = -(w t / (2 * s * (1 - t) ^ (2 * s))) := by ring
  have hres : ∫ τ in Ioi ε, fR τ = (w (t + ε) - w t) / (2 * s * ε ^ (2 * s)) -
      ∫ u in Ioo (ε / (1 - t ^ 2 - t * ε)) 1,
        (1 - t ^ 2) ^ (-s) * ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u))) := by
    rw [integral_Ioi_split hε_mt.le hfR_int, hR_tail, hneg]; linarith [hR_IBP, hmobR_eq]
  simpa only [fR, w, hwt] using hres

private lemma integrableOn_mobius_kernel {s t a : ℝ} (hs₀ : 0 < s) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (ha : 0 < a) :
    IntegrableOn
      (fun u : ℝ ↦ (1 - t ^ 2) ^ (-s) *
        ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u)))) (Ioo a 1) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hm : 0 < min (1 - t) (1 + t) := lt_min (sub_pos.mpr ht.2) (by linarith [ht.1])
  refine (((TauCeti.integrableOn_Ioo_one_sub_sq_rpow hs₀).mono_set
    (Ioo_subset_Ioo (by linarith) le_rfl)).const_mul
    ((1 - t ^ 2) ^ (-s) * 2 / (a ^ (2 * s) * min (1 - t) (1 + t)))).mono'
    (measurable_const.mul (((measurable_const.add measurable_id).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).div
      ((measurable_id.pow_const _).mul
        (measurable_const.add (measurable_const.mul measurable_id))))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have hu0 : 0 < u := ha.trans hu.1
  have hrp_nn : 0 ≤ (1 - u ^ 2) ^ (s - 1) := Real.rpow_nonneg (by nlinarith [hu0, hu.2]) _
  have h1tu : min (1 - t) (1 + t) ≤ 1 + t * u :=
    (le_or_gt 0 t).elim (fun _ ↦ (min_le_left _ _).trans (by nlinarith [hu0, hu.2]))
      fun _ ↦ (min_le_right _ _).trans (by nlinarith [hu0, hu.2])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t2.le _), abs_div, abs_mul,
    abs_of_nonneg hrp_nn,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu0 _) (lt_of_lt_of_le hm h1tu))]
  have hfrac : |t + u| * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u)) ≤
      2 * (1 - u ^ 2) ^ (s - 1) / (a ^ (2 * s) * min (1 - t) (1 + t)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [ht.1, hu0], by linarith [ht.2, hu.2]⟩) hrp_nn)
      (mul_pos (Real.rpow_pos_of_pos ha _) hm)
      (mul_le_mul (Real.rpow_le_rpow ha.le hu.1.le (by positivity)) h1tu hm.le
        (Real.rpow_nonneg hu0.le _))
  exact (mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg h1t2.le _)).trans_eq (by ring)

/-- Collar integral vanishes as $\varepsilon \to 0^+$. -/
private lemma tendsto_mobius_collar {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ ∫ u in Ioo (ε / (1 - t ^ 2 - t * ε))
        (max (ε / (1 - t ^ 2 - t * ε)) (ε / (1 - t ^ 2 + t * ε))),
      (1 - t ^ 2) ^ (-s) *
        ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hm : 0 < min (1 - t) (1 + t) := lt_min (sub_pos.mpr ht.2) (by linarith [ht.1])
  let B : ℝ := 16 * ((1 - t ^ 2) ^ (-s) / (1 - t ^ 2) ^ 2) * (3 / 4) ^ (s - 1) /
    min (1 - t) (1 + t) * (1 / (2 * (1 - t ^ 2))) ^ (-(2 * s))
  refine squeeze_zero_norm' ?_ (by simpa using
    (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 - 2 * s)).const_mul B)
  filter_upwards [Ioo_mem_nhdsGT (div_pos h1t2 (by norm_num : (0 : ℝ) < 4))] with ε hε
  have hε0 : 0 < ε := hε.1
  obtain ⟨h1, h2⟩ := abs_le.mp (show |t * ε| ≤ ε by
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_of_le_one_left hε0.le (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hdR_lb : (1 - t ^ 2) / 2 ≤ 1 - t ^ 2 - t * ε := by linarith [hε.2]
  have hdL_lb : (1 - t ^ 2) / 2 ≤ 1 - t ^ 2 + t * ε := by linarith [hε.2]
  have hδR_lb : ε / (2 * (1 - t ^ 2)) ≤ ε / (1 - t ^ 2 - t * ε) :=
    div_le_div_of_nonneg_left hε0.le (by linarith)
      (by linarith [hε.2] : 1 - t ^ 2 - t * ε ≤ 2 * (1 - t ^ 2))
  have hδ₀_ub : max (ε / (1 - t ^ 2 - t * ε)) (ε / (1 - t ^ 2 + t * ε)) ≤ 1 / 2 :=
    max_le ((div_le_iff₀ (by linarith)).2 (by linarith [hε.2]))
      ((div_le_iff₀ (by linarith)).2 (by linarith [hε.2]))
  have hlen : max (ε / (1 - t ^ 2 - t * ε)) (ε / (1 - t ^ 2 + t * ε)) -
      ε / (1 - t ^ 2 - t * ε) ≤ 8 / (1 - t ^ 2) ^ 2 * ε ^ 2 := by
    rcases le_total (ε / (1 - t ^ 2 - t * ε)) (ε / (1 - t ^ 2 + t * ε)) with hle | hle
    · rw [max_eq_right hle, show ε / (1 - t ^ 2 + t * ε) - ε / (1 - t ^ 2 - t * ε) =
        (-2 * t * ε ^ 2) / ((1 - t ^ 2 + t * ε) * (1 - t ^ 2 - t * ε)) by
          rw [div_sub_div _ _ (by linarith) (by linarith)]; ring]
      refine (div_le_div₀ (by positivity) (by nlinarith [sq_nonneg ε, ht.1] :
          -2 * t * ε ^ 2 ≤ 2 * ε ^ 2) (by positivity) (by nlinarith [hdR_lb, hdL_lb] :
          (1 - t ^ 2) ^ 2 / 4 ≤ (1 - t ^ 2 + t * ε) * (1 - t ^ 2 - t * ε))).trans_eq ?_
      field_simp [h1t2.ne']; ring
    · rw [max_eq_left hle, sub_self]; positivity
  let M_u : ℝ := (1 - t ^ 2) ^ (-s) * (2 * (3 / 4) ^ (s - 1)) / min (1 - t) (1 + t) *
    (ε / (2 * (1 - t ^ 2))) ^ (-(2 * s))
  have hpt_bd : ∀ u ∈ Ioo (ε / (1 - t ^ 2 - t * ε))
      (max (ε / (1 - t ^ 2 - t * ε)) (ε / (1 - t ^ 2 + t * ε))),
      ‖(1 - t ^ 2) ^ (-s) *
        ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u)))‖ ≤ M_u := fun u hu ↦ by
    have hu_lb : ε / (2 * (1 - t ^ 2)) < u := hδR_lb.trans_lt hu.1
    have hu0 : 0 < u := (div_pos hε0 (by positivity)).trans hu_lb
    have hu_ub : u < 1 / 2 := hu.2.trans_le hδ₀_ub
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu0, hu_ub]
    have h1tu : min (1 - t) (1 + t) ≤ 1 + t * u :=
      (le_or_gt 0 t).elim (fun _ ↦ (min_le_left _ _).trans (by nlinarith [hu0, hu_ub]))
        fun _ ↦ (min_le_right _ _).trans (by nlinarith [hu0, hu_ub])
    have h1tu_pos : 0 < 1 + t * u := lt_of_lt_of_le hm h1tu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t2.le _), abs_div, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg h1u2.le _),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu0 _) h1tu_pos),
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg hu0.le]
    have hprod1 : |t + u| * (1 - u ^ 2) ^ (s - 1) ≤ 2 * (3 / 4) ^ (s - 1) :=
      mul_le_mul (abs_le.mpr ⟨by linarith [ht.1, hu0], by linarith [ht.2, hu_ub]⟩)
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith [hu0, hu_ub]) (by linarith))
        (Real.rpow_nonneg h1u2.le _) (by positivity)
    have hprod2 :=
      mul_le_mul hprod1 (inv_anti₀ hm h1tu) (inv_nonneg.2 h1tu_pos.le) (by positivity)
    have hprod3 := mul_le_mul hprod2
      (Real.rpow_le_rpow_of_nonpos (div_pos hε0 (by positivity : 0 < 2 * (1 - t ^ 2)))
        hu_lb.le (show -(2 * s) ≤ 0 by linarith))
      (Real.rpow_nonneg hu0.le _) (by positivity)
    rw [mul_comm (u ^ (-(2 * s))) (1 + t * u)⁻¹, ← mul_assoc _ (1 + t * u)⁻¹]
    refine (mul_le_mul_of_nonneg_left hprod3 (Real.rpow_nonneg h1t2.le (-s))).trans_eq ?_
    dsimp only [M_u]; rw [div_eq_mul_inv]; ring
  have hnorm_int := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top hpt_bd
  rw [Real.volume_real_Ioo_of_le (le_max_left _ _)] at hnorm_int
  refine hnorm_int.trans
    ((mul_le_mul_of_nonneg_left hlen (by dsimp only [M_u]; positivity)).trans_eq ?_)
  dsimp only [M_u, B]
  rw [show ε / (2 * (1 - t ^ 2)) = (1 / (2 * (1 - t ^ 2))) * ε by ring,
    Real.mul_rpow (by positivity) hε0.le, ← Real.rpow_two ε,
    show (1 - t ^ 2) ^ (-s) * (2 * (3 / 4) ^ (s - 1)) / min (1 - t) (1 + t) *
        ((1 / (2 * (1 - t ^ 2))) ^ (-(2 * s)) * ε ^ (-(2 * s))) *
        (8 / (1 - t ^ 2) ^ 2 * ε ^ (2 : ℝ)) =
      16 * ((1 - t ^ 2) ^ (-s) / (1 - t ^ 2) ^ 2) * (3 / 4) ^ (s - 1) /
        min (1 - t) (1 + t) * (1 / (2 * (1 - t ^ 2))) ^ (-(2 * s)) *
        (ε ^ (-(2 * s)) * ε ^ (2 : ℝ)) by ring,
    ← Real.rpow_add hε0]; ring_nf

/-- Exact one-dimensional fractional torsion integral on $(-1, 1)$:
$\int_0^\infty ((1 - (t + \tau)^2)_+^s + (1 - (t - \tau)^2)_+^s - 2(1 - t^2)^s) / \tau^{1 + 2s}
d\tau = -B(1 - s, s)$. -/
theorem torsion1D_unit_integral_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∫ τ in Ioi (0 : ℝ),
      ((max (1 - (t + τ) ^ 2) 0) ^ s + (max (1 - (t - τ) ^ 2) 0) ^ s -
        2 * (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s) =
      -ProbabilityTheory.beta (1 - s) s := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht.2; have h1pt : 0 < 1 + t := by linarith [ht.1]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hnt : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let w : ℝ → ℝ := fun y ↦ (max (1 - y ^ 2) 0) ^ s
  let f : ℝ → ℝ := fun τ ↦ (w (t + τ) + w (t - τ) - 2 * (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s)
  let KR : ℝ → ℝ := fun u ↦
    (1 - t ^ 2) ^ (-s) * ((t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u)))
  let KL : ℝ → ℝ := fun u ↦
    (1 - t ^ 2) ^ (-s) * ((-t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + -t * u)))
  let Ksum : ℝ → ℝ := fun u ↦
    -2 * (1 - t ^ 2) ^ (1 - s) * (u ^ (1 - 2 * s) * (1 - u ^ 2) ^ (s - 1) / (1 - t ^ 2 * u ^ 2))
  let δR : ℝ → ℝ := fun ε ↦ ε / (1 - t ^ 2 - t * ε)
  let δL : ℝ → ℝ := fun ε ↦ ε / (1 - t ^ 2 + t * ε)
  let δ₀ : ℝ → ℝ := fun ε ↦ max (δR ε) (δL ε)
  let d₀ : ℝ := min (1 - t) (1 + t) / 4
  have hd₀ : 0 < d₀ := div_pos (lt_min h1mt h1pt) (by norm_num)
  have hKsum_pt : ∀ u ∈ Ioo (0 : ℝ) 1, -(KR u + KL u) = Ksum u := fun u hu ↦ by
    have h1tu1 : 1 + t * u ≠ 0 := by nlinarith [ht.1, ht.2, hu.1, hu.2]
    have h1tu2 : 1 + -t * u ≠ 0 := by nlinarith [ht.1, ht.2, hu.1, hu.2]
    have hu_pow : u / u ^ (2 * s) = u ^ (1 - 2 * s) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_sub hu.1]
    have ht_pow : (1 - t ^ 2) ^ (-s) * (1 - t ^ 2) = (1 - t ^ 2) ^ (1 - s) := by
      nth_rw 2 [← Real.rpow_one (1 - t ^ 2)]; rw [← Real.rpow_add h1t2]; congr 1; ring
    have h_alg : (t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + t * u)) +
        (-t + u) * (1 - u ^ 2) ^ (s - 1) / (u ^ (2 * s) * (1 + -t * u)) =
        ((t + u) / (1 + t * u) + (-t + u) / (1 + -t * u)) *
          ((1 - u ^ 2) ^ (s - 1) / u ^ (2 * s)) := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div]; ring
    dsimp only [KR, KL, Ksum]
    rw [show 1 - t ^ 2 * u ^ 2 = (1 + t * u) * (1 + -t * u) by ring, ← hu_pow, ← mul_add, h_alg,
      show (t + u) / (1 + t * u) + (-t + u) / (1 + -t * u) =
        2 * (1 - t ^ 2) * u / ((1 + t * u) * (1 + -t * u)) by
          rw [div_add_div _ _ h1tu1 h1tu2]; ring,
      show -((1 - t ^ 2) ^ (-s) * (2 * (1 - t ^ 2) * u / ((1 + t * u) * (1 + -t * u)) *
        ((1 - u ^ 2) ^ (s - 1) / u ^ (2 * s)))) =
      -2 * ((1 - t ^ 2) ^ (-s) * (1 - t ^ 2)) *
        (u / u ^ (2 * s) * (1 - u ^ 2) ^ (s - 1) / ((1 + t * u) * (1 + -t * u))) by ring, ht_pow]
  have hKsum_int : IntegrableOn Ksum (Ioo 0 1) := by
    refine ((integrableOn_rpow_one_sub_sq_mul hs₀ hs₁).const_mul
      (2 * (1 - t ^ 2) ^ (-s))).mono'
      (measurable_const.mul (((measurable_id.pow_const _).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).div
        (measurable_const.sub
          (measurable_const.mul (measurable_id.pow_const 2))))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    have hrp_nn : 0 ≤ u ^ (1 - 2 * s) * (1 - u ^ 2) ^ (s - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
    have hu2_le : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hpow_t : (1 - t ^ 2) ^ (1 - s) / (1 - t ^ 2) = (1 - t ^ 2) ^ (-s) := by
      nth_rw 2 [← Real.rpow_one (1 - t ^ 2)]; rw [← Real.rpow_sub h1t2]; congr 1; ring
    rw [Real.norm_eq_abs]; dsimp only [Ksum]
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (Real.rpow_nonneg h1t2.le _),
      abs_of_nonneg (div_nonneg hrp_nn (by nlinarith [sq_nonneg t]))]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hrp_nn h1t2
      (by nlinarith [sq_nonneg t])) (by positivity)).trans_eq (by rw [← hpow_t]; ring)
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < d₀ →
      ∫ τ in Ioi ε, f τ =
        (w (t + ε) + w (t - ε) - 2 * (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)) -
        (∫ u in Ioo (δR ε) (δ₀ ε), KR u) - (∫ u in Ioo (δL ε) (δ₀ ε), KL u) +
        ∫ u in Ioo (δ₀ ε) 1, Ksum u := by
    intro ε hε hεd
    have hε_mt : ε < 1 - t := by
      have : d₀ ≤ (1 - t) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    have hε_pt : ε < 1 + t := by
      have : d₀ ≤ (1 + t) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
    have hdR : 0 < 1 - t ^ 2 - t * ε := by
      have : 1 - t ^ 2 - t * ε = (1 + t) * (1 - t - ε) + ε := by ring
      nlinarith
    have hdL : 0 < 1 - t ^ 2 + t * ε := by
      have : 1 - t ^ 2 + t * ε = (1 - t) * (1 + t - ε) + ε := by ring
      nlinarith
    have hδR_pos : 0 < δR ε := div_pos hε hdR; have hδL_pos : 0 < δL ε := div_pos hε hdL
    have hδ₀_pos : 0 < δ₀ ε := lt_max_of_lt_left hδR_pos
    have hδ₀_lt1 : δ₀ ε < 1 := max_lt
      ((div_lt_one hdR).2 (by have : 1 - t ^ 2 - t * ε - ε = (1 + t) * (1 - t - ε) := by ring
                              nlinarith))
      ((div_lt_one hdL).2 (by have : 1 - t ^ 2 + t * ε - ε = (1 - t) * (1 + t - ε) := by ring
                              nlinarith))
    have hR := torsion1D_right_ibp_mobius hs₀ hs₁ ht hε hε_mt
    have hL : ∫ τ in Ioi ε, (w (t - τ) - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s) =
        (w (t - ε) - (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)) - ∫ u in Ioo (δL ε) 1, KL u := by
      simpa only [w, KL, δL, neg_sq, neg_mul, sub_neg_eq_add,
        show ∀ τ : ℝ, (-t + τ) ^ 2 = (t - τ) ^ 2 by intro τ; ring] using
        torsion1D_right_ibp_mobius hs₀ hs₁ hnt hε (by linarith)
    have hfL_int : IntegrableOn (fun τ : ℝ ↦ (w (t - τ) - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s))
        (Ioi ε) := by
      simpa only [w, neg_sq, show ∀ τ : ℝ, (-t + τ) ^ 2 = (t - τ) ^ 2 by intro τ; ring] using
        integrableOn_torsion1D_right hs₀ hnt hε (by linarith)
    have hsplit_f : ∫ τ in Ioi ε, f τ =
        (∫ τ in Ioi ε, (w (t + τ) - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s)) +
        ∫ τ in Ioi ε, (w (t - τ) - (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s) := by
      rw [← integral_add (integrableOn_torsion1D_right hs₀ ht hε hε_mt) hfL_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by dsimp only [f]; ring
    have hKR_sp := integral_Ioo_split (le_max_left (δR ε) (δL ε)) hδ₀_lt1.le
      (integrableOn_mobius_kernel hs₀ ht hδR_pos)
    have hKL_int : ∀ a : ℝ, 0 < a → IntegrableOn KL (Ioo a 1) := fun a ha ↦ by
      simpa only [KL, neg_sq] using integrableOn_mobius_kernel hs₀ hnt ha
    have hKL_sp := integral_Ioo_split (le_max_right (δR ε) (δL ε)) hδ₀_lt1.le
      (hKL_int (δL ε) hδL_pos)
    have hK_comb : -((∫ u in Ioo (δ₀ ε) 1, KR u) + ∫ u in Ioo (δ₀ ε) 1, KL u) =
        ∫ u in Ioo (δ₀ ε) 1, Ksum u := by
      rw [← integral_add (integrableOn_mobius_kernel hs₀ ht hδ₀_pos) (hKL_int (δ₀ ε) hδ₀_pos),
        ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        hKsum_pt u ⟨hδ₀_pos.trans hu.1, hu.2⟩
    have hbdy_add : (w (t + ε) - (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)) +
        (w (t - ε) - (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)) =
        (w (t + ε) + w (t - ε) - 2 * (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)) := by ring
    rw [hsplit_f, hR, hL, hKR_sp, hKL_sp]; linarith [hK_comb, hbdy_add]
  have hlim_LHS : Tendsto (fun ε : ℝ ↦ ∫ τ in Ioi ε, f τ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ τ in Ioi (0 : ℝ), f τ)) :=
    tendsto_Ioi_cut (integrableOn_torsion1D_unit hs₀ hs₁ ht)
      (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h.le) continuousWithinAt_id.tendsto
  have hlim_bdy : Tendsto
      (fun ε : ℝ ↦ (w (t + ε) + w (t - ε) - 2 * (1 - t ^ 2) ^ s) / (2 * s * ε ^ (2 * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq := tendsto_lastCoord_quad_div_rpow
      (u := fun x : EuclideanSpace ℝ (Fin 1) ↦ torsion1DBump s 1 (-1) (lastCoord x))
      (t₀ := t) hs₀ hs₁ (contDiffAt_torsion1DBump_coord (N := 1) s 1 (-1) (x := t • eLast 1)
        (by
          simp only [lastCoord_smul, lastCoord_eLast one_pos, mul_one]
          exact ⟨ht.1, by linarith [ht.2]⟩))
    refine hq.congr fun ε ↦ ?_
    simp only [w, torsion1DBump_def, lastCoord_smul, lastCoord_eLast one_pos, mul_one,
      sub_neg_eq_add, add_sub_cancel_right, one_pow, max_eq_left h1t2.le]
  have hlim_colL : Tendsto (fun ε : ℝ ↦ ∫ u in Ioo (δL ε) (δ₀ ε), KL u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (tendsto_mobius_collar hs₀ hs₁ hnt).congr fun ε ↦ ?_
    rw [show max (ε / (1 - (-t) ^ 2 - -t * ε)) (ε / (1 - (-t) ^ 2 + -t * ε)) = δ₀ ε by
        dsimp only [δ₀, δR, δL]; rw [max_comm,
          show 1 - (-t) ^ 2 + -t * ε = 1 - t ^ 2 - t * ε by ring,
          show 1 - (-t) ^ 2 - -t * ε = 1 - t ^ 2 + t * ε by ring],
      show ε / (1 - (-t) ^ 2 - -t * ε) = δL ε by dsimp only [δL]; ring_nf]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp only [KL]; rw [neg_sq]
  have hlim_Ksum : Tendsto (fun ε : ℝ ↦ ∫ u in Ioo (δ₀ ε) 1, Ksum u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in Ioo (0 : ℝ) 1, Ksum u)) := by
    refine tendsto_Ioo_cut hKsum_int
      (Eventually.mono (Ioo_mem_nhdsGT (div_pos h1t2 (by norm_num : (0 : ℝ) < 4))) fun ε hε ↦ ?_)
      ?_
    · have hte : |t * ε| ≤ ε := by
        rw [abs_mul, abs_of_pos hε.1]
        exact mul_le_of_le_one_left hε.1.le (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
      exact le_trans (div_nonneg hε.1.le (by linarith [(abs_le.mp hte).2, hε.2]))
        (le_max_left _ _)
    · have hcR : ContinuousAt δR 0 := continuousAt_id.div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by dsimp; rw [mul_zero, sub_zero]; exact h1t2.ne')
      have hcL : ContinuousAt δL 0 := continuousAt_id.div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by dsimp; rw [mul_zero, add_zero]; exact h1t2.ne')
      simpa [δ₀, δR, δL, zero_div] using (hcR.tendsto.max hcL.tendsto).mono_left nhdsWithin_le_nhds
  have hKsum_val : ∫ u in Ioo (0 : ℝ) 1, Ksum u = -ProbabilityTheory.beta (1 - s) s := by
    dsimp only [Ksum]; rw [integral_const_mul, integral_beta_series hs₀ hs₁ ht]
    rw [show -2 * (1 - t ^ 2) ^ (1 - s) *
        ((1 - t ^ 2) ^ (s - 1) * ProbabilityTheory.beta (1 - s) s / 2) =
      -((1 - t ^ 2) ^ (1 - s) * (1 - t ^ 2) ^ (s - 1)) * ProbabilityTheory.beta (1 - s) s by ring,
      show (1 - t ^ 2) ^ (1 - s) * (1 - t ^ 2) ^ (s - 1) = 1 by
        rw [← Real.rpow_add h1t2, show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero], neg_one_mul]
  have hlim_RHS : Tendsto (fun ε : ℝ ↦ ∫ τ in Ioi ε, f τ) (𝓝[>] (0 : ℝ))
      (𝓝 (-ProbabilityTheory.beta (1 - s) s)) := by
    have hcomb := ((hlim_bdy.sub (tendsto_mobius_collar hs₀ hs₁ ht)).sub hlim_colL).add hlim_Ksum
    rw [sub_zero, sub_zero, zero_add, hKsum_val] at hcomb
    exact hcomb.congr' (Eventually.mono (Ioo_mem_nhdsGT hd₀) fun ε hε ↦ (h_eps ε hε.1 hε.2).symm)
  exact tendsto_nhds_unique hlim_LHS hlim_RHS

/-- Exact one-dimensional fractional Laplacian of $(1 - t^2)_+^s$ on $(-1, 1)$:
$C_s \int_0^\infty ((1 - (t+\tau)^2)_+^s + (1 - (t-\tau)^2)_+^s - 2(1 - t^2)^s) /
\tau^{1+2s} d\tau = -C_s B(1 - s, s)$. -/
theorem torsion1D_unit_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    fracConst s * ∫ τ in Ioi (0 : ℝ),
      ((max (1 - (t + τ) ^ 2) 0) ^ s + (max (1 - (t - τ) ^ 2) 0) ^ s -
        2 * (1 - t ^ 2) ^ s) / τ ^ (1 + 2 * s) =
      -(fracConst s * ProbabilityTheory.beta (1 - s) s) := by
  rw [torsion1D_unit_integral_eq hs₀ hs₁ ht, mul_neg]

/-- Equation `\eqref{eq3}` (`main.tex:1314`): for $\varepsilon > 0$, $n \in \mathbb{R}$, and
$t \in (n, n + 2\varepsilon)$, the rescaled and translated bump $u_{\varepsilon, n}$ satisfies
$(-\Delta)^s u_{\varepsilon, n}(t) = C_s B(1 - s, s)$ (in second-difference form,
$-C_s B(1 - s, s)$). -/
theorem torsion1D_eq3 {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 < ε) (n : ℝ)
    {t : ℝ} (ht : t ∈ Ioo n (n + 2 * ε)) :
    fracConst s * ∫ τ in Ioi (0 : ℝ),
      (torsion1DBump s ε n (t + τ) + torsion1DBump s ε n (t - τ) -
        2 * torsion1DBump s ε n t) / τ ^ (1 + 2 * s) =
      -(fracConst s * ProbabilityTheory.beta (1 - s) s) := by
  set y : ℝ := (t - n - ε) / ε
  have hy : y ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hε).2 (by linarith [ht.1]), (div_lt_one hε).2 (by linarith [ht.2])⟩
  have hcongr : EqOn
      (fun τ : ℝ ↦ (torsion1DBump s ε n (t + τ) + torsion1DBump s ε n (t - τ) -
        2 * torsion1DBump s ε n t) / τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ ε⁻¹ * (((max (1 - (y + ε⁻¹ * τ) ^ 2) 0) ^ s +
        (max (1 - (y - ε⁻¹ * τ) ^ 2) 0) ^ s - 2 * (1 - y ^ 2) ^ s) /
          (ε⁻¹ * τ) ^ (1 + 2 * s))) (Ioi 0) := fun τ (hτ : 0 < τ) ↦ by
    dsimp only
    rw [torsion1DBump_eq_rescale hε, torsion1DBump_eq_rescale hε, torsion1DBump_eq_rescale hε,
      torsion1DBump_def, torsion1DBump_def, torsion1DBump_def]
    simp only [sub_neg_eq_add, add_sub_cancel_right, one_pow]
    rw [show (t + τ - n - ε) / ε = y + ε⁻¹ * τ by dsimp only [y]; field_simp [hε.ne']; ring,
      show (t - τ - n - ε) / ε = y - ε⁻¹ * τ by dsimp only [y]; field_simp [hε.ne']; ring,
      show (t - n - ε) / ε = y from rfl,
      max_eq_left (by nlinarith [hy.1, hy.2] : 0 ≤ 1 - y ^ 2),
      Real.mul_rpow (inv_nonneg.2 hε.le) hτ.le, Real.inv_rpow hε.le,
      show ε ^ (1 + 2 * s) = ε * ε ^ (2 * s) by rw [Real.rpow_add hε, Real.rpow_one]]
    field_simp [hε.ne', (Real.rpow_pos_of_pos hε (2 * s)).ne',
      (Real.rpow_pos_of_pos hτ (1 + 2 * s)).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ ((max (1 - (y + u) ^ 2) 0) ^ s + (max (1 - (y - u) ^ 2) 0) ^ s -
      2 * (1 - y ^ 2) ^ s) / u ^ (1 + 2 * s)) 0 (inv_pos.2 hε)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc ε⁻¹, inv_mul_cancel₀ hε.ne', one_mul, torsion1D_unit_eq hs₀ hs₁ hy]

/-- Directional fractional operator on the lifted bump $x \mapsto u_{\varepsilon, n}(x_N)$ for
any direction $\xi \in \mathbb{R}^N$. -/
theorem dirFracOp_torsion1D_dir {N : ℕ} {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 < ε)
    (n : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : lastCoord x ∈ Ioo n (n + 2 * ε)) :
    dirFracOp s ξ (fun y ↦ torsion1DBump s ε n (lastCoord y)) x =
      -|lastCoord ξ| ^ (2 * s) * (fracConst s * ProbabilityTheory.beta (1 - s) s) := by
  rw [dirFracOp_comp_lastCoord s ξ (torsion1DBump s ε n) x hs₀, torsion1D_eq3 hs₀ hs₁ hε n hx]
  ring

/-- Lifting of `\eqref{eq3}` to $\mathbb{R}^N$: for $u(x) = u_{\varepsilon, n}(x_N)$ with
$x_N \in (n, n + 2\varepsilon)$, $\mathcal{I}_{e_N} u(x) = -C_s B(1 - s, s)$ and
$\mathcal{I}_{e_i} u(x) = 0$ for every tangential basis vector $e_i$ ($i + 1 < N$). -/
theorem dirFracOp_torsion1D_coord {N : ℕ} (hN : 0 < N) {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hε : 0 < ε) (n : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : lastCoord x ∈ Ioo n (n + 2 * ε)) :
    dirFracOp s (eLast N) (fun y ↦ torsion1DBump s ε n (lastCoord y)) x =
      -(fracConst s * ProbabilityTheory.beta (1 - s) s) ∧
    ∀ i : Fin N, i.1 + 1 < N →
      dirFracOp s (EuclideanSpace.single i 1) (fun y ↦ torsion1DBump s ε n (lastCoord y)) x =
        0 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [dirFracOp_torsion1D_dir hs₀ hs₁ hε n (eLast N) hx, lastCoord_eLast hN, abs_one,
      Real.one_rpow, neg_one_mul]
  · refine dirFracOp_comp_lastCoord_eq_zero s ?_ _ x
    rw [lastCoord_apply hN]
    simp [show ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≠ i from fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega]

end Torsion1D

end Papers.arxiv_2501_08657
