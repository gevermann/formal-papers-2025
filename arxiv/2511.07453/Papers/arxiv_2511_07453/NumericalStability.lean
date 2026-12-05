module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_07453.NumericalScheme

import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencilOrder
import PaperLib.NumericalAnalysis.FiniteDifference.OneSidedDifference
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation Error and Stability Analysis for the Bilayer FDM Scheme

Formalizes the accuracy and stability analysis of Section 5 (`\eqref{cond_est}`) of Umbricht,
Rubio, and Tarzia (`arXiv:2511.07453v1`): interior `O(Δt + Δx² + Δy²)` truncation error,
one-sided boundary first-order counterexample, Erratum 4 counterexamples to `\eqref{cond_est}`,
and sharp 2D von Neumann/CFL bounds.

## Main declarations

* `Papers.arxiv_2511_07453.forwardDiff_sub_deriv_isBigO`,
  `Papers.arxiv_2511_07453.backwardDiff_sub_deriv_isBigO`,
  `Papers.arxiv_2511_07453.erratum_boundary_not_second_order`,
  `Papers.arxiv_2511_07453.interior_cdrs_truncation_isBigO`: truncation and boundary erratum.
* `Papers.arxiv_2511_07453.ampFactor`, `Papers.arxiv_2511_07453.updateStencil_exp_mode_eq`,
  `Papers.arxiv_2511_07453.paperCondEst`,
  `Papers.arxiv_2511_07453.erratum_cond_est_advection_unstable`,
  `Papers.arxiv_2511_07453.erratum_cond_est_2d_diffusion_unstable`,
  `Papers.arxiv_2511_07453.vonNeumann_stable_iff`,
  `Papers.arxiv_2511_07453.vonNeumann_reaction_bound`,
  `Papers.arxiv_2511_07453.zeta_weights_nonneg_of_cfl`,
  `Papers.arxiv_2511_07453.mkFDMCoeffs_zeta_weights_nonneg_of_cfl`,
  `Papers.arxiv_2511_07453.discrete_interior_max_bound`,
  `Papers.arxiv_2511_07453.isUpdateFormFDMScheme_interior_nonneg_and_max_bound`: Erratum 4 and
  2D stability bounds.

## Source correspondence & errata

- `Paper_GUDRDT_5NOV2025.tex`, Section 5 (`\eqref{cond_est}`, L744, L915–922).
- L744, L922: 2-point one-sided boundary/interface differences are `O(Δx)`, not `O(Δx²)`.
- L915–918 (`\eqref{cond_est}`): insufficient for 2D stability (advection & 2D diffusion).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter TopologicalSpace
open scoped Topology

/-! ### 1. Truncation Error Analysis and First-Order Boundary Counterexample -/

private theorem forwardDiff_sub_deriv_isBigO_nhdsNE {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    (fun h ↦ (f (x + h) - f x) / h - deriv f x) =O[𝓝[≠] 0] id := by
  obtain ⟨s, hs_mem, hs_cd⟩ := hf.contDiffOn (m := 2) (by norm_num) (by simp)
  rw [mem_nhds_iff] at hs_mem
  obtain ⟨U, hUs, hU_open, hxU⟩ := hs_mem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
  have hderiv_diff : DifferentiableAt ℝ (deriv f) x := by
    have hcd1 : ContDiffOn ℝ 1 (deriv f) U := by
      simpa using (hs_cd.mono hUs).deriv_of_isOpen hU_open (by norm_num)
    exact (hcd1.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt (by simp)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hderiv_diff.hasFDerivAt.isBigO_sub
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hC
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, Filter.mem_of_superset (mem_nhdsWithin.mpr ⟨Set.Ioo (-(min δ ε)) (min δ ε),
    isOpen_Ioo, ⟨by linarith [lt_min hδ_pos hε_pos], lt_min hδ_pos hε_pos⟩, fun _ ht ↦ ht⟩)
    fun h ⟨hh_mem, hh_ne⟩ ↦ ?_⟩
  have hh_abs : |h| < min δ ε := abs_lt.mpr hh_mem
  have hdiffOn : ∀ z ∈ Set.uIcc x (x + h), DifferentiableAt ℝ f z := fun z hz ↦ by
    have hzx : |z - x| ≤ |h| := by
      rcases le_total x (x + h) with hx | hx
      · rw [Set.uIcc_of_le hx] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (by linarith)]; linarith [hz.2]
      · rw [Set.uIcc_of_ge hx] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (by linarith)]; linarith [hz.1]
    exact ((hs_cd.mono hUs).differentiableOn (by norm_num)).differentiableAt
      (hU_open.mem_nhds (hball ((Real.dist_eq z x ▸ hzx).trans_lt
        (hh_abs.trans_le (min_le_left _ _)))))
  have hmvt : ∃ c ∈ Set.Ioo (min x (x + h)) (max x (x + h)),
      deriv f c = (f (x + h) - f x) / h := by
    rcases lt_or_gt_of_ne hh_ne with hn | hp
    · have hlt : x + h < x := by linarith
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
        (fun z hz ↦ (hdiffOn z (Set.uIcc_of_ge hlt.le ▸ hz)).continuousAt.continuousWithinAt)
        fun z hz ↦ (hdiffOn z (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hz)).hasDerivAt
      have hdiv : (f x - f (x + h)) / (x - (x + h)) = (f (x + h) - f x) / h := by
        rw [sub_add_cancel_left]; field_simp [hh_ne]; ring
      exact ⟨c, hc, hsl.trans hdiv⟩
    · have hlt : x < x + h := by linarith
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
        (fun z hz ↦ (hdiffOn z (Set.uIcc_of_le hlt.le ▸ hz)).continuousAt.continuousWithinAt)
        fun z hz ↦ (hdiffOn z (Set.uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self hz)).hasDerivAt
      exact ⟨c, hc, by rw [hsl]; ring⟩
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hcx : |c - x| < |h| := by
    rcases lt_or_gt_of_ne hh_ne with hn | hp
    · have hlt : x + h < x := by linarith
      rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg hn]; linarith [hc.1]
    · have hlt : x < x + h := by linarith
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos hp]; linarith [hc.2]
  have hle := hε ((Real.dist_eq c x ▸ hcx).trans (hh_abs.trans_le (min_le_right _ _)))
  change ‖(f (x + h) - f x) / h - deriv f x‖ ≤ max C 0 * ‖id h‖
  rw [← hslope]
  refine hle.trans ?_
  simpa only [Real.norm_eq_abs, id_eq] using mul_le_mul (le_max_left C 0) hcx.le
    (abs_nonneg _) (le_max_right C 0)

/-- First-order `O(h)` truncation error of the 2-point forward difference at `𝓝[>] 0`. -/
theorem forwardDiff_sub_deriv_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (fun h ↦ (f (x + h) - f x) / h - deriv f x) =O[𝓝[>] 0] id :=
  (forwardDiff_sub_deriv_isBigO_nhdsNE hf).mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- First-order `O(h)` truncation error of the 2-point backward difference at `𝓝[>] 0`. -/
theorem backwardDiff_sub_deriv_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (fun h ↦ (f x - f (x - h)) / h - deriv f x) =O[𝓝[>] 0] id := by
  have htend : Filter.Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact neg_ne_zero.mpr hh.ne')
  have hneg : (fun h : ℝ ↦ (f x - f (x - h)) / h - deriv f x) =O[𝓝[>] 0] (fun h ↦ -h) := by
    refine ((forwardDiff_sub_deriv_isBigO_nhdsNE hf).comp_tendsto htend).congr_left fun h ↦ ?_
    dsimp only [Function.comp_apply]
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · field_simp [hh]; ring
  exact hneg.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by simp))

/-- Explicit refutation of the Section 5 claim (`Paper_GUDRDT_5NOV2025.tex:744,922`) that 2-point
one-sided boundary/interface differences are globally second-order in space: on `f(x) = x ^ 2` at
`x = 0`, the forward-difference error is `dx` and is not `O(dx ^ 2)` as `dx → 0⁺`. -/
theorem erratum_boundary_not_second_order :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    (∀ dx > 0, (f (0 + dx) - f 0) / dx - deriv f 0 = dx) ∧
      ¬ ((fun dx ↦ (f (0 + dx) - f 0) / dx - deriv f 0) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) := by
  intro f
  have hd0 : deriv f 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).deriv]; norm_num
  have hval : ∀ dx > 0, (f (0 + dx) - f 0) / dx - deriv f 0 = dx := fun dx hdx ↦ by
    simp only [f, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      hd0]
    field_simp [hdx.ne']
  refine ⟨hval, fun hO ↦ ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hmem : Set.Ioo (0 : ℝ) (min 1 (1 / (|C| + 1))) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min one_pos (div_pos one_pos (by positivity)))
  obtain ⟨dx, hdx_mem, hdx_bd⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem hC)
  have hdx_pos : 0 < dx := hdx_mem.1
  have hdx_lt : dx < 1 / (|C| + 1) := hdx_mem.2.trans_le (min_le_right _ _)
  have hdx_bd' : ‖(f (0 + dx) - f 0) / dx - deriv f 0‖ ≤ C * ‖dx ^ 2‖ := hdx_bd
  rw [hval dx hdx_pos, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdx_pos, abs_pow,
    abs_of_pos hdx_pos] at hdx_bd'
  have h1 : 1 ≤ C * dx := by nlinarith [div_mul_cancel₀ (1 : ℝ) hdx_pos.ne', hdx_bd']
  have h2 : C * dx ≤ |C| * dx := mul_le_mul_of_nonneg_right (le_abs_self C) hdx_pos.le
  have h3 : |C| * dx < 1 := by
    calc |C| * dx ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left hdx_lt.le (abs_nonneg C)
      _ < (|C| + 1) * (1 / (|C| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one |C|) (div_pos one_pos (by positivity))
      _ = 1 := by field_simp [(by positivity : 0 < |C| + 1).ne']
  linarith

private lemma partialDeriv_eq_deriv_line {k : Fin 2} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u p) :
    TauCeti.PDE.partialDeriv k u p =
      deriv (fun s : ℝ ↦ u (p + s • EuclideanSpace.single k 1)) 0 := by
  rw [← PaperLib.Analysis.PDE.spatialGrad_apply, PaperLib.Analysis.PDE.spatialGrad_eq_gradient,
    ← NumericalAnalysis.deriv_line_eq_gradient_coord k hu]

private lemma partialDeriv_partialDeriv_eq_iteratedDeriv_two {k : Fin 2}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u p) :
    TauCeti.PDE.partialDeriv k (TauCeti.PDE.partialDeriv k u) p =
      iteratedDeriv 2 (fun s : ℝ ↦ u (p + s • EuclideanSpace.single k 1)) 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ p + s • e
  obtain ⟨S, hS_mem, hS_cd⟩ := hu.contDiffOn (m := 2) (by norm_num) (by simp)
  rw [mem_nhds_iff] at hS_mem
  obtain ⟨U, hUS, hU_open, hpU⟩ := hS_mem
  have hγ_mem : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ U :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [γ] using hU_open.mem_nhds hpU)
  have hev : (fun s ↦ deriv (u ∘ γ) s) =ᶠ[𝓝 (0 : ℝ)]
      (fun s ↦ TauCeti.PDE.partialDeriv k u (γ s)) := by
    filter_upwards [hγ_mem] with s hs
    have hdiff : DifferentiableAt ℝ u (γ s) :=
      ((hS_cd.mono hUS).differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hs)
    have hline : HasDerivAt γ e s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add p
    exact (hdiff.hasFDerivAt.comp_hasDerivAt s hline).deriv.trans
      (PaperLib.Analysis.PDE.partialDeriv_apply k u (γ s)).symm
  have hpd_diff : DifferentiableAt ℝ (TauCeti.PDE.partialDeriv k u) p :=
    (PaperLib.Analysis.PDE.ContDiffAt.partialDeriv hu
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) k).differentiableAt (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change TauCeti.PDE.partialDeriv k (TauCeti.PDE.partialDeriv k u) p = deriv (deriv (u ∘ γ)) 0
  rw [hev.deriv_eq, partialDeriv_eq_deriv_line hpd_diff]

private lemma contDiffAt_coord_line {n : ℕ} {k : Fin 2} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ n u p) :
    ContDiffAt ℝ n (fun s : ℝ ↦ u (p + s • EuclideanSpace.single k 1)) 0 := by
  have hu0 : ContDiffAt ℝ n u (p + (0 : ℝ) • EuclideanSpace.single k 1) := by
    simpa only [zero_smul, add_zero] using hu
  exact hu0.comp 0 (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt

private lemma dirCenteredFirst_isBigO (k : Fin 2) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 3 u p) :
    (fun h ↦ (u (p + h • EuclideanSpace.single k 1) -
        u (p - h • EuclideanSpace.single k 1)) / (2 * h) -
      TauCeti.PDE.partialDeriv k u p) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  have hdiff : DifferentiableAt ℝ u p := hu.differentiableAt (by simp)
  refine (NumericalAnalysis.centeredFirstDiff_sub_deriv_isBigO
    (contDiffAt_coord_line (k := k) hu)).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [NumericalAnalysis.centeredFirstDiff_apply, smul_eq_mul, zero_add, zero_sub,
    neg_smul, ← sub_eq_add_neg, partialDeriv_eq_deriv_line hdiff]
  ring

private lemma dirCenteredSecond_isBigO (k : Fin 2) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 4 u p) :
    (fun h ↦ (u (p + h • EuclideanSpace.single k 1) - 2 * u p +
        u (p - h • EuclideanSpace.single k 1)) / h ^ 2 -
      TauCeti.PDE.partialDeriv k (TauCeti.PDE.partialDeriv k u) p) =O[𝓝[>] 0]
        (fun h ↦ h ^ 2) := by
  have hu2 : ContDiffAt ℝ 2 u p := hu.of_le (by norm_num)
  have hline4 : ContDiffAt ℝ ((2 + NumericalAnalysis.centeredAccuracyOrder 1 2 : ℕ) :
      WithTop ℕ∞) (fun s : ℝ ↦ u (p + s • EuclideanSpace.single k 1)) 0 := by
    have heq : ((2 + NumericalAnalysis.centeredAccuracyOrder 1 2 : ℕ) : WithTop ℕ∞) = 4 := by
      simp [NumericalAnalysis.centeredAccuracyOrder_apply]
    rw [heq]; exact contDiffAt_coord_line (k := k) hu
  have hbig := (NumericalAnalysis.centeredStencilDeriv_sub_iteratedDeriv_isBigO (p := 1) (k := 2)
    (by omega) (by omega) hline4).mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  simp only [NumericalAnalysis.centeredAccuracyOrder_apply,
    show 2 * 1 - 2 * ((2 - 1) / 2) = 2 by norm_num] at hbig
  refine hbig.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [NumericalAnalysis.centeredStencilDeriv_one_two,
    NumericalAnalysis.centeredNodes_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul, zero_add,
    ← partialDeriv_partialDeriv_eq_iteratedDeriv_two hu2]
  simp only [show ((0 : ℝ) - 1) * h = -h by ring, show ((1 : ℝ) - 1) * h = 0 by ring,
    show ((2 : ℝ) - 1) * h = h by ring, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
  ring

/-- Interior truncation error of the forward-in-time, centered-in-space discrete CDRS operator:
under `C⁴` spatial and `C²` temporal regularity at `(p, t)`, the temporal error is `O(Δt)`,
each spatial central difference is `O(Δx²)` / `O(Δy²)`, and the full discrete CDRS residual
separates cleanly into `O(Δt) + O(Δx²) + O(Δy²)`. -/
theorem interior_cdrs_truncation_isBigO (α : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hu_space : ContDiffAt ℝ 4 (fun q ↦ u (q, t)) p)
    (hu_time : ContDiffAt ℝ 2 (fun s ↦ u (p, s)) t) :
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let errTime : ℝ → ℝ := fun dt ↦
      (u (p, t + dt) - u (p, t)) / dt - deriv (fun s ↦ u (p, s)) t
    let errX1 : ℝ → ℝ := fun dx ↦
      (u (p + dx • e0, t) - u (p - dx • e0, t)) / (2 * dx) -
        TauCeti.PDE.partialDeriv 0 (fun q ↦ u (q, t)) p
    let errX2 : ℝ → ℝ := fun dx ↦
      (u (p + dx • e0, t) - 2 * u (p, t) + u (p - dx • e0, t)) / dx ^ 2 -
        TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.partialDeriv 0 (fun q ↦ u (q, t))) p
    let errY1 : ℝ → ℝ := fun dy ↦
      (u (p + dy • e1, t) - u (p - dy • e1, t)) / (2 * dy) -
        TauCeti.PDE.partialDeriv 1 (fun q ↦ u (q, t)) p
    let errY2 : ℝ → ℝ := fun dy ↦
      (u (p + dy • e1, t) - 2 * u (p, t) + u (p - dy • e1, t)) / dy ^ 2 -
        TauCeti.PDE.partialDeriv 1 (TauCeti.PDE.partialDeriv 1 (fun q ↦ u (q, t))) p
    let errX : ℝ → ℝ := fun dx ↦ α * errX2 dx - β 0 * errX1 dx
    let errY : ℝ → ℝ := fun dy ↦ α * errY2 dy - β 1 * errY1 dy
    (errTime =O[𝓝[>] 0] id) ∧ (errX1 =O[𝓝[>] 0] fun h ↦ h ^ 2) ∧
      (errX2 =O[𝓝[>] 0] fun h ↦ h ^ 2) ∧ (errY1 =O[𝓝[>] 0] fun h ↦ h ^ 2) ∧
      (errY2 =O[𝓝[>] 0] fun h ↦ h ^ 2) ∧ (errX =O[𝓝[>] 0] fun h ↦ h ^ 2) ∧
      (errY =O[𝓝[>] 0] fun h ↦ h ^ 2) ∧
      ∀ dt dx dy : ℝ,
        ((u (p, t + dt) - u (p, t)) / dt -
            (α * ((u (p + dx • e0, t) - 2 * u (p, t) + u (p - dx • e0, t)) / dx ^ 2 +
                (u (p + dy • e1, t) - 2 * u (p, t) + u (p - dy • e1, t)) / dy ^ 2) -
              (β 0 * ((u (p + dx • e0, t) - u (p - dx • e0, t)) / (2 * dx)) +
                β 1 * ((u (p + dy • e1, t) - u (p - dy • e1, t)) / (2 * dy))) +
              ν * u (p, t))) -
          (deriv (fun s ↦ u (p, s)) t - cdrsOp α β ν u p t) =
            errTime dt - errX dx - errY dy := by
  intro e0 e1 errTime errX1 errX2 errY1 errY2 errX errY
  have hu2 : ContDiffAt ℝ 2 (fun q ↦ u (q, t)) p := hu_space.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 (fun q ↦ u (q, t)) p := hu_space.of_le (by norm_num)
  have herrX1 : errX1 =O[𝓝[>] 0] fun h ↦ h ^ 2 := dirCenteredFirst_isBigO 0 hu3
  have herrY1 : errY1 =O[𝓝[>] 0] fun h ↦ h ^ 2 := dirCenteredFirst_isBigO 1 hu3
  have herrX2 : errX2 =O[𝓝[>] 0] fun h ↦ h ^ 2 := dirCenteredSecond_isBigO 0 hu_space
  have herrY2 : errY2 =O[𝓝[>] 0] fun h ↦ h ^ 2 := dirCenteredSecond_isBigO 1 hu_space
  refine ⟨forwardDiff_sub_deriv_isBigO hu_time, herrX1, herrX2, herrY1, herrY2,
    (herrX2.const_mul_left α).sub (herrX1.const_mul_left (β 0)),
    (herrY2.const_mul_left α).sub (herrY1.const_mul_left (β 1)), fun dt dx dy ↦ ?_⟩
  rw [cdrsOp_eq_second_partialDeriv hu2]
  dsimp only [errTime, errX, errY, errX1, errX2, errY1, errY2]; ring

/-! ### 2. Stability Analysis, Erratum 4 Counterexamples, and CFL Positivity -/

/-- Fourier amplification factor `G(θ_x, θ_y)` of the 5-point explicit CDRS stencil. -/
@[expose] def ampFactor (rX rY cX cY nuDt thX thY : ℝ) : ℂ :=
  ((1 + nuDt - 2 * rX * (1 - Real.cos thX) - 2 * rY * (1 - Real.cos thY) : ℝ) : ℂ) -
    Complex.I * ((2 * cX * Real.sin thX + 2 * cY * Real.sin thY : ℝ) : ℂ)

theorem ampFactor_def :
    ampFactor = fun rX rY cX cY nuDt thX thY ↦
      ((1 + nuDt - 2 * rX * (1 - Real.cos thX) - 2 * rY * (1 - Real.cos thY) : ℝ) : ℂ) -
        Complex.I * ((2 * cX * Real.sin thX + 2 * cY * Real.sin thY : ℝ) : ℂ) := rfl

@[simp] theorem ampFactor_apply (rX rY cX cY nuDt thX thY : ℝ) :
    ampFactor rX rY cX cY nuDt thX thY =
      ((1 + nuDt - 2 * rX * (1 - Real.cos thX) - 2 * rY * (1 - Real.cos thY) : ℝ) : ℂ) -
        Complex.I * ((2 * cX * Real.sin thX + 2 * cY * Real.sin thY : ℝ) : ℂ) := rfl

/-- Applying `(ζ_1..ζ_5)` to `(i, j) ↦ exp (I * (i θ_x + j θ_y))` scales the mode by
`ampFactor rX rY cX cY nuDt θ_x θ_y`. -/
theorem updateStencil_exp_mode_eq (rX rY cX cY nuDt thX thY : ℝ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    let mode : ℕ → ℕ → ℂ := fun a b ↦
      Complex.exp (Complex.I * (((a : ℝ) * thX + (b : ℝ) * thY : ℝ) : ℂ))
    ((rX - cX : ℝ) : ℂ) * mode (i + 1) j + ((rY - cY : ℝ) : ℂ) * mode i (j + 1) +
        ((1 + nuDt - 2 * rX - 2 * rY : ℝ) : ℂ) * mode i j +
        ((rX + cX : ℝ) : ℂ) * mode (i - 1) j + ((rY + cY : ℝ) : ℂ) * mode i (j - 1) =
      ampFactor rX rY cX cY nuDt thX thY * mode i j := by
  intro mode
  have hmx_p : mode (i + 1) j = Complex.exp (Complex.I * (thX : ℂ)) * mode i j := by
    simp only [mode, Nat.cast_add, Nat.cast_one]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmx_m : mode (i - 1) j = Complex.exp (Complex.I * ((-thX : ℝ) : ℂ)) * mode i j := by
    simp only [mode, Nat.cast_sub hi, Nat.cast_one]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmy_p : mode i (j + 1) = Complex.exp (Complex.I * (thY : ℂ)) * mode i j := by
    simp only [mode, Nat.cast_add, Nat.cast_one]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmy_m : mode i (j - 1) = Complex.exp (Complex.I * ((-thY : ℝ) : ℂ)) * mode i j := by
    simp only [mode, Nat.cast_sub hj, Nat.cast_one]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_p : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := fun θ ↦ by
    rw [mul_comm, Complex.exp_mul_I]; simp
  have hexp_m : ∀ θ : ℝ, Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := fun θ ↦ by
    rw [hexp_p (-θ)]; simp [Real.cos_neg, Real.sin_neg]; ring
  rw [hmx_p, hmx_m, hmy_p, hmy_m, hexp_p thX, hexp_m thX, hexp_p thY, hexp_m thY,
    ampFactor_apply]
  push_cast; ring

/-- Literal stability condition `\eqref{cond_est}` (`Paper_GUDRDT_5NOV2025.tex:915–918`). -/
@[expose] def paperCondEst (L : ThermalLayer) (dt dx dy : ℝ) : Prop :=
  cX (L.beta 0) dt dx ^ 2 < 2 * rX L.alpha dt dx ∧ 2 * rX L.alpha dt dx < 1 ∧
  cY (L.beta 1) dt dy ^ 2 < 2 * rY L.alpha dt dy ∧ 2 * rY L.alpha dt dy < 1

theorem paperCondEst_def (L : ThermalLayer) (dt dx dy : ℝ) :
    paperCondEst L dt dx dy =
      (cX (L.beta 0) dt dx ^ 2 < 2 * rX L.alpha dt dx ∧ 2 * rX L.alpha dt dx < 1 ∧
        cY (L.beta 1) dt dy ^ 2 < 2 * rY L.alpha dt dy ∧ 2 * rY L.alpha dt dy < 1) := rfl

theorem paperCondEst_iff (L : ThermalLayer) (dt dx dy : ℝ) :
    paperCondEst L dt dx dy ↔
      cX (L.beta 0) dt dx ^ 2 < 2 * rX L.alpha dt dx ∧ 2 * rX L.alpha dt dx < 1 ∧
        cY (L.beta 1) dt dy ^ 2 < 2 * rY L.alpha dt dy ∧ 2 * rY L.alpha dt dy < 1 := Iff.rfl

/-- **Erratum 4a (Advection counterexample to `\eqref{cond_est}`)**: `ν = 0`, `β^y = 0`,
`r_x = 1/4`, `c_x = 1/2` satisfies `\eqref{cond_est}` (`1/4 < 1/2 < 1`), yet
`‖G(π/2, 0)‖ = √5 / 2 > 1`. -/
theorem erratum_cond_est_advection_unstable :
    ∃ (L : ThermalLayer) (dt dx dy : ℝ),
      0 < dt ∧ 0 < dx ∧ 0 < dy ∧ L.nu = 0 ∧ 0 ≤ L.beta 0 ∧ 0 ≤ L.beta 1 ∧
        paperCondEst L dt dx dy ∧
        1 < ‖ampFactor (rX L.alpha dt dx) (rY L.alpha dt dy)
          (cX (L.beta 0) dt dx) (cY (L.beta 1) dt dy) (L.nu * dt) (Real.pi / 2) 0‖ := by
  let L : ThermalLayer :=
    { alpha := 1, kappa := 1, rho := 1, cHeat := 1, nu := 0, beta := pt 4 0
      alpha_pos := one_pos, kappa_pos := one_pos, rho_pos := one_pos, cHeat_pos := one_pos
      diffusivity_eq := by norm_num }
  refine ⟨L, 1 / 4, 1, 1, by norm_num, by norm_num, by norm_num, rfl,
    by norm_num [L], by norm_num [L], ?_, ?_⟩
  · rw [paperCondEst_iff]; simp only [L, rX_apply, rY_apply, cX_apply, cY_apply, pt_zero, pt_one]
    norm_num
  · have hamp : ampFactor (rX L.alpha (1 / 4) 1) (rY L.alpha (1 / 4) 1)
        (cX (L.beta 0) (1 / 4) 1) (cY (L.beta 1) (1 / 4) 1) (L.nu * (1 / 4))
        (Real.pi / 2) 0 = ((1 / 2 : ℝ) : ℂ) - Complex.I := by
      simp only [L, ampFactor_apply, rX_apply, rY_apply, cX_apply, cY_apply, pt_zero, pt_one,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
      push_cast; ring
    rw [hamp]
    have hsq : (1 : ℝ) < ‖((1 / 2 : ℝ) : ℂ) - Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (((1 / 2 : ℝ) : ℂ) - Complex.I)]

/-- **Erratum 4b (2D diffusion counterexample to `\eqref{cond_est}`)**: `ν = 0`, `β = 0`,
`r_x = r_y = 2/5` satisfies `\eqref{cond_est}` (`4/5 < 1`), yet `‖G(π, π)‖ = 11/5 > 1`. -/
theorem erratum_cond_est_2d_diffusion_unstable :
    ∃ (L : ThermalLayer) (dt dx dy : ℝ),
      0 < dt ∧ 0 < dx ∧ 0 < dy ∧ L.nu = 0 ∧ L.beta = 0 ∧ paperCondEst L dt dx dy ∧
        1 < ‖ampFactor (rX L.alpha dt dx) (rY L.alpha dt dy)
          (cX (L.beta 0) dt dx) (cY (L.beta 1) dt dy) (L.nu * dt) Real.pi Real.pi‖ := by
  let L : ThermalLayer :=
    { alpha := 1, kappa := 1, rho := 1, cHeat := 1, nu := 0, beta := 0
      alpha_pos := one_pos, kappa_pos := one_pos, rho_pos := one_pos, cHeat_pos := one_pos
      diffusivity_eq := by norm_num }
  refine ⟨L, 2 / 5, 1, 1, by norm_num, by norm_num, by norm_num, rfl, rfl, ?_, ?_⟩
  · rw [paperCondEst_iff]; simp only [L, rX_apply, rY_apply, cX_apply, cY_apply, PiLp.zero_apply]
    norm_num
  · have hamp : ampFactor (rX L.alpha (2 / 5) 1) (rY L.alpha (2 / 5) 1)
        (cX (L.beta 0) (2 / 5) 1) (cY (L.beta 1) (2 / 5) 1) (L.nu * (2 / 5))
        Real.pi Real.pi = ((-11 / 5 : ℝ) : ℂ) := by
      simp only [L, ampFactor_apply, rX_apply, rY_apply, cX_apply, cY_apply, PiLp.zero_apply,
        Real.cos_pi, Real.sin_pi]
      push_cast; ring
    rw [hamp, Complex.norm_real, Real.norm_eq_abs]; norm_num

private lemma ampFactor_normSq (rX rY cX cY nuDt thX thY : ℝ) :
    ‖ampFactor rX rY cX cY nuDt thX thY‖ ^ 2 =
      (1 + nuDt - 2 * rX * (1 - Real.cos thX) - 2 * rY * (1 - Real.cos thY)) ^ 2 +
        (2 * cX * Real.sin thX + 2 * cY * Real.sin thY) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ampFactor_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma tendsto_sin_mul_div (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sin (t * a) / t) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (t * a)) a 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * a) a 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const a
    have hcomp := (Real.hasDerivAt_sin (0 * a)).comp 0 hlin
    simp only [zero_mul, Real.cos_zero, one_mul] at hcomp
    exact hcomp
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))).congr'
      (Eventually.of_forall fun t ↦ ?_)
  simp [slope, div_eq_inv_mul]

/-- Sharp 2D von Neumann stability equivalence for the advection-diffusion stencil (`ν = 0`):
`‖G(θ_x, θ_y)‖ ≤ 1` for all `(θ_x, θ_y)` iff `r_x + r_y ≤ 1/2` and
`c_x^2 / r_x + c_y^2 / r_y ≤ 1/2`. -/
theorem vonNeumann_stable_iff {rX rY cX cY : ℝ} (hrX : 0 < rX) (hrY : 0 < rY) :
    (∀ thX thY : ℝ, ‖ampFactor rX rY cX cY 0 thX thY‖ ≤ 1) ↔
      (rX + rY ≤ 1 / 2 ∧ cX ^ 2 / rX + cY ^ 2 / rY ≤ 1 / 2) := by
  constructor
  · intro hstab
    have hpi : ‖ampFactor rX rY cX cY 0 Real.pi Real.pi‖ ≤ 1 := hstab Real.pi Real.pi
    have h1 : rX + rY ≤ 1 / 2 := by
      have hamp : ampFactor rX rY cX cY 0 Real.pi Real.pi = ((1 - 4 * rX - 4 * rY : ℝ) : ℂ) := by
        simp only [ampFactor_apply, Real.cos_pi, Real.sin_pi]; push_cast; ring
      rw [hamp, Complex.norm_real, Real.norm_eq_abs] at hpi
      linarith [(abs_le.mp hpi).1]
    refine ⟨h1, ?_⟩
    set α : ℝ := cX / rX; set β : ℝ := cY / rY; set S : ℝ := cX ^ 2 / rX + cY ^ 2 / rY
    let q : ℝ → ℝ := fun t ↦ (‖ampFactor rX rY cX cY 0 (t * α) (t * β)‖ ^ 2 - 1) / t ^ 2
    have hq_nonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t _
      have hbd := hstab (t * α) (t * β)
      have hsq : ‖ampFactor rX rY cX cY 0 (t * α) (t * β)‖ ^ 2 - 1 ≤ 0 := by
        nlinarith [norm_nonneg (ampFactor rX rY cX cY 0 (t * α) (t * β))]
      exact div_nonpos_of_nonpos_of_nonneg hsq (sq_nonneg t)
    have hcos_id : ∀ x t : ℝ, 1 - Real.cos (t * x) = 2 * Real.sin (t * (x / 2)) ^ 2 :=
      fun x t ↦ by
        rw [show t * x = 2 * (t * (x / 2)) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (t * (x / 2))]
    have hlimA : Tendsto (fun t : ℝ ↦
        (2 * rX * (1 - Real.cos (t * α)) + 2 * rY * (1 - Real.cos (t * β))) / t ^ 2)
        (𝓝[>] 0) (𝓝 (rX * α ^ 2 + rY * β ^ 2)) := by
      rw [show (fun t : ℝ ↦
          (2 * rX * (1 - Real.cos (t * α)) + 2 * rY * (1 - Real.cos (t * β))) / t ^ 2) =
          fun t ↦ 4 * rX * (Real.sin (t * (α / 2)) / t) ^ 2 +
            4 * rY * (Real.sin (t * (β / 2)) / t) ^ 2 by ext t; rw [hcos_id, hcos_id]; ring]
      convert (((tendsto_sin_mul_div (α / 2)).pow 2).const_mul (4 * rX)).add
        (((tendsto_sin_mul_div (β / 2)).pow 2).const_mul (4 * rY)) using 2; ring
    have hlimB : Tendsto (fun t : ℝ ↦
        ((2 * cX * Real.sin (t * α) + 2 * cY * Real.sin (t * β)) / t) ^ 2)
        (𝓝[>] 0) (𝓝 ((2 * cX * α + 2 * cY * β) ^ 2)) := by
      rw [show (fun t : ℝ ↦
          ((2 * cX * Real.sin (t * α) + 2 * cY * Real.sin (t * β)) / t) ^ 2) =
          fun t ↦ (2 * cX * (Real.sin (t * α) / t) + 2 * cY * (Real.sin (t * β) / t)) ^ 2 by
        ext t; ring]
      exact (((tendsto_sin_mul_div α).const_mul (2 * cX)).add
        ((tendsto_sin_mul_div β).const_mul (2 * cY))).pow 2
    have hlimA2 : Tendsto (fun t : ℝ ↦ t ^ 2 *
        ((2 * rX * (1 - Real.cos (t * α)) + 2 * rY * (1 - Real.cos (t * β))) / t ^ 2) ^ 2)
        (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h0.mul (hlimA.pow 2)
    have hq_lim : Tendsto q (𝓝[>] 0)
        (𝓝 (-2 * (rX * α ^ 2 + rY * β ^ 2) + 0 + (2 * cX * α + 2 * cY * β) ^ 2)) := by
      refine (((hlimA.const_mul (-2)).add hlimA2).add hlimB).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [q]; rw [ampFactor_normSq]; field_simp [ht.ne']; ring
    have hle0 := le_of_tendsto hq_lim hq_nonpos
    have hS1 : rX * α ^ 2 + rY * β ^ 2 = S := by
      dsimp only [α, β, S]; field_simp [hrX.ne', hrY.ne']
    have hS2 : cX * α + cY * β = S := by
      dsimp only [α, β, S]; field_simp [hrX.ne', hrY.ne']
    have hS_eq : -2 * S + 4 * S ^ 2 ≤ 0 := by
      have : (2 * cX * α + 2 * cY * β) ^ 2 = 4 * (cX * α + cY * β) ^ 2 := by ring
      rw [hS1, this, hS2, add_zero] at hle0; exact hle0
    rcases (add_nonneg (div_nonneg (sq_nonneg cX) hrX.le)
        (div_nonneg (sq_nonneg cY) hrY.le)).eq_or_lt with h0 | hpos
    · dsimp only [S]; rw [← h0]; norm_num
    · nlinarith
  · rintro ⟨hrSum, hcSum⟩ thX thY
    let u : ℝ := Real.sin (thX / 2) ^ 2; let v : ℝ := Real.sin (thY / 2) ^ 2
    have hcos_half : ∀ θ : ℝ, 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := fun θ ↦ by
      nth_rw 1 [show θ = 2 * (θ / 2) by ring]
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin_sq : ∀ θ : ℝ, Real.sin θ ^ 2 =
        4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := fun θ ↦ by
      have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        nth_rw 1 [show θ = 2 * (θ / 2) by ring]
        exact Real.sin_two_mul (θ / 2)
      rw [hs, mul_pow, mul_pow, show Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]]
      ring
    have hcs1 : (cX * Real.sin thX + cY * Real.sin thY) ^ 2 ≤
        (cX ^ 2 / rX + cY ^ 2 / rY) * (rX * Real.sin thX ^ 2 + rY * Real.sin thY ^ 2) := by
      have hdiff : (cX ^ 2 / rX + cY ^ 2 / rY) * (rX * Real.sin thX ^ 2 + rY * Real.sin thY ^ 2) -
          (cX * Real.sin thX + cY * Real.sin thY) ^ 2 =
          (cX * rY * Real.sin thY - cY * rX * Real.sin thX) ^ 2 / (rX * rY) := by
        field_simp [hrX.ne', hrY.ne']; ring
      linarith [div_nonneg (sq_nonneg (cX * rY * Real.sin thY - cY * rX * Real.sin thX))
        (mul_pos hrX hrY).le]
    have hcs2 : (rX * u + rY * v) ^ 2 ≤ (rX + rY) * (rX * u ^ 2 + rY * v ^ 2) := by
      have hdiff : (rX + rY) * (rX * u ^ 2 + rY * v ^ 2) - (rX * u + rY * v) ^ 2 =
          rX * rY * (u - v) ^ 2 := by ring
      nlinarith [mul_pos hrX hrY, sq_nonneg (u - v)]
    have hB_bd : (2 * cX * Real.sin thX + 2 * cY * Real.sin thY) ^ 2 ≤
        8 * (rX * u * (1 - u) + rY * v * (1 - v)) := by
      have hnn : 0 ≤ rX * Real.sin thX ^ 2 + rY * Real.sin thY ^ 2 := by positivity
      calc (2 * cX * Real.sin thX + 2 * cY * Real.sin thY) ^ 2
          = 4 * (cX * Real.sin thX + cY * Real.sin thY) ^ 2 := by ring
        _ ≤ 4 * ((cX ^ 2 / rX + cY ^ 2 / rY) *
              (rX * Real.sin thX ^ 2 + rY * Real.sin thY ^ 2)) := by linarith
        _ ≤ 4 * ((1 / 2) * (rX * Real.sin thX ^ 2 + rY * Real.sin thY ^ 2)) := by gcongr
        _ = 8 * (rX * u * (1 - u) + rY * v * (1 - v)) := by
            rw [hsin_sq thX, hsin_sq thY]; dsimp only [u, v]; ring
    have hA_bd : (rX * u + rY * v) ^ 2 ≤ (1 / 2) * (rX * u ^ 2 + rY * v ^ 2) :=
      hcs2.trans (mul_le_mul_of_nonneg_right hrSum (by positivity))
    have hsq1 : ‖ampFactor rX rY cX cY 0 thX thY‖ ^ 2 ≤ 1 := by
      rw [ampFactor_normSq, hcos_half thX, hcos_half thY]
      dsimp only [u, v] at hA_bd hB_bd; nlinarith
    nlinarith [norm_nonneg (ampFactor rX rY cX cY 0 thX thY)]

/-- With reaction term `ν Δt`, sharp 2D advection-diffusion stability implies
`‖G(θ_x, θ_y)‖ ≤ 1 + |ν Δt|` for all `(θ_x, θ_y)`. -/
theorem vonNeumann_reaction_bound {rX rY cX cY : ℝ} (nuDt : ℝ) (hrX : 0 < rX) (hrY : 0 < rY)
    (hrSum : rX + rY ≤ 1 / 2) (hcSum : cX ^ 2 / rX + cY ^ 2 / rY ≤ 1 / 2) (thX thY : ℝ) :
    ‖ampFactor rX rY cX cY nuDt thX thY‖ ≤ 1 + |nuDt| := by
  have heq :
      ampFactor rX rY cX cY nuDt thX thY = ampFactor rX rY cX cY 0 thX thY + (nuDt : ℂ) := by
    simp only [ampFactor_apply]; push_cast; ring
  rw [heq]
  have h0 := (vonNeumann_stable_iff hrX hrY).mpr ⟨hrSum, hcSum⟩ thX thY
  have hnu : ‖(nuDt : ℂ)‖ = |nuDt| := by rw [Complex.norm_real, Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (by linarith)

/-- Under the CFL/positivity conditions `|c_x| ≤ r_x`, `|c_y| ≤ r_y`, and
`2 r_x + 2 r_y - ν Δt ≤ 1`, all 5 stencil weights `ζ_1..ζ_5` are nonnegative and sum to
`1 + ν Δt`. -/
theorem zeta_weights_nonneg_of_cfl {rX rY cX cY nuDt : ℝ}
    (hx : |cX| ≤ rX) (hy : |cY| ≤ rY) (hsum : 2 * rX + 2 * rY - nuDt ≤ 1) :
    0 ≤ rX - cX ∧ 0 ≤ rY - cY ∧ 0 ≤ 1 + nuDt - 2 * rX - 2 * rY ∧
      0 ≤ rX + cX ∧ 0 ≤ rY + cY ∧
      (rX - cX) + (rY - cY) + (1 + nuDt - 2 * rX - 2 * rY) + (rX + cX) + (rY + cY) =
        1 + nuDt := by
  have hax := abs_le.mp hx; have hay := abs_le.mp hy
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by ring⟩

/-- Nonnegativity preservation and discrete max-norm bound for a nonnegative 5-point stencil
summing to `1 + ν Δt`. -/
theorem discrete_interior_max_bound {z1 z2 z3 z4 z5 nuDt uE uN uC uW uS p M : ℝ}
    (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hzsum : z1 + z2 + z3 + z4 + z5 = 1 + nuDt) :
    (0 ≤ uE → 0 ≤ uN → 0 ≤ uC → 0 ≤ uW → 0 ≤ uS → 0 ≤ p →
      0 ≤ z1 * uE + z2 * uN + z3 * uC + z4 * uW + z5 * uS + p) ∧
    (|uE| ≤ M → |uN| ≤ M → |uC| ≤ M → |uW| ≤ M → |uS| ≤ M →
      |z1 * uE + z2 * uN + z3 * uC + z4 * uW + z5 * uS + p| ≤ (1 + nuDt) * M + |p|) := by
  refine ⟨fun hE hN hC hW hS hp ↦ by positivity, fun hE hN hC hW hS ↦ ?_⟩
  have h1 : |z1 * uE + z2 * uN + z3 * uC + z4 * uW + z5 * uS + p| ≤
      |z1 * uE| + |z2 * uN| + |z3 * uC| + |z4 * uW| + |z5 * uS| + |p| := by
    have t1 := abs_add_le (z1 * uE + z2 * uN + z3 * uC + z4 * uW + z5 * uS) p
    have t2 := abs_add_le (z1 * uE + z2 * uN + z3 * uC + z4 * uW) (z5 * uS)
    have t3 := abs_add_le (z1 * uE + z2 * uN + z3 * uC) (z4 * uW)
    have t4 := abs_add_le (z1 * uE + z2 * uN) (z3 * uC)
    have t5 := abs_add_le (z1 * uE) (z2 * uN)
    linarith
  simp only [abs_mul, abs_of_nonneg hz1, abs_of_nonneg hz2, abs_of_nonneg hz3,
    abs_of_nonneg hz4, abs_of_nonneg hz5] at h1
  calc |z1 * uE + z2 * uN + z3 * uC + z4 * uW + z5 * uS + p|
      ≤ z1 * |uE| + z2 * |uN| + z3 * |uC| + z4 * |uW| + z5 * |uS| + |p| := h1
    _ ≤ z1 * M + z2 * M + z3 * M + z4 * M + z5 * M + |p| := by gcongr
    _ = (z1 + z2 + z3 + z4 + z5) * M + |p| := by ring
    _ = (1 + nuDt) * M + |p| := by rw [hzsum]

/-- Under the layer-1 and layer-2 CFL/positivity conditions, every interior stencil weight of
`c := mkFDMCoeffs L1 L2 bc dx dy dt` is nonnegative and the layer sums equal `1 + L₁.nu * dt` and
`1 + L₂.nu * dt`. -/
theorem mkFDMCoeffs_zeta_weights_nonneg_of_cfl (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (dx dy dt : ℝ)
    (hcfl1 : |cX (L1.beta 0) dt dx| ≤ rX L1.alpha dt dx ∧
      |cY (L1.beta 1) dt dy| ≤ rY L1.alpha dt dy ∧
      2 * rX L1.alpha dt dx + 2 * rY L1.alpha dt dy - L1.nu * dt ≤ 1)
    (hcfl2 : |cX (L2.beta 0) dt dx| ≤ rX L2.alpha dt dx ∧
      |cY (L2.beta 1) dt dy| ≤ rY L2.alpha dt dy ∧
      2 * rX L2.alpha dt dx + 2 * rY L2.alpha dt dy - L2.nu * dt ≤ 1) :
    let c := mkFDMCoeffs L1 L2 bc dx dy dt
    0 ≤ c.zeta11 ∧ 0 ≤ c.zeta12 ∧ 0 ≤ c.zeta13 ∧ 0 ≤ c.zeta14 ∧ 0 ≤ c.zeta15 ∧
      c.zeta11 + c.zeta12 + c.zeta13 + c.zeta14 + c.zeta15 = 1 + L1.nu * dt ∧
    0 ≤ c.zeta21 ∧ 0 ≤ c.zeta22 ∧ 0 ≤ c.zeta23 ∧ 0 ≤ c.zeta24 ∧ 0 ≤ c.zeta25 ∧
      c.zeta21 + c.zeta22 + c.zeta23 + c.zeta24 + c.zeta25 = 1 + L2.nu * dt := by
  intro c
  obtain ⟨h11, h12, h13, h14, h15, hs1⟩ :=
    zeta_weights_nonneg_of_cfl hcfl1.1 hcfl1.2.1 hcfl1.2.2
  obtain ⟨h21, h22, h23, h24, h25, hs2⟩ :=
    zeta_weights_nonneg_of_cfl hcfl2.1 hcfl2.2.1 hcfl2.2.2
  exact ⟨h11, h12, h13, h14, h15, hs1, h21, h22, h23, h24, h25, hs2⟩

/-- Direct interior nonnegativity preservation and max-norm stability bound for any bilayer solution
`(U1, U2)` of `IsUpdateFormFDMScheme G (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt)` under the layer CFL
conditions. -/
theorem isUpdateFormFDMScheme_interior_nonneg_and_max_bound (G : FDMGrid)
    (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (s1 s2 : ℕ → ℕ → ℕ → ℝ) (T10 T20 : ℕ → ℕ → ℝ) (U1 U2 : ℕ → ℕ → ℕ → ℝ)
    (hupd : IsUpdateFormFDMScheme G (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt)
      s1 s2 T10 T20 U1 U2)
    (hcfl1 : |cX (L1.beta 0) G.dt G.dx| ≤ rX L1.alpha G.dt G.dx ∧
      |cY (L1.beta 1) G.dt G.dy| ≤ rY L1.alpha G.dt G.dy ∧
      2 * rX L1.alpha G.dt G.dx + 2 * rY L1.alpha G.dt G.dy - L1.nu * G.dt ≤ 1)
    (hcfl2 : |cX (L2.beta 0) G.dt G.dx| ≤ rX L2.alpha G.dt G.dx ∧
      |cY (L2.beta 1) G.dt G.dy| ≤ rY L2.alpha G.dt G.dy ∧
      2 * rX L2.alpha G.dt G.dx + 2 * rY L2.alpha G.dt G.dy - L2.nu * G.dt ≤ 1) :
    (∀ i, 1 ≤ i → i < G.nx1 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
      (0 ≤ U1 (i + 1) j k → 0 ≤ U1 i (j + 1) k → 0 ≤ U1 i j k →
        0 ≤ U1 (i - 1) j k → 0 ≤ U1 i (j - 1) k → 0 ≤ s1 i j k →
        0 ≤ U1 i j (k + 1)) ∧
      ∀ M : ℝ, |U1 (i + 1) j k| ≤ M → |U1 i (j + 1) k| ≤ M → |U1 i j k| ≤ M →
        |U1 (i - 1) j k| ≤ M → |U1 i (j - 1) k| ≤ M →
        |U1 i j (k + 1)| ≤ (1 + L1.nu * G.dt) * M + |s1 i j k * G.dt|) ∧
    (∀ i, G.nx1 < i → i < G.nx2 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
      (0 ≤ U2 (i + 1) j k → 0 ≤ U2 i (j + 1) k → 0 ≤ U2 i j k →
        0 ≤ U2 (i - 1) j k → 0 ≤ U2 i (j - 1) k → 0 ≤ s2 i j k →
        0 ≤ U2 i j (k + 1)) ∧
      ∀ M : ℝ, |U2 (i + 1) j k| ≤ M → |U2 i (j + 1) k| ≤ M → |U2 i j k| ≤ M →
        |U2 (i - 1) j k| ≤ M → |U2 i (j - 1) k| ≤ M →
        |U2 i j (k + 1)| ≤ (1 + L2.nu * G.dt) * M + |s2 i j k * G.dt|) := by
  obtain ⟨h11, h12, h13, h14, h15, hs1, h21, h22, h23, h24, h25, hs2⟩ :=
    mkFDMCoeffs_zeta_weights_nonneg_of_cfl L1 L2 bc G.dx G.dy G.dt hcfl1 hcfl2
  rw [isUpdateFormFDMScheme_iff] at hupd
  refine ⟨fun i hi1 hi2 j hj1 hj2 k hk ↦ ?_, fun i hi1 hi2 j hj1 hj2 k hk ↦ ?_⟩
  · have hb := discrete_interior_max_bound h11 h12 h13 h14 h15 hs1
      (uE := U1 (i + 1) j k) (uN := U1 i (j + 1) k) (uC := U1 i j k)
      (uW := U1 (i - 1) j k) (uS := U1 i (j - 1) k) (p := s1 i j k * G.dt) (M := 0)
    rw [hupd.1 i hi1 hi2 j hj1 hj2 k hk]
    refine ⟨fun hE hN hC hW hS hs ↦ hb.1 hE hN hC hW hS (mul_nonneg hs G.dt_pos.le),
      fun M hE hN hC hW hS ↦ (discrete_interior_max_bound h11 h12 h13 h14 h15 hs1
        (uE := U1 (i + 1) j k) (uN := U1 i (j + 1) k) (uC := U1 i j k)
        (uW := U1 (i - 1) j k) (uS := U1 i (j - 1) k) (p := s1 i j k * G.dt)
        (M := M)).2 hE hN hC hW hS⟩
  · have hb := discrete_interior_max_bound h21 h22 h23 h24 h25 hs2
      (uE := U2 (i + 1) j k) (uN := U2 i (j + 1) k) (uC := U2 i j k)
      (uW := U2 (i - 1) j k) (uS := U2 i (j - 1) k) (p := s2 i j k * G.dt) (M := 0)
    rw [hupd.2.1 i hi1 hi2 j hj1 hj2 k hk]
    refine ⟨fun hE hN hC hW hS hs ↦ hb.1 hE hN hC hW hS (mul_nonneg hs G.dt_pos.le),
      fun M hE hN hC hW hS ↦ (discrete_interior_max_bound h21 h22 h23 h24 h25 hs2
        (uE := U2 (i + 1) j k) (uN := U2 i (j + 1) k) (uC := U2 i j k)
        (uW := U2 (i - 1) j k) (uS := U2 i (j - 1) k) (p := s2 i j k * G.dt)
        (M := M)).2 hE hN hC hW hS⟩

end Papers.arxiv_2511_07453
