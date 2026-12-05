module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divyansh Agrawal, Nisha Singhal, "𝑑-plane
   transform: Unique and non-unique continuation", arXiv:2502.07249,
   https://arxiv.org/abs/2502.07249, DOI: https://doi.org/10.1090/proc/17262. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.DPlane
public import PaperLib.Analysis.RadonTransform.DPlaneNormal
public import PaperLib.Analysis.RadonTransform.HyperplaneSlice

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Inversion

/-!
# Polyharmonic Riesz-Potential Inversion and Non-Unique Continuation for Normal Operators

Formalizes the polyharmonic Riesz-potential inversion proof of non-unique continuation for the
even-dimensional $d$-plane normal operator (`\label{lucp-nd}`, Section 4.1) and the global
uniqueness remark for unbounded domains meeting all $d$-planes (Remark 2.4) from Divyansh Agrawal
and Nisha Singhal, *d-plane transform: unique and non-unique continuation* (`arXiv:2502.07249`),
under standard Lean axioms:

1. **Polyharmonic Riesz-potential inversion** (`dPlaneNormal_negLaplacian_iterate_eq`): for
   $0 < d < n$ even ($d = 2k$) and $u \in C_c^\infty(\mathbb{R}^n)$, establishes
   $\mathcal{N}_d((-\Delta)^k u)(x) = \frac{2^d \pi^{d/2} \Gamma(n/2)}{\Gamma((n - d)/2)} u(x)$.
2. **Failure of unique continuation for the normal operator** (`\label{lucp-nd}`,
   `exists_dPlaneNormal_counterexample_of_even_via_laplacian`): for even $0 < d < n$ and any
   bounded open $U \subset \mathbb{R}^n$, constructs a nontrivial $f = (-\Delta)^{d/2} u \in
   C_c^\infty(\mathbb{R}^n)$ vanishing on $U$ with $\mathcal{N}_d f|_U = 0$.
3. **Global uniqueness when $U$ meets all $d$-planes** (Remark 2.4,
   `eq_zero_of_dPlaneTransform_eq_zero_of_forall_meets` and
   `coordinateHyperplanesNbhd_meets_all_dPlanes`): exhibits an open neighborhood of the coordinate
   hyperplanes meeting every affine $d$-plane ($d > 0$) and deduces global vanishing.
-/

@[expose] public section

namespace Papers.arxiv_2502_07249

open MeasureTheory InnerProductSpace Module Filter Topology Set intervalIntegral
open scoped ContDiff FourierTransform Real

section NormalOperatorCounterexample

/-- The negative Laplacian $(-\Delta u)(x) = -\sum_{i=1}^n \partial_i^2 u(x)$ on
$\mathbb{R}^n$. -/
noncomputable def negLaplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n,
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `negLaplacian`. -/
lemma negLaplacian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    negLaplacian u = fun x ↦ -∑ i : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
  rfl

private lemma contDiff_coordPartial {n : ℕ} (i : Fin n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_negLaplacian {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (negLaplacian u) :=
  (ContDiff.sum fun i _ ↦ contDiff_coordPartial i (contDiff_coordPartial i hu)).neg

private lemma contDiff_negLaplacian_iterate {n : ℕ} (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ ((negLaplacian^[k]) u) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_negLaplacian ih

private lemma coordPartial2_eq_zero_of_eventuallyEq_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hev : g =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ))) (i : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = 0 := by
  have hevi : (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono fun y hy ↦ by simp [hy]
  rw [hevi.fderiv_eq]
  simp

private lemma tsupport_negLaplacian_subset {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (negLaplacian u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  rw [Function.mem_support] at hx
  by_contra hnot
  have hev : u =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hnot
  apply hx
  simp [negLaplacian, coordPartial2_eq_zero_of_eventuallyEq_zero hev]

private lemma hasCompactSupport_negLaplacian_iterate {n : ℕ} (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport ((negLaplacian^[k]) u) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact HasCompactSupport.of_support_subset_isCompact ih.isCompact
      ((subset_tsupport _).trans (tsupport_negLaplacian_subset _))

private lemma negLaplacian_eq_zero_of_eqOn_open {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_zero : ∀ x ∈ U, u x = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    negLaplacian u x = 0 := by
  have hev : u =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := Filter.eventually_of_mem (hU.mem_nhds hx) hu_zero
  simp [negLaplacian, coordPartial2_eq_zero_of_eventuallyEq_zero hev]

private lemma negLaplacian_iterate_eq_zero_of_eqOn_open {n : ℕ} (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_zero : ∀ x ∈ U, u x = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    (negLaplacian^[k]) u x = 0 := by
  induction k generalizing x with
  | zero => exact hu_zero x hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact negLaplacian_eq_zero_of_eqOn_open hU (fun y hy ↦ ih hy) hx

/-- Smooth radial cutoff $\chi : \mathbb{R} \to \mathbb{R}$ vanishing on $(-\infty, 1]$, equal to
$1$ on $[2, \infty)$, and taking values in $[0, 1]$. -/
private noncomputable def smoothStep : ℝ → ℝ :=
  let hψ := exists_contDiff_tsupport_subset (s := Ioo (1 : ℝ) 2) (x := (3 / 2 : ℝ))
    (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  let ψ : ℝ → ℝ := Classical.choose hψ
  fun t ↦ (∫ s in (1 : ℝ)..2, ψ s)⁻¹ * ∫ s in (0 : ℝ)..t, ψ s

private lemma smoothStep_spec :
    ContDiff ℝ ∞ smoothStep ∧
    (∀ t : ℝ, t ≤ 1 → smoothStep t = 0) ∧
    (∀ t : ℝ, 2 ≤ t → smoothStep t = 1) ∧
    (∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1) := by
  let hψ := exists_contDiff_tsupport_subset (s := Ioo (1 : ℝ) 2) (x := (3 / 2 : ℝ))
    (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨hψ_supp, _, hψ_cd_top, hψ_range, hψ_mid⟩ := Classical.choose_spec hψ
  let ψ : ℝ → ℝ := Classical.choose hψ
  have hψ_nonneg : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦ (hψ_range ⟨s, rfl⟩).1
  have hψ_cd : ContDiff ℝ ∞ ψ := hψ_cd_top.of_le (by exact_mod_cast le_top)
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hψ_zero_out : ∀ s : ℝ, s ∉ Ioo (1 : ℝ) 2 → ψ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hs (hψ_supp hmem)
  let I₀ : ℝ := ∫ s in (1 : ℝ)..2, ψ s
  have hI₀_pos : 0 < I₀ :=
    intervalIntegral.integral_pos (by norm_num) hψ_cont.continuousOn
      (fun s _ ↦ hψ_nonneg s) ⟨3 / 2, by norm_num, by linarith⟩
  have hstep_eq : smoothStep = fun t ↦ I₀⁻¹ * ∫ s in (0 : ℝ)..t, ψ s := rfl
  have hcd : ContDiff ℝ ∞ smoothStep := by
    have hderiv_prim : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, ψ s) (ψ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable _ _)
        (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
    have hdiff : Differentiable ℝ smoothStep := fun t ↦
      ((hderiv_prim t).const_mul I₀⁻¹).differentiableAt
    have hderiv_eq : deriv smoothStep = fun t : ℝ ↦ I₀⁻¹ * ψ t := funext fun t ↦
      ((hderiv_prim t).const_mul I₀⁻¹).deriv
    rw [contDiff_infty_iff_deriv]
    exact ⟨hdiff, hderiv_eq ▸ (contDiff_const.mul hψ_cd)⟩
  have hzero_on : ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → (∫ s in a..b, ψ s) = 0 := fun a b ha hb ↦ by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [mem_uIcc] at hs
      refine hψ_zero_out s fun hmem ↦ ?_
      rcases hs with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> linarith [hmem.1],
      intervalIntegral.integral_zero]
  have hle1 : ∀ t : ℝ, t ≤ 1 → smoothStep t = 0 := fun t ht ↦ by
    rw [hstep_eq]; dsimp only; rw [hzero_on 0 t zero_le_one ht, mul_zero]
  have h01 : (∫ s in (0 : ℝ)..1, ψ s) = 0 := hzero_on 0 1 zero_le_one le_rfl
  have hge2 : ∀ t : ℝ, 2 ≤ t → smoothStep t = 1 := fun t ht ↦ by
    rw [hstep_eq]
    dsimp only
    have h2t : (∫ s in (2 : ℝ)..t, ψ s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        exact hψ_zero_out s fun hmem ↦ by linarith [hs.1, hmem.2],
        intervalIntegral.integral_zero]
    have hsplit : (∫ s in (0 : ℝ)..t, ψ s) =
        (∫ s in (0 : ℝ)..1, ψ s) + (∫ s in (1 : ℝ)..2, ψ s) + ∫ s in (2 : ℝ)..t, ψ s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hψ_cont.intervalIntegrable 0 1)
        (hψ_cont.intervalIntegrable 1 2),
        intervalIntegral.integral_add_adjacent_intervals (hψ_cont.intervalIntegrable 0 2)
        (hψ_cont.intervalIntegrable 2 t)]
    rw [hsplit, h01, h2t, zero_add, add_zero]
    exact inv_mul_cancel₀ hI₀_pos.ne'
  have hbnd : ∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := fun t ↦ by
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [hle1 t ht1]; exact ⟨le_refl 0, zero_le_one⟩
    · rcases le_or_gt 2 t with ht2 | ht2
      · rw [hge2 t ht2]; exact ⟨zero_le_one, le_refl 1⟩
      · rw [hstep_eq]
        have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ψ s :=
          intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hψ_nonneg s
        have hle : (∫ s in (0 : ℝ)..t, ψ s) ≤ I₀ := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hψ_cont.intervalIntegrable (μ := volume) 0 t)
            (hψ_cont.intervalIntegrable (μ := volume) t 2)
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals
            (hψ_cont.intervalIntegrable (μ := volume) 0 1)
            (hψ_cont.intervalIntegrable (μ := volume) 1 2)
          have hrem : 0 ≤ ∫ s in t..2, ψ s :=
            intervalIntegral.integral_nonneg ht2.le fun s _ ↦ hψ_nonneg s
          dsimp only [I₀]; linarith
        exact ⟨mul_nonneg (inv_nonneg.mpr hI₀_pos.le) hnonneg,
          (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hI₀_pos.le)).trans
            (inv_mul_cancel₀ hI₀_pos.ne').le⟩
  exact ⟨hcd, hle1, hge2, hbnd⟩

/-- Radial negative Laplacian formula for $g(y) = H(\|y\|)$ at $y \neq 0$:
$$(-\Delta g)(y) = -\left(H''(\|y\|) + \frac{n - 1}{\|y\|} H'(\|y\|)\right).$$ -/
private lemma negLaplacian_radial {n : ℕ} {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Ioi 0))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    negLaplacian (fun z ↦ H ‖z‖) y =
      -(iteratedDeriv 2 H ‖y‖ + ((n : ℝ) - 1) / ‖y‖ * deriv H ‖y‖) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
  have hH_at : ContDiffAt ℝ 2 H ‖y‖ := hH.contDiffAt (Ioi_mem_nhds hy_pos)
  have hH'_at : ContDiffAt ℝ 1 (deriv H) ‖y‖ :=
    (hH.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt (Ioi_mem_nhds hy_pos)
  have hcoord : ∀ i : Fin n,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ H ‖w‖) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
        iteratedDeriv 2 H ‖y‖ * ((y i) ^ 2 / ‖y‖ ^ 2) +
          deriv H ‖y‖ * ((‖y‖ ^ 2 - (y i) ^ 2) / ‖y‖ ^ 3) := fun i ↦ by
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let q : ℝ → ℝ := fun t ↦ ‖y‖ ^ 2 + 2 * t * y i + t ^ 2
    let r : ℝ → ℝ := fun t ↦ √(q t)
    have hinner_ei : ⟪y, ei⟫_ℝ = y i := by
      dsimp only [ei]
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    have hq_norm : ∀ t : ℝ, q t = ‖y + t • ei‖ ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, inner_smul_right, hinner_ei, norm_smul, hei_norm, mul_one,
        Real.norm_eq_abs, sq_abs]
      dsimp only [q]
      ring
    have hr_norm : ∀ t : ℝ, r t = ‖y + t • ei‖ := fun t ↦ by
      dsimp only [r]; rw [hq_norm t, Real.sqrt_sq (norm_nonneg _)]
    have hq_pos : ∀ t ∈ Ioo (-(‖y‖ / 2)) (‖y‖ / 2), 0 < q t := fun t ht ↦ by
      have htri : ‖y‖ - ‖t • ei‖ ≤ ‖y + t • ei‖ := by
        simpa using norm_sub_norm_le y (-(t • ei))
      rw [norm_smul, hei_norm, mul_one, Real.norm_eq_abs] at htri
      have habs : |t| < ‖y‖ / 2 := abs_lt.mpr ht
      rw [hq_norm t]
      exact sq_pos_of_pos (by linarith)
    have hr_deriv : ∀ t ∈ Ioo (-(‖y‖ / 2)) (‖y‖ / 2),
        HasDerivAt r ((y i + t) / r t) t := fun t ht ↦ by
      have hqd : HasDerivAt q (2 * (y i + t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ ‖y‖ ^ 2 + 2 * s * y i) (2 * y i) t := by
          simpa using ((hasDerivAt_id t).const_mul 2 |>.mul_const (y i)).const_add (‖y‖ ^ 2)
        convert h1.add (hasDerivAt_pow 2 t) using 1
        ring
      have hrd := hqd.sqrt (hq_pos t ht).ne'
      convert hrd using 1
      dsimp only [r]
      have hr_ne : √(q t) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos t ht)).ne'
      field_simp [hr_ne]
    have hg_cd : ContDiffAt ℝ 2 (fun z ↦ H ‖z‖) y :=
      hH_at.comp y (contDiffAt_norm ℝ hy)
    have hd1_line : ∀ t ∈ Ioo (-(‖y‖ / 2)) (‖y‖ / 2),
        fderiv ℝ (fun z ↦ H ‖z‖) (y + t • ei) ei = deriv H (r t) * ((y i + t) / r t) := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • ei) ei t := by
        simpa using ((hasDerivAt_id t).smul_const ei).const_add y
      have hzt : y + t • ei ≠ 0 := by
        intro hz0
        have hq0 := hq_norm t
        rw [hz0, norm_zero] at hq0
        linarith [hq_pos t ht]
      have hgt_diff : DifferentiableAt ℝ (fun z ↦ H ‖z‖) (y + t • ei) :=
        ((hH.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hzt))).comp _
          (contDiffAt_norm ℝ hzt)).differentiableAt (by simp)
      have hlhs := hgt_diff.hasFDerivAt.comp_hasDerivAt t hline
      have hr_pos_t : 0 < r t := Real.sqrt_pos.mpr (hq_pos t ht)
      have hrhs : HasDerivAt (fun s : ℝ ↦ H (r s)) (deriv H (r t) * ((y i + t) / r t)) t :=
        ((hH.differentiableOn (by simp)).differentiableAt
          (Ioi_mem_nhds hr_pos_t)).hasDerivAt.comp t (hr_deriv t ht)
      have heq_fun : ((fun z ↦ H ‖z‖) ∘ fun s : ℝ ↦ y + s • ei) = fun s : ℝ ↦ H (r s) :=
        funext fun s ↦ by dsimp only [Function.comp_apply]; rw [hr_norm s]
      rw [heq_fun] at hlhs
      exact hlhs.unique hrhs
    have hline0 : HasDerivAt (fun s : ℝ ↦ y + s • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add y
    have hg1_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ H ‖w‖) z ei) y :=
      ((hg_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    have hg1_at0 : HasFDerivAt (fun z ↦ fderiv ℝ (fun w ↦ H ‖w‖) z ei)
        (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ H ‖w‖) z ei) y) (y + (0 : ℝ) • ei) := by
      simpa using hg1_diff.hasFDerivAt
    have hlhs2 := hg1_at0.comp_hasDerivAt 0 hline0
    have hr0 : r 0 = ‖y‖ := by simp [hr_norm 0]
    have hr'0 : HasDerivAt r (y i / ‖y‖) 0 := by
      convert hr_deriv 0 (by simp [hy_pos]) using 1
      rw [hr0]; simp
    have hquot0 : HasDerivAt (fun s : ℝ ↦ (y i + s) / r s)
        ((‖y‖ ^ 2 - (y i) ^ 2) / ‖y‖ ^ 3) 0 := by
      have hnum : HasDerivAt (fun s : ℝ ↦ y i + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
      have hdiv := hnum.div hr'0 (by rw [hr0]; exact hy_ne)
      convert hdiv using 1
      rw [hr0]; field_simp [hy_ne]; ring
    have hH'0 : HasDerivAt (fun s : ℝ ↦ deriv H (r s))
        (iteratedDeriv 2 H ‖y‖ * (y i / ‖y‖)) 0 := by
      have hdH' : HasDerivAt (deriv H) (iteratedDeriv 2 H ‖y‖) (r 0) := by
        rw [hr0, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hH'_at.differentiableAt (by simp)).hasDerivAt
      exact hdH'.comp 0 hr'0
    have hrhs2 : HasDerivAt (fun s : ℝ ↦ deriv H (r s) * ((y i + s) / r s))
        (iteratedDeriv 2 H ‖y‖ * ((y i) ^ 2 / ‖y‖ ^ 2) +
          deriv H ‖y‖ * ((‖y‖ ^ 2 - (y i) ^ 2) / ‖y‖ ^ 3)) 0 := by
      convert hH'0.mul hquot0 using 1
      rw [hr0]; ring
    have hev2 : ((fun z ↦ fderiv ℝ (fun w ↦ H ‖w‖) z ei) ∘ fun s : ℝ ↦ y + s • ei) =ᶠ[𝓝 0]
        fun s : ℝ ↦ deriv H (r s) * ((y i + s) / r s) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hd1_line
    exact (hlhs2.congr_of_eventuallyEq hev2.symm).unique hrhs2
  simp only [negLaplacian, hcoord]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_sq : ∑ i : Fin n, (y i) ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hsum1 : (∑ i : Fin n, (y i) ^ 2 / ‖y‖ ^ 2) = 1 := by
    rw [← Finset.sum_div, hsum_sq, div_self (pow_ne_zero 2 hy_ne)]
  have hsum2 : (∑ i : Fin n, (‖y‖ ^ 2 - (y i) ^ 2) / ‖y‖ ^ 3) = ((n : ℝ) - 1) / ‖y‖ := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_sq]
    field_simp [hy_ne]
  rw [hsum1, hsum2, mul_one]
  ring

/-- Symmetry of `negLaplacian` via 1D coordinate integration by parts when $w \in C_c^\infty$
and $\Phi \in C^\infty$. -/
private lemma integral_negLaplacian_mul_eq {n : ℕ}
    {w Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_cpt : HasCompactSupport w)
    (hΦ_cd : ContDiff ℝ ∞ Φ) :
    ∫ y : EuclideanSpace ℝ (Fin n), negLaplacian w y * Φ y =
      ∫ y : EuclideanSpace ℝ (Fin n), w y * negLaplacian Φ y := by
  obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ tsupport w ⊆ Metric.closedBall 0 R₀ := by
    obtain ⟨R, hR⟩ := hw_cpt.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))⟩
  let D1 : (EuclideanSpace ℝ (Fin n) → ℝ) → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g i y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)
  let D2 : (EuclideanSpace ℝ (Fin n) → ℝ) → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g i y ↦ fderiv ℝ (D1 g i) y (EuclideanSpace.single i 1)
  have hw_out : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)), R₀ < ‖y‖ →
      w y = 0 ∧ D1 w i y = 0 ∧ D2 w i y = 0 := fun i y hy ↦ by
    have hnot : y ∉ tsupport w := fun hm ↦ by
      have hb := hR₀_supp hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
    have hev : w =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev1 : D1 w i =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) :=
      (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono fun z hz ↦ by
        simp [D1, hz]
    have hev2 : D2 w i =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) :=
      (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev1).mono fun z hz ↦ by
        simp [D2, hz]
    exact ⟨hev.eq_of_nhds, hev1.eq_of_nhds, hev2.eq_of_nhds⟩
  have hD2w_cpt : ∀ i : Fin n, HasCompactSupport (D2 w i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun y hy ↦ by
      rw [Function.mem_support] at hy; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; exact hy (hw_out i y hgt).2.2
  have hcoord_ibp : ∀ i : Fin n,
      (∫ y : EuclideanSpace ℝ (Fin n), D2 w i y * Φ y) =
        ∫ y : EuclideanSpace ℝ (Fin n), w y * D2 Φ i y := fun i ↦ by
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hei : ‖ei‖ = 1 := by simp [ei]
    have hD1w_cd : ContDiff ℝ ∞ (D1 w i) := contDiff_coordPartial i hw_cd
    have hD2w_cd : ContDiff ℝ ∞ (D2 w i) := contDiff_coordPartial i hD1w_cd
    have hD1Φ_cd : ContDiff ℝ ∞ (D1 Φ i) := contDiff_coordPartial i hΦ_cd
    have hD2Φ_cd : ContDiff ℝ ∞ (D2 Φ i) := contDiff_coordPartial i hD1Φ_cd
    have hint_lhs : Integrable (fun y ↦ D2 w i y * Φ y) volume :=
      (hD2w_cd.continuous.mul hΦ_cd.continuous).integrable_of_hasCompactSupport
        (hD2w_cpt i).mul_right
    have hint_rhs : Integrable (fun y ↦ w y * D2 Φ i y) volume :=
      (hw_cd.continuous.mul hD2Φ_cd.continuous).integrable_of_hasCompactSupport hw_cpt.mul_right
    rw [← (measurePreserving_orthogonalSliceMeasurableEquiv ei hei).integral_comp'
        (fun y ↦ D2 w i y * Φ y),
      integral_prod_symm
        (fun x ↦ D2 w i (orthogonalSliceMeasurableEquiv ei hei x) *
          Φ (orthogonalSliceMeasurableEquiv ei hei x))
        (((measurePreserving_orthogonalSliceMeasurableEquiv ei hei).integrable_comp_emb
          (orthogonalSliceMeasurableEquiv ei hei).measurableEmbedding).mpr hint_lhs),
      ← (measurePreserving_orthogonalSliceMeasurableEquiv ei hei).integral_comp'
        (fun y ↦ w y * D2 Φ i y),
      integral_prod_symm
        (fun x ↦ w (orthogonalSliceMeasurableEquiv ei hei x) *
          D2 Φ i (orthogonalSliceMeasurableEquiv ei hei x))
        (((measurePreserving_orthogonalSliceMeasurableEquiv ei hei).integrable_comp_emb
          (orthogonalSliceMeasurableEquiv ei hei).measurableEmbedding).mpr hint_rhs)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [orthogonalSliceMeasurableEquiv_apply]
    have hline_out : ∀ s : ℝ, R₀ < |s| →
        w (s • ei + z.1) = 0 ∧ D1 w i (s • ei + z.1) = 0 ∧ D2 w i (s • ei + z.1) = 0 := by
      intro s hs
      have horth : ⟪s • ei, z.1⟫_ℝ = 0 := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
          (mem_orthogonalHyperplane_iff ei _).mp z.2, mul_zero]
      have hnsq : ‖s • ei + z.1‖ ^ 2 = s ^ 2 + ‖z.1‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hei, mul_one,
          Real.norm_eq_abs, sq_abs]
      have hs_lt : R₀ < ‖s • ei + z.1‖ := by
        have habs_lt : R₀ ^ 2 < ‖s • ei + z.1‖ ^ 2 := by
          rw [hnsq]; nlinarith [sq_abs s, sq_nonneg ‖z.1‖]
        nlinarith [norm_nonneg (s • ei + z.1)]
      exact hw_out i _ hs_lt
    have htrunc_line : ∀ {f : ℝ → ℝ}, (∀ s : ℝ, R₀ < |s| → f s = 0) → f (-R₀) = 0 →
        (∫ s : ℝ, f s) = ∫ s in (-R₀)..R₀, f s := fun hf_out hf_neg ↦ by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases hs : s ∈ Ioc (-R₀) R₀
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h1 | h2
        · rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact hf_neg
          · exact hf_out s (by rw [abs_of_neg (by linarith)]; linarith)
        · exact hf_out s (by rw [abs_of_pos (by linarith)]; linarith)
    have hline_deriv : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
        ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ g (t • ei + z.1)) (D1 g i (s • ei + z.1)) s := by
      intro g hg s
      have hl : HasDerivAt (fun t : ℝ ↦ t • ei + z.1) ei s := by
        simpa using ((hasDerivAt_id s).smul_const ei).add_const z.1
      exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hl
    have hvanish_ends : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
        (∀ s : ℝ, R₀ < |s| → g (s • ei + z.1) = 0) →
        g (R₀ • ei + z.1) = 0 ∧ g ((-R₀) • ei + z.1) = 0 := by
      intro g hg hg_out
      have hcont : Continuous (fun s : ℝ ↦ g (s • ei + z.1)) :=
        hg.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)
      refine ⟨?_, ?_⟩
      · have hlim1 : Tendsto (fun k : ℕ ↦ R₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (R₀ + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at hlim1
        have hlim : Tendsto (fun k : ℕ ↦ g ((R₀ + 1 / ((k : ℝ) + 1)) • ei + z.1)) atTop
            (𝓝 (g (R₀ • ei + z.1))) :=
          hcont.continuousAt.tendsto.comp hlim1
        refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ ?_)
        have hgt : R₀ < |R₀ + 1 / ((k : ℝ) + 1)| := by
          rw [abs_of_pos (by positivity)]
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        exact (hg_out _ hgt).symm
      · have hlim1 : Tendsto (fun k : ℕ ↦ -R₀ - 1 / ((k : ℝ) + 1)) atTop (𝓝 (-R₀ - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [sub_zero] at hlim1
        have hlim : Tendsto (fun k : ℕ ↦ g ((-R₀ - 1 / ((k : ℝ) + 1)) • ei + z.1)) atTop
            (𝓝 (g ((-R₀) • ei + z.1))) :=
          hcont.continuousAt.tendsto.comp hlim1
        refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ ?_)
        have hgt : R₀ < |-R₀ - 1 / ((k : ℝ) + 1)| := by
          rw [abs_of_neg (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])]
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        exact (hg_out _ hgt).symm
    have hw_ends := hvanish_ends hw_cd fun s hs ↦ (hline_out s hs).1
    have hD1w_ends := hvanish_ends hD1w_cd fun s hs ↦ (hline_out s hs).2.1
    have hD2w_ends := hvanish_ends hD2w_cd fun s hs ↦ (hline_out s hs).2.2
    rw [htrunc_line (fun s hs ↦ by rw [(hline_out s hs).2.2, zero_mul])
        (by rw [hD2w_ends.2, zero_mul]),
      htrunc_line (fun s hs ↦ by rw [(hline_out s hs).1, zero_mul])
        (by rw [hw_ends.2, zero_mul])]
    have hprod_ii : ∀ {f g : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f → Continuous g →
        IntervalIntegrable (fun s : ℝ ↦ f (s • ei + z.1) * g (s • ei + z.1)) volume (-R₀) R₀ :=
      fun hf hg ↦ ((hf.comp ((continuous_id.smul continuous_const).add continuous_const)).mul
        (hg.comp ((continuous_id.smul continuous_const).add continuous_const))).intervalIntegrable
        _ _
    have hi1 := hprod_ii hD2w_cd.continuous hΦ_cd.continuous
    have hi2 := hprod_ii hD1w_cd.continuous hD1Φ_cd.continuous
    have hi3 := hprod_ii hw_cd.continuous hD2Φ_cd.continuous
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hline_deriv hD1w_cd s).mul (hline_deriv hΦ_cd s)) (hi1.add hi2)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hline_deriv hw_cd s).mul (hline_deriv hD1Φ_cd s)) (hi2.add hi3)
    dsimp only [Pi.mul_apply] at hftc1 hftc2
    rw [hD1w_ends.1, hD1w_ends.2, zero_mul, zero_mul, sub_zero,
      intervalIntegral.integral_add hi1 hi2] at hftc1
    rw [hw_ends.1, hw_ends.2, zero_mul, zero_mul, sub_zero,
      intervalIntegral.integral_add hi2 hi3] at hftc2
    linarith
  have hsum_int : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i ∈ s, Integrable (g i) volume) →
      Integrable (fun y ↦ ∑ i ∈ s, g i y) volume ∧
      (∫ y, ∑ i ∈ s, g i y) = ∑ i ∈ s, ∫ y, g i y := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hint_s, hsum_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hint_a := hg a (Finset.mem_insert_self a s)
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert ha]; exact hint_a.add hint_s
      · simp only [Finset.sum_insert ha]
        rw [MeasureTheory.integral_add hint_a hint_s, hsum_s]
  have hsum_l : (∫ y, negLaplacian w y * Φ y) =
      -∑ i : Fin n, ∫ y, D2 w i y * Φ y := by
    have hfun : (fun y ↦ negLaplacian w y * Φ y) =
        fun y ↦ -∑ i : Fin n, D2 w i y * Φ y := funext fun y ↦ by
      simp [negLaplacian, D1, D2, Finset.sum_mul, neg_mul]
    rw [hfun, MeasureTheory.integral_neg]
    congr 1
    exact (hsum_int Finset.univ _ fun i _ ↦
      ((contDiff_coordPartial i (contDiff_coordPartial i hw_cd)).continuous.mul
        hΦ_cd.continuous).integrable_of_hasCompactSupport (hD2w_cpt i).mul_right).2
  have hsum_r : (∫ y, w y * negLaplacian Φ y) =
      -∑ i : Fin n, ∫ y, w y * D2 Φ i y := by
    have hfun : (fun y ↦ w y * negLaplacian Φ y) =
        fun y ↦ -∑ i : Fin n, w y * D2 Φ i y := funext fun y ↦ by
      simp [negLaplacian, D1, D2, Finset.mul_sum, mul_neg]
    rw [hfun, MeasureTheory.integral_neg]
    congr 1
    exact (hsum_int Finset.univ _ fun i _ ↦
      (hw_cd.continuous.mul
        (contDiff_coordPartial i
          (contDiff_coordPartial i hΦ_cd)).continuous).integrable_of_hasCompactSupport
        hw_cpt.mul_right).2
  rw [hsum_l, hsum_r]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hcoord_ibp i

/-- Smoothly truncated Riesz kernel $\Phi_{\varepsilon, \alpha}(y) = \chi(\|y\|/\varepsilon)
\|y\|^{-\alpha}$ ($y \neq 0$) and $0$ at $y = 0$. -/
private noncomputable def cutoffRiesz {n : ℕ} (ε α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if y = 0 then 0 else smoothStep (‖y‖ / ε) * ‖y‖ ^ (-α)

private lemma contDiff_cutoffRiesz {n : ℕ} {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    ContDiff ℝ ∞ (cutoffRiesz (n := n) ε α) := by
  obtain ⟨hstep_cd, hstep_le1, _, _⟩ := smoothStep_spec
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · have hev : cutoffRiesz (n := n) ε α =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        dsimp only [cutoffRiesz]
        split_ifs with hz0
        · rfl
        · rw [hstep_le1 (‖z‖ / ε) ((div_le_one hε).mpr hz.le), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hnorm_cd : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y :=
      contDiffAt_norm ℝ hy
    have hrpow_cd : ContDiffAt ℝ ∞ (fun r : ℝ ↦ r ^ (-α)) ‖y‖ :=
      contDiffAt_id.rpow_const_of_ne hy_pos.ne'
    have hprod_cd : ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) ↦ smoothStep (‖z‖ / ε) * ‖z‖ ^ (-α)) y :=
      ((hstep_cd.contDiffAt).comp y (hnorm_cd.div_const ε)).mul (hrpow_cd.comp y hnorm_cd)
    refine hprod_cd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hy] with z hz
    dsimp only [cutoffRiesz]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]

private lemma cutoffRiesz_scale {n : ℕ} {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    cutoffRiesz ε α y = ε ^ (-α) * cutoffRiesz 1 α (ε⁻¹ • y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [cutoffRiesz]
  · have hsy : ε⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    dsimp only [cutoffRiesz]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsy),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), div_one,
      inv_mul_eq_div, Real.div_rpow hy_pos.le hε.le, div_eq_mul_inv]
    have hpow_ne : ε ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hε (-α)).ne'
    calc
      smoothStep (‖y‖ * ε⁻¹) * ‖y‖ ^ (-α) =
          (ε ^ (-α) * (ε ^ (-α))⁻¹) * (smoothStep (‖y‖ * ε⁻¹) * ‖y‖ ^ (-α)) := by
        rw [mul_inv_cancel₀ hpow_ne, one_mul]
      _ = ε ^ (-α) * (smoothStep (‖y‖ * ε⁻¹) * (‖y‖ ^ (-α) * (ε ^ (-α))⁻¹)) := by ring

private lemma negLaplacian_cutoffRiesz_scale {n : ℕ} {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    negLaplacian (cutoffRiesz ε α) y =
      ε ^ (-α - 2) * negLaplacian (cutoffRiesz 1 α) (ε⁻¹ • y) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := cutoffRiesz 1 α
  have hg_cd : ContDiff ℝ ∞ g := contDiff_cutoffRiesz zero_lt_one α
  have hfun : cutoffRiesz ε α = fun z ↦ ε ^ (-α) * g (ε⁻¹ • z) :=
    funext fun z ↦ cutoffRiesz_scale hε α z
  have hd1 : ∀ z v, fderiv ℝ (cutoffRiesz ε α) z v =
      (ε ^ (-α) * ε⁻¹) * fderiv ℝ g (ε⁻¹ • z) v := fun z v ↦ by
    rw [hfun]
    have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ε⁻¹ • w)
        ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      (hasFDerivAt_id z).const_smul ε⁻¹
    have hcomp : HasFDerivAt (fun w ↦ ε ^ (-α) * g (ε⁻¹ • w))
        (ε ^ (-α) • ((fderiv ℝ g (ε⁻¹ • z)).comp
          ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) z :=
      (((hg_cd.differentiable (by simp)) _).hasFDerivAt.comp z hsmul).const_mul (ε ^ (-α))
    rw [hcomp.fderiv]
    simp [mul_assoc]
  have hd2 : ∀ i : Fin n,
      fderiv ℝ (fun z ↦ fderiv ℝ (cutoffRiesz ε α) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
        ε ^ (-α - 2) *
          fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) (ε⁻¹ • y)
            (EuclideanSpace.single i 1) := fun i ↦ by
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have h1_eq : (fun z ↦ fderiv ℝ (cutoffRiesz ε α) z ei) =
        fun z ↦ (ε ^ (-α) * ε⁻¹) * fderiv ℝ g (ε⁻¹ • z) ei := funext fun z ↦ hd1 z ei
    rw [h1_eq]
    have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ε⁻¹ • w)
        ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      (hasFDerivAt_id y).const_smul ε⁻¹
    have hg1_cd : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ g z ei) := contDiff_coordPartial i hg_cd
    have hcomp : HasFDerivAt (fun w ↦ (ε ^ (-α) * ε⁻¹) * fderiv ℝ g (ε⁻¹ • w) ei)
        ((ε ^ (-α) * ε⁻¹) • ((fderiv ℝ (fun z ↦ fderiv ℝ g z ei) (ε⁻¹ • y)).comp
          ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
      (((hg1_cd.differentiable (by simp)) _).hasFDerivAt.comp y hsmul).const_mul (ε ^ (-α) * ε⁻¹)
    rw [hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [show -α - 2 = -α + (-1) + (-1) by ring, Real.rpow_add hε, Real.rpow_add hε,
      Real.rpow_neg_one]
    ring
  simp only [negLaplacian, hd2, ← Finset.mul_sum]
  ring

private lemma negLaplacian_cutoffRiesz_one_eq_of_two_lt {n : ℕ} (α : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 2 < ‖y‖) :
    negLaplacian (cutoffRiesz 1 α) y = α * ((n : ℝ) - 2 - α) * ‖y‖ ^ (-α - 2) := by
  obtain ⟨_, _, hstep_ge2, _⟩ := smoothStep_spec
  have hy_pos : 0 < ‖y‖ := by linarith
  have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
  have hev : cutoffRiesz 1 α =ᶠ[𝓝 y] (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-α)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z (hz : 2 < ‖z‖)
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    dsimp only [cutoffRiesz]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0), div_one, hstep_ge2 ‖z‖ hz.le, one_mul]
  have hneg_eq : negLaplacian (cutoffRiesz 1 α) y =
      negLaplacian (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-α)) y := by
    simp only [negLaplacian]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hevi : (fun z ↦ fderiv ℝ (cutoffRiesz 1 α) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ (fun w ↦ ‖w‖ ^ (-α)) z (EuclideanSpace.single i 1) :=
      (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono fun z hz ↦
        congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hz
    rw [hevi.fderiv_eq]
  change negLaplacian (cutoffRiesz 1 α) y =
    α * ((n : ℝ) - 2 - α) * ‖y‖ ^ (-α - 2)
  rw [hneg_eq, negLaplacian_radial (H := fun r : ℝ ↦ r ^ (-α))
    ((contDiffOn_id.rpow_const_of_ne fun r hr ↦ (mem_Ioi.mp hr).ne').of_le le_top)
    (norm_ne_zero_iff.mp hy_ne)]
  have hd1 : deriv (fun r : ℝ ↦ r ^ (-α)) ‖y‖ = -α * ‖y‖ ^ (-α - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hy_ne) (p := -α)).deriv
  have hd2 : iteratedDeriv 2 (fun r : ℝ ↦ r ^ (-α)) ‖y‖ = α * (α + 1) * ‖y‖ ^ (-α - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev_d : deriv (fun r : ℝ ↦ r ^ (-α)) =ᶠ[𝓝 ‖y‖] fun r : ℝ ↦ -α * r ^ (-α - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy_pos) fun r hr ↦
        (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hr).ne') (p := -α)).deriv
    rw [hev_d.deriv_eq]
    have h := ((Real.hasDerivAt_rpow_const (Or.inl hy_ne) (p := -α - 1)).const_mul (-α)).deriv
    rw [show (-α - 1) - 1 = -α - 2 by ring] at h
    convert h using 1
    ring
  rw [hd1, hd2, show -α - 1 = (-α - 2) + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one]
  field_simp [hy_ne]
  ring

/-- Dominated convergence limit $\int_{\mathbb{R}^n} g(y) \Phi_{(m+1)^{-1}, \alpha}(y)\,dy \to
\int_{\mathbb{R}^n} g(y) \|y\|^{-\alpha}\,dy$ as $m \to \infty$. -/
private lemma tendsto_integral_mul_cutoffRiesz {n : ℕ} (hn : 0 < n) {α : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ |g y| * ‖y‖ ^ (-α)) volume) :
    Tendsto (fun m : ℕ ↦ ∫ y, g y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y)
      atTop (𝓝 (∫ y, g y * ‖y‖ ^ (-α))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ |g y| * ‖y‖ ^ (-α))
    (fun m ↦ (hg_cont.mul
      (contDiff_cutoffRiesz (inv_pos.mpr (by positivity)) α).continuous).aestronglyMeasurable)
    hdom
    (fun m ↦ ae_of_all _ fun y ↦ ?_)
    (ae_iff.mpr ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    dsimp only [cutoffRiesz]
    split_ifs with hy0
    · simp [Real.rpow_nonneg (norm_nonneg _)]
    · obtain ⟨_, _, _, hbnd⟩ := smoothStep_spec
      have hstep := hbnd (‖y‖ / (m + 1 : ℝ)⁻¹)
      rw [abs_of_nonneg (mul_nonneg hstep.1 (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hstep.2
  · have hsub : {y : EuclideanSpace ℝ (Fin n) |
        ¬Tendsto (fun m : ℕ ↦ g y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y)
          atTop (𝓝 (g y * ‖y‖ ^ (-α)))} ⊆ {(0 : EuclideanSpace ℝ (Fin n))} := by
      intro y hy
      rw [mem_singleton_iff]
      by_contra hy0
      apply hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      obtain ⟨_, _, hstep_ge2, _⟩ := smoothStep_spec
      have hev : ∀ᶠ m : ℕ in atTop,
          g y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y = g y * ‖y‖ ^ (-α) := by
        obtain ⟨M, hM⟩ := exists_nat_gt (2 / ‖y‖)
        filter_upwards [eventually_ge_atTop M] with m hm
        have h2le : 2 ≤ ‖y‖ / (m + 1 : ℝ)⁻¹ := by
          rw [div_inv_eq_mul, mul_comm]
          have hM' : 2 / ‖y‖ < m + 1 := lt_of_lt_of_le hM
            (by exact_mod_cast (Nat.le_add_right M 1).trans (Nat.add_le_add_right hm 1))
          exact ((div_lt_iff₀ hy_pos).mp hM').le
        dsimp only [cutoffRiesz]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy0), hstep_ge2 _ h2le, one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact measure_mono_null hsub (measure_singleton 0)

/-- Green recurrence step for Riesz potentials of $(-\Delta) w$ ($2 \le j$, $2j < n$). -/
private lemma integral_negLaplacian_mul_rpow_step {n j : ℕ} (hj2 : 2 ≤ j) (hjn : 2 * j < n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiff ℝ ∞ w) (hw_cpt : HasCompactSupport w) :
    (∫ y : EuclideanSpace ℝ (Fin n), negLaplacian w y * ‖y‖ ^ (-((n : ℝ) - 2 * j))) =
      ((n : ℝ) - 2 * j) * (2 * (j : ℝ) - 2) *
        ∫ y : EuclideanSpace ℝ (Fin n), w y * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let α : ℝ := (n : ℝ) - 2 * j
  have hα_pos : 0 < α := by
    have : (2 * j : ℝ) < n := by exact_mod_cast hjn
    dsimp only [α]; linarith
  have h2j_pos : 0 < 2 * (j : ℝ) - 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    linarith
  have h_ibp : ∀ m : ℕ,
      (∫ y, negLaplacian w y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y) =
        ∫ y, w y * negLaplacian (cutoffRiesz ((m + 1 : ℝ)⁻¹) α) y := fun m ↦
    integral_negLaplacian_mul_eq hw_cd hw_cpt
      (contDiff_cutoffRiesz (inv_pos.mpr (by positivity)) α)
  have hlhs_tendsto :
      Tendsto (fun m : ℕ ↦ ∫ y, negLaplacian w y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y)
        atTop (𝓝 (∫ y, negLaplacian w y * ‖y‖ ^ (-α))) := by
    refine tendsto_integral_mul_cutoffRiesz (by omega) (contDiff_negLaplacian hw_cd).continuous ?_
    have hsub := integrable_mul_norm_sub_rpow (by omega : 0 < 2 * j) hjn
      (contDiff_negLaplacian hw_cd).continuous.norm
      (hasCompactSupport_negLaplacian_iterate 1 hw_cpt).norm 0
    refine hsub.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [α]; simp [sub_eq_add_neg]
  have hrhs_tendsto :
      Tendsto (fun m : ℕ ↦ ∫ y, w y * negLaplacian (cutoffRiesz ((m + 1 : ℝ)⁻¹) α) y)
        atTop (𝓝 (α * (2 * (j : ℝ) - 2) *
          ∫ y, w y * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))))) := by
    let Ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := negLaplacian (cutoffRiesz 1 α)
    have hΨ₁_cd : ContDiff ℝ ∞ Ψ₁ := contDiff_negLaplacian (contDiff_cutoffRiesz zero_lt_one α)
    obtain ⟨CΨ, hCΨ_pos, hCΨ_bnd⟩ : ∃ CΨ : ℝ, 0 < CΨ ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2, |Ψ₁ z| ≤ CΨ := by
      obtain ⟨M, hM⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).exists_bound_of_continuousOn
          hΨ₁_cd.continuous.continuousOn
      exact ⟨max M 1, by positivity, fun z hz ↦ (hM z hz).trans (le_max_left M 1)⟩
    have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      have h := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ j); push_cast at h; exact h
    have hexp_eq : -α - 2 = -((n : ℝ) - 2 * ((j : ℝ) - 1)) := by
      dsimp only [α]; ring
    have hexp_nonpos : -α - 2 ≤ 0 := by
      have hj2_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      dsimp only [α]; linarith
    have hΨ_out : ∀ {ε : ℝ} (hε_pos : 0 < ε) {y : EuclideanSpace ℝ (Fin n)}, 2 * ε < ‖y‖ →
        ε ^ (-α - 2) * Ψ₁ (ε⁻¹ • y) =
          α * (2 * (j : ℝ) - 2) * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))) := by
      intro ε hε_pos y hy_out
      have hsy_gt2 : 2 < ‖ε⁻¹ • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        exact (lt_inv_mul_iff₀ hε_pos).mpr (by linarith)
      dsimp only [Ψ₁]
      rw [negLaplacian_cutoffRiesz_one_eq_of_two_lt α hsy_gt2,
        show (n : ℝ) - 2 - α = 2 * (j : ℝ) - 2 by dsimp only [α]; ring,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le),
        Real.mul_rpow (inv_nonneg.mpr hε_pos.le) (norm_nonneg y),
        Real.inv_rpow hε_pos.le]
      have hpow_ne : ε ^ (-α - 2) ≠ 0 := (Real.rpow_pos_of_pos hε_pos _).ne'
      calc
        ε ^ (-α - 2) * (α * (2 * (j : ℝ) - 2) * ((ε ^ (-α - 2))⁻¹ * ‖y‖ ^ (-α - 2))) =
            (ε ^ (-α - 2) * (ε ^ (-α - 2))⁻¹) * (α * (2 * (j : ℝ) - 2) * ‖y‖ ^ (-α - 2)) := by
          ring
        _ = α * (2 * (j : ℝ) - 2) * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))) := by
          rw [mul_inv_cancel₀ hpow_ne, one_mul, hexp_eq]
    let C_dom : ℝ := (2 : ℝ) ^ (α + 2) * CΨ + α * (2 * (j : ℝ) - 2)
    have hdom_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        C_dom * (|w y| * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))))) volume := by
      have hsub := integrable_mul_norm_sub_rpow (by omega : 0 < 2 * (j - 1)) (by omega)
        hw_cd.continuous.norm hw_cpt.norm 0
      refine (hsub.const_mul C_dom).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [zero_sub, norm_neg, Real.norm_eq_abs, Nat.cast_mul, Nat.cast_ofNat, hj1]
    have hlim_pull :
        (α * (2 * (j : ℝ) - 2) * ∫ y, w y * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) =
          ∫ y, (α * (2 * (j : ℝ) - 2)) * (w y * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) := by
      rw [MeasureTheory.integral_const_mul]
    rw [hlim_pull]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ C_dom * (|w y| * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))))
      (fun m ↦ (hw_cd.continuous.mul
        (contDiff_negLaplacian
          (contDiff_cutoffRiesz (inv_pos.mpr (by positivity)) α)).continuous).aestronglyMeasurable)
      hdom_int
      (fun m ↦ ae_of_all _ fun y ↦ ?_)
      (ae_iff.mpr ?_)
    · let ε : ℝ := (m + 1 : ℝ)⁻¹
      have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_mul]
      rcases eq_or_ne y 0 with rfl | hy0
      · have hzero :
            negLaplacian (cutoffRiesz (n := n) ε α) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
          refine negLaplacian_eq_zero_of_eqOn_open (u := cutoffRiesz (n := n) ε α)
            Metric.isOpen_ball (fun z hz ↦ ?_) (Metric.mem_ball_self hε_pos)
          rw [Metric.mem_ball, dist_zero_right] at hz
          dsimp only [cutoffRiesz]
          split_ifs with hz0
          · rfl
          · rw [smoothStep_spec.2.1 (‖z‖ / ε) ((div_le_one hε_pos).mpr hz.le), zero_mul]
        rw [hzero, abs_zero, mul_zero]
        exact mul_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hCΨ_pos.le)
          (mul_nonneg hα_pos.le h2j_pos.le))
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        rw [negLaplacian_cutoffRiesz_scale hε_pos α y]
        rcases le_or_gt ‖y‖ (2 * ε) with hy_in | hy_out
        · have hsy_b2 : ε⁻¹ • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
            exact (inv_mul_le_iff₀ hε_pos).mpr (by linarith)
          have hhalf_pos : 0 < ‖y‖ / 2 := half_pos hy_pos
          have hhalf_le : ‖y‖ / 2 ≤ ε := by linarith
          have hrpow_le : ε ^ (-α - 2) ≤ (2 : ℝ) ^ (α + 2) * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))) := by
            calc
              ε ^ (-α - 2) ≤ (‖y‖ / 2) ^ (-α - 2) :=
                Real.rpow_le_rpow_of_nonpos hhalf_pos hhalf_le hexp_nonpos
              _ = ‖y‖ ^ (-α - 2) / (2 : ℝ) ^ (-α - 2) :=
                Real.div_rpow hy_pos.le zero_le_two (-α - 2)
              _ = (2 : ℝ) ^ (α + 2) * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
                  show -(-α - 2) = α + 2 by ring, hexp_eq, mul_comm]
          have h1 : |w y| * |ε ^ (-α - 2) * negLaplacian (cutoffRiesz 1 α) (ε⁻¹ • y)| ≤
              ((2 : ℝ) ^ (α + 2) * CΨ) * (|w y| * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
            calc
              |w y| * (ε ^ (-α - 2) * |Ψ₁ (ε⁻¹ • y)|) ≤
                  |w y| * (((2 : ℝ) ^ (α + 2) * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) * CΨ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hrpow_le (hCΨ_bnd _ hsy_b2) (abs_nonneg _)
                    (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                      (Real.rpow_nonneg (norm_nonneg _) _)))
                  (abs_nonneg _)
              _ = ((2 : ℝ) ^ (α + 2) * CΨ) * (|w y| * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) := by ring
          have htail_nonneg : 0 ≤ (α * (2 * (j : ℝ) - 2)) *
              (|w y| * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) :=
            mul_nonneg (mul_nonneg hα_pos.le h2j_pos.le)
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          dsimp only [C_dom]
          nlinarith
        · rw [hΨ_out hε_pos hy_out, abs_mul, abs_of_nonneg (mul_nonneg hα_pos.le h2j_pos.le),
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have hfirst_nonneg : 0 ≤ ((2 : ℝ) ^ (α + 2) * CΨ) *
              (|w y| * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hCΨ_pos.le)
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          dsimp only [C_dom]
          nlinarith
    · have hsub : {y : EuclideanSpace ℝ (Fin n) |
          ¬Tendsto (fun m : ℕ ↦ w y * negLaplacian (cutoffRiesz ((m + 1 : ℝ)⁻¹) α) y)
            atTop (𝓝 ((α * (2 * (j : ℝ) - 2)) *
              (w y * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1))))))} ⊆ {(0 : EuclideanSpace ℝ (Fin n))} := by
        intro y hy
        rw [mem_singleton_iff]
        by_contra hy0
        apply hy
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hev : ∀ᶠ m : ℕ in atTop,
            w y * negLaplacian (cutoffRiesz ((m + 1 : ℝ)⁻¹) α) y =
              (α * (2 * (j : ℝ) - 2)) * (w y * ‖y‖ ^ (-((n : ℝ) - 2 * (j - 1)))) := by
          obtain ⟨M, hM⟩ := exists_nat_gt (2 / ‖y‖)
          filter_upwards [eventually_ge_atTop M] with m hm
          let ε : ℝ := (m + 1 : ℝ)⁻¹
          have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
          have h2ε : 2 * ε < ‖y‖ := by
            dsimp only [ε]
            rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
            have hM' : 2 / ‖y‖ < m + 1 := lt_of_lt_of_le hM
              (by exact_mod_cast (Nat.le_add_right M 1).trans (Nat.add_le_add_right hm 1))
            linarith [(div_lt_iff₀ hy_pos).mp hM']
          rw [negLaplacian_cutoffRiesz_scale hε_pos α y, hΨ_out hε_pos h2ε]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      exact measure_mono_null hsub (measure_singleton 0)
  rw [funext h_ibp] at hlhs_tendsto
  have h_uniq := tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
  dsimp only [α] at h_uniq
  exact h_uniq

/-- Radial cutoff profile $H_0(r) = 1 - \chi(r / 2)$ equal to $1$ on $(-\infty, 2]$ and $0$ on
$[4, \infty)$. -/
private noncomputable def radialCutoffStep (r : ℝ) : ℝ :=
  1 - smoothStep (r / 2)

private lemma contDiff_radialCutoffStep : ContDiff ℝ ∞ radialCutoffStep :=
  contDiff_const.sub (smoothStep_spec.1.comp (contDiff_id.div_const 2))

private lemma radialCutoffStep_eq_one_of_le_two {r : ℝ} (hr : r ≤ 2) :
    radialCutoffStep r = 1 := by
  dsimp only [radialCutoffStep]; rw [smoothStep_spec.2.1 (r / 2) (by linarith), sub_zero]

private lemma radialCutoffStep_eq_zero_of_four_le {r : ℝ} (hr : 4 ≤ r) :
    radialCutoffStep r = 0 := by
  dsimp only [radialCutoffStep]; rw [smoothStep_spec.2.2.1 (r / 2) (by linarith), sub_self]

private lemma deriv_eq_zero_of_le_const {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c a : ℝ}
    (hga : ∀ t ≤ a, g t = c) {r : ℝ} (hr : r ≤ a) : deriv g r = 0 := by
  rcases eq_or_lt_of_le hr with h_eq | hlt
  · subst h_eq
    have hev : g =ᶠ[𝓝[<] r] (fun _ : ℝ ↦ c) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : r - 1 < r)) fun t ht ↦ hga t ht.2.le
    rw [← ((hg.differentiable (by simp)) r).derivWithin (uniqueDiffWithinAt_Iio r),
      hev.derivWithin_eq (hga r le_rfl)]; simp
  · have hev : g =ᶠ[𝓝 r] (fun _ : ℝ ↦ c) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ hga t ht.le
    rw [hev.deriv_eq, deriv_const]

private lemma deriv_eq_zero_of_const_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c a : ℝ}
    (hga : ∀ t, a ≤ t → g t = c) {r : ℝ} (hr : a ≤ r) : deriv g r = 0 := by
  rcases eq_or_lt_of_le hr with h_eq | hgt
  · subst a
    have hev : g =ᶠ[𝓝[>] r] (fun _ : ℝ ↦ c) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : r < r + 1)) fun t ht ↦ hga t ht.1.le
    rw [← ((hg.differentiable (by simp)) r).derivWithin (uniqueDiffWithinAt_Ioi r),
      hev.derivWithin_eq (hga r le_rfl)]; simp
  · have hev : g =ᶠ[𝓝 r] (fun _ : ℝ ↦ c) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ hga t ht.le
    rw [hev.deriv_eq, deriv_const]

/-- Total mass of the regularized Newtonian Laplacian
$\int_{\mathbb{R}^n} (-\Delta \Phi_{1, n-2})(z)\,dz = (n - 2)\omega_{n-1}$ ($n \ge 3$). -/
private lemma integral_negLaplacian_cutoffRiesz_one {n : ℕ} (hn3 : 3 ≤ n) :
    (∫ z : EuclideanSpace ℝ (Fin n), negLaplacian (cutoffRiesz 1 ((n : ℝ) - 2)) z) =
      ((n : ℝ) - 2) * MvPolynomial.sphereSurfaceArea n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let α : ℝ := (n : ℝ) - 2
  let Ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := negLaplacian (cutoffRiesz 1 α)
  have hΨ₁_out : ∀ z : EuclideanSpace ℝ (Fin n), 2 < ‖z‖ → Ψ₁ z = 0 := fun z hz ↦ by
    dsimp only [Ψ₁]
    rw [negLaplacian_cutoffRiesz_one_eq_of_two_lt α hz,
      show (n : ℝ) - 2 - α = 0 by dsimp only [α]; ring, mul_zero, zero_mul]
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ radialCutoffStep ‖z‖
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
    · have hev : φ₀ =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z (by linarith : 0 < 1 - ‖z‖)) fun y hy ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have hy2 : ‖y‖ ≤ 2 := by have := norm_sub_norm_le y z; linarith
          exact radialCutoffStep_eq_one_of_le_two hy2
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact contDiff_radialCutoffStep.contDiffAt.comp z
        (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith)))
  have hφ₀_cpt : HasCompactSupport φ₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun z hz ↦ by
      rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hz (radialCutoffStep_eq_zero_of_four_le hgt.le)
  have hΨ₁_eq_φ₀ : (∫ z, Ψ₁ z) = ∫ z, φ₀ z * Ψ₁ z := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    rcases le_or_gt ‖z‖ 2 with hz2 | hz2
    · dsimp only [φ₀]; rw [radialCutoffStep_eq_one_of_le_two hz2, one_mul]
    · dsimp only; rw [hΨ₁_out z hz2, mul_zero]
  change (∫ z, Ψ₁ z) = _
  rw [hΨ₁_eq_φ₀, ← integral_negLaplacian_mul_eq hφ₀_cd hφ₀_cpt (contDiff_cutoffRiesz zero_lt_one α)]
  have hint_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      negLaplacian φ₀ z * cutoffRiesz 1 α z) volume :=
    ((contDiff_negLaplacian hφ₀_cd).continuous.mul
      (contDiff_cutoffRiesz zero_lt_one α).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_negLaplacian_iterate 1 hφ₀_cpt).mul_right)
  have hpolar := TauCeti.integral_eq_integral_Ioi_integral_toSphere
    (fun z : EuclideanSpace ℝ (Fin n) ↦ negLaplacian φ₀ z * cutoffRiesz 1 α z) hint_int
  rw [finrank_euclideanSpace_fin] at hpolar
  rw [hpolar]
  have hsph : ∀ r : ℝ, 0 < r →
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        negLaplacian φ₀ (r • u.1) * cutoffRiesz 1 α (r • u.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        MvPolynomial.sphereSurfaceArea n *
          (-(iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
            (smoothStep r * r ^ (-α))) := fun r hr ↦ by
    have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        negLaplacian φ₀ (r • u.1) * cutoffRiesz 1 α (r • u.1)) =
        fun _ ↦ -(iteratedDeriv 2 radialCutoffStep r +
          ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
          (smoothStep r * r ^ (-α)) := funext fun u ↦ by
      have hnorm : ‖r • u.1‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hne : r • u.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
      dsimp only [φ₀]
      rw [negLaplacian_radial ((contDiff_radialCutoffStep.of_le (by simp)).contDiffOn) hne, hnorm]
      dsimp only [cutoffRiesz]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hnorm, div_one]
    rw [hcongr, MeasureTheory.integral_const, Measure.real, TauCeti.toSphere_volume_apply_univ,
      finrank_euclideanSpace_fin, ← MvPolynomial.sphereSurfaceArea_def,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos (by omega)).le, smul_eq_mul]
  have hpull :
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) •
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          negLaplacian φ₀ (r • u.1) * cutoffRiesz 1 α (r • u.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        MvPolynomial.sphereSurfaceArea n *
          ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
            (-(iteratedDeriv 2 radialCutoffStep r +
              ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
              (smoothStep r * r ^ (-α))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [hsph r hr, smul_eq_mul]; ring
  rw [hpull, mul_comm]
  congr 1
  have hcd1 : ContDiff ℝ ∞ (deriv radialCutoffStep) :=
    (contDiff_infty_iff_deriv.mp contDiff_radialCutoffStep).2
  have htrunc :
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
        (-(iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
          (smoothStep r * r ^ (-α)))) =
        ∫ r in (2 : ℝ)..4,
          -(r * iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) * deriv radialCutoffStep r) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hsub_eq :
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
          (-(iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
            (smoothStep r * r ^ (-α)))) =
          ∫ r in Ioc (2 : ℝ) 4, r ^ (n - 1) *
            (-(iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
              (smoothStep r * r ^ (-α))) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        measurableSet_Ioi.nullMeasurableSet
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))) ?_
      refine ae_of_all _ fun r hr ↦ ?_
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_le] at hr
      rcases hr.2 with hr2 | hr4
      · have hd1 := deriv_eq_zero_of_le_const contDiff_radialCutoffStep
          (fun _ ht ↦ radialCutoffStep_eq_one_of_le_two ht) (not_lt.mp hr2)
        have hd2 : iteratedDeriv 2 radialCutoffStep r = 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact deriv_eq_zero_of_le_const hcd1 (fun _ ht ↦
            deriv_eq_zero_of_le_const contDiff_radialCutoffStep
              (fun _ hs ↦ radialCutoffStep_eq_one_of_le_two hs) ht) (not_lt.mp hr2)
        simp [hd1, hd2]
      · have hd1 := deriv_eq_zero_of_const_le contDiff_radialCutoffStep
          (fun _ ht ↦ radialCutoffStep_eq_zero_of_four_le ht) hr4.le
        have hd2 : iteratedDeriv 2 radialCutoffStep r = 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact deriv_eq_zero_of_const_le hcd1 (fun _ ht ↦
            deriv_eq_zero_of_const_le contDiff_radialCutoffStep
              (fun _ hs ↦ radialCutoffStep_eq_zero_of_four_le hs) ht) hr4.le
        simp [hd1, hd2]
    rw [hsub_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_pos : 0 < r := by linarith [hr.1]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hexp1 : ((n - 1 : ℕ) : ℝ) + -α = 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have h := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n); push_cast at h; exact h
      dsimp only [α]; linarith
    rw [smoothStep_spec.2.2.1 r hr.1.le, one_mul]
    calc
      r ^ (n - 1) *
          (-(iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
            r ^ (-α)) =
          -(iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) / r * deriv radialCutoffStep r) *
            (r ^ ((n - 1 : ℕ) : ℝ) * r ^ (-α)) := by rw [Real.rpow_natCast]; ring
      _ = -(r * iteratedDeriv 2 radialCutoffStep r + ((n : ℝ) - 1) * deriv radialCutoffStep r) := by
        rw [← Real.rpow_add hr_pos, hexp1, Real.rpow_one]; field_simp [hr_ne]
  rw [htrunc]
  have hcd2 : Continuous (iteratedDeriv 2 radialCutoffStep) := by
    have h := (contDiff_infty_iff_deriv.mp hcd1).2.continuous
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  let F_prim : ℝ → ℝ := fun r ↦ -(r * deriv radialCutoffStep r + ((n : ℝ) - 2) * radialCutoffStep r)
  have hint_prim : IntervalIntegrable
      (fun r ↦ -(r * iteratedDeriv 2 radialCutoffStep r +
        ((n : ℝ) - 1) * deriv radialCutoffStep r)) volume 2 4 :=
    ((continuous_id.mul hcd2).add
      (continuous_const.mul hcd1.continuous)).neg.intervalIntegrable 2 4
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F_prim) (a := 2) (b := 4)
    (fun r _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * deriv radialCutoffStep t)
          (1 * deriv radialCutoffStep r + r * iteratedDeriv 2 radialCutoffStep r) r := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hasDerivAt_id r).mul ((hcd1.differentiable (by simp) r).hasDerivAt)
      have hd2 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - 2) * radialCutoffStep t)
          (((n : ℝ) - 2) * deriv radialCutoffStep r) r :=
        ((contDiff_radialCutoffStep.differentiable (by simp) r).hasDerivAt).const_mul ((n : ℝ) - 2)
      convert (hd1.add hd2).neg using 1; ring)
    hint_prim
  have hF4 : F_prim 4 = 0 := by
    dsimp only [F_prim]
    rw [radialCutoffStep_eq_zero_of_four_le le_rfl,
      deriv_eq_zero_of_const_le contDiff_radialCutoffStep
        (fun _ ht ↦ radialCutoffStep_eq_zero_of_four_le ht) le_rfl]; ring
  have hF2 : F_prim 2 = -((n : ℝ) - 2) := by
    dsimp only [F_prim]
    rw [radialCutoffStep_eq_one_of_le_two le_rfl,
      deriv_eq_zero_of_le_const contDiff_radialCutoffStep
        (fun _ ht ↦ radialCutoffStep_eq_one_of_le_two ht) le_rfl]; ring
  rw [hftc, hF4, hF2]; ring

private lemma integral_negLaplacian_mul_cutoffRiesz_eq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiff ℝ ∞ w) (hw_cpt : HasCompactSupport w)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ y, negLaplacian w y * cutoffRiesz ε ((n : ℝ) - 2) y) =
      ∫ z, w (ε • z) * negLaplacian (cutoffRiesz 1 ((n : ℝ) - 2)) z := by
  let α : ℝ := (n : ℝ) - 2
  rw [integral_negLaplacian_mul_eq hw_cd hw_cpt (contDiff_cutoffRiesz hε α)]
  have hscale_lhs :
      (∫ y, w y * negLaplacian (cutoffRiesz ε α) y) =
        ∫ y, w y * (ε ^ (-(n : ℝ)) * negLaplacian (cutoffRiesz 1 α) (ε⁻¹ • y)) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [negLaplacian_cutoffRiesz_scale hε α y, show -α - 2 = -(n : ℝ) by dsimp only [α]; ring]
  rw [hscale_lhs]
  have hΨ₁_cont : Continuous (negLaplacian (cutoffRiesz (n := n) 1 α)) :=
    (contDiff_negLaplacian (contDiff_cutoffRiesz (n := n) zero_lt_one α)).continuous
  change (∫ y, w y * (ε ^ (-(n : ℝ)) * negLaplacian (cutoffRiesz (n := n) 1 α) (ε⁻¹ • y))) =
    ∫ z, w (ε • z) * negLaplacian (cutoffRiesz (n := n) 1 α) z
  generalize negLaplacian (cutoffRiesz (n := n) 1 α) = Ψ₁ at hΨ₁_cont ⊢
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y * (ε ^ (-(n : ℝ)) * Ψ₁ (ε⁻¹ • y))
  have hg_cont : Continuous g :=
    hw_cd.continuous.mul ((continuous_const (y := ε ^ (-(n : ℝ)))).mul
      (hΨ₁_cont.comp ((continuous_const (y := ε⁻¹)).smul continuous_id)))
  have hg_int : Integrable g volume :=
    hg_cont.integrable_of_hasCompactSupport (μ := volume) hw_cpt.mul_right
  have hmap : Measure.map (fun z : EuclideanSpace ℝ (Fin n) ↦ ε • z) volume =
      ENNReal.ofReal ((ε ^ n)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume hε.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hε n))]
  have hsmul_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ε • z) :=
    (continuous_const (y := ε)).smul continuous_id
  have hchg : (∫ y, g y ∂Measure.map (fun z : EuclideanSpace ℝ (Fin n) ↦ ε • z) volume) =
      ∫ z, g (ε • z) :=
    MeasureTheory.integral_map hsmul_cont.aemeasurable
      (by rw [hmap]; exact hg_int.aestronglyMeasurable.smul_measure _)
  rw [hmap, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hε.le n)), smul_eq_mul] at hchg
  have h_eps_cancel : ε ^ n * ε ^ (-(n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast ε n, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  change (∫ y, g y) = _
  rw [show (∫ y, g y) = ε ^ n * ((ε ^ n)⁻¹ * ∫ y, g y) by
    rw [mul_inv_cancel_left₀ (pow_pos hε n).ne'], hchg, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [g]
  rw [inv_smul_smul₀ hε.ne', ← mul_assoc, mul_right_comm (ε ^ n), ← mul_assoc,
    h_eps_cancel, one_mul, mul_comm]

/-- Base Green identity for the Newtonian kernel $\|y\|^{-(n - 2)}$ ($n \ge 3$):
$$\int_{\mathbb{R}^n} (-\Delta w)(y) \|y\|^{-(n - 2)}\,dy = (n - 2)\omega_{n-1}\, w(0).$$ -/
private lemma integral_negLaplacian_mul_rpow_base {n : ℕ} (hn3 : 3 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiff ℝ ∞ w) (hw_cpt : HasCompactSupport w) :
    (∫ y : EuclideanSpace ℝ (Fin n), negLaplacian w y * ‖y‖ ^ (-((n : ℝ) - 2))) =
      ((n : ℝ) - 2) * MvPolynomial.sphereSurfaceArea n * w 0 := by
  let α : ℝ := (n : ℝ) - 2
  let Ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := negLaplacian (cutoffRiesz 1 α)
  have hΨ₁_cd : ContDiff ℝ ∞ Ψ₁ := contDiff_negLaplacian (contDiff_cutoffRiesz zero_lt_one α)
  have hΨ₁_cpt : HasCompactSupport Ψ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun z hz ↦ by
      rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; apply hz
      dsimp only [Ψ₁]
      rw [negLaplacian_cutoffRiesz_one_eq_of_two_lt α hgt,
        show (n : ℝ) - 2 - α = 0 by dsimp only [α]; ring, mul_zero, zero_mul]
  have hlhs_lim :
      Tendsto (fun m : ℕ ↦ ∫ y, negLaplacian w y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y)
        atTop (𝓝 (∫ y, negLaplacian w y * ‖y‖ ^ (-α))) := by
    refine tendsto_integral_mul_cutoffRiesz (by omega) (contDiff_negLaplacian hw_cd).continuous ?_
    have hsub := integrable_mul_norm_sub_rpow (d := 2) (by norm_num) (by omega)
      (contDiff_negLaplacian hw_cd).continuous.norm
      (hasCompactSupport_negLaplacian_iterate 1 hw_cpt).norm 0
    refine hsub.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [α]; simp [sub_eq_add_neg]
  have hrhs_lim :
      Tendsto (fun m : ℕ ↦ ∫ z, w (((m + 1 : ℝ)⁻¹) • z) * Ψ₁ z)
        atTop (𝓝 (w 0 * ∫ z, Ψ₁ z)) := by
    obtain ⟨Cw, hCw_pos, hCw_bnd⟩ : ∃ Cw : ℝ, 0 < Cw ∧
        ∀ y : EuclideanSpace ℝ (Fin n), |w y| ≤ Cw := by
      obtain ⟨M, hM⟩ := hw_cpt.exists_bound_of_continuous hw_cd.continuous
      exact ⟨max M 1, by positivity, fun y ↦ (hM y).trans (le_max_left M 1)⟩
    have hlim_pull : (w 0 * ∫ z, Ψ₁ z) = ∫ z, w 0 * Ψ₁ z := by
      rw [MeasureTheory.integral_const_mul]
    rw [hlim_pull]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ Cw * |Ψ₁ z|)
      (fun m ↦ (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
        w (((m + 1 : ℝ)⁻¹) • z) * Ψ₁ z)).aestronglyMeasurable)
      ((hΨ₁_cd.continuous.norm.integrable_of_hasCompactSupport hΨ₁_cpt.norm).const_mul Cw)
      (fun m ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCw_bnd _) (abs_nonneg _)
    · have hsmul_lim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ)⁻¹) • z) atTop
          (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z
      exact (hw_cd.continuous.continuousAt.tendsto.comp hsmul_lim).mul_const (Ψ₁ z)
  have hibp_fun :
      (fun m : ℕ ↦ ∫ y, negLaplacian w y * cutoffRiesz ((m + 1 : ℝ)⁻¹) α y) =
        fun m : ℕ ↦ ∫ z, w (((m + 1 : ℝ)⁻¹) • z) * Ψ₁ z := funext fun m ↦
    integral_negLaplacian_mul_cutoffRiesz_eq hw_cd hw_cpt (inv_pos.mpr (by positivity))
  rw [hibp_fun] at hlhs_lim
  rw [tendsto_nhds_unique hlhs_lim hrhs_lim]
  dsimp only [Ψ₁, α]
  rw [integral_negLaplacian_cutoffRiesz_one hn3]; ring

/-- Iterated Green identity for $(-\Delta)^k w$ ($1 \le k$, $2k < n$). -/
private lemma integral_negLaplacian_iterate_mul_rpow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiff ℝ ∞ w) (hw_cpt : HasCompactSupport w) :
    (∫ y : EuclideanSpace ℝ (Fin n), (negLaplacian^[k]) w y * ‖y‖ ^ (-((n : ℝ) - 2 * k))) =
      (2 ^ (2 * k - 1) * ((k - 1).factorial : ℝ) *
        (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 - k)) *
        MvPolynomial.sphereSurfaceArea n) * w 0 := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    simp only [Function.iterate_one, Nat.cast_one, mul_one, Nat.sub_self, Nat.factorial_zero]
    rw [integral_negLaplacian_mul_rpow_base (by omega) hw_cd hw_cpt]
    have ha_pos : 0 < (n : ℝ) / 2 - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    have hgam : Real.Gamma ((n : ℝ) / 2) = ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2 - 1) := by
      conv_lhs => rw [show (n : ℝ) / 2 = ((n : ℝ) / 2 - 1) + 1 by ring]
      exact Real.Gamma_add_one ha_pos.ne'
    have hgam_ne : Real.Gamma ((n : ℝ) / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    rw [hgam, mul_div_cancel_right₀ _ hgam_ne]; ring
  | succ k hk1 ih =>
    rw [Function.iterate_succ_apply',
      integral_negLaplacian_mul_rpow_step (by omega) hkn
        (contDiff_negLaplacian_iterate k hw_cd) (hasCompactSupport_negLaplacian_iterate k hw_cpt),
      Nat.add_sub_cancel]
    have hih : (∫ y : EuclideanSpace ℝ (Fin n),
        (negLaplacian^[k]) w y * ‖y‖ ^ (-((n : ℝ) - 2 * ((k + 1 : ℕ) - 1)))) =
        (2 ^ (2 * k - 1) * ((k - 1).factorial : ℝ) *
          (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 - k)) *
          MvPolynomial.sphereSurfaceArea n) * w 0 := by
      have heq : (∫ y : EuclideanSpace ℝ (Fin n),
          (negLaplacian^[k]) w y * ‖y‖ ^ (-((n : ℝ) - 2 * ((k + 1 : ℕ) - 1)))) =
          ∫ y : EuclideanSpace ℝ (Fin n), (negLaplacian^[k]) w y * ‖y‖ ^ (-((n : ℝ) - 2 * k)) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        push_cast; ring_nf
      rw [heq]; exact ih (by omega)
    rw [hih]
    let A : ℝ := (n : ℝ) / 2 - ((k : ℝ) + 1)
    have ha_pos : 0 < A := by
      have : (2 * (k + 1) : ℝ) < n := by exact_mod_cast hkn
      dsimp only [A]; linarith
    have hA_ne : A ≠ 0 := ha_pos.ne'
    have hgam : Real.Gamma ((n : ℝ) / 2 - (k : ℝ)) = A * Real.Gamma A := by
      conv_lhs => rw [show (n : ℝ) / 2 - (k : ℝ) = A + 1 by dsimp only [A]; ring]
      exact Real.Gamma_add_one hA_ne
    have hgam_ne : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
    have hpow : (2 : ℝ) ^ (2 * (k + 1) - 1) = 4 * (2 : ℝ) ^ (2 * k - 1) := by
      rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; ring
    have hnum : (n : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) = 2 * A := by
      push_cast; dsimp only [A]; ring
    rw [hnum, hgam, hfact, hpow]
    push_cast
    change 2 * A * (2 * ((k : ℝ) + 1) - 2) *
        (2 ^ (2 * k - 1) * ↑(k - 1).factorial *
          (Real.Gamma ((n : ℝ) / 2) / (A * Real.Gamma A)) *
          MvPolynomial.sphereSurfaceArea n * w 0) =
      4 * 2 ^ (2 * k - 1) * (↑k * ↑(k - 1).factorial) *
        (Real.Gamma ((n : ℝ) / 2) / Real.Gamma A) *
        MvPolynomial.sphereSurfaceArea n * w 0
    field_simp [hA_ne, hgam_ne]; ring

/-- Exact Riesz-potential inversion of $(-\Delta)^k$ for $0 < d < n$ with $d = 2k$:
$$\mathcal{N}_d((-\Delta)^k u)(x) =
  \frac{2^d \pi^{d/2} \Gamma(n/2)}{\Gamma((n - d)/2)}\, u(x).$$ -/
theorem dPlaneNormal_negLaplacian_iterate_eq {n d k : ℕ} (hd0 : 0 < d) (hdn : d < n)
    (hdk : d = 2 * k) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiff ℝ ∞ u) (hu_cpt : HasCompactSupport u)
    (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) ((negLaplacian^[k]) u) x =
      (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) /
        Real.Gamma (((n : ℝ) - (d : ℝ)) / 2)) * u x := by
  have hk1 : 1 ≤ k := by omega
  have hkn : 2 * k < n := by omega
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (x - y)
  have hw_cd : ContDiff ℝ ∞ w := hu_cd.comp (contDiff_const.sub contDiff_id)
  have hw_cpt : HasCompactSupport w := hu_cpt.comp_homeomorph (Homeomorph.subLeft x)
  have hiter_sub : ∀ j : ℕ, ∀ y : EuclideanSpace ℝ (Fin n),
      (negLaplacian^[j]) w y = (negLaplacian^[j]) u (x - y) := fun j ↦ by
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (negLaplacian^[j]) w = fun z ↦ (negLaplacian^[j]) u (x - z) := funext ih
      rw [heq]
      dsimp only [negLaplacian]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let v : EuclideanSpace ℝ (Fin n) → ℝ := (negLaplacian^[j]) u
      have hv_cd : ContDiff ℝ ∞ v := contDiff_negLaplacian_iterate j hu_cd
      let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have hd1 : ∀ z, fderiv ℝ (fun p ↦ v (x - p)) z ei = -fderiv ℝ v (x - z) ei := fun z ↦ by
        have hcomp := ((hv_cd.differentiable (by simp)) (x - z)).hasFDerivAt.comp z
          ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
        rw [show (fun p ↦ v (x - p)) = v ∘ HSub.hSub x from rfl, hcomp.fderiv]; simp
      have hd1_fun : (fun z ↦ fderiv ℝ (fun p ↦ v (x - p)) z ei) =
          fun z ↦ -fderiv ℝ v (x - z) ei := funext hd1
      rw [hd1_fun]
      have hv1_cd : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ v p ei) := contDiff_coordPartial i hv_cd
      have hcomp2 := (((hv1_cd.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).neg
      rw [show (fun z ↦ -fderiv ℝ v (x - z) ei) = -(fun p ↦ fderiv ℝ v p ei) ∘ HSub.hSub x
        from rfl, hcomp2.fderiv]
      dsimp only [v, ei]; simp
  rw [dPlaneNormal_eq_integral_sub hd0 hdn
    (contDiff_negLaplacian_iterate k hu_cd).continuous
    (hasCompactSupport_negLaplacian_iterate k hu_cpt) x]
  have hcongr :
      (∫ y : EuclideanSpace ℝ (Fin n),
        (negLaplacian^[k]) u (x - y) * ‖y‖ ^ (-((n : ℝ) - (d : ℝ)))) =
        ∫ y : EuclideanSpace ℝ (Fin n), (negLaplacian^[k]) w y * ‖y‖ ^ (-((n : ℝ) - 2 * k)) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [hiter_sub k y, hdk]; push_cast; rfl
  rw [hcongr, integral_negLaplacian_iterate_mul_rpow hk1 hkn hw_cd hw_cpt]
  dsimp only [w]
  rw [sub_zero, hdk, MvPolynomial.sphereSurfaceArea_def (2 * k),
    MvPolynomial.sphereSurfaceArea_def n]
  have hωn_ne : (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) ≠ 0 :=
    (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
  have hgam_k : Real.Gamma ((2 * k : ℕ) / 2 : ℝ) = ((k - 1).factorial : ℝ) := by
    have hk_eq : ((2 * k : ℕ) : ℝ) / 2 = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h := Nat.cast_sub (R := ℝ) hk1; push_cast at h; exact h
      push_cast; linarith
    rw [hk_eq, Real.Gamma_nat_eq_factorial]
  have hfact_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow2 : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (2 * k - 1) * 2 := by
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
  rw [hgam_k, hpow2]
  push_cast
  rw [show 2 * (k : ℝ) / 2 = (k : ℝ) by ring,
    show ((n : ℝ) - 2 * (k : ℝ)) / 2 = (n : ℝ) / 2 - (k : ℝ) by ring]
  field_simp [hωn_ne, hfact_ne]

/-- **Non-unique continuation for the even-dimensional $d$-plane normal operator (direct
polyharmonic Riesz-potential proof)**: for $0 < d < n$ even and any bounded open set
$U \subset \mathbb{R}^n$, choosing a nontrivial $u \in C_c^\infty(\mathbb{R}^n)$ supported in
$U$ (or any open ball outside $U$) and setting $f = (-\Delta)^{d/2} u$ yields
$f \in C_c^\infty(\mathbb{R}^n)$ with $f \neq 0$, $f|_U = 0$, and $\mathcal{N}_d f|_U = 0$. -/
theorem exists_dPlaneNormal_counterexample_of_even_via_laplacian {n d : ℕ} (hd0 : 0 < d)
    (hdn : d < n) (hd_even : Even d) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_bdd : Bornology.IsBounded U) (hU_open : IsOpen U) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      f ≠ 0 ∧
      (∀ x ∈ U, f x = 0) ∧
      (∀ x ∈ U, dPlaneNormal (d := d) f x = 0) := by
  obtain ⟨k, hdk⟩ := hd_even
  have hdk2 : d = 2 * k := by omega
  obtain ⟨R, hR_pos, hU_sub⟩ : ∃ R : ℝ, 0 < R ∧ U ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_ball 0
    exact ⟨max R₀ 1, by positivity, hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (R + 2)
  have hx₀_norm : ‖x₀‖ = R + 2 := by
    simp [x₀, abs_of_pos (by linarith : 0 < R + 2)]
  obtain ⟨u, hu_supp, _, hu_cd_top, _, hu_one⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball x₀ 1) (x := x₀) (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds x₀ zero_lt_one)
  have hu_cd : ContDiff ℝ ∞ u := hu_cd_top.of_le (by exact_mod_cast le_top)
  have hu_cpt : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ 1)
      ((subset_tsupport u).trans (hu_supp.trans Metric.ball_subset_closedBall))
  have hu_U : ∀ x ∈ U, u x = 0 := fun x hx ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb1 := hu_supp hmem
    have hbR := hU_sub hx
    rw [Metric.mem_ball, dist_eq_norm] at hb1
    rw [Metric.mem_ball, dist_zero_right] at hbR
    have htri := norm_sub_norm_le x₀ x
    rw [hx₀_norm, norm_sub_rev] at htri
    linarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := (negLaplacian^[k]) u
  refine ⟨f, contDiff_negLaplacian_iterate k hu_cd,
    hasCompactSupport_negLaplacian_iterate k hu_cpt, ?_,
    fun x hx ↦ negLaplacian_iterate_eq_zero_of_eqOn_open k hU_open hu_U hx,
    fun x hx ↦ ?_⟩
  · intro hf0
    have h0 : dPlaneNormal (d := d) f x₀ = 0 := by
      rw [hf0, dPlaneNormal_eq_integral_sub hd0 hdn continuous_zero HasCompactSupport.zero x₀]
      simp
    rw [dPlaneNormal_negLaplacian_iterate_eq hd0 hdn hdk2 hu_cd hu_cpt x₀] at h0
    have ha_pos : 0 < ((n : ℝ) - (d : ℝ)) / 2 := by
      have : (d : ℝ) < n := Nat.cast_lt.mpr hdn
      linarith
    have hc_pos : 0 < 2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) /
        Real.Gamma (((n : ℝ) - (d : ℝ)) / 2) :=
      div_pos (mul_pos (mul_pos (pow_pos two_pos d) (Real.rpow_pos_of_pos Real.pi_pos _))
        (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) two_pos)))
        (Real.Gamma_pos_of_pos ha_pos)
    rw [hu_one, mul_one] at h0
    exact hc_pos.ne' h0
  · rw [dPlaneNormal_negLaplacian_iterate_eq hd0 hdn hdk2 hu_cd hu_cpt x, hu_U x hx, mul_zero]

end NormalOperatorCounterexample

section UnboundedDomainUniqueness

/-- The open $\varepsilon$-neighborhood
$\{x \in \mathbb{R}^n \mid \exists i,\, |x_i| < \varepsilon\}$ of the union of the coordinate
hyperplanes in $\mathbb{R}^n$. -/
def coordinateHyperplanesNbhd (n : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ i : Fin n, |x i| < ε}

/-- Definitional unfolding of `coordinateHyperplanesNbhd`. -/
lemma coordinateHyperplanesNbhd_def (n : ℕ) (ε : ℝ) :
    coordinateHyperplanesNbhd n ε = {x | ∃ i : Fin n, |x i| < ε} := rfl

/-- The coordinate-hyperplane neighborhood `coordinateHyperplanesNbhd n ε` is open in
$\mathbb{R}^n$. -/
theorem isOpen_coordinateHyperplanesNbhd (n : ℕ) (ε : ℝ) :
    IsOpen (coordinateHyperplanesNbhd n ε) := by
  have heq : coordinateHyperplanesNbhd n ε =
      ⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| < ε} := by
    ext x; simp [coordinateHyperplanesNbhd]
  rw [heq]
  refine isOpen_iUnion fun i ↦ ?_
  exact isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- For $d > 0$ and $\varepsilon > 0$, every affine $d$-plane in $\mathbb{R}^n$ intersects
`coordinateHyperplanesNbhd n ε` (in fact, it intersects a coordinate hyperplane $x_i = 0$). -/
theorem coordinateHyperplanesNbhd_meets_all_dPlanes {n d : ℕ} (hd0 : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (ξ : AffineDPlane n d) :
    (ξ.carrier ∩ coordinateHyperplanesNbhd n ε).Nonempty := by
  have hfin : 0 < Module.finrank ℝ ↥ξ.dir := by rw [ξ.finrank_dir]; exact hd0
  have : Nontrivial ↥ξ.dir := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := exists_ne (0 : ↥ξ.dir)
  have hv_ne' : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hex_i : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv_ne'
    ext i; exact hall i
  obtain ⟨i, hvi⟩ := hex_i
  let t : ℝ := -(ξ.offset i) / v i
  refine ⟨t • v + ξ.offset, ?_, ?_⟩
  · rw [AffineDPlane.mem_carrier_iff, add_sub_cancel_right]
    exact ξ.dir.smul_mem t hv_mem
  · refine ⟨i, ?_⟩
    have hcoord : (t • v + ξ.offset) i = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hvi]
      ring
    rw [hcoord, abs_zero]
    exact hε

/-- **Global uniqueness when $U$ meets all $d$-planes**: if $U \subset \mathbb{R}^n$ intersects
every affine $d$-plane ($d < n$) and $f \in C_c(\mathbb{R}^n)$ satisfies $R_d f(\xi) = 0$ for
every $\xi$ meeting $U$, then $f = 0$. -/
theorem eq_zero_of_dPlaneTransform_eq_zero_of_forall_meets {n d : ℕ} (hdn : d < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_meets : ∀ ξ : AffineDPlane n d, (ξ.carrier ∩ U).Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (hf_zero : ∀ ξ : AffineDPlane n d, (ξ.carrier ∩ U).Nonempty → dPlaneTransform f ξ = 0) :
    f = 0 :=
  eq_zero_of_dPlaneTransform_eq_zero hdn hf_cont hf_cpt fun ξ ↦ hf_zero ξ (hU_meets ξ)

end UnboundedDomainUniqueness

end Papers.arxiv_2502_07249
