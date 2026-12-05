module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03347.HigherDimDirichletForm

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Higher-Dimensional Lift Characterization and Projection Agreement

This module formalizes the higher-dimensional pullback characterization of functions with vanishing
fast weak derivatives and the exact projection agreement $E_n(\Phi_n f, \Phi_n g) = E(f, g)$
between the $(d+m)$-dimensional slow-fast Dirichlet form `higherDimSlowFastDirichletForm` and the
$d$-dimensional effective Dirichlet form `higherDimEffectiveDirichletForm`, together with the
isometric form-space embedding `higherDimLiftFormEmbedding`, from Sections 4.4 and 4.5 of Ayala,
Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms.

## Main declarations

* **Pullback weak derivatives**: `locallyIntegrable_comp_fst_fin`,
  `hasWeakLineDerivOn_comp_fst_fin`.
* **Vanishing fast weak derivative implies lift**:
  `hasWeakLineDerivOn_zero_snd_implies_higherDimLift`.
* **Domain equivalence and exact projection agreement**: `higherDimLiftEmbedding_mem_slowFast_iff`,
  `higherDimProjDirformagrees_bilinear_self`, `higherDimProjDirformagrees_bilinear`,
  `higherDimProjDirformagrees_eval`, `higherDimLiftFormEmbedding`.

## Source correspondence

Corresponds to `main.tex` lines `936-940` (§4.4) and `950-953`
(§4.5).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Common Box, Support, and Quadratic-Form Helpers -/

private lemma exists_abs_gt_of_notMem_closedBall {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {y : Fin k → ℝ}
    (hy : y ∉ Metric.closedBall (0 : Fin k → ℝ) R) : ∃ c : Fin k, R < |y c| := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  by_contra hall; push Not at hall
  have : ‖y‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr fun c ↦ by
    simpa [Real.norm_eq_abs] using hall c
  linarith

private lemma hasCompactSupport_of_box_vanish {d m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {H : (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hH : ∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin m, R ≤ |y c|) → H (x, y) = 0) :
    HasCompactSupport H :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Fin d → ℝ) R).prod (isCompact_closedBall (0 : Fin m → ℝ) R))
    fun p hp ↦ by
      by_contra hnot; refine hp ?_
      rw [Set.mem_prod, not_and_or] at hnot
      rcases hnot with hx | hy
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hH p.1 p.2 (Or.inl hx.le)
      · obtain ⟨c, hc⟩ := exists_abs_gt_of_notMem_closedBall hR hy
        exact hH p.1 p.2 (Or.inr ⟨c, hc.le⟩)

private lemma abs_ge_of_notMem_Ioc {R t : ℝ} (hR : 0 ≤ R) (ht : t ∉ Set.Ioc (-R) R) : R ≤ |t| := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h1 | h2
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private lemma abs_gt_of_notMem_Icc {R t : ℝ} (hR : 0 ≤ R) (ht : t ∉ Set.Icc (-R) R) : R < |t| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma dotProduct_mul_transpose_eq_sum_sq {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℝ)
    (w : Fin d → ℝ) :
    dotProduct w ((A * A.transpose) *ᵥ w) = ∑ ℓ : Fin r, (∑ i : Fin d, A i ℓ * w i) ^ 2 := by
  calc dotProduct w ((A * A.transpose) *ᵥ w)
      = ∑ i : Fin d, ∑ j : Fin d, ∑ ℓ : Fin r, (A i ℓ * w i) * (A j ℓ * w j) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ = ∑ i : Fin d, ∑ ℓ : Fin r, ∑ j : Fin d, (A i ℓ * w i) * (A j ℓ * w j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ℓ : Fin r, ∑ i : Fin d, ∑ j : Fin d, (A i ℓ * w i) * (A j ℓ * w j) := Finset.sum_comm
    _ = ∑ ℓ : Fin r, (∑ i : Fin d, A i ℓ * w i) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm

/-! ### Section 4.4.8: Pullback Weak Derivatives in Higher Dimensions -/

/-- Pulling back a locally integrable function on $\mathbb{R}^d$ along `Prod.fst` preserves local
integrability on $\mathbb{R}^d \times \mathbb{R}^m$. -/
theorem locallyIntegrable_comp_fst_fin {d m : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ u p.1) volume := by
  intro p
  obtain ⟨s₁, hs₁, hint₁⟩ := hu p.1
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs₁
  let B : Set ((Fin d → ℝ) × (Fin m → ℝ)) := Metric.ball p.1 δ ×ˢ Metric.ball p.2 1
  have hB_nhds : B ∈ 𝓝 p := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hδ) (Metric.ball_mem_nhds p.2 zero_lt_one)
  refine ⟨B, hB_nhds, ?_⟩
  have h1 : IntegrableOn u (Metric.ball p.1 δ) volume := hint₁.mono_set hsub
  have h2 : IntegrableOn (fun _ : Fin m → ℝ ↦ (1 : ℝ)) (Metric.ball p.2 1) volume :=
    integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using h1.mul_prod h2

private lemma hasCompactSupport_slice_fst_fin {d m : ℕ}
    {φ : (Fin d → ℝ) × (Fin m → ℝ) → ℝ} (hφc : HasCompactSupport φ) (y : Fin m → ℝ) :
    HasCompactSupport (fun x ↦ φ (x, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.image continuous_fst)
    fun x hx ↦ ⟨(x, y), subset_closure hx, rfl⟩

private lemma lineDeriv_fst_fin_eq {d m : ℕ} {φ : (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x v : Fin d → ℝ) (y : Fin m → ℝ) :
    lineDeriv ℝ φ (x, y) (v, 0) = lineDeriv ℝ (fun x' ↦ φ (x', y)) x v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (x, y) + t • (v, (0 : Fin m → ℝ))) (v, 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (v, (0 : Fin m → ℝ)) |>.const_add (x, y)
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd1 : HasFDerivAt φ (fderiv ℝ φ (x, y)) ((x, y) + (0 : ℝ) • (v, (0 : Fin m → ℝ))) := by
    simpa using (hφ.differentiable one_ne_zero (x, y)).hasFDerivAt
  have hφ_slice : ContDiff ℝ 1 (fun x' ↦ φ (x', y)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hfd2 : HasFDerivAt (fun x' ↦ φ (x', y)) (fderiv ℝ (fun x' ↦ φ (x', y)) x)
      (x + (0 : ℝ) • v) := by
    simpa using (hφ_slice.differentiable one_ne_zero x).hasFDerivAt
  have hd1 := hfd1.comp_hasDerivAt 0 h1
  have hd2 := hfd2.comp_hasDerivAt 0 h2
  have heq : (fun t : ℝ ↦ φ ((x, y) + t • (v, (0 : Fin m → ℝ)))) =
      fun t : ℝ ↦ φ (x + t • v, y) := funext fun t ↦ by simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [(hφ.differentiable one_ne_zero (x, y)).lineDeriv_eq_fderiv,
    (hφ_slice.differentiable one_ne_zero x).lineDeriv_eq_fderiv, ← hd1.deriv, ← hd2.deriv]
  change deriv (fun t : ℝ ↦ φ ((x, y) + t • (v, (0 : Fin m → ℝ)))) 0 =
    deriv (fun t : ℝ ↦ φ (x + t • v, y)) 0
  rw [heq]

private lemma insertNth_add_single {m' : ℕ} (a : Fin (m' + 1)) (t h : ℝ) (z : Fin m' → ℝ) :
    Fin.insertNth (α := fun _ ↦ ℝ) a (t + h) z =
      Fin.insertNth (α := fun _ ↦ ℝ) a t z + h • Pi.single a 1 := by
  ext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine a.succAboveCases ?_ (fun c ↦ ?_) b
  · simp [Fin.insertNth_apply_same]
  · simp

private lemma lineDeriv_snd_insertNth_eq {d m' : ℕ}
    {φ : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : Fin d → ℝ) (a : Fin (m' + 1)) (t : ℝ) (z : Fin m' → ℝ) :
    lineDeriv ℝ φ (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z) (0, Pi.single a 1) =
      deriv (fun s : ℝ ↦ φ (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) t := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z))
      (0, Pi.single a 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z) +
        (s - t) • ((0 : Fin d → ℝ), Pi.single a 1)) (0, Pi.single a 1) t := by
      simpa using ((hasDerivAt_id t).sub_const t).smul_const
        ((0 : Fin d → ℝ), Pi.single a (1 : ℝ)) |>.const_add
          (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    have : Fin.insertNth (α := fun _ ↦ ℝ) a s z =
        Fin.insertNth (α := fun _ ↦ ℝ) a (t + (s - t)) z := by ring_nf
    rw [this, insertNth_add_single]; simp [Prod.smul_mk, Prod.mk_add_mk]
  have hd := (hφ.differentiable one_ne_zero
    (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z)).hasFDerivAt.comp_hasDerivAt t hcurve
  rw [(hφ.differentiable one_ne_zero (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z)).lineDeriv_eq_fderiv]
  exact hd.deriv.symm

/-- Lifting a function `u : (Fin d → ℝ) → ℝ` with weak partial derivatives `du` along `Prod.fst`
yields weak partial derivatives `du i ∘ Prod.fst` in the slow directions `(Pi.single i 1, 0)` and
`0` in every fast direction `(0, Pi.single a 1)`. -/
theorem hasWeakLineDerivOn_comp_fst_fin {d m : ℕ} {u : (Fin d → ℝ) → ℝ}
    {du : Fin d → (Fin d → ℝ) → ℝ}
    (hu : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ u (du i) (Pi.single i 1)) :
    (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ u p.1)
        (fun p ↦ du i p.1) (Pi.single i 1, 0)) ∧
      (∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ u p.1)
        0 (0, Pi.single a 1)) := by
  have hu_loc0 : LocallyIntegrable u volume := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hconst : u = fun _ ↦ u 0 := funext fun x ↦ congrArg u (Subsingleton.elim x 0)
      rw [hconst]; exact continuous_const.locallyIntegrable
    · intro x
      simpa only [Opens.coe_top, nhdsWithin_univ] using
        (hu ⟨0, hd⟩).locallyIntegrableOn x (by simp)
  have hu_loc : LocallyIntegrableOn (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ u p.1)
      (⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) volume :=
    (locallyIntegrable_comp_fst_fin hu_loc0).locallyIntegrableOn _
  refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
  · have hdui_loc : LocallyIntegrableOn (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ du i p.1)
        (⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) volume :=
      (locallyIntegrable_comp_fst_fin fun x ↦ by
        simpa only [Opens.coe_top, nhdsWithin_univ] using
          (hu i).locallyIntegrableOn_deriv x (by simp)).locallyIntegrableOn _
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hu_loc, hdui_loc, fun φ ↦ ?_⟩
    have hL_int : Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
        lineDeriv ℝ (φ : _ → ℝ) p (Pi.single i 1, 0) • u p.1) volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ (Pi.single i 1, 0)
    have hR_int : Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
        (φ : _ → ℝ) p • du i p.1) volume :=
      TestFunction.integrable_smul φ hdui_loc
    rw [Measure.volume_eq_prod] at hL_int hR_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hL_int, integral_prod_symm _ hR_int,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    let ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
      ⟨fun x ↦ (φ : _ → ℝ) (x, y), φ.contDiff.comp (contDiff_id.prodMk contDiff_const),
        hasCompactSupport_slice_fst_fin φ.hasCompactSupport y, by simp⟩
    have heqL : (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) (x, y) (Pi.single i 1, 0) • u x) =
        fun x ↦ lineDeriv ℝ (ψ : _ → ℝ) x (Pi.single i 1) • u x :=
      funext fun x ↦ by rw [lineDeriv_fst_fin_eq (φ.contDiff.of_le (by simp)) x _ y]; rfl
    dsimp only; rw [heqL, (hu i).integral_lineDeriv_smul_eq_neg_integral_smul ψ]; rfl
  · cases m with
    | zero => exact Fin.elim0 a
    | succ m' =>
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hu_loc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
      have hL_int : Integrable (fun p : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) ↦
          lineDeriv ℝ (φ : _ → ℝ) p (0, Pi.single a 1) • u p.1) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ (0, Pi.single a 1)
      rw [Measure.volume_eq_prod] at hL_int
      rw [Measure.volume_eq_prod, integral_prod _ hL_int]
      simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
      obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball
        (0 : (Fin d → ℝ) × (Fin (m' + 1) → ℝ))
      let R : ℝ := max R₀ 1
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
      have hR : tsupport (φ : _ → ℝ) ⊆ Metric.ball (0 : (Fin d → ℝ) × (Fin (m' + 1) → ℝ)) R :=
        hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; simp_rw [smul_eq_mul]; rw [integral_mul_const]
      have h_mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) a).symm
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) a).symm
      have h_int_y : ∫ y : Fin (m' + 1) → ℝ,
          lineDeriv ℝ (φ : _ → ℝ) (x, y) (0, Pi.single a 1) ∂volume =
          ∫ q : ℝ × (Fin m' → ℝ),
            lineDeriv ℝ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a q.1 q.2)
              (0, Pi.single a 1) ∂volume := by
        simpa [e] using (h_mp.integral_comp' (g := fun y : Fin (m' + 1) → ℝ ↦
          lineDeriv ℝ (φ : _ → ℝ) (x, y) (0, Pi.single a 1))).symm
      rw [h_int_y]
      have h_cont_ld : Continuous (fun y : Fin (m' + 1) → ℝ ↦
          lineDeriv ℝ (φ : _ → ℝ) (x, y) (0, Pi.single a 1)) := by
        have hf : (fun y : Fin (m' + 1) → ℝ ↦
            lineDeriv ℝ (φ : _ → ℝ) (x, y) (0, Pi.single a 1)) =
            fun y ↦ fderiv ℝ (φ : _ → ℝ) (x, y) (0, Pi.single a 1) :=
          funext fun y ↦ (φ.contDiff.differentiable (by simp) (x, y)).lineDeriv_eq_fderiv
        rw [hf]
        exact ((φ.contDiff.continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const
      have h_cs_ld : HasCompactSupport (fun y : Fin (m' + 1) → ℝ ↦
          lineDeriv ℝ (φ : _ → ℝ) (x, y) (0, Pi.single a 1)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (φ.hasCompactSupport.isCompact.image continuous_snd) fun y hy ↦ ?_
        by_contra hnot
        have hnot_xy : (x, y) ∉ tsupport (φ : _ → ℝ) := fun hm ↦ hnot ⟨(x, y), hm, rfl⟩
        exact hy (TauCeti.lineDeriv_of_notMem_tsupport hnot_xy _)
      have hint_q : Integrable (fun q : ℝ × (Fin m' → ℝ) ↦
          lineDeriv ℝ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a q.1 q.2)
            (0, Pi.single a 1)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (h_mp.integrable_comp_emb e.measurableEmbedding).mpr
          (h_cont_ld.integrable_of_hasCompactSupport h_cs_ld)
      rw [Measure.volume_eq_prod, integral_prod_symm _ hint_q]
      have h_inner_zero : ∀ z : Fin m' → ℝ,
          ∫ t : ℝ, lineDeriv ℝ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z)
            (0, Pi.single a 1) ∂volume = 0 := fun z ↦ by
        have hslice_cd : ContDiff ℝ ∞
            (fun s : ℝ ↦ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) := by
          refine φ.contDiff.comp (contDiff_const.prodMk (contDiff_pi.mpr fun b ↦ ?_))
          refine a.succAboveCases ?_ (fun c ↦ ?_) b
          · simp only [Fin.insertNth_apply_same]; exact contDiff_id
          · simp only [Fin.insertNth_apply_succAbove]; exact contDiff_const
        have h_eq_d : (fun t : ℝ ↦ lineDeriv ℝ (φ : _ → ℝ)
            (x, Fin.insertNth (α := fun _ ↦ ℝ) a t z) (0, Pi.single a 1)) =
            fun t ↦ deriv (fun s ↦ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) t :=
          funext fun t ↦ lineDeriv_snd_insertNth_eq (φ.contDiff.of_le (by simp)) x a t z
        rw [h_eq_d]
        have hzero_pt : ∀ s : ℝ, R ≤ |s| →
            (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z) = 0 := fun s hs ↦ by
          by_contra hne
          have hball := Metric.mem_ball.mp (hR (subset_closure hne))
          rw [dist_zero_right, Prod.norm_def] at hball
          have hle1 : |s| ≤ ‖Fin.insertNth (α := fun _ ↦ ℝ) a s z‖ := by
            have := norm_le_pi_norm (Fin.insertNth (α := fun _ ↦ ℝ) a s z) a
            simpa [Fin.insertNth_apply_same, Real.norm_eq_abs] using this
          linarith [le_max_right ‖x‖ ‖Fin.insertNth (α := fun _ ↦ ℝ) a s z‖]
        have hsupp : Function.support (fun t : ℝ ↦
            deriv (fun s ↦ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) t) ⊆
            Set.Icc (-R) R := by
          intro t ht; by_contra hnot; refine ht ?_
          have hge := abs_gt_of_notMem_Icc hRpos.le hnot
          have hev : (fun s : ℝ ↦ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) =ᶠ[𝓝 t]
              0 := by
            filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hge] with s hs
            exact hzero_pt s hs.le
          exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        have hi : ∫ t : ℝ, deriv (fun s ↦
            (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) t =
            ∫ t in (-R)..R, deriv (fun s ↦
              (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) t := by
          rw [intervalIntegral.integral_of_le (by linarith),
            setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ))]
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
            by_contra fun hne ↦ ht (hsupp hne)
        have hcont_d : Continuous (fun t ↦
            deriv (fun s ↦ (φ : _ → ℝ) (x, Fin.insertNth (α := fun _ ↦ ℝ) a s z)) t) :=
          hslice_cd.continuous_deriv (by simp)
        rw [hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ (hslice_cd.differentiable (by simp) s).hasDerivAt)
            (hcont_d.intervalIntegrable (-R) R),
          hzero_pt R (by simp [abs_of_pos hRpos]),
          hzero_pt (-R) (by simp [abs_neg, abs_of_pos hRpos]), sub_self]
      simp_rw [h_inner_zero, integral_zero, zero_mul]; rfl

/-! ### Section 4.4.9: Vanishing Fast Weak Derivative Implies Lift -/

private lemma contDiff_update_param {d m : ℕ} (a : Fin m) :
    ContDiff ℝ ∞ (fun q : ((Fin d → ℝ) × (Fin m → ℝ)) × ℝ ↦
      (q.1.1, Function.update q.1.2 a q.2)) := by
  refine contDiff_fst.fst.prodMk (contDiff_pi.mpr fun b ↦ ?_)
  by_cases hb : b = a
  · subst hb; simp only [Function.update_self]; exact contDiff_snd
  · simp only [Function.update_of_ne hb]
    exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) b).comp contDiff_fst.snd

private lemma avgStep_one_coord {d m' : ℕ} (R : ℝ) (hR_le : (3 : ℝ) ≤ R)
    (b : ContDiffBump (0 : ℝ)) (hb : b.rOut = 2)
    {g : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ} (a : Fin (m' + 1))
    (hg : HasWeakLineDerivOn volume ⊤ g 0 (0, Pi.single a 1))
    {F : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ} (hF_cd : ContDiff ℝ ∞ F)
    (hF_out : ∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin (m' + 1), R ≤ |y c|) → F (x, y) = 0) :
    let η₀ := b.normed volume
    let avgF : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ :=
      fun p ↦ η₀ (p.2 a) * ∫ t in Set.Ioc (-R) R, F (p.1, Function.update p.2 a t) ∂volume
    ContDiff ℝ ∞ avgF ∧
      (∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin (m' + 1), R ≤ |y c|) → avgF (x, y) = 0) ∧
      ∫ p, F p * g p ∂volume = ∫ p, avgF p * g p ∂volume := by
  intro η₀ avgF
  have hR_nn : 0 ≤ R := by linarith
  have hη₀_cd : ContDiff ℝ ∞ η₀ := b.contDiff_normed
  have hη₀_int1 : ∫ s : ℝ, η₀ s = 1 := b.integral_normed
  have hη_out : ∀ s : ℝ, R ≤ |s| → η₀ s = 0 := fun s hs ↦ by
    refine image_eq_zero_of_notMem_tsupport ?_
    rw [b.tsupport_normed_eq, hb, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith
  have h_avg_cd : ContDiff ℝ ∞ avgF := by
    have hpar : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) ↦
        ∫ t in Set.Ioc (-R) R, F (p.1, Function.update p.2 a t) ∂volume) :=
      (hF_cd.comp (contDiff_update_param a)).parametric_integral isCompact_Icc
        Set.Ioc_subset_Icc_self (by simp [Real.volume_Ioc])
    exact (hη₀_cd.comp ((contDiff_apply ℝ (fun _ : Fin (m' + 1) ↦ ℝ) a).comp contDiff_snd)).mul hpar
  have h_avg_out : ∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin (m' + 1), R ≤ |y c|) → avgF (x, y) = 0 := by
    intro x y hxy; dsimp [avgF]
    rcases hxy with hx | ⟨c, hc⟩
    · have h0 : ∀ t : ℝ, F (x, Function.update y a t) = 0 := fun t ↦ hF_out x _ (Or.inl hx)
      simp [h0]
    · by_cases hca : c = a
      · subst hca; simp [hη_out (y c) hc]
      · have h0 : ∀ t : ℝ, F (x, Function.update y a t) = 0 := fun t ↦
          hF_out x _ (Or.inr ⟨c, by simpa [Function.update_of_ne hca] using hc⟩)
        simp [h0]
  refine ⟨h_avg_cd, h_avg_out, ?_⟩
  let ξ : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ := fun p ↦ F p - avgF p
  have hξ_cd : ContDiff ℝ ∞ ξ := hF_cd.sub h_avg_cd
  have hξ_out : ∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin (m' + 1), R ≤ |y c|) → ξ (x, y) = 0 :=
    fun x y hxy ↦ by simp [ξ, hF_out x y hxy, h_avg_out x y hxy]
  have h_Ioc_eq : ∀ x y, ∫ t in Set.Ioc (-R) R, F (x, Function.update y a t) ∂volume =
      ∫ t : ℝ, F (x, Function.update y a t) ∂volume := fun x y ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      hF_out x _ (Or.inr ⟨a, by rw [Function.update_self]; exact abs_ge_of_notMem_Ioc hR_nn ht⟩)
  have hξ_int0 : ∀ x y, ∫ s : ℝ, ξ (x, Function.update y a s) ∂volume = 0 := fun x y ↦ by
    have hF_slice_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ F (x, Function.update y a s)) :=
      hF_cd.comp ((contDiff_update_param a).comp
        ((contDiff_const (c := (x, y))).prodMk contDiff_id))
    have hF_slice_cs : HasCompactSupport (fun s : ℝ ↦ F (x, Function.update y a s)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun s hs ↦
        by_contra fun hnot ↦ hs (hF_out x _ (Or.inr ⟨a, by
          rw [Function.update_self]; exact (abs_gt_of_notMem_Icc hR_nn hnot).le⟩))
    have hi1 : Integrable (fun s : ℝ ↦ F (x, Function.update y a s)) volume :=
      hF_slice_cd.continuous.integrable_of_hasCompactSupport hF_slice_cs
    have h_upd : ∀ s : ℝ, avgF (x, Function.update y a s) =
        η₀ s * ∫ t : ℝ, F (x, Function.update y a t) ∂volume := fun s ↦ by
      dsimp [avgF]; rw [Function.update_self, h_Ioc_eq]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [Function.update_idem])
    have hi2 : Integrable (fun s : ℝ ↦ avgF (x, Function.update y a s)) volume := by
      simp_rw [h_upd]; exact b.integrable_normed.mul_const _
    have heq : (fun s : ℝ ↦ ξ (x, Function.update y a s)) =
        fun s ↦ F (x, Function.update y a s) - avgF (x, Function.update y a s) := rfl
    rw [heq, integral_sub hi1 hi2]
    simp_rw [h_upd]
    rw [integral_mul_const, hη₀_int1, one_mul, sub_self]
  let Ψ : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ := fun p ↦
    (p.2 a + R) * ∫ u in Set.Ioc (0 : ℝ) 1,
      ξ (p.1, Function.update p.2 a (-R + (p.2 a + R) * u)) ∂volume
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    have hya : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) ↦ p.2 a) :=
      (contDiff_apply ℝ (fun _ : Fin (m' + 1) ↦ ℝ) a).comp contDiff_snd
    have harg : ContDiff ℝ ∞ (fun q : ((Fin d → ℝ) × (Fin (m' + 1) → ℝ)) × ℝ ↦
        (q.1.1, Function.update q.1.2 a (-R + (q.1.2 a + R) * q.2))) :=
      (contDiff_update_param a).comp (contDiff_fst.prodMk
        (contDiff_const.add (((hya.comp contDiff_fst).add contDiff_const).mul contDiff_snd)))
    exact (hya.add contDiff_const).mul ((hξ_cd.comp harg).parametric_integral isCompact_Icc
      Set.Ioc_subset_Icc_self (by simp [Real.volume_Ioc]))
  have hΨ_eq : ∀ p, Ψ p = ∫ s in (-R)..(p.2 a), ξ (p.1, Function.update p.2 a s) := fun p ↦ by
    dsimp [Ψ]; rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_add_mul
      (f := fun s ↦ ξ (p.1, Function.update p.2 a s)) (a := (0 : ℝ)) (b := 1) (p.2 a + R) (-R)
  have hΨ_supp : HasCompactSupport Ψ := by
    refine hasCompactSupport_of_box_vanish hR_nn fun x y hxy ↦ ?_
    rcases hxy with hx | ⟨c, hc⟩
    · rw [hΨ_eq]
      have h0 : ∀ s, ξ (x, Function.update y a s) = 0 := fun s ↦ hξ_out x _ (Or.inl hx)
      simp [h0]
    · by_cases hca : c = a
      · subst hca
        rcases le_or_gt (y c) (-R) with hle | hgt
        · rw [hΨ_eq, intervalIntegral.integral_symm]
          have h0 : ∀ s ∈ Set.uIcc (y c) (-R), ξ (x, Function.update y c s) = 0 := fun s hs ↦ by
            rw [Set.uIcc_of_le hle] at hs
            refine hξ_out x _ (Or.inr ⟨c, ?_⟩)
            rw [Function.update_self, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
          rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, neg_zero]
        · have hge : R ≤ y c := by
            by_cases hp0 : 0 ≤ y c
            · rwa [abs_of_nonneg hp0] at hc
            · rw [abs_of_neg (not_le.mp hp0)] at hc; linarith
          have h_Ioc : ∫ s in (-R)..(y c), ξ (x, Function.update y c s) =
              ∫ s : ℝ, ξ (x, Function.update y c s) ∂volume := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
              hξ_out x _ (Or.inr ⟨c, ?_⟩)
            rw [Function.update_self]
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
            rcases hs with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hΨ_eq, h_Ioc, hξ_int0 x y]
      · rw [hΨ_eq]
        have h0 : ∀ s, ξ (x, Function.update y a s) = 0 := fun s ↦
          hξ_out x _ (Or.inr ⟨c, by simpa [Function.update_of_ne hca] using hc⟩)
        simp [h0]
  have hΨ_deriv : ∀ p, lineDeriv ℝ Ψ p (0, Pi.single a 1) = ξ p := fun p ↦ by
    have hcurve : HasDerivAt (fun h : ℝ ↦ p + h • ((0 : Fin d → ℝ), Pi.single a 1))
        ((0 : Fin d → ℝ), Pi.single a 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const
        ((0 : Fin d → ℝ), Pi.single a (1 : ℝ)) |>.const_add p
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ p) (p + (0 : ℝ) • ((0 : Fin d → ℝ), Pi.single a 1)) := by
      simpa using (hΨ_cd.differentiable (by simp) p).hasFDerivAt
    have hd1 := hfd.comp_hasDerivAt 0 hcurve
    have hcont_ξ : Continuous (fun s : ℝ ↦ ξ (p.1, Function.update p.2 a s)) :=
      (hξ_cd.comp ((contDiff_update_param a).comp
        ((contDiff_const (c := p)).prodMk contDiff_id))).continuous
    have hd2 : HasDerivAt (fun h : ℝ ↦ ∫ s in (-R)..(p.2 a + h),
        ξ (p.1, Function.update p.2 a s)) (ξ p) 0 := by
      have hftc : HasDerivAt (fun u ↦ ∫ s in (-R)..u, ξ (p.1, Function.update p.2 a s))
          (ξ (p.1, Function.update p.2 a (p.2 a))) (p.2 a + id (0 : ℝ)) := by
        simpa using intervalIntegral.integral_hasDerivAt_right
          (hcont_ξ.intervalIntegrable (-R) (p.2 a))
          hcont_ξ.stronglyMeasurable.stronglyMeasurableAtFilter hcont_ξ.continuousAt
      have hcomp := hftc.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ) |>.const_add (p.2 a))
      rw [mul_one, Function.update_eq_self] at hcomp; exact hcomp
    have heq : (fun h : ℝ ↦ Ψ (p + h • ((0 : Fin d → ℝ), Pi.single a 1))) =
        fun h : ℝ ↦ ∫ s in (-R)..(p.2 a + h), ξ (p.1, Function.update p.2 a s) := funext fun h ↦ by
      rw [hΨ_eq]
      have h1 : (p + h • ((0 : Fin d → ℝ), Pi.single a 1)).1 = p.1 := by simp
      have h2 : (p + h • ((0 : Fin d → ℝ), Pi.single a 1)).2 a = p.2 a + h := by simp
      have h3 : ∀ s, Function.update (p + h • ((0 : Fin d → ℝ), Pi.single a 1)).2 a s =
          Function.update p.2 a s := fun s ↦ by
        ext c; by_cases hc : c = a
        · subst hc; simp
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      simp_rw [h1, h2, h3]
    rw [(hΨ_cd.differentiable (by simp) p).lineDeriv_eq_fderiv, ← hd1.deriv]
    change deriv (fun h : ℝ ↦ Ψ (p + h • ((0 : Fin d → ℝ), Pi.single a 1))) 0 = ξ p
    rw [heq, hd2.deriv]
  have hweak_Ψ := ((TauCeti.hasWeakLineDerivOn_iff hg.locallyIntegrableOn
    locallyIntegrableOn_zero).mp hg) Ψ hΨ_cd hΨ_supp (by simp)
  have hξg_zero : ∫ p, ξ p * g p ∂volume = 0 := by
    simpa [hΨ_deriv, smul_eq_mul] using hweak_Ψ
  let φ₁ : 𝓓((⊤ : Opens ((Fin d → ℝ) × (Fin (m' + 1) → ℝ))), ℝ) :=
    ⟨F, hF_cd, hasCompactSupport_of_box_vanish hR_nn hF_out, by simp⟩
  let φ₂ : 𝓓((⊤ : Opens ((Fin d → ℝ) × (Fin (m' + 1) → ℝ))), ℝ) :=
    ⟨avgF, h_avg_cd, hasCompactSupport_of_box_vanish hR_nn h_avg_out, by simp⟩
  have hi1 : Integrable (fun p ↦ F p * g p) volume := by
    simpa [φ₁, smul_eq_mul] using TestFunction.integrable_smul φ₁ hg.locallyIntegrableOn
  have hi2 : Integrable (fun p ↦ avgF p * g p) volume := by
    simpa [φ₂, smul_eq_mul] using TestFunction.integrable_smul φ₂ hg.locallyIntegrableOn
  have hsub : (fun p ↦ ξ p * g p) = fun p ↦ F p * g p - avgF p * g p :=
    funext fun p ↦ by dsimp [ξ]; ring
  rw [hsub, integral_sub hi1 hi2, sub_eq_zero] at hξg_zero
  exact hξg_zero

private lemma hd_bump_props (m : ℕ) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let η : (Fin m → ℝ) → ℝ := fun y ↦ ∏ a : Fin m, b.normed volume (y a)
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ y, y ∉ Metric.closedBall (0 : Fin m → ℝ) 2 → η y = 0) ∧
      (∫ y : Fin m → ℝ, η y ∂volume = 1) ∧
      (∃ C : ℝ, ∀ y : Fin m → ℝ, ‖η y‖ ≤ C) := by
  intro b η
  have hη₀_cd : ContDiff ℝ ∞ (b.normed volume) := b.contDiff_normed
  have hη₀_tsupp : tsupport (b.normed volume) = Metric.closedBall 0 2 := b.tsupport_normed_eq
  have hη_out : ∀ y : Fin m → ℝ, y ∉ Metric.closedBall 0 2 → η y = 0 := fun y hy ↦ by
    obtain ⟨a, ha⟩ := exists_abs_gt_of_notMem_closedBall (by positivity) hy
    have h0 : b.normed volume (y a) = 0 := image_eq_zero_of_notMem_tsupport (by
      rw [hη₀_tsupp, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith)
    exact Finset.prod_eq_zero (Finset.mem_univ a) h0
  have hη_cd : ContDiff ℝ ∞ η := by
    have hgen : ∀ s : Finset (Fin m),
        ContDiff ℝ ∞ (fun y : Fin m → ℝ ↦ ∏ a ∈ s, b.normed volume (y a)) := fun s ↦ by
      classical
      refine Finset.induction_on s (by simpa using contDiff_const) fun a s ha ih ↦ ?_
      have heq : (fun y : Fin m → ℝ ↦ ∏ c ∈ insert a s, b.normed volume (y c)) =
          fun y ↦ b.normed volume (y a) * ∏ c ∈ s, b.normed volume (y c) :=
        funext fun y ↦ Finset.prod_insert ha
      rw [heq]; exact (hη₀_cd.comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) a)).mul ih
    exact hgen Finset.univ
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin m → ℝ) 2)
      fun y hy ↦ by_contra fun hnot ↦ hy (hη_out y hnot)
  have hη_int1 : ∫ y : Fin m → ℝ, η y ∂volume = 1 := by
    have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ : Fin m ↦ volume := rfl
    rw [hvol, integral_fintype_prod_eq_prod]
    simp [b.integral_normed]
  obtain ⟨C, hC⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cs
  exact ⟨hη_cd, hη_cs, hη_out, hη_int1, ⟨C, hC⟩⟩

private lemma locallyIntegrable_mollify_snd {d m : ℕ}
    {f : (Fin d → ℝ) × (Fin m → ℝ) → ℝ} (hf_loc : LocallyIntegrable f volume) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let η : (Fin m → ℝ) → ℝ := fun y ↦ ∏ a : Fin m, b.normed volume (y a)
    LocallyIntegrable (fun x : Fin d → ℝ ↦ ∫ y : Fin m → ℝ, η y * f (x, y) ∂volume) volume := by
  intro b η
  obtain ⟨hη_cd, _, hη_out, _, C, hC⟩ := hd_bump_props m
  intro x₀
  let K : Set ((Fin d → ℝ) × (Fin m → ℝ)) :=
    Metric.closedBall x₀ 1 ×ˢ Metric.closedBall (0 : Fin m → ℝ) 2
  have hf_K : IntegrableOn f K volume :=
    hf_loc.integrableOn_isCompact ((isCompact_closedBall x₀ 1).prod (isCompact_closedBall 0 2))
  have hf_prod : Integrable f
      ((volume.restrict (Metric.closedBall x₀ 1)).prod
        (volume.restrict (Metric.closedBall (0 : Fin m → ℝ) 2))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf_K
  have hmul_prod : Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ η p.2 * f p)
      ((volume.restrict (Metric.closedBall x₀ 1)).prod
        (volume.restrict (Metric.closedBall (0 : Fin m → ℝ) 2))) :=
    hf_prod.bdd_mul (hη_cd.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC p.2)
  have hint_left : IntegrableOn
      (fun x : Fin d → ℝ ↦ ∫ y in Metric.closedBall (0 : Fin m → ℝ) 2, η y * f (x, y))
      (Metric.closedBall x₀ 1) volume := hmul_prod.integral_prod_left
  have heq : (fun x : Fin d → ℝ ↦ ∫ y in Metric.closedBall (0 : Fin m → ℝ) 2, η y * f (x, y)) =
      fun x ↦ ∫ y : Fin m → ℝ, η y * f (x, y) ∂volume := funext fun x ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have h0 : η y = 0 := hη_out y hy
      simp [h0]
  rw [heq] at hint_left
  exact ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, hint_left⟩

/-- Any $g \in L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu)$ whose fast weak partial derivatives
$\partial_{y_a} g$ all vanish on $\mathbb{R}^d \times \mathbb{R}^m$ lies in the range of the
isometric lift `higherDimLiftEmbedding V Z_V hV`. -/
theorem hasWeakLineDerivOn_zero_snd_implies_higherDimLift {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ} (hV : IsHigherDimConfining V)
    (g : Lp ℝ 2 (higherDimGibbsMeasure V Z_V))
    (hg : ∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (g : _ → ℝ) 0 (0, Pi.single a 1)) :
    ∃ h : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V),
      higherDimLiftEmbedding V Z_V hV h = g := by
  cases m with
  | zero =>
    let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin 0 → ℝ) :=
      { toFun := fun x ↦ (x, Fin.elim0), invFun := Prod.fst,
        left_inv := fun _ ↦ rfl,
        right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _),
        measurable_toFun := measurable_id.prodMk measurable_const,
        measurable_invFun := measurable_fst }
    have hmp_e : MeasurePreserving e (higherDimMarginalGibbsMeasure V Z_V)
        (higherDimGibbsMeasure V Z_V) := by
      refine ⟨e.measurable, ?_⟩
      have hf := (measurePreserving_fst_higherDim hV Z_V).map_eq
      rw [← hf, Measure.map_map e.measurable measurable_fst]
      have hid : (e ∘ Prod.fst) = id := funext fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
      rw [hid, Measure.map_id]
    let h₀ : (Fin d → ℝ) → ℝ := fun x ↦ (g : _ → ℝ) (e x)
    have hh₀_mem : MemLp h₀ 2 (higherDimMarginalGibbsMeasure V Z_V) :=
      (Lp.memLp g).comp_measurePreserving hmp_e
    refine ⟨hh₀_mem.toLp h₀, Lp.ext ?_⟩
    filter_upwards [higherDimLiftEmbedding_ae_eq V Z_V hV (hh₀_mem.toLp h₀),
      (measurePreserving_fst_higherDim hV Z_V).quasiMeasurePreserving.ae_eq_comp
        hh₀_mem.coeFn_toLp] with p h1 h2
    have hp : e p.1 = p := Prod.ext rfl (Subsingleton.elim _ _)
    simpa [h₀, hp, Function.comp_def] using h1.trans h2
  | succ m' =>
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let η₀ : ℝ → ℝ := b.normed volume
    let η : (Fin (m' + 1) → ℝ) → ℝ := fun y ↦ ∏ a : Fin (m' + 1), η₀ (y a)
    obtain ⟨_, _, _, hη_int1, _⟩ := hd_bump_props (m' + 1)
    let h₀ : (Fin d → ℝ) → ℝ := fun x ↦ ∫ y : Fin (m' + 1) → ℝ, η y * (g : _ → ℝ) (x, y) ∂volume
    have hg_loc : LocallyIntegrable (g : _ → ℝ) volume := fun p ↦ by
      simpa only [Opens.coe_top, nhdsWithin_univ] using (hg 0).locallyIntegrableOn p (by simp)
    have hh₀_loc : LocallyIntegrable h₀ volume := locallyIntegrable_mollify_snd hg_loc
    have hdiff_loc : LocallyIntegrable (fun p : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) ↦
        (g : _ → ℝ) p - h₀ p.1) volume :=
      hg_loc.sub (locallyIntegrable_comp_fst_fin hh₀_loc)
    have hae_vol : (g : _ → ℝ) =ᵐ[volume] fun p ↦ h₀ p.1 := by
      have hsub0 : ∀ᵐ p ∂volume, (g : _ → ℝ) p - h₀ p.1 = 0 := by
        refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ hφc ↦ ?_
        obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_ball
          (0 : (Fin d → ℝ) × (Fin (m' + 1) → ℝ))
        let R : ℝ := max R₀ 3
        have hR_le : (3 : ℝ) ≤ R := le_max_right R₀ 3
        have hR_nn : 0 ≤ R := by linarith
        have hR : tsupport φ ⊆ Metric.ball (0 : (Fin d → ℝ) × (Fin (m' + 1) → ℝ)) R :=
          hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 3))
        have hφ_out : ∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin (m' + 1), R ≤ |y c|) → φ (x, y) = 0 := by
          intro x y hxy; by_contra hne
          have hball := Metric.mem_ball.mp (hR (subset_closure hne))
          rw [dist_zero_right, Prod.norm_def] at hball
          rcases hxy with hx | ⟨c, hc⟩
          · linarith [le_max_left ‖x‖ ‖y‖]
          · have : |y c| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y c
            linarith [le_max_right ‖x‖ ‖y‖]
        let avgStep (a : Fin (m' + 1)) (F : (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ) :
            (Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ :=
          fun p ↦ η₀ (p.2 a) * ∫ t in Set.Ioc (-R) R, F (p.1, Function.update p.2 a t) ∂volume
        let M : ℕ → ((Fin d → ℝ) × (Fin (m' + 1) → ℝ) → ℝ) :=
          Nat.rec φ fun k Mk ↦ if hk : k < m' + 1 then avgStep ⟨k, hk⟩ Mk else Mk
        have hM_prop : ∀ k : ℕ, ContDiff ℝ ∞ (M k) ∧
            (∀ x y, (R ≤ ‖x‖ ∨ ∃ c : Fin (m' + 1), R ≤ |y c|) → M k (x, y) = 0) ∧
            ∫ p, M k p * (g : _ → ℝ) p ∂volume = ∫ p, φ p * (g : _ → ℝ) p ∂volume := by
          intro k; induction k with
          | zero => exact ⟨hφ, hφ_out, rfl⟩
          | succ k ih =>
            dsimp [M]
            split_ifs with hk
            · have hstep := avgStep_one_coord R hR_le b rfl ⟨k, hk⟩ (hg ⟨k, hk⟩) ih.1 ih.2.1
              exact ⟨hstep.1, hstep.2.1, hstep.2.2.symm.trans ih.2.2⟩
            · exact ih
        have hM_form : ∀ k ≤ m' + 1, ∀ x y, M k (x, y) =
            (∏ c : Fin (m' + 1), if c.1 < k then η₀ (y c) else 1) *
              ∫ s : Fin (m' + 1) → ℝ,
                (∏ c : Fin (m' + 1), if k ≤ c.1 then η₀ (s c) else 1) *
                  φ (x, fun c ↦ if c.1 < k then s c else y c) ∂volume := by
          intro k; induction k with
          | zero =>
            intro _ x y
            simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one, one_mul, Nat.zero_le]
            rw [integral_mul_const]
            change φ (x, y) = (∫ s : Fin (m' + 1) → ℝ, η s ∂volume) * φ (x, y)
            rw [hη_int1, one_mul]
          | succ k ih =>
            intro hk x y
            have hk_lt : k < m' + 1 := Nat.lt_of_succ_le hk
            let a : Fin (m' + 1) := ⟨k, hk_lt⟩
            have hstep : M (k + 1) (x, y) =
                η₀ (y a) * ∫ t : ℝ, M k (x, Function.update y a t) ∂volume := by
              change (if h : k < m' + 1 then avgStep ⟨k, h⟩ (M k) else M k) (x, y) = _
              simp only [hk_lt, ↓reduceDIte]; dsimp [avgStep]; congr 1
              exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
                (hM_prop k).2.1 x _ (Or.inr ⟨a, by
                  rw [Function.update_self]; exact abs_ge_of_notMem_Ioc hR_nn ht⟩)
            rw [hstep]
            have hprod_upd : ∀ t : ℝ,
                (∏ c : Fin (m' + 1), if c.1 < k then η₀ (Function.update y a t c) else 1) =
                  ∏ c : Fin (m' + 1), if c.1 < k then η₀ (y c) else 1 := fun t ↦
              Finset.prod_congr rfl fun c _ ↦ by
                split_ifs with hc
                · have hne : c ≠ a := fun h ↦ by subst h; exact Nat.lt_irrefl k hc
                  rw [Function.update_of_ne hne]
                · rfl
            have h_outer : η₀ (y a) *
                (∏ c : Fin (m' + 1), if c.1 < k then η₀ (y c) else 1) =
                ∏ c : Fin (m' + 1), if c.1 < k + 1 then η₀ (y c) else 1 := by
              rw [Fin.prod_univ_succAbove _ a, Fin.prod_univ_succAbove _ a]
              have ha1 : ¬(a.1 < k) := Nat.lt_irrefl k
              have ha2 : a.1 < k + 1 := Nat.lt_succ_self k
              simp only [ha1, ha2, ↓reduceIte, one_mul]
              congr 1; refine Finset.prod_congr rfl fun c _ ↦ ?_
              have hne : (a.succAbove c).1 ≠ k := fun h ↦ Fin.succAbove_ne a c (Fin.ext h)
              have hiff : (a.succAbove c).1 < k + 1 ↔ (a.succAbove c).1 < k := by omega
              simp [hiff]
            have h_mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) a).symm
            let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) a).symm
            have h_inner : (∫ t : ℝ, ∫ s : Fin (m' + 1) → ℝ,
                (∏ c : Fin (m' + 1), if k ≤ c.1 then η₀ (s c) else 1) *
                  φ (x, fun c ↦ if c.1 < k then s c else Function.update y a t c) ∂volume ∂volume) =
                ∫ s' : Fin (m' + 1) → ℝ,
                  (∏ c : Fin (m' + 1), if k + 1 ≤ c.1 then η₀ (s' c) else 1) *
                    φ (x, fun c ↦ if c.1 < k + 1 then s' c else y c) ∂volume := by
              have h_inner_t : ∀ t : ℝ, (∫ s : Fin (m' + 1) → ℝ,
                  (∏ c : Fin (m' + 1), if k ≤ c.1 then η₀ (s c) else 1) *
                    φ (x, fun c ↦ if c.1 < k then s c else Function.update y a t c) ∂volume) =
                  ∫ z : Fin m' → ℝ,
                    (∏ c : Fin m', if k + 1 ≤ (a.succAbove c).1 then η₀ (z c) else 1) *
                      φ (x, fun c ↦ if c.1 < k + 1 then
                        Fin.insertNth (α := fun _ ↦ ℝ) a t z c else y c) ∂volume := by
                intro t
                have hcomp := (h_mp.integral_comp' (g := fun s : Fin (m' + 1) → ℝ ↦
                  (∏ c : Fin (m' + 1), if k ≤ c.1 then η₀ (s c) else 1) *
                    φ (x, fun c ↦ if c.1 < k then s c else Function.update y a t c))).symm
                rw [hcomp]
                have h_pt : ∀ q : ℝ × (Fin m' → ℝ),
                    (∏ c : Fin (m' + 1), if k ≤ c.1 then
                      η₀ (Fin.insertNth (α := fun _ ↦ ℝ) a q.1 q.2 c) else 1) *
                      φ (x, fun c ↦ if c.1 < k then
                        Fin.insertNth (α := fun _ ↦ ℝ) a q.1 q.2 c
                        else Function.update y a t c) =
                    η₀ q.1 * ((∏ c : Fin m', if k + 1 ≤ (a.succAbove c).1 then η₀ (q.2 c) else 1) *
                      φ (x, fun c ↦ if c.1 < k + 1 then
                        Fin.insertNth (α := fun _ ↦ ℝ) a t q.2 c else y c)) := by
                  intro q
                  rw [Fin.prod_univ_succAbove _ a]
                  have ha_le : k ≤ a.1 := le_refl k
                  simp only [ha_le, ↓reduceIte, Fin.insertNth_apply_same, mul_assoc]
                  congr 1; congr 1
                  · refine Finset.prod_congr rfl fun c _ ↦ ?_
                    rw [Fin.insertNth_apply_succAbove]
                    have hne : (a.succAbove c).1 ≠ k := fun h ↦ Fin.succAbove_ne a c (Fin.ext h)
                    have hiff : k ≤ (a.succAbove c).1 ↔ k + 1 ≤ (a.succAbove c).1 := by omega
                    simp [hiff]
                  · congr 2; ext c
                    refine a.succAboveCases ?_ (fun b' ↦ ?_) c
                    · simp [a, Function.update_self, Fin.insertNth_apply_same]
                    · have hne : a.succAbove b' ≠ a := Fin.succAbove_ne a b'
                      have hne' : (a.succAbove b').1 ≠ k := fun h ↦ hne (Fin.ext h)
                      have hiff : (a.succAbove b').1 < k ↔ (a.succAbove b').1 < k + 1 := by omega
                      simp only [hiff, Fin.insertNth_apply_succAbove, Function.update_of_ne hne]
                have hint_q : Integrable (fun q : ℝ × (Fin m' → ℝ) ↦
                    η₀ q.1 * ((∏ c : Fin m',
                      if k + 1 ≤ (a.succAbove c).1 then η₀ (q.2 c) else 1) *
                      φ (x, fun c ↦ if c.1 < k + 1 then
                        Fin.insertNth (α := fun _ ↦ ℝ) a t q.2 c else y c)))
                    (volume.prod volume) := by
                  have h2_cont : Continuous (fun z : Fin m' → ℝ ↦
                      (∏ c : Fin m', if k + 1 ≤ (a.succAbove c).1 then η₀ (z c) else 1) *
                        φ (x, fun c ↦ if c.1 < k + 1 then
                          Fin.insertNth (α := fun _ ↦ ℝ) a t z c else y c)) := by
                    refine (continuous_finsetProd _ fun c _ ↦ ?_).mul
                      (hφ.continuous.comp (continuous_const.prodMk (continuous_pi fun c ↦ ?_)))
                    · split_ifs
                      · exact b.continuous_normed.comp (continuous_apply c)
                      · exact continuous_const
                    · split_ifs
                      · refine a.succAboveCases ?_ (fun b' ↦ ?_) c
                        · simp only [Fin.insertNth_apply_same]; exact continuous_const
                        · simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply b'
                      · exact continuous_const
                  have h2_cs : HasCompactSupport (fun z : Fin m' → ℝ ↦
                      (∏ c : Fin m', if k + 1 ≤ (a.succAbove c).1 then η₀ (z c) else 1) *
                        φ (x, fun c ↦ if c.1 < k + 1 then
                          Fin.insertNth (α := fun _ ↦ ℝ) a t z c else y c)) := by
                    refine HasCompactSupport.of_support_subset_isCompact
                      (isCompact_closedBall (0 : Fin m' → ℝ) R) fun z hz ↦ ?_
                    by_contra hnot; refine hz ?_; dsimp only
                    obtain ⟨b', hb'⟩ := exists_abs_gt_of_notMem_closedBall hR_nn hnot
                    by_cases hlt : (a.succAbove b').1 < k + 1
                    · have h0 : φ (x, fun c ↦ if c.1 < k + 1 then
                          Fin.insertNth (α := fun _ ↦ ℝ) a t z c else y c) = 0 :=
                        hφ_out x _ (Or.inr ⟨a.succAbove b', by
                          simpa [hlt, Fin.insertNth_apply_succAbove] using hb'.le⟩)
                      rw [h0, mul_zero]
                    · have hge : k + 1 ≤ (a.succAbove b').1 := not_lt.mp hlt
                      have h0 : η₀ (z b') = 0 := image_eq_zero_of_notMem_tsupport (by
                        rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right,
                          Real.norm_eq_abs]; linarith)
                      have hp0 : (∏ c : Fin m',
                          if k + 1 ≤ (a.succAbove c).1 then η₀ (z c) else 1) = 0 :=
                        Finset.prod_eq_zero (Finset.mem_univ b') (by simp [hge, h0])
                      rw [hp0, zero_mul]
                  exact b.integrable_normed.mul_prod (h2_cont.integrable_of_hasCompactSupport h2_cs)
                have hpt' : (fun q : ℝ × (Fin m' → ℝ) ↦
                    (∏ c : Fin (m' + 1), if k ≤ c.1 then η₀ (e q c) else 1) *
                      φ (x, fun c ↦ if c.1 < k then e q c else Function.update y a t c)) =
                    fun q ↦ η₀ q.1 * ((∏ c : Fin m',
                      if k + 1 ≤ (a.succAbove c).1 then η₀ (q.2 c) else 1) *
                      φ (x, fun c ↦ if c.1 < k + 1 then
                        Fin.insertNth (α := fun _ ↦ ℝ) a t q.2 c else y c)) :=
                  funext h_pt
                rw [hpt', Measure.volume_eq_prod, integral_prod_symm _ hint_q]
                refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
                dsimp only; rw [integral_mul_const, b.integral_normed, one_mul]
              simp_rw [h_inner_t]
              have hcompR := (h_mp.integral_comp' (g := fun s' : Fin (m' + 1) → ℝ ↦
                (∏ c : Fin (m' + 1), if k + 1 ≤ c.1 then η₀ (s' c) else 1) *
                  φ (x, fun c ↦ if c.1 < k + 1 then s' c else y c))).symm
              rw [hcompR]
              have h_rhs_cont : Continuous (fun s' : Fin (m' + 1) → ℝ ↦
                  (∏ c : Fin (m' + 1), if k + 1 ≤ c.1 then η₀ (s' c) else 1) *
                    φ (x, fun c ↦ if c.1 < k + 1 then s' c else y c)) :=
                (continuous_finsetProd _ fun c _ ↦ by
                  split_ifs
                  · exact b.continuous_normed.comp (continuous_apply c)
                  · exact continuous_const).mul
                  (hφ.continuous.comp (continuous_const.prodMk (continuous_pi fun c ↦ by
                    split_ifs
                    · exact continuous_apply c
                    · exact continuous_const)))
              have h_rhs_cs : HasCompactSupport (fun s' : Fin (m' + 1) → ℝ ↦
                  (∏ c : Fin (m' + 1), if k + 1 ≤ c.1 then η₀ (s' c) else 1) *
                    φ (x, fun c ↦ if c.1 < k + 1 then s' c else y c)) := by
                refine HasCompactSupport.of_support_subset_isCompact
                  (isCompact_closedBall (0 : Fin (m' + 1) → ℝ) R) fun s' hs' ↦ ?_
                by_contra hnot; refine hs' ?_; dsimp only
                obtain ⟨c, hc⟩ := exists_abs_gt_of_notMem_closedBall hR_nn hnot
                by_cases hlt : c.1 < k + 1
                · have h0 : φ (x, fun c' ↦ if c'.1 < k + 1 then s' c' else y c') = 0 :=
                    hφ_out x _ (Or.inr ⟨c, by simpa [hlt] using hc.le⟩)
                  rw [h0, mul_zero]
                · have hge : k + 1 ≤ c.1 := not_lt.mp hlt
                  have h0 : η₀ (s' c) = 0 := image_eq_zero_of_notMem_tsupport (by
                    rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right,
                      Real.norm_eq_abs]; linarith)
                  have hp0 : (∏ c' : Fin (m' + 1),
                      if k + 1 ≤ c'.1 then η₀ (s' c') else 1) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hge, h0])
                  rw [hp0, zero_mul]
              have hint_R : Integrable (fun q : ℝ × (Fin m' → ℝ) ↦
                  (∏ c : Fin (m' + 1), if k + 1 ≤ c.1 then η₀ (e q c) else 1) *
                    φ (x, fun c ↦ if c.1 < k + 1 then e q c else y c)) (volume.prod volume) := by
                rw [← Measure.volume_eq_prod]
                exact (h_mp.integrable_comp_emb e.measurableEmbedding).mpr
                  (h_rhs_cont.integrable_of_hasCompactSupport h_rhs_cs)
              rw [Measure.volume_eq_prod, integral_prod _ hint_R]
              refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
              refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
              dsimp only [e]
              rw [Fin.prod_univ_succAbove _ a]
              have hnot_le : ¬(k + 1 ≤ a.1) := by dsimp [a]; omega
              simp [hnot_le]
            simp_rw [ih hk_lt.le, hprod_upd]
            rw [integral_const_mul, ← mul_assoc, h_outer, h_inner]
        let Φint : (Fin d → ℝ) → ℝ := fun x ↦ ∫ s : Fin (m' + 1) → ℝ, φ (x, s) ∂volume
        have hM_end : ∀ p, M (m' + 1) p = η p.2 * Φint p.1 := fun p ↦ by
          rw [hM_form (m' + 1) le_rfl p.1 p.2]
          have h1 : (∏ c : Fin (m' + 1), if c.1 < m' + 1 then η₀ (p.2 c) else 1) = η p.2 :=
            Finset.prod_congr rfl fun c _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd c.2 h
          have h2 : ∀ s : Fin (m' + 1) → ℝ,
              (∏ c : Fin (m' + 1), if m' + 1 ≤ c.1 then η₀ (s c) else 1) = 1 := fun s ↦
            Finset.prod_eq_one fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd c.2 (not_lt.mpr h)
          have h3 : ∀ s : Fin (m' + 1) → ℝ,
              (fun c : Fin (m' + 1) ↦ if c.1 < m' + 1 then s c else p.2 c) = s := fun s ↦
            funext fun c ↦ ite_eq_left_iff.mpr fun h ↦ absurd c.2 h
          simp_rw [h1, h2, h3, one_mul]; rfl
        let φ₁ : 𝓓((⊤ : Opens ((Fin d → ℝ) × (Fin (m' + 1) → ℝ))), ℝ) := ⟨φ, hφ, hφc, by simp⟩
        let φ₂ : 𝓓((⊤ : Opens ((Fin d → ℝ) × (Fin (m' + 1) → ℝ))), ℝ) :=
          ⟨M (m' + 1), (hM_prop (m' + 1)).1,
            hasCompactSupport_of_box_vanish hR_nn (hM_prop (m' + 1)).2.1, by simp⟩
        have hi1 : Integrable (fun p ↦ φ p * (g : _ → ℝ) p) volume := by
          simpa [φ₁, smul_eq_mul] using TestFunction.integrable_smul φ₁ (hg 0).locallyIntegrableOn
        have hi2 : Integrable (fun p ↦ Φint p.1 * (η p.2 * (g : _ → ℝ) p))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          have h0 : Integrable (fun p ↦ M (m' + 1) p * (g : _ → ℝ) p) volume := by
            simpa [φ₂, smul_eq_mul] using TestFunction.integrable_smul φ₂ (hg 0).locallyIntegrableOn
          exact h0.congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [hM_end p]; ring)
        have h_fst_vol : Integrable (fun p ↦ φ p * h₀ p.1) volume := by
          simpa [φ₁, smul_eq_mul] using TestFunction.integrable_smul φ₁
            ((locallyIntegrable_comp_fst_fin hh₀_loc).locallyIntegrableOn _)
        have h_fst : Integrable (fun p ↦ φ p * h₀ p.1) (volume.prod volume) := by
          rwa [← Measure.volume_eq_prod]
        have h_lhs : ∫ p, φ p * (g : _ → ℝ) p ∂volume = ∫ x, Φint x * h₀ x ∂volume := by
          rw [← (hM_prop (m' + 1)).2.2]
          have heq : (fun p ↦ M (m' + 1) p * (g : _ → ℝ) p) =
              fun p ↦ Φint p.1 * (η p.2 * (g : _ → ℝ) p) := funext fun p ↦ by rw [hM_end p]; ring
          rw [heq, Measure.volume_eq_prod, integral_prod _ hi2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [integral_const_mul]
        have h_rhs : ∫ p, φ p * h₀ p.1 ∂volume = ∫ x, Φint x * h₀ x ∂volume := by
          rw [Measure.volume_eq_prod, integral_prod _ h_fst]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [integral_mul_const]
        have h_sub_int : ∫ p, φ p • ((g : _ → ℝ) p - h₀ p.1) ∂volume =
            ∫ p, φ p * (g : _ → ℝ) p ∂volume - ∫ p, φ p * h₀ p.1 ∂volume := by
          have heq : (fun p ↦ φ p • ((g : _ → ℝ) p - h₀ p.1)) =
              fun p ↦ φ p * (g : _ → ℝ) p - φ p * h₀ p.1 :=
            funext fun p ↦ by simp [smul_eq_mul, mul_sub]
          rw [heq, integral_sub hi1 h_fst_vol]
        rw [h_sub_int, h_lhs, h_rhs, sub_self]
      filter_upwards [hsub0] with p hp; exact sub_eq_zero.mp hp
    have hae_mu : (g : _ → ℝ) =ᵐ[higherDimGibbsMeasure V Z_V] fun p ↦ h₀ p.1 :=
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq hae_vol
    have hmem2 : MemLp (fun p ↦ h₀ p.1) 2 (higherDimGibbsMeasure V Z_V) :=
      (Lp.memLp g).ae_eq hae_mu
    have hh₀_aem : AEStronglyMeasurable h₀ (higherDimMarginalGibbsMeasure V Z_V) :=
      hh₀_loc.aestronglyMeasurable.mono_ac
        (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
    have heLp_eq : eLpNorm (h₀ ∘ Prod.fst) 2 (higherDimGibbsMeasure V Z_V) =
        eLpNorm h₀ 2 (higherDimMarginalGibbsMeasure V Z_V) :=
      eLpNorm_comp_measurePreserving hh₀_aem (measurePreserving_fst_higherDim hV Z_V)
    have hh₀_mem : MemLp h₀ 2 (higherDimMarginalGibbsMeasure V Z_V) := by
      rw [memLp_iff, ← heLp_eq]; exact hmem2.eLpNorm_lt_top
    refine ⟨hh₀_mem.toLp h₀, Lp.ext ?_⟩
    filter_upwards [higherDimLiftEmbedding_ae_eq V Z_V hV (hh₀_mem.toLp h₀),
      (measurePreserving_fst_higherDim hV Z_V).quasiMeasurePreserving.ae_eq_comp hh₀_mem.coeFn_toLp,
      hae_mu] with p h1 h2 h3
    dsimp only [Function.comp_def] at h2; rw [h1, h2, h3]

/-! ### Section 4.4.10: Domain Equivalence and Exact Projection Agreement -/

private lemma sum_enorm_sq_eq_ofReal_quadForm {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℝ)
    (w : Fin d → ℝ) :
    ∑ ℓ : Fin r, ‖∑ i : Fin d, A i ℓ * w i‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (dotProduct w ((A * A.transpose) *ᵥ w)) := by
  have hrpow2 : ∀ s : ℝ, ‖s‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (s ^ 2) := fun s ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hrpow2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ sq_nonneg _, dotProduct_mul_transpose_eq_sum_sq]

private lemma sum_lintegral_sq_higherDimGibbs_eq {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
    (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    {v : Fin d → (Fin d → ℝ) → ℝ}
    (hv : ∀ i : Fin d, AEStronglyMeasurable (v i) (higherDimMarginalGibbsMeasure V Z_V)) :
    ∑ ℓ : Fin d', ∫⁻ p, ‖∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v i p.1‖ₑ ^ (2 : ℝ)
        ∂(higherDimGibbsMeasure V Z_V) =
      ∑ ℓ : Fin d, ∫⁻ x, ‖∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * v i x‖ₑ ^ (2 : ℝ)
        ∂(higherDimMarginalGibbsMeasure V Z_V) := by
  let v₀ : Fin d → (Fin d → ℝ) → ℝ := fun i ↦ (hv i).mk (v i)
  have hv₀_m : ∀ i, Measurable (v₀ i) := fun i ↦ (hv i).stronglyMeasurable_mk.measurable
  have hv_ae : ∀ᵐ x ∂(higherDimMarginalGibbsMeasure V Z_V), ∀ i, v i x = v₀ i x :=
    ae_all_iff.mpr fun i ↦ (hv i).ae_eq_mk
  have hv_ae2 : ∀ᵐ p ∂(higherDimGibbsMeasure V Z_V), ∀ i, v i p.1 = v₀ i p.1 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_fst_higherDim hV Z_V).quasiMeasurePreserving.ae_eq_comp (hv i).ae_eq_mk
  have hL_congr : ∀ ℓ : Fin d', (∫⁻ p, ‖∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v i p.1‖ₑ ^ (2 : ℝ)
      ∂(higherDimGibbsMeasure V Z_V)) =
      ∫⁻ p, ‖∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v₀ i p.1‖ₑ ^ (2 : ℝ) ∂(higherDimGibbsMeasure V Z_V) :=
    fun ℓ ↦ lintegral_congr_ae (hv_ae2.mono fun p hp ↦ by simp_rw [hp])
  have hR_congr : ∀ ℓ : Fin d,
      (∫⁻ x, ‖∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * v i x‖ₑ ^ (2 : ℝ)
        ∂(higherDimMarginalGibbsMeasure V Z_V)) =
      ∫⁻ x, ‖∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * v₀ i x‖ₑ ^ (2 : ℝ)
        ∂(higherDimMarginalGibbsMeasure V Z_V) :=
    fun ℓ ↦ lintegral_congr_ae (hv_ae.mono fun x hx ↦ by simp_rw [hx])
  simp_rw [hL_congr, hR_congr]
  have hV_cont := ((isHigherDimConfining_iff V).mp hV).1.continuous
  have hsqrt_cont := continuous_effectiveSqrtMatrix hMeff_cont
  have hZ_meas : Measurable (avgPartitionZ V) := by
    have hsm := (Real.continuous_exp.comp hV_cont.neg).stronglyMeasurable
    simpa [avgPartitionZ_def] using
      (hsm.integral_prod_right' (ν := (volume : Measure (Fin m → ℝ)))).measurable
  have hmL : ∀ ℓ : Fin d', Measurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      ‖∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v₀ i p.1‖ₑ ^ (2 : ℝ)) := fun ℓ ↦
    ((Finset.measurable_sum _ fun i _ ↦
      (hσ₁_cont i ℓ).measurable.mul ((hv₀_m i).comp measurable_fst)).eNorm).pow_const _
  have hmR : ∀ ℓ : Fin d, Measurable (fun x : Fin d → ℝ ↦
      ‖∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * v₀ i x‖ₑ ^ (2 : ℝ)) := fun ℓ ↦
    ((Finset.measurable_sum _ fun i _ ↦
      (hsqrt_cont i ℓ).measurable.mul (hv₀_m i)).eNorm).pow_const _
  rw [← lintegral_finsetSum _ fun ℓ _ ↦ hmL ℓ, ← lintegral_finsetSum _ fun ℓ _ ↦ hmR ℓ]
  have hwL : Measurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) :=
    (measurable_const.mul (Real.continuous_exp.comp hV_cont.neg).measurable).ennreal_ofReal
  have hwR : Measurable (fun x : Fin d → ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * avgPartitionZ V x)) :=
    (measurable_const.mul hZ_meas).ennreal_ofReal
  have hm_sumL := Finset.measurable_sum Finset.univ fun ℓ _ ↦ hmL ℓ
  have hm_sumR := Finset.measurable_sum Finset.univ fun ℓ _ ↦ hmR ℓ
  rw [higherDimGibbsMeasure_def, higherDimMarginalGibbsMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hwL hm_sumL,
    lintegral_withDensity_eq_lintegral_mul _ hwR hm_sumR]
  have hprod_eq : (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      ((fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) *
        fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          ∑ ℓ : Fin d', ‖∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v₀ i p.1‖ₑ ^ (2 : ℝ)) p) =
      fun p ↦ ENNReal.ofReal Z_V⁻¹ * ENNReal.ofReal (Real.exp (-V p.1 p.2) *
        dotProduct (fun i ↦ v₀ i p.1)
          ((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) *ᵥ (fun i ↦ v₀ i p.1))) := funext fun p ↦ by
    simp only [Pi.mul_apply, sum_enorm_sq_eq_ofReal_quadForm]
    rw [ENNReal.ofReal_mul (inv_pos.mpr hZ).le, mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hm_prod : Measurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      ENNReal.ofReal Z_V⁻¹ * ENNReal.ofReal (Real.exp (-V p.1 p.2) *
        dotProduct (fun i ↦ v₀ i p.1)
          ((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) *ᵥ (fun i ↦ v₀ i p.1)))) := by
    rw [← hprod_eq]; exact hwL.mul hm_sumL
  rw [hprod_eq, Measure.volume_eq_prod, lintegral_prod _ hm_prod.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  dsimp only
  have hquad_nn : ∀ y : Fin m → ℝ, 0 ≤ dotProduct (fun i ↦ v₀ i x)
      ((σ₁ x y * (σ₁ x y).transpose) *ᵥ (fun i ↦ v₀ i x)) := fun y ↦ by
    rw [dotProduct_mul_transpose_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hquad_int : Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * dotProduct (fun i ↦ v₀ i x)
        ((σ₁ x y * (σ₁ x y).transpose) *ᵥ (fun i ↦ v₀ i x))) volume := by
    rw [show (fun y : Fin m → ℝ ↦ Real.exp (-V x y) * dotProduct (fun i ↦ v₀ i x)
        ((σ₁ x y * (σ₁ x y).transpose) *ᵥ (fun i ↦ v₀ i x))) =
        fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
          (v₀ i x * v₀ j x) * (Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) from
      funext fun y ↦ by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hσ₁_int x i j).const_mul _
  have hm_slice : Measurable (fun y : Fin m → ℝ ↦
      ENNReal.ofReal (Real.exp (-V x y) * dotProduct (fun i ↦ v₀ i x)
        ((σ₁ x y * (σ₁ x y).transpose) *ᵥ (fun i ↦ v₀ i x)))) := by
    simp_rw [dotProduct_mul_transpose_eq_sum_sq]
    exact ((Real.continuous_exp.comp
      (hV_cont.comp (continuous_const.prodMk continuous_id)).neg).mul
      (continuous_finsetSum _ fun ℓ _ ↦ (continuous_finsetSum _ fun i _ ↦
        ((hσ₁_cont i ℓ).comp (continuous_const.prodMk continuous_id)).mul
          continuous_const).pow 2)).measurable.ennreal_ofReal
  rw [lintegral_const_mul _ hm_slice,
    ← ofReal_integral_eq_lintegral_ofReal hquad_int
      (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (hquad_nn y))]
  simp only [Pi.mul_apply, sum_enorm_sq_eq_ofReal_quadForm, effectiveSqrtMatrix_mul_transpose_self]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hZ).le,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hZ).le (avgPartitionZ_nonneg V x))]
  congr 1
  have hZx := (hV.avgPartitionZ_pos x).ne'
  rw [dotProduct_effectiveDiffMatrix_mulVec (hσ₁_int x)]
  field_simp [hZx]

private lemma memLp_two_iff_lintegral_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    ENNReal.toReal_ofNat]
  exact ⟨fun h ↦ by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
      exact lt_irrefl ⊤ h,
    fun h ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne⟩

private lemma memLp_sigma1_fst_iff_effectiveSqrt {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
    (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    {v : Fin d → (Fin d → ℝ) → ℝ}
    (hv : ∀ i : Fin d, AEStronglyMeasurable (v i) (higherDimMarginalGibbsMeasure V Z_V)) :
    (∀ ℓ : Fin d', MemLp (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
        ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v i p.1) 2 (higherDimGibbsMeasure V Z_V)) ↔
      (∀ ℓ : Fin d, MemLp (fun x : Fin d → ℝ ↦
        ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * v i x) 2
        (higherDimMarginalGibbsMeasure V Z_V)) := by
  have haeL : ∀ ℓ : Fin d', AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * v i p.1) (higherDimGibbsMeasure V Z_V) := fun ℓ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hσ₁_cont i ℓ).aestronglyMeasurable.mul
      ((hv i).comp_quasiMeasurePreserving
        (measurePreserving_fst_higherDim hV Z_V).quasiMeasurePreserving)
  have haeR : ∀ ℓ : Fin d, AEStronglyMeasurable (fun x : Fin d → ℝ ↦
      ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * v i x)
      (higherDimMarginalGibbsMeasure V Z_V) := fun ℓ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (continuous_effectiveSqrtMatrix hMeff_cont i ℓ).aestronglyMeasurable.mul (hv i)
  have heq := sum_lintegral_sq_higherDimGibbs_eq hV hZ hσ₁_cont hMeff_cont hσ₁_int hv
  have hiff : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {r : ℕ} {g : Fin r → α → ℝ},
      (∀ ℓ, AEStronglyMeasurable (g ℓ) μ) →
      ((∀ ℓ, MemLp (g ℓ) 2 μ) ↔ (∑ ℓ : Fin r, ∫⁻ x, ‖g ℓ x‖ₑ ^ (2 : ℝ) ∂μ) < ⊤) := fun hg ↦ by
    rw [ENNReal.sum_lt_top]
    exact ⟨fun h ℓ _ ↦ (memLp_two_iff_lintegral_lt_top (hg ℓ)).mp (h ℓ),
      fun h ℓ ↦ (memLp_two_iff_lintegral_lt_top (hg ℓ)).mpr (h ℓ (Finset.mem_univ ℓ))⟩
  rw [hiff haeL, hiff haeR, heq]

private lemma integral_sum_sq_eq_toReal_sum_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℕ} {g : Fin r → α → ℝ} (hg : ∀ ℓ, MemLp (g ℓ) 2 μ) :
    (∫ x, ∑ ℓ : Fin r, (g ℓ x) ^ 2 ∂μ) =
      (∑ ℓ : Fin r, ∫⁻ x, ‖g ℓ x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
  have hrpow2 : ∀ s : ℝ, ‖s‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (s ^ 2) := fun s ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hint : ∀ ℓ, Integrable (fun x ↦ (g ℓ x) ^ 2) μ := fun ℓ ↦
    ((hg ℓ).integrable_mul (hg ℓ)).congr (Filter.Eventually.of_forall fun x ↦ (sq (g ℓ x)).symm)
  have hlt : ∀ ℓ, ∫⁻ x, ‖g ℓ x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := fun ℓ ↦ by
    simp_rw [hrpow2]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint ℓ) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum fun ℓ _ ↦ hlt ℓ, integral_finsetSum _ fun ℓ _ ↦ hint ℓ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp_rw [hrpow2]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint ℓ) (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

section ProjAgreement
variable {d m d' m' n : ℕ}
  {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
  {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
  {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
  {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
  (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
  (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
  (hZ_cont : Continuous (avgPartitionZ V))
  (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
  (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
    Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
  {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
  (hell₁ : ∀ x y (ξ : Fin d → ℝ),
    c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
  (hell₂ : ∀ x y (η : Fin m → ℝ),
    c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η))

section
variable {hn : 0 < n}

/-- Equivalence of form domains under the higher-dimensional isometric lift $\Phi_n$:
`higherDimLiftEmbedding V Z_V hV f ∈ D(E_n) ↔ f ∈ D(E)`. -/
theorem higherDimLiftEmbedding_mem_slowFast_iff
    (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) :
    higherDimLiftEmbedding V Z_V hV f ∈
        (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
          ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
          hc₁ hc₂ hell₁ hell₂).domain ↔
      f ∈ (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).domain := by
  rw [mem_higherDimSlowFastDirichletForm_domain_iff, mem_higherDimEffectiveDirichletForm_domain_iff]
  constructor
  · rintro ⟨dxF, _, hFx, _, hmx, _⟩
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let η : (Fin m → ℝ) → ℝ := fun y ↦ ∏ a : Fin m, b.normed volume (y a)
    obtain ⟨hη_cd, hη_cs, _, hη_int1, _⟩ := hd_bump_props m
    let df : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ ∫ y : Fin m → ℝ, η y * dxF i (x, y) ∂volume
    have hdf_loc : ∀ i : Fin d, LocallyIntegrable (df i) volume := fun i ↦
      locallyIntegrable_mollify_snd fun p ↦ by
        simpa only [Opens.coe_top, nhdsWithin_univ] using
          (hFx i).locallyIntegrableOn_deriv p (by simp)
    have hf_loc : LocallyIntegrable (f : _ → ℝ) volume := by
      have := isFiniteMeasure_higherDimMarginalGibbsMeasure hV Z_V
      have hf_int_m : Integrable (f : _ → ℝ) (higherDimMarginalGibbsMeasure V Z_V) :=
        memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
      intro x₀
      obtain ⟨pz, _, hpz_min⟩ := (isCompact_closedBall x₀ 1).exists_isMinOn
        ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩
        (continuous_const.mul hZ_cont).continuousOn
      let cw := Z_V⁻¹ * avgPartitionZ V pz
      have hcw : 0 < cw := mul_pos (inv_pos.mpr hZ) (hV.avgPartitionZ_pos pz)
      have hle : volume.restrict (Metric.closedBall x₀ 1) ≤
          (ENNReal.ofReal cw)⁻¹ • higherDimMarginalGibbsMeasure V Z_V := by
        refine Measure.le_iff.mpr fun s hs ↦ ?_
        rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, higherDimMarginalGibbsMeasure_def,
          withDensity_apply _ hs,
          ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcw).ne'),
          ← lintegral_indicator_one (hs.inter Metric.isClosed_closedBall.measurableSet),
          ← lintegral_indicator hs]
        refine lintegral_mono fun x ↦ ?_
        by_cases hxs : x ∈ s
        · by_cases hxB : x ∈ Metric.closedBall x₀ 1
          · simp only [Set.indicator_of_mem (Set.mem_inter hxs hxB),
              Set.indicator_of_mem hxs, Pi.one_apply]
            rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcw).ne' ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hpz_min hxB)) _
          · simp [hxs, hxB]
        · simp [hxs]
      refine ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, ?_⟩
      rw [IntegrableOn]
      exact (hf_int_m.smul_measure
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcw).ne')).mono_measure hle
    have hweak_f : ∀ i : Fin d,
        HasWeakLineDerivOn volume ⊤ (f : _ → ℝ) (df i) (Pi.single i 1) := fun i ↦ by
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hf_loc.locallyIntegrableOn _, (hdf_loc i).locallyIntegrableOn _,
        fun ψ ↦ ?_⟩
      let φ : 𝓓((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))), ℝ) :=
        ⟨fun p ↦ (ψ : _ → ℝ) p.1 * η p.2,
          (ψ.contDiff.comp contDiff_fst).mul (hη_cd.comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact
            (ψ.hasCompactSupport.isCompact.prod hη_cs.isCompact) fun p hp ↦ by
              simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
              exact ⟨subset_closure hp.1, subset_closure hp.2⟩,
          by simp⟩
      have hφ_line : ∀ p : (Fin d → ℝ) × (Fin m → ℝ),
          lineDeriv ℝ (φ : _ → ℝ) p (Pi.single i 1, 0) =
            lineDeriv ℝ (ψ : _ → ℝ) p.1 (Pi.single i 1) * η p.2 := fun p ↦ by
        rw [lineDeriv_fst_fin_eq (φ.contDiff.of_le (by simp)) p.1 (Pi.single i 1) p.2]
        have hd_mul : HasFDerivAt (fun x ↦ (ψ : _ → ℝ) x * η p.2)
            (η p.2 • fderiv ℝ (ψ : _ → ℝ) p.1) p.1 := by
          simpa [mul_comm] using
            ((ψ.contDiff.differentiable (by simp) p.1).hasFDerivAt).const_mul (η p.2)
        change lineDeriv ℝ (fun x ↦ (ψ : _ → ℝ) x * η p.2) p.1 (Pi.single i 1) = _
        rw [hd_mul.differentiableAt.lineDeriv_eq_fderiv, hd_mul.fderiv,
          (ψ.contDiff.differentiable (by simp) p.1).lineDeriv_eq_fderiv]
        simp [smul_eq_mul, mul_comm]
      have hFx' : HasWeakLineDerivOn volume ⊤ (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ (f : _ → ℝ) p.1)
          (dxF i) (Pi.single i 1, 0) :=
        (hFx i).congr_ae (ae_restrict_of_ae (higherDimLiftEmbedding_ae_eq_volume hV hZ f))
      have hweak_φ := hFx'.integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hL_int : Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          lineDeriv ℝ (φ : _ → ℝ) p (Pi.single i 1, 0) • (f : _ → ℝ) p.1) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          ((locallyIntegrable_comp_fst_fin hf_loc).locallyIntegrableOn _) φ (Pi.single i 1, 0)
      have hR_int : Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          (φ : _ → ℝ) p • dxF i p) volume :=
        TestFunction.integrable_smul φ hFx'.locallyIntegrableOn_deriv
      rw [Measure.volume_eq_prod] at hweak_φ hL_int hR_int
      rw [integral_prod _ hL_int, integral_prod _ hR_int] at hweak_φ
      have hL_eq : (∫ x : Fin d → ℝ, ∫ y : Fin m → ℝ,
          lineDeriv ℝ (φ : _ → ℝ) (x, y) (Pi.single i 1, 0) • (f : _ → ℝ) x ∂volume ∂volume) =
          ∫ x : Fin d → ℝ, lineDeriv ℝ (ψ : _ → ℝ) x (Pi.single i 1) • (f : _ → ℝ) x ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have heq : (fun y : Fin m → ℝ ↦
            lineDeriv ℝ (φ : _ → ℝ) (x, y) (Pi.single i 1, 0) • (f : _ → ℝ) x) =
            fun y ↦ η y * (lineDeriv ℝ (ψ : _ → ℝ) x (Pi.single i 1) * (f : _ → ℝ) x) :=
          funext fun y ↦ by rw [hφ_line (x, y), smul_eq_mul]; ring
        dsimp only; rw [heq, integral_mul_const, hη_int1, one_mul, smul_eq_mul]
      have hR_eq : (∫ x : Fin d → ℝ, ∫ y : Fin m → ℝ,
          (φ : _ → ℝ) (x, y) • dxF i (x, y) ∂volume ∂volume) =
          ∫ x : Fin d → ℝ, (ψ : _ → ℝ) x • df i x ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have heq : (fun y : Fin m → ℝ ↦ (φ : _ → ℝ) (x, y) • dxF i (x, y)) =
            fun y ↦ (ψ : _ → ℝ) x * (η y * dxF i (x, y)) := funext fun y ↦ by
          change ((ψ : _ → ℝ) x * η y) • dxF i (x, y) = _; rw [smul_eq_mul, mul_assoc]
        dsimp only; rw [heq, integral_const_mul, smul_eq_mul]
      rwa [hL_eq, hR_eq] at hweak_φ
    have hweak_lift := (hasWeakLineDerivOn_comp_fst_fin (m := m) hweak_f).1
    have hdx_eq_mu : ∀ᵐ p ∂(higherDimGibbsMeasure V Z_V), ∀ i : Fin d, dxF i p = df i p.1 :=
      ae_all_iff.mpr fun i ↦ by
        have h0 := (hFx i).ae_eq ((hweak_lift i).congr_ae
          (ae_restrict_of_ae (higherDimLiftEmbedding_ae_eq_volume hV hZ f).symm))
        simp only [Opens.coe_top, Measure.restrict_univ] at h0
        exact (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq h0
    have hmem_fst : ∀ ℓ : Fin d', MemLp (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
        ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * df i p.1) 2 (higherDimGibbsMeasure V Z_V) := fun ℓ ↦
      (hmx ℓ).ae_eq (hdx_eq_mu.mono fun p hp ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hp i])
    have hdf_aem : ∀ i : Fin d, AEStronglyMeasurable (df i) (higherDimMarginalGibbsMeasure V Z_V) :=
      fun i ↦ (hdf_loc i).aestronglyMeasurable.mono_ac
        (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
    exact ⟨df, hweak_f,
      (memLp_sigma1_fst_iff_effectiveSqrt hV hZ hσ₁_cont hMeff_cont hσ₁_int hdf_aem).mp hmem_fst⟩
  · rintro ⟨df, hwf, hmf⟩
    have hcomp := hasWeakLineDerivOn_comp_fst_fin (m := m) hwf
    have hlift_ae := ae_restrict_of_ae (s := ((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) : Set _))
      (higherDimLiftEmbedding_ae_eq_volume hV hZ f).symm
    have hdf_aem : ∀ i : Fin d, AEStronglyMeasurable (df i) (higherDimMarginalGibbsMeasure V Z_V) :=
      fun i ↦ by
        have hloc : LocallyIntegrable (df i) volume := fun x ↦ by
          simpa only [Opens.coe_top, nhdsWithin_univ] using
            (hwf i).locallyIntegrableOn_deriv x (by simp)
        exact hloc.aestronglyMeasurable.mono_ac
          (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
    exact ⟨fun i p ↦ df i p.1, fun _ ↦ 0,
      fun i ↦ (hcomp.1 i).congr_ae hlift_ae,
      fun a ↦ (hcomp.2 a).congr_ae hlift_ae,
      (memLp_sigma1_fst_iff_effectiveSqrt hV hZ hσ₁_cont hMeff_cont hσ₁_int hdf_aem).mpr hmf,
      fun _ ↦ by simp⟩

/-- Exact projection agreement of diagonal higher-dimensional Dirichlet forms:
$E_n(\Phi_n f, \Phi_n f) = E(f, f)$ for all $f \in D(E)$. -/
theorem higherDimProjDirformagrees_bilinear_self
    (f : (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
      hc₁ hell₁).domain) :
    (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).bilinear
        ⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)),
          (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
            hσ₁_int hc₁ hc₂ hell₁ hell₂ f).mpr f.2⟩
        ⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)),
          (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
            hσ₁_int hc₁ hc₂ hell₁ hell₂ f).mpr f.2⟩ =
      (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).bilinear f f := by
  have hf2 := f.2
  rw [mem_higherDimEffectiveDirichletForm_domain_iff] at hf2
  obtain ⟨df, hwf, hmf⟩ := hf2
  have hcomp := hasWeakLineDerivOn_comp_fst_fin (m := m) hwf
  let Qn := higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
    ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
  let Φf : Qn.domain := ⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 _),
    (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
      hσ₁_int hc₁ hc₂ hell₁ hell₂ f).mpr f.2⟩
  have hlift_ae := ae_restrict_of_ae (s := ((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) : Set _))
    (higherDimLiftEmbedding_ae_eq_volume hV hZ f).symm
  have hdf_aem : ∀ i : Fin d, AEStronglyMeasurable (df i) (higherDimMarginalGibbsMeasure V Z_V) :=
    fun i ↦ by
      have hloc : LocallyIntegrable (df i) volume := fun x ↦ by
        simpa only [Opens.coe_top, nhdsWithin_univ] using
          (hwf i).locallyIntegrableOn_deriv x (by simp)
      exact hloc.aestronglyMeasurable.mono_ac
        (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
  have hmx := (memLp_sigma1_fst_iff_effectiveSqrt hV hZ hσ₁_cont hMeff_cont hσ₁_int hdf_aem).mpr hmf
  change Qn.bilinear Φf Φf = _
  rw [higherDimSlowFastDirichletForm_bilinear_eq (F := Φf) (G := Φf)
      (fun i ↦ (hcomp.1 i).congr_ae hlift_ae) (fun a ↦ (hcomp.2 a).congr_ae hlift_ae)
      (fun i ↦ (hcomp.1 i).congr_ae hlift_ae) (fun a ↦ (hcomp.2 a).congr_ae hlift_ae),
    higherDimEffectiveDirichletForm_bilinear_eq hwf hwf]
  have hzero_term : ∀ p : (Fin d → ℝ) × (Fin m → ℝ),
      dotProduct (fun _ : Fin m ↦ (0 : ℝ))
        ((σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) *ᵥ (fun _ : Fin m ↦ (0 : ℝ))) = 0 := fun _ ↦ by
    change dotProduct 0 _ = 0; exact zero_dotProduct _
  simp only [Pi.zero_apply, hzero_term, mul_zero, add_zero]
  have hL : (∫ p, dotProduct (fun i ↦ df i p.1)
      ((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) *ᵥ (fun i ↦ df i p.1))
      ∂(higherDimGibbsMeasure V Z_V)) =
      (∑ ℓ : Fin d', ∫⁻ p, ‖∑ i : Fin d, σ₁ p.1 p.2 i ℓ * df i p.1‖ₑ ^ (2 : ℝ)
        ∂(higherDimGibbsMeasure V Z_V)).toReal := by
    simp_rw [dotProduct_mul_transpose_eq_sum_sq]
    exact integral_sum_sq_eq_toReal_sum_lintegral hmx
  have hR : (∫ x, dotProduct (fun i ↦ df i x) (effectiveDiffMatrix V σ₁ x *ᵥ (fun i ↦ df i x))
      ∂(higherDimMarginalGibbsMeasure V Z_V)) =
      (∑ ℓ : Fin d, ∫⁻ x, ‖∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * df i x‖ₑ ^ (2 : ℝ)
        ∂(higherDimMarginalGibbsMeasure V Z_V)).toReal := by
    simp_rw [← effectiveSqrtMatrix_mul_transpose_self, dotProduct_mul_transpose_eq_sum_sq]
    exact integral_sum_sq_eq_toReal_sum_lintegral hmf
  rw [hL, hR, sum_lintegral_sq_higherDimGibbs_eq hV hZ hσ₁_cont hMeff_cont hσ₁_int hdf_aem]

/-- Exact projection agreement of higher-dimensional Dirichlet bilinear forms:
$E_n(\Phi_n f, \Phi_n g) = E(f, g)$ for all $f, g \in D(E)$. -/
theorem higherDimProjDirformagrees_bilinear
    (f g : (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
      hc₁ hell₁).domain) :
    (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).bilinear
        ⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)),
          (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
            hσ₁_int hc₁ hc₂ hell₁ hell₂ f).mpr f.2⟩
        ⟨higherDimLiftEmbedding V Z_V hV (g : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)),
          (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
            hσ₁_int hc₁ hc₂ hell₁ hell₂ g).mpr g.2⟩ =
      (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).bilinear f g := by
  let Qn := higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
    ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
  let Q := higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int hc₁ hell₁
  let Φf : Qn.domain := ⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 _),
    (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
      hσ₁_int hc₁ hc₂ hell₁ hell₂ f).mpr f.2⟩
  let Φg : Qn.domain := ⟨higherDimLiftEmbedding V Z_V hV (g : Lp ℝ 2 _),
    (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
      hσ₁_int hc₁ hc₂ hell₁ hell₂ g).mpr g.2⟩
  have hsum : Φf + Φg = ⟨higherDimLiftEmbedding V Z_V hV ((f + g : Q.domain) : Lp ℝ 2 _),
      (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
        hσ₁_int hc₁ hc₂ hell₁ hell₂ (f + g : Q.domain)).mpr (f + g).2⟩ := by
    apply Subtype.ext; change _ + _ = higherDimLiftEmbedding V Z_V hV (f + g); rw [map_add]
  have h1 : Qn.bilinear (Φf + Φg) (Φf + Φg) = Q.bilinear (f + g) (f + g) := by
    rw [hsum]
    exact higherDimProjDirformagrees_bilinear_self (n := n) (hn := hn) hV hZ hσ₁_cont hσ₂_cont
      hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ (f + g)
  have h2 := higherDimProjDirformagrees_bilinear_self (n := n) (hn := hn) hV hZ hσ₁_cont hσ₂_cont
    hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ f
  have h3 := higherDimProjDirformagrees_bilinear_self (n := n) (hn := hn) hV hZ hσ₁_cont hσ₂_cont
    hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ g
  have hpoln : Qn.bilinear Φf Φg = (1 / 2 : ℝ) *
      (Qn.bilinear (Φf + Φg) (Φf + Φg) - Qn.bilinear Φf Φf - Qn.bilinear Φg Φg) := by
    have hs : Qn.bilinear Φg Φf = Qn.bilinear Φf Φg := Qn.symm Φg Φf
    simp only [map_add, LinearMap.add_apply, hs]; ring
  have hpol : Q.bilinear f g = (1 / 2 : ℝ) *
      (Q.bilinear (f + g) (f + g) - Q.bilinear f f - Q.bilinear g g) := by
    have hs : Q.bilinear g f = Q.bilinear f g := Q.symm g f
    simp only [map_add, LinearMap.add_apply, hs]; ring
  change Qn.bilinear Φf Φg = Q.bilinear f g
  rw [hpoln, hpol, h1, h2, h3]

/-- Extended-real projection agreement for all $f \in L^2(\mathbb{R}^d, \mu_\infty)$:
`E_n.eval (Φ_n f) = E.eval f`. -/
theorem higherDimProjDirformagrees_eval
    (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) :
    (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).eval (higherDimLiftEmbedding V Z_V hV f) =
      (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).eval f := by
  let Qn := higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
    ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
  let Q := higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int hc₁ hell₁
  have hiff := higherDimLiftEmbedding_mem_slowFast_iff (n := n) (hn := hn) hV hZ hσ₁_cont
    hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ f
  by_cases hf : f ∈ Q.domain
  · rw [Variational.ClosedQuadraticForm.eval_of_mem Qn (hiff.mpr hf),
      Variational.ClosedQuadraticForm.eval_of_mem Q hf]
    exact congrArg _ (higherDimProjDirformagrees_bilinear_self hV hZ hσ₁_cont hσ₂_cont hZ_cont
      hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ ⟨f, hf⟩)
  · rw [Variational.ClosedQuadraticForm.eval_of_not_mem Qn (fun h ↦ hf (hiff.mp h)),
      Variational.ClosedQuadraticForm.eval_of_not_mem Q hf]

end

/-- Isometric form-space lift $\Phi_n^1 \colon H^1(\mu_\infty) \to H_n^1(\mu)$ between the
Hilbert form spaces of `higherDimEffectiveDirichletForm` and
`higherDimSlowFastDirichletForm`. -/
noncomputable def higherDimLiftFormEmbedding (hn : 0 < n) :
    (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).FormSpace →ₗᵢ[ℝ]
      (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).FormSpace where
  toFun f := ⟨⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)),
    (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
      hσ₁_int hc₁ hc₂ hell₁ hell₂ (f : Lp ℝ 2 _)).mpr f.val.2⟩⟩
  map_add' f g := Variational.ClosedQuadraticForm.FormSpace.ext <| by
    change higherDimLiftEmbedding V Z_V hV ((f : Lp ℝ 2 _) + (g : Lp ℝ 2 _)) = _; rw [map_add]; rfl
  map_smul' c f := Variational.ClosedQuadraticForm.FormSpace.ext <| by
    change higherDimLiftEmbedding V Z_V hV (c • (f : Lp ℝ 2 _)) = _; rw [map_smul]; rfl
  norm_map' f := by
    let Qn := higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
      ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
    have hsq : ‖(⟨⟨higherDimLiftEmbedding V Z_V hV (f : Lp ℝ 2 _),
        (higherDimLiftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
          hσ₁_int hc₁ hc₂ hell₁ hell₂ (f : Lp ℝ 2 _)).mpr f.val.2⟩⟩ : Qn.FormSpace)‖ ^ 2 =
        ‖f‖ ^ 2 := by
      rw [Variational.ClosedQuadraticForm.FormSpace.norm_sq_eq,
        Variational.ClosedQuadraticForm.FormSpace.norm_sq_eq,
        Variational.ClosedQuadraticForm.FormSpace.coe_mk, LinearIsometry.norm_map]
      congr 1
      exact higherDimProjDirformagrees_bilinear_self hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont
        hσ₁_int hc₁ hc₂ hell₁ hell₂ f.val
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
    exact congrArg Real.sqrt hsq

end ProjAgreement
end Papers.arxiv_2511_03347
end
