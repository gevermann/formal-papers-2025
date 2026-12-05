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

public import Papers.arxiv_2502_07249.RieszDerivatives
public import PaperLib.Analysis.RadonTransform.DPlane
public import PaperLib.Analysis.RadonTransform.DPlaneNormal

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Strong and Weak Unique Continuation for Odd-Dimensional d-Plane Transforms

Formalizes the weak and strong unique continuation predicates (Subsection 3.2 `\label{defnucp}`),
the strong unique continuation theorem for the normal operator `R_d^* R_d` in odd dimensions
(Theorem 2.5 `\label{ucp-nd-inf}`), and its consequences for the weak unique continuation property
of `R_d^* R_d`, the `d`-plane transform `R_d`, and the even-dimensional hyperplane Radon transform
`R` (Subsection 2.2, including Theorem 2.7 `\label{ucp-rad}` via `d = n - 1`) from Divyansh Agrawal
and Nisha Singhal, *d-plane transform: unique and non-unique continuation* (`arXiv:2502.07249`),
under standard Lean axioms.

## Main Definitions and Results

* `HasWeakUCPDPlane`, `HasStrongUCPDPlane`, `HasWeakUCPNormal`, `HasStrongUCPNormal`: Weak and
  strong unique continuation properties on an open set `U ⊆ ℝ^n`, together
  with the implication hierarchy `HasStrongUCPNormal.toWeak`, `HasWeakUCPNormal.toDPlane`, and
  `HasStrongUCPDPlane.toWeak`.
* `applyMultiPDO_dPlaneNormal_eq_integral`: Differentiation under the integral sign transferring
  any constant-coefficient partial differential operator `P(∂)` onto the Riesz potential kernel
  when `f` vanishes near `x₀`.
* `integral_annulus_kelvin`: Kelvin inversion change-of-variables identity `x = ‖y‖^(-2) • y` on
  concentric Euclidean annuli.
* `eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt`: Strong unique continuation for `R_d^* R_d`
  when `0 < d < n` and `d` is odd (Theorem 2.5 `\label{ucp-nd-inf}`).
* `hasStrongUCPNormal_of_odd`, `eq_zero_of_dPlaneNormal_eqOn_open_of_odd`,
  `hasWeakUCPNormal_of_odd`, `eq_zero_of_dPlaneTransform_eqOn_open_of_odd`,
  `hasWeakUCPDPlane_of_odd`, `eq_zero_of_radonTransform_eqOn_open_of_even_via_dPlaneNormal`:
  Corollaries from Subsection 2.2, including the even-dimensional Radon transform UCP
  (Theorem 2.7 `\label{ucp-rad}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_07249

open MeasureTheory InnerProductSpace Module Filter Topology
open scoped BigOperators ContDiff ENNReal

section UniqueContinuationDefinitions

/-- **Weak unique continuation property for the `d`-plane transform `R_d`** on `U ⊆ ℝ^n`
(Subsection 3.2 `\label{defnucp}`): every `f ∈ C_c^∞(ℝ^n)` vanishing on `U` whose `d`-plane
transform vanishes on all affine `d`-planes intersecting `U` must vanish identically. -/
def HasWeakUCPDPlane (n d : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x ∈ U, f x = 0) →
    (∀ ξ : MeasureTheory.AffineDPlane n d,
      (ξ.carrier ∩ U).Nonempty → MeasureTheory.dPlaneTransform f ξ = 0) →
    f = 0

/-- **Strong unique continuation property for the `d`-plane transform `R_d`** on `U ⊆ ℝ^n`
(Subsection 3.2 `\label{defnucp}`): every `f ∈ C_c^∞(ℝ^n)` vanishing on `U` for which there exists
`x₀ ∈ U` such that `z ↦ R_d f(σ + proj_{σ⊥}(z))` vanishes to infinite order at `x₀` for every
direction `σ ∈ G(n, d)` must vanish identically. -/
def HasStrongUCPDPlane (n d : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x ∈ U, f x = 0) →
    (∃ x₀ ∈ U, ∀ σ : MeasureTheory.GrassmannSubspace n d,
      VanishesToInfiniteOrderAt
        (fun z ↦ MeasureTheory.dPlaneTransform f
          (MeasureTheory.AffineDPlane.ofSubmoduleOffset σ.1 σ.2 z)) x₀) →
    f = 0

/-- **Weak unique continuation property for the normal operator `R_d^* R_d`** on `U ⊆ ℝ^n`
(Subsection 3.2 `\label{defnucp}`): every `f ∈ C_c^∞(ℝ^n)` vanishing on `U` whose normal
operator `R_d^* R_d f` also vanishes on `U` must vanish identically. -/
def HasWeakUCPNormal (n d : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x ∈ U, f x = 0) →
    (∀ x ∈ U, MeasureTheory.dPlaneNormal (d := d) f x = 0) →
    f = 0

/-- **Strong unique continuation property for the normal operator `R_d^* R_d`** on `U ⊆ ℝ^n`
(Subsection 3.2 `\label{defnucp}`): every `f ∈ C_c^∞(ℝ^n)` vanishing on `U` whose normal
operator `R_d^* R_d f` vanishes to infinite order at some point `x₀ ∈ U` must vanish
identically. -/
def HasStrongUCPNormal (n d : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x ∈ U, f x = 0) →
    (∃ x₀ ∈ U, VanishesToInfiniteOrderAt (MeasureTheory.dPlaneNormal (d := d) f) x₀) →
    f = 0

/-- On any nonempty open set `U ⊆ ℝ^n`, the strong UCP for `R_d^* R_d` implies the weak UCP for
`R_d^* R_d`. -/
theorem HasStrongUCPNormal.toWeak {n d : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hne : U.Nonempty) (h : HasStrongUCPNormal n d U) :
    HasWeakUCPNormal n d U := by
  intro f hf_smooth hf_cpt hfU hNfU
  obtain ⟨x₀, hx₀⟩ := hne
  exact h f hf_smooth hf_cpt hfU ⟨x₀, hx₀, VanishesToInfiniteOrderAt.of_eqOn_nhds hU hx₀ hNfU⟩

/-- The weak UCP for the normal operator `R_d^* R_d` implies the weak UCP for the `d`-plane
transform `R_d`. -/
theorem HasWeakUCPNormal.toDPlane {n d : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (h : HasWeakUCPNormal n d U) :
    HasWeakUCPDPlane n d U := by
  intro f hf_smooth hf_cpt hfU hRd
  exact h f hf_smooth hf_cpt hfU
    (fun _ hx ↦ MeasureTheory.dPlaneNormal_eq_zero_of_forall_inter_nonempty hRd hx)

/-- On any nonempty open set `U ⊆ ℝ^n`, the strong UCP for `R_d` implies the weak UCP for `R_d`. -/
theorem HasStrongUCPDPlane.toWeak {n d : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hne : U.Nonempty) (h : HasStrongUCPDPlane n d U) :
    HasWeakUCPDPlane n d U := by
  intro f hf_smooth hf_cpt hfU hRd
  obtain ⟨x₀, hx₀⟩ := hne
  refine h f hf_smooth hf_cpt hfU ⟨x₀, hx₀, fun σ ↦ ?_⟩
  refine VanishesToInfiniteOrderAt.of_eqOn_nhds hU hx₀ fun z hz ↦ ?_
  exact hRd _ ⟨z, MeasureTheory.AffineDPlane.mem_ofSubmoduleOffset_carrier σ.1 σ.2 z, hz⟩

end UniqueContinuationDefinitions

section ParametricRieszDifferentiation

private lemma exists_radius_support_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) :
    ∃ (R M : ℝ), 0 < R ∧ 0 ≤ M ∧
      (∀ z : EuclideanSpace ℝ (Fin n), R ≤ ‖z‖ → f z = 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ‖f z‖ ≤ M) := by
  obtain ⟨R₀, hR₀⟩ := hf_cpt.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := hf_cpt.exists_bound_of_continuous hf_cont
  refine ⟨max R₀ 0 + 1, max M₀ 0, by positivity, le_max_right _ _, fun z hz ↦ ?_,
    fun z ↦ (hM₀ z).trans (le_max_left _ _)⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hb := Metric.mem_closedBall.mp (hR₀ hmem)
  rw [dist_zero_right] at hb
  linarith [le_max_left R₀ 0]

private lemma norm_sub_ge_of_mem_ball_of_notMem_ball {n : ℕ}
    {x₀ x z : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Metric.ball x₀ (δ / 2)) (hz : 2 * δ ≤ ‖z - x₀‖) :
    δ ≤ ‖x - z‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have htri : ‖z - x₀‖ ≤ ‖x - z‖ + ‖x - x₀‖ := by
    calc
      ‖z - x₀‖ = ‖-(x - z) + (x - x₀)‖ := by congr 1; abel
      _ ≤ ‖-(x - z)‖ + ‖x - x₀‖ := norm_add_le _ _
      _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_neg]
  linarith

private lemma integrable_mul_comp_sub_on {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (hf_ball : ∀ z ∈ Metric.ball x₀ (2 * δ), f z = 0)
    (hg : ContDiffOn ℝ ⊤ g {0}ᶜ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ (δ / 2)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * g (x - z)) volume := by
  obtain ⟨R, Mf, _, hMf, hsupp, hbound_f⟩ := exists_radius_support_bound hf_cont hf_cpt
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 R ∩ {z | 2 * δ ≤ ‖z - x₀‖}
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hK_sub : ∀ z ∈ K, x - z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro z hz hzero
    have hge := norm_sub_ge_of_mem_ball_of_notMem_ball hδ hx hz.2
    rw [Set.mem_singleton_iff] at hzero
    rw [hzero, norm_zero] at hge
    linarith
  have hg_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ g (x - z)) K :=
    hg.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hK_sub
  obtain ⟨Mg₀, hMg₀⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont
  let Mg : ℝ := max Mg₀ 0
  have hMg : 0 ≤ Mg := le_max_right _ _
  have hmeas :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * g (x - z)) volume := by
    let S : Set (EuclideanSpace ℝ (Fin n)) := {z | 2 * δ ≤ ‖z - x₀‖}
    have hS_closed : IsClosed S :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hS_meas : MeasurableSet S := hS_closed.measurableSet
    have hS_sub : ∀ z ∈ S, x - z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
      intro z hz hzero
      have hge := norm_sub_ge_of_mem_ball_of_notMem_ball hδ hx hz
      rw [Set.mem_singleton_iff] at hzero
      rw [hzero, norm_zero] at hge
      linarith
    have hcont_S : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * g (x - z)) S :=
      hf_cont.continuousOn.mul
        (hg.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hS_sub)
    have hind_eq : S.indicator (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * g (x - z)) =
        fun z ↦ f z * g (x - z) := by
      ext z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have hlt : z ∈ Metric.ball x₀ (2 * δ) := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact not_le.mp hz
        rw [hf_ball z hlt, zero_mul]
    rw [← hind_eq]
    exact (aestronglyMeasurable_indicator_iff hS_meas).mpr (hcont_S.aestronglyMeasurable hS_meas)
  have hdom : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun _ ↦ Mf * Mg)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  by_cases hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [Set.indicator_of_mem hz_ball, Real.norm_eq_abs, abs_mul]
    by_cases hz_U : ‖z - x₀‖ < 2 * δ
    · have hmemU : z ∈ Metric.ball x₀ (2 * δ) := by rw [Metric.mem_ball, dist_eq_norm]; exact hz_U
      rw [hf_ball z hmemU, abs_zero, zero_mul]
      positivity
    · have hzK : z ∈ K := ⟨hz_ball, not_lt.mp hz_U⟩
      have hMg_le : |g (x - z)| ≤ Mg :=
        (by simpa [Real.norm_eq_abs] using hMg₀ z hzK : |g (x - z)| ≤ Mg₀).trans (le_max_left _ _)
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hbound_f z) hMg_le
        (abs_nonneg _) hMf
  · rw [Set.indicator_of_notMem hz_ball]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_ball
    rw [hsupp z hz_ball.le, zero_mul, norm_zero]

private lemma coordPartialDeriv_integral_sub_mul_on {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (hf_ball : ∀ z ∈ Metric.ball x₀ (2 * δ), f z = 0)
    (hg : ContDiffOn ℝ ⊤ g {0}ᶜ) (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ (δ / 2)) :
    coordPartialDeriv j (fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * g y) x =
      ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * coordPartialDeriv j g y := by
  have hrew : (fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * g y) =
      fun w ↦ ∫ z : EuclideanSpace ℝ (Fin n), f z * g (w - z) := by
    ext w
    rw [← MeasureTheory.integral_sub_left_eq_self (fun z ↦ f z * g (w - z)) volume w]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [sub_sub_cancel]
  rw [hrew]
  obtain ⟨R, Mf, _, hMf, hsupp, hbound_f⟩ := exists_radius_support_bound hf_cont hf_cpt
  let P : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (Metric.closedBall x₀ (δ / 2) ×ˢ Metric.closedBall 0 R) ∩ {p | 2 * δ ≤ ‖p.2 - x₀‖}
  have hP_cpt : IsCompact P :=
    ((isCompact_closedBall x₀ (δ / 2)).prod (isCompact_closedBall 0 R)).inter_right
      (isClosed_le continuous_const ((continuous_id.comp continuous_snd).sub continuous_const).norm)
  have hP_sub : ∀ p ∈ P, p.1 - p.2 ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro p hp hzero
    have htri : ‖p.2 - x₀‖ ≤ ‖p.1 - p.2‖ + ‖p.1 - x₀‖ := by
      calc
        ‖p.2 - x₀‖ = ‖-(p.1 - p.2) + (p.1 - x₀)‖ := by congr 1; abel
        _ ≤ ‖-(p.1 - p.2)‖ + ‖p.1 - x₀‖ := norm_add_le _ _
        _ = ‖p.1 - p.2‖ + ‖p.1 - x₀‖ := by rw [norm_neg]
    have hx1 : ‖p.1 - x₀‖ ≤ δ / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1.1
    have hp2 : 2 * δ ≤ ‖p.2 - x₀‖ := hp.2
    rw [Set.mem_singleton_iff] at hzero
    rw [hzero, norm_zero, zero_add] at htri
    linarith
  have hfderiv_cont : ContinuousOn (fderiv ℝ g) {0}ᶜ :=
    (hg.of_le le_top).continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hP_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ g (p.1 - p.2)) P :=
    hfderiv_cont.comp (continuous_fst.sub continuous_snd).continuousOn hP_sub
  obtain ⟨Mg₀, hMg₀⟩ := hP_cpt.exists_bound_of_continuousOn hP_cont
  let Mg : ℝ := max Mg₀ 0
  have hMg : 0 ≤ Mg := le_max_right _ _
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w z ↦ f z * g (w - z)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun w z ↦ f z • fderiv ℝ g (w - z)
  have hF'_meas : ∀ w ∈ Metric.ball x₀ (δ / 2), AEStronglyMeasurable (F' w) volume := by
    intro w hw
    let S : Set (EuclideanSpace ℝ (Fin n)) := {z | 2 * δ ≤ ‖z - x₀‖}
    have hS_closed : IsClosed S :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hS_meas : MeasurableSet S := hS_closed.measurableSet
    have hS_sub : ∀ z ∈ S, w - z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
      intro z hz hzero
      have hge := norm_sub_ge_of_mem_ball_of_notMem_ball hδ hw hz
      rw [Set.mem_singleton_iff] at hzero
      rw [hzero, norm_zero] at hge
      linarith
    have hcont_S : ContinuousOn (F' w) S :=
      hf_cont.continuousOn.smul
        (hfderiv_cont.comp (continuous_const.sub continuous_id).continuousOn hS_sub)
    have hind_eq : S.indicator (F' w) = F' w := by
      ext z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have hlt : z ∈ Metric.ball x₀ (2 * δ) := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact not_le.mp hz
        simp [F', hf_ball z hlt]
    rw [← hind_eq]
    exact (aestronglyMeasurable_indicator_iff hS_meas).mpr (hcont_S.aestronglyMeasurable hS_meas)
  have hdom : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun _ ↦ Mf * Mg)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hbound_F' : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, ∀ w ∈ Metric.ball x₀ (δ / 2),
      ‖F' w z‖ ≤ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (fun _ ↦ Mf * Mg) z := by
    refine ae_of_all _ fun z w hw ↦ ?_
    by_cases hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · rw [Set.indicator_of_mem hz_ball]
      by_cases hz_U : ‖z - x₀‖ < 2 * δ
      · have hmemU : z ∈ Metric.ball x₀ (2 * δ) := by
          simp only [Metric.mem_ball, dist_eq_norm]
          exact hz_U
        simp only [F', hf_ball z hmemU, zero_smul, norm_zero]
        positivity
      · have hp : (w, z) ∈ P := ⟨⟨Metric.ball_subset_closedBall hw, hz_ball⟩, not_lt.mp hz_U⟩
        dsimp only [F']
        rw [norm_smul]
        exact mul_le_mul (hbound_f z) ((hMg₀ (w, z) hp).trans (le_max_left _ _))
          (norm_nonneg _) hMf
    · rw [Set.indicator_of_notMem hz_ball]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_ball
      simp only [F', hsupp z hz_ball.le, zero_smul, norm_zero, le_refl]
  have hdiff : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, ∀ w ∈ Metric.ball x₀ (δ / 2),
      HasFDerivAt (fun u ↦ F u z) (F' w z) w := by
    refine ae_of_all _ fun z w hw ↦ ?_
    by_cases hz_U : ‖z - x₀‖ < 2 * δ
    · have hmemU : z ∈ Metric.ball x₀ (2 * δ) := by
        simp only [Metric.mem_ball, dist_eq_norm]
        exact hz_U
      have hf0 : f z = 0 := hf_ball z hmemU
      have hzero_fun : (fun u ↦ F u z) = fun _ ↦ (0 : ℝ) := by ext u; simp [F, hf0]
      rw [hzero_fun]
      simpa [F', hf0] using (hasFDerivAt_const (0 : ℝ) w)
    · have hge : δ ≤ ‖w - z‖ := norm_sub_ge_of_mem_ball_of_notMem_ball hδ hw (not_lt.mp hz_U)
      have hne : w - z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h0
        rw [h0, norm_zero] at hge
        linarith
      have hg_diff : HasFDerivAt g (fderiv ℝ g (w - z)) (w - z) :=
        (((hg (w - z) hne).contDiffAt (isOpen_ne.mem_nhds hne)).differentiableAt
          (by simp)).hasFDerivAt
      have hcomp : HasFDerivAt (fun u ↦ g (u - z)) (fderiv ℝ g (w - z)) w := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          hg_diff.comp w ((hasFDerivAt_id w).sub_const z)
      exact hcomp.const_mul (f z)
  have hF_deriv_x := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w z ↦ f z * g (w - z)) (F' := F') (s := Metric.ball x₀ (δ / 2))
    (Metric.isOpen_ball.mem_nhds hx)
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun w hw ↦
      (integrable_mul_comp_sub_on hδ hf_cont hf_cpt hf_ball hg hw).aestronglyMeasurable)
    (integrable_mul_comp_sub_on hδ hf_cont hf_cpt hf_ball hg hx)
    (hF'_meas x hx)
    hbound_F' hdom hdiff
  have hF'_int : Integrable (F' x) volume :=
    hdom.mono' (hF'_meas x hx) (hbound_F'.mono fun z hz ↦ hz x hx)
  rw [coordPartialDeriv_apply, hF_deriv_x.fderiv,
    ContinuousLinearMap.integral_apply hF'_int]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ f (x - y) * coordPartialDeriv j g y) volume x]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [F']
  rw [coordPartialDeriv_apply, sub_sub_cancel, smul_apply, smul_eq_mul]

private lemma iterate_coordPartialDeriv_integral_sub_mul_on {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (hf_ball : ∀ z ∈ Metric.ball x₀ (2 * δ), f z = 0)
    (hg : ContDiffOn ℝ ⊤ g {0}ᶜ) (j : Fin n) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ (δ / 2)) :
    (coordPartialDeriv j)^[k] (fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * g y) x =
      ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * (coordPartialDeriv j)^[k] g y := by
  induction k generalizing g x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcongr : (coordPartialDeriv j)^[k]
        (fun w : EuclideanSpace ℝ (Fin n) ↦
          ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * g y) =ᶠ[nhds x]
        fun w : EuclideanSpace ℝ (Fin n) ↦
          ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * (coordPartialDeriv j)^[k] g y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
      exact ih hg hw
    rw [coordPartialDeriv_congr_of_eventuallyEq j hcongr]
    exact coordPartialDeriv_integral_sub_mul_on hδ hf_cont hf_cpt hf_ball
      (contDiffOn_iterate_coordPartialDeriv isOpen_ne hg j k) j hx

private lemma multiPartialDeriv_eq_foldl {n : ℕ} (α : Fin n →₀ ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiPartialDeriv α f =
      (List.finRange n).foldl (fun g i ↦ (coordPartialDeriv i)^[α i] g) f :=
  rfl

private lemma multiPartialDeriv_integral_sub_mul_on {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (hf_ball : ∀ z ∈ Metric.ball x₀ (2 * δ), f z = 0)
    (hg : ContDiffOn ℝ ⊤ g {0}ᶜ) (α : Fin n →₀ ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ (δ / 2)) :
    multiPartialDeriv α (fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * g y) x =
      ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * multiPartialDeriv α g y := by
  rw [multiPartialDeriv_eq_foldl, multiPartialDeriv_eq_foldl]
  have hfold : ∀ (l : List (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiffOn ℝ ⊤ h {0}ᶜ →
      l.foldl (fun u i ↦ (coordPartialDeriv i)^[α i] u)
        (fun w : EuclideanSpace ℝ (Fin n) ↦ ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * h y) x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        f (x - y) * l.foldl (fun u i ↦ (coordPartialDeriv i)^[α i] u) h y := by
    intro l h hh
    induction l generalizing h with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons]
      have hcongr : (coordPartialDeriv a)^[α a]
          (fun w : EuclideanSpace ℝ (Fin n) ↦ ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * h y)
            =ᶠ[nhds x]
          fun w : EuclideanSpace ℝ (Fin n) ↦
            ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * (coordPartialDeriv a)^[α a] h y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
        exact iterate_coordPartialDeriv_integral_sub_mul_on hδ hf_cont hf_cpt hf_ball hh a (α a) hw
      have hiter_eq : ∀ (m : List (Fin n)) (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ),
          u₁ =ᶠ[nhds x] u₂ →
          m.foldl (fun u i ↦ (coordPartialDeriv i)^[α i] u) u₁ x =
            m.foldl (fun u i ↦ (coordPartialDeriv i)^[α i] u) u₂ x := by
        intro m u₁ u₂ hu
        induction m generalizing u₁ u₂ with
        | nil => exact hu.eq_of_nhds
        | cons b m ihm =>
          simp only [List.foldl_cons]
          refine ihm _ _ ?_
          induction α b with
          | zero => exact hu
          | succ r ihr =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            filter_upwards [ihr.eventuallyEq_nhds] with w hw
            exact coordPartialDeriv_congr_of_eventuallyEq b hw
      rw [hiter_eq l _ _ hcongr]
      exact ih _ (contDiffOn_iterate_coordPartialDeriv isOpen_ne hh a (α a))
  exact hfold (List.finRange n) g hg

private lemma contDiffOn_coordPartialDeriv_infty {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (i : Fin n) :
    ContDiffOn ℝ ∞ (coordPartialDeriv i f) s := by
  intro x hx
  have hAt : ContDiffAt ℝ ∞ f x := (hf x hx).contDiffAt (hs.mem_nhds hx)
  exact ((hAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

private lemma contDiff_iterate_coordPartialDeriv_infty {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) (k : ℕ) :
    ContDiff ℝ ∞ ((coordPartialDeriv i)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_univ.mp (contDiffOn_coordPartialDeriv_infty isOpen_univ ih.contDiffOn i)

private lemma foldl_coordPartialDeriv_smul {n : ℕ} (α : Fin n →₀ ℕ) (c : ℝ) :
    ∀ (l : List (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ u →
      l.foldl (fun v i ↦ (coordPartialDeriv i)^[α i] v) (c • u) =
        c • l.foldl (fun v i ↦ (coordPartialDeriv i)^[α i] v) u := by
  intro l
  induction l with
  | nil => intro u _; rfl
  | cons a l ih =>
    intro u hu
    simp only [List.foldl_cons]
    have hiter : (coordPartialDeriv a)^[α a] (c • u) = c • (coordPartialDeriv a)^[α a] u := by
      induction α a with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]
        ext w
        have hd_k : DifferentiableAt ℝ ((coordPartialDeriv a)^[k] u) w :=
          ((contDiff_iterate_coordPartialDeriv_infty hu a k).differentiable (by simp)) w
        exact coordPartialDeriv_smul_at a c hd_k
    rw [hiter, ih _ (contDiff_iterate_coordPartialDeriv_infty hu a (α a))]

/-- **Differentiation under the integral sign for the `d`-plane normal operator**:
if `0 < d < n`, `U ⊆ ℝ^n` is open, `x₀ ∈ U`, and `f ∈ C_c^∞(ℝ^n)` vanishes identically on `U`,
then for any constant-coefficient differential operator `P(∂)`,
`(P(∂) R_d^* R_d f)(x₀) = (ω_{d-1}/ω_{n-1}) ∫_{ℝ^n} f(x₀ - y) (P(∂) |·|^{-(n-d)})(y) dy`. -/
theorem applyMultiPDO_dPlaneNormal_eq_integral {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f)
    (hfU : ∀ x ∈ U, f x = 0) (P : MvPolynomial (Fin n) ℝ) :
    applyMultiPDO P (MeasureTheory.dPlaneNormal (d := d) f) x₀ =
      (MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          f (x₀ - y) * applyMultiPDO P (rieszKernel n d) y := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hf_ball : ∀ z ∈ Metric.ball x₀ (2 * δ), f z = 0 := by
    intro z hz
    refine hfU z (hr_sub ?_)
    have h2 : 2 * δ = r := mul_div_cancel₀ r two_ne_zero
    rwa [h2] at hz
  let c : ℝ := MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n
  have hc_ne : c ≠ 0 :=
    (div_pos (MvPolynomial.sphereSurfaceArea_pos hd0)
      (MvPolynomial.sphereSurfaceArea_pos (by omega))).ne'
  have hN_eq : MeasureTheory.dPlaneNormal (d := d) f =
      c • fun w : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * rieszKernel n d y := by
    ext w
    rw [MeasureTheory.dPlaneNormal_eq_integral_sub hd0 hdn hf_smooth.continuous hf_cpt w]
    rfl
  have hconv_smooth : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * rieszKernel n d y) := by
    have hcd := MeasureTheory.contDiff_dPlaneNormal_of_hasCompactSupport hd0 hdn hf_smooth hf_cpt
    rw [hN_eq] at hcd
    have hcd_smul := hcd.const_smul c⁻¹
    convert hcd_smul using 1
    ext w
    simp [hc_ne]
  rw [hN_eq]
  have hpull_smul : applyMultiPDO P (c • fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * rieszKernel n d y) x₀ =
      c * applyMultiPDO P (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * rieszKernel n d y) x₀ := by
    simp only [applyMultiPDO_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [multiPartialDeriv_eq_foldl,
      foldl_coordPartialDeriv_smul α c (List.finRange n) _ hconv_smooth,
      ← multiPartialDeriv_eq_foldl, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpull_smul]
  congr 1
  simp only [applyMultiPDO_apply]
  have hx₀_mem : x₀ ∈ Metric.ball x₀ (δ / 2) := Metric.mem_ball_self (half_pos hδ)
  have hterm : ∀ α ∈ P.support,
      P.coeff α * multiPartialDeriv α (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), f (w - y) * rieszKernel n d y) x₀ =
      ∫ y : EuclideanSpace ℝ (Fin n),
        f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y) := by
    intro α _
    rw [multiPartialDeriv_integral_sub_mul_on hδ hf_smooth.continuous hf_cpt hf_ball
      (contDiffOn_rieszKernel n d) α hx₀_mem, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    ring
  have hint_term : ∀ α ∈ P.support, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) volume := by
    intro α _
    have hint := integrable_mul_comp_sub_on hδ hf_smooth.continuous hf_cpt hf_ball
      (contDiffOn_multiPartialDeriv isOpen_ne (contDiffOn_rieszKernel n d) α) hx₀_mem
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        f (x₀ - y) * multiPartialDeriv α (rieszKernel n d) y) volume := by
      refine (hint.comp_sub_left x₀).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [sub_sub_cancel]
    have hmul_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) =
        fun y ↦ P.coeff α * (f (x₀ - y) * multiPartialDeriv α (rieszKernel n d) y) := by
      ext y
      ring
    rw [hmul_eq]
    exact hint_y.const_mul (P.coeff α)
  rw [Finset.sum_congr rfl hterm]
  have hsum_int : ∀ (S : Finset (Fin n →₀ ℕ)),
      (∀ α ∈ S, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) volume) →
      (∑ α ∈ S, ∫ y : EuclideanSpace ℝ (Fin n),
        f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ∑ α ∈ S, f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ α ∈ S, f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) volume := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hS
      obtain ⟨ih_eq, ih_int⟩ := ih (fun α hα ↦ hS α (Finset.mem_insert_of_mem hα))
      have ha_int := hS a (Finset.mem_insert_self a S)
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_insert ha, ih_eq, ← integral_add ha_int ih_int]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Finset.sum_insert ha]
      · have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ∑ α ∈ insert a S, f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) =
            (fun y ↦ f (x₀ - y) * (P.coeff a * multiPartialDeriv a (rieszKernel n d) y)) +
            (fun y ↦ ∑ α ∈ S,
              f (x₀ - y) * (P.coeff α * multiPartialDeriv α (rieszKernel n d) y)) := by
          ext y
          simp only [Pi.add_apply]
          exact Finset.sum_insert ha
        rw [hfun]
        exact ha_int.add ih_int
  rw [(hsum_int P.support hint_term).1]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]

end ParametricRieszDifferentiation

section KelvinInversionAndStoneWeierstrass

/-- **Kelvin inversion change-of-variables formula on concentric annuli** (Section 4.2):
for `1 ≤ n`, `0 < r₁ < r₂`, and `h : ℝ^n → ℝ` continuous on the closed annulus
`A(0, r₁, r₂) = closedBall 0 r₂ \ ball 0 r₁`, substituting `y = ‖x‖^(-2) • x` transforms the
integral over `A(0, r₁, r₂)` into the integral over `A(0, r₂⁻¹, r₁⁻¹)` with Jacobian
`‖x‖^(-2n)`. -/
theorem integral_annulus_kelvin {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁)) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁, h y =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁⁻¹ \ Metric.ball 0 r₂⁻¹,
        h (‖x‖ ^ (-2 : ℝ) • x) * ‖x‖ ^ (-2 * (n : ℝ)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let A₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁
  let A₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁⁻¹ \ Metric.ball 0 r₂⁻¹
  have hA₁_meas : MeasurableSet A₁ := measurableSet_closedBall.diff measurableSet_ball
  have hA₂_meas : MeasurableSet A₂ := measurableSet_closedBall.diff measurableSet_ball
  have hA₁_cpt : IsCompact A₁ := (isCompact_closedBall 0 r₂).diff Metric.isOpen_ball
  have hA₂_cpt : IsCompact A₂ := (isCompact_closedBall 0 r₁⁻¹).diff Metric.isOpen_ball
  have hA₂_sub_ne : ∀ x ∈ A₂, x ≠ 0 := by
    intro x hx h0
    have hnot : r₂⁻¹ ≤ ‖x‖ := by
      simpa [A₂, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
    rw [h0, norm_zero] at hnot
    linarith [inv_pos.mpr hr₂]
  have hh₂_cont : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ h (‖x‖ ^ (-2 : ℝ) • x) * ‖x‖ ^ (-2 * (n : ℝ))) A₂ := by
    refine (hh_cont.comp ?_ ?_).mul ?_
    · refine (ContinuousOn.rpow_const continuous_norm.continuousOn fun x hx ↦ Or.inl ?_).smul
        continuousOn_id
      exact norm_ne_zero_iff.mpr (hA₂_sub_ne x hx)
    · intro x hx
      have hx_ne : x ≠ 0 := hA₂_sub_ne x hx
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hnorm_inv : ‖‖x‖ ^ (-2 : ℝ) • x‖ = ‖x‖⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
        calc
          ‖x‖ ^ (-2 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ (-2 + 1 : ℝ) := (Real.rpow_add hnorm_pos _ _).symm
          _ = ‖x‖⁻¹ := by norm_num; exact Real.rpow_neg_one ‖x‖
      have hx_bounds : r₂⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r₁⁻¹ := by
        refine ⟨?_, ?_⟩
        · simpa [A₂, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
        · simpa [A₂, Metric.mem_closedBall, dist_zero_right] using hx.1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hnorm_inv]
        exact (inv_le_comm₀ hr₂ hnorm_pos).mp hx_bounds.1
      · rw [Metric.mem_ball, dist_zero_right, not_lt, hnorm_inv]
        exact (le_inv_comm₀ hnorm_pos hr₁).mp hx_bounds.2
    · exact ContinuousOn.rpow_const continuous_norm.continuousOn fun x hx ↦
        Or.inl (norm_ne_zero_iff.mpr (hA₂_sub_ne x hx))
  have hint₁ : Integrable (A₁.indicator h) volume :=
    (hh_cont.integrableOn_compact hA₁_cpt).integrable_indicator hA₁_meas
  have hint₂ : Integrable (A₂.indicator
      (fun x ↦ h (‖x‖ ^ (-2 : ℝ) • x) * ‖x‖ ^ (-2 * (n : ℝ)))) volume :=
    (hh₂_cont.integrableOn_compact hA₂_cpt).integrable_indicator hA₂_meas
  rw [← integral_indicator hA₁_meas, ← integral_indicator hA₂_meas,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint₁,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint₂,
    finrank_euclideanSpace_fin]
  let G : ℝ → ℝ := fun r ↦
    r ^ (n - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      A₁.indicator h (r • u.1) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hsub := integral_comp_rpow_Ioi G (p := -1) (by norm_num)
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  dsimp only [G]
  rw [Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hjac : ρ ^ (-1 - 1 : ℝ) * (ρ⁻¹) ^ (n - 1) = ρ ^ (n - 1) * ρ ^ (-2 * (n : ℝ)) := by
    rw [← Real.rpow_neg_one ρ, ← Real.rpow_natCast (ρ ^ (-1 : ℝ)) (n - 1),
      ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ, ← Real.rpow_natCast ρ (n - 1),
      ← Real.rpow_add hρ, Nat.cast_sub hn, Nat.cast_one]
    congr 1
    ring
  have hsph : ρ ^ (-2 * (n : ℝ)) *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        A₁.indicator h (ρ⁻¹ • u.1) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        A₂.indicator (fun x ↦ h (‖x‖ ^ (-2 : ℝ) • x) * ‖x‖ ^ (-2 * (n : ℝ))) (ρ • u.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
    have hnorm_ρu : ‖ρ • u.1‖ = ρ := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hρ.le]
    have hnorm_inv : ‖ρ⁻¹ • u.1‖ = ρ⁻¹ := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    have hmem_iff : ρ⁻¹ • u.1 ∈ A₁ ↔ ρ • u.1 ∈ A₂ := by
      simp only [A₁, A₂, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_lt, hnorm_ρu, hnorm_inv]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
      · exact (le_inv_comm₀ hr₁ hρ).mp h2
      · exact (inv_le_comm₀ hρ hr₂).mp h1
      · exact (inv_le_comm₀ hr₂ hρ).mp h2
      · exact (le_inv_comm₀ hρ hr₁).mp h1
    by_cases hmem : ρ • u.1 ∈ A₂
    · rw [Set.indicator_of_mem (hmem_iff.mpr hmem), Set.indicator_of_mem hmem]
      have hvec : ‖ρ • u.1‖ ^ (-2 : ℝ) • (ρ • u.1) = ρ⁻¹ • u.1 := by
        rw [hnorm_ρu, smul_smul]
        have hpow : ρ ^ (-2 : ℝ) * ρ = ρ⁻¹ := by
          calc
            ρ ^ (-2 : ℝ) * ρ = ρ ^ (-2 : ℝ) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ρ ^ (-2 + 1 : ℝ) := (Real.rpow_add hρ _ _).symm
            _ = ρ⁻¹ := by norm_num; exact Real.rpow_neg_one ρ
        rw [hpow]
      rw [hvec, hnorm_ρu]
      ring
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hmem), Set.indicator_of_notMem hmem, mul_zero]
  rw [← hsph, ← mul_assoc, hjac, mul_assoc]

private noncomputable def mvPolynomialToClosedBallAlgHom (n : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(K, ℝ) where
  toFun p :=
    { toFun := fun x ↦ MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin n)) j) p
      continuous_toFun := by
        induction p using MvPolynomial.induction_on' with
        | monomial α c =>
          simp only [MvPolynomial.eval_monomial, Finsupp.prod]
          fun_prop
        | add p q ihp ihq =>
          simp only [map_add]
          exact ihp.add ihq }
  map_one' := by ext x; simp
  map_mul' p q := by ext x; simp
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp
  commutes' r := by ext x; simp

/-- **Stone–Weierstrass orthogonality lemma on the closed unit ball**:
if `g : ℝ^n → ℝ` is continuous on `Metric.closedBall 0 1` and orthogonal on `Metric.closedBall 0 1`
to every multivariate polynomial `p : MvPolynomial (Fin n) ℝ`, then `g` vanishes identically on
`Metric.closedBall 0 1`. -/
theorem eqOn_closedBall_zero_of_integral_mul_mvPolynomial_eq_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (horth : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        g x * MvPolynomial.eval (fun j ↦ x j) p = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = 0 := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK_cpt : IsCompact K := isCompact_closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let A : Subalgebra ℝ C(K, ℝ) := (mvPolynomialToClosedBallAlgHom n K).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hx1 : (x : EuclideanSpace ℝ (Fin n)) ≠ y := Subtype.coe_ne_coe.mpr hxy
    have hcoord : ∃ j : Fin n,
        (x : EuclideanSpace ℝ (Fin n)) j ≠ (y : EuclideanSpace ℝ (Fin n)) j := by
      by_contra hall
      push Not at hall
      exact hx1 (WithLp.ofLp_injective 2 (funext hall))
    obtain ⟨j, hj⟩ := hcoord
    let Xj : MvPolynomial (Fin n) ℝ := MvPolynomial.X j
    have hmemA : mvPolynomialToClosedBallAlgHom n K Xj ∈ A := AlgHom.mem_range_self _ Xj
    refine ⟨⇑(mvPolynomialToClosedBallAlgHom n K Xj),
      ⟨mvPolynomialToClosedBallAlgHom n K Xj, hmemA, rfl⟩, ?_⟩
    simpa [mvPolynomialToClosedBallAlgHom, Xj] using hj
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let gC : C(K, ℝ) := ⟨fun x : K ↦ g x.1, hg_cont.domRestrict⟩
  have hgC_mem : gC ∈ A.topologicalClosure := by
    rw [hdense]
    trivial
  have hpoly_cont : ∀ p : MvPolynomial (Fin n) ℝ,
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ x j) p) K := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      fun_prop
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add]
      exact ih₁.add ih₂
  have hL2_zero : ∫ x in K, g x * g x = 0 := by
    have hnonneg : 0 ≤ ∫ x in K, g x * g x :=
      setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_self_nonneg (g x)
    have hle : ∀ ε : ℝ, 0 < ε → ∫ x in K, g x * g x ≤ ε := by
      intro ε hε
      let C₁ : ℝ := ∫ x in K, |g x|
      have hC₁_nonneg : 0 ≤ C₁ :=
        setIntegral_nonneg measurableSet_closedBall fun x _ ↦ abs_nonneg (g x)
      let δ : ℝ := ε / (C₁ + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨q, hqA, hdist⟩ := Metric.mem_closure_iff.mp hgC_mem δ hδ
      rcases hqA with ⟨p, rfl⟩
      have hclose : ∀ x ∈ K, |g x - MvPolynomial.eval (fun j ↦ x j) p| ≤ δ := by
        intro x hx
        have h1 := ContinuousMap.norm_coe_le_norm
          (gC - mvPolynomialToClosedBallAlgHom n K p) ⟨x, hx⟩
        rw [dist_eq_norm] at hdist
        exact h1.trans hdist.le
      have hint_g2 : IntegrableOn (fun x ↦ g x * g x) K volume :=
        (hg_cont.mul hg_cont).integrableOn_compact hK_cpt
      have hint_gp : IntegrableOn (fun x ↦ g x * MvPolynomial.eval (fun j ↦ x j) p) K volume :=
        (hg_cont.mul (hpoly_cont p)).integrableOn_compact hK_cpt
      have hint_diff : IntegrableOn
          (fun x ↦ g x * (g x - MvPolynomial.eval (fun j ↦ x j) p)) K volume := by
        have hfun : (fun x ↦ g x * (g x - MvPolynomial.eval (fun j ↦ x j) p)) =
            (fun x ↦ g x * g x) - fun x ↦ g x * MvPolynomial.eval (fun j ↦ x j) p := by
          ext x
          simp only [Pi.sub_apply]
          ring
        rw [hfun]
        exact hint_g2.sub hint_gp
      have hint_abs : IntegrableOn (fun x ↦ |g x| * δ) K volume :=
        (hg_cont.abs.integrableOn_compact hK_cpt).mul_const δ
      have heq_sub : ∫ x in K, g x * g x =
          ∫ x in K, g x * (g x - MvPolynomial.eval (fun j ↦ x j) p) := by
        have hfun : (fun x ↦ g x * g x) =
            fun x ↦ g x * (g x - MvPolynomial.eval (fun j ↦ x j) p) +
              g x * MvPolynomial.eval (fun j ↦ x j) p := by
          ext x
          ring
        rw [hfun, integral_add hint_diff hint_gp, horth p, add_zero]
      rw [heq_sub]
      calc
        ∫ x in K, g x * (g x - MvPolynomial.eval (fun j ↦ x j) p)
          ≤ ∫ x in K, |g x| * δ := by
            refine setIntegral_mono_on hint_diff hint_abs measurableSet_closedBall fun x hx ↦ ?_
            calc
              g x * (g x - MvPolynomial.eval (fun j ↦ x j) p)
                ≤ |g x * (g x - MvPolynomial.eval (fun j ↦ x j) p)| := le_abs_self _
              _ = |g x| * |g x - MvPolynomial.eval (fun j ↦ x j) p| := abs_mul _ _
              _ ≤ |g x| * δ := mul_le_mul_of_nonneg_left (hclose x hx) (abs_nonneg _)
        _ = C₁ * δ := by
            rw [integral_mul_const]
        _ ≤ ε := by
            dsimp only [δ]
            rw [mul_div_assoc']
            exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have hle_zero : ∫ x in K, g x * g x ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε ↦ by rw [zero_add]; exact hle ε hε
    linarith
  have hsq_cont : ContinuousOn (fun x ↦ g x * g x) K := hg_cont.mul hg_cont
  have hae : ∀ᵐ x ∂(volume.restrict K), g x * g x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_self_nonneg (g x))
      (hsq_cont.integrableOn_compact hK_cpt)).mp hL2_zero
  have hball_zero : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g x * g x = 0 := by
    intro y hy
    by_contra hne_y
    have hpos_y : 0 < g y * g y := lt_of_le_of_ne (mul_self_nonneg (g y)) (Ne.symm hne_y)
    have hcont_ball : ContinuousOn (fun x ↦ g x * g x)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      hsq_cont.mono Metric.ball_subset_closedBall
    have hnhd_pos : ∀ᶠ x in nhds y, 0 < g x * g x :=
      ((hcont_ball y hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)).eventually
        (Ioi_mem_nhds hpos_y)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hnhd_pos (Metric.isOpen_ball.mem_nhds hy))
    have hae_ball : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)),
        g x * g x = 0 :=
      ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall hae
    have hae_r : ∀ᵐ x ∂(volume.restrict (Metric.ball y r)), g x * g x = 0 :=
      ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ (hr_sub hx).2) hae_ball
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae_r
    have hset_eq : {x | ¬(x ∈ Metric.ball y r → g x * g x = 0)} = Metric.ball y r := by
      ext x
      simp only [Set.mem_ofPred_eq, not_imp, and_iff_left_iff_imp]
      intro hx
      exact ((hr_sub hx).1).ne'
    rw [hset_eq] at hae_r
    exact (Metric.measure_ball_pos volume y hr_pos).ne' hae_r
  intro x hx
  rcases eq_or_ne n 0 with rfl | hn0
  · have hx0 : x = 0 := Subsingleton.elim x 0
    have h00 := hball_zero 0 (Metric.mem_ball_self zero_lt_one)
    rw [hx0]
    exact mul_self_eq_zero.mp h00
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hmem_clos : x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
      exact hx
    have hsq_x : g x * g x = 0 := by
      rw [mem_closure_iff_seq_limit] at hmem_clos
      obtain ⟨u, hu_ball, hu_tendsto⟩ := hmem_clos
      have hlim : Tendsto (fun m ↦ g (u m) * g (u m)) atTop (𝓝 (g x * g x)) :=
        (hsq_cont x hx).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
            (Filter.Eventually.of_forall fun m ↦ Metric.ball_subset_closedBall (hu_ball m)))
      have hzero_seq : (fun m ↦ g (u m) * g (u m)) = fun _ ↦ (0 : ℝ) :=
        funext fun m ↦ hball_zero (u m) (hu_ball m)
      rw [hzero_seq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    exact mul_self_eq_zero.mp hsq_x

end KelvinInversionAndStoneWeierstrass

section OddDimensionUCP

private theorem eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt_unitBall {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g)
    (hg_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0)
    (hinf : VanishesToInfiniteOrderAt (MeasureTheory.dPlaneNormal (d := d) g) 0) :
    g = 0 := by
  obtain ⟨R₀, _, _, _, hsupp, _⟩ :=
    exists_radius_support_bound hg_smooth.continuous hg_cpt
  let R : ℝ := max R₀ 1 + 1
  have hR1 : 1 < R := by dsimp only [R]; linarith [le_max_right R₀ 1]
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1
  have hsuppR : ∀ y : EuclideanSpace ℝ (Fin n), R ≤ ‖y‖ → g y = 0 := fun y hy ↦
    hsupp y (by dsimp only [R] at hy; linarith [le_max_left R₀ 1])
  let gTilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if x = 0 then 0 else g (-(‖x‖ ^ (-2 : ℝ) • x)) * ‖x‖ ^ (-((n : ℝ) + (d : ℝ)))
  have hgTilde_zero_small : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹, gTilde x = 0 := by
    intro x hx
    dsimp only [gTilde]
    split_ifs with hx0
    · rfl
    · have hx_lt : ‖x‖ < R⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hnorm_inv : ‖-(‖x‖ ^ (-2 : ℝ) • x)‖ = ‖x‖⁻¹ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        calc
          ‖x‖ ^ (-2 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ (-2 + 1 : ℝ) := (Real.rpow_add hx_pos _ _).symm
          _ = ‖x‖⁻¹ := by norm_num; exact Real.rpow_neg_one ‖x‖
      have hR_le : R ≤ ‖-(‖x‖ ^ (-2 : ℝ) • x)‖ := by
        rw [hnorm_inv]
        exact (le_inv_comm₀ hx_pos hR_pos).mp hx_lt.le
      rw [hsuppR _ hR_le, zero_mul]
  have hgTilde_cont : Continuous gTilde := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hev : gTilde =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin n))] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
          (inv_pos.mpr hR_pos)] with y hy
        exact hgTilde_zero_small y hy
      exact continuousAt_const.congr hev.symm
    · have hev : gTilde =ᶠ[nhds x] fun y : EuclideanSpace ℝ (Fin n) ↦
          g (-(‖y‖ ^ (-2 : ℝ) • y)) * ‖y‖ ^ (-((n : ℝ) + (d : ℝ))) := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
        simp [gTilde, hy]
      refine ContinuousAt.congr ?_ hev.symm
      have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have h1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -(‖y‖ ^ (-2 : ℝ) • y)) x :=
        ((continuousAt_id.norm.rpow_const (Or.inl hnorm_ne)).smul continuousAt_id).neg
      have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-((n : ℝ) + (d : ℝ)))) x :=
        continuousAt_id.norm.rpow_const (Or.inl hnorm_ne)
      exact (hg_smooth.continuous.continuousAt.comp h1).mul h2
  let A₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 1
  have hA₁_ne : ∀ y ∈ A₁, y ≠ 0 := by
    intro y hy h0
    have h1 : 1 ≤ ‖y‖ := by simpa [A₁, Metric.mem_ball, dist_zero_right, not_lt] using hy.2
    rw [h0, norm_zero] at h1
    linarith
  have hpoly_A₁ : ∀ p : MvPolynomial (Fin n) ℝ,
      ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (fun j ↦ y j / ‖y‖ ^ 2) p) A₁ := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      refine continuousOn_const.mul ?_
      induction α.support using Finset.induction_on with
      | empty =>
        simpa using
          (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) A₁)
      | insert j s hj ih =>
        have hprod : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ∏ x ∈ insert j s, (y x / ‖y‖ ^ 2) ^ α x) =
            fun y ↦ (y j / ‖y‖ ^ 2) ^ α j * ∏ x ∈ s, (y x / ‖y‖ ^ 2) ^ α x := by
          ext y
          exact Finset.prod_insert hj
        rw [hprod]
        refine (ContinuousOn.pow ?_ _).mul ih
        exact ((EuclideanSpace.proj j).continuous.continuousOn).div
          (continuous_norm.pow 2).continuousOn fun y hy ↦
            pow_ne_zero 2 (norm_ne_zero_iff.mpr (hA₁_ne y hy))
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add]
      exact ih₁.add ih₂
  have hpoly_ball : ∀ p : MvPolynomial (Fin n) ℝ,
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ x j) p)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      fun_prop
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add]
      exact ih₁.add ih₂
  have horth : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        gTilde x * MvPolynomial.eval (fun j ↦ x j) p = 0 := by
    intro p
    obtain ⟨P, hP⟩ := exists_multiPDO_rieszKernel_mvPolynomial hd0 hdn hdodd p
    have h0_pdo : applyMultiPDO P (MeasureTheory.dPlaneNormal (d := d) g) 0 = 0 :=
      applyMultiPDO_eq_zero_of_vanishesToInfiniteOrderAt P hinf
    rw [applyMultiPDO_dPlaneNormal_eq_integral hd0 hdn Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one) hg_smooth hg_cpt hg_ball P] at h0_pdo
    have hc_pos : 0 < MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n :=
      div_pos (MvPolynomial.sphereSurfaceArea_pos hd0)
        (MvPolynomial.sphereSurfaceArea_pos (by omega))
    have hint_zero : ∫ y : EuclideanSpace ℝ (Fin n),
        g (0 - y) * applyMultiPDO P (rieszKernel n d) y = 0 :=
      (mul_eq_zero.mp h0_pdo).resolve_left hc_pos.ne'
    have hA₁_meas : MeasurableSet A₁ := measurableSet_closedBall.diff measurableSet_ball
    have hsupp_ann : ∀ y ∉ A₁, g (0 - y) * applyMultiPDO P (rieszKernel n d) y = 0 := by
      intro y hy
      simp only [A₁, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_and, not_lt] at hy
      by_cases hyR : ‖y‖ ≤ R
      · have hy1 : ‖-y‖ < 1 := by
          rw [norm_neg]
          exact not_le.mp (hy hyR)
        rw [zero_sub, hg_ball (-y) (by simpa [Metric.mem_ball, dist_zero_right] using hy1),
          zero_mul]
      · have hy_gt : R ≤ ‖-y‖ := by
          rw [norm_neg]
          exact (not_le.mp hyR).le
        rw [zero_sub, hsuppR (-y) hy_gt, zero_mul]
    have hind_eq : A₁.indicator (fun y ↦ g (0 - y) * applyMultiPDO P (rieszKernel n d) y) =
        fun y ↦ g (0 - y) * applyMultiPDO P (rieszKernel n d) y := by
      ext y
      by_cases hy : y ∈ A₁
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hsupp_ann y hy]
    rw [← hind_eq, integral_indicator hA₁_meas] at hint_zero
    let h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      g (-y) * MvPolynomial.eval (fun j ↦ y j / ‖y‖ ^ 2) p * rieszKernel n d y
    have hset_eq : ∫ y in A₁, g (0 - y) * applyMultiPDO P (rieszKernel n d) y =
        ∫ y in A₁, h y := by
      refine setIntegral_congr_fun hA₁_meas fun y hy ↦ ?_
      dsimp only [h]
      rw [zero_sub, hP (hA₁_ne y hy), mul_assoc]
    rw [hset_eq] at hint_zero
    have hh_cont : ContinuousOn h A₁ :=
      ((hg_smooth.continuous.comp continuous_neg).continuousOn.mul (hpoly_A₁ p)).mul
        ((contDiffOn_rieszKernel n d).continuousOn.mono fun y hy ↦ hA₁_ne y hy)
    rw [integral_annulus_kelvin (by omega) zero_lt_one hR1 hh_cont] at hint_zero
    let A₂ : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ)⁻¹ \ Metric.ball 0 R⁻¹
    have hA₂_meas : MeasurableSet A₂ := measurableSet_closedBall.diff measurableSet_ball
    have hkelvin_eq : ∫ x in A₂, h (‖x‖ ^ (-2 : ℝ) • x) * ‖x‖ ^ (-2 * (n : ℝ)) =
        ∫ x in A₂, gTilde x * MvPolynomial.eval (fun j ↦ x j) p := by
      refine setIntegral_congr_fun hA₂_meas fun x hx ↦ ?_
      have hx_ne : x ≠ 0 := by
        intro h0
        have h1 : R⁻¹ ≤ ‖x‖ := by simpa [A₂, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
        rw [h0, norm_zero] at h1
        linarith [inv_pos.mpr hR_pos]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hnorm_inv : ‖‖x‖ ^ (-2 : ℝ) • x‖ = ‖x‖⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        calc
          ‖x‖ ^ (-2 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ (-2 + 1 : ℝ) := (Real.rpow_add hx_pos _ _).symm
          _ = ‖x‖⁻¹ := by norm_num; exact Real.rpow_neg_one ‖x‖
      have hcoord_inv : (fun j : Fin n ↦ (‖x‖ ^ (-2 : ℝ) • x) j / ‖‖x‖ ^ (-2 : ℝ) • x‖ ^ 2) =
          fun j : Fin n ↦ x j := by
        ext j
        rw [hnorm_inv, inv_pow, div_inv_eq_mul]
        change (‖x‖ ^ (-2 : ℝ) * x j) * ‖x‖ ^ 2 = x j
        have hpow : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ 2 = 1 := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos]
          norm_num
        calc
          (‖x‖ ^ (-2 : ℝ) * x j) * ‖x‖ ^ 2 = (‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ 2) * x j := by ring
          _ = x j := by rw [hpow, one_mul]
      have hrpow_jac : rieszKernel n d (‖x‖ ^ (-2 : ℝ) • x) * ‖x‖ ^ (-2 * (n : ℝ)) =
          ‖x‖ ^ (-((n : ℝ) + (d : ℝ))) := by
        rw [rieszKernel_apply, hnorm_inv, ← Real.rpow_neg_one ‖x‖,
          ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
        congr 1
        ring
      dsimp only [h, gTilde]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne), hcoord_inv, ← hrpow_jac]
      ring
    rw [hkelvin_eq] at hint_zero
    have hsplit : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
        A₂ ∪ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹ := by
      ext x
      simp only [A₂, inv_one, Set.mem_union, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, not_lt]
      refine ⟨fun hx1 ↦ ?_, fun hxu ↦ ?_⟩
      · by_cases hlt : ‖x‖ < R⁻¹
        · exact Or.inr hlt
        · exact Or.inl ⟨hx1, not_lt.mp hlt⟩
      · rcases hxu with ⟨hx1, _⟩ | hlt
        · exact hx1
        · exact hlt.le.trans (inv_le_one_of_one_le₀ hR1.le)
    have hdisj : Disjoint A₂ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹) :=
      disjoint_sdiff_self_left
    have hint_ball_zero : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹,
        gTilde x * MvPolynomial.eval (fun j ↦ x j) p = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      dsimp only
      rw [hgTilde_zero_small x hx, zero_mul]
    have hint_A₂ : IntegrableOn (fun x ↦ gTilde x * MvPolynomial.eval (fun j ↦ x j) p) A₂ volume :=
      (hgTilde_cont.continuousOn.mul
        ((hpoly_ball p).mono (by simp [A₂, Set.sdiff_subset]))).integrableOn_compact
        ((isCompact_closedBall 0 1⁻¹).diff Metric.isOpen_ball)
    have hint_B : IntegrableOn (fun x ↦ gTilde x * MvPolynomial.eval (fun j ↦ x j) p)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹) volume := by
      refine (integrableOn_zero (μ := volume)
        (s := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹)).congr_fun ?_ measurableSet_ball
      intro x hx
      dsimp only
      rw [hgTilde_zero_small x hx, zero_mul]
    rw [hsplit, setIntegral_union hdisj measurableSet_ball hint_A₂ hint_B, hint_zero,
      hint_ball_zero, add_zero]
  have hgTilde_unit : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, gTilde x = 0 :=
    eqOn_closedBall_zero_of_integral_mul_mvPolynomial_eq_zero hgTilde_cont.continuousOn horth
  ext y
  rw [Pi.zero_apply]
  by_cases hy1 : ‖y‖ < 1
  · exact hg_ball y (by simpa [Metric.mem_ball, dist_zero_right] using hy1)
  · have hy_ge : 1 ≤ ‖y‖ := not_lt.mp hy1
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy_ge
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp hy_pos.ne'
    let x : EuclideanSpace ℝ (Fin n) := ‖y‖ ^ (-2 : ℝ) • (-y)
    have hx_ne : x ≠ 0 := smul_ne_zero (Real.rpow_pos_of_pos hy_pos _).ne' (neg_ne_zero.mpr hy_ne)
    have hx_norm : ‖x‖ = ‖y‖⁻¹ := by
      dsimp only [x]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      calc
        ‖y‖ ^ (-2 : ℝ) * ‖y‖ = ‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖y‖ ^ (-2 + 1 : ℝ) := (Real.rpow_add hy_pos _ _).symm
        _ = ‖y‖⁻¹ := by norm_num; exact Real.rpow_neg_one ‖y‖
    have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
      exact inv_le_one_of_one_le₀ hy_ge
    have hx_inv : -(‖x‖ ^ (-2 : ℝ) • x) = y := by
      dsimp only [x]
      rw [hx_norm, ← Real.rpow_neg_one ‖y‖, ← Real.rpow_mul hy_pos.le, smul_smul,
        ← Real.rpow_add hy_pos]
      norm_num
    have h0 := hgTilde_unit x hx_mem
    dsimp only [gTilde] at h0
    rw [ite_eq_right_iff.mpr (fun h0' ↦ absurd h0' hx_ne), hx_inv] at h0
    have hrpow_ne : ‖x‖ ^ (-((n : ℝ) + (d : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx_ne) _).ne'
    exact (mul_eq_zero.mp h0).resolve_right hrpow_ne

private lemma multiPartialDeriv_comp_add_smul {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ ∞ h) (α : Fin n →₀ ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    multiPartialDeriv α (fun w : EuclideanSpace ℝ (Fin n) ↦ h (x₀ + δ • w)) z =
      δ ^ (∑ j ∈ α.support, α j) * multiPartialDeriv α h (x₀ + δ • z) := by
  have hcoord : ∀ (j : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ u →
      coordPartialDeriv j (fun v : EuclideanSpace ℝ (Fin n) ↦ u (x₀ + δ • v)) w =
        δ * coordPartialDeriv j u (x₀ + δ • w) := by
    intro j u w hu
    have haff : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + δ • v)
        (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) w := by
      simpa using ((hasFDerivAt_id w).const_smul δ).const_add x₀
    have hu_diff : HasFDerivAt u (fderiv ℝ u (x₀ + δ • w)) (x₀ + δ • w) :=
      ((hu.differentiable (by simp)) (x₀ + δ • w)).hasFDerivAt
    have hcomp := hu_diff.comp w haff
    change (fderiv ℝ (u ∘ fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + δ • v) w)
      (EuclideanSpace.single j 1) =
      δ * (fderiv ℝ u (x₀ + δ • w)) (EuclideanSpace.single j 1)
    rw [hcomp.fderiv]
    simp [smul_apply]
  have hiter : ∀ (j : Fin n) (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (w : EuclideanSpace ℝ (Fin n)), ContDiff ℝ ∞ u →
      (coordPartialDeriv j)^[k] (fun v : EuclideanSpace ℝ (Fin n) ↦ u (x₀ + δ • v)) w =
        δ ^ k * (coordPartialDeriv j)^[k] u (x₀ + δ • w) := by
    intro j k
    induction k with
    | zero => intro u w _; simp
    | succ k ih =>
      intro u w hu
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hcongr : (coordPartialDeriv j)^[k]
          (fun v : EuclideanSpace ℝ (Fin n) ↦ u (x₀ + δ • v)) =
          (δ ^ k) • fun v ↦ (coordPartialDeriv j)^[k] u (x₀ + δ • v) :=
        funext fun v ↦ ih u v hu
      rw [hcongr]
      have hu_k : ContDiff ℝ ∞ ((coordPartialDeriv j)^[k] u) :=
        contDiff_iterate_coordPartialDeriv_infty hu j k
      have hu_k_aff : ContDiff ℝ ∞ (fun v ↦ (coordPartialDeriv j)^[k] u (x₀ + δ • v)) :=
        hu_k.comp (contDiff_const.add (contDiff_id.const_smul δ))
      rw [coordPartialDeriv_smul_at j (δ ^ k) ((hu_k_aff.differentiable (by simp)) w),
        hcoord j _ w hu_k, pow_succ]
      ring
  rw [multiPartialDeriv_eq_foldl, multiPartialDeriv_eq_foldl]
  have hfold : ∀ (l : List (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ u →
      l.foldl (fun v i ↦ (coordPartialDeriv i)^[α i] v)
        (fun w : EuclideanSpace ℝ (Fin n) ↦ u (x₀ + δ • w)) z =
      (l.map (fun i ↦ δ ^ (α i))).prod *
        l.foldl (fun v i ↦ (coordPartialDeriv i)^[α i] v) u (x₀ + δ • z) := by
    intro l
    induction l with
    | nil => intro u _; simp
    | cons a l ih =>
      intro u hu
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hu_a : ContDiff ℝ ∞ ((coordPartialDeriv a)^[α a] u) :=
        contDiff_iterate_coordPartialDeriv_infty hu a (α a)
      have hcongr : (coordPartialDeriv a)^[α a]
          (fun w : EuclideanSpace ℝ (Fin n) ↦ u (x₀ + δ • w)) =
          (δ ^ (α a)) • fun w : EuclideanSpace ℝ (Fin n) ↦
            (coordPartialDeriv a)^[α a] u (x₀ + δ • w) :=
        funext fun w ↦ hiter a (α a) u w hu
      have hstep := congrFun
        (congrArg (l.foldl (fun v i ↦ (coordPartialDeriv i)^[α i] v)) hcongr) z
      have hfold_smul := foldl_coordPartialDeriv_smul α (δ ^ (α a)) l
        (fun w : EuclideanSpace ℝ (Fin n) ↦ (coordPartialDeriv a)^[α a] u (x₀ + δ • w))
        (hu_a.comp (contDiff_const.add (contDiff_id.const_smul δ)))
      rw [hstep, congrFun hfold_smul z, Pi.smul_apply, smul_eq_mul, ih _ hu_a]
      ring
  rw [hfold (List.finRange n) h hh]
  congr 1
  have hprod : ((List.finRange n).map (fun i ↦ δ ^ (α i))).prod = ∏ i : Fin n, δ ^ (α i) := by
    rw [← Fin.prod_univ_def]
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ α.support) fun i _ hi ↦ ?_
  exact Finsupp.notMem_support_iff.mp hi

/-- **Theorem 2.5**: Let `0 < d < n` be an odd integer, `U ⊆ ℝ^n` an open
set, and `x₀ ∈ U`. If `f ∈ C_c^∞(ℝ^n)` vanishes identically on `U` and `R_d^* R_d f` vanishes to
infinite order at `x₀`, then `f = 0`. -/
theorem eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f)
    (hfU : ∀ x ∈ U, f x = 0)
    (hinf : VanishesToInfiniteOrderAt (MeasureTheory.dPlaneNormal (d := d) f) x₀) :
    f = 0 := by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f (x₀ + δ • z)
  have hg_smooth : ContDiff ℝ ∞ g :=
    hf_smooth.comp (contDiff_const.add (contDiff_id.const_smul δ))
  have hg_cpt : HasCompactSupport g := by
    let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (Homeomorph.smulOfNeZero δ hδ.ne').trans (Homeomorph.addLeft x₀)
    exact hf_cpt.comp_homeomorph e
  have hg_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0 := by
    intro z hz
    refine hfU (x₀ + δ • z) (hδ_sub ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith
  have hN_scale : MeasureTheory.dPlaneNormal (d := d) g =
      fun z : EuclideanSpace ℝ (Fin n) ↦
        δ ^ (-(d : ℝ)) * MeasureTheory.dPlaneNormal (d := d) f (x₀ + δ • z) := by
    ext z
    rw [MeasureTheory.dPlaneNormal_eq_integral_riesz hd0 hdn hg_smooth.continuous hg_cpt z,
      MeasureTheory.dPlaneNormal_eq_integral_riesz hd0 hdn hf_smooth.continuous hf_cpt
        (x₀ + δ • z)]
    have hcomp : ∫ w : EuclideanSpace ℝ (Fin n), g w * ‖z - w‖ ^ (-((n : ℝ) - (d : ℝ))) =
        δ ^ (-(d : ℝ)) * ∫ y : EuclideanSpace ℝ (Fin n),
          f y * ‖(x₀ + δ • z) - y‖ ^ (-((n : ℝ) - (d : ℝ))) := by
      let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        f y * ‖(x₀ + δ • z) - y‖ ^ (-((n : ℝ) - (d : ℝ)))
      have h1 := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) Φ δ
      have h2 := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun y ↦ Φ (δ • y)) (δ⁻¹ • x₀)
      rw [← h2] at h1
      rw [smul_eq_mul, finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.mpr (pow_pos hδ n)), ← Real.rpow_natCast δ n,
        ← Real.rpow_neg hδ.le] at h1
      have h3 : (∫ w : EuclideanSpace ℝ (Fin n), g w * ‖z - w‖ ^ (-((n : ℝ) - (d : ℝ)))) =
          δ ^ ((n : ℝ) - (d : ℝ)) * ∫ w : EuclideanSpace ℝ (Fin n), Φ (δ • (δ⁻¹ • x₀ + w)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only [g, Φ]
        rw [smul_add, smul_inv_smul₀ hδ.ne']
        have hdiff : (x₀ + δ • z) - (x₀ + δ • w) = δ • (z - w) := by
          rw [smul_sub]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg hδ.le,
          Real.mul_rpow hδ.le (norm_nonneg _)]
        calc
          f (x₀ + δ • w) * ‖z - w‖ ^ (-((n : ℝ) - (d : ℝ)))
            = (δ ^ ((n : ℝ) - (d : ℝ)) * δ ^ (-((n : ℝ) - (d : ℝ)))) *
                (f (x₀ + δ • w) * ‖z - w‖ ^ (-((n : ℝ) - (d : ℝ)))) := by
              rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul]
          _ = δ ^ ((n : ℝ) - (d : ℝ)) *
                (f (x₀ + δ • w) * (δ ^ (-((n : ℝ) - (d : ℝ))) *
                  ‖z - w‖ ^ (-((n : ℝ) - (d : ℝ))))) := by ring
      rw [h3, h1, ← mul_assoc, ← Real.rpow_add hδ]
      congr 1
      ring
    rw [hcomp]
    ring
  have hg_inf : VanishesToInfiniteOrderAt (MeasureTheory.dPlaneNormal (d := d) g) 0 := by
    intro α
    rw [hN_scale]
    have hNf_smooth : ContDiff ℝ ∞ (MeasureTheory.dPlaneNormal (d := d) f) :=
      MeasureTheory.contDiff_dPlaneNormal_of_hasCompactSupport hd0 hdn hf_smooth hf_cpt
    have hNf_comp_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.dPlaneNormal (d := d) f (x₀ + δ • z)) :=
      hNf_smooth.comp (contDiff_const.add (contDiff_id.const_smul δ))
    have hfun_smul : (fun z : EuclideanSpace ℝ (Fin n) ↦
        δ ^ (-(d : ℝ)) * MeasureTheory.dPlaneNormal (d := d) f (x₀ + δ • z)) =
        δ ^ (-(d : ℝ)) • fun z : EuclideanSpace ℝ (Fin n) ↦
          MeasureTheory.dPlaneNormal (d := d) f (x₀ + δ • z) := rfl
    have hpull : multiPartialDeriv α (fun z : EuclideanSpace ℝ (Fin n) ↦
        δ ^ (-(d : ℝ)) * MeasureTheory.dPlaneNormal (d := d) f (x₀ + δ • z)) 0 =
        δ ^ (-(d : ℝ)) * multiPartialDeriv α (fun z : EuclideanSpace ℝ (Fin n) ↦
          MeasureTheory.dPlaneNormal (d := d) f (x₀ + δ • z)) 0 := by
      rw [hfun_smul, multiPartialDeriv_eq_foldl,
        foldl_coordPartialDeriv_smul α (δ ^ (-(d : ℝ))) (List.finRange n) _ hNf_comp_smooth,
        Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hpull, multiPartialDeriv_comp_add_smul x₀ δ hNf_smooth α 0, smul_zero, add_zero,
      hinf α, mul_zero, mul_zero]
  have hg_zero : g = 0 :=
    eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt_unitBall hd0 hdn hdodd
      hg_smooth hg_cpt hg_ball hg_inf
  ext y
  rw [Pi.zero_apply]
  have hy_eq : f y = g (δ⁻¹ • (y - x₀)) := by
    dsimp only [g]
    rw [smul_inv_smul₀ hδ.ne', add_sub_cancel]
  rw [hy_eq, hg_zero, Pi.zero_apply]

/-- **Corollary (Subsection 2.2)**: For odd `0 < d < n` and any open set `U ⊆ ℝ^n`, the normal
operator `R_d^* R_d` has the strong unique continuation property on `U`. -/
theorem hasStrongUCPNormal_of_odd {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    HasStrongUCPNormal n d U :=
  fun _ hf_smooth hf_cpt hfU ⟨_, hx₀, hinf⟩ ↦
    eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt hd0 hdn hdodd hU hx₀ hf_smooth hf_cpt hfU hinf

/-- **Corollary (Subsection 2.2)**: If `0 < d < n` is odd, `U ⊆ ℝ^n` is nonempty and open, and
`f ∈ C_c^∞(ℝ^n)` satisfies `f|_U = 0` and `(R_d^* R_d f)|_U = 0`, then `f = 0`. -/
theorem eq_zero_of_dPlaneNormal_eqOn_open_of_odd {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f)
    (hfU : ∀ x ∈ U, f x = 0)
    (hNfU : ∀ x ∈ U, MeasureTheory.dPlaneNormal (d := d) f x = 0) :
    f = 0 :=
  ((hasStrongUCPNormal_of_odd hd0 hdn hdodd hU).toWeak hU hne) f hf_smooth hf_cpt hfU hNfU

/-- **Corollary (Subsection 2.2)**: For odd `0 < d < n` and any nonempty open set `U ⊆ ℝ^n`, the
normal operator `R_d^* R_d` has the weak unique continuation property on `U`. -/
theorem hasWeakUCPNormal_of_odd {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty) :
    HasWeakUCPNormal n d U :=
  (hasStrongUCPNormal_of_odd hd0 hdn hdodd hU).toWeak hU hne

/-- **Corollary (Subsection 2.2)**: If `0 < d < n` is odd, `U ⊆ ℝ^n` is nonempty and open, and
`f ∈ C_c^∞(ℝ^n)` vanishes on `U` with `R_d f(ξ) = 0` for every affine `d`-plane `ξ` intersecting
`U`, then `f = 0`. -/
theorem eq_zero_of_dPlaneTransform_eqOn_open_of_odd {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f)
    (hfU : ∀ x ∈ U, f x = 0)
    (hRd : ∀ ξ : MeasureTheory.AffineDPlane n d,
      (ξ.carrier ∩ U).Nonempty → MeasureTheory.dPlaneTransform f ξ = 0) :
    f = 0 :=
  ((hasWeakUCPNormal_of_odd hd0 hdn hdodd hU hne).toDPlane) f hf_smooth hf_cpt hfU hRd

/-- **Corollary (Subsection 2.2)**: For odd `0 < d < n` and any nonempty open set `U ⊆ ℝ^n`, the
`d`-plane transform `R_d` has the weak unique continuation property on `U`. -/
theorem hasWeakUCPDPlane_of_odd {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty) :
    HasWeakUCPDPlane n d U :=
  (hasWeakUCPNormal_of_odd hd0 hdn hdodd hU hne).toDPlane

/-- **Theorem 2.7 (`\label{ucp-rad}`, derived via `d = n - 1`)**: Let `n ≥ 2` be an even integer,
`U ⊆ ℝ^n` a nonempty open set, and `f ∈ C_c^∞(ℝ^n)`. If `f` vanishes on `U` and its hyperplane
Radon transform vanishes on all hyperplanes intersecting `U`, then `f = 0`. -/
theorem eq_zero_of_radonTransform_eqOn_open_of_even_via_dPlaneNormal {n : ℕ}
    (hn : 2 ≤ n) (hn_even : Even n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f)
    (hfU : ∀ x ∈ U, f x = 0)
    (hRad : ∀ (u : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      ‖u‖ = 1 → (∃ x ∈ U, ⟪x, u⟫_ℝ = s) →
        MeasureTheory.radonTransform (fun x ↦ (f x : ℂ)) u s = 0) :
    f = 0 := by
  have hd0 : 0 < n - 1 := by omega
  have hdn : n - 1 < n := by omega
  have hdodd : Odd (n - 1) := by
    obtain ⟨k, rfl⟩ := hn_even
    refine ⟨k - 1, by omega⟩
  refine eq_zero_of_dPlaneTransform_eqOn_open_of_odd hd0 hdn hdodd hU hne
    hf_smooth hf_cpt hfU fun ξ hξU ↦ ?_
  have horth_dim : Module.finrank ℝ ↥ξ.dirᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal ξ.dir
    rw [ξ.finrank_dir, finrank_euclideanSpace_fin] at hsum
    omega
  have horth_nt : Nontrivial ↥ξ.dirᗮ :=
    Module.nontrivial_of_finrank_pos (by rw [horth_dim]; exact zero_lt_one)
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : ↥ξ.dirᗮ)
  have hv1_ne : v.1 ≠ 0 := Subtype.coe_ne_coe.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖v.1‖⁻¹ • v.1
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1_ne)]
  have hu_mem : u ∈ ξ.dirᗮ := ξ.dirᗮ.smul_mem _ v.2
  have hspan_eq : (ℝ ∙ u) = ξ.dirᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem u ξ.dirᗮ).mpr hu_mem) ?_
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)), horth_dim]
  have hdir_eq : MeasureTheory.orthogonalHyperplane u = ξ.dir := by
    rw [MeasureTheory.orthogonalHyperplane_def, hspan_eq, Submodule.orthogonal_orthogonal]
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ ξ.offset_mem_orthogonal)
  have hξ_eq : MeasureTheory.AffineDPlane.ofHyperplane u hu s = ξ :=
    MeasureTheory.AffineDPlane.ext hdir_eq hs
  rw [← hξ_eq] at hξU ⊢
  obtain ⟨x, hx_car, hxU⟩ := hξU
  rw [MeasureTheory.AffineDPlane.mem_ofHyperplane_carrier_iff] at hx_car
  have hC := MeasureTheory.ofReal_dPlaneTransform_ofHyperplane f u hu s
  rw [hRad u s hu ⟨x, hxU, hx_car⟩, Complex.ofReal_eq_zero] at hC
  exact hC

end OddDimensionUCP

end Papers.arxiv_2502_07249

end
