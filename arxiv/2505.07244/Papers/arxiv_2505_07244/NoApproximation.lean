module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07244.InitialBehavior
public import Papers.arxiv_2505_07244.UniversalEmbedding

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Non-Approximation of Local Extrema and Small-Memory Failure of Universal Approximation

Formalization of Subsections 5.2 and 5.5 together with `\label{th:tau0}` and the disjointness
$A_{\textup{UE}} \cap A_{\textup{nUA}} = \emptyset$ from Subsection 3.3 of Christian Kuehn and
Sara-Viola Kuntz, *The Influence of the Memory Capacity of Neural DDEs on the Universal
Approximation Property*, `arXiv:2505.07244v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_07244.lem_step6_step7_band_contradiction`:
  topological band-separation contradiction combining `LevelSetSeparation` and Driver's
  special-solution Lipschitz estimate.
- `Papers.arxiv_2505_07244.ex_no_approximation_q_gt_n_counterexample`:
  explicit smooth counterexample at $(n, q, m) = (1, 2, 2)$ showing $m \le n$ is sharp in
  `\label{th:noapproximation}`.
- `Papers.arxiv_2505_07244.noApproxDelayBound`,
  `Papers.arxiv_2505_07244.fderiv_mapH_injective_of_le_noApproxDelayBound`:
  explicit continuous delay threshold $\tau_0(K) = \min(\max(T, 0), 1 / (4 K e)) \in
  C^0((0, \infty), [0, T])$ and global injectivity of $DH(y_1)$ for all $\tau \in [0, \tau_0(K)]$.
- `Papers.arxiv_2505_07244.NDDENonAugLipBoundedLeN`,
  `Papers.arxiv_2505_07244.NDDENonAugLipBounded`,
  `Papers.arxiv_2505_07244.NDDEParamNonAugLipBounded`,
  `Papers.arxiv_2505_07244.thm_no_approximation`,
  `Papers.arxiv_2505_07244.cor_no_approximation`,
  `Papers.arxiv_2505_07244.thm_tau0`,
  `Papers.arxiv_2505_07244.cor_neural_ode_no_universal_approximation`,
  `Papers.arxiv_2505_07244.paramRegionNoUA`,
  `Papers.arxiv_2505_07244.disjoint_paramRegionUE_paramRegionNoUA`,
  `Papers.arxiv_2505_07244.exists_morse_and_smallDelay_ndde_witness`:
  non-approximation of nondegenerate local extreme points, failure of
  universal approximation for the full Definition 2.5 general and parameterized non-augmented
  neural DDE classes ($1 \le m \le \max\{n, q\}$) with small memory capacity, neural-ODE special
  case $\tau = 0$,
  disjointness of $A_{\textup{UE}}$ and $A_{\textup{nUA}}$, and an unconditional non-degenerate
  joint witness.

## Source correspondence

- `\label{th:noapproximation}`, `\label{cor:noapproximation}`: Section 5.2 & Section 5.5.
- `\label{th:tau0}` and $A_{\textup{nUA}}$: Section 3.3.

## Formalization notes

- `\label{th:noapproximation}` (`paper.tex:1617-1630`): Definition 2.5 defines non-augmented
  architectures by $1 \le m \le \max\{n, q\}$, whereas `paper.tex:1707` and Step 2
  (`paper.tex:2130`) assume $m \le n$. When $q > n$ (e.g. $n = 1, q = 2, m = 2$), the map
  $\Psi(x) = (\sin(x_1)^2, 0)$ has a nondegenerate local minimum at $0$ yet is embedded with zero
  error by a smooth globally Lipschitz non-augmented neural DDE for all $\tau \in [0, T]$
  (`ex_no_approximation_q_gt_n_counterexample`), so `thm_no_approximation` uses
  `NDDENonAugLipBoundedLeN` ($1 \le m \le n$).
- `\label{cor:noapproximation}` (`paper.tex:1636-1643`), `\label{th:tau0}` (`paper.tex:1003-1013`),
  and the neural-ODE special case (`paper.tex:1030`): hold for the full Definition 2.5
  non-augmented classes `NDDENonAugLipBounded` and `NDDEParamNonAugLipBounded` ($1 \le m \le
  \max\{n, q\}$) for all $n, q \ge 1$ — via `thm_no_approximation` when $q \le n$ and via the
  uniform global Lipschitz bound $\max(\tilde{w}, 0) e^{K T} \max(w, 0)$ when $q > n$.
-/

public section

namespace Papers.arxiv_2505_07244

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

local notation "H[" τ ", " m "]" => C(Icc (-τ) 0, Fin m → ℝ)

/-! ### 1. Steps 6–7 Band-Separation Contradiction and the $q > n$ Counterexample -/

section BandContradictionAndCounterexample

/-- **Steps 6–7 topological band-separation contradiction** (`paper.tex:2204-2299`): combining
`LevelSetSeparation.exists_tau3_targetBand_separation`,
`LevelSetSeparation.exists_frontier_mem_separatingHalfSpaceLe`, and Driver's forward exponential
estimate on $\overline{I}$ rules out $\varepsilon$-accurate approximation at both $p_1 \in
\mathcal{K}_1$ and $\partial \mathcal{K}_1$ once $\kappa$ and $e^{-\beta}$ are small. -/
theorem lem_step6_step7_band_contradiction {q m : ℕ} {K₁ : Set (Fin m → ℝ)} (hK₁ : IsCompact K₁)
    {p₁ : Fin m → ℝ} {ε r₀ T C₂ : ℝ} (hε : 0 < ε) (hr₀ : 2 * ε < r₀ ^ 2)
    (hT : 0 < T) (hC₂ : 0 < C₂)
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q)
    (hW_row : ∃ j : Fin m, Wtilde i j ≠ 0) (ψp : ℝ) :
    let rowNorm := ∑ j : Fin m, |Wtilde i j|
    ∃ τ₃ > 0, ∃ δ_star > 0,
      δ_star = r₀ ^ 2 - 2 * ε - 2 * delayTailError (rowNorm * C₂) T τ₃ ∧
      ∀ {κ K A β τ : ℝ}, 0 < κ → Metric.ball p₁ κ ⊆ K₁ →
        0 < τ → τ ≤ τ₃ → K * τ * Real.exp 1 < 1 → β * τ ≤ T →
        C₂ * Real.exp (-β) ≤ κ / 2 →
        ∀ {Fbar : ℝ × H[τ, m] → (Fin m → ℝ)}, AssWeaklyNonlinear K A Fbar →
          ODE.IsContDiffBoundedSnd 1 univ Fbar →
          rowNorm * ((κ / 2 + C₂ * Real.exp (-β)) *
            Real.exp (|ODE.smallDelayCharRoot K τ| * τ + K * (T - β * τ))) < δ_star →
          (∀ y₁ ∈ K₁, ‖mapG τ Fbar (β * τ) y₁ - y₁‖ ≤ κ / 2 ∧
            ‖mapG τ Fbar (β * τ) y₁ -
              mapGbar τ Fbar (β * τ) (ODE.attractingInit τ Fbar 0 (ODE.constHistory τ y₁))‖ <
                C₂ * Real.exp (-β) ∧
            ‖mapH τ Fbar T y₁ -
              mapHbar τ Fbar T (ODE.attractingInit τ Fbar 0 (ODE.constHistory τ y₁))‖ <
                C₂ * Real.exp (-T / τ)) →
          |affineReadoutCoord Wtilde btilde i (mapH τ Fbar T p₁) - ψp| < ε →
          (∀ y₁ ∈ frontier K₁,
            |affineReadoutCoord Wtilde btilde i (mapH τ Fbar T y₁) - (ψp + r₀ ^ 2)| < ε) →
          False := by
  intro rowNorm
  let C₂' := rowNorm * C₂
  rcases hW_row with ⟨j₀, hj₀⟩
  have hrow_pos : 0 < rowNorm :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
  have hC₂'_pos : 0 < C₂' := mul_pos hrow_pos hC₂
  obtain ⟨τ₃, hτ₃, δ_star, hδ_star, hδ_eq, _, _⟩ :=
    exists_tau3_targetBand_separation hε hr₀ hT hC₂'_pos ψp id Wtilde btilde i ⟨j₀, hj₀⟩
  refine ⟨τ₃, hτ₃, δ_star, hδ_star, hδ_eq,
    fun {κ K A β τ} hκ hp₁_ball hτ hτ_le hsmall hβτ hC₂_β {Fbar} hF_wn hF_cd hlip_lt
      hGH hp_err hbd_err ↦ ?_⟩
  let Ibar := mapIbar τ Fbar (β * τ) T
  have hp₁_K₁ : p₁ ∈ K₁ := hp₁_ball (Metric.mem_ball_self hκ)
  have hreadout_lip : ∀ u v : Fin m → ℝ,
      |affineReadoutCoord Wtilde btilde i u - affineReadoutCoord Wtilde btilde i v| ≤
        rowNorm * ‖u - v‖ := fun u v ↦ by
    have hdiff : affineReadoutCoord Wtilde btilde i u - affineReadoutCoord Wtilde btilde i v =
        ∑ j : Fin m, Wtilde i j * (u j - v j) := by
      rw [affineReadoutCoord_apply, affineReadoutCoord_apply]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
    rw [hdiff, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) j) (abs_nonneg _))
  have htail_τ : C₂' * Real.exp (-T / τ) = delayTailError C₂' T τ := by
    rw [delayTailError_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hτ.not_ge h)]
  have htail_le : delayTailError C₂' T τ ≤ delayTailError C₂' T τ₃ :=
    delayTailError_mono hC₂'_pos hT hτ.le hτ_le
  have hcomp_Ibar := mapHbar_eq_comp hτ hF_wn hsmall (β * τ) T
  let p₁_bar := ODE.attractingInit τ Fbar 0 (ODE.constHistory τ p₁)
  let y₂_p := mapGbar τ Fbar (β * τ) p₁_bar
  obtain ⟨hp_G, hp_GG, hp_HH⟩ := hGH p₁ hp₁_K₁
  have hy₂_p_K₁ : y₂_p ∈ K₁ := by
    apply hp₁_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖y₂_p - p₁‖ ≤ ‖mapG τ Fbar (β * τ) p₁ - y₂_p‖ +
        ‖mapG τ Fbar (β * τ) p₁ - p₁‖ := by
      rw [norm_sub_rev _ y₂_p]
      simpa [sub_add_sub_cancel] using
        norm_add_le (y₂_p - mapG τ Fbar (β * τ) p₁) (mapG τ Fbar (β * τ) p₁ - p₁)
    linarith
  have hy₂_p_lt : y₂_p ∈ separatingHalfSpaceLt Ibar Wtilde btilde i
      (ψp + ε + delayTailError C₂' T τ₃) := by
    rw [mem_separatingHalfSpaceLt]
    have hIH : Ibar y₂_p = mapHbar τ Fbar T p₁_bar := (congrFun hcomp_Ibar p₁_bar).symm
    rw [hIH]
    have h1 := hreadout_lip (mapHbar τ Fbar T p₁_bar) (mapH τ Fbar T p₁)
    rw [norm_sub_rev] at h1
    have h2 : rowNorm * ‖mapH τ Fbar T p₁ - mapHbar τ Fbar T p₁_bar‖ <
        delayTailError C₂' T τ := by
      rw [← htail_τ]
      simpa [C₂', mul_assoc] using mul_lt_mul_of_pos_left hp_HH hrow_pos
    linarith [(abs_lt.mp hp_err).2, (abs_le.mp h1).2]
  obtain ⟨hI_cd, hI_inv_cd, hI_left, hI_right, _, _⟩ :=
    lem_diffeomorphisms hτ hF_wn hsmall hF_cd (β * τ) T
  obtain ⟨y₁_star, hy₁_fr, hy₁_le⟩ := exists_frontier_mem_separatingHalfSpaceLe hK₁
    hI_cd.continuous hI_inv_cd.continuous hI_left hI_right Wtilde btilde i ⟨j₀, hj₀⟩
    ⟨y₂_p, hy₂_p_K₁, hy₂_p_lt⟩
  have hy₁_K₁ : y₁_star ∈ K₁ := (hK₁.isClosed.frontier_eq ▸ hy₁_fr).1
  let y₁_star_bar := ODE.attractingInit τ Fbar 0 (ODE.constHistory τ y₁_star)
  let y₂_star := mapGbar τ Fbar (β * τ) y₁_star_bar
  obtain ⟨hs_G, hs_GG, hs_HH⟩ := hGH y₁_star hy₁_K₁
  have hy₂_star_ge : y₂_star ∈ separatingHalfSpaceGe Ibar Wtilde btilde i
      (ψp + r₀ ^ 2 - ε - delayTailError C₂' T τ₃) := by
    rw [mem_separatingHalfSpaceGe]
    have hIH : Ibar y₂_star = mapHbar τ Fbar T y₁_star_bar :=
      (congrFun hcomp_Ibar y₁_star_bar).symm
    rw [hIH]
    have h1 := hreadout_lip (mapH τ Fbar T y₁_star) (mapHbar τ Fbar T y₁_star_bar)
    have h2 : rowNorm * ‖mapH τ Fbar T y₁_star - mapHbar τ Fbar T y₁_star_bar‖ <
        delayTailError C₂' T τ := by
      rw [← htail_τ]
      simpa [C₂', mul_assoc] using mul_lt_mul_of_pos_left hs_HH hrow_pos
    linarith [(abs_lt.mp (hbd_err y₁_star hy₁_fr)).1, (abs_le.mp h1).2]
  have hsep_lo : δ_star ≤ |affineReadoutCoord Wtilde btilde i (Ibar y₁_star) -
      affineReadoutCoord Wtilde btilde i (Ibar y₂_star)| := by
    have h1 := mem_separatingHalfSpaceLe.mp hy₁_le
    have h2 := mem_separatingHalfSpaceGe.mp hy₂_star_ge
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hdist_y : ‖y₁_star - y₂_star‖ ≤ κ / 2 + C₂ * Real.exp (-β) := by
    have htri : ‖y₁_star - y₂_star‖ ≤ ‖mapG τ Fbar (β * τ) y₁_star - y₁_star‖ +
        ‖mapG τ Fbar (β * τ) y₁_star - y₂_star‖ := by
      rw [norm_sub_rev _ y₁_star]
      simpa [sub_add_sub_cancel] using norm_add_le
        (y₁_star - mapG τ Fbar (β * τ) y₁_star) (mapG τ Fbar (β * τ) y₁_star - y₂_star)
    linarith
  have hIbar_dist : ‖Ibar y₁_star - Ibar y₂_star‖ ≤
      (κ / 2 + C₂ * Real.exp (-β)) *
        Real.exp (|ODE.smallDelayCharRoot K τ| * τ + K * (T - β * τ)) :=
    (ODE.norm_specialSol_sub_le_of_ge hτ hF_wn hsmall hβτ y₁_star y₂_star).trans
      (mul_le_mul_of_nonneg_right hdist_y (Real.exp_pos _).le)
  have hsep_hi : |affineReadoutCoord Wtilde btilde i (Ibar y₁_star) -
      affineReadoutCoord Wtilde btilde i (Ibar y₂_star)| < δ_star :=
    (hreadout_lip _ _).trans_lt ((mul_le_mul_of_nonneg_left hIbar_dist hrow_pos.le).trans_lt
      hlip_lt)
  linarith

/-- **Counterexample when $q > n$ (`paper.tex:1617-1630` vs. `def:NDDE`)**: at
$(n, q, m) = (1, 2, 2)$ ($m = 2 \le \max\{1, 2\}$, so non-augmented under Definition 2.5),
$\Psi(x) = (\sin(x_0)^2, 0) \in C^\infty(\mathbb{R}, \mathbb{R}^2)$ has a nondegenerate local
minimum in $\Psi_0$ at $p = 0$ with positive radius of definition $r_0 > 0$, yet for every
$T > 0$ and every $\tau \in [0, T]$ (including $\tau = 0$), a smooth globally $(1 / T)$-Lipschitz
non-augmented neural DDE embeds $\Psi$ with zero error on all of $\mathbb{R}$. -/
theorem ex_no_approximation_q_gt_n_counterexample {T : ℝ} (hT : 0 < T) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    let Ψ : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![Real.sin (x 0) ^ 2, 0]
    ContDiff ℝ ⊤ Ψ ∧
      (∃ r₀ > 0, HasNondegenLocalMinWithRadius univ (fun x ↦ Ψ x 0) 0 r₀) ∧
      ∃ D : NDDEData 1 2 2 τ T univ,
        2 ≤ max 1 2 ∧ D.Ω_t = univ ∧ D.Ω_y = univ ∧ D.IsValid ⊤ ∧
        (∃ A ≥ 0, AssWeaklyNonlinear (1 / T) A D.F) ∧
        EqOn D.eval Ψ univ ∧ Ψ ∈ NDDENonAug ⊤ 1 2 τ T univ := by
  intro Ψ
  have hΨ_cd : ContDiff ℝ ⊤ Ψ := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · simpa [Ψ] using (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)).pow 2
    · simpa [Ψ] using (contDiff_const : ContDiff ℝ ⊤ fun _ : Fin 1 → ℝ ↦ (0 : ℝ))
  let ψ : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.sin (x 0) ^ 2
  have hψ_cd : ContDiff ℝ ⊤ ψ :=
    (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)).pow 2
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  have hψ_eq : ψ = fun x ↦ (1 - Real.cos (2 * proj0 x)) / 2 := by
    ext x
    change Real.sin (x 0) ^ 2 = (1 - Real.cos (2 * x 0)) / 2
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  have hd1 : ∀ x : Fin 1 → ℝ, HasFDerivAt ψ (Real.sin (2 * x 0) • proj0) x := fun x ↦ by
    rw [hψ_eq]
    have hmul : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul 2
    have hcos : HasDerivAt (fun r : ℝ ↦ (1 - Real.cos (2 * r)) / 2)
        (Real.sin (2 * x 0)) (x 0) := by
      refine (((hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (2 * x 0) |>.comp (x 0)
        hmul)).div_const 2).congr_deriv ?_
      ring
    exact hcos.comp_hasFDerivAt x proj0.hasFDerivAt
  have hd1_eq : fderiv ℝ ψ = fun x ↦ Real.sin (2 * x 0) • proj0 :=
    funext fun x ↦ (hd1 x).fderiv
  have hd2_0 : HasFDerivAt (fderiv ℝ ψ) ((2 : ℝ) • proj0.smulRight proj0) 0 := by
    rw [hd1_eq]
    have hm : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * r)) 2 0 :=
      ((Real.hasDerivAt_sin (2 * (0 : ℝ))).comp (0 : ℝ) hm).congr_deriv (by simp)
    have hcomp : HasFDerivAt ((fun r : ℝ ↦ Real.sin (2 * r)) ∘ proj0) ((2 : ℝ) • proj0) 0 :=
      hsin.comp_hasFDerivAt (0 : Fin 1 → ℝ) proj0.hasFDerivAt
    let S : ℝ →L[ℝ] ((Fin 1 → ℝ) →L[ℝ] ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight proj0
    have hd2_raw : HasFDerivAt (S ∘ ((fun r : ℝ ↦ Real.sin (2 * r)) ∘ proj0))
        (S.comp ((2 : ℝ) • proj0)) 0 := S.hasFDerivAt.comp 0 hcomp
    refine (hd2_raw.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [S, proj0])).congr_fderiv ?_
    ext u v
    simp [S, smul_eq_mul]
  have hnd : TauCeti.IsNondegenerateCriticalPoint ψ 0 := by
    rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
    refine ⟨(hψ_cd.of_le (by simp)).contDiffAt, ?_, ?_⟩
    · rw [(hd1 0).fderiv]; simp
    · intro v hv
      have hvv := hv v
      change fderiv ℝ (fderiv ℝ ψ) 0 v v = 0 at hvv
      rw [hd2_0.fderiv] at hvv
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, proj0,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at hvv
      have hv0 : v 0 = 0 := by nlinarith
      ext j; fin_cases j; exact hv0
  have hpos_hess : (TauCeti.hessianQuadraticForm ψ 0).PosDef := by
    rw [TauCeti.hessianQuadraticForm_def, LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    intro v hv
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext j; fin_cases j; exact h0)
    change 0 < fderiv ℝ (fderiv ℝ ψ) 0 v v
    rw [hd2_0.fderiv]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, proj0,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact mul_pos zero_lt_two (mul_self_pos.mpr hv0)
  have hidx0 : TauCeti.morseIndex ψ 0 = 0 := TauCeti.morseIndex_eq_zero_of_posDef hpos_hess
  obtain ⟨r₀, hr₀, μ, hchart⟩ := exists_morseChartAt_of_isNondegenerateCriticalPoint
    (k := 1) le_rfl isOpen_univ (hψ_cd.contDiffOn.of_le le_top) (mem_univ 0) hnd
  have hmin : HasNondegenLocalMinWithRadius univ (fun x ↦ Ψ x 0) 0 r₀ := by
    rw [hidx0] at hchart
    exact ⟨μ, by simpa [Ψ, ψ] using hchart⟩
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ ψ x
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_pi.mpr fun _ ↦ hψ_cd.of_le (by simp)
  have hg_lip : IsLipschitzOnWith 1 univ g := by
    refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
    have hd_bd : ∀ z ∈ (univ : Set (Fin 1 → ℝ)), ‖fderiv ℝ ψ z‖ ≤ 1 := fun z _ ↦ by
      rw [hd1_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simp only [smul_apply, proj0, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Real.norm_eq_abs, abs_mul, one_mul]
      calc |Real.sin (2 * z 0)| * |v 0|
          ≤ 1 * ‖v‖ := mul_le_mul (Real.abs_sin_le_one _) (norm_le_pi_norm v 0)
            (abs_nonneg _) zero_le_one
        _ = ‖v‖ := one_mul _
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hd1 z).differentiableAt) hd_bd trivial trivial (x := y) (y := x)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    simpa [g, one_mul] using hmvt
  have hg_cb : g ∈ CkbOnSpace ⊤ 1 1 univ := by
    refine ⟨hg_cd.contDiffOn, fun j _ _ ↦ ?_⟩
    let K_per : Set (Fin 1 → ℝ) := Set.pi univ fun _ : Fin 1 ↦ Icc 0 Real.pi
    have hK_c : IsCompact K_per := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_ne : K_per.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, Real.pi_pos.le⟩⟩
    have hnorm_c : Continuous fun z : Fin 1 → ℝ ↦ ‖iteratedFDeriv ℝ j g z‖ :=
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨z_m, _, hmax⟩ := hK_c.exists_isMaxOn hK_ne hnorm_c.continuousOn
    refine ⟨‖iteratedFDeriv ℝ j g z_m‖, norm_nonneg _, fun x _ ↦ ?_⟩
    rw [iteratedFDerivWithin_univ]
    let m : ℤ := -⌊x 0 / Real.pi⌋
    let sh : Fin 1 → ℝ := fun _ ↦ (m : ℝ) * Real.pi
    have hper : (fun y : Fin 1 → ℝ ↦ g (y + sh)) = g := by
      ext y _
      dsimp only [g, sh]
      rw [hψ_eq]
      simp only [proj0, ContinuousLinearMap.proj_apply, Pi.add_apply]
      have harg : 2 * (y 0 + (m : ℝ) * Real.pi) = 2 * y 0 + (m : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hx_sh : x + sh ∈ K_per := by
      intro i _
      fin_cases i
      have hfl1 := Int.floor_le (x 0 / Real.pi)
      have hfl2 := Int.lt_floor_add_one (x 0 / Real.pi)
      have h1 := (le_div_iff₀ Real.pi_pos).mp hfl1
      have h2 := (div_lt_iff₀ Real.pi_pos).mp hfl2
      dsimp [sh, m]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hit_eq : iteratedFDeriv ℝ j g x = iteratedFDeriv ℝ j g (x + sh) := by
      calc iteratedFDeriv ℝ j g x
          = iteratedFDeriv ℝ j (fun y ↦ g (y + sh)) x := by rw [hper]
        _ = iteratedFDeriv ℝ j g (x + sh) := iteratedFDeriv_comp_add_right j sh x
    rw [hit_eq]
    exact hmax hx_sh
  let pt0 : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  let ev0 : H[τ, 2] →L[ℝ] (Fin 2 → ℝ) := ContinuousMap.evalCLM (R := ℝ) pt0
  let L_in0 : H[τ, 2] →L[ℝ] (Fin 1 → ℝ) := (matrixCLM (rectId 1 2)).comp ev0
  let L_aug : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) := matrixCLM (augEmbedMatrix 1 2 1 (1 / T))
  let F_ex : ℝ × H[τ, 2] → (Fin 2 → ℝ) := fun p ↦ L_aug (g (L_in0 p.2))
  have hF_wn : AssWeaklyNonlinear (1 / T) 0 F_ex := by
    rw [assWeaklyNonlinear_iff, ODE.isBoundedWeaklyNonlinearWith_iff]
    refine ⟨by positivity, le_rfl,
      L_aug.continuous.comp (hg_cd.continuous.comp (L_in0.continuous.comp continuous_snd)),
      fun _ ↦ ?_, fun _ u v ↦ ?_⟩
    · have hg0 : g 0 = 0 := by ext _; simp [g, ψ]
      have h0 : L_in0 0 = 0 := map_zero L_in0
      simp [F_ex, h0, hg0]
    · have hin_norm : matrixSupNorm (rectId 1 2) = 1 := by
        simpa using matrixSupNorm_smul_rectId (r := 1) (s := 2) zero_lt_one zero_lt_two zero_le_one
      have haug_le := matrixSupNorm_augEmbed_le (n := 1) (m := 2) (q := 1)
        (by positivity : 0 ≤ 1 / T)
      have hev_le : ‖ev0 u - ev0 v‖ ≤ ‖u - v‖ := (u - v).norm_coe_le_norm pt0
      have hin_le : ‖L_in0 u - L_in0 v‖ ≤ ‖u - v‖ := by
        have h1 : L_in0 u - L_in0 v = (rectId 1 2).mulVec (ev0 u - ev0 v) := by
          simp [L_in0, Matrix.mulVec_sub]
        rw [h1]
        exact (norm_mulVec_le_matrixSupNorm _ _).trans (by rw [hin_norm, one_mul]; exact hev_le)
      have hg_uv : ‖g (L_in0 u) - g (L_in0 v)‖ ≤ ‖u - v‖ := by
        have h1 := hg_lip.2 (L_in0 u) trivial (L_in0 v) trivial
        rw [one_mul] at h1
        exact h1.trans hin_le
      have hsub_eq : F_ex (0, u) - F_ex (0, v) =
          (augEmbedMatrix 1 2 1 (1 / T)).mulVec (g (L_in0 u) - g (L_in0 v)) := by
        simp [F_ex, L_aug, Matrix.mulVec_sub]
      change ‖F_ex (0, u) - F_ex (0, v)‖ ≤ (1 / T) * ‖u - v‖
      rw [hsub_eq]
      exact (norm_mulVec_le_matrixSupNorm _ _).trans
        (mul_le_mul haug_le hg_uv (norm_nonneg _) (by positivity))
  obtain ⟨hG_cd, hG_bd⟩ := contDiffOn_and_bound_clm_comp isOpen_univ L_in0 L_aug 0 hg_cb
  have hF_cd : ODE.IsContDiffBoundedSnd ⊤ univ F_ex := by
    have h1 := isContDiffBoundedSnd_smul_autonomous (φ := fun _ : ℝ ↦ (1 : ℝ)) isOpen_univ
      continuous_const zero_le_one (fun _ ↦ by norm_num) hG_cd hG_bd
    simpa [F_ex, univ_prod_univ, one_smul, sub_zero] using h1
  let W_ex : Matrix (Fin 2) (Fin 1) ℝ := rectId 2 1
  let Wtilde_ex : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let D : NDDEData 1 2 2 τ T univ := {
    Ω_t := univ
    Ω_y := univ
    F := F_ex
    W := W_ex
    Wtilde := Wtilde_ex
    b := 0
    btilde := 0
    sol := fun y₀ ↦ ODE.nonautRetardedSol τ F_ex 0 (ODE.constHistory τ y₀)
  }
  have hass : D.AssVectorField :=
    ⟨isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun y₀ _ ↦
      ⟨ODE.isNonautRetardedSolOn_nonautRetardedSol hτ hT.le (hF_wn.isWeaklyNonlinear_Ici 0) _,
       fun _ _ ↦ trivial⟩⟩
  have hF_cd_prod : ODE.IsContDiffBoundedSnd ⊤ (D.Ω_t ×ˢ D.Ω_y) D.F := by
    simpa [D, univ_prod_univ] using hF_cd
  obtain ⟨huniq, hsmooth⟩ := lem_ndde_regularity D hτ hT.le isOpen_univ (by simp) hass hF_cd_prod
  have hval : D.IsValid ⊤ := ⟨hτ, hτT, hass, huniq, hsmooth.continuousOn, fun _ ↦ hF_cd_prod⟩
  have heval : EqOn D.eval Ψ univ := by
    intro x _
    let y₀ : Fin 2 → ℝ := D.inputLayer x
    have hy₀_eq : y₀ = ![x 0, 0] := by
      ext j; fin_cases j <;> simp [y₀, NDDEData.inputLayer_apply, D, W_ex, rectId_apply,
        affineMap_apply, Matrix.mulVec, dotProduct]
    let z : ℝ → (Fin 2 → ℝ) := fun t ↦ y₀ + max t 0 • L_aug (g x)
    have hz_c : Continuous z := by dsimp [z]; fun_prop
    have hz_proj : ∀ s : ℝ, L_in0 (ODE.historySlice τ z s) = x := fun s ↦ by
      have hsl : ev0 (ODE.historySlice τ z s) = z s := by
        change ODE.historySlice τ z s pt0 = z s
        rw [ODE.historySlice_apply_of_continuous hz_c]; simp [pt0]
      change (matrixCLM (rectId 1 2)) (ev0 (ODE.historySlice τ z s)) = x
      rw [hsl]
      ext r; fin_cases r
      simp [z, L_aug, augEmbedMatrix_apply, rectId_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, congrFun hy₀_eq 0]
    have hFc_z : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice τ z s)) (Icc 0 T) :=
      (hF_wn.continuous.comp (continuous_id.prodMk (ODE.continuous_historySlice hz_c))).continuousOn
    have hz_sol : ODE.IsNonautRetardedSolOn τ D.F 0 T (ODE.constHistory τ y₀) z := by
      rw [ODE.isNonautRetardedSolOn_iff_integral hτ hT.le hz_c.continuousOn hFc_z]
      refine ⟨fun s ↦ by dsimp [z]; rw [zero_add, max_eq_right s.2.2, zero_smul, add_zero],
        fun t ht ↦ ?_⟩
      have hcongr : ∫ s in (0 : ℝ)..t, D.F (s, ODE.historySlice τ z s) =
          ∫ _ in (0 : ℝ)..t, L_aug (g x) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          change L_aug (g (L_in0 (ODE.historySlice τ z s))) = L_aug (g x)
          rw [hz_proj s]
      have hc0 : ODE.constHistory τ y₀ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = y₀ := rfl
      rw [hc0, hcongr, intervalIntegral.integral_const, sub_zero]
      dsimp [z]; rw [max_eq_left ht.1]
    have hsol_T := huniq y₀ ⟨x, trivial, rfl⟩ z hz_sol (fun _ _ ↦ trivial) ⟨by linarith, le_rfl⟩
    change D.outputLayer (D.sol y₀ T) = Ψ x
    rw [← hsol_T]
    ext i; fin_cases i
    · simp only [NDDEData.outputLayer_apply, D, Wtilde_ex, affineMap_apply, add_zero, z,
        max_eq_left hT.le, hy₀_eq, L_aug, matrixCLM_apply, g, ψ, Ψ]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        augEmbedMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
      field_simp [hT.ne']
    · simp only [NDDEData.outputLayer_apply, D, Wtilde_ex, affineMap_apply, add_zero, Ψ]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hΨ_cd, ⟨r₀, hr₀, hmin⟩, D, by decide, rfl, rfl, hval, ⟨0, le_rfl, hF_wn⟩, heval,
    ⟨2, by decide, by decide, D, hval, heval.symm⟩⟩
where
  matrixSupNorm_augEmbed_le {n m q : ℕ} {c : ℝ} (hc : 0 ≤ c) :
      matrixSupNorm (augEmbedMatrix n m q c) ≤ c := by
    refine (matrixSupNorm_le_iff _ hc).mpr fun j ↦ ?_
    by_cases hj : n ≤ (j : ℕ) ∧ (j : ℕ) < n + q
    · let i₀ : Fin q := ⟨(j : ℕ) - n, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · have heq : (j : ℕ) = n + (i₀ : ℕ) := by dsimp [i₀]; omega
        simp [augEmbedMatrix_apply, heq, abs_of_nonneg hc]
      · intro i _ hi
        have hne : (j : ℕ) ≠ n + (i : ℕ) := by intro h; apply hi; ext; dsimp [i₀]; omega
        rw [augEmbedMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
          abs_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
    · have h0 : (∑ i : Fin q, |augEmbedMatrix n m q c j i|) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne : (j : ℕ) ≠ n + (i : ℕ) := by omega
          rw [augEmbedMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
            abs_zero]
      rw [h0]; exact hc

end BandContradictionAndCounterexample

/-! ### 2. Small-Delay Variational Injectivity and Explicit Threshold $\tau_0(K)$ -/

section VariationalInjectivity

/-- Explicit continuous small-delay threshold $\tau_0(K) = \min(\max(T, 0), 1 / (4 K e)) \in
C^0((0, \infty), [0, T])$ satisfying $K \tau_0(K) e \le 1 / 4 < 1$. -/
@[expose] noncomputable def noApproxDelayBound (T K : ℝ) : ℝ :=
  min (max T 0) (1 / (4 * K * Real.exp 1))

theorem noApproxDelayBound_props {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (noApproxDelayBound T) (Ioi 0) ∧
      MapsTo (noApproxDelayBound T) (Ioi 0) (Icc 0 T) ∧
      (0 < T → ∀ K > 0, 0 < noApproxDelayBound T K) ∧
      ∀ K > 0, K * noApproxDelayBound T K * Real.exp 1 ≤ 1 / 4 ∧
        K * noApproxDelayBound T K * Real.exp 1 < 1 := by
  have hcont : ContinuousOn (noApproxDelayBound T) (Ioi 0) :=
    continuousOn_const.inf (continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
      fun K (hK : 0 < K) ↦ by positivity)
  have hmaps : MapsTo (noApproxDelayBound T) (Ioi 0) (Icc 0 T) := fun K (hK : 0 < K) ↦
    ⟨le_min (le_max_right T 0) (by positivity),
      (min_le_left _ _).trans_eq (max_eq_left hT)⟩
  have hpos : 0 < T → ∀ K > 0, 0 < noApproxDelayBound T K := fun hTp K hK ↦
    lt_min (lt_of_lt_of_le hTp (le_max_left T 0)) (by positivity)
  refine ⟨hcont, hmaps, hpos, fun K hK ↦ ?_⟩
  have hle : noApproxDelayBound T K ≤ 1 / (4 * K * Real.exp 1) := min_le_right _ _
  have h14 : K * noApproxDelayBound T K * Real.exp 1 ≤ 1 / 4 := calc
    K * noApproxDelayBound T K * Real.exp 1
      ≤ K * (1 / (4 * K * Real.exp 1)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK.le) (Real.exp_pos 1).le
    _ = 1 / 4 := by field_simp [hK.ne', (Real.exp_pos 1).ne']
  exact ⟨h14, by linarith⟩

/-- **Global differentiability and injectivity of $DH(y_1)$ for $\tau \in [0, \tau_0(K)]$**:
under Assumption 4.2 (`AssWeaklyNonlinear K A Fbar`) and $Fbar \in C^{0,1}_b(\mathbb{R} \times
\mathcal{C}, \mathbb{R}^m)$, the solution map $H(y_1) = y(0, c_{y_1})(T)$ is differentiable at every
$y_1 \in \mathbb{R}^m$ with injective Fréchet derivative whenever $0 \le \tau \le
\textup{noApproxDelayBound}(T, K)$. -/
theorem fderiv_mapH_injective_of_le_noApproxDelayBound {m : ℕ} {T K A τ : ℝ}
    (hT : 0 ≤ T) (hK : 0 < K) (hτ : 0 ≤ τ) (hτ_le : τ ≤ noApproxDelayBound T K)
    {Fbar : ℝ × H[τ, m] → (Fin m → ℝ)} (hF_wn : AssWeaklyNonlinear K A Fbar)
    (hF_cd : ODE.IsContDiffBoundedSnd 1 univ Fbar) (y₁ : Fin m → ℝ) :
    DifferentiableAt ℝ (mapH τ Fbar T) y₁ ∧
      Function.Injective (fderiv ℝ (mapH τ Fbar T) y₁) := by
  let u₀ := ODE.constHistory τ y₁
  let sol : H[τ, m] → ℝ → (Fin m → ℝ) := fun u ↦ ODE.nonautRetardedSol τ Fbar 0 u
  have hsol_all : ∀ u ∈ (univ : Set H[τ, m]),
      ODE.IsNonautRetardedSolOn τ Fbar 0 T u (sol u) ∧
        ∀ t ∈ Icc 0 T, (t, ODE.historySlice τ (sol u) t) ∈ (univ : Set (ℝ × H[τ, m])) :=
    fun u _ ↦ ⟨ODE.isNonautRetardedSolOn_nonautRetardedSol hτ hT
      (hF_wn.isWeaklyNonlinear_Ici 0) u, fun _ _ ↦ trivial⟩
  obtain ⟨_, _, hpt0, _⟩ := ODE.exists_variational_isNonautRetardedSolOn hτ hT isOpen_univ
    le_rfl hF_cd isOpen_univ (mem_univ u₀) hsol_all 0
  have hT_mem : T ∈ Icc (0 - τ) T := ⟨by linarith, le_rfl⟩
  have hdiff_u : DifferentiableAt ℝ (fun u ↦ sol u T) u₀ := (hpt0 T hT_mem).1
  have hmapH_hd : HasFDerivAt (mapH τ Fbar T)
      ((fderiv ℝ (fun u ↦ sol u T) u₀).comp (ODE.constHistoryCLM (E := Fin m → ℝ) τ)) y₁ :=
    HasFDerivAt.comp (g := fun u ↦ sol u T) y₁ hdiff_u.hasFDerivAt
      (ODE.constHistoryCLM (E := Fin m → ℝ) τ).hasFDerivAt
  refine ⟨hmapH_hd.differentiableAt, ?_⟩
  intro v₁ v₂ hv_eq
  let v : Fin m → ℝ := v₁ - v₂
  suffices hv_eq0 : v = 0 from sub_eq_zero.mp hv_eq0
  have hv_zero : fderiv ℝ (mapH τ Fbar T) y₁ v = 0 := by
    dsimp only [v]
    rw [map_sub, hv_eq, sub_self]
  rw [hmapH_hd.fderiv] at hv_zero
  simp only [ContinuousLinearMap.comp_apply, ODE.constHistoryCLM_apply] at hv_zero
  obtain ⟨z, hz_cont, hz_pt, hz_sol⟩ := ODE.exists_variational_isNonautRetardedSolOn hτ hT
    isOpen_univ le_rfl hF_cd isOpen_univ (mem_univ u₀) hsol_all (ODE.constHistory τ v)
  have hzT : z T = 0 := (hz_pt T hT_mem).2.trans hv_zero
  have hz0 : z 0 = v := by
    simpa using hz_sol.init_apply ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact hz0.symm.trans hzT
  · let F_lin : ℝ × H[τ, m] → (Fin m → ℝ) := fun p ↦
      fderiv ℝ (fun w ↦ Fbar ((projIcc 0 T hT p.1).1, w))
        (ODE.historySlice τ (sol u₀) (projIcc 0 T hT p.1).1) p.2
    have hdf_c : Continuous fun p : ℝ × H[τ, m] ↦ fderiv ℝ (fun w ↦ Fbar (p.1, w)) p.2 :=
      continuousOn_univ.mp (hF_cd.continuousOn_fderiv_snd (fun _ _ ↦ isOpen_univ) le_rfl)
    have hsol_c : Continuous (sol u₀) :=
      ODE.continuous_nonautRetardedSol hτ (hF_wn.isWeaklyNonlinear_Ici 0) u₀
    have hproj_c : Continuous fun t : ℝ ↦ (projIcc 0 T hT t).1 :=
      continuous_subtype_val.comp (continuous_projIcc (h := hT))
    have hA_c : Continuous fun t : ℝ ↦
        fderiv ℝ (fun w ↦ Fbar ((projIcc 0 T hT t).1, w))
          (ODE.historySlice τ (sol u₀) (projIcc 0 T hT t).1) :=
      hdf_c.comp (hproj_c.prodMk ((ODE.continuous_historySlice hsol_c).comp hproj_c))
    have hF_lin_c : Continuous F_lin :=
      isBoundedBilinearMap_apply.continuous.comp
        ((hA_c.comp continuous_fst).prodMk continuous_snd)
    have hF_lin_wn : ODE.IsBoundedWeaklyNonlinearWith K 0 F_lin := by
      rw [ODE.isBoundedWeaklyNonlinearWith_iff]
      refine ⟨hK, le_rfl, hF_lin_c, fun _ ↦ by simp [F_lin], fun s u₁ u₂ ↦ ?_⟩
      dsimp only [F_lin]; rw [← map_sub]
      have hnorm_le : ‖fderiv ℝ (fun w ↦ Fbar ((projIcc 0 T hT s).1, w))
          (ODE.historySlice τ (sol u₀) (projIcc 0 T hT s).1)‖ ≤ K :=
        norm_fderiv_le_of_lipschitz ℝ (C := ⟨K, hK.le⟩)
          (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
            rw [dist_eq_norm, dist_eq_norm]
            exact hF_wn.lip _ w₁ w₂)
      exact ((fderiv ℝ _ _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
    rcases eq_or_lt_of_le hτ with hτ0 | hτ_pos
    · subst hτ0
      let g : ℝ → (Fin m → ℝ) := fun r ↦ z (T - r)
      let G_rev : ℝ × H[(0 : ℝ), m] → (Fin m → ℝ) := fun p ↦ -F_lin (T - p.1, p.2)
      have hg_c : Continuous g := hz_cont.comp (continuous_const.sub continuous_id)
      have hg_slice : ∀ r : ℝ, ODE.historySlice 0 g r = ODE.historySlice 0 z (T - r) := fun r ↦ by
        ext θ
        have hθ0 : θ.1 = 0 := le_antisymm θ.2.2 (by simpa using θ.2.1)
        rw [ODE.historySlice_apply_of_continuous hg_c,
          ODE.historySlice_apply_of_continuous hz_cont, hθ0, add_zero, add_zero]
      have hg_sol : ODE.IsNonautRetardedSolOn 0 G_rev 0 T (ODE.constHistory 0 (z T)) g := by
        refine ⟨le_rfl, hT, hg_c.continuousOn, fun θ ↦ ?_, fun r hr ↦ ?_⟩
        · have hθ0 : θ.1 = 0 := le_antisymm θ.2.2 (by simpa using θ.2.1)
          simp [g, hθ0]
        · have hTr : T - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
          have hmaps : MapsTo (fun ξ : ℝ ↦ T - ξ) (Icc 0 T) (Icc 0 T) :=
            fun ξ hξ ↦ ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
          have hd_in : HasDerivWithinAt (fun ξ : ℝ ↦ T - ξ) (-1) (Icc 0 T) r :=
            (((hasDerivAt_const r T).sub (hasDerivAt_id' r)).congr_deriv
              (zero_sub 1)).hasDerivWithinAt
          have hd_out := hz_sol.hasDerivWithinAt hTr
          have hd_comp := hd_out.scomp r hd_in hmaps
          refine hd_comp.congr_deriv ?_
          simp [G_rev, F_lin, hg_slice r]
      let z0 : ℝ → (Fin m → ℝ) := fun _ ↦ 0
      have hz0_sl : ∀ r : ℝ, ODE.historySlice 0 z0 r = 0 := fun r ↦ by
        ext θ; simp [z0, ODE.historySlice_apply_of_continuous continuous_const]
      have hz0_sol : ODE.IsNonautRetardedSolOn 0 G_rev 0 T 0 z0 :=
        ⟨le_rfl, hT, continuousOn_const, fun _ ↦ rfl, fun s _ ↦ by
          simpa [G_rev, F_lin, hz0_sl s, z0] using
            hasDerivWithinAt_const s (Icc 0 T) (0 : Fin m → ℝ)⟩
      have hG_rev_c : Continuous G_rev :=
        (hF_lin_c.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).neg
      have hbd := ODE.norm_sub_le_of_perturbed_isNonautRetardedSolOn hg_sol hz0_sol
        (hG_rev_c.comp_continuousOn (continuousOn_id.prodMk
          (ODE.continuousOn_historySlice hg_c.continuousOn)))
        (hG_rev_c.comp_continuousOn (continuousOn_id.prodMk
          (ODE.continuousOn_historySlice continuousOn_const)))
        hK.le le_rfl
        (fun s _ ↦ by
          dsimp only [G_rev]
          rw [show -F_lin (T - s, ODE.historySlice 0 g s) -
              -F_lin (T - s, ODE.historySlice 0 z0 s) =
              -(F_lin (T - s, ODE.historySlice 0 g s) -
                F_lin (T - s, ODE.historySlice 0 z0 s)) by abel, norm_neg]
          exact hF_lin_wn.lip (T - s) _ _)
        (fun _ _ ↦ by simp [G_rev, sub_self]) ⟨hT, le_rfl⟩
      have hcT_zero : ODE.constHistory 0 (z T) = 0 := by ext _; simp [hzT]
      have hgT : g T = v := by simp [g, hz0]
      rw [hgT, hcT_zero] at hbd
      simpa [z0] using hbd
    · obtain ⟨_, _, _, hK_props⟩ := noApproxDelayBound_props hT
      obtain ⟨hτ0_14, _⟩ := hK_props K hK
      have hq_14 : K * τ * Real.exp 1 ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hK.le)
          (Real.exp_pos 1).le).trans hτ0_14
      have hq_lt1 : K * τ * Real.exp 1 < 1 := by linarith
      let z_glob := ODE.nonautRetardedSol τ F_lin 0 (ODE.constHistory τ v)
      have hz_glob_c : Continuous z_glob :=
        ODE.continuous_nonautRetardedSol hτ (hF_lin_wn.isWeaklyNonlinear_Ici 0) _
      have hz_glob_sol := ODE.isNonautRetardedSolOn_nonautRetardedSol hτ hT
        (hF_lin_wn.isWeaklyNonlinear_Ici 0) (ODE.constHistory τ v)
      have hzeq := ODE.norm_sub_le_of_perturbed_isNonautRetardedSolOn hz_sol hz_glob_sol
        (hF_lin_c.comp_continuousOn (continuousOn_id.prodMk
          (ODE.continuousOn_historySlice hz_cont.continuousOn)))
        (hF_lin_c.comp_continuousOn (continuousOn_id.prodMk
          (ODE.continuousOn_historySlice hz_glob_c.continuousOn)))
        hK.le le_rfl (fun s _ ↦ hF_lin_wn.lip s _ _) (fun _ _ ↦ by dsimp [F_lin]; simp)
        ⟨hT, le_rfl⟩
      have hz_glob_T : z_glob T = 0 := by
        have h0 : ‖z T - z_glob T‖ ≤ 0 := by simpa using hzeq
        have heq := sub_eq_zero.mp (norm_le_zero_iff.mp h0)
        rw [← heq, hzT]
      let q := K * τ * Real.exp 1
      have hq_nn : 0 ≤ q := by dsimp [q]; positivity
      have hfac_le : q ^ 2 / (1 - q) ≤ 1 / 12 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      let v_bar := ODE.attractingInit τ F_lin 0 (ODE.constHistory τ v)
      have hb0 := ODE.norm_nonautRetardedSol_sub_attractingSpecialSol_constHistory_linear_le
        hτ_pos hF_lin_wn hq_lt1 0 v (le_rfl : (0 : ℝ) ≤ 0)
      have hz_glob_0 : z_glob 0 = v := by
        simpa [z_glob] using ODE.nonautRetardedSol_init_apply (t₀ := 0) hτ F_lin
          (ODE.constHistory τ v) ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
      have hsp_0 : ODE.attractingSpecialSol τ F_lin 0 (ODE.constHistory τ v) 0 = v_bar := by
        rw [ODE.attractingSpecialSol_def, ODE.specialSol_init]
      dsimp only [z_glob] at hz_glob_0 hz_glob_T
      rw [hz_glob_0, hsp_0, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one] at hb0
      have hv_sub_le : ‖v - v_bar‖ ≤ (1 / 12) * ‖v‖ :=
        hb0.trans (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg v))
      have hv_bar_lo : (11 / 12) * ‖v‖ ≤ ‖v_bar‖ := by
        have htri : ‖v‖ ≤ ‖v - v_bar‖ + ‖v_bar‖ := by
          simpa [sub_add_cancel] using norm_add_le (v - v_bar) v_bar
        linarith
      have hbT := ODE.norm_nonautRetardedSol_sub_attractingSpecialSol_constHistory_linear_le
        hτ_pos hF_lin_wn hq_lt1 0 v hT
      rw [hz_glob_T, zero_sub, norm_neg, sub_zero, ODE.attractingSpecialSol_def] at hbT
      have hspT_le : ‖ODE.specialSol τ F_lin 0 v_bar T‖ ≤
          (1 / 12) * ‖v‖ * Real.exp (-T / τ) :=
        hbT.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg v)) (Real.exp_pos _).le)
      have h0_sp : ODE.specialSol τ F_lin T 0 = fun _ ↦ (0 : Fin m → ℝ) := by
        refine (ODE.eq_specialSol_of_isSpecialSol hτ_pos hF_lin_wn hq_lt1 (t₀ := T) (y₀ := 0)
          (z := fun _ ↦ 0) ?_ rfl).symm
        rw [ODE.isSpecialSol_iff, ODE.isAllTimeNonautRetardedSol_iff]
        refine ⟨hτ_pos, ⟨hτ, continuous_const, fun s ↦ ?_⟩, 0, le_rfl, fun _ ↦ by simp⟩
        have hsl0 : ODE.historySlice τ (fun _ : ℝ ↦ (0 : Fin m → ℝ)) s = 0 := by
          ext _; simp [ODE.historySlice_apply_of_continuous continuous_const]
        simpa [hsl0, F_lin] using hasDerivAt_const s (0 : Fin m → ℝ)
      have hback := ODE.norm_specialSol_sub_le_of_le hτ_pos hF_lin_wn hq_lt1 hT
        (ODE.specialSol τ F_lin 0 v_bar T) 0
      rw [ODE.specialSol_trans hτ_pos hF_lin_wn hq_lt1 0 T v_bar, ODE.specialSol_init,
        congrFun h0_sp 0, sub_zero, sub_zero, sub_zero] at hback
      have hlam_le : |ODE.smallDelayCharRoot K τ| * T ≤ T / τ := by
        have hlt := ODE.abs_smallDelayCharRoot_lt_one_div hK hτ_pos hq_lt1
        calc |ODE.smallDelayCharRoot K τ| * T
            ≤ (1 / τ) * T := mul_le_mul_of_nonneg_right hlt.le hT
          _ = T / τ := one_div_mul_eq_div τ T
      have hexp_prod : Real.exp (-T / τ) * Real.exp (|ODE.smallDelayCharRoot K τ| * T) ≤ 1 := by
        rw [← Real.exp_add, neg_div]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hv_bar_hi : ‖v_bar‖ ≤ (1 / 12) * ‖v‖ := calc
        ‖v_bar‖ ≤ ((1 / 12) * ‖v‖ * Real.exp (-T / τ)) *
            Real.exp (|ODE.smallDelayCharRoot K τ| * T) :=
          hback.trans (mul_le_mul_of_nonneg_right hspT_le (Real.exp_pos _).le)
        _ = ((1 / 12) * ‖v‖) *
            (Real.exp (-T / τ) * Real.exp (|ODE.smallDelayCharRoot K τ| * T)) := by ring
        _ ≤ ((1 / 12) * ‖v‖) * 1 := mul_le_mul_of_nonneg_left hexp_prod (by positivity)
        _ = (1 / 12) * ‖v‖ := mul_one _
      exact norm_le_zero_iff.mp (by linarith)

end VariationalInjectivity

/-! ### 3. Main Theorems (`th:noapproximation`, `cor:noapproximation`, `th:tau0`) -/

section MainResults

private lemma hasFDerivAt_affineMap_local {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ)
    (b : Fin r → ℝ) (x : Fin s → ℝ) :
    HasFDerivAt (affineMap W b) (matrixCLM W) x := by
  have heq : affineMap W b = fun z ↦ matrixCLM W z + b := by
    ext z; simp [affineMap_apply]
  rw [heq]
  simpa using (matrixCLM W).hasFDerivAt.add (hasFDerivAt_const b x)

private lemma no_approx_min_core {n m q : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {X : Set (Fin n → ℝ)} (hX : IsOpen X) {Ψ : (Fin n → ℝ) → (Fin q → ℝ)} {i : Fin q}
    {p : Fin n → ℝ} {r₀ ε T K τ : ℝ} (hmin : HasNondegenLocalMinWithRadius X (fun x ↦ Ψ x i) p r₀)
    (hr₀_ε : 2 * ε < r₀ ^ 2) (hT : 0 ≤ T) (hK : 0 < K)
    (hτ_mem : τ ∈ Icc 0 (noApproxDelayBound T K)) {k : ℕ∞} (hk : (1 : ℕ∞) ≤ k)
    (D : NDDEData n m q τ T X) (hD_Ωy : D.Ω_y = univ) (hD : D.IsValid k)
    (hlip : D.IsLipschitzSndOn univ K) {Φ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hΦ : EqOn Φ D.eval X) :
    ∃ x ∈ X, ε ≤ ‖Φ x - Ψ x‖ := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  rcases hmin with ⟨μ, hchart⟩
  obtain ⟨⟨hK₀_c, hK₀_sub, hp_int, hfr_ne, _, hbd_K₀⟩, _, _⟩ := lem_initial_behavior hn hchart
  have hp_K₀ : p ∈ μ '' euclidClosedBall 0 r₀ := interior_subset hp_int
  have hp_X : p ∈ X := hK₀_sub hp_K₀
  have herr_of_eq : ∀ s ∈ frontier (μ '' euclidClosedBall 0 r₀),
      D.eval s i = D.eval p i → ∃ x ∈ X, ε ≤ ‖Φ x - Ψ x‖ := by
    intro s hs heq_i
    have hs_K₀ : s ∈ μ '' euclidClosedBall 0 r₀ := (hK₀_c.isClosed.frontier_eq ▸ hs).1
    have hs_X : s ∈ X := hK₀_sub hs_K₀
    have hΨs := (hbd_K₀ s hs).1
    have hgap : r₀ ^ 2 ≤ |D.eval p i - Ψ p i| + |D.eval s i - Ψ s i| := by
      have h1 : Ψ s i - Ψ p i = (Ψ s i - D.eval s i) + (D.eval p i - Ψ p i) := by linarith
      calc r₀ ^ 2 = |Ψ s i - Ψ p i| := by rw [hΨs, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
        _ = |(Ψ s i - D.eval s i) + (D.eval p i - Ψ p i)| := by rw [h1]
        _ ≤ |Ψ s i - D.eval s i| + |D.eval p i - Ψ p i| := abs_add_le _ _
        _ = |D.eval p i - Ψ p i| + |D.eval s i - Ψ s i| := by rw [abs_sub_comm (Ψ s i), add_comm]
    have hp_le : |D.eval p i - Ψ p i| ≤ ‖Φ p - Ψ p‖ := by
      rw [← hΦ hp_X]; exact norm_le_pi_norm (Φ p - Ψ p) i
    have hs_le : |D.eval s i - Ψ s i| ≤ ‖Φ s - Ψ s‖ := by
      rw [← hΦ hs_X]; exact norm_le_pi_norm (Φ s - Ψ s) i
    by_cases hp_big : ε ≤ ‖Φ p - Ψ p‖
    · exact ⟨p, hp_X, hp_big⟩
    · refine ⟨s, hs_X, ?_⟩
      linarith
  by_cases hinj : Function.Injective D.W.mulVecLin
  · by_cases hrow : ∃ j₀ : Fin m, D.Wtilde i j₀ ≠ 0
    · rcases hrow with ⟨j₀, hj₀⟩
      have h1 := LinearMap.finrank_range_of_inj hinj
      have h2 : Module.finrank ℝ (LinearMap.range D.W.mulVecLin) ≤
          Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
      rw [Module.finrank_fin_fun] at h1 h2
      have hmn_eq : m = n := by omega
      have hW_surj : Function.Surjective (matrixCLM D.W) := by
        change Function.Surjective D.W.mulVecLin
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [h1, Module.finrank_fin_fun, hmn_eq]
      obtain ⟨Dbar, hDbar_F, _, hDbar_Ωy, hDbar_W, hDbar_Wt, hDbar_b, hDbar_bt, _, hFbar_cd,
        ⟨_, _, hFbar_wn⟩, hDbar_val, heval_bar, _⟩ :=
        thm_ndde_extended hm hX hk hK D hD_Ωy hD hlip
      let Fbar := ODE.timeClampField 0 T D.F
      let L_row : (Fin m → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i).comp (matrixCLM D.Wtilde)
      let φ : (Fin n → ℝ) → ℝ := fun x ↦
        L_row (mapH τ Fbar T (affineMap D.W D.b x)) + D.btilde i
      have hφ_diff : ∀ x : Fin n → ℝ,
          HasFDerivAt φ
            (L_row.comp ((fderiv ℝ (mapH τ Fbar T) (affineMap D.W D.b x)).comp (matrixCLM D.W)))
            x := fun x ↦ by
        obtain ⟨hdH, _⟩ := fderiv_mapH_injective_of_le_noApproxDelayBound hT hK hτ_mem.1 hτ_mem.2
          hFbar_wn (hFbar_cd.of_le hk) (affineMap D.W D.b x)
        have hd_mid := HasFDerivAt.comp (g := mapH τ Fbar T) x hdH.hasFDerivAt
          (hasFDerivAt_affineMap_local D.W D.b x)
        have hd_top := HasFDerivAt.comp (g := L_row) x L_row.hasFDerivAt hd_mid
        have hc_hd : HasFDerivAt (fun _ : Fin n → ℝ ↦ D.btilde i) 0 x :=
          hasFDerivAt_const (𝕜 := ℝ) (D.btilde i) x
        exact ((hd_top.add hc_hd).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (add_zero _)
      have hφ_cont : Continuous φ :=
        continuous_iff_continuousAt.mpr fun x ↦ (hφ_diff x).continuousAt
      have hφ_eq_X : ∀ x ∈ X, φ x = Φ x i := fun x hx ↦ by
        have hy_sol := ODE.isNonautRetardedSolOn_nonautRetardedSol hτ_mem.1 hT
          (hFbar_wn.isWeaklyNonlinear_Ici 0) (ODE.constHistory τ (Dbar.inputLayer x))
        rw [← hDbar_F] at hy_sol
        have hsol_eq := hDbar_val.2.2.2.1 (Dbar.inputLayer x) ⟨x, hx, rfl⟩ _ hy_sol
          (fun _ _ ↦ by rw [hDbar_Ωy]; trivial) ⟨by linarith [hτ_mem.1], le_rfl⟩
        have hin_eq : Dbar.inputLayer x = affineMap D.W D.b x := by
          simp [NDDEData.inputLayer_apply, hDbar_W, hDbar_b]
        have hH_eq : mapH τ Fbar T (affineMap D.W D.b x) = Dbar.sol (Dbar.inputLayer x) T := by
          simpa [mapH_apply, hin_eq, hDbar_F] using hsol_eq
        have hout_eq : L_row (Dbar.sol (Dbar.inputLayer x) T) + D.btilde i = Dbar.eval x i := by
          simp [L_row, NDDEData.eval_apply, NDDEData.outputLayer_apply, affineMap_apply,
            hDbar_Wt, hDbar_bt]
        calc φ x = L_row (Dbar.sol (Dbar.inputLayer x) T) + D.btilde i := by dsimp [φ]; rw [hH_eq]
          _ = Dbar.eval x i := hout_eq
          _ = D.eval x i := by rw [heval_bar hx]
          _ = Φ x i := by rw [hΦ hx]
      by_contra h_not
      push Not at h_not
      obtain ⟨x_min, hx_min_K₀, hmin_φ⟩ :=
        hK₀_c.exists_isMinOn ⟨p, hp_K₀⟩ hφ_cont.continuousOn
      have hx_not_fr : x_min ∉ frontier (μ '' euclidClosedBall 0 r₀) := by
        intro hx_fr
        have hx_X : x_min ∈ X := hK₀_sub hx_min_K₀
        have hp_err : |φ p - Ψ p i| < ε := by
          rw [hφ_eq_X p hp_X]
          exact (norm_le_pi_norm (Φ p - Ψ p) i).trans_lt (h_not p hp_X)
        have hx_err : |φ x_min - Ψ x_min i| < ε := by
          rw [hφ_eq_X x_min hx_X]
          exact (norm_le_pi_norm (Φ x_min - Ψ x_min) i).trans_lt (h_not x_min hx_X)
        have hΨ_fr := (hbd_K₀ x_min hx_fr).1
        have hle_p : φ x_min ≤ φ p := hmin_φ hp_K₀
        linarith [(abs_lt.mp hp_err).2, (abs_lt.mp hx_err).1]
      have hx_int : x_min ∈ interior (μ '' euclidClosedBall 0 r₀) := by
        by_contra hx_nint
        exact hx_not_fr (hK₀_c.isClosed.frontier_eq.symm ▸ ⟨hx_min_K₀, hx_nint⟩)
      have hnhds_K₀ : μ '' euclidClosedBall 0 r₀ ∈ 𝓝 x_min :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset
      have hdφ_zero := (hmin_φ.isLocalMin hnhds_K₀).hasFDerivAt_eq_zero (hφ_diff x_min)
      obtain ⟨_, hDH_inj⟩ := fderiv_mapH_injective_of_le_noApproxDelayBound hT hK hτ_mem.1 hτ_mem.2
        hFbar_wn (hFbar_cd.of_le hk) (affineMap D.W D.b x_min)
      let DH := fderiv ℝ (mapH τ Fbar T) (affineMap D.W D.b x_min)
      have hDH_surj : Function.Surjective DH :=
        LinearMap.surjective_of_injective (f := DH.toLinearMap) hDH_inj
      obtain ⟨w₁, hw₁⟩ := hDH_surj (Pi.single j₀ 1)
      obtain ⟨v₀, hv₀⟩ := hW_surj w₁
      have heval_v₀ := ContinuousLinearMap.ext_iff.mp hdφ_zero v₀
      have hlhs : (L_row.comp (DH.comp (matrixCLM D.W))) v₀ = D.Wtilde i j₀ := by
        change L_row (DH (matrixCLM D.W v₀)) = D.Wtilde i j₀
        rw [hv₀, hw₁]
        simp [L_row]
      exact hj₀ (hlhs.symm.trans (by simpa [DH] using heval_v₀))
    · push Not at hrow
      obtain ⟨s, hs⟩ := hfr_ne
      refine herr_of_eq s hs ?_
      simp [NDDEData.eval_apply, NDDEData.outputLayer_apply, affineMap_apply, Matrix.mulVec,
        dotProduct, hrow]
  · obtain ⟨s, hs, hin_eq⟩ := exists_frontier_affineMap_eq_of_not_injective hK₀_c hp_int D.b hinj
    refine herr_of_eq s hs ?_
    change D.outputLayer (D.sol (affineMap D.W D.b s) T) i =
      D.outputLayer (D.sol (affineMap D.W D.b p) T) i
    rw [hin_eq]

private lemma neg_eval_valid {n m q : ℕ} {τ T : ℝ} {k : ℕ∞} {X : Set (Fin n → ℝ)}
    (D : NDDEData n m q τ T X) (hD : D.IsValid k) :
    let D_neg : NDDEData n m q τ T X := { D with Wtilde := -D.Wtilde, btilde := -D.btilde }
    D_neg.IsValid k ∧ ∀ x, D_neg.eval x = -D.eval x := by
  intro D_neg
  have heval : D_neg.eval = -D.eval := by
    ext x r
    simp only [NDDEData.eval_apply, NDDEData.outputLayer_apply, NDDEData.inputLayer_apply, D_neg,
      affineMap_apply, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]
    ring
  rcases hD with ⟨hτ, hτT, hass, huniq, hcont, hcd⟩
  refine ⟨⟨hτ, hτT, hass, huniq, ?_, hcd⟩, fun x ↦ congrFun heval x⟩
  rw [heval]
  exact hcont.neg

/-- Small-delay neural DDE at hidden dimension $m$ whose vector field is defined globally in space
($\Omega_y = \mathcal{C}$), is globally $K$-Lipschitz in the second variable on $\Omega_t \times
\mathcal{C}$ with $\|F(t, 0)\|_\infty \le A$ on $[0, T]$, and whose weight matrices satisfy
$\|W\|_\infty \le w$ and $\|\widetilde{W}\|_\infty \le \tilde{w}$ (`paper.tex:1009-1010,
1623-1625`). -/
@[expose] def InNDDESmallDelayDim (k : ℕ∞) (n m q : ℕ) (τ T K A w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → (Fin q → ℝ)) : Prop :=
  ∃ D : NDDEData n m q τ T X,
    D.Ω_y = univ ∧ D.IsValid k ∧ D.IsLipschitzSndOn univ K ∧
    (∀ t ∈ Icc 0 T, ‖D.F (t, 0)‖ ≤ A) ∧
    matrixSupNorm D.W ≤ w ∧ matrixSupNorm D.Wtilde ≤ wtilde ∧
    EqOn Φ D.eval X

/-- Small-delay neural DDE class with hidden dimension $1 \le m \le n$
(`paper.tex:1707, 2130`), the sharp dimension range for `\label{th:noapproximation}` (coinciding
with `NDDENonAugLipBounded` whenever $q \le n$, whereas
`ex_no_approximation_q_gt_n_counterexample` shows $m \le n$ cannot be relaxed to
$m \le \max\{n, q\}$ in `\label{th:noapproximation}` when $q > n$). -/
@[expose] def NDDENonAugLipBoundedLeN (k : ℕ∞) (n q : ℕ) (τ T K A w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ InNDDESmallDelayDim k n m q τ T K A w wtilde X Φ}

/-- Non-augmented small-delay neural DDE class $\textup{NDDE}^k_{\tau,\textup{N},K}(\mathcal{X},
\mathbb{R}^q)$ with hidden dimension $1 \le m \le \max\{n, q\}$ (`\label{def:NDDE}`,
`paper.tex:1004, 1621`). -/
@[expose] def NDDENonAugLipBounded (k : ℕ∞) (n q : ℕ) (τ T K A w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ m : ℕ, 0 < m ∧ m ≤ max n q ∧ InNDDESmallDelayDim k n m q τ T K A w wtilde X Φ}

/-- Parameterized non-augmented small-delay neural DDE class
$\textup{NDDE}^k_{\tau,\theta,\textup{N},K}(\mathcal{X}, \mathbb{R}^q)$ with hidden dimension
$1 \le m \le \max\{n, q\}$ (`paper.tex:1012`). -/
@[expose] def NDDEParamNonAugLipBounded (k : ℕ∞) {n m q p : ℕ} (τ T K A w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | 0 < m ∧ m ≤ max n q ∧ ∃ θ : ℝ → (Fin p → ℝ), ∃ D : NDDEData n m q τ T X,
    D.F = paramField fDDE θ ∧ D.Ω_y = univ ∧ D.IsValid k ∧ D.IsLipschitzSndOn univ K ∧
    (∀ t ∈ Icc 0 T, ‖D.F (t, 0)‖ ≤ A) ∧
    matrixSupNorm D.W ≤ w ∧ matrixSupNorm D.Wtilde ≤ wtilde ∧
    EqOn Φ D.eval X}

/-- Inclusion `NDDENonAugLipBoundedLeN ⊆ NDDENonAugLipBounded`. -/
theorem nddeNonAugLipBoundedLeN_subset_nddeNonAugLipBounded (k : ℕ∞) {n q : ℕ}
    (τ T K A w wtilde : ℝ) (X : Set (Fin n → ℝ)) :
    NDDENonAugLipBoundedLeN k n q τ T K A w wtilde X ⊆
      NDDENonAugLipBounded k n q τ T K A w wtilde X := by
  rintro Φ ⟨m, hm, hmn, hdim⟩
  exact ⟨m, hm, hmn.trans (le_max_left n q), hdim⟩

/-- Inclusion `NDDENonAugLipBounded ⊆ NDDENonAug`. -/
theorem nddeNonAugLipBounded_subset_nddeNonAug (k : ℕ∞) {n q : ℕ} (τ T K A w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) :
    NDDENonAugLipBounded k n q τ T K A w wtilde X ⊆ NDDENonAug k n q τ T X := by
  rintro Φ ⟨m, hm, hmn, D, _, hval, _, _, _, _, heq⟩
  exact ⟨m, hm, hmn, D, hval, heq⟩

/-- Inclusion $\textup{NDDE}^k_{\tau,\theta,\textup{N},K}(\mathcal{X}, \mathbb{R}^q) \subseteq
\textup{NDDE}^k_{\tau,\textup{N},K}(\mathcal{X}, \mathbb{R}^q)$ (`paper.tex:1017`). -/
theorem nddeParamNonAugLipBounded_subset (k : ℕ∞) {n m q p : ℕ} (τ T K A w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ)) :
    NDDEParamNonAugLipBounded k τ T K A w wtilde X fDDE ⊆
      NDDENonAugLipBounded k n q τ T K A w wtilde X := by
  rintro Φ ⟨hm, hmn, _, D, _, hΩy, hval, hlip, hA, hW, hWt, heq⟩
  exact ⟨m, hm, hmn, D, hΩy, hval, hlip, hA, hW, hWt, heq⟩

private lemma inNDDESmallDelayDim_lipschitz {n m q : ℕ} {τ T K A w wtilde : ℝ} {k : ℕ∞}
    {X : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hm : 0 < m) (hX : IsOpen X) (hk : (1 : ℕ∞) ≤ k) (hK : 0 < K) (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hΦ : InNDDESmallDelayDim k n m q τ T K A w wtilde X Φ) :
    ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖Φ x₁ - Φ x₂‖ ≤ max wtilde 0 * Real.exp (K * T) * max w 0 * ‖x₁ - x₂‖ := by
  rcases hΦ with ⟨D, hD_Ωy, hD_val, hlip, _, hW, hWt, hΦ_eq⟩
  obtain ⟨Dbar, hDbar_F, _, hDbar_Ωy, hDbar_W, hDbar_Wt, hDbar_b, hDbar_bt, _, _,
    ⟨_, _, hFbar_wn⟩, hDbar_val, heval_bar, _⟩ :=
    thm_ndde_extended hm hX hk hK D hD_Ωy hD_val hlip
  let Fbar := ODE.timeClampField 0 T D.F
  have hsol_eq : ∀ x ∈ X,
      Dbar.sol (Dbar.inputLayer x) T =
        ODE.nonautRetardedSol τ Fbar 0 (ODE.constHistory τ (Dbar.inputLayer x)) T := fun x hx ↦ by
    have hy_sol := ODE.isNonautRetardedSolOn_nonautRetardedSol hτ hT
      (hFbar_wn.isWeaklyNonlinear_Ici 0) (ODE.constHistory τ (Dbar.inputLayer x))
    rw [← hDbar_F] at hy_sol
    have hu := hDbar_val.2.2.2.1 (Dbar.inputLayer x) ⟨x, hx, rfl⟩ _ hy_sol
      (fun _ _ ↦ by rw [hDbar_Ωy]; trivial) ⟨by linarith, le_rfl⟩
    dsimp [Fbar]
    rw [← hDbar_F]
    exact hu.symm
  intro x₁ hx₁ x₂ hx₂
  have heval_diff : Φ x₁ - Φ x₂ =
      D.Wtilde.mulVec (Dbar.sol (Dbar.inputLayer x₁) T - Dbar.sol (Dbar.inputLayer x₂) T) := by
    rw [hΦ_eq hx₁, hΦ_eq hx₂, ← heval_bar hx₁, ← heval_bar hx₂]
    ext r
    simp only [NDDEData.eval_apply, NDDEData.outputLayer_apply, affineMap_apply,
      hDbar_Wt, hDbar_bt, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  have hin_diff : Dbar.inputLayer x₁ - Dbar.inputLayer x₂ = D.W.mulVec (x₁ - x₂) := by
    ext j
    simp only [NDDEData.inputLayer_apply, affineMap_apply, hDbar_W, hDbar_b,
      Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  have hhist_le : ‖ODE.constHistory τ (Dbar.inputLayer x₁) -
      ODE.constHistory τ (Dbar.inputLayer x₂)‖ ≤ ‖Dbar.inputLayer x₁ - Dbar.inputLayer x₂‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ ↦ le_rfl
  have hsol_lip := (thm_global_existence hτ hFbar_wn 0).2.2
    (ODE.constHistory τ (Dbar.inputLayer x₁)) (ODE.constHistory τ (Dbar.inputLayer x₂)) T hT
  rw [sub_zero] at hsol_lip
  have hsol_bd : ‖Dbar.sol (Dbar.inputLayer x₁) T - Dbar.sol (Dbar.inputLayer x₂) T‖ ≤
      Real.exp (K * T) * (max w 0 * ‖x₁ - x₂‖) := by
    rw [hsol_eq x₁ hx₁, hsol_eq x₂ hx₂]
    calc ‖ODE.nonautRetardedSol τ Fbar 0 (ODE.constHistory τ (Dbar.inputLayer x₁)) T -
            ODE.nonautRetardedSol τ Fbar 0 (ODE.constHistory τ (Dbar.inputLayer x₂)) T‖
        ≤ ‖ODE.constHistory τ (Dbar.inputLayer x₁) -
            ODE.constHistory τ (Dbar.inputLayer x₂)‖ * Real.exp (K * T) := hsol_lip
      _ ≤ ‖Dbar.inputLayer x₁ - Dbar.inputLayer x₂‖ * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_right hhist_le (Real.exp_pos _).le
      _ = Real.exp (K * T) * ‖D.W.mulVec (x₁ - x₂)‖ := by rw [hin_diff, mul_comm]
      _ ≤ Real.exp (K * T) * (matrixSupNorm D.W * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le_matrixSupNorm D.W _) (Real.exp_pos _).le
      _ ≤ Real.exp (K * T) * (max w 0 * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hW.trans (le_max_left w 0)) (norm_nonneg _))
            (Real.exp_pos _).le
  calc ‖Φ x₁ - Φ x₂‖
      = ‖D.Wtilde.mulVec (Dbar.sol (Dbar.inputLayer x₁) T - Dbar.sol (Dbar.inputLayer x₂) T)‖ :=
        by rw [heval_diff]
    _ ≤ matrixSupNorm D.Wtilde *
          ‖Dbar.sol (Dbar.inputLayer x₁) T - Dbar.sol (Dbar.inputLayer x₂) T‖ :=
        norm_mulVec_le_matrixSupNorm D.Wtilde _
    _ ≤ max wtilde 0 * (Real.exp (K * T) * (max w 0 * ‖x₁ - x₂‖)) :=
        mul_le_mul (hWt.trans (le_max_left wtilde 0)) hsol_bd (norm_nonneg _)
          (le_max_right wtilde 0)
    _ = max wtilde 0 * Real.exp (K * T) * max w 0 * ‖x₁ - x₂‖ := by ring

/-- *No Approximation of Non-Degenerate Local Extreme Points*:
if $\Psi : \mathcal{X} \to \mathbb{R}^q$ on open $\mathcal{X} \subset \mathbb{R}^n$ has a component
$\Psi_i$ with a nondegenerate local extreme point at $p \in \mathcal{X}$ of radius of definition
$r_0 > 0$ and $2 \varepsilon < r_0^2$, then for $\tau_0(K) = \min(\max(T, 0), 1 / (4 K e)) \in
C^0((0, \infty), [0, T])$, every $\Phi \in \textup{NDDENonAugLipBoundedLeN}$ ($1 \le m \le n$,
$k \ge 1$, $\tau \in [0, \tau_0(K)]$) satisfies $\|\Phi(x) - \Psi(x)\|_\infty \ge \varepsilon$ at
some $x \in \mathcal{X}$. -/
theorem thm_no_approximation {n q : ℕ} {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    {Ψ : (Fin n → ℝ) → (Fin q → ℝ)} {i : Fin q} {p : Fin n → ℝ} {r₀ ε T : ℝ}
    (hextr : HasNondegenLocalExtrWithRadius X (fun x ↦ Ψ x i) p r₀)
    (hr₀_ε : 2 * ε < r₀ ^ 2) (hT : 0 ≤ T) {k : ℕ∞} (hk : (1 : ℕ∞) ≤ k) :
    let τ₀ := noApproxDelayBound T
    ContinuousOn τ₀ (Ioi 0) ∧ MapsTo τ₀ (Ioi 0) (Icc 0 T) ∧
      (∀ K > 0, K * τ₀ K * Real.exp 1 < 1) ∧
      ∀ K > 0, ∀ τ ∈ Icc 0 (τ₀ K), ∀ A w wtilde : ℝ,
        ∀ Φ ∈ NDDENonAugLipBoundedLeN k n q τ T K A w wtilde X,
          ∃ x ∈ X, ε ≤ ‖Φ x - Ψ x‖ := by
  intro τ₀
  obtain ⟨hc, hm_to, _, hbd⟩ := noApproxDelayBound_props hT
  refine ⟨hc, hm_to, fun K hK ↦ (hbd K hK).2, fun K hK τ hτ A w wtilde Φ hΦ ↦ ?_⟩
  rcases hΦ with ⟨m, hm, hmn, D, hD_Ωy, hD_val, hlip, _, _, _, hΦ_eq⟩
  rcases hextr with hmin | hmax
  · exact no_approx_min_core hm hmn hX hmin hr₀_ε hT hK hτ hk D hD_Ωy hD_val hlip hΦ_eq
  · obtain ⟨hD_neg_val, heval_neg⟩ := neg_eval_valid D hD_val
    let D_neg : NDDEData n m q τ T X := { D with Wtilde := -D.Wtilde, btilde := -D.btilde }
    have hΦ_neg : EqOn (-Φ) D_neg.eval X := fun x hx ↦ by
      change -(Φ x) = D_neg.eval x
      rw [heval_neg x, hΦ_eq hx]
    obtain ⟨x, hx, hge⟩ := no_approx_min_core (Ψ := -Ψ) hm hmn hX hmax.neg hr₀_ε hT hK hτ hk
      D_neg hD_Ωy hD_neg_val hlip hΦ_neg
    refine ⟨x, hx, ?_⟩
    have hnorm_eq : ‖(-Φ) x - (-Ψ) x‖ = ‖Φ x - Ψ x‖ := by
      rw [show (-Φ) x - (-Ψ) x = -(Φ x - Ψ x) by ext r; simp; ring, norm_neg]
    rwa [hnorm_eq] at hge

/-- *No Universal Approximation for Non-Augmented Neural DDEs with Small Memory Capacity*: on
any nonempty open $\mathcal{X} \subset \mathbb{R}^n$ ($n, q \ge
1$), for $k \ge 1$, $K > 0$, $\tau \in [0, \tau_0(K)]$, and arbitrary bounds $A, w, \tilde{w}$, the
full Definition 2.5 non-augmented class $\textup{NDDE}^k_{\tau,\textup{N},K}(\mathcal{X},
\mathbb{R}^q)$ ($1 \le m \le \max\{n, q\}$) fails the universal approximation property with respect
to $C^j(\mathcal{X}, \mathbb{R}^q)$ for every $j \ge 0$. -/
theorem cor_no_approximation {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {X : Set (Fin n → ℝ)}
    (hX : IsOpen X) (hX_ne : X.Nonempty) {T : ℝ} (hT : 0 ≤ T) {k : ℕ∞} (hk : (1 : ℕ∞) ≤ k) :
    let τ₀ := noApproxDelayBound T
    ContinuousOn τ₀ (Ioi 0) ∧ MapsTo τ₀ (Ioi 0) (Icc 0 T) ∧
      (∀ K > 0, K * τ₀ K * Real.exp 1 < 1) ∧
      ∀ K > 0, ∀ τ ∈ Icc 0 (τ₀ K), ∀ A w wtilde : ℝ, ∀ j : ℕ∞,
        ¬ HasUniversalApproximationOn X
          (NDDENonAugLipBounded k n q τ T K A w wtilde X) (CkOnSpace j n q X) := by
  intro τ₀
  obtain ⟨hc, hm_to, _, hbd⟩ := noApproxDelayBound_props hT
  refine ⟨hc, hm_to, fun K hK ↦ (hbd K hK).2, fun K hK τ hτ A w wtilde j hua ↦ ?_⟩
  rcases hX_ne with ⟨x_star, hx_star⟩
  let i₀ : Fin q := ⟨0, hq⟩
  by_cases hqn : q ≤ n
  · let Ψ : (Fin n → ℝ) → (Fin q → ℝ) := fun x r ↦
      if r = i₀ then ∑ l : Fin n, (x l - x_star l) ^ 2 else 0
    have hΨ_mem : Ψ ∈ CkOnSpace j n q X := by
      change ContDiffOn ℝ j Ψ X
      refine (contDiff_pi.mpr fun r ↦ ?_).contDiffOn
      by_cases hr : r = i₀
      · simp only [Ψ, hr, ↓reduceIte]
        exact ContDiff.sum fun l _ ↦
          ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).sub contDiff_const).pow 2
      · simp only [Ψ, hr, ↓reduceIte]
        exact contDiff_const
    let μ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := {
      toFun := fun u ↦ u + x_star
      invFun := fun x ↦ x - x_star
      source := {u | u + x_star ∈ X}
      target := X
      map_source' := fun _ hu ↦ hu
      map_target' := fun x hx ↦ by
        change (x - x_star) + x_star ∈ X
        rwa [sub_add_cancel]
      left_inv' := fun u _ ↦ add_sub_cancel_right u x_star
      right_inv' := fun x _ ↦ sub_add_cancel x x_star
      open_source := hX.preimage (continuous_id.add continuous_const)
      open_target := hX
      continuousOn_toFun := (continuous_id.add continuous_const).continuousOn
      continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn
    }
    have h0_src : (0 : Fin n → ℝ) ∈ μ.source := by
      change 0 + x_star ∈ X
      rwa [zero_add]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp μ.open_source 0 h0_src
    let r₀ := δ / 2
    have hr₀ : 0 < r₀ := half_pos hδ
    have hsub : euclidClosedBall 0 r₀ ⊆ μ.source := fun u hu ↦ by
      have hsum_le := (mem_euclidClosedBall_iff_sum_sq_le hr₀.le).mp hu
      have hnorm_le : ‖u‖ ≤ r₀ := (pi_norm_le_iff_of_nonneg hr₀.le).mpr fun l ↦ by
        have hl : (u l - (0 : Fin n → ℝ) l) ^ 2 ≤ r₀ ^ 2 :=
          (Finset.single_le_sum (fun m _ ↦ sq_nonneg (u m - (0 : Fin n → ℝ) m))
            (Finset.mem_univ l)).trans hsum_le
        rw [Pi.zero_apply, sub_zero] at hl
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hl hr₀.le)
      have hlt_δ : ‖u‖ < δ := hnorm_le.trans_lt (half_lt_self hδ)
      exact hball (by rwa [Metric.mem_ball, dist_zero_right])
    have hchart : IsMorseChartAt 1 X (fun x ↦ Ψ x i₀) x_star 0 r₀ μ := by
      refine ⟨hr₀, hx_star, h0_src, zero_add x_star, Subset.rfl, hsub,
        (contDiff_id.add contDiff_const).contDiffOn,
        (contDiff_id.sub contDiff_const).contDiffOn, fun u _ ↦ ?_⟩
      have hμu : Ψ (μ u) i₀ = ∑ l : Fin n, u l ^ 2 := by
        change (if i₀ = i₀ then ∑ l : Fin n, ((u l + x_star l) - x_star l) ^ 2 else 0) = _
        simp
      have hΨ0 : Ψ x_star i₀ = 0 := by simp [Ψ]
      dsimp only
      rw [hμu, hΨ0]
      simp
    let ε := r₀ ^ 2 / 4
    have hε : 0 < ε := by positivity
    have hr₀_ε : 2 * ε < r₀ ^ 2 := by dsimp [ε]; linarith [sq_pos_of_pos hr₀]
    obtain ⟨_, _, _, hno⟩ := thm_no_approximation hX (Or.inl ⟨μ, hchart⟩) hr₀_ε hT hk
    obtain ⟨Φ, hΦ_mem, hΦ_lt⟩ := hua ε hε Ψ hΨ_mem
    have hΦ_leN : Φ ∈ NDDENonAugLipBoundedLeN k n q τ T K A w wtilde X := by
      rcases hΦ_mem with ⟨m, hm, hmax, hdim⟩
      exact ⟨m, hm, by omega, hdim⟩
    obtain ⟨x, hx, hge⟩ := hno K hK τ hτ A w wtilde Φ hΦ_leN
    exact not_lt_of_ge hge (hΦ_lt x hx)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hX x_star hx_star
    let j₀ : Fin n := ⟨0, hn⟩
    let e₀ : Fin n → ℝ := Pi.single j₀ 1
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, Pi.norm_single]
    let y : Fin n → ℝ := x_star + (r / 2) • e₀
    have hy_sub : y - x_star = (r / 2) • e₀ := add_sub_cancel_left x_star _
    have hy_norm : ‖y - x_star‖ = r / 2 := by
      rw [hy_sub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hy_X : y ∈ X := hball (by rw [Metric.mem_ball, dist_eq_norm, hy_norm]; linarith)
    let L : ℝ := max wtilde 0 * Real.exp (K * T) * max w 0
    let M : ℝ := L + 6 / r
    let Ψ : (Fin n → ℝ) → (Fin q → ℝ) := fun x i ↦
      if i = i₀ then M * (x j₀ - x_star j₀) else 0
    have hΨ_mem : Ψ ∈ CkOnSpace j n q X := by
      change ContDiffOn ℝ j Ψ X
      refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
      by_cases hi : i = i₀
      · simp only [Ψ, hi, ↓reduceIte]
        exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j₀).sub contDiff_const)
      · simp only [Ψ, hi, ↓reduceIte]
        exact contDiff_const
    obtain ⟨Φ, ⟨m, hm, _, hΦ_dim⟩, hΦ_lt⟩ := hua 1 zero_lt_one Ψ hΨ_mem
    have hΦ_lip : ‖Φ y - Φ x_star‖ ≤ L * (r / 2) := by
      simpa [L, hy_norm] using
        inNDDESmallDelayDim_lipschitz hm hX hk hK hT hτ.1 hΦ_dim y hy_X x_star hx_star
    have hΨ_diff_ge : L * (r / 2) + 3 ≤ ‖Ψ y - Ψ x_star‖ := by
      have hcoord : Ψ y i₀ - Ψ x_star i₀ = M * (r / 2) := by
        simp [Ψ, y, e₀]
      have hL_nn : 0 ≤ L := by positivity
      have hM_pos : 0 ≤ M * (r / 2) := by positivity
      have hcalc : M * (r / 2) = L * (r / 2) + 3 := by
        dsimp [M]; field_simp [hr.ne']; ring
      have hle := norm_le_pi_norm (Ψ y - Ψ x_star) i₀
      rw [Pi.sub_apply, hcoord, Real.norm_eq_abs, abs_of_nonneg hM_pos, hcalc] at hle
      exact hle
    have htri : ‖Ψ y - Ψ x_star‖ ≤
        ‖Φ y - Ψ y‖ + ‖Φ y - Φ x_star‖ + ‖Φ x_star - Ψ x_star‖ := by
      have hsplit : Ψ y - Ψ x_star = -(Φ y - Ψ y) + (Φ y - Φ x_star) + (Φ x_star - Ψ x_star) := by
        ext i; simp
      rw [hsplit]
      calc ‖-(Φ y - Ψ y) + (Φ y - Φ x_star) + (Φ x_star - Ψ x_star)‖
          ≤ ‖-(Φ y - Ψ y) + (Φ y - Φ x_star)‖ + ‖Φ x_star - Ψ x_star‖ := norm_add_le _ _
        _ ≤ ‖-(Φ y - Ψ y)‖ + ‖Φ y - Φ x_star‖ + ‖Φ x_star - Ψ x_star‖ := by
            linarith [norm_add_le (-(Φ y - Ψ y)) (Φ y - Φ x_star)]
        _ = ‖Φ y - Ψ y‖ + ‖Φ y - Φ x_star‖ + ‖Φ x_star - Ψ x_star‖ := by rw [norm_neg]
    have hlt_y := hΦ_lt y hy_X
    have hlt_x := hΦ_lt x_star hx_star
    linarith

/-- *No Universal Approximation for General and Parameterized Non-Augmented Neural DDEs with Small
Memory Capacity*: both $\textup{NDDE}^k_{\tau,\textup{N},K}(\mathcal{X},
\mathbb{R}^q)$ and $\textup{NDDE}^k_{\tau,\theta,\textup{N},K}(\mathcal{X}, \mathbb{R}^q)$ ($k \ge
1$, full Definition 2.5 non-augmented dimension range $1 \le m \le \max\{n, q\}$) fail the universal
approximation property with respect to $C^j(\mathcal{X}, \mathbb{R}^q)$ ($j \ge 0$) whenever
$\tau \in [0, \tau_0(K)]$. -/
theorem thm_tau0 {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {X : Set (Fin n → ℝ)}
    (hX : IsOpen X) (hX_ne : X.Nonempty) {T : ℝ} (hT : 0 ≤ T) {k : ℕ∞} (hk : (1 : ℕ∞) ≤ k) :
    let τ₀ := noApproxDelayBound T
    ContinuousOn τ₀ (Ioi 0) ∧ MapsTo τ₀ (Ioi 0) (Icc 0 T) ∧
      (∀ K > 0, K * τ₀ K * Real.exp 1 < 1) ∧
      (∀ K > 0, ∀ τ ∈ Icc 0 (τ₀ K), ∀ A w wtilde : ℝ, ∀ j : ℕ∞,
        ¬ HasUniversalApproximationOn X
          (NDDENonAugLipBounded k n q τ T K A w wtilde X) (CkOnSpace j n q X)) ∧
      (∀ K > 0, ∀ τ ∈ Icc 0 (τ₀ K), ∀ A w wtilde : ℝ, ∀ (m p : ℕ)
          (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ)) (j : ℕ∞),
        ¬ HasUniversalApproximationOn X
          (NDDEParamNonAugLipBounded k τ T K A w wtilde X fDDE) (CkOnSpace j n q X)) := by
  intro τ₀
  obtain ⟨hc, hm_to, hlt1, hno_gen⟩ := cor_no_approximation hn hq hX hX_ne hT hk
  refine ⟨hc, hm_to, hlt1, hno_gen, fun K hK τ hτ A w wtilde m p fDDE j hua ↦ ?_⟩
  refine hno_gen K hK τ hτ A w wtilde j fun ε hε Ψ hΨ ↦ ?_
  obtain ⟨Φ, hΦ_param, hΦ_lt⟩ := hua ε hε Ψ hΨ
  exact ⟨Φ, nddeParamNonAugLipBounded_subset k τ T K A w wtilde X fDDE hΦ_param, hΦ_lt⟩

/-- Special case $\tau = 0$ (non-augmented neural ODEs, `paper.tex:1030`): independently of the
Lipschitz constant $K > 0$ and weight bounds, $\textup{NDDE}^k_{0,\textup{N},K}(\mathcal{X},
\mathbb{R}^q)$ ($k \ge 1$, $1 \le m \le \max\{n, q\}$) fails universal approximation for
$C^j(\mathcal{X}, \mathbb{R}^q)$ for every $j \ge 0$. -/
theorem cor_neural_ode_no_universal_approximation {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {X : Set (Fin n → ℝ)} (hX : IsOpen X) (hX_ne : X.Nonempty) {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K)
    {k : ℕ∞} (hk : (1 : ℕ∞) ≤ k) (A w wtilde : ℝ) (j : ℕ∞) :
    ¬ HasUniversalApproximationOn X
      (NDDENonAugLipBounded k n q 0 T K A w wtilde X) (CkOnSpace j n q X) := by
  obtain ⟨_, hm_to, _, hno⟩ := cor_no_approximation hn hq hX hX_ne hT hk
  have h0_mem : (0 : ℝ) ∈ Icc 0 (noApproxDelayBound T K) := ⟨le_rfl, (hm_to hK).1⟩
  exact hno K hK 0 h0_mem A w wtilde j

/-- Parameter region $A_{\textup{nUA}} = \{(K, \tau) \in [0, \infty) \times [0, T] : K \tau \le
K \tau_0(K)\}$ of non-universal approximation (`paper.tex:1023`). -/
@[expose] def paramRegionNoUA (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ T ∧ p.1 * p.2 ≤ p.1 * noApproxDelayBound T p.1}

/-- Upper memory-capacity inclusion $A_{\textup{nUA}} \subseteq \{(K, \tau) \in [0, \infty) \times
[0, T] : K \tau < 1 / e\}$ (`paper.tex:1028`). -/
theorem paramRegionNoUA_subset_lt_inv_exp {T : ℝ} (hT : 0 ≤ T) :
    paramRegionNoUA T ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ T ∧ p.1 * p.2 < 1 / Real.exp 1} := by
  rintro ⟨K, τ⟩ ⟨hK, hτ, hτT, hle⟩
  refine ⟨hK, hτ, hτT, ?_⟩
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · simp [Real.exp_pos 1]
  · have hsmall := ((noApproxDelayBound_props hT).2.2.2 K hK_pos).2
    have hlt_inv : K * noApproxDelayBound T K < 1 / Real.exp 1 :=
      (lt_div_iff₀ (Real.exp_pos 1)).mpr hsmall
    exact hle.trans_lt hlt_inv

/-- Disjointness $A_{\textup{UE}} \cap A_{\textup{nUA}} = \emptyset$ of the universal-embedding and
non-universal-approximation parameter regions (`paper.tex:1026-1030`). -/
theorem disjoint_paramRegionUE_paramRegionNoUA {T KΨ w wtilde : ℝ} (hT : 0 ≤ T)
    (hKΨ : 0 ≤ KΨ) (hw : 0 < w) (hwtilde : 0 < wtilde) :
    Disjoint (paramRegionUE T KΨ w wtilde) (paramRegionNoUA T) := by
  rw [Set.disjoint_iff]
  rintro ⟨K, τ⟩ ⟨⟨_, _, _, hue⟩, hnua⟩
  have hlt := (paramRegionNoUA_subset_lt_inv_exp hT hnua).2.2.2
  have hratio_nn : 0 ≤ KΨ / (w * wtilde) := by positivity
  have hge2 : (2 : ℝ) ≤ K * τ := by linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hinv_le1 : 1 / Real.exp 1 ≤ 1 := div_le_one_of_le₀ hexp_ge1 (Real.exp_pos 1).le
  linarith

/-- Unconditional non-degenerate joint witness for `IsMorseFunction`,
`HasNondegenLocalExtrWithRadius`, `NDDEParamNonAugLipBounded`, `NDDENonAugLipBounded`, and
`NDDENonAugLipBoundedLeN` at $(n, m, q) = (2, 2, 2)$ and $\tau = \tau_0(1) > 0$. -/
theorem exists_morse_and_smallDelay_ndde_witness :
    let τ := noApproxDelayBound 1 1
    IsMorseFunction univ (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2) ∧
      HasNondegenLocalExtrWithRadius univ (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2) 0 1 ∧
      0 < τ ∧ τ ∈ Icc 0 (noApproxDelayBound 1 1) ∧
      ∃ (fDDE : H[τ, 2] × (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
        Φ 0 ≠ Φ (fun _ ↦ 1) ∧
        Φ ∈ NDDEParamNonAugLipBounded ⊤ τ 1 1 1 1 1 univ fDDE ∧
        Φ ∈ NDDENonAugLipBounded ⊤ 2 2 τ 1 1 1 1 1 univ ∧
        Φ ∈ NDDENonAugLipBoundedLeN ⊤ 2 2 τ 1 1 1 1 1 univ := by
  intro τ
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
  have hf_cd : ContDiff ℝ 2 f :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • (p0.smulRight p0 + p1.smulRight p1)
  have hf_deriv : ∀ x : Fin 2 → ℝ, HasFDerivAt f (H x) x := fun x ↦ by
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2) ((2 * x 0) • p0) x := by
      have hd := (p0.hasFDerivAt (x := x)).pow 2
      refine hd.congr_fderiv ?_
      ext v
      simp [p0]
    have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) ((2 * x 1) • p1) x := by
      have hd := (p1.hasFDerivAt (x := x)).pow 2
      refine hd.congr_fderiv ?_
      ext v
      simp [p1]
    refine (h0.add h1).congr_fderiv ?_
    ext v
    simp [H, p0, p1]
    ring
  have hfderiv_eq : fderiv ℝ f = fun x ↦ H x := funext fun x ↦ (hf_deriv x).fderiv
  have hf_morse : IsMorseFunction univ f := by
    refine ⟨isOpen_univ, hf_cd.contDiffOn,
      TauCeti.hasNondegenerateCriticalPointsOn_iff.mpr fun x _ hcrit ↦ ?_⟩
    rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
    refine ⟨hf_cd.contDiffAt, hcrit, ?_⟩
    have hfderiv2 : fderiv ℝ (fderiv ℝ f) x = H := by
      rw [hfderiv_eq]; exact H.hasFDerivAt.fderiv
    rw [hfderiv2]
    intro u hu
    have huu := hu u
    simp only [ContinuousLinearMap.toBilinForm_apply, H, p0, p1,
      smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul] at huu
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 0 := by nlinarith
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    ext i; fin_cases i
    · exact hu0
    · exact hu1
  have hf_extr : HasNondegenLocalExtrWithRadius univ f 0 1 := by
    refine Or.inl ⟨OpenPartialHomeomorph.refl (Fin 2 → ℝ),
      zero_lt_one, trivial, trivial, rfl, Subset.rfl, subset_univ _,
      contDiff_id.contDiffOn, contDiff_id.contDiffOn, fun u _ ↦ ?_⟩
    simp [f, Fin.sum_univ_two]
  have hτ_props := noApproxDelayBound_props zero_le_one
  have hτ_pos : 0 < τ := hτ_props.2.2.1 zero_lt_one 1 zero_lt_one
  have hτ_mem : τ ∈ Icc 0 (noApproxDelayBound 1 1) := ⟨hτ_pos.le, le_rfl⟩
  have hτ_le1 : τ ≤ 1 := (hτ_props.2.1 zero_lt_one).2
  let c₁ : Fin 2 → ℝ := fun _ ↦ 1
  let fDDE : H[τ, 2] × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ p.2
  let θ : ℝ → (Fin 2 → ℝ) := fun _ ↦ c₁
  let F : ℝ × H[τ, 2] → (Fin 2 → ℝ) := paramField fDDE θ
  have hF_eq : F = fun _ ↦ c₁ := rfl
  let sol : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun y₀ t ↦ y₀ + max t 0 • c₁
  let D : NDDEData 2 2 2 τ 1 univ := {
    Ω_t := univ
    Ω_y := univ
    F := F
    W := 1
    Wtilde := 1
    b := 0
    btilde := 0
    sol := sol
  }
  have hD_eval : ∀ x : Fin 2 → ℝ, D.eval x = x + c₁ := fun x ↦ by
    ext i
    simp [D, NDDEData.eval_apply, NDDEData.outputLayer_apply, NDDEData.inputLayer_apply,
      affineMap_apply, sol, c₁]
  have hF_cd : ODE.IsContDiffBoundedSnd ⊤ (univ ×ˢ univ) F := by
    rw [univ_prod_univ, ODE.isContDiffBoundedSnd_univ_iff]
    refine ⟨continuous_const, fun t ↦ contDiff_const, fun j hj _ ↦ ?_⟩
    have hj0 : j ≠ 0 := by omega
    have hzero_fn : (fun p : ℝ × H[τ, 2] ↦
        iteratedFDeriv ℝ j (fun v : H[τ, 2] ↦ F (p.1, v)) p.2) = fun _ ↦ 0 := by
      funext p
      have h0 := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := H[τ, 2]) hj0 c₁
      simpa [hF_eq] using congrFun h0 p.2
    refine ⟨hzero_fn ▸ continuous_const, 1, zero_le_one, fun p ↦ ?_⟩
    rw [congrFun hzero_fn p, norm_zero]
    exact zero_le_one
  have hsol_is : ∀ y₀ : Fin 2 → ℝ,
      ODE.IsNonautRetardedSolOn τ F 0 1 (ODE.constHistory τ y₀) (sol y₀) := fun y₀ ↦ by
    have hsc : Continuous (sol y₀) :=
      continuous_const.add ((continuous_id.max continuous_const).smul continuous_const)
    rw [ODE.isNonautRetardedSolOn_iff_integral hτ_pos.le zero_le_one hsc.continuousOn
      continuousOn_const]
    refine ⟨fun s ↦ by dsimp [sol]; rw [zero_add, max_eq_right s.2.2, zero_smul, add_zero],
      fun t ht ↦ ?_⟩
    change y₀ + max t 0 • c₁ = y₀ + ∫ _ in (0 : ℝ)..t, c₁
    rw [intervalIntegral.integral_const, sub_zero, max_eq_left ht.1]
  have hD_val : D.IsValid ⊤ := by
    refine ⟨hτ_pos.le, hτ_le1, ⟨isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
      fun y₀ _ ↦ ⟨hsol_is y₀, fun _ _ ↦ trivial⟩⟩, ?_, ?_, fun _ ↦ hF_cd⟩
    · intro y₀ _ z hz _ t ht
      have hz_int := (ODE.isNonautRetardedSolOn_iff_integral hτ_pos.le zero_le_one hz.2.2.1
        continuousOn_const).mp hz
      by_cases ht0 : t ≤ 0
      · have hmem : t ∈ Icc (-τ) 0 := ⟨ht.1, ht0⟩
        have h1 := hz_int.1 ⟨t, hmem⟩
        simpa [D, sol, max_eq_right ht0, zero_add] using h1
      · push Not at ht0
        have h2 := hz_int.2 t ⟨ht0.le, ht.2⟩
        change z t = y₀ + ∫ _ in (0 : ℝ)..t, c₁ at h2
        rw [intervalIntegral.integral_const, sub_zero] at h2
        simpa [D, sol, max_eq_left ht0.le] using h2
    · have hcont : Continuous D.eval := by
        rw [show D.eval = fun x ↦ x + c₁ from funext hD_eval]
        exact continuous_id.add continuous_const
      exact hcont.continuousOn
  have hD_lip : D.IsLipschitzSndOn univ 1 := fun _ _ _ _ _ _ ↦ by
    simp [D, hF_eq]
  have hD_A : ∀ t ∈ Icc (0 : ℝ) 1, ‖D.F (t, 0)‖ ≤ 1 := fun _ _ ↦ by
    simp only [D, hF_eq, c₁]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hW_norm : matrixSupNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
    rw [matrixSupNorm_le_iff _ zero_le_one]
    intro i; fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply]
  have hne : D.eval 0 ≠ D.eval (fun _ ↦ 1) := by
    intro h
    have h0 := congrFun h 0
    rw [hD_eval, hD_eval] at h0
    simp [c₁] at h0
  have hparam : D.eval ∈ NDDEParamNonAugLipBounded ⊤ τ 1 1 1 1 1 univ fDDE :=
    ⟨by decide, by decide, θ, D, rfl, rfl, hD_val, hD_lip, hD_A, hW_norm, hW_norm, eqOn_refl _ _⟩
  have hgen : D.eval ∈ NDDENonAugLipBounded ⊤ 2 2 τ 1 1 1 1 1 univ :=
    nddeParamNonAugLipBounded_subset ⊤ τ 1 1 1 1 1 univ fDDE hparam
  have hleN : D.eval ∈ NDDENonAugLipBoundedLeN ⊤ 2 2 τ 1 1 1 1 1 univ :=
    ⟨2, by decide, le_rfl, D, rfl, hD_val, hD_lip, hD_A, hW_norm, hW_norm, eqOn_refl _ _⟩
  exact ⟨hf_morse, hf_extr, hτ_pos, hτ_mem, fDDE, D.eval, hne, hparam, hgen, hleN⟩

end MainResults

end Papers.arxiv_2505_07244

