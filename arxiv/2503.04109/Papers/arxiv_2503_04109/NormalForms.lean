module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Definitions
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Affine / Linear Conjugation, Planar Matrix Normal Forms, and `C^{1,α}` Remainder Bounds

Coordinate-change invariance for the planar equilibrium classification predicates from
`Papers.arxiv_2503_04109.Definitions`, real `2 × 2` matrix normal forms (diagonalizable distinct
real, real rotation-scaling for non-real conjugate pairs, and non-diagonalizable repeated real
Jordan form), and the `O(‖u‖^{1+α})` first-order remainder estimate for `C^{1,α}` planar fields in
`arXiv:2503.04109v1`. All results are proved under standard Lean axioms.

## Main declarations

* `isLocalForwardODESol_conj_iff`, `isGlobalForwardODESol_sub_iff`,
  `isGlobalForwardODESol_conj_iff`, `isAttractingEquilibrium_conj_iff`,
  `isAttractingNode_conj_iff`, `isAttractingFocus_conj_iff`,
  `isNode_conj_iff`, `isFocus_conj_iff`, `isSaddle_conj_iff`.
* `toEuclideanCLE_conj_toEuclideanCLM`, `jacobianMatrix_conj`, `isC1AlphaAt_conj`.
* `exists_conj_diagonal_of_hasEigenvalues_real_ne`,
  `exists_conj_rot_of_hasEigenvalues_nonreal`,
  `exists_conj_jordan_of_repeated_real`.
* `exists_norm_remainder_le_rpow_of_isC1AlphaAt`.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 2, lines 270–448):
  - Translation and `GL(2, ℝ)` normal-form reduction (`\label{eqn:5}` and Cases 1–2).
  - First-order `O(r^{1 + α})` remainder bound.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology WithLp
open scoped NNReal

namespace Papers.arxiv_2503_04109

/-! ### 1. Affine / Linear Conjugation Invariance for Equilibrium Shapes -/

private lemma norm_cle_sub_lt (P : E2 ≃L[ℝ] E2) {u v : E2} {r : ℝ}
    (h : ‖u - v‖ < r / (‖(P : E2 →L[ℝ] E2)‖ + 1)) : ‖P u - P v‖ < r := by
  have hP : 0 < ‖(P : E2 →L[ℝ] E2)‖ + 1 := by positivity
  calc ‖P u - P v‖ = ‖(P : E2 →L[ℝ] E2) (u - v)‖ := by rw [← map_sub]; rfl
    _ ≤ (‖(P : E2 →L[ℝ] E2)‖ + 1) * ‖u - v‖ :=
        ((P : E2 →L[ℝ] E2).le_opNorm _).trans (by nlinarith [norm_nonneg (u - v)])
    _ < (‖(P : E2 →L[ℝ] E2)‖ + 1) * (r / (‖(P : E2 →L[ℝ] E2)‖ + 1)) := by gcongr
    _ = r := mul_div_cancel₀ r hP.ne'

private lemma ball_subset_preimage_of_ball_sub {U : Set E2} {p : E2} {P : E2 ≃L[ℝ] E2} {r : ℝ}
    (hball : Metric.ball 0 r ⊆ (fun y ↦ p + P y) ⁻¹' U) :
    Metric.ball p (r / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1)) ⊆ U := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hy : P.symm (x - p) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa using norm_cle_sub_lt P.symm (u := x - p) (v := 0) (by simpa using hx)
  simpa [Set.mem_preimage, P.apply_symm_apply, add_sub_cancel] using hball hy

private lemma symm_sub_mem_ball_of_mem_ball {p x₀ : E2} {P : E2 ≃L[ℝ] E2} {r : ℝ}
    (hx₀ : x₀ ∈ Metric.ball p (r / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1))) :
    P.symm (x₀ - p) ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right]
  rw [Metric.mem_ball, dist_eq_norm] at hx₀
  simpa using norm_cle_sub_lt P.symm (u := x₀ - p) (v := 0) (by simpa using hx₀)

private lemma add_cle_mem_ball_of_mem_ball {p y₀ : E2} {P : E2 ≃L[ℝ] E2} {r : ℝ}
    (hy₀ : y₀ ∈ Metric.ball 0 (r / (‖(P : E2 →L[ℝ] E2)‖ + 1))) :
    p + P y₀ ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  rw [Metric.mem_ball, dist_zero_right] at hy₀
  simpa [sub_zero] using norm_cle_sub_lt P (u := y₀) (v := 0) (by simpa [sub_zero] using hy₀)

private lemma ball_subset_affine_preimage_of_ball {U : Set E2} {p : E2} {P : E2 ≃L[ℝ] E2} {r : ℝ}
    (hball : Metric.ball p r ⊆ U) :
    Metric.ball 0 (r / (‖(P : E2 →L[ℝ] E2)‖ + 1)) ⊆ (fun y ↦ p + P y) ⁻¹' U :=
  fun _ hy ↦ hball (add_cle_mem_ball_of_mem_ball hy)

private lemma hasDerivWithinAt_conj_affine (P : E2 ≃L[ℝ] E2) (p : E2) {x : ℝ → E2} {d : E2}
    {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt x d s t) :
    HasDerivWithinAt (fun u ↦ P.symm (x u - p)) (P.symm d) s t := by
  have h1 : HasDerivWithinAt (fun u ↦ x u - p) d s t := hd.sub_const p
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
    P.symm.hasFDerivAt.comp_hasDerivWithinAt t h1

private lemma hasDerivWithinAt_unconj_affine (P : E2 ≃L[ℝ] E2) (p : E2) {y : ℝ → E2} {d : E2}
    {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt y d s t) :
    HasDerivWithinAt (fun u ↦ p + P (y u)) (P d) s t := by
  have h1 : HasDerivWithinAt (fun u ↦ P (y u)) (P d) s t := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      P.hasFDerivAt.comp_hasDerivWithinAt t hd
  exact h1.const_add p

/-- Affine conjugation equivalence for local forward ODE trajectories. -/
theorem isLocalForwardODESol_conj_iff {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) {T : ℝ} {x : ℝ → E2} :
    ODE.IsLocalForwardODESol f U (x 0) T x ↔
      ODE.IsLocalForwardODESol (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U)
        (P.symm (x 0 - p)) T (fun t ↦ P.symm (x t - p)) := by
  constructor
  · intro hx
    refine ⟨hx.nonneg, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [Set.mem_preimage, P.apply_symm_apply, add_sub_cancel] using hx.mem_domain ht
    · simpa [P.apply_symm_apply, add_sub_cancel] using
        hasDerivWithinAt_conj_affine P p (hx.hasDerivWithinAt ht)
  · intro hy
    refine ⟨hy.nonneg, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [Set.mem_preimage, P.apply_symm_apply, add_sub_cancel] using hy.mem_domain ht
    · have hdx := hasDerivWithinAt_unconj_affine P p (hy.hasDerivWithinAt ht)
      simpa [P.apply_symm_apply, add_sub_cancel] using hdx

/-- Affine conjugation equivalence for global forward ODE trajectories. -/
theorem isGlobalForwardODESol_conj_iff {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) {x : ℝ → E2} :
    ODE.IsGlobalForwardODESol f U (x 0) x ↔
      ODE.IsGlobalForwardODESol (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U)
        (P.symm (x 0 - p)) (fun t ↦ P.symm (x t - p)) := by
  constructor
  · intro hx
    refine ⟨rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [Set.mem_preimage, P.apply_symm_apply, add_sub_cancel] using hx.mem_domain ht
    · simpa [P.apply_symm_apply, add_sub_cancel] using
        hasDerivWithinAt_conj_affine P p (hx.hasDerivWithinAt ht)
  · intro hy
    refine ⟨rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [Set.mem_preimage, P.apply_symm_apply, add_sub_cancel] using hy.mem_domain ht
    · have hdx := hasDerivWithinAt_unconj_affine P p (hy.hasDerivWithinAt ht)
      simpa [P.apply_symm_apply, add_sub_cancel] using hdx

/-- Pushforward of a global forward ODE trajectory under `y ↦ p + P y`. -/
theorem isGlobalForwardODESol_sub_iff {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) {y : ℝ → E2} :
    ODE.IsGlobalForwardODESol (fun z ↦ P.symm (f (p + P z))) ((fun z ↦ p + P z) ⁻¹' U)
        (y 0) y ↔
      ODE.IsGlobalForwardODESol f U (p + P (y 0)) (fun t ↦ p + P (y t)) := by
  have heq : (fun t ↦ P.symm (p + P (y t) - p)) = y := by
    ext t i; simp
  have h1 := isGlobalForwardODESol_conj_iff (f := f) (U := U) (p := p) P (x := fun t ↦ p + P (y t))
  rw [heq] at h1
  simpa using h1.symm

/-- Affine conjugation invariance of `IsAttractingEquilibrium`. -/
theorem isAttractingEquilibrium_conj_iff {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) :
    IsAttractingEquilibrium (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 ↔
      IsAttractingEquilibrium f U p := by
  constructor
  · rintro ⟨hpU, hfp, hstab, r, hr, hball, hattr⟩
    refine ⟨by simpa [Set.mem_preimage] using hpU, ?_, fun ε hε ↦ ?_, ?_⟩
    · have h0 := congrArg (fun z ↦ P z) hfp
      simpa [P.apply_symm_apply] using h0
    · obtain ⟨δ, hδ, hδstab⟩ := hstab (ε / (‖(P : E2 →L[ℝ] E2)‖ + 1)) (div_pos hε (by positivity))
      refine ⟨δ / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1), div_pos hδ (by positivity),
        fun T hT x hx h0 t ht ↦ ?_⟩
      have hy := (isLocalForwardODESol_conj_iff (p := p) P).mp hx
      have h0y : ‖P.symm (x 0 - p) - 0‖ < δ := by
        rw [sub_zero]
        simpa using norm_cle_sub_lt P.symm (u := x 0 - p) (v := 0) (by simpa using h0)
      have hyt := hδstab T hT (fun s ↦ P.symm (x s - p)) hy h0y t ht
      have hxt := norm_cle_sub_lt P (u := P.symm (x t - p)) (v := 0) (by simpa [sub_zero] using hyt)
      simpa [P.apply_symm_apply] using hxt
    · refine ⟨r / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1), div_pos hr (by positivity),
        ball_subset_preimage_of_ball_sub hball, fun x₀ hx₀ ↦ ?_⟩
      obtain ⟨⟨y, hy_sol⟩, hy_all⟩ := hattr (P.symm (x₀ - p)) (symm_sub_mem_ball_of_mem_ball hx₀)
      refine ⟨⟨fun t ↦ p + P (y t), ?_⟩, fun x hx_sol ↦ ?_⟩
      · have hy0 : ODE.IsGlobalForwardODESol (fun y ↦ P.symm (f (p + P y)))
            ((fun y ↦ p + P y) ⁻¹' U) (y 0) y := hy_sol.apply_zero ▸ hy_sol
        have hsub := (isGlobalForwardODESol_sub_iff (f := f) (U := U) (p := p) P).mp hy0
        simpa [hy_sol.apply_zero, P.apply_symm_apply, add_sub_cancel] using hsub
      · have hx0 : ODE.IsGlobalForwardODESol f U (x 0) x := hx_sol.apply_zero ▸ hx_sol
        have hxy := (isGlobalForwardODESol_conj_iff (p := p) P (x := x)).mp hx0
        rw [hx_sol.apply_zero] at hxy
        obtain ⟨htend, hne⟩ := hy_all (fun t ↦ P.symm (x t - p)) hxy
        refine ⟨?_, fun hx₀_ne t ht ↦ ?_⟩
        · have hlim :
              Filter.Tendsto (fun t ↦ p + P (P.symm (x t - p))) Filter.atTop (𝓝 (p + P 0)) :=
            tendsto_const_nhds.add ((P.continuous.tendsto 0).comp htend)
          simpa [P.apply_symm_apply, add_sub_cancel] using hlim
        · have hy₀_ne : P.symm (x₀ - p) ≠ 0 := fun h ↦
            hx₀_ne (sub_eq_zero.mp (P.symm.map_eq_zero_iff.mp h))
          obtain ⟨hyt, hft⟩ := hne hy₀_ne t ht
          refine ⟨fun hx0 ↦ hyt (by simp [hx0]), fun hf0 ↦ hft ?_⟩
          have heq : p + P (P.symm (x t - p)) = x t := by simp [P.apply_symm_apply]
          dsimp only; rw [heq, hf0, map_zero]
  · rintro ⟨hpU, hfp, hstab, r, hr, hball, hattr⟩
    refine ⟨by simpa [Set.mem_preimage] using hpU, by simp [hfp], fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ, hδ, hδstab⟩ := hstab (ε / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1))
        (div_pos hε (by positivity))
      refine ⟨δ / (‖(P : E2 →L[ℝ] E2)‖ + 1), div_pos hδ (by positivity),
        fun T hT y hy h0 t ht ↦ ?_⟩
      have hx : ODE.IsLocalForwardODESol f U (p + P (y 0)) T (fun s ↦ p + P (y s)) := by
        have hconj := (isLocalForwardODESol_conj_iff (f := f) (U := U) (p := p) P
          (T := T) (x := fun s ↦ p + P (y s))).mpr
        apply hconj
        have heq : (fun s ↦ P.symm (p + P (y s) - p)) = y := by ext s i; simp
        simpa [heq] using hy
      have h0x : ‖(p + P (y 0)) - p‖ < δ := by
        rw [add_sub_cancel_left]
        simpa [sub_zero] using norm_cle_sub_lt P (u := y 0) (v := 0) (by simpa [sub_zero] using h0)
      have hxt := hδstab T hT (fun s ↦ p + P (y s)) hx h0x t ht
      simpa [sub_zero, P.symm_apply_apply] using norm_cle_sub_lt P.symm (u := p + P (y t)) (v := p)
        (by simpa [add_sub_cancel_left] using hxt)
    · refine ⟨r / (‖(P : E2 →L[ℝ] E2)‖ + 1), div_pos hr (by positivity),
        ball_subset_affine_preimage_of_ball hball, fun y₀ hy₀ ↦ ?_⟩
      obtain ⟨⟨x, hx_sol⟩, hx_all⟩ := hattr (p + P y₀) (add_cle_mem_ball_of_mem_ball hy₀)
      refine ⟨⟨fun t ↦ P.symm (x t - p), ?_⟩, fun y hy_sol ↦ ?_⟩
      · have hx0 : ODE.IsGlobalForwardODESol f U (x 0) x := hx_sol.apply_zero ▸ hx_sol
        have hconj := (isGlobalForwardODESol_conj_iff (p := p) P (x := x)).mp hx0
        simpa [hx_sol.apply_zero, add_sub_cancel_left, P.symm_apply_apply] using hconj
      · have hy0 : ODE.IsGlobalForwardODESol (fun y ↦ P.symm (f (p + P y)))
            ((fun y ↦ p + P y) ⁻¹' U) (y 0) y := hy_sol.apply_zero ▸ hy_sol
        have hyx := (isGlobalForwardODESol_sub_iff (f := f) (U := U) (p := p) P).mp hy0
        rw [hy_sol.apply_zero] at hyx
        obtain ⟨htend, hne⟩ := hx_all (fun t ↦ p + P (y t)) hyx
        refine ⟨?_, fun hy₀_ne t ht ↦ ?_⟩
        · have ht_sub : Filter.Tendsto (fun t ↦ (p + P (y t)) - p) Filter.atTop (𝓝 0) := by
            have hsub := htend.sub (tendsto_const_nhds (x := p))
            rwa [sub_self] at hsub
          have hlim :
              Filter.Tendsto (fun t ↦ P.symm ((p + P (y t)) - p)) Filter.atTop (𝓝 0) := by
            have hc := (P.symm.continuous.tendsto 0).comp ht_sub
            rwa [map_zero] at hc
          simpa only [add_sub_cancel_left, P.symm_apply_apply] using hlim
        · have hx₀_ne : p + P y₀ ≠ p := fun h ↦
            hy₀_ne (P.injective (by simpa using add_left_cancel (h.trans (add_zero p).symm)))
          obtain ⟨hxt, hft⟩ := hne hx₀_ne t ht
          refine ⟨fun hy0 ↦ hxt (by simp [hy0]), fun hf0 ↦ hft ?_⟩
          exact P.symm.map_eq_zero_iff.mp hf0

private lemma tendsto_unitDir_comp_cle {P : E2 ≃L[ℝ] E2} {γ : ℝ → E2} {u : E2}
    (hu : ‖u‖ = 1) (htend : Filter.Tendsto (fun t ↦ unitDir (γ t)) Filter.atTop (𝓝 u)) :
    ∃ v : E2, ‖v‖ = 1 ∧ Filter.Tendsto (fun t ↦ unitDir (P (γ t))) Filter.atTop (𝓝 v) := by
  have hPu_ne : P u ≠ 0 := by
    intro h0
    have : u = 0 := P.map_eq_zero_iff.mp h0
    rw [this, norm_zero] at hu
    norm_num at hu
  refine ⟨unitDir (P u), norm_unitDir hPu_ne, ?_⟩
  have hcont : ContinuousAt (fun w : E2 ↦ unitDir (P w)) u := by
    have hP : ContinuousAt (fun w : E2 ↦ P w) u := P.continuous.continuousAt
    have hnorm : ContinuousAt (fun w : E2 ↦ ‖P w‖⁻¹) u := hP.norm.inv₀ (norm_ne_zero_iff.mpr hPu_ne)
    exact hnorm.smul hP
  have hlim : Filter.Tendsto (fun t ↦ unitDir (P (unitDir (γ t)))) Filter.atTop
      (𝓝 (unitDir (P u))) := hcont.tendsto.comp htend
  have hne_ev : ∀ᶠ t in Filter.atTop, γ t ≠ 0 := by
    have : ∀ᶠ t in Filter.atTop, ‖unitDir (γ t)‖ > 1 / 2 :=
      (htend.norm.congr (fun t ↦ rfl)).eventually (lt_mem_nhds (by rw [hu]; norm_num))
    filter_upwards [this] with t ht
    intro h0
    rw [h0, unitDir_def, norm_zero, _root_.inv_zero, zero_smul, norm_zero] at ht
    linarith
  refine hlim.congr' ?_
  filter_upwards [hne_ev] with t ht
  have hgu : P (unitDir (γ t)) = ‖γ t‖⁻¹ • P (γ t) := by
    rw [unitDir_def, map_smul]
  rw [hgu, unitDir_smul_pos (inv_pos.mpr (norm_pos_iff.mpr ht))]

/-- Affine conjugation invariance of `IsAttractingNode`. -/
theorem isAttractingNode_conj_iff {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) :
    IsAttractingNode (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 ↔
      IsAttractingNode f U p := by
  let g : E2 → E2 := fun y ↦ P.symm (f (p + P y))
  let V : Set E2 := (fun y ↦ p + P y) ⁻¹' U
  change IsAttractingNode g V 0 ↔ IsAttractingNode f U p
  rw [isAttractingNode_iff, isAttractingNode_iff, isAttractingEquilibrium_conj_iff P]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, hball, hdir⟩
    refine ⟨r / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1), div_pos hr (by positivity),
      ball_subset_preimage_of_ball_sub hball, fun x₀ hx₀ hx₀_ne x hx_sol ↦ ?_⟩
    have hy₀_ne : P.symm (x₀ - p) ≠ 0 := fun h ↦
      hx₀_ne (sub_eq_zero.mp (P.symm.map_eq_zero_iff.mp h))
    have hy_sol :
        ODE.IsGlobalForwardODESol g V (P.symm (x₀ - p)) (fun t ↦ P.symm (x t - p)) := by
      have hx0 : ODE.IsGlobalForwardODESol f U (x 0) x := hx_sol.apply_zero ▸ hx_sol
      have h := (isGlobalForwardODESol_conj_iff (p := p) P (x := x)).mp hx0
      simpa [hx_sol.apply_zero] using h
    obtain ⟨u, hu_norm, hu_lim⟩ := hdir (P.symm (x₀ - p))
      (symm_sub_mem_ball_of_mem_ball hx₀) hy₀_ne (fun t ↦ P.symm (x t - p)) hy_sol
    have hu_lim' : Filter.Tendsto (fun t ↦ unitDir (P.symm (f (x t)))) Filter.atTop (𝓝 u) := by
      simpa [g, P.apply_symm_apply, add_sub_cancel] using hu_lim
    obtain ⟨v, hv_norm, hv_lim⟩ := tendsto_unitDir_comp_cle (P := P) hu_norm hu_lim'
    refine ⟨v, hv_norm, ?_⟩
    simpa [P.apply_symm_apply] using hv_lim
  · rintro ⟨r, hr, hball, hdir⟩
    refine ⟨r / (‖(P : E2 →L[ℝ] E2)‖ + 1), div_pos hr (by positivity),
      ball_subset_affine_preimage_of_ball hball, fun y₀ hy₀ hy₀_ne y hy_sol ↦ ?_⟩
    have hx₀_ne : p + P y₀ ≠ p := fun h ↦
      hy₀_ne (P.injective (by simpa using add_left_cancel (h.trans (add_zero p).symm)))
    have hx_sol : ODE.IsGlobalForwardODESol f U (p + P y₀) (fun t ↦ p + P (y t)) := by
      have hy0 : ODE.IsGlobalForwardODESol g V (y 0) y := hy_sol.apply_zero ▸ hy_sol
      have h := (isGlobalForwardODESol_sub_iff (f := f) (U := U) (p := p) P).mp hy0
      simpa [hy_sol.apply_zero] using h
    obtain ⟨u, hu_norm, hu_lim⟩ := hdir (p + P y₀)
      (add_cle_mem_ball_of_mem_ball hy₀) hx₀_ne (fun t ↦ p + P (y t)) hx_sol
    exact tendsto_unitDir_comp_cle (P := P.symm) hu_norm hu_lim

/-- Affine conjugation invariance of `IsNode`. -/
theorem isNode_conj_iff {f : E2 → E2} {U : Set E2} {p : E2} (P : E2 ≃L[ℝ] E2) :
    IsNode (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 ↔ IsNode f U p := by
  have hneg : (-fun z ↦ P.symm (f (p + P z))) = (fun y ↦ P.symm ((-f) (p + P y))) := by
    ext y i; simp
  rw [isNode_iff, isNode_iff, isRepellingNode_iff, isRepellingNode_iff, hneg,
    isAttractingNode_conj_iff P, isAttractingNode_conj_iff P]

private lemma isAngleLiftOn_comp_cle {P : E2 ≃L[ℝ] E2} {γ : ℝ → E2} {θ : ℝ → ℝ} {T : ℝ}
    (hθ : IsAngleLiftOn γ θ (Set.Ici T)) :
    ∃ ψ : ℝ → ℝ, IsAngleLiftOn (fun t ↦ P (γ t)) ψ (Set.Ici T) ∧
      (Filter.Tendsto (fun t ↦ |θ t|) Filter.atTop Filter.atTop ↔
        Filter.Tendsto (fun t ↦ |ψ t|) Filter.atTop Filter.atTop) := by
  obtain ⟨α₀, hα₀⟩ := exists_cle_circle_angleLift P
  have hψ : IsAngleLiftOn (fun t ↦ P (γ t)) (fun t ↦ α₀ (θ t)) (Set.Ici T) := by
    refine ⟨(continuousOn_univ.mp hα₀.continuousOn).comp_continuousOn hθ.continuousOn,
      fun t ht ↦ ?_⟩
    have hPne : P (γ t) ≠ 0 := fun h0 ↦ hθ.ne_zero ht (P.map_eq_zero_iff.mp h0)
    refine ⟨hPne, ?_⟩
    let S : ℝ → E2 := fun s ↦ P (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)))
    have hunit_γ : unitDir (γ t) = e2EquivComplex.symm (Complex.exp ((θ t : ℂ) * Complex.I)) := by
      rw [← hθ.exp_eq ht, e2EquivComplex.symm_apply_apply]
    have hγeq : P (γ t) = ‖γ t‖ • S (θ t) := by
      change P (γ t) = ‖γ t‖ • P (e2EquivComplex.symm (Complex.exp ((θ t : ℂ) * Complex.I)))
      rw [← hunit_γ, unitDir_def, map_smul, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hθ.ne_zero ht)), one_smul]
    change e2EquivComplex (unitDir (P (γ t))) = Complex.exp ((α₀ (θ t) : ℂ) * Complex.I)
    rw [hγeq, unitDir_smul_pos (norm_pos_iff.mpr (hθ.ne_zero ht))]
    exact hα₀.exp_eq (Set.mem_univ (θ t))
  have hback : IsAngleLiftOn (fun t ↦ P.symm (P (γ t))) θ (Set.Ici T) := by
    refine ⟨hθ.continuousOn, fun t ht ↦ ?_⟩
    dsimp only
    rw [P.symm_apply_apply]
    exact ⟨hθ.ne_zero ht, hθ.exp_eq ht⟩
  refine ⟨fun t ↦ α₀ (θ t), hψ,
    ⟨fun h ↦ tendsto_abs_angleLift_comp_cle hθ hψ h,
     fun h ↦ tendsto_abs_angleLift_comp_cle hψ hback h⟩⟩

/-- Affine conjugation invariance of `IsAttractingFocus`. -/
theorem isAttractingFocus_conj_iff {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) :
    IsAttractingFocus (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 ↔
      IsAttractingFocus f U p := by
  let g : E2 → E2 := fun y ↦ P.symm (f (p + P y))
  let V : Set E2 := (fun y ↦ p + P y) ⁻¹' U
  change IsAttractingFocus g V 0 ↔ IsAttractingFocus f U p
  rw [isAttractingFocus_iff, isAttractingFocus_iff, isAttractingEquilibrium_conj_iff P]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, hball, hlift⟩
    refine ⟨r / (‖(P.symm : E2 →L[ℝ] E2)‖ + 1), div_pos hr (by positivity),
      ball_subset_preimage_of_ball_sub hball, fun x₀ hx₀ hx₀_ne x hx_sol ↦ ?_⟩
    have hy₀_ne : P.symm (x₀ - p) ≠ 0 := fun h ↦
      hx₀_ne (sub_eq_zero.mp (P.symm.map_eq_zero_iff.mp h))
    have hy_sol :
        ODE.IsGlobalForwardODESol g V (P.symm (x₀ - p)) (fun t ↦ P.symm (x t - p)) := by
      have hx0 : ODE.IsGlobalForwardODESol f U (x 0) x := hx_sol.apply_zero ▸ hx_sol
      have h := (isGlobalForwardODESol_conj_iff (p := p) P (x := x)).mp hx0
      simpa [hx_sol.apply_zero] using h
    obtain ⟨θ, hθ_lift, hθ_tend⟩ := hlift (P.symm (x₀ - p))
      (symm_sub_mem_ball_of_mem_ball hx₀) hy₀_ne (fun t ↦ P.symm (x t - p)) hy_sol
    have hθ_lift' : IsAngleLiftOn (fun t ↦ P.symm (f (x t))) θ (Set.Ici 0) := by
      simpa [g, P.apply_symm_apply, add_sub_cancel] using hθ_lift
    obtain ⟨ψ, hψ_lift, hψ_iff⟩ := isAngleLiftOn_comp_cle (P := P) hθ_lift'
    refine ⟨ψ, ?_, hψ_iff.mp hθ_tend⟩
    simpa [P.apply_symm_apply] using hψ_lift
  · rintro ⟨r, hr, hball, hlift⟩
    refine ⟨r / (‖(P : E2 →L[ℝ] E2)‖ + 1), div_pos hr (by positivity),
      ball_subset_affine_preimage_of_ball hball, fun y₀ hy₀ hy₀_ne y hy_sol ↦ ?_⟩
    have hx₀_ne : p + P y₀ ≠ p := fun h ↦
      hy₀_ne (P.injective (by simpa using add_left_cancel (h.trans (add_zero p).symm)))
    have hx_sol : ODE.IsGlobalForwardODESol f U (p + P y₀) (fun t ↦ p + P (y t)) := by
      have hy0 : ODE.IsGlobalForwardODESol g V (y 0) y := hy_sol.apply_zero ▸ hy_sol
      have h := (isGlobalForwardODESol_sub_iff (f := f) (U := U) (p := p) P).mp hy0
      simpa [hy_sol.apply_zero] using h
    obtain ⟨θ, hθ_lift, hθ_tend⟩ := hlift (p + P y₀)
      (add_cle_mem_ball_of_mem_ball hy₀) hx₀_ne (fun t ↦ p + P (y t)) hx_sol
    obtain ⟨ψ, hψ_lift, hψ_iff⟩ := isAngleLiftOn_comp_cle (P := P.symm) hθ_lift
    exact ⟨ψ, hψ_lift, hψ_iff.mp hθ_tend⟩

/-- Affine conjugation invariance of `IsFocus`. -/
theorem isFocus_conj_iff {f : E2 → E2} {U : Set E2} {p : E2} (P : E2 ≃L[ℝ] E2) :
    IsFocus (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 ↔ IsFocus f U p := by
  have hneg : (-fun z ↦ P.symm (f (p + P z))) = (fun y ↦ P.symm ((-f) (p + P y))) := by
    ext y i; simp
  rw [isFocus_iff, isFocus_iff, isRepellingFocus_iff, isRepellingFocus_iff, hneg,
    isAttractingFocus_conj_iff P, isAttractingFocus_conj_iff P]

private lemma strictMono_of_period_strictMonoOn {φ : ℝ → ℝ} {c : ℝ}
    (hshift : ∀ s, φ (s + 2 * Real.pi) = φ s + c)
    (hloc : StrictMonoOn φ (Set.Icc 0 (2 * Real.pi))) : StrictMono φ := by
  have hshift_nat : ∀ (n : ℕ) (s : ℝ), φ (s + (n : ℝ) * (2 * Real.pi)) = φ s + (n : ℝ) * c := by
    intro n s
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hshift (s + (n : ℝ) * (2 * Real.pi))
      have h2 : s + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          s + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [h2, h1, ih]
      push_cast; ring
  have hshift_int : ∀ (k : ℤ) (s : ℝ), φ (s + (k : ℝ) * (2 * Real.pi)) = φ s + (k : ℝ) * c := by
    intro k s
    cases k with
    | ofNat n => simpa using hshift_nat n s
    | negSucc n =>
      have h1 := hshift_nat (n + 1) (s + (Int.negSucc n : ℝ) * (2 * Real.pi))
      have heq :
          s + (Int.negSucc n : ℝ) * (2 * Real.pi) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = s := by
        push_cast; ring
      rw [heq] at h1
      push_cast at h1 ⊢
      linarith
  have hIcc : ∀ k : ℤ, StrictMonoOn φ
      (Set.Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) := by
    intro k x hx y hy hxy
    have hlt := hloc
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith : x - (k : ℝ) * (2 * Real.pi) < y - (k : ℝ) * (2 * Real.pi))
    have hkx : φ x = φ (x - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * c := by
      simpa [sub_add_cancel] using hshift_int k (x - (k : ℝ) * (2 * Real.pi))
    have hky : φ y = φ (y - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * c := by
      simpa [sub_add_cancel] using hshift_int k (y - (k : ℝ) * (2 * Real.pi))
    linarith
  have hstep : ∀ (n : ℕ) (k : ℤ) {a b : ℝ},
      (k : ℝ) * (2 * Real.pi) ≤ a → a < b → b ≤ ((k : ℝ) + (n : ℝ) + 1) * (2 * Real.pi) →
      φ a < φ b := by
    intro n
    induction n with
    | zero =>
      intro k a b ha hab hb
      simp only [Nat.cast_zero, add_zero] at hb
      exact hIcc k ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
    | succ n ih =>
      intro k a b ha hab hb
      let mid : ℝ := ((k : ℝ) + 1) * (2 * Real.pi)
      by_cases h1 : b ≤ mid
      · exact hIcc k ⟨ha, hab.le.trans h1⟩ ⟨ha.trans hab.le, h1⟩ hab
      · push Not at h1
        by_cases ham : a < mid
        · have hleft : φ a < φ mid :=
            hIcc k ⟨ha, ham.le⟩ ⟨by dsimp [mid]; linarith [Real.pi_pos], le_rfl⟩ ham
          have hright : φ mid < φ b := by
            apply ih (k + 1) (by dsimp [mid]; push_cast; exact le_rfl) h1
            push_cast at hb ⊢; linarith
          exact hleft.trans hright
        · have hle_m : mid ≤ a := not_lt.mp ham
          apply ih (k + 1) (by dsimp [mid] at hle_m ⊢; push_cast; linarith) hab
          push_cast at hb ⊢; linarith
  intro a b hab
  let ka : ℤ := ⌊a / (2 * Real.pi)⌋
  let kb : ℤ := ⌊b / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have ha : (ka : ℝ) * (2 * Real.pi) ≤ a := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hb_lt : b < ((kb : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hka_le : ka ≤ kb := Int.floor_mono (div_le_div_of_nonneg_right hab.le h2pi.le)
  let n : ℕ := (kb - ka).toNat
  have hn : (ka : ℝ) + (n : ℝ) = (kb : ℝ) := by
    have hnn : 0 ≤ kb - ka := sub_nonneg.mpr hka_le
    have : (n : ℤ) = kb - ka := Int.toNat_of_nonneg hnn
    exact_mod_cast show ka + (n : ℤ) = kb by omega
  have hb : b ≤ ((ka : ℝ) + (n : ℝ) + 1) * (2 * Real.pi) := by
    rw [hn]; exact hb_lt.le
  exact hstep n ka ha hab hb

private lemma cle_circle_angleLift_strictMono_or_strictAnti (P : E2 ≃L[ℝ] E2) :
    ∃ φ : ℝ → ℝ,
      IsAngleLiftOn (fun s ↦ P (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I))))
        φ Set.univ ∧
      ((∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ StrictMono φ ∨
       (∀ s : ℝ, φ (s + 2 * Real.pi) = φ s - 2 * Real.pi) ∧ StrictAnti φ) := by
  obtain ⟨φ, hφ⟩ := exists_cle_circle_angleLift P
  let S : ℝ → E2 := fun s ↦ P (e2EquivComplex.symm (Complex.exp ((s : ℂ) * Complex.I)))
  have hS_ne : ∀ s, S s ≠ 0 := fun s ↦ hφ.ne_zero (Set.mem_univ s)
  have hS_inj_Ico : ∀ a : ℝ, Set.InjOn (fun s ↦ unitDir (S s)) (Set.Ico a (a + 2 * Real.pi)) := by
    intro a s₁ hs₁ s₂ hs₂ hEq
    have hsmul : ‖S s₁‖ • unitDir (S s₁) = ‖S s₁‖ • unitDir (S s₂) := congrArg (‖S s₁‖ • ·) hEq
    rw [unitDir_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hS_ne s₁)), one_smul] at hsmul
    let c : ℝ := ‖S s₁‖ * ‖S s₂‖⁻¹
    have hc : 0 < c := mul_pos (norm_pos_iff.mpr (hS_ne s₁))
      (inv_pos.mpr (norm_pos_iff.mpr (hS_ne s₂)))
    have hS_eq : S s₁ = c • S s₂ := by
      simpa [c, unitDir_def, smul_smul, mul_assoc] using hsmul
    have hP_eq : P (e2EquivComplex.symm (Complex.exp ((s₁ : ℂ) * Complex.I))) =
        P (c • e2EquivComplex.symm (Complex.exp ((s₂ : ℂ) * Complex.I))) := by
      simpa [S, map_smul] using hS_eq
    have he2_eq : e2EquivComplex.symm (Complex.exp ((s₁ : ℂ) * Complex.I)) =
        c • e2EquivComplex.symm (Complex.exp ((s₂ : ℂ) * Complex.I)) := P.injective hP_eq
    have hnorm1 : ‖e2EquivComplex.symm (Complex.exp ((s₁ : ℂ) * Complex.I))‖ = 1 := by
      rw [e2EquivComplex.symm.norm_map]; exact Complex.norm_exp_ofReal_mul_I s₁
    have hnorm2 : ‖e2EquivComplex.symm (Complex.exp ((s₂ : ℂ) * Complex.I))‖ = 1 := by
      rw [e2EquivComplex.symm.norm_map]; exact Complex.norm_exp_ofReal_mul_I s₂
    have hc1 : c = 1 := by
      have hnorm := congrArg norm he2_eq
      rw [norm_smul, Real.norm_of_nonneg hc.le, hnorm1, hnorm2, mul_one] at hnorm
      exact hnorm.symm
    rw [hc1, one_smul] at he2_eq
    have hexp : Complex.exp ((s₁ : ℂ) * Complex.I) = Complex.exp ((s₂ : ℂ) * Complex.I) :=
      e2EquivComplex.symm.injective he2_eq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : s₁ = s₂ + (k : ℝ) * (2 * Real.pi) := by
      have h := congrArg (fun w : ℂ ↦ Complex.re (w / Complex.I)) hk
      simpa [mul_div_cancel_right₀ _ Complex.I_ne_zero, mul_assoc] using h
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hk_lt1 : (k : ℝ) < 1 := by
      have hlt : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hs₁.2, hs₂.1]
      exact (mul_lt_iff_lt_one_left h2pi).mp hlt
    have hk_gt_neg1 : (-1 : ℝ) < k := by
      have hlt : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hs₁.1, hs₂.2]
      nlinarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk_lt1
      have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt_neg1
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real
    exact hk_real
  have hshift_const : ∃ m : ℤ, ∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + (m : ℝ) * (2 * Real.pi) := by
    have hu : Continuous (fun s : ℝ ↦ (φ s : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuousOn_univ.mp hφ.continuousOn)).mul continuous_const
    have hv : Continuous (fun s : ℝ ↦ (φ (s + 2 * Real.pi) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((continuousOn_univ.mp hφ.continuousOn).comp (continuous_id.add continuous_const))).mul
        continuous_const
    have hexp : ∀ s : ℝ, Complex.exp ((φ s : ℂ) * Complex.I) =
        Complex.exp ((φ (s + 2 * Real.pi) : ℂ) * Complex.I) := fun s ↦ by
      rw [← hφ.exp_eq (Set.mem_univ s), ← hφ.exp_eq (Set.mem_univ (s + 2 * Real.pi))]
      congr 2
      simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    obtain ⟨m, hm⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hu hv hexp
    refine ⟨m, fun s ↦ ?_⟩
    have him := congrArg Complex.im (hm s)
    simpa [mul_assoc] using him
  obtain ⟨m, hm⟩ := hshift_const
  have hφ_inj_Ico : ∀ a : ℝ, Set.InjOn φ (Set.Ico a (a + 2 * Real.pi)) := by
    intro a s₁ hs₁ s₂ hs₂ hφ_eq
    apply hS_inj_Ico a hs₁ hs₂
    have he1 := hφ.exp_eq (Set.mem_univ s₁)
    have he2 := hφ.exp_eq (Set.mem_univ s₂)
    rw [hφ_eq, ← he2] at he1
    exact e2EquivComplex.injective he1
  have hφ_inj_Icc_pi : ∀ a : ℝ, Set.InjOn φ (Set.Icc a (a + Real.pi)) := fun a ↦
    (hφ_inj_Ico a).mono fun s (hs : a ≤ s ∧ s ≤ a + Real.pi) ↦
      (⟨hs.1, lt_of_le_of_lt hs.2 (by linarith [Real.pi_pos])⟩ :
        s ∈ Set.Ico a (a + 2 * Real.pi))
  have hφ_Icc_mono : ∀ a : ℝ,
      StrictMonoOn φ (Set.Icc a (a + Real.pi)) ∨ StrictAntiOn φ (Set.Icc a (a + Real.pi)) :=
    fun a ↦ ((continuousOn_univ.mp hφ.continuousOn).continuousOn).strictMonoOn_of_injOn_Icc'
      (by linarith [Real.pi_pos]) (hφ_inj_Icc_pi a)
  have hsame_shift : ∀ a : ℝ,
      (StrictMonoOn φ (Set.Icc a (a + Real.pi)) →
        StrictMonoOn φ (Set.Icc (a + Real.pi / 2) (a + Real.pi / 2 + Real.pi))) ∧
      (StrictAntiOn φ (Set.Icc a (a + Real.pi)) →
        StrictAntiOn φ (Set.Icc (a + Real.pi / 2) (a + Real.pi / 2 + Real.pi))) := by
    intro a
    have ha_half := hφ_Icc_mono (a + Real.pi / 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · intro hma
      rcases ha_half with hm_h | ha_h
      · exact hm_h
      · have h1 := hma (a := a + Real.pi / 2) (b := a + Real.pi)
          ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        have h2 := ha_h (a := a + Real.pi / 2) (b := a + Real.pi)
          ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
    · intro haa
      rcases ha_half with hm_h | ha_h
      · have h1 := haa (a := a + Real.pi / 2) (b := a + Real.pi)
          ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        have h2 := hm_h (a := a + Real.pi / 2) (b := a + Real.pi)
          ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      · exact ha_h
  have h0_2pi :
      StrictMonoOn φ (Set.Icc 0 (2 * Real.pi)) ∨ StrictAntiOn φ (Set.Icc 0 (2 * Real.pi)) := by
    rcases hφ_Icc_mono 0 with hm0 | ha0
    · left
      have hm1 : StrictMonoOn φ (Set.Icc (Real.pi / 2) (Real.pi / 2 + Real.pi)) := by
        simpa [zero_add] using (hsame_shift 0).1 hm0
      have hm2 := (hsame_shift (Real.pi / 2)).1 hm1
      have hm0' : StrictMonoOn φ (Set.Icc 0 Real.pi) := by simpa [zero_add] using hm0
      intro x hx y hy hxy
      by_cases h1 : y ≤ Real.pi
      · exact hm0' ⟨hx.1, hxy.le.trans h1⟩ ⟨hx.1.trans hxy.le, h1⟩ hxy
      · by_cases h2 : Real.pi ≤ x
        · exact hm2 ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ hxy
        · have hlt_pi : x < Real.pi := by linarith
          have hpi_lt : Real.pi < y := by linarith
          exact (hm0' ⟨hx.1, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi).trans
            (hm2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [hy.2]⟩ hpi_lt)
    · right
      have ha1 : StrictAntiOn φ (Set.Icc (Real.pi / 2) (Real.pi / 2 + Real.pi)) := by
        simpa [zero_add] using (hsame_shift 0).2 ha0
      have ha2 := (hsame_shift (Real.pi / 2)).2 ha1
      have ha0' : StrictAntiOn φ (Set.Icc 0 Real.pi) := by simpa [zero_add] using ha0
      intro x hx y hy hxy
      by_cases h1 : y ≤ Real.pi
      · exact ha0' ⟨hx.1, hxy.le.trans h1⟩ ⟨hx.1.trans hxy.le, h1⟩ hxy
      · by_cases h2 : Real.pi ≤ x
        · exact ha2 ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ hxy
        · have hlt_pi : x < Real.pi := by linarith
          have hpi_lt : Real.pi < y := by linarith
          exact (ha2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [hy.2]⟩ hpi_lt).trans
            (ha0' ⟨hx.1, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi)
  have hcont_2pi : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) :=
    (continuousOn_univ.mp hφ.continuousOn).continuousOn
  have hm_eq : m = 1 ∨ m = -1 := by
    rcases h0_2pi with hmono | hanti
    · left
      have hpos : φ 0 < φ (2 * Real.pi) :=
        hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
      have hm_ge1 : 1 ≤ m := by
        have hm_pos : (0 : ℝ) < m := by
          have := hm 0; rw [zero_add] at this
          nlinarith [Real.pi_pos]
        have hm_gt0 : 0 < m := by exact_mod_cast hm_pos
        omega
      by_contra hne
      have hm_ge2 : 2 ≤ m := by omega
      have htarget : φ 0 + 2 * Real.pi ∈ Set.Icc (φ 0) (φ (2 * Real.pi)) := by
        have h2p : φ (2 * Real.pi) = φ 0 + (m : ℝ) * (2 * Real.pi) := by simpa using hm 0
        have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
        exact ⟨by linarith [Real.pi_pos], by rw [h2p]; nlinarith [Real.pi_pos]⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by positivity) hcont_2pi htarget
      have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h ↦ by
        rw [← h] at ht_eq; linarith [Real.pi_pos]
      have ht_lt : t < 2 * Real.pi := lt_of_le_of_ne ht_mem.2 fun h ↦ by
        have h2p : φ (2 * Real.pi) = φ 0 + (m : ℝ) * (2 * Real.pi) := by simpa using hm 0
        have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
        rw [h, h2p] at ht_eq
        nlinarith [Real.pi_pos]
      have hS_eq : unitDir (S t) = unitDir (S 0) := by
        apply e2EquivComplex.injective
        rw [hφ.exp_eq (Set.mem_univ t), hφ.exp_eq (Set.mem_univ 0), ht_eq,
          Complex.ofReal_add, add_mul, Complex.exp_add,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
      have ht0 := hS_inj_Ico 0 ⟨ht_pos.le, by linarith⟩ ⟨le_rfl, by positivity⟩ hS_eq
      linarith
    · right
      have hneg : φ (2 * Real.pi) < φ 0 :=
        hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
      have hm_le_neg1 : m ≤ -1 := by
        have hm_neg : (m : ℝ) < 0 := by
          have := hm 0; rw [zero_add] at this
          nlinarith [Real.pi_pos]
        have hm_lt0 : m < 0 := by exact_mod_cast hm_neg
        omega
      by_contra hne
      have hm_le_neg2 : m ≤ -2 := by omega
      have htarget : φ 0 - 2 * Real.pi ∈ Set.Icc (φ (2 * Real.pi)) (φ 0) := by
        have h2p : φ (2 * Real.pi) = φ 0 + (m : ℝ) * (2 * Real.pi) := by simpa using hm 0
        have hmR : (m : ℝ) ≤ -2 := by exact_mod_cast hm_le_neg2
        exact ⟨by rw [h2p]; nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' (by positivity) hcont_2pi htarget
      have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h ↦ by
        rw [← h] at ht_eq; linarith [Real.pi_pos]
      have ht_lt : t < 2 * Real.pi := lt_of_le_of_ne ht_mem.2 fun h ↦ by
        have h2p : φ (2 * Real.pi) = φ 0 + (m : ℝ) * (2 * Real.pi) := by simpa using hm 0
        have hmR : (m : ℝ) ≤ -2 := by exact_mod_cast hm_le_neg2
        rw [h, h2p] at ht_eq
        nlinarith [Real.pi_pos]
      have hS_eq : unitDir (S t) = unitDir (S 0) := by
        apply e2EquivComplex.injective
        rw [hφ.exp_eq (Set.mem_univ t), hφ.exp_eq (Set.mem_univ 0), ht_eq,
          Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, div_one]
      have ht0 := hS_inj_Ico 0 ⟨ht_pos.le, by linarith⟩ ⟨le_rfl, by positivity⟩ hS_eq
      linarith
  refine ⟨φ, hφ, ?_⟩
  rcases hm_eq with rfl | rfl
  · left
    have hshift1 : ∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi := fun s ↦ by
      simpa using hm s
    refine ⟨hshift1, strictMono_of_period_strictMonoOn hshift1 ?_⟩
    rcases h0_2pi with hmono | hanti
    · exact hmono
    · have hlt := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
      have h2p : φ (2 * Real.pi) = φ 0 + 2 * Real.pi := by simpa using hshift1 0
      linarith [Real.pi_pos]
  · right
    have hshift1 : ∀ s : ℝ, φ (s + 2 * Real.pi) = φ s - 2 * Real.pi := fun s ↦ by
      have := hm s; push_cast at this; linarith
    refine ⟨hshift1, ?_⟩
    have hneg_shift : ∀ s : ℝ, (-φ) (s + 2 * Real.pi) = (-φ) s + 2 * Real.pi := fun s ↦ by
      simp [hshift1 s]; ring
    have hneg_mono : StrictMono (-φ) :=
      strictMono_of_period_strictMonoOn hneg_shift <| by
        rcases h0_2pi with hmono | hanti
        · have hlt := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
          have h2p : φ (2 * Real.pi) = φ 0 - 2 * Real.pi := by simpa using hshift1 0
          linarith [Real.pi_pos]
        · intro x hx y hy hxy
          exact neg_lt_neg (hanti hx hy hxy)
    exact fun x y hxy ↦ neg_lt_neg_iff.mp (hneg_mono hxy)

private lemma isSaddle_conj_of {f : E2 → E2} {U : Set E2} {p : E2}
    (P : E2 ≃L[ℝ] E2) (hf : IsSaddle f U p) :
    IsSaddle (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 := by
  let g : E2 → E2 := fun y ↦ P.symm (f (p + P y))
  let V : Set E2 := (fun y ↦ p + P y) ⁻¹' U
  rcases hf with ⟨hpU, hfp, xIn₀, xIn₁, xOut₀, xOut₁, α₀, β₀, α₁, β₁,
    h1, h2, h3, h4, hsI₀, hsI₁, hsO₀, hsO₁, hnI₀, hnI₁, hnO₀, hnO₁,
    htI₀, htI₁, htO₀, htO₁, haI₀, haO₀, haI₁, haO₁⟩
  obtain ⟨φ, hφ_lift, hφ_dir⟩ := cle_circle_angleLift_strictMono_or_strictAnti P.symm
  have htransfer : ∀ {x : ℝ → E2} {θ : ℝ},
      (∀ t ≥ 0, x t ≠ p) →
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (x t - p)))
        Filter.atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) →
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (P.symm (x t - p) - 0)))
        Filter.atTop (𝓝 (Complex.exp ((φ θ : ℂ) * Complex.I))) := by
    intro x θ hxne hlim
    have hcont : ContinuousAt (fun u : E2 ↦ e2EquivComplex (unitDir (P.symm u)))
        (e2EquivComplex.symm (Complex.exp ((θ : ℂ) * Complex.I))) := by
      let u₀ : E2 := e2EquivComplex.symm (Complex.exp ((θ : ℂ) * Complex.I))
      have hPu0 : P.symm u₀ ≠ 0 := fun h0 ↦ by
        have hu0 : u₀ = 0 := P.symm.map_eq_zero_iff.mp h0
        have h1 : Complex.exp ((θ : ℂ) * Complex.I) = 0 :=
          e2EquivComplex.symm.map_eq_zero_iff.mp hu0
        exact Complex.exp_ne_zero _ h1
      have hP : ContinuousAt (fun u : E2 ↦ P.symm u) u₀ := P.symm.continuous.continuousAt
      have hn : ContinuousAt (fun u : E2 ↦ ‖P.symm u‖⁻¹) u₀ :=
        hP.norm.inv₀ (norm_ne_zero_iff.mpr hPu0)
      exact e2EquivComplex.continuous.continuousAt.comp (hn.smul hP)
    have hlim' : Filter.Tendsto (fun t ↦ unitDir (x t - p)) Filter.atTop
        (𝓝 (e2EquivComplex.symm (Complex.exp ((θ : ℂ) * Complex.I)))) := by
      have hc := (e2EquivComplex.symm.continuous.tendsto _).comp hlim
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hc
    have hcomp := hcont.tendsto.comp hlim'
    have hcongr : (fun t ↦ e2EquivComplex (unitDir (P.symm (x t - p) - 0))) =ᶠ[Filter.atTop]
        (fun t ↦ e2EquivComplex (unitDir (P.symm (unitDir (x t - p))))) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [sub_zero, unitDir_def (x t - p), map_smul,
        unitDir_smul_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hxne t ht))))]
    have hcomp' := hcomp.congr' hcongr.symm
    rwa [← hφ_lift.exp_eq (Set.mem_univ θ)]
  have hg_sol : ∀ {x : ℝ → E2}, ODE.IsGlobalForwardODESol f U (x 0) x →
      ODE.IsGlobalForwardODESol g V (P.symm (x 0 - p)) (fun t ↦ P.symm (x t - p)) :=
    fun {x} hx ↦ (isGlobalForwardODESol_conj_iff (p := p) P (x := x)).mp hx
  have hg_neg_sol : ∀ {x : ℝ → E2}, ODE.IsGlobalForwardODESol (-f) U (x 0) x →
      ODE.IsGlobalForwardODESol (-g) V (P.symm (x 0 - p)) (fun t ↦ P.symm (x t - p)) := by
    intro x hx
    have h := (isGlobalForwardODESol_conj_iff (f := -f) (p := p) P (x := x)).mp hx
    have hfeq : (fun y ↦ P.symm ((-f) (p + P y))) = -g := by ext y i; simp [g]
    rwa [hfeq] at h
  have hne_transfer : ∀ {x : ℝ → E2},
      (∀ t ≥ 0, x t ≠ p ∧ f (x t) ≠ 0) →
      ∀ t ≥ 0, P.symm (x t - p) ≠ 0 ∧ g (P.symm (x t - p)) ≠ 0 := fun {x} h t ht ↦ by
    refine ⟨fun h0 ↦ (h t ht).1 (sub_eq_zero.mp (P.symm.map_eq_zero_iff.mp h0)), fun h0 ↦ ?_⟩
    have h0' : P.symm (f (p + P (P.symm (x t - p)))) = 0 := h0
    rw [P.apply_symm_apply, add_sub_cancel] at h0'
    exact (h t ht).2 (P.symm.map_eq_zero_iff.mp h0')
  have htend_transfer : ∀ {x : ℝ → E2},
      Filter.Tendsto x Filter.atTop (𝓝 p) →
      Filter.Tendsto (fun t ↦ P.symm (x t - p)) Filter.atTop (𝓝 0) := fun {x} h ↦ by
    have h1 : Filter.Tendsto (fun t ↦ x t - p) Filter.atTop (𝓝 0) := by
      have hsub := h.sub (tendsto_const_nhds (x := p))
      rwa [sub_self] at hsub
    have h2 := (P.symm.continuous.tendsto 0).comp h1
    rwa [map_zero] at h2
  refine ⟨by simpa [V, Set.mem_preimage] using hpU, by simp [hfp], ?_⟩
  rcases hφ_dir with ⟨hshift, hmono⟩ | ⟨hshift, hanti⟩
  · refine ⟨fun t ↦ P.symm (xIn₀ t - p), fun t ↦ P.symm (xIn₁ t - p),
      fun t ↦ P.symm (xOut₀ t - p), fun t ↦ P.symm (xOut₁ t - p),
      φ α₀, φ β₀, φ α₁, φ β₁,
      hmono h1, hmono h2, hmono h3, by rw [← hshift α₀]; exact hmono h4,
      hg_sol hsI₀, hg_sol hsI₁, hg_neg_sol hsO₀, hg_neg_sol hsO₁,
      hne_transfer hnI₀, hne_transfer hnI₁, hne_transfer hnO₀, hne_transfer hnO₁,
      htend_transfer htI₀, htend_transfer htI₁, htend_transfer htO₀, htend_transfer htO₁,
      htransfer (fun t ht ↦ (hnI₀ t ht).1) haI₀,
      htransfer (fun t ht ↦ (hnO₀ t ht).1) haO₀,
      htransfer (fun t ht ↦ (hnI₁ t ht).1) haI₁,
      htransfer (fun t ht ↦ (hnO₁ t ht).1) haO₁⟩
  · refine ⟨fun t ↦ P.symm (xIn₀ t - p), fun t ↦ P.symm (xIn₁ t - p),
      fun t ↦ P.symm (xOut₁ t - p), fun t ↦ P.symm (xOut₀ t - p),
      φ α₀ - 2 * Real.pi, φ β₁, φ α₁, φ β₀,
      by rw [← hshift α₀]; exact hanti h4, hanti h3, hanti h2, by linarith [hanti h1],
      hg_sol hsI₀, hg_sol hsI₁, hg_neg_sol hsO₁, hg_neg_sol hsO₀,
      hne_transfer hnI₀, hne_transfer hnI₁, hne_transfer hnO₁, hne_transfer hnO₀,
      htend_transfer htI₀, htend_transfer htI₁, htend_transfer htO₁, htend_transfer htO₀,
      ?_,
      htransfer (fun t ht ↦ (hnO₁ t ht).1) haO₁,
      htransfer (fun t ht ↦ (hnI₁ t ht).1) haI₁,
      htransfer (fun t ht ↦ (hnO₀ t ht).1) haO₀⟩
    have hlim := htransfer (fun t ht ↦ (hnI₀ t ht).1) haI₀
    rwa [show Complex.exp (((φ α₀ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((φ α₀ : ℂ) * Complex.I) by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, div_one]]

private lemma isSaddle_of_shift {f : E2 → E2} {U : Set E2} {p : E2}
    (hf : IsSaddle (fun x ↦ f (p + x)) ((fun x ↦ p + x) ⁻¹' U) 0) :
    IsSaddle f U p := by
  rcases hf with ⟨hpU, hfp, yIn₀, yIn₁, yOut₀, yOut₁, α₀, β₀, α₁, β₁,
    h1, h2, h3, h4, hsI₀, hsI₁, hsO₀, hsO₁, hnI₀, hnI₁, hnO₀, hnO₁,
    htI₀, htI₁, htO₀, htO₁, haI₀, haO₀, haI₁, haO₁⟩
  let I : E2 ≃L[ℝ] E2 := ContinuousLinearEquiv.refl ℝ E2
  have hsol : ∀ {y : ℝ → E2},
      ODE.IsGlobalForwardODESol (fun x ↦ f (p + x)) ((fun x ↦ p + x) ⁻¹' U) (y 0) y →
      ODE.IsGlobalForwardODESol f U ((fun t ↦ p + y t) 0) (fun t ↦ p + y t) := by
    intro y hy
    have h := (isGlobalForwardODESol_sub_iff (f := f) (U := U) (p := p) I).mp hy
    simpa only [I, ContinuousLinearEquiv.refl_apply] using h
  have hneg_sol : ∀ {y : ℝ → E2},
      ODE.IsGlobalForwardODESol (-fun x ↦ f (p + x)) ((fun x ↦ p + x) ⁻¹' U) (y 0) y →
      ODE.IsGlobalForwardODESol (-f) U ((fun t ↦ p + y t) 0) (fun t ↦ p + y t) := by
    intro y hy
    have h := (isGlobalForwardODESol_sub_iff (f := -f) (U := U) (p := p) I).mp hy
    simpa only [I, ContinuousLinearEquiv.refl_apply] using h
  have hne : ∀ {y : ℝ → E2}, (∀ t ≥ 0, y t ≠ 0 ∧ f (p + y t) ≠ 0) →
      ∀ t ≥ 0, p + y t ≠ p ∧ f (p + y t) ≠ 0 := fun {y} hy t ht ↦
    ⟨fun h0 ↦ (hy t ht).1 (add_left_cancel (h0.trans (add_zero p).symm)), (hy t ht).2⟩
  have htend : ∀ {y : ℝ → E2}, Filter.Tendsto y Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun t ↦ p + y t) Filter.atTop (𝓝 p) := fun {y} hy ↦ by
    simpa only [add_zero] using tendsto_const_nhds.add hy
  have hang : ∀ {y : ℝ → E2} {θ : ℝ},
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (y t - 0)))
        Filter.atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) →
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir ((p + y t) - p)))
        Filter.atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) := fun {y θ} hy ↦ by
    simpa only [add_sub_cancel_left, sub_zero] using hy
  refine ⟨by simpa [Set.mem_preimage] using hpU, by simpa using hfp,
    fun t ↦ p + yIn₀ t, fun t ↦ p + yIn₁ t, fun t ↦ p + yOut₀ t, fun t ↦ p + yOut₁ t,
    α₀, β₀, α₁, β₁, h1, h2, h3, h4,
    hsol hsI₀, hsol hsI₁, hneg_sol hsO₀, hneg_sol hsO₁,
    hne hnI₀, hne hnI₁, hne hnO₀, hne hnO₁,
    htend htI₀, htend htI₁, htend htO₀, htend htO₁,
    hang haI₀, hang haO₀, hang haI₁, hang haO₁⟩

/-- Affine conjugation invariance of `IsSaddle`. -/
theorem isSaddle_conj_iff {f : E2 → E2} {U : Set E2} {p : E2} (P : E2 ≃L[ℝ] E2) :
    IsSaddle (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 ↔ IsSaddle f U p := by
  refine ⟨fun hg ↦ ?_, isSaddle_conj_of P⟩
  have h1 := isSaddle_conj_of P.symm hg
  have h2 : (fun y ↦ P.symm.symm (P.symm (f (p + P (0 + P.symm y))))) =
      (fun x ↦ f (p + x)) := by
    ext x i; simp
  have h3 : (fun y ↦ (0 : E2) + P.symm y) ⁻¹' ((fun y ↦ p + P y) ⁻¹' U) =
      (fun x ↦ p + x) ⁻¹' U := by
    ext x; simp [Set.mem_preimage]
  rw [h2, h3] at h1
  exact isSaddle_of_shift h1

/-! ### 2. `2 × 2` Matrix Conjugation and Real Normal Forms -/

/-- Conjugation of `Matrix.toEuclideanCLM J` by `Matrix.toEuclideanCLE P` equals `P⁻¹ * J * P`. -/
theorem toEuclideanCLE_conj_toEuclideanCLM {P J : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0) :
    ((Matrix.toEuclideanCLE P hP).symm : E2 →L[ℝ] E2).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) J).comp (Matrix.toEuclideanCLE P hP : E2 →L[ℝ] E2)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (P⁻¹ * J * P) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Jacobian matrix at `0` of the affine-conjugated vector field `y ↦ P⁻¹ f(p + P y)`. -/
theorem jacobianMatrix_conj {f : E2 → E2} {U : Set E2} {p : E2}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0) :
    jacobianMatrix
        (fun y ↦ (Matrix.toEuclideanCLE P hP).symm (f (p + Matrix.toEuclideanCLE P hP y))) 0 =
      P⁻¹ * jacobianMatrix f p * P := by
  let Pe := Matrix.toEuclideanCLE P hP
  have hdiff : DifferentiableAt ℝ f p :=
    ((hf p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y ↦ Pe.symm (f (p + Pe y)))
      ((Pe.symm : E2 →L[ℝ] E2).comp ((fderiv ℝ f p).comp (Pe : E2 →L[ℝ] E2))) 0 := by
    have haff : HasFDerivAt (fun y : E2 ↦ p + Pe y) (Pe : E2 →L[ℝ] E2) 0 :=
      Pe.hasFDerivAt.const_add p
    have hf' : HasFDerivAt f (fderiv ℝ f p) (p + Pe 0) := by
      simpa using hdiff.hasFDerivAt
    exact Pe.symm.hasFDerivAt.comp 0 (hf'.comp 0 haff)
  rw [jacobianMatrix_def, hd.fderiv, ← toEuclideanCLM_jacobianMatrix f p,
    toEuclideanCLE_conj_toEuclideanCLM hP]
  simp

/-- Affine conjugation invariance of `IsC1AlphaAt`. -/
theorem isC1AlphaAt_conj {f : E2 → E2} {U : Set E2} {p : E2} {α : ℝ}
    (hf : IsC1AlphaAt f U p α) (P : E2 ≃L[ℝ] E2) :
    IsC1AlphaAt (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) 0 α := by
  rcases hf with ⟨hc1, r, hr, hball, C, hC⟩
  have haff_cd : ContDiff ℝ 1 (fun y : E2 ↦ p + P y) :=
    contDiff_const.add (P : E2 →L[ℝ] E2).contDiff
  have hg_c1 : ContDiffOn ℝ 1 (fun y ↦ P.symm (f (p + P y))) ((fun y ↦ p + P y) ⁻¹' U) :=
    (P.symm : E2 →L[ℝ] E2).contDiff.comp_contDiffOn
      (hc1.comp haff_cd.contDiffOn (Set.mapsTo_preimage _ U))
  let r' : ℝ := r / (‖(P : E2 →L[ℝ] E2)‖ + 1)
  have hr' : 0 < r' := div_pos hr (by positivity)
  have hsub' : Metric.ball 0 r' ⊆ (fun y ↦ p + P y) ⁻¹' U := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [sub_zero] using norm_cle_sub_lt P (u := y) (v := 0) (by simpa [sub_zero] using hy))
  have hC_hold : ∃ C' : ℝ≥0,
      HolderOnWith C' α.toNNReal (fderiv ℝ (fun y ↦ P.symm (f (p + P y)))) (Metric.ball 0 r') := by
    let KP : ℝ≥0 := ‖(P : E2 →L[ℝ] E2)‖₊
    let KPinv : ℝ≥0 := ‖(P.symm : E2 →L[ℝ] E2)‖₊
    let KPα : ℝ≥0 := ⟨(KP : ℝ) ^ (α.toNNReal : ℝ), Real.rpow_nonneg KP.2 _⟩
    refine ⟨KPinv * C * KPα * KP,
      HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hx_ball : p + P x ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [Metric.mem_ball, dist_zero_right] at hx
      simpa [sub_zero] using norm_cle_sub_lt P (u := x) (v := 0) (by simpa [sub_zero] using hx)
    have hy_ball : p + P y ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [Metric.mem_ball, dist_zero_right] at hy
      simpa [sub_zero] using norm_cle_sub_lt P (u := y) (v := 0) (by simpa [sub_zero] using hy)
    have hdiff_x : DifferentiableAt ℝ f (p + P x) :=
      ((hc1 (p + P x) (hball hx_ball)).contDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball) hball)).differentiableAt
        one_ne_zero
    have hdiff_y : DifferentiableAt ℝ f (p + P y) :=
      ((hc1 (p + P y) (hball hy_ball)).contDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy_ball) hball)).differentiableAt
        one_ne_zero
    have hfx : fderiv ℝ (fun z ↦ P.symm (f (p + P z))) x =
        (P.symm : E2 →L[ℝ] E2).comp ((fderiv ℝ f (p + P x)).comp (P : E2 →L[ℝ] E2)) :=
      (P.symm.hasFDerivAt.comp x (hdiff_x.hasFDerivAt.comp x
        (P.hasFDerivAt.const_add p))).fderiv
    have hfy : fderiv ℝ (fun z ↦ P.symm (f (p + P z))) y =
        (P.symm : E2 →L[ℝ] E2).comp ((fderiv ℝ f (p + P y)).comp (P : E2 →L[ℝ] E2)) :=
      (P.symm.hasFDerivAt.comp y (hdiff_y.hasFDerivAt.comp y
        (P.hasFDerivAt.const_add p))).fderiv
    rw [dist_eq_norm, hfx, hfy]
    have hlin :
        (P.symm : E2 →L[ℝ] E2).comp ((fderiv ℝ f (p + P x)).comp (P : E2 →L[ℝ] E2)) -
          (P.symm : E2 →L[ℝ] E2).comp ((fderiv ℝ f (p + P y)).comp (P : E2 →L[ℝ] E2)) =
        (P.symm : E2 →L[ℝ] E2).comp
          (((fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y))).comp (P : E2 →L[ℝ] E2)) := by
      ext v i; simp
    rw [hlin]
    have hop1 : ‖(P.symm : E2 →L[ℝ] E2).comp
        (((fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y))).comp (P : E2 →L[ℝ] E2))‖ ≤
        ‖(P.symm : E2 →L[ℝ] E2)‖ *
          ‖(fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y)).comp (P : E2 →L[ℝ] E2)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hop2 : ‖(fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y)).comp (P : E2 →L[ℝ] E2)‖ ≤
        ‖fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y)‖ * ‖(P : E2 →L[ℝ] E2)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hhold := hC.dist_le hx_ball hy_ball
    rw [dist_eq_norm, dist_eq_norm] at hhold
    have hPdist : ‖(p + P x) - (p + P y)‖ ≤ ‖(P : E2 →L[ℝ] E2)‖ * dist x y := by
      rw [show (p + P x) - (p + P y) = (P : E2 →L[ℝ] E2) (x - y) by simp [map_sub], dist_eq_norm]
      exact (P : E2 →L[ℝ] E2).le_opNorm (x - y)
    have hrpow : ‖(p + P x) - (p + P y)‖ ^ (α.toNNReal : ℝ) ≤
        (‖(P : E2 →L[ℝ] E2)‖ * dist x y) ^ (α.toNNReal : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hPdist (NNReal.coe_nonneg _)
    rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at hrpow
    have h1 : ‖fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y)‖ ≤
        (C : ℝ) * (‖(P : E2 →L[ℝ] E2)‖ ^ (α.toNNReal : ℝ) * dist x y ^ (α.toNNReal : ℝ)) :=
      hhold.trans (mul_le_mul_of_nonneg_left hrpow C.2)
    have h2 : ‖(fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y)).comp (P : E2 →L[ℝ] E2)‖ ≤
        ((C : ℝ) * (‖(P : E2 →L[ℝ] E2)‖ ^ (α.toNNReal : ℝ) * dist x y ^ (α.toNNReal : ℝ))) *
          ‖(P : E2 →L[ℝ] E2)‖ :=
      hop2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h3 : ‖(P.symm : E2 →L[ℝ] E2).comp
        (((fderiv ℝ f (p + P x) - fderiv ℝ f (p + P y))).comp (P : E2 →L[ℝ] E2))‖ ≤
        ‖(P.symm : E2 →L[ℝ] E2)‖ *
          (((C : ℝ) * (‖(P : E2 →L[ℝ] E2)‖ ^ (α.toNNReal : ℝ) * dist x y ^ (α.toNNReal : ℝ))) *
            ‖(P : E2 →L[ℝ] E2)‖) :=
      hop1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    refine h3.trans_eq ?_
    have hcoe : ((KPinv * C * KPα * KP : ℝ≥0) : ℝ) =
        ‖(P.symm : E2 →L[ℝ] E2)‖ * (C : ℝ) *
          ‖(P : E2 →L[ℝ] E2)‖ ^ (α.toNNReal : ℝ) * ‖(P : E2 →L[ℝ] E2)‖ := by
      simp only [NNReal.coe_mul]
      rfl
    rw [hcoe]
    ring
  exact ⟨hg_c1, r', hr', hsub', hC_hold⟩

/-- Real diagonalization of a `2 × 2` real matrix with distinct real eigenvalues. -/
theorem exists_conj_diagonal_of_hasEigenvalues_real_ne
    (J : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℂ}
    (h : HasEigenvalues J lam₁ lam₂) (h1 : lam₁.im = 0) (h2 : lam₂.im = 0) (hne : lam₁ ≠ lam₂) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
      P⁻¹ * J * P = !![lam₁.re, 0; 0, lam₂.re] := by
  have htr : lam₁.re + lam₂.re = J 0 0 + J 1 1 := by
    have hre := congrArg Complex.re h.1
    simpa [Complex.add_re, Matrix.trace_fin_two] using hre
  have hdet : lam₁.re * lam₂.re = J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
    have hre := congrArg Complex.re h.2
    simpa [Complex.mul_re, h1, h2, Matrix.det_fin_two] using hre
  have hneR : lam₁.re ≠ lam₂.re := fun eq ↦ hne (Complex.ext eq (h1.trans h2.symm))
  have hchar₁ :
      lam₁.re ^ 2 - (J 0 0 + J 1 1) * lam₁.re + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 := by
    rw [← htr, ← hdet]; ring
  have hchar₂ :
      lam₂.re ^ 2 - (J 0 0 + J 1 1) * lam₂.re + (J 0 0 * J 1 1 - J 0 1 * J 1 0) = 0 := by
    rw [← htr, ← hdet]; ring
  have hmk : ∀ v₁ v₂ : Fin 2 → ℝ, J *ᵥ v₁ = lam₁.re • v₁ → J *ᵥ v₂ = lam₂.re • v₂ →
      v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 →
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ P⁻¹ * J * P = !![lam₁.re, 0; 0, lam₂.re] := by
    intro v₁ v₂ hv₁ hv₂ hdet_v
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
    have hP_det : P.det ≠ 0 := by
      simpa [P, Matrix.det_fin_two] using hdet_v
    have hJP : J * P = P * !![lam₁.re, 0; 0, lam₂.re] := by
      have hv₁0 := congrFun hv₁ 0
      have hv₁1 := congrFun hv₁ 1
      have hv₂0 := congrFun hv₂ 0
      have hv₂1 := congrFun hv₂ 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        at hv₁0 hv₁1 hv₂0 hv₂1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    refine ⟨P, hP_det, ?_⟩
    calc P⁻¹ * J * P = P⁻¹ * (J * P) := Matrix.mul_assoc P⁻¹ J P
      _ = P⁻¹ * (P * !![lam₁.re, 0; 0, lam₂.re]) := by rw [hJP]
      _ = (P⁻¹ * P) * !![lam₁.re, 0; 0, lam₂.re] := (Matrix.mul_assoc _ _ _).symm
      _ = !![lam₁.re, 0; 0, lam₂.re] := by
          rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det), one_mul]
  by_cases hb : J 0 1 ≠ 0
  · refine hmk ![J 0 1, lam₁.re - J 0 0] ![J 0 1, lam₂.re - J 0 0] ?_ ?_ ?_
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linarith [hchar₁]
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linarith [hchar₂]
    · change ![J 0 1, lam₁.re - J 0 0] 0 * ![J 0 1, lam₂.re - J 0 0] 1 -
          ![J 0 1, lam₂.re - J 0 0] 0 * ![J 0 1, lam₁.re - J 0 0] 1 ≠ 0
      change J 0 1 * (lam₂.re - J 0 0) - J 0 1 * (lam₁.re - J 0 0) ≠ 0
      rw [show J 0 1 * (lam₂.re - J 0 0) - J 0 1 * (lam₁.re - J 0 0) =
        J 0 1 * (lam₂.re - lam₁.re) by ring]
      exact mul_ne_zero hb (sub_ne_zero.mpr hneR.symm)
  · push Not at hb
    by_cases hc : J 1 0 ≠ 0
    · refine hmk ![lam₁.re - J 1 1, J 1 0] ![lam₂.re - J 1 1, J 1 0] ?_ ?_ ?_
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · linarith [hchar₁]
        · ring
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · linarith [hchar₂]
        · ring
      · change (lam₁.re - J 1 1) * J 1 0 - (lam₂.re - J 1 1) * J 1 0 ≠ 0
        rw [show (lam₁.re - J 1 1) * J 1 0 - (lam₂.re - J 1 1) * J 1 0 =
          (lam₁.re - lam₂.re) * J 1 0 by ring]
        exact mul_ne_zero (sub_ne_zero.mpr hneR) hc
    · push Not at hc
      have hprod : (lam₁.re - J 0 0) * (lam₁.re - J 1 1) = 0 := by
        rw [hb, hc] at hchar₁
        linarith
      rcases mul_eq_zero.mp hprod with h00 | h11
      · have hlam₁ : lam₁.re = J 0 0 := sub_eq_zero.mp h00
        have hlam₂ : lam₂.re = J 1 1 := by linarith
        refine ⟨1, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hlam₁, hlam₂]
      · have hlam₁ : lam₁.re = J 1 1 := sub_eq_zero.mp h11
        have hlam₂ : lam₂.re = J 0 0 := by linarith
        refine hmk ![0, 1] ![1, 0] ?_ ?_ ?_
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, hlam₁]
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc, hlam₂]
        · norm_num

/-- Real rotation-scaling normal form `!![a, -b; b, a]` for non-real conjugate eigenvalues. -/
theorem exists_conj_rot_of_hasEigenvalues_nonreal
    (J : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℂ}
    (h : HasEigenvalues J lam₁ lam₂) (him : lam₁.im ≠ 0) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ), P.det ≠ 0 ∧ b ≠ 0 ∧
      a = lam₁.re ∧
      P⁻¹ * J * P = !![a, -b; b, a] := by
  have htr_re : lam₁.re + lam₂.re = J.trace := by
    have := congrArg Complex.re h.1
    simpa [Complex.add_re] using this
  have htr_im : lam₁.im + lam₂.im = 0 := by
    have := congrArg Complex.im h.1
    simpa [Complex.add_im] using this
  have hdet_re : lam₁.re * lam₂.re - lam₁.im * lam₂.im = J.det := by
    have := congrArg Complex.re h.2
    simpa [Complex.mul_re] using this
  have hconj_im : lam₂.im = -lam₁.im := by linarith
  have hconj_re : lam₂.re = lam₁.re := by
    have hdet_im : lam₁.re * lam₂.im + lam₁.im * lam₂.re = 0 := by
      have := congrArg Complex.im h.2
      simpa [Complex.mul_im] using this
    rw [hconj_im] at hdet_im
    have hmul : lam₁.im * (lam₂.re - lam₁.re) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left him)
  set a : ℝ := lam₁.re
  set b : ℝ := lam₁.im
  have htr_eq : J 0 0 + J 1 1 = 2 * a := by
    rw [← Matrix.trace_fin_two]; linarith
  have hdet_eq : J 0 0 * J 1 1 - J 0 1 * J 1 0 = a ^ 2 + b ^ 2 := by
    rw [← Matrix.det_fin_two]; rw [hconj_re, hconj_im] at hdet_re; linarith
  have hb_ne : b ≠ 0 := him
  have h01_ne : J 0 1 ≠ 0 := by
    intro h01
    rw [h01, zero_mul, sub_zero] at hdet_eq
    have hsq : (J 0 0 - J 1 1) ^ 2 + 4 * b ^ 2 = 0 := by
      calc (J 0 0 - J 1 1) ^ 2 + 4 * b ^ 2
          = (J 0 0 + J 1 1) ^ 2 - 4 * (J 0 0 * J 1 1) + 4 * b ^ 2 := by ring
        _ = (2 * a) ^ 2 - 4 * (a ^ 2 + b ^ 2) + 4 * b ^ 2 := by rw [htr_eq, hdet_eq]
        _ = 0 := by ring
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
    nlinarith [sq_nonneg (J 0 0 - J 1 1)]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![J 0 1, 0; a - J 0 0, -b]
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one]
    change J 0 1 * (-b) - 0 * (a - J 0 0) ≠ 0
    rw [zero_mul, sub_zero, mul_neg, neg_ne_zero]
    exact mul_ne_zero h01_ne hb_ne
  have h11 : J 1 1 = 2 * a - J 0 0 := by linarith
  have h10 : J 1 0 * J 0 1 = J 0 0 * J 1 1 - (a ^ 2 + b ^ 2) := by linarith
  have hJP : J * P = P * !![a, -b; b, a] := by
    ext i j
    rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
      rfl | rfl <;>
      rcases (by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl] : j = 0 ∨ j = 1) with
        rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, P, Matrix.of_apply,
        cons_val_zero, cons_val_one, cons_val_fin_one]
    · ring
    · ring
    · rw [h10, h11]; ring
    · rw [h11]; ring
  refine ⟨P, a, b, hP_det, hb_ne, rfl, ?_⟩
  calc P⁻¹ * J * P = P⁻¹ * (J * P) := Matrix.mul_assoc P⁻¹ J P
    _ = P⁻¹ * (P * !![a, -b; b, a]) := by rw [hJP]
    _ = (P⁻¹ * P) * !![a, -b; b, a] := (Matrix.mul_assoc _ _ _).symm
    _ = !![a, -b; b, a] := by
        rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det), one_mul]

/-- Scalar or Jordan normal form `!![l, 0; -l, l]` for a `2 × 2` real matrix with repeated nonzero
real eigenvalue `l`. -/
theorem exists_conj_jordan_of_repeated_real
    (J : Matrix (Fin 2) (Fin 2) ℝ) {l : ℝ}
    (h : HasEigenvalues J l l) (hl : l ≠ 0) :
    (J = l • 1) ∨
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ P⁻¹ * J * P = !![l, 0; -l, l] := by
  by_cases hscal : J = l • 1
  · exact Or.inl hscal
  · right
    have htr : J 0 0 + J 1 1 = 2 * l := by
      have hre := congrArg Complex.re h.1
      rw [← Matrix.trace_fin_two]
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith
    have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 = l ^ 2 := by
      have hre := congrArg Complex.re h.2
      rw [← Matrix.det_fin_two]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      linarith
    let N : Matrix (Fin 2) (Fin 2) ℝ := J - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hJ11 : J 1 1 = 2 * l - J 0 0 := by linarith
    have hJ01 : J 0 1 * J 1 0 = J 0 0 * J 1 1 - l ^ 2 := by linarith
    have hN_sq : N * N = 0 := by
      ext i j
      rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
        rfl | rfl <;>
        rcases (by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl] : j = 0 ∨ j = 1) with
          rfl | rfl <;>
        simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_ne_zero, zero_ne_one,
          ↓reduceIte, mul_one, mul_zero, sub_zero, Matrix.zero_apply]
      · rw [hJ01, hJ11]; ring
      · rw [hJ11]; ring
      · rw [hJ11]; ring
      · rw [mul_comm (J 1 0) (J 0 1), hJ01, hJ11]; ring
    have hN_ne : N ≠ 0 := fun h0 ↦ hscal (sub_eq_zero.mp h0)
    have hex_v : ∃ c₀ : Fin 2 → ℝ, N *ᵥ c₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hN_ne
      ext i j
      have hcol := congrFun (hall (Pi.single j 1)) i
      simpa [N, Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
    obtain ⟨c₀, hc₀⟩ := hex_v
    let w : Fin 2 → ℝ := N *ᵥ c₀
    let c₁ : Fin 2 → ℝ := (-l)⁻¹ • w
    have hNw : N *ᵥ w = 0 := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, hN_sq, Matrix.zero_mulVec]
    have hNc₁ : N *ᵥ c₁ = 0 := by
      dsimp [c₁]
      rw [Matrix.mulVec_smul, hNw, smul_zero]
    have hJ_c0 : J *ᵥ c₀ = l • c₀ - l • c₁ := by
      have h1 : N *ᵥ c₀ = (-l) • c₁ := by
        dsimp [c₁, w]
        rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hl), one_smul]
      have hsub : J *ᵥ c₀ - l • c₀ = N *ᵥ c₀ := by
        simp [N, Matrix.sub_mulVec, smul_mulVec]
      ext i
      have hi1 := congrFun h1 i
      have hisub := congrFun hsub i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi1 hisub ⊢
      linarith
    have hJ_c1 : J *ᵥ c₁ = l • c₁ := by
      have hsub : J *ᵥ c₁ - l • c₁ = N *ᵥ c₁ := by
        simp [N, Matrix.sub_mulVec, smul_mulVec]
      rw [hNc₁] at hsub
      exact sub_eq_zero.mp hsub
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![c₀ 0, c₁ 0; c₀ 1, c₁ 1]
    have hP_det : P.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      intro hdet0
      simp only [P, Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one] at hdet0
      have hk0 : c₁ 0 • c₀ - c₀ 0 • c₁ = 0 := by
        ext k; fin_cases k <;> simp <;> linarith
      have hk1 : c₁ 1 • c₀ - c₀ 1 • c₁ = 0 := by
        ext k; fin_cases k <;> simp <;> linarith
      have hc1_0 : c₁ 0 = 0 := by
        have hm := congrArg (fun u ↦ N *ᵥ u) hk0
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hNc₁, smul_zero, sub_zero,
          Matrix.mulVec_zero] at hm
        by_contra hnz
        exact hc₀ (smul_eq_zero.mp hm |>.resolve_left hnz)
      have hc1_1 : c₁ 1 = 0 := by
        have hm := congrArg (fun u ↦ N *ᵥ u) hk1
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hNc₁, smul_zero, sub_zero,
          Matrix.mulVec_zero] at hm
        by_contra hnz
        exact hc₀ (smul_eq_zero.mp hm |>.resolve_left hnz)
      have hc1_zero : c₁ = 0 := by
        ext k; fin_cases k <;> simp [hc1_0, hc1_1]
      have hw_zero : w = 0 := by
        have h1 : (-l) • c₁ = w := by
          dsimp [c₁, w]
          rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hl), one_smul]
        simpa [hc1_zero, smul_zero] using h1.symm
      exact hc₀ hw_zero
    have hJP : J * P = P * !![l, 0; -l, l] := by
      have h00 := congrFun hJ_c0 0
      have h01 := congrFun hJ_c0 1
      have h10 := congrFun hJ_c1 0
      have h11 := congrFun hJ_c1 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at h00 h01 h10 h11
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    refine ⟨P, hP_det, ?_⟩
    calc P⁻¹ * J * P = P⁻¹ * (J * P) := Matrix.mul_assoc P⁻¹ J P
      _ = P⁻¹ * (P * !![l, 0; -l, l]) := by rw [hJP]
      _ = (P⁻¹ * P) * !![l, 0; -l, l] := (Matrix.mul_assoc _ _ _).symm
      _ = !![l, 0; -l, l] := by
          rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det), one_mul]

/-! ### 3. First-Order Remainder Bound for `C^{1,α}` Vector Fields -/

/-- First-order `O(‖u‖^{1 + α})` Taylor remainder bound at `p` for a `C^{1,α}` planar field. -/
theorem exists_norm_remainder_le_rpow_of_isC1AlphaAt
    {f : E2 → E2} {U : Set E2} {p : E2} {α : ℝ}
    (hα : 0 < α) (hf : IsC1AlphaAt f U p α) :
    ∃ r > 0, ∃ C > 0, Metric.ball p r ⊆ U ∧
      ∀ u ∈ Metric.ball (0 : E2) r,
        ‖f (p + u) - f p - fderiv ℝ f p u‖ ≤ C * ‖u‖ ^ (1 + α) := by
  rcases hf with ⟨hf_c1, r, hr, hball, C₀, hC₀⟩
  refine ⟨r, hr, (C₀ : ℝ) + 1, by positivity, hball, fun u hu ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hS : Metric.closedBall (0 : E2) ‖u‖ ⊆ Metric.ball (0 : E2) r := fun z hz ↦
    (Metric.mem_closedBall.mp hz).trans_lt (by simpa [dist_zero_right] using hu)
  have hS_p : ∀ z ∈ Metric.closedBall (0 : E2) ‖u‖, p + z ∈ Metric.ball p r := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [dist_zero_right] using hS hz
  let g : E2 → E2 := fun z ↦ f (p + z) - fderiv ℝ f p z
  let g' : E2 → (E2 →L[ℝ] E2) := fun z ↦ fderiv ℝ f (p + z) - fderiv ℝ f p
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E2) ‖u‖, HasFDerivWithinAt g (g' z)
      (Metric.closedBall (0 : E2) ‖u‖) z := by
    intro z hz
    have hpz := hS_p z hz
    have hdiff : DifferentiableAt ℝ f (p + z) :=
      ((hf_c1 (p + z) (hball hpz)).contDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpz) hball)).differentiableAt
        one_ne_zero
    have htrans : HasFDerivAt (fun w : E2 ↦ p + w) (ContinuousLinearMap.id ℝ E2) z :=
      (hasFDerivAt_id z).const_add p
    have hcomp : HasFDerivAt (fun w : E2 ↦ f (p + w)) (fderiv ℝ f (p + z)) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        hdiff.hasFDerivAt.comp z htrans
    exact (hcomp.sub (fderiv ℝ f p).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall (0 : E2) ‖u‖, ‖g' z‖ ≤ ((C₀ : ℝ) + 1) * ‖u‖ ^ α := by
    intro z hz
    have hpz := hS_p z hz
    have hp0 : p ∈ Metric.ball p r := Metric.mem_ball_self hr
    have hhold := hC₀.dist_le hpz hp0
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
      Real.coe_toNNReal α hα.le] at hhold
    have hz_norm : ‖z‖ ≤ ‖u‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hrpow : ‖z‖ ^ α ≤ ‖u‖ ^ α := Real.rpow_le_rpow (norm_nonneg z) hz_norm hα.le
    calc ‖g' z‖ = ‖fderiv ℝ f (p + z) - fderiv ℝ f p‖ := rfl
      _ ≤ (C₀ : ℝ) * ‖z‖ ^ α := hhold
      _ ≤ (C₀ : ℝ) * ‖u‖ ^ α := mul_le_mul_of_nonneg_left hrpow C₀.2
      _ ≤ ((C₀ : ℝ) + 1) * ‖u‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (Real.rpow_nonneg (norm_nonneg u) α)
  have hmv := (convex_closedBall (0 : E2) ‖u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (Metric.mem_closedBall_self (norm_nonneg u))
    (by rw [Metric.mem_closedBall, dist_zero_right])
  have hg_sub : g u - g 0 = f (p + u) - f p - fderiv ℝ f p u := by
    simp [g, add_zero, map_zero, sub_zero]; abel
  rw [hg_sub, sub_zero] at hmv
  have hpow : ‖u‖ ^ (1 + α) = ‖u‖ ^ α * ‖u‖ := by
    rw [Real.rpow_add' (norm_nonneg u) (by linarith), Real.rpow_one, mul_comm]
  rw [hpow]
  exact hmv.trans_eq (by ring)

end Papers.arxiv_2503_04109

end
