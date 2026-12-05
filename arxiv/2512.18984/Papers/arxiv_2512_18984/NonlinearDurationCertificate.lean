module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ScalarRiccatiEnvelope
public import Papers.arxiv_2512_18984.RelativeMotionDynamics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Duration Certificate and Relative-Motion Instantiations

Formalizes the Banach-space Riccati comparison (`lem:lemma_3`), the non-circular bootstrap
certificate (`thm:maximum_missed_thrust_duration`) for time-varying dynamics `fNat : ℝ → E → E` and
piecewise-continuous (`PC`) controls, explicit instantiations on the circular third-order CWH and
time-varying eccentric Tschauner–Hempel dynamics from §5.1, autonomous and non-autonomous
piecewise-continuous intended-domain witnesses, and the four Errata 3 counterexamples from
`arXiv:2512.18984v1` (Section 4.2, Section 4.3.3, and Section 5.1):

* **Riccati comparison (`lem:lemma_3`)**: `norm_error_le_riccatiEnvelope` and its
  piecewise-continuous specialization `norm_error_le_riccatiEnvelope_pc`, proved via shifted Riccati
  barriers and finite-breakpoint FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset`).
* **Main Certificate (`thm:maximum_missed_thrust_duration`)**:
  `maximum_missed_thrust_duration_certificate` and
  `maximum_missed_thrust_duration_certificate_of_trajectories` for time-varying `fNat : ℝ → E → E`
  and piecewise-continuous `B`, `uErr`, `uRef`.
* **§5.1 dynamic instantiations**: `cwControlCLM`, `thTimeDomainBlockRHS`, control-affine and
  `C²`/joint-continuity lemmas, `cwhThirdOrderBlockRHS_certificate`, and
  `thTimeDomainBlockRHS_certificate`.
* **Non-vacuity & Errata 3 counterexamples**: `exists_nonlinear_certificate_witness`,
  `exists_nonautonomous_pc_certificate_witness`, and the four concrete counterexamples documenting
  the time-shift, quadratic-typo, missing-`H/2`, and open-interval uniqueness discrepancies.

## Main declarations

* `Papers.arxiv_2512_18984.norm_error_le_riccatiEnvelope`,
  `Papers.arxiv_2512_18984.norm_error_le_riccatiEnvelope_pc`,
  `Papers.arxiv_2512_18984.maximum_missed_thrust_duration_certificate`,
  `Papers.arxiv_2512_18984.maximum_missed_thrust_duration_certificate_of_trajectories`.
* `Papers.arxiv_2512_18984.cwControlCLM`, `Papers.arxiv_2512_18984.thTimeDomainBlockRHS`,
  `Papers.arxiv_2512_18984.cwhThirdOrderBlockRHS_certificate`,
  `Papers.arxiv_2512_18984.thTimeDomainBlockRHS_certificate`.
* `Papers.arxiv_2512_18984.exists_nonlinear_certificate_witness`,
  `Papers.arxiv_2512_18984.exists_nonautonomous_pc_certificate_witness`,
  `Papers.arxiv_2512_18984.lemma3_unshifted_nonzero_at_tau1_counterexample`,
  `Papers.arxiv_2512_18984.lemma3_discriminant_quadratic_typo_counterexample`,
  `Papers.arxiv_2512_18984.lemma3_case3_missing_half_H_counterexample`,
  `Papers.arxiv_2512_18984.thm_open_interval_uniqueness_counterexample`.

## Source correspondence

* `sections/theoretical_results.tex`: `thm:maximum_missed_thrust_duration`, `lem:lemma_3`.
* `sections/experimental_results.tex`: §5.1 circular CWH and eccentric Tschauner–Hempel dynamics.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section NormComparisonAndCertificate

private lemma norm_le_left_limit {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ s ∈ Ioo a b, ‖f s‖ ≤ g s) : ‖f b‖ ≤ g b := by
  have hnhds : Icc a b ∈ 𝓝[<] b :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩
  have h1 := (hf.norm b (right_mem_Icc.mpr hab.le)).tendsto.mono_left (nhdsWithin_le_of_mem hnhds)
  have h2 := (hg b (right_mem_Icc.mpr hab.le)).tendsto.mono_left (nhdsWithin_le_of_mem hnhds)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with s hs
  exact hle s hs

private lemma isPiecewiseContinuousOn_neg_pc {F : Type*} [NormedAddCommGroup F] {u : ℝ → F}
    {S : Set ℝ} (hu : IsPiecewiseContinuousOn u S) :
    IsPiecewiseContinuousOn (fun t ↦ -u t) S := by
  obtain ⟨K, hK⟩ := hu
  exact ⟨K, hK.neg⟩

private lemma isPiecewiseContinuousOn_add_pc {F : Type*} [NormedAddCommGroup F] {u v : ℝ → F}
    {S : Set ℝ} (hu : IsPiecewiseContinuousOn u S) (hv : IsPiecewiseContinuousOn v S) :
    IsPiecewiseContinuousOn (fun t ↦ u t + v t) S := by
  classical
  obtain ⟨Ku, hKu⟩ := hu
  obtain ⟨Kv, hKv⟩ := hv
  refine ⟨Ku ∪ Kv, ContinuousOn.add ?_ ?_⟩
  · exact hKu.mono fun t ht ↦ ⟨ht.1, fun hmem ↦ ht.2 (Finset.mem_coe.mpr
      (Finset.mem_union_left Kv (Finset.mem_coe.mp hmem)))⟩
  · exact hKv.mono fun t ht ↦ ⟨ht.1, fun hmem ↦ ht.2 (Finset.mem_coe.mpr
      (Finset.mem_union_right Ku (Finset.mem_coe.mp hmem)))⟩

private lemma isPiecewiseContinuousOn_sub_pc {F : Type*} [NormedAddCommGroup F] {u v : ℝ → F}
    {S : Set ℝ} (hu : IsPiecewiseContinuousOn u S) (hv : IsPiecewiseContinuousOn v S) :
    IsPiecewiseContinuousOn (fun t ↦ u t - v t) S := by
  simpa only [sub_eq_add_neg] using
    isPiecewiseContinuousOn_add_pc hu (isPiecewiseContinuousOn_neg_pc hv)

private lemma isPiecewiseContinuousOn_comp_uncurry {E : Type*} [NormedAddCommGroup E]
    {fNat : ℝ → E → E} {Uopen : Set E} {Kf : Finset ℝ} {a b a' b' : ℝ} {γ : ℝ → E}
    (hf_pc : ContinuousOn (Function.uncurry fNat) ((Icc a b \ (Kf : Set ℝ)) ×ˢ Uopen))
    (hsub_ab : Icc a' b' ⊆ Icc a b) (hγ_cont : ContinuousOn γ (Icc a' b'))
    (hγ_mem : ∀ s ∈ Icc a' b', γ s ∈ Uopen) :
    IsPiecewiseContinuousOn (fun s ↦ fNat s (γ s)) (Icc a' b') := by
  refine ⟨Kf, hf_pc.comp (continuousOn_id.prodMk (hγ_cont.mono sdiff_subset)) fun s hs ↦ ?_⟩
  exact ⟨⟨hsub_ab hs.1, hs.2⟩, hγ_mem s hs.1⟩

private lemma riccati_barrier_lt_of_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {Bu rem ξErr : ℝ → E} {τ₁ t α H fmax M η : ℝ}
    (hα : 0 ≤ α) (hH : 0 < H) (hfmax : 0 < fmax) (ht : τ₁ ≤ t)
    (hM : ∀ t' ∈ Icc τ₁ t, (∀ s ∈ Icc τ₁ t', ‖ξErr s‖ ≤ M) →
      IntervalIntegrable (fun s ↦ A s (ξErr s) + Bu s + rem s) volume τ₁ t' ∧
        ∀ s ∈ Icc τ₁ t', ‖rem s‖ ≤ (H / 2) * ‖ξErr s‖ ^ 2)
    (hinit : ξErr τ₁ = 0) (hcont : ContinuousOn ξErr (Icc τ₁ t))
    {F : Finset ℝ}
    (hderiv : ∀ s ∈ Ioo τ₁ t \ (F : Set ℝ), HasDerivAt ξErr (A s (ξErr s) + Bu s + rem s) s)
    (hA_bd : ∀ s ∈ Icc τ₁ t, ‖A s‖ ≤ α) (hBu_bd : ∀ s ∈ Icc τ₁ t, ‖Bu s‖ ≤ fmax)
    (hη0 : 0 < η) (hη_bu : t - τ₁ + η < riccatiBlowUpTime α H fmax)
    (hη_M : riccatiEnvelope α H fmax (t - τ₁ + η) ≤ M) :
    ‖ξErr t‖ < riccatiEnvelope α H fmax (t - τ₁ + η) := by
  by_contra! hle
  let v : ℝ → ℝ := fun s ↦ riccatiEnvelope α H fmax (s - τ₁ + η)
  have hode := riccatiEnvelope_solves_ode hα hH hfmax
  have hmono := strictMonoOn_riccatiEnvelope hα hH hfmax
  have hmem_bu : ∀ s ∈ Icc τ₁ t, s - τ₁ + η ∈ Ico 0 (riccatiBlowUpTime α H fmax) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hv_cont : ContinuousOn v (Icc τ₁ t) := hode.continuousOn.comp
    ((continuous_id.sub continuous_const).add continuous_const).continuousOn hmem_bu
  let S : Set ℝ := {s ∈ Icc τ₁ t | v s ≤ ‖ξErr s‖}
  have hS_ne : S.Nonempty := ⟨t, right_mem_Icc.mpr ht, hle⟩
  have hS_bdd : BddBelow S := ⟨τ₁, fun _ h ↦ h.1.1⟩
  have hS_closed : IsClosed S := by
    have hpre := (hcont.norm.sub hv_cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := (0 : ℝ)))
    have heq : Icc τ₁ t ∩ ((fun x ↦ ‖ξErr x‖) - v) ⁻¹' Ici 0 = S := by
      ext s; simp [S, sub_nonneg]
    exact heq ▸ hpre
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_Icc : tStar ∈ Icc τ₁ t := htStar_mem.1
  have hv_le_tStar : v tStar ≤ ‖ξErr tStar‖ := htStar_mem.2
  have hv_τ₁_pos : 0 < v τ₁ := by
    have h0_mem : (0 : ℝ) ∈ Ico 0 (riccatiBlowUpTime α H fmax) :=
      ⟨le_rfl, riccatiBlowUpTime_pos hα hH hfmax⟩
    have hlt := hmono h0_mem (hmem_bu τ₁ (left_mem_Icc.mpr ht)) (by linarith)
    rw [riccatiEnvelope_zero hH] at hlt
    simpa [v] using hlt
  have htStar_gt : τ₁ < tStar := lt_of_le_of_ne htStar_Icc.1 fun heq ↦ by
    rw [← heq, hinit, norm_zero] at hv_le_tStar; linarith
  have hlt_left : ∀ s ∈ Ico τ₁ tStar, ‖ξErr s‖ < v s := fun s hs ↦ by
    by_contra! hnot
    have := csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htStar_Icc.2⟩, hnot⟩
    linarith [hs.2]
  have hsub_t : Icc τ₁ tStar ⊆ Icc τ₁ t := Icc_subset_Icc_right htStar_Icc.2
  have hnorm_le_tStar : ‖ξErr tStar‖ ≤ v tStar :=
    norm_le_left_limit htStar_gt (hcont.mono hsub_t) (hv_cont.mono hsub_t)
      fun s hs ↦ (hlt_left s ⟨hs.1.le, hs.2⟩).le
  have hle_v : ∀ s ∈ Icc τ₁ tStar, ‖ξErr s‖ ≤ v s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · exact hnorm_le_tStar
    · exact (hlt_left s ⟨hs.1, hslt⟩).le
  have hle_M : ∀ s ∈ Icc τ₁ tStar, ‖ξErr s‖ ≤ M := fun s hs ↦ by
    have hv_mono : v s ≤ v t := hmono.monotoneOn (hmem_bu s (hsub_t hs))
      (hmem_bu t (right_mem_Icc.mpr ht)) (by linarith [hs.2, htStar_Icc.2])
    exact (hle_v s hs).trans (hv_mono.trans hη_M)
  obtain ⟨hg_int, hrem_bd⟩ := hM tStar htStar_Icc hle_M
  let g : ℝ → E := fun s ↦ A s (ξErr s) + Bu s + rem s
  have hftc_ξ : ξErr tStar - ξErr τ₁ = ∫ s in τ₁..tStar, g s := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      (uIcc_of_le htStar_gt.le ▸ hcont.mono hsub_t) (fun s hs ↦ ?_) hg_int).symm
    rw [min_eq_left htStar_gt.le, max_eq_right htStar_gt.le] at hs
    exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le htStar_Icc.2⟩, hs.2⟩
  rw [hinit, sub_zero] at hftc_ξ
  let rhs : ℝ → ℝ := fun s ↦ fmax + α * v s + (H / 2) * (v s) ^ 2
  have hnorm_le : ∀ s ∈ Ioc τ₁ tStar, ‖g s‖ ≤ rhs s := fun s hs ↦ by
    have hs_t : s ∈ Icc τ₁ tStar := Ioc_subset_Icc_self hs
    have hs_full : s ∈ Icc τ₁ t := hsub_t hs_t
    have h1 : ‖A s (ξErr s)‖ ≤ α * v s :=
      ((A s).le_opNorm _).trans (mul_le_mul (hA_bd s hs_full) (hle_v s hs_t) (norm_nonneg _) hα)
    have h2 : ‖Bu s‖ ≤ fmax := hBu_bd s hs_full
    have h3 : ‖rem s‖ ≤ (H / 2) * (v s) ^ 2 := by
      refine (hrem_bd s hs_t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact sq_le_sq' (by linarith [norm_nonneg (ξErr s), hle_v s hs_t]) (hle_v s hs_t)
    dsimp [rhs]
    linarith [norm_add_le (A s (ξErr s) + Bu s) (rem s), norm_add_le (A s (ξErr s)) (Bu s)]
  have hrhs_int : IntervalIntegrable rhs volume τ₁ tStar :=
    ((continuousOn_const.add (continuousOn_const.mul (hv_cont.mono hsub_t))).add
      (continuousOn_const.mul ((hv_cont.mono hsub_t).pow 2))).intervalIntegrable_of_Icc
      htStar_gt.le
  have hnorm_int : ‖ξErr tStar‖ ≤ ∫ s in τ₁..tStar, rhs s := by
    rw [hftc_ξ]
    exact intervalIntegral.norm_integral_le_of_norm_le htStar_gt.le
      (Filter.Eventually.of_forall hnorm_le) hrhs_int
  have hv_int : ∫ s in τ₁..tStar, rhs s = v tStar - v τ₁ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htStar_gt.le
      (hv_cont.mono hsub_t) ?_ hrhs_int
    intro s hs
    have hs_mem : s - τ₁ + η ∈ Ioo 0 (riccatiBlowUpTime α H fmax) :=
      ⟨by linarith [hs.1], by linarith [hs.2, htStar_Icc.2]⟩
    have hdv := ((ODE.isRiccatiSolOn_iff.mp hode) (s - τ₁ + η)
      (Ioo_subset_Ico_self hs_mem)).hasDerivAt (Ico_mem_nhds hs_mem.1 hs_mem.2)
    have hshift : HasDerivAt (fun r ↦ r - τ₁ + η) 1 s := by
      simpa using ((hasDerivAt_id' s).sub_const τ₁).add_const η
    simpa [v, rhs, Function.comp_def] using hdv.comp s hshift
  linarith

private lemma le_riccatiEnvelope_of_lt_add {α H fmax s δ₀ c : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hs : s ∈ Ico 0 (riccatiBlowUpTime α H fmax)) (hδ₀ : 0 < δ₀)
    (hδ₀_le : s + δ₀ ≤ riccatiBlowUpTime α H fmax)
    (hlt : ∀ η ∈ Ioo 0 δ₀, c < riccatiEnvelope α H fmax (s + η)) :
    c ≤ riccatiEnvelope α H fmax s := by
  have hcont := (riccatiEnvelope_solves_ode hα hH hfmax).continuousOn
  have htend_arg :
      Tendsto (fun η ↦ s + η) (𝓝[>] 0) (𝓝[Ico 0 (riccatiBlowUpTime α H fmax)] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hadd : Continuous (fun η : ℝ ↦ s + η) := continuous_const.add continuous_id
      simpa using (hadd.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [Ioo_mem_nhdsGT hδ₀] with η hη
      exact ⟨by linarith [hs.1, hη.1], by linarith [hη.2, hδ₀_le]⟩
  have htend : Tendsto (fun η ↦ riccatiEnvelope α H fmax (s + η)) (𝓝[>] 0)
      (𝓝 (riccatiEnvelope α H fmax s)) := (hcont s hs).tendsto.comp htend_arg
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with η hη
  exact (hlt η hη).le

/-- **Norm-level comparison (`lem:lemma_3` repaired, Bochner / piecewise-differentiable)**:
on any Banach space `E`, if `ξErr` is continuous on `[τ₁, τ₂]`, satisfies `ξErr τ₁ = 0`, has
interval-integrable RHS `A t (ξErr t) + Bu t + rem t` and derivative `A t (ξErr t) + Bu t + rem t`
outside a finite set `F` on `(τ₁, τ₂)`, with `τ₂ - τ₁ < riccatiBlowUpTime α H fmax`, `‖A t‖ ≤ α`,
`‖Bu t‖ ≤ fmax`, and `‖rem t‖ ≤ (H / 2) * ‖ξErr t‖²` on `[τ₁, τ₂]`, then
`‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁)` for every `t ∈ [τ₁, τ₂]`. -/
theorem norm_error_le_riccatiEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {Bu rem ξErr : ℝ → E} {τ₁ τ₂ α H fmax : ℝ}
    (hα : 0 ≤ α) (hH : 0 < H) (hfmax : 0 < fmax)
    (hbu : τ₂ - τ₁ < riccatiBlowUpTime α H fmax)
    (hinit : ξErr τ₁ = 0) (hcont : ContinuousOn ξErr (Icc τ₁ τ₂))
    (h_int : IntervalIntegrable (fun s ↦ A s (ξErr s) + Bu s + rem s) volume τ₁ τ₂)
    {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo τ₁ τ₂ \ (F : Set ℝ), HasDerivAt ξErr (A t (ξErr t) + Bu t + rem t) t)
    (hA_bd : ∀ t ∈ Icc τ₁ τ₂, ‖A t‖ ≤ α) (hBu_bd : ∀ t ∈ Icc τ₁ τ₂, ‖Bu t‖ ≤ fmax)
    (hrem_bd : ∀ t ∈ Icc τ₁ τ₂, ‖rem t‖ ≤ (H / 2) * ‖ξErr t‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    ‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) := by
  have hs_mem : t - τ₁ ∈ Ico 0 (riccatiBlowUpTime α H fmax) :=
    ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  refine le_riccatiEnvelope_of_lt_add hα hH hfmax hs_mem (sub_pos.mpr hs_mem.2) (by ring_nf; rfl)
    fun η hη ↦ ?_
  have hsub : Icc τ₁ t ⊆ Icc τ₁ τ₂ := Icc_subset_Icc_right ht.2
  have hτ_le : τ₁ ≤ τ₂ := ht.1.trans ht.2
  refine riccati_barrier_lt_of_local hα hH hfmax ht.1
    (fun t' ht' _ ↦
      ⟨h_int.mono_set (by
        rw [uIcc_of_le ht'.1, uIcc_of_le hτ_le]; exact Icc_subset_Icc_right (ht'.2.trans ht.2)),
      fun s hs ↦ hrem_bd s (hsub ⟨hs.1, hs.2.trans ht'.2⟩)⟩)
    hinit (hcont.mono hsub)
    (fun s hs ↦ hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)
    (fun s hs ↦ hA_bd s (hsub hs)) (fun s hs ↦ hBu_bd s (hsub hs))
    hη.1 (by linarith [hη.2]) le_rfl

/-- Piecewise-continuous (`PC`) specialization of `norm_error_le_riccatiEnvelope`: when `A`, `Bu`,
and `rem` are piecewise continuous on `[τ₁, τ₂]`, interval integrability follows automatically from
the boundedness hypotheses and compactness of `[τ₁, τ₂]`. -/
theorem norm_error_le_riccatiEnvelope_pc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {Bu rem ξErr : ℝ → E} {τ₁ τ₂ α H fmax : ℝ}
    (hτ : τ₁ ≤ τ₂) (hα : 0 ≤ α) (hH : 0 < H) (hfmax : 0 < fmax)
    (hbu : τ₂ - τ₁ < riccatiBlowUpTime α H fmax)
    (hinit : ξErr τ₁ = 0) (hcont : ContinuousOn ξErr (Icc τ₁ τ₂))
    (hA_pc : IsPiecewiseContinuousOn A (Icc τ₁ τ₂))
    (hBu_pc : IsPiecewiseContinuousOn Bu (Icc τ₁ τ₂))
    (hrem_pc : IsPiecewiseContinuousOn rem (Icc τ₁ τ₂))
    {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo τ₁ τ₂ \ (F : Set ℝ), HasDerivAt ξErr (A t (ξErr t) + Bu t + rem t) t)
    (hA_bd : ∀ t ∈ Icc τ₁ τ₂, ‖A t‖ ≤ α) (hBu_bd : ∀ t ∈ Icc τ₁ τ₂, ‖Bu t‖ ≤ fmax)
    (hrem_bd : ∀ t ∈ Icc τ₁ τ₂, ‖rem t‖ ≤ (H / 2) * ‖ξErr t‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    ‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hAξ_pc : IsPiecewiseContinuousOn (fun s ↦ A s (ξErr s)) (Icc τ₁ τ₂) :=
    hA_pc.clm_apply (isPiecewiseContinuousOn_of_continuousOn hcont)
  have hg_pc : IsPiecewiseContinuousOn (fun s ↦ A s (ξErr s) + Bu s + rem s) (Icc τ₁ τ₂) :=
    isPiecewiseContinuousOn_add_pc (isPiecewiseContinuousOn_add_pc hAξ_pc hBu_pc) hrem_pc
  have hg_int : IntervalIntegrable (fun s ↦ A s (ξErr s) + Bu s + rem s) volume τ₁ τ₂ := by
    refine hg_pc.intervalIntegrable_of_norm_le hτ (M := α * max M 0 + fmax + (H / 2) * M ^ 2) ?_
    intro s hs
    have hM0 : ‖ξErr s‖ ≤ max M 0 := (hM s hs).trans (le_max_left M 0)
    have h1 : ‖A s (ξErr s)‖ ≤ α * max M 0 :=
      ((A s).le_opNorm _).trans (mul_le_mul (hA_bd s hs) hM0 (norm_nonneg _) hα)
    have h2 : ‖Bu s‖ ≤ fmax := hBu_bd s hs
    have h3 : ‖rem s‖ ≤ (H / 2) * M ^ 2 := by
      refine (hrem_bd s hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact sq_le_sq' (by linarith [norm_nonneg (ξErr s), hM s hs]) (hM s hs)
    linarith [norm_add_le (A s (ξErr s) + Bu s) (rem s), norm_add_le (A s (ξErr s)) (Bu s)]
  exact norm_error_le_riccatiEnvelope hα hH hfmax hbu hinit hcont hg_int hderiv hA_bd hBu_bd
    hrem_bd ht

/-- **Main Certificate Theorem (`thm:maximum_missed_thrust_duration`, non-autonomous & `PC`)**:
for non-autonomous control-affine dynamics `fNat t ξ + B t u` with piecewise-continuous `B`,
`uErr`, and `(t, ξ) ↦ fNat t ξ` (`C²` in `ξ` on the tube `closedBall (ξRef t) ρ`), under
`safeRadius ε α H fmin ≤ ρ`, `(A1)–(A4)`, `fmin ≤ ‖B t (uErr t)‖ ≤ fmax`, and
`0 < Δτ ≤ maxMissedThrustDuration α H fmax (safeRadius ε α H fmin)`, every `t ∈ [τ₁, τ₁ + Δτ]`
satisfies:
1. `‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁)`,
2. `riccatiEnvelope α H fmax (t - τ₁) ≤ safeRadius ε α H fmin`, and
3. `‖Convex.taylorRemainder (fNat t) (ξRef t + ξErr t) (ξRef t)‖ ≤`
   `ε * ‖fderiv ℝ (fNat t) (ξRef t) (ξErr t) + B t (uErr t)‖`,
proved by bootstrapping the tube bound without assuming `‖ξErr t‖ ≤ ρ` a priori. -/
theorem maximum_missed_thrust_duration_certificate
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {fNat : ℝ → E → E} {Uopen : Set E} (hU : IsOpen Uopen)
    {B : ℝ → U →L[ℝ] E} {ξRef ξErr : ℝ → E} {uErr : ℝ → U}
    {τ₁ Δτ ρ α H fmin fmax ε : ℝ}
    (hf : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ContDiffOn ℝ 2 (fNat t) Uopen)
    (hf_pc : ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fNat) ((Icc τ₁ (τ₁ + Δτ) \ (Kf : Set ℝ)) ×ˢ Uopen))
    (hε : 0 < ε) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin)
    (hδρ : safeRadius ε α H fmin ≤ ρ) (hΔτ_pos : 0 < Δτ)
    (hΔτ_le : Δτ ≤ maxMissedThrustDuration α H fmax (safeRadius ε α H fmin))
    (hsub : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), Metric.closedBall (ξRef t) ρ ⊆ Uopen)
    (hξRef_cont : ContinuousOn ξRef (Icc τ₁ (τ₁ + Δτ)))
    (hξErr_init : ξErr τ₁ = 0) (hξErr_cont : ContinuousOn ξErr (Icc τ₁ (τ₁ + Δτ)))
    (hB_pc : IsPiecewiseContinuousOn B (Icc τ₁ (τ₁ + Δτ)))
    (huErr_pc : IsPiecewiseContinuousOn uErr (Icc τ₁ (τ₁ + Δτ)))
    {F : Finset ℝ}
    (hξErr_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξErr
        (fderiv ℝ (fNat t) (ξRef t) (ξErr t) + B t (uErr t) +
          Convex.taylorRemainder (fNat t) (ξRef t + ξErr t) (ξRef t))
        t)
    (hA_bd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖fderiv ℝ (fNat t) (ξRef t)‖ ≤ α)
    (hHess : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) ρ,
      ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ H)
    (hBu_lo : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖B t (uErr t)‖)
    (hBu_hi : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖B t (uErr t)‖ ≤ fmax) :
    ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) ∧
      riccatiEnvelope α H fmax (t - τ₁) ≤ safeRadius ε α H fmin ∧
      ‖Convex.taylorRemainder (fNat t) (ξRef t + ξErr t) (ξRef t)‖ ≤
        ε * ‖fderiv ℝ (fNat t) (ξRef t) (ξErr t) + B t (uErr t)‖ := by
  let δ := safeRadius ε α H fmin
  have hδ_pos : 0 < δ := safeRadius_pos hε hα hH hfmin
  have hρ_nn : 0 ≤ ρ := hδ_pos.le.trans hδρ
  have hτ₁_mem : τ₁ ∈ Icc τ₁ (τ₁ + Δτ) := left_mem_Icc.mpr (by linarith)
  have hfmax : 0 < fmax := lt_of_lt_of_le hfmin ((hBu_lo τ₁ hτ₁_mem).trans (hBu_hi τ₁ hτ₁_mem))
  have hT_bu := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hfmax hδ_pos
  have hΔτ_bu : Δτ < riccatiBlowUpTime α H fmax := lt_of_le_of_lt hΔτ_le hT_bu.2
  have hmono := strictMonoOn_riccatiEnvelope hα hH hfmax
  have hode := riccatiEnvelope_solves_ode hα hH hfmax
  obtain ⟨Kf, hKf⟩ := hf_pc
  have hξRef_in : ∀ s ∈ Icc τ₁ (τ₁ + Δτ), ξRef s ∈ Uopen := fun s hs ↦
    hsub s hs (Metric.mem_closedBall_self hρ_nn)
  have hBu_pc : IsPiecewiseContinuousOn (fun s ↦ B s (uErr s)) (Icc τ₁ (τ₁ + Δτ)) :=
    hB_pc.clm_apply huErr_pc
  have hIco_bd : ∀ t ∈ Ico τ₁ (τ₁ + Δτ), ‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) := by
    intro t ht
    have hsub_t : Icc τ₁ t ⊆ Icc τ₁ (τ₁ + Δτ) := Icc_subset_Icc_right ht.2.le
    have hs_mem : t - τ₁ ∈ Ico 0 (riccatiBlowUpTime α H fmax) :=
      ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, hΔτ_bu]⟩
    refine le_riccatiEnvelope_of_lt_add hα hH hfmax hs_mem
      (δ₀ := maxMissedThrustDuration α H fmax δ - (t - τ₁))
      (by linarith [ht.2, hΔτ_le]) (by linarith [hT_bu.2]) fun η hη ↦ ?_
    have hη_ρ : riccatiEnvelope α H fmax (t - τ₁ + η) ≤ ρ := by
      have hlt_val : riccatiEnvelope α H fmax (t - τ₁ + η) <
          riccatiEnvelope α H fmax (maxMissedThrustDuration α H fmax δ) :=
        hmono ⟨by linarith [hs_mem.1, hη.1], by linarith [hη.2, hT_bu.2]⟩
          ⟨hT_bu.1.le, hT_bu.2⟩ (by linarith [hη.2])
      rw [riccatiEnvelope_maxMissedThrustDuration hα hH hfmax hδ_pos] at hlt_val
      exact hlt_val.le.trans hδρ
    refine riccati_barrier_lt_of_local hα hH hfmax ht.1 (M := ρ) ?_ hξErr_init
      (hξErr_cont.mono hsub_t)
      (fun s hs ↦ hξErr_deriv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2.le⟩, hs.2⟩)
      (fun s hs ↦ hA_bd s (hsub_t hs)) (fun s hs ↦ hBu_hi s (hsub_t hs))
      hη.1 (by linarith [hη.2, hT_bu.2]) hη_ρ
    intro t' ht' htube
    have hsub_t' : Icc τ₁ t' ⊆ Icc τ₁ (τ₁ + Δτ) := Icc_subset_Icc_right (ht'.2.trans ht.2.le)
    have hsum_in : ∀ s ∈ Icc τ₁ t', ξRef s + ξErr s ∈ Uopen := fun s hs ↦
      hsub s (hsub_t' hs) (by simpa [Metric.mem_closedBall, dist_eq_norm] using htube s hs)
    have hrem_bd : ∀ s ∈ Icc τ₁ t',
        ‖Convex.taylorRemainder (fNat s) (ξRef s + ξErr s) (ξRef s)‖ ≤
          (H / 2) * ‖ξErr s‖ ^ 2 := fun s hs ↦
      norm_taylorRemainder_le_of_tube hU (hf s (hsub_t' hs)) hρ_nn
        (hsub s (hsub_t' hs)) (hHess s (hsub_t' hs)) (htube s hs)
    refine ⟨?_, hrem_bd⟩
    have hf1_pc : IsPiecewiseContinuousOn (fun s ↦ fNat s (ξRef s + ξErr s)) (Icc τ₁ t') :=
      isPiecewiseContinuousOn_comp_uncurry hKf hsub_t'
        ((hξRef_cont.mono hsub_t').add (hξErr_cont.mono hsub_t')) hsum_in
    have hf2_pc : IsPiecewiseContinuousOn (fun s ↦ fNat s (ξRef s)) (Icc τ₁ t') :=
      isPiecewiseContinuousOn_comp_uncurry hKf hsub_t' (hξRef_cont.mono hsub_t')
        fun s hs ↦ hξRef_in s (hsub_t' hs)
    have hg_pc : IsPiecewiseContinuousOn
        (fun s ↦ fderiv ℝ (fNat s) (ξRef s) (ξErr s) + B s (uErr s) +
          Convex.taylorRemainder (fNat s) (ξRef s + ξErr s) (ξRef s)) (Icc τ₁ t') := by
      have heq : (fun s ↦ fderiv ℝ (fNat s) (ξRef s) (ξErr s) + B s (uErr s) +
            Convex.taylorRemainder (fNat s) (ξRef s + ξErr s) (ξRef s)) =
          fun s ↦ fNat s (ξRef s + ξErr s) - fNat s (ξRef s) + B s (uErr s) := by
        ext s
        rw [Convex.taylorRemainder_def]
        simp only [add_sub_cancel_left]
        abel
      rw [heq]
      exact isPiecewiseContinuousOn_add_pc (isPiecewiseContinuousOn_sub_pc hf1_pc hf2_pc)
        (hBu_pc.mono hsub_t')
    refine hg_pc.intervalIntegrable_of_norm_le ht'.1 (M := α * ρ + fmax + (H / 2) * ρ ^ 2) ?_
    intro s hs
    have hs_full : s ∈ Icc τ₁ (τ₁ + Δτ) := hsub_t' hs
    have h1 : ‖fderiv ℝ (fNat s) (ξRef s) (ξErr s)‖ ≤ α * ρ :=
      ((fderiv ℝ (fNat s) (ξRef s)).le_opNorm _).trans
        (mul_le_mul (hA_bd s hs_full) (htube s hs) (norm_nonneg _) hα)
    have h2 : ‖B s (uErr s)‖ ≤ fmax := hBu_hi s hs_full
    have h3 : ‖Convex.taylorRemainder (fNat s) (ξRef s + ξErr s) (ξRef s)‖ ≤
        (H / 2) * ρ ^ 2 := by
      refine (hrem_bd s hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact sq_le_sq' (by linarith [norm_nonneg (ξErr s), htube s hs]) (htube s hs)
    linarith [norm_add_le (fderiv ℝ (fNat s) (ξRef s) (ξErr s) + B s (uErr s))
        (Convex.taylorRemainder (fNat s) (ξRef s + ξErr s) (ξRef s)),
      norm_add_le (fderiv ℝ (fNat s) (ξRef s) (ξErr s)) (B s (uErr s))]
  have hIcc_bd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖ξErr t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hv_cont : ContinuousOn (fun s ↦ riccatiEnvelope α H fmax (s - τ₁))
          (Icc τ₁ (τ₁ + Δτ)) :=
        hode.continuousOn.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
          ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, hΔτ_bu]⟩
      exact norm_le_left_limit (by linarith) hξErr_cont hv_cont
        fun s hs ↦ hIco_bd s ⟨hs.1.le, hs.2⟩
    · exact hIco_bd t ⟨ht.1, ht_lt⟩
  intro t ht
  have h1 := hIcc_bd t ht
  have h2 : riccatiEnvelope α H fmax (t - τ₁) ≤ δ := by
    have hle : riccatiEnvelope α H fmax (t - τ₁) ≤
        riccatiEnvelope α H fmax (maxMissedThrustDuration α H fmax δ) :=
      hmono.monotoneOn ⟨by linarith [ht.1], by linarith [ht.2, hΔτ_bu]⟩
        ⟨hT_bu.1.le, hT_bu.2⟩ (by linarith [ht.2, hΔτ_le])
    rwa [riccatiEnvelope_maxMissedThrustDuration hα hH hfmax hδ_pos] at hle
  have h3 := norm_taylorRemainder_le_eps_linear_of_safeRadius_at hU (hf t ht) hε hα hH hfmin hδρ
    (hsub t ht) (hHess t ht) (hA_bd t ht) (hBu_lo t ht) (h1.trans h2)
  exact ⟨h1, h2, h3⟩

/-- Trajectory-level specialization of `maximum_missed_thrust_duration_certificate`:
given reference and realization trajectories `(ξRef, uRef)` and `(ξReal, 0)` solving the
non-autonomous control-affine dynamics `fNat t ξ + B t u` on `[τ₁, τ₁ + Δτ]` off a finite
breakpoint set `F : Finset ℝ` with `ξReal τ₁ = ξRef τ₁` and piecewise-continuous `B`, `uRef`,
and `fNat`, both the envelope bound and the relative Taylor remainder bound hold throughout
`[τ₁, τ₁ + Δτ]`. -/
theorem maximum_missed_thrust_duration_certificate_of_trajectories
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {fNat : ℝ → E → E} {Uopen : Set E} (hU : IsOpen Uopen)
    {B : ℝ → U →L[ℝ] E} {ξRef ξReal : ℝ → E} {uRef : ℝ → U}
    {τ₁ Δτ ρ α H fmin fmax ε : ℝ}
    (hf : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ContDiffOn ℝ 2 (fNat t) Uopen)
    (hf_pc : ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fNat) ((Icc τ₁ (τ₁ + Δτ) \ (Kf : Set ℝ)) ×ˢ Uopen))
    (hε : 0 < ε) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin)
    (hδρ : safeRadius ε α H fmin ≤ ρ) (hΔτ_pos : 0 < Δτ)
    (hΔτ_le : Δτ ≤ maxMissedThrustDuration α H fmax (safeRadius ε α H fmin))
    (hsub : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), Metric.closedBall (ξRef t) ρ ⊆ Uopen)
    (hinit : ξReal τ₁ = ξRef τ₁)
    (hξRef_cont : ContinuousOn ξRef (Icc τ₁ (τ₁ + Δτ)))
    (hξReal_cont : ContinuousOn ξReal (Icc τ₁ (τ₁ + Δτ)))
    (hB_pc : IsPiecewiseContinuousOn B (Icc τ₁ (τ₁ + Δτ)))
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc τ₁ (τ₁ + Δτ)))
    {F : Finset ℝ}
    (hξRef_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξRef (fNat t (ξRef t) + B t (uRef t)) t)
    (hξReal_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξReal (fNat t (ξReal t) + B t 0) t)
    (hA_bd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖fderiv ℝ (fNat t) (ξRef t)‖ ≤ α)
    (hHess : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) ρ,
      ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ H)
    (hBu_lo : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖B t (-uRef t)‖)
    (hBu_hi : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖B t (-uRef t)‖ ≤ fmax) :
    ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖ξReal t - ξRef t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) ∧
      riccatiEnvelope α H fmax (t - τ₁) ≤ safeRadius ε α H fmin ∧
      ‖Convex.taylorRemainder (fNat t) (ξReal t) (ξRef t)‖ ≤
        ε * ‖fderiv ℝ (fNat t) (ξRef t) (ξReal t - ξRef t) + B t (-uRef t)‖ := by
  have hρ_nn : 0 ≤ ρ := (safeRadius_pos hε hα hH hfmin).le.trans hδρ
  have hderiv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt (fun s ↦ ξReal s - ξRef s)
        (fderiv ℝ (fNat t) (ξRef t) (ξReal t - ξRef t) + B t (-uRef t) +
          Convex.taylorRemainder (fNat t) (ξRef t + (ξReal t - ξRef t)) (ξRef t))
        t := by
    intro t ht
    have ht_icc : t ∈ Icc τ₁ (τ₁ + Δτ) := Ioo_subset_Icc_self ht.1
    have hξ_mem := hsub t ht_icc (Metric.mem_closedBall_self hρ_nn)
    have hf_diff : DifferentiableAt ℝ (fNat t) (ξRef t) :=
      ((hf t ht_icc).contDiffAt (hU.mem_nhds hξ_mem)).differentiableAt (by norm_num)
    have hrem := fullTaylorRemainder_controlAffine_eq B t hf_diff (uRef t)
      (ξReal t - ξRef t) (-uRef t)
    have hsub_d := (hξReal_deriv t ht).sub (hξRef_deriv t ht)
    refine hsub_d.congr_deriv ?_
    rw [← hrem, fullTaylorRemainder_def]
    have hξ : HasFDerivAt (fun ξ ↦ fNat t ξ + B t (uRef t))
        (fderiv ℝ (fNat t) (ξRef t)) (ξRef t) :=
      hf_diff.hasFDerivAt.add_const (B t (uRef t))
    have hu : HasFDerivAt (fun u ↦ fNat t (ξRef t) + B t u) (B t) (uRef t) :=
      (B t).hasFDerivAt.const_add (fNat t (ξRef t))
    rw [hξ.fderiv, hu.fderiv]
    simp only [add_sub_cancel, add_neg_cancel, map_zero, add_zero]
    abel
  have hcert := maximum_missed_thrust_duration_certificate hU hf hf_pc hε hα hH hfmin hδρ
    hΔτ_pos hΔτ_le hsub hξRef_cont (sub_eq_zero.mpr hinit) (hξReal_cont.sub hξRef_cont)
    hB_pc (isPiecewiseContinuousOn_neg_pc huRef_pc) hderiv hA_bd hHess hBu_lo hBu_hi
  intro t ht
  simpa [add_sub_cancel] using hcert t ht

end NormComparisonAndCertificate

section RelativeMotionCertificates

/-- Continuous linear thrust-injection operator `u ↦ Dynamics.cwThrustInputMat 1 *ᵥ u` mapping
`Fin 3 → ℝ` accelerations into `Fin 6 → ℝ` relative state space (`§5.1`). -/
noncomputable def cwControlCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Dynamics.cwThrustInputMat (1 : ℝ) *ᵥ u
      map_add' := fun u v ↦ Matrix.mulVec_add _ u v
      map_smul' := fun c u ↦ Matrix.mulVec_smul _ c u }

/-- Pointwise evaluation of `cwControlCLM`. -/
@[simp, grind =]
theorem cwControlCLM_apply (u : Fin 3 → ℝ) (i : Fin 6) :
    cwControlCLM u i = if hi : i.1 < 3 then 0 else u ⟨i.1 - 3, by omega⟩ := by
  change (Dynamics.cwThrustInputMat (1 : ℝ) *ᵥ u) i = _
  fin_cases i <;>
    simp [Dynamics.cwThrustInputMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `cwControlCLM` is isometric with respect to the sup norm on `Fin 3 → ℝ` and `Fin 6 → ℝ`. -/
theorem norm_cwControlCLM_apply (u : Fin 3 → ℝ) : ‖cwControlCLM u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro i
    rw [cwControlCLM_apply]
    split_ifs with hi
    · rw [norm_zero]; exact norm_nonneg u
    · exact norm_le_pi_norm u ⟨i.1 - 3, by omega⟩
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (cwControlCLM u))]
    intro j
    have h := norm_le_pi_norm (cwControlCLM u) (Fin.natAdd 3 j)
    simpa [cwControlCLM_apply] using h

/-- Full 6D time-domain eccentric Tschauner–Hempel vector field along a true-anomaly trajectory
`ν : ℝ → ℝ` (`§5.1`, `eq:th_time_domain_componentwise_final`). -/
noncomputable def thTimeDomainBlockRHS (μ a e : ℝ) (ν : ℝ → ℝ) (t : ℝ)
    (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i ↦
    if hi : i.1 < 3 then relVel x ⟨i.1, hi⟩
    else thTimeDomainAccel μ a e (ν t) (relPos x) (relVel x) u ⟨i.1 - 3, by omega⟩

/-- Definitional unfolding of `thTimeDomainBlockRHS`. -/
theorem thTimeDomainBlockRHS_def (μ a e : ℝ) (ν : ℝ → ℝ) (t : ℝ)
    (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    thTimeDomainBlockRHS μ a e ν t u x =
      fun i ↦
        if hi : i.1 < 3 then relVel x ⟨i.1, hi⟩
        else thTimeDomainAccel μ a e (ν t) (relPos x) (relVel x) u ⟨i.1 - 3, by omega⟩ :=
  rfl

/-- Control-affine decomposition of `cwhThirdOrderBlockRHS n R₀`. -/
theorem cwhThirdOrderBlockRHS_controlAffine_eq (n R₀ : ℝ) (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    cwhThirdOrderBlockRHS n R₀ u x = cwhThirdOrderBlockRHS n R₀ 0 x + cwControlCLM u := by
  ext i
  fin_cases i <;>
    simp [cwhThirdOrderBlockRHS_def, cwControlCLM_apply, Dynamics.cwThrustInputMat_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Control-affine decomposition of `thTimeDomainBlockRHS μ a e ν`. -/
theorem thTimeDomainBlockRHS_controlAffine_eq (μ a e : ℝ) (ν : ℝ → ℝ) (t : ℝ)
    (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    thTimeDomainBlockRHS μ a e ν t u x =
      thTimeDomainBlockRHS μ a e ν t 0 x + cwControlCLM u := by
  ext i
  fin_cases i <;>
    simp [thTimeDomainBlockRHS, thTimeDomainAccel_def, cwControlCLM_apply] <;>
    ring

private lemma contDiff_coord {k : ℕ} (j : Fin k) :
    ContDiff ℝ 2 (fun x : Fin k → ℝ ↦ x j) :=
  contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j

private lemma contDiff_relPos : ContDiff ℝ 2 relPos :=
  contDiff_pi.mpr fun i ↦ contDiff_coord (k := 6) (Fin.castAdd 3 i)

private lemma contDiff_relVel : ContDiff ℝ 2 relVel :=
  contDiff_pi.mpr fun i ↦ contDiff_coord (k := 6) (Fin.natAdd 3 i)

private lemma contDiff_cwhNonlinear2 : ContDiff ℝ 2 cwhNonlinear2 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_const.mul ((contDiff_coord (k := 3) 0).pow 2)).add
      ((contDiff_coord (k := 3) 1).pow 2)).add ((contDiff_coord (k := 3) 2).pow 2)
  · exact (contDiff_const.mul (contDiff_coord (k := 3) 0)).mul (contDiff_coord (k := 3) 1)
  · exact (contDiff_const.mul (contDiff_coord (k := 3) 0)).mul (contDiff_coord (k := 3) 2)

private lemma contDiff_cwhNonlinear3 : ContDiff ℝ 2 cwhNonlinear3 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_const.mul ((contDiff_coord (k := 3) 0).pow 3)).sub
      ((contDiff_const.mul (contDiff_coord (k := 3) 0)).mul
        ((contDiff_coord (k := 3) 1).pow 2))).sub
      ((contDiff_const.mul (contDiff_coord (k := 3) 0)).mul
        ((contDiff_coord (k := 3) 2).pow 2))
  · exact ((contDiff_const.mul ((contDiff_coord (k := 3) 0).pow 2)).mul
      (contDiff_coord (k := 3) 1)).add
      (contDiff_const.mul (((contDiff_coord (k := 3) 1).pow 3).add
        ((contDiff_coord (k := 3) 1).mul ((contDiff_coord (k := 3) 2).pow 2))))
  · exact ((contDiff_const.mul ((contDiff_coord (k := 3) 0).pow 2)).mul
      (contDiff_coord (k := 3) 2)).add
      (contDiff_const.mul ((((contDiff_coord (k := 3) 1).pow 2).mul
        (contDiff_coord (k := 3) 2)).add ((contDiff_coord (k := 3) 2).pow 3)))

/-- `cwhThirdOrderBlockRHS n R₀ 0` is `C²` on `Set.univ` (`Fin 6 → ℝ`). -/
theorem contDiffOn_cwhThirdOrderBlockRHS (n R₀ : ℝ) :
    ContDiffOn ℝ 2 (cwhThirdOrderBlockRHS n R₀ 0) Set.univ := by
  refine ContDiff.contDiffOn (contDiff_pi.mpr fun i ↦ ?_)
  have hlin : ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦ (Dynamics.cwGenerator n *ᵥ x) i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_coord j)
  simp only [cwhThirdOrderBlockRHS_def, Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  split_ifs with hi
  · exact hlin.add contDiff_const
  · refine hlin.add ?_
    exact (contDiff_const.mul
        ((contDiff_coord (k := 3) ⟨i.1 - 3, by omega⟩).comp
          (contDiff_cwhNonlinear2.comp contDiff_relPos))).add
      (contDiff_const.mul
        ((contDiff_coord (k := 3) ⟨i.1 - 3, by omega⟩).comp
          (contDiff_cwhNonlinear3.comp contDiff_relPos)))

/-- For every `t`, the natural eccentric Tschauner–Hempel drift `thTimeDomainBlockRHS μ a e ν t 0`
is `C²` on `Set.univ` (`Fin 6 → ℝ`). -/
theorem contDiffOn_thTimeDomainBlockRHS (μ a e : ℝ) (ν : ℝ → ℝ) (t : ℝ) :
    ContDiffOn ℝ 2 (thTimeDomainBlockRHS μ a e ν t 0) Set.univ := by
  refine ContDiff.contDiffOn (contDiff_pi.mpr fun i ↦ ?_)
  dsimp only [thTimeDomainBlockRHS]
  split_ifs with hi
  · exact contDiff_coord (k := 6) (Fin.natAdd 3 ⟨i.1, hi⟩)
  · have hq : ∀ j : Fin 3, ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦ relPos x j) := fun j ↦
      (contDiff_coord (k := 3) j).comp contDiff_relPos
    have hqd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦ relVel x j) := fun j ↦
      (contDiff_coord (k := 3) j).comp contDiff_relVel
    have hnl : ∀ k : Fin 3, ContDiff ℝ 2 (fun x : Fin 6 → ℝ ↦
        ((3 * μ / (2 * keplerRadius a e (ν t) ^ 4)) • cwhNonlinear2 (relPos x) +
          (μ / keplerRadius a e (ν t) ^ 5) • cwhNonlinear3 (relPos x)) k) := fun k ↦
      (contDiff_const.mul ((contDiff_coord (k := 3) k).comp
        (contDiff_cwhNonlinear2.comp contDiff_relPos))).add
      (contDiff_const.mul ((contDiff_coord (k := 3) k).comp
        (contDiff_cwhNonlinear3.comp contDiff_relPos)))
    simp only [thTimeDomainAccel_def, Pi.zero_apply]
    split_ifs
    · exact (((((contDiff_const.mul (hqd 1)).add (contDiff_const.mul (hq 0))).add
        (contDiff_const.mul (hq 1))).add (contDiff_const.mul (hq 0))).add
        contDiff_const).add (hnl 0)
    · exact ((((((contDiff_const.mul (hqd 0)).neg.sub (contDiff_const.mul (hq 0))).add
        (contDiff_const.mul (hq 1))).sub (contDiff_const.mul (hq 1))).add
        contDiff_const).add (hnl 1))
    · exact (((contDiff_const.mul (hq 2)).neg.add contDiff_const).add (hnl 2))

private lemma one_add_ecc_cos_pos {e θ : ℝ} (he : e ^ 2 < 1) : 0 < 1 + e * Real.cos θ := by
  have habs_e : |e| < 1 := by nlinarith [abs_nonneg e, sq_abs e]
  have hle : |e * Real.cos θ| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one θ)
  linarith [(abs_lt.mp (hle.trans_lt habs_e)).1]

private lemma continuousOn_thTimeDomainAccel_coord {μ a e : ℝ} (ha : a ≠ 0) (he : e ^ 2 < 1)
    {ν : ℝ → ℝ} {S : Set (ℝ × (Fin 6 → ℝ))} (hν_S : ContinuousOn (fun p ↦ ν p.1) S)
    (j : Fin 3) :
    ContinuousOn (fun p ↦ thTimeDomainAccel μ a e (ν p.1) (relPos p.2) (relVel p.2) 0 j) S := by
  have hx_S : ∀ k : Fin 6, ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ p.2 k) S := fun k ↦
    (continuous_apply k).comp_continuousOn continuousOn_snd
  have h1e_ne : 1 - e ^ 2 ≠ 0 := (sub_pos.mpr he).ne'
  have hr_ne : ∀ p : ℝ × (Fin 6 → ℝ), keplerRadius a e (ν p.1) ≠ 0 := fun p ↦ by
    rw [keplerRadius_def]
    exact div_ne_zero (mul_ne_zero ha h1e_ne) (one_add_ecc_cos_pos he).ne'
  have hcos_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ Real.cos (ν p.1)) S :=
    Real.continuous_cos.comp_continuousOn hν_S
  have hsin_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ Real.sin (ν p.1)) S :=
    Real.continuous_sin.comp_continuousOn hν_S
  have hr_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ keplerRadius a e (ν p.1)) S :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hcos_S))
      fun p _ ↦ (one_add_ecc_cos_pos he).ne'
  have hνdot_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ trueAnomalyRate μ a e (ν p.1)) S :=
    (continuousOn_const.mul ((continuousOn_const.add
      (continuousOn_const.mul hcos_S)).pow 2)).div_const _
  have hνddot_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ trueAnomalyAccel μ a e (ν p.1)) S :=
    ((continuousOn_const.mul hsin_S).mul
      ((continuousOn_const.add (continuousOn_const.mul hcos_S)).pow 3)).div_const _
  have hq_S : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ relPos p.2 k) S := fun k ↦
    hx_S (Fin.castAdd 3 k)
  have hqd_S : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ relVel p.2 k) S := fun k ↦
    hx_S (Fin.natAdd 3 k)
  have hnl2_S : ∀ k : Fin 3,
      ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ cwhNonlinear2 (relPos p.2) k) S := fun k ↦ by
    fin_cases k
    · exact ((continuousOn_const.mul ((hq_S 0).pow 2)).add ((hq_S 1).pow 2)).add ((hq_S 2).pow 2)
    · exact (continuousOn_const.mul (hq_S 0)).mul (hq_S 1)
    · exact (continuousOn_const.mul (hq_S 0)).mul (hq_S 2)
  have hnl3_S : ∀ k : Fin 3,
      ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ cwhNonlinear3 (relPos p.2) k) S := fun k ↦ by
    fin_cases k
    · exact ((continuousOn_const.mul ((hq_S 0).pow 3)).sub
        ((continuousOn_const.mul (hq_S 0)).mul ((hq_S 1).pow 2))).sub
        ((continuousOn_const.mul (hq_S 0)).mul ((hq_S 2).pow 2))
    · exact ((continuousOn_const.mul ((hq_S 0).pow 2)).mul (hq_S 1)).add
        (continuousOn_const.mul (((hq_S 1).pow 3).add ((hq_S 1).mul ((hq_S 2).pow 2))))
    · exact ((continuousOn_const.mul ((hq_S 0).pow 2)).mul (hq_S 2)).add
        (continuousOn_const.mul ((((hq_S 1).pow 2).mul (hq_S 2)).add ((hq_S 2).pow 3)))
  have hnl_S : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦
      ((3 * μ / (2 * keplerRadius a e (ν p.1) ^ 4)) • cwhNonlinear2 (relPos p.2) +
        (μ / keplerRadius a e (ν p.1) ^ 5) • cwhNonlinear3 (relPos p.2)) k) S := fun k ↦
    ((continuousOn_const.div (continuousOn_const.mul (hr_S.pow 4))
        fun p _ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 4 (hr_ne p))).mul (hnl2_S k)).add
      ((continuousOn_const.div (hr_S.pow 5) fun p _ ↦ pow_ne_zero 5 (hr_ne p)).mul (hnl3_S k))
  have hμr3_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ μ / keplerRadius a e (ν p.1) ^ 3) S :=
    continuousOn_const.div (hr_S.pow 3) fun p _ ↦ pow_ne_zero 3 (hr_ne p)
  simp only [thTimeDomainAccel_def, Pi.zero_apply]
  split_ifs
  · exact ((((((continuousOn_const.mul hνdot_S).mul (hqd_S 1)).add
      ((hνdot_S.pow 2).mul (hq_S 0))).add (hνddot_S.mul (hq_S 1))).add
      ((continuousOn_const.mul hμr3_S).mul (hq_S 0))).add continuousOn_const).add (hnl_S 0)
  · exact ((((((continuousOn_const.mul hνdot_S).mul (hqd_S 0)).neg.sub
      (hνddot_S.mul (hq_S 0))).add ((hνdot_S.pow 2).mul (hq_S 1))).sub
      (hμr3_S.mul (hq_S 1))).add continuousOn_const).add (hnl_S 1)
  · exact ((hμr3_S.mul (hq_S 2)).neg.add continuousOn_const).add (hnl_S 2)

/-- Under piecewise continuity of `ν` on `[τ₁, τ₁ + Δτ]` and elliptic parameters `a ≠ 0`,
`e² < 1`, `(t, x) ↦ thTimeDomainBlockRHS μ a e ν t 0 x` is jointly continuous off a finite
set of times on `[τ₁, τ₁ + Δτ] ×ˢ Set.univ`. -/
theorem continuousOn_uncurry_thTimeDomainBlockRHS {μ a e : ℝ} (ha : a ≠ 0) (he : e ^ 2 < 1)
    {ν : ℝ → ℝ} {τ₁ Δτ : ℝ} (hν_pc : IsPiecewiseContinuousOn ν (Icc τ₁ (τ₁ + Δτ))) :
    ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fun t x ↦ thTimeDomainBlockRHS μ a e ν t 0 x)
        ((Icc τ₁ (τ₁ + Δτ) \ (Kf : Set ℝ)) ×ˢ Set.univ) := by
  obtain ⟨Kf, hKf⟩ := hν_pc
  refine ⟨Kf, ?_⟩
  let S : Set (ℝ × (Fin 6 → ℝ)) := (Icc τ₁ (τ₁ + Δτ) \ (Kf : Set ℝ)) ×ˢ Set.univ
  have hν_S : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ ν p.1) S :=
    hKf.comp continuousOn_fst fun _ hp ↦ hp.1
  have hqd_S : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ relVel p.2 k) S := fun k ↦
    ((continuous_apply (Fin.natAdd 3 k)).comp_continuousOn continuousOn_snd)
  rw [continuousOn_pi]
  intro i
  dsimp only [Function.uncurry_def, thTimeDomainBlockRHS]
  split_ifs with hi
  · exact hqd_S ⟨i.1, hi⟩
  · exact continuousOn_thTimeDomainAccel_coord ha he hν_S ⟨i.1 - 3, by omega⟩

/-- **Theorem 1 instantiated on circular third-order CWH dynamics (`§5.1`)**:
for reference/realization trajectories `(ξRef, uRef)` and `(ξReal, 0)` of `cwhThirdOrderBlockRHS`
with piecewise-continuous `uRef`, `(A1)–(A4)`, and `0 < Δτ ≤ δτ_max`, the Riccati envelope and
`ε`-relative remainder bounds hold on `[τ₁, τ₁ + Δτ]`. -/
theorem cwhThirdOrderBlockRHS_certificate
    {n R₀ : ℝ} {ξRef ξReal : ℝ → Fin 6 → ℝ} {uRef : ℝ → Fin 3 → ℝ}
    {τ₁ Δτ ρ α H fmin fmax ε : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin)
    (hδρ : safeRadius ε α H fmin ≤ ρ) (hΔτ_pos : 0 < Δτ)
    (hΔτ_le : Δτ ≤ maxMissedThrustDuration α H fmax (safeRadius ε α H fmin))
    (hinit : ξReal τ₁ = ξRef τ₁)
    (hξRef_cont : ContinuousOn ξRef (Icc τ₁ (τ₁ + Δτ)))
    (hξReal_cont : ContinuousOn ξReal (Icc τ₁ (τ₁ + Δτ)))
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc τ₁ (τ₁ + Δτ)))
    {F : Finset ℝ}
    (hξRef_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξRef (cwhThirdOrderBlockRHS n R₀ (uRef t) (ξRef t)) t)
    (hξReal_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξReal (cwhThirdOrderBlockRHS n R₀ 0 (ξReal t)) t)
    (hA_bd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖fderiv ℝ (cwhThirdOrderBlockRHS n R₀ 0) (ξRef t)‖ ≤ α)
    (hHess : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) ρ,
      ‖fderiv ℝ (fderiv ℝ (cwhThirdOrderBlockRHS n R₀ 0)) z‖ ≤ H)
    (hBu_lo : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖uRef t‖)
    (hBu_hi : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖uRef t‖ ≤ fmax) :
    ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖ξReal t - ξRef t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) ∧
      riccatiEnvelope α H fmax (t - τ₁) ≤ safeRadius ε α H fmin ∧
      ‖Convex.taylorRemainder (cwhThirdOrderBlockRHS n R₀ 0) (ξReal t) (ξRef t)‖ ≤
        ε * ‖fderiv ℝ (cwhThirdOrderBlockRHS n R₀ 0) (ξRef t) (ξReal t - ξRef t) +
          cwControlCLM (-uRef t)‖ := by
  let fNat : ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun _ x ↦ cwhThirdOrderBlockRHS n R₀ 0 x
  let B : ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 6 → ℝ) := fun _ ↦ cwControlCLM
  have hf_cd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ContDiffOn ℝ 2 (fNat t) Set.univ := fun _ _ ↦
    contDiffOn_cwhThirdOrderBlockRHS n R₀
  have hf_pc : ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fNat) ((Icc τ₁ (τ₁ + Δτ) \ (Kf : Set ℝ)) ×ˢ Set.univ) :=
    ⟨∅, (contDiffOn_cwhThirdOrderBlockRHS n R₀).continuousOn.comp continuousOn_snd
      fun _ _ ↦ Set.mem_univ _⟩
  have hξRef_d : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξRef (fNat t (ξRef t) + B t (uRef t)) t := fun t ht ↦
    (hξRef_deriv t ht).congr_deriv (cwhThirdOrderBlockRHS_controlAffine_eq n R₀ (uRef t) (ξRef t))
  have hξReal_d : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξReal (fNat t (ξReal t) + B t 0) t := fun t ht ↦
    (hξReal_deriv t ht).congr_deriv (by
      rw [cwhThirdOrderBlockRHS_controlAffine_eq, map_zero, add_zero])
  have hBu_lo' : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖B t (-uRef t)‖ := fun t ht ↦ by
    dsimp [B]; rw [norm_cwControlCLM_apply, norm_neg]; exact hBu_lo t ht
  have hBu_hi' : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖B t (-uRef t)‖ ≤ fmax := fun t ht ↦ by
    dsimp [B]; rw [norm_cwControlCLM_apply, norm_neg]; exact hBu_hi t ht
  exact maximum_missed_thrust_duration_certificate_of_trajectories isOpen_univ hf_cd hf_pc
    hε hα hH hfmin hδρ hΔτ_pos hΔτ_le (fun _ _ ↦ Set.subset_univ _) hinit hξRef_cont hξReal_cont
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) huRef_pc hξRef_d hξReal_d
    hA_bd hHess hBu_lo' hBu_hi'

/-- **Theorem 1 instantiated on time-varying eccentric Tschauner–Hempel dynamics (`§5.1`, `§5.6`)**:
for elliptic parameters `a ≠ 0`, `e² < 1`, piecewise-continuous true anomaly `ν`, trajectories
`(ξRef, uRef)` and `(ξReal, 0)` of `thTimeDomainBlockRHS μ a e ν`, piecewise-continuous `uRef`,
`(A1)–(A4)`, and `0 < Δτ ≤ δτ_max`, the Riccati envelope and `ε`-relative remainder bounds hold
throughout `[τ₁, τ₁ + Δτ]`. -/
theorem thTimeDomainBlockRHS_certificate
    {μ a e : ℝ} (ha : a ≠ 0) (he : e ^ 2 < 1) {ν : ℝ → ℝ}
    {ξRef ξReal : ℝ → Fin 6 → ℝ} {uRef : ℝ → Fin 3 → ℝ}
    {τ₁ Δτ ρ α H fmin fmax ε : ℝ}
    (hν_pc : IsPiecewiseContinuousOn ν (Icc τ₁ (τ₁ + Δτ)))
    (hε : 0 < ε) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin)
    (hδρ : safeRadius ε α H fmin ≤ ρ) (hΔτ_pos : 0 < Δτ)
    (hΔτ_le : Δτ ≤ maxMissedThrustDuration α H fmax (safeRadius ε α H fmin))
    (hinit : ξReal τ₁ = ξRef τ₁)
    (hξRef_cont : ContinuousOn ξRef (Icc τ₁ (τ₁ + Δτ)))
    (hξReal_cont : ContinuousOn ξReal (Icc τ₁ (τ₁ + Δτ)))
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc τ₁ (τ₁ + Δτ)))
    {F : Finset ℝ}
    (hξRef_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξRef (thTimeDomainBlockRHS μ a e ν t (uRef t) (ξRef t)) t)
    (hξReal_deriv : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξReal (thTimeDomainBlockRHS μ a e ν t 0 (ξReal t)) t)
    (hA_bd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖fderiv ℝ (thTimeDomainBlockRHS μ a e ν t 0) (ξRef t)‖ ≤ α)
    (hHess : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) ρ,
      ‖fderiv ℝ (fderiv ℝ (thTimeDomainBlockRHS μ a e ν t 0)) z‖ ≤ H)
    (hBu_lo : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖uRef t‖)
    (hBu_hi : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖uRef t‖ ≤ fmax) :
    ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖ξReal t - ξRef t‖ ≤ riccatiEnvelope α H fmax (t - τ₁) ∧
      riccatiEnvelope α H fmax (t - τ₁) ≤ safeRadius ε α H fmin ∧
      ‖Convex.taylorRemainder (thTimeDomainBlockRHS μ a e ν t 0) (ξReal t) (ξRef t)‖ ≤
        ε * ‖fderiv ℝ (thTimeDomainBlockRHS μ a e ν t 0) (ξRef t) (ξReal t - ξRef t) +
          cwControlCLM (-uRef t)‖ := by
  let fNat : ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun t x ↦ thTimeDomainBlockRHS μ a e ν t 0 x
  let B : ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 6 → ℝ) := fun _ ↦ cwControlCLM
  have hf_cd : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ContDiffOn ℝ 2 (fNat t) Set.univ := fun t _ ↦
    contDiffOn_thTimeDomainBlockRHS μ a e ν t
  have hf_pc : ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fNat) ((Icc τ₁ (τ₁ + Δτ) \ (Kf : Set ℝ)) ×ˢ Set.univ) :=
    continuousOn_uncurry_thTimeDomainBlockRHS ha he hν_pc
  have hξRef_d : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξRef (fNat t (ξRef t) + B t (uRef t)) t := fun t ht ↦
    (hξRef_deriv t ht).congr_deriv
      (thTimeDomainBlockRHS_controlAffine_eq μ a e ν t (uRef t) (ξRef t))
  have hξReal_d : ∀ t ∈ Ioo τ₁ (τ₁ + Δτ) \ (F : Set ℝ),
      HasDerivAt ξReal (fNat t (ξReal t) + B t 0) t := fun t ht ↦
    (hξReal_deriv t ht).congr_deriv (by
      rw [thTimeDomainBlockRHS_controlAffine_eq, map_zero, add_zero])
  have hBu_lo' : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖B t (-uRef t)‖ := fun t ht ↦ by
    dsimp [B]; rw [norm_cwControlCLM_apply, norm_neg]; exact hBu_lo t ht
  have hBu_hi' : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖B t (-uRef t)‖ ≤ fmax := fun t ht ↦ by
    dsimp [B]; rw [norm_cwControlCLM_apply, norm_neg]; exact hBu_hi t ht
  exact maximum_missed_thrust_duration_certificate_of_trajectories isOpen_univ hf_cd hf_pc
    hε hα hH hfmin hδρ hΔτ_pos hΔτ_le (fun _ _ ↦ Set.subset_univ _) hinit hξRef_cont hξReal_cont
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) huRef_pc hξRef_d hξReal_d
    hA_bd hHess hBu_lo' hBu_hi'

end RelativeMotionCertificates

section WitnessesAndErrata

/-- **Intended-domain non-vacuity witness for `thm:maximum_missed_thrust_duration`**:
with nonlinear `C²` drift `fNat t x = x ^ 2 / 2`, `B t = id`, `τ₁ = 1`, `ξRef ≡ 2`, `uRef ≡ -2`,
`ξReal t = 2 / (2 - t)` (`uReal ≡ 0`), `α = 2`, `H = 1`, `fmin = fmax = 2`, `ε = 1 / 2`, `ρ = 1`,
and `Δτ = maxMissedThrustDuration 2 1 2 (safeRadius (1 / 2) 2 1 2)`, all hypotheses and
conclusions of `maximum_missed_thrust_duration_certificate_of_trajectories` hold simultaneously on
`[1, 1 + Δτ]`, with `0 < safeRadius (1 / 2) 2 1 2 < 1` and `0 < Δτ < 1`. -/
theorem exists_nonlinear_certificate_witness :
    let fNat : ℝ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x ^ 2
    let B : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let ξRef : ℝ → ℝ := fun _ ↦ 2
    let uRef : ℝ → ℝ := fun _ ↦ -2
    let ξReal : ℝ → ℝ := fun t ↦ 2 / (2 - t)
    let δ : ℝ := safeRadius (1 / 2) 2 1 2
    let Δτ : ℝ := maxMissedThrustDuration 2 1 2 δ
    0 < δ ∧ δ < 1 ∧ 0 < Δτ ∧ Δτ < 1 ∧
      ∀ t ∈ Icc (1 : ℝ) (1 + Δτ),
        ‖ξReal t - ξRef t‖ ≤ riccatiEnvelope 2 1 2 (t - 1) ∧
        riccatiEnvelope 2 1 2 (t - 1) ≤ δ ∧
        ‖Convex.taylorRemainder (fNat t) (ξReal t) (ξRef t)‖ ≤
          (1 / 2 : ℝ) * ‖fderiv ℝ (fNat t) (ξRef t) (ξReal t - ξRef t) + B t (-uRef t)‖ := by
  intro fNat B ξRef uRef ξReal δ Δτ
  have hdisc : riccatiDisc 2 1 2 = 0 := by rw [riccatiDisc_def]; norm_num
  have hδ_pos : 0 < δ := safeRadius_pos (by norm_num) (by norm_num) one_pos (by norm_num)
  have hδ_lt : δ < 1 := by
    have hhat : δ = safeRadiusHat (1 / 2) 2 1 2 :=
      safeRadius_eq_hat (by norm_num) one_pos (by norm_num)
    have h1 : safeRadiusHat (1 / 2) 2 1 2 < 2 / 2 :=
      safeRadiusHat_lt_div (by norm_num) (by norm_num) one_pos (by norm_num)
    linarith
  have hbu_eq : riccatiBlowUpTime 2 1 2 = 1 := by
    rw [riccatiBlowUpTime_of_zeroDisc hdisc]; norm_num
  have hΔτ_bu := maxMissedThrustDuration_pos_lt_blowUpTime (by norm_num : (0 : ℝ) ≤ 2) one_pos
    (by norm_num : (0 : ℝ) < 2) hδ_pos
  have hΔτ_lt : Δτ < 1 := hbu_eq ▸ hΔτ_bu.2
  have hf_cont : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ContDiffOn ℝ 2 (fNat t) Set.univ := fun _ _ ↦
    contDiffOn_const.mul (contDiffOn_id.pow 2)
  have hf_pc : ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fNat)
        ((Icc (1 : ℝ) (1 + Δτ) \ (Kf : Set ℝ)) ×ˢ Set.univ) :=
    ⟨∅, (continuous_const.mul (continuous_snd.pow 2)).continuousOn⟩
  have hf_fderiv : ∀ t x : ℝ, fderiv ℝ (fNat t) x = ContinuousLinearMap.lsmul ℝ ℝ x := fun _ x ↦ by
    have hd : HasDerivAt (fNat 0) x x := by
      simpa [fNat] using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    rw [show ContinuousLinearMap.lsmul ℝ ℝ x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x by
      ext; simp]
    exact hd.hasFDerivAt.fderiv
  have hA_bd : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ‖fderiv ℝ (fNat t) (ξRef t)‖ ≤ 2 := fun t _ ↦ by
    rw [hf_fderiv t (ξRef t)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    simp [ξRef, Real.norm_eq_abs]
  have hHess : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) 1,
      ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ 1 := fun t _ z _ ↦ by
    have hfn : fderiv ℝ (fNat t) = ⇑(ContinuousLinearMap.lsmul ℝ ℝ) := funext (hf_fderiv t)
    rw [hfn, (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp
  have hξReal_cont : ContinuousOn ξReal (Icc (1 : ℝ) (1 + Δτ)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
      linarith [ht.2, hΔτ_lt]
  have hξReal_deriv : ∀ t ∈ Ioo (1 : ℝ) (1 + Δτ) \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt ξReal (fNat t (ξReal t) + B t 0) t := fun t ht ↦ by
    have hne : 2 - t ≠ 0 := by linarith [ht.1.2, hΔτ_lt]
    have hden : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 2
    refine ((hasDerivAt_const t (2 : ℝ)).div hden hne).congr_deriv ?_
    simp only [fNat, B, ξReal, map_zero, add_zero, zero_mul, zero_sub]
    field_simp [hne]
  have hcert := maximum_missed_thrust_duration_certificate_of_trajectories isOpen_univ
    (B := B) (ξRef := ξRef) (ξReal := ξReal) (uRef := uRef)
    (τ₁ := 1) (Δτ := Δτ) (ρ := 1) (α := 2) (H := 1) (fmin := 2) (fmax := 2) (ε := 1 / 2)
    hf_cont hf_pc (by norm_num) (by norm_num) one_pos (by norm_num) hδ_lt.le hΔτ_bu.1 le_rfl
    (fun _ _ ↦ Set.subset_univ _) (by norm_num [ξRef])
    continuousOn_const hξReal_cont
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (F := (∅ : Finset ℝ))
    (fun t _ ↦ (hasDerivAt_const t (2 : ℝ)).congr_deriv (by
      simp [fNat, B, ξRef, uRef]; norm_num))
    hξReal_deriv hA_bd hHess
    (fun _ _ ↦ by norm_num [B, uRef]) (fun _ _ ↦ by norm_num [B, uRef])
  exact ⟨hδ_pos, hδ_lt, hΔτ_bu.1, hΔτ_lt, hcert⟩

/-- **Non-autonomous + piecewise-continuous intended-domain non-vacuity witness**:
with genuinely time-varying nonlinear `C²` drift `fNat t x = (1 / 2) * sin t * x + (1 / 2) * x ^ 2`,
`B t = id`, `τ₁ = 1`, `ξReal ≡ 0`, and piecewise-linear reference trajectory `ξRef` having an
interior control switch at `1 + Δτ / 2` (so `uRef` is piecewise continuous yet `¬ ContinuousOn` on
`[1, 1 + Δτ]`), all hypotheses and conclusions of
`maximum_missed_thrust_duration_certificate_of_trajectories` hold simultaneously on `[1, 1 + Δτ]`.
-/
theorem exists_nonautonomous_pc_certificate_witness :
    let fNat : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * Real.sin t * x + (1 / 2 : ℝ) * x ^ 2
    let B : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let δ : ℝ := safeRadius (1 / 2) 2 1 1
    let Δτ : ℝ := maxMissedThrustDuration 2 1 2 δ
    let tMid : ℝ := 1 + Δτ / 2
    let ξRef : ℝ → ℝ := fun t ↦
      if t ≤ tMid then (5 / 4 : ℝ) * (t - 1) else (5 / 4 : ℝ) * (Δτ / 2) + (3 / 2 : ℝ) * (t - tMid)
    let uRef : ℝ → ℝ := fun t ↦ (if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2) - fNat t (ξRef t)
    let ξReal : ℝ → ℝ := fun _ ↦ 0
    0 < δ ∧ δ < 1 / 2 ∧ 0 < Δτ ∧ Δτ < 1 / 4 ∧
      IsPiecewiseContinuousOn uRef (Icc 1 (1 + Δτ)) ∧
      ¬ ContinuousOn uRef (Icc 1 (1 + Δτ)) ∧
      ∀ t ∈ Icc (1 : ℝ) (1 + Δτ),
        ‖ξReal t - ξRef t‖ ≤ riccatiEnvelope 2 1 2 (t - 1) ∧
        riccatiEnvelope 2 1 2 (t - 1) ≤ δ ∧
        ‖Convex.taylorRemainder (fNat t) (ξReal t) (ξRef t)‖ ≤
          (1 / 2 : ℝ) * ‖fderiv ℝ (fNat t) (ξRef t) (ξReal t - ξRef t) + B t (-uRef t)‖ := by
  intro fNat B δ Δτ tMid ξRef uRef ξReal
  have hdisc : riccatiDisc 2 1 2 = 0 := by rw [riccatiDisc_def]; norm_num
  have hδ_pos : 0 < δ := safeRadius_pos (by norm_num) (by norm_num) one_pos (by norm_num)
  have hδ_lt : δ < 1 / 2 := by
    have hhat : δ = safeRadiusHat (1 / 2) 2 1 1 :=
      safeRadius_eq_hat (by norm_num) one_pos (by norm_num)
    have h1 : safeRadiusHat (1 / 2) 2 1 1 < 1 / 2 :=
      safeRadiusHat_lt_div (by norm_num) (by norm_num) one_pos (by norm_num)
    linarith
  have hΔτ_bu := maxMissedThrustDuration_pos_lt_blowUpTime (by norm_num : (0 : ℝ) ≤ 2) one_pos
    (by norm_num : (0 : ℝ) < 2) hδ_pos
  have hΔτ_eq : Δτ = δ / (δ + 2) := by
    dsimp [Δτ]; rw [maxMissedThrustDuration_of_zeroDisc hdisc]; ring
  have hΔτ_lt5 : Δτ < 1 / 5 := by
    rw [hΔτ_eq, div_lt_iff₀ (by linarith)]
    linarith
  have hΔτ_lt : Δτ < 1 / 4 := hΔτ_lt5.trans (by norm_num)
  have hf_cont : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ContDiffOn ℝ 2 (fNat t) Set.univ := fun _ _ ↦
    ((contDiffOn_const.mul contDiffOn_id).add (contDiffOn_const.mul (contDiffOn_id.pow 2)))
  have hf_pc : ∃ Kf : Finset ℝ,
      ContinuousOn (Function.uncurry fNat)
        ((Icc (1 : ℝ) (1 + Δτ) \ (Kf : Set ℝ)) ×ˢ Set.univ) :=
    ⟨∅, ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      continuous_snd).add (continuous_const.mul (continuous_snd.pow 2)) |>.continuousOn⟩
  have hf_fderiv : ∀ t x : ℝ,
      fderiv ℝ (fNat t) x = ContinuousLinearMap.lsmul ℝ ℝ ((1 / 2 : ℝ) * Real.sin t + x) :=
    fun t x ↦ by
      have hd : HasDerivAt (fNat t) ((1 / 2 : ℝ) * Real.sin t + x) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sin t * y)
            ((1 / 2 : ℝ) * Real.sin t) x := by
          simpa using (hasDerivAt_id' x).const_mul ((1 / 2 : ℝ) * Real.sin t)
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
          simpa using (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
        exact h1.add h2
      rw [show ContinuousLinearMap.lsmul ℝ ℝ ((1 / 2 : ℝ) * Real.sin t + x) =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 / 2 : ℝ) * Real.sin t + x) by
        ext; simp]
      exact hd.hasFDerivAt.fderiv
  have hξRef_cont : ContinuousOn ξRef (Icc 1 (1 + Δτ)) := by
    refine Continuous.continuousOn ?_
    have hmatch : (5 / 4 : ℝ) * (tMid - 1) = (5 / 4 : ℝ) * (Δτ / 2) + (3 / 2 : ℝ) * (tMid - tMid) :=
      by simp [tMid]
    exact Continuous.if_le (continuous_const.mul (continuous_id.sub continuous_const))
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      continuous_id continuous_const fun x hx ↦ by subst hx; exact hmatch
  have hξRef_bounds : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), 0 ≤ ξRef t ∧ ξRef t ≤ 11 / 40 := by
    intro t ht
    dsimp [ξRef]
    split_ifs with hle
    · constructor
      · exact mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1)
      · have ht_sub : t - 1 ≤ Δτ / 2 := by linarith [hle, show tMid = 1 + Δτ / 2 from rfl]
        nlinarith [ht_sub, hΔτ_lt5]
    · have ht_gt : tMid < t := lt_of_not_ge hle
      constructor
      · have h1 : 0 ≤ (5 / 4 : ℝ) * (Δτ / 2) := mul_nonneg (by norm_num) (by linarith [hΔτ_bu.1])
        have h2 : 0 ≤ (3 / 2 : ℝ) * (t - tMid) := mul_nonneg (by norm_num) (sub_nonneg.mpr ht_gt.le)
        linarith
      · have ht_sub : t - tMid ≤ Δτ / 2 := by linarith [ht.2, show tMid = 1 + Δτ / 2 from rfl]
        nlinarith [ht_sub, hΔτ_lt5, hΔτ_bu.1]
  have hA_bd : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ‖fderiv ℝ (fNat t) (ξRef t)‖ ≤ 2 := fun t ht ↦ by
    rw [hf_fderiv t (ξRef t)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hξ : 0 ≤ ξRef t ∧ ξRef t ≤ 11 / 40 := hξRef_bounds t ht
    have hcoeff : |(1 / 2 : ℝ) * Real.sin t + ξRef t| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp hsin).1], by linarith [(abs_le.mp hsin).2]⟩
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg y)
  have hHess : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) 1,
      ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ 1 := fun t _ z _ ↦ by
    let L₀ : ℝ →L[ℝ] ℝ := ((1 / 2 : ℝ) * Real.sin t) • (1 : ℝ →L[ℝ] ℝ)
    have hfn : fderiv ℝ (fNat t) = fun x ↦ L₀ + ContinuousLinearMap.lsmul ℝ ℝ x := by
      funext x
      apply ContinuousLinearMap.ext
      intro y
      rw [hf_fderiv t x]
      simp [L₀]
    have hd : HasFDerivAt (fderiv ℝ (fNat t)) (ContinuousLinearMap.lsmul ℝ ℝ) z := by
      rw [hfn]
      exact ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)).hasFDerivAt).const_add L₀
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp
  have huRef_pc : IsPiecewiseContinuousOn uRef (Icc 1 (1 + Δτ)) := by
    refine ⟨{tMid}, ?_⟩
    rw [Finset.coe_singleton]
    have hstep : ContinuousOn (fun t : ℝ ↦ if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2)
        (Icc 1 (1 + Δτ) \ ({tMid} : Set ℝ)) := by
      intro t ht
      rcases lt_or_gt_of_ne (fun h ↦ ht.2 (Set.mem_singleton_iff.mpr h)) with hlt | hgt
      · refine ContinuousAt.continuousWithinAt ?_
        refine (continuousAt_const (y := (5 / 4 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [hs.le]
      · refine ContinuousAt.continuousWithinAt ?_
        refine (continuousAt_const (y := (3 / 2 : ℝ))).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [not_le.mpr hs]
    have hf_s : ContinuousOn (fun t ↦ fNat t (ξRef t)) (Icc 1 (1 + Δτ) \ ({tMid} : Set ℝ)) :=
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn continuousOn_id)).mul
        (hξRef_cont.mono sdiff_subset)).add
        (continuousOn_const.mul ((hξRef_cont.mono sdiff_subset).pow 2))
    change ContinuousOn (fun t ↦ (if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2) - fNat t (ξRef t))
      (Icc 1 (1 + Δτ) \ ({tMid} : Set ℝ))
    exact hstep.sub hf_s
  have huRef_not_cont : ¬ ContinuousOn uRef (Icc 1 (1 + Δτ)) := by
    intro hcont
    have htMid_mem : tMid ∈ Icc (1 : ℝ) (1 + Δτ) := by
      dsimp [tMid]; exact ⟨by linarith [hΔτ_bu.1], by linarith [hΔτ_bu.1]⟩
    have hf_cont_t : ContinuousOn (fun t ↦ fNat t (ξRef t)) (Icc 1 (1 + Δτ)) :=
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn continuousOn_id)).mul
        hξRef_cont).add (continuousOn_const.mul (hξRef_cont.pow 2))
    have hstep_cont : ContinuousOn (fun t : ℝ ↦ if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2)
        (Icc 1 (1 + Δτ)) := by
      have heq : (fun t : ℝ ↦ if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2) =
          fun t ↦ uRef t + fNat t (ξRef t) := by ext t; simp [uRef]
      rw [heq]
      exact hcont.add hf_cont_t
    have hIoo : Icc (1 : ℝ) (1 + Δτ) ∈ 𝓝 tMid := by
      dsimp [tMid]; exact Icc_mem_nhds (by linarith [hΔτ_bu.1]) (by linarith [hΔτ_bu.1])
    have htend := (hstep_cont tMid htMid_mem).continuousAt hIoo |>.tendsto
    have hlim_hi : Tendsto (fun _ : ℝ ↦ (3 / 2 : ℝ)) (𝓝[>] tMid) (𝓝 (5 / 4 : ℝ)) := by
      have hev : (fun t : ℝ ↦ if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2) =ᶠ[𝓝[>] tMid]
          fun _ ↦ (3 / 2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [not_le.mpr ht]
      have h1 : Tendsto (fun t : ℝ ↦ if t ≤ tMid then (5 / 4 : ℝ) else 3 / 2) (𝓝[>] tMid)
          (𝓝 (5 / 4 : ℝ)) := by
        simpa [tMid] using htend.mono_left nhdsWithin_le_nhds
      exact h1.congr' hev
    have h_eq : (3 / 2 : ℝ) = 5 / 4 := tendsto_const_nhds_iff.mp hlim_hi
    norm_num at h_eq
  have hξRef_deriv : ∀ t ∈ Ioo 1 (1 + Δτ) \ (({tMid} : Finset ℝ) : Set ℝ),
      HasDerivAt ξRef (fNat t (ξRef t) + B t (uRef t)) t := fun t ht ↦ by
    have hne : t ≠ tMid := fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : HasDerivAt (fun s : ℝ ↦ (5 / 4 : ℝ) * (s - 1)) (5 / 4 : ℝ) t :=
        (((hasDerivAt_id' t).sub_const 1).const_mul (5 / 4 : ℝ)).congr_deriv (by ring)
      have hev : ξRef =ᶠ[𝓝 t] fun s : ℝ ↦ (5 / 4 : ℝ) * (s - 1) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [ξRef, hs.le]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [B, uRef, hlt.le]
    · have hd : HasDerivAt
          (fun s : ℝ ↦ (5 / 4 : ℝ) * (Δτ / 2) + (3 / 2 : ℝ) * (s - tMid)) (3 / 2 : ℝ) t :=
        ((((hasDerivAt_id' t).sub_const tMid).const_mul (3 / 2 : ℝ)).const_add
          ((5 / 4 : ℝ) * (Δτ / 2))).congr_deriv (by ring)
      have hev : ξRef =ᶠ[𝓝 t]
          fun s : ℝ ↦ (5 / 4 : ℝ) * (Δτ / 2) + (3 / 2 : ℝ) * (s - tMid) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [ξRef, not_le.mpr hs]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [B, uRef, not_le.mpr hgt]
  have hfNat_bd : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), |fNat t (ξRef t)| ≤ 1 / 4 := fun t ht ↦ by
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hξ : 0 ≤ ξRef t ∧ ξRef t ≤ 11 / 40 := hξRef_bounds t ht
    have h1 : |(1 / 2 : ℝ) * Real.sin t * ξRef t| ≤ 11 / 80 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hξ.1]
      nlinarith [hsin]
    have h2 : |(1 / 2 : ℝ) * (ξRef t) ^ 2| ≤ 121 / 3200 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_sq]
      nlinarith [hξ.1, hξ.2]
    dsimp [fNat]
    have htri := abs_add_le ((1 / 2 : ℝ) * Real.sin t * ξRef t) ((1 / 2 : ℝ) * ξRef t ^ 2)
    linarith
  have hBu_lo : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), (1 : ℝ) ≤ ‖B t (-uRef t)‖ := fun t ht ↦ by
    have hfb := (abs_le.mp (hfNat_bd t ht)).2
    dsimp [B, uRef]
    rw [abs_neg]
    split_ifs
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (le_abs_self _)
  have hBu_hi : ∀ t ∈ Icc (1 : ℝ) (1 + Δτ), ‖B t (-uRef t)‖ ≤ 2 := fun t ht ↦ by
    have hfb := abs_le.mp (hfNat_bd t ht)
    dsimp [B, uRef]
    rw [abs_neg, abs_le]
    split_ifs <;> constructor <;> linarith
  have hinit_eq : ξReal 1 = ξRef 1 := by
    have h1le : (1 : ℝ) ≤ tMid := by dsimp [tMid]; linarith [hΔτ_bu.1]
    simp [ξReal, ξRef, h1le]
  have hcert := maximum_missed_thrust_duration_certificate_of_trajectories isOpen_univ
    (B := B) (ξRef := ξRef) (ξReal := ξReal) (uRef := uRef)
    (τ₁ := 1) (Δτ := Δτ) (ρ := 1) (α := 2) (H := 1) (fmin := 1) (fmax := 2) (ε := 1 / 2)
    hf_cont hf_pc (by norm_num) (by norm_num) one_pos (by norm_num) (by linarith) hΔτ_bu.1 le_rfl
    (fun _ _ ↦ Set.subset_univ _) hinit_eq hξRef_cont continuousOn_const
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) huRef_pc
    (F := ({tMid} : Finset ℝ)) hξRef_deriv
    (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [fNat, B, ξReal]))
    hA_bd hHess hBu_lo hBu_hi
  exact ⟨hδ_pos, hδ_lt, hΔτ_bu.1, hΔτ_lt, huRef_pc, huRef_not_cont, hcert⟩

/-- **Errata 3(a) counterexample (`lem:lemma_3` unshifted time `t` vs `t - τ₁`)**:
evaluating the closed-form envelope formulas `eq:lemma_3_case_1`, `eq:lemma_3_case_2`, and
`eq:lemma_3_case_3` at `t = τ₁ = 1 / 8 > 0` instead of `t - τ₁ = 0` yields strictly positive
values in all three discriminant regimes (`Δ > 0`, `Δ = 0`, `Δ < 0`), violating `ρ̄(τ₁) = 0`. -/
theorem lemma3_unshifted_nonzero_at_tau1_counterexample :
    (0 < riccatiDisc 3 1 2 ∧ 0 < riccatiEnvelope 3 1 2 (1 / 8)) ∧
    (riccatiDisc 2 1 2 = 0 ∧ 0 < riccatiEnvelope 2 1 2 (1 / 8)) ∧
    (riccatiDisc 0 1 2 < 0 ∧ 0 < riccatiEnvelope 0 1 2 (1 / 8)) := by
  have hΔ1 : 0 < riccatiDisc 3 1 2 := by rw [riccatiDisc_def]; norm_num
  have hΔ2 : riccatiDisc 2 1 2 = 0 := by rw [riccatiDisc_def]; norm_num
  have hΔ3 : riccatiDisc 0 1 2 < 0 := by rw [riccatiDisc_def]; norm_num
  have h1 : 0 < riccatiEnvelope 3 1 2 (1 / 8) := by
    rw [riccatiEnvelope_of_posDisc hΔ1, riccatiRoot_sub_eq one_ne_zero]
    have hroots := riccatiRoots_neg_of_posDisc (by norm_num : (0 : ℝ) ≤ 3) one_pos
      (by norm_num : (0 : ℝ) < 2) hΔ1
    set d := Real.sqrt (riccatiDisc 3 1 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ1
    have hd_lt : d < 3 := by
      calc d < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt hΔ1.le (by rw [riccatiDisc_def]; norm_num)
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hexp_gt : 1 < Real.exp (d * (1 / 8)) := Real.one_lt_exp_iff.mpr (by positivity)
    have hnum_pos : 0 < riccatiRootPos 3 1 2 * (1 - Real.exp (d * (1 / 8))) :=
      mul_pos_of_neg_of_neg hroots.2 (sub_neg.mpr hexp_gt)
    have hexp_lt : Real.exp (d * (1 / 8)) < 2 := by
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have hhalf := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at hhalf
        have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹)
          hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hexp_half
    have hr_lt : riccatiRootPos 3 1 2 / riccatiRootNeg 3 1 2 < 1 / 4 := by
      rw [riccatiRootPos_def, riccatiRootNeg_def]
      have hd_gt2 : 2 < d := by
        calc 2 = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < d := Real.sqrt_lt_sqrt (by norm_num) (by rw [riccatiDisc_def]; norm_num)
      rw [div_div_div_cancel_right₀ one_ne_zero, div_lt_iff_of_neg (by linarith : -3 - d < 0)]
      linarith
    have hden_pos :
        0 < 1 - riccatiRootPos 3 1 2 / riccatiRootNeg 3 1 2 * Real.exp (d * (1 / 8)) := by
      have hr_nn : 0 ≤ riccatiRootPos 3 1 2 / riccatiRootNeg 3 1 2 :=
        (div_pos_of_neg_of_neg hroots.2 (hroots.1.trans hroots.2)).le
      nlinarith
    exact div_pos hnum_pos hden_pos
  have h2 : 0 < riccatiEnvelope 2 1 2 (1 / 8) := by
    rw [riccatiEnvelope_of_zeroDisc hΔ2]; norm_num
  have h3 : 0 < riccatiEnvelope 0 1 2 (1 / 8) := by
    rw [riccatiEnvelope_of_negDisc hΔ3]
    have hγ : riccatiComplexFreq 0 1 2 = 2 := by
      rw [riccatiComplexFreq_def]; norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hφ : riccatiComplexPhase 0 1 2 = 0 := by rw [riccatiComplexPhase_def]; simp
    rw [hγ, hφ]
    have htan : 0 < Real.tan (1 / 8) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  exact ⟨⟨hΔ1, h1⟩, ⟨hΔ2, h2⟩, ⟨hΔ3, h3⟩⟩

/-- **Errata 3(b) counterexample (`lem:lemma_3` quadratic typo)**:
for `(α, H, fmax) = (2, 1, 2)`, the true characteristic equation `(H / 2) r² + α r + fmax = 0`
has discriminant `Δ = 0` and root `r₁ = -2`, whereas the stated quadratic `H r² + α r + fmax = 0`
has negative discriminant and no real roots (`1 * r² + 2 * r + 2 > 0` for all `r : ℝ`). -/
theorem lemma3_discriminant_quadratic_typo_counterexample :
    riccatiDisc 2 1 2 = 0 ∧ riccatiRootPos 2 1 2 = -2 ∧
      (1 / 2 : ℝ) * (riccatiRootPos 2 1 2) ^ 2 + 2 * riccatiRootPos 2 1 2 + 2 = 0 ∧
      ∀ r : ℝ, 0 < 1 * r ^ 2 + 2 * r + 2 := by
  have hΔ : riccatiDisc 2 1 2 = 0 := by rw [riccatiDisc_def]; norm_num
  have hr : riccatiRootPos 2 1 2 = -2 := by rw [riccatiRootPos_def, hΔ]; norm_num
  exact ⟨hΔ, hr, by rw [hr]; norm_num, fun r ↦ by nlinarith [sq_nonneg (r + 1)]⟩

/-- **Errata 3(c) counterexample (`eq:lemma_3_case_3` and `eq:Tmax-complex` missing `H / 2`)**:
for `(α, H, fmax, δ) = (0, 1, 1 / 2, 1)` (`Δ = -1 < 0`, `γ = 1`, `φ = 0`), the unscaled formula
`wPaper s = -(α / H) + γ * tan (γ * s + φ)` fails the Riccati ODE `w' = fmax + α w + (H / 2) w²`
at `s = 0`, and `TPaper = (1 / γ) * (arctan ((δ + α / H) / γ) - φ)` gives
`riccatiEnvelope 0 1 (1 / 2) TPaper < 1` and `TPaper ≠ maxMissedThrustDuration 0 1 (1 / 2) 1`. -/
theorem lemma3_case3_missing_half_H_counterexample :
    let wPaper : ℝ → ℝ := fun s ↦ (-(0 / 1)) + 1 * Real.tan (1 * s + 0)
    let TPaper : ℝ := (1 / 1) * (Real.arctan ((1 + 0 / 1) / 1) - 0)
    riccatiDisc 0 1 (1 / 2) < 0 ∧
      ¬ HasDerivAt wPaper (1 / 2 + 0 * wPaper 0 + (1 / 2) * (wPaper 0) ^ 2) 0 ∧
      riccatiEnvelope 0 1 (1 / 2) TPaper < 1 ∧
      TPaper ≠ maxMissedThrustDuration 0 1 (1 / 2) 1 := by
  intro wPaper TPaper
  have hΔ : riccatiDisc 0 1 (1 / 2) < 0 := by rw [riccatiDisc_def]; norm_num
  have hγ : riccatiComplexFreq 0 1 (1 / 2) = 1 := by rw [riccatiComplexFreq_def]; norm_num
  have hφ : riccatiComplexPhase 0 1 (1 / 2) = 0 := by rw [riccatiComplexPhase_def]; simp
  have hw_eq : wPaper = Real.tan := by ext s; simp [wPaper]
  have hderiv1 : HasDerivAt wPaper 1 0 := by
    rw [hw_eq]; simpa using Real.hasDerivAt_tan (by norm_num : Real.cos 0 ≠ 0)
  have hnot : ¬ HasDerivAt wPaper (1 / 2 + 0 * wPaper 0 + (1 / 2) * (wPaper 0) ^ 2) 0 := by
    rw [show (1 / 2 : ℝ) + 0 * wPaper 0 + (1 / 2) * (wPaper 0) ^ 2 = 1 / 2 by simp [wPaper]]
    exact fun hd ↦ by linarith [hderiv1.unique hd]
  have hTP : TPaper = Real.pi / 4 := by simp [TPaper, Real.arctan_one]
  have hmax : maxMissedThrustDuration 0 1 (1 / 2) 1 = Real.pi / 2 := by
    rw [maxMissedThrustDuration_of_negDisc hΔ, hγ, hφ]; simp [Real.arctan_one]; ring
  have henv : riccatiEnvelope 0 1 (1 / 2) TPaper < 1 := by
    rw [riccatiEnvelope_of_negDisc hΔ, hγ, hφ, hTP]
    have htan : Real.tan ((1 / 2 : ℝ) * 1 * (Real.pi / 4) + 0) < Real.tan (Real.pi / 4) :=
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.tan_pi_div_four] at htan; linarith
  exact ⟨hΔ, hnot, henv, by rw [hTP, hmax]; linarith [Real.pi_pos]⟩

/-- **Errata 3(d) counterexample (`thm:maximum_missed_thrust_duration` open-interval
uniqueness)**:
for `(α, H, fmax, δ) = (2, 1, 2, 1)`, `maxMissedThrustDuration 2 1 2 1 = 1 / 3`:
1. When `Δτ = 1 / 4 ≤ 1 / 3`, no `τ ∈ (0, Δτ)` satisfies `riccatiEnvelope 2 1 2 τ = 1`.
2. When `Δτ = 3 / 4 > 1 / 3` (`< riccatiBlowUpTime 2 1 2 = 1`), `τ = 1 / 3` is unique in
   `(0, Δτ)`, yet `riccatiEnvelope 2 1 2 (3 / 4) = 6 > 1`, so `ρ̄ ≤ δ` fails on `[0, Δτ]`. -/
theorem thm_open_interval_uniqueness_counterexample :
    maxMissedThrustDuration 2 1 2 1 = 1 / 3 ∧
      (¬ ∃ τ ∈ Ioo (0 : ℝ) (1 / 4), riccatiEnvelope 2 1 2 τ = 1) ∧
      (∃! τ : ℝ, τ ∈ Ioo (0 : ℝ) (3 / 4) ∧ riccatiEnvelope 2 1 2 τ = 1) ∧
      ¬ ∀ t ∈ Icc (0 : ℝ) (3 / 4), riccatiEnvelope 2 1 2 t ≤ 1 := by
  have hΔ : riccatiDisc 2 1 2 = 0 := by rw [riccatiDisc_def]; norm_num
  have hT : maxMissedThrustDuration 2 1 2 1 = 1 / 3 := by
    rw [maxMissedThrustDuration_of_zeroDisc hΔ]; norm_num
  have hbu : riccatiBlowUpTime 2 1 2 = 1 := by rw [riccatiBlowUpTime_of_zeroDisc hΔ]; norm_num
  have hmono := strictMonoOn_riccatiEnvelope (α := 2) (H := 1) (fmax := 2) (by norm_num) one_pos
    (by norm_num)
  have h13 : riccatiEnvelope 2 1 2 (1 / 3) = 1 := by
    rw [← hT]; exact riccatiEnvelope_maxMissedThrustDuration (by norm_num) one_pos (by norm_num)
      one_pos
  have hno_quarter : ¬ ∃ τ ∈ Ioo (0 : ℝ) (1 / 4), riccatiEnvelope 2 1 2 τ = 1 := by
    rintro ⟨τ, hτ, hτ_eq⟩
    have hlt := hmono ⟨hτ.1.le, by rw [hbu]; linarith [hτ.2]⟩
      ⟨by norm_num, by rw [hbu]; norm_num⟩ (by linarith [hτ.2] : τ < 1 / 3)
    linarith
  have huniq : ∃! τ : ℝ, τ ∈ Ioo (0 : ℝ) (3 / 4) ∧ riccatiEnvelope 2 1 2 τ = 1 := by
    refine ⟨1 / 3, ⟨⟨by norm_num, by norm_num⟩, h13⟩, fun τ ⟨hτ, hτ_eq⟩ ↦ ?_⟩
    exact hmono.injOn ⟨hτ.1.le, by rw [hbu]; linarith [hτ.2]⟩
      ⟨by norm_num, by rw [hbu]; norm_num⟩ (hτ_eq.trans h13.symm)
  have hnot_le : ¬ ∀ t ∈ Icc (0 : ℝ) (3 / 4), riccatiEnvelope 2 1 2 t ≤ 1 := fun hle ↦ by
    have hval := hle (3 / 4) ⟨by norm_num, le_rfl⟩
    rw [riccatiEnvelope_of_zeroDisc hΔ] at hval
    norm_num at hval
  exact ⟨hT, hno_quarter, huniq, hnot_le⟩

end WitnessesAndErrata

end Papers.arxiv_2512_18984
