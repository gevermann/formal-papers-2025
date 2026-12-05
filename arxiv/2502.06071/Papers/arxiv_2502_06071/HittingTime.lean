module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Variance-Based Supermartingale Hitting-Time Bounds

This module formalizes variance-based expectation and tail bounds for the hitting time at zero of
nonnegative discrete-time supermartingales with conditional variance bounded below (Levin–Peres
Propositions 17.19–17.20), including good-event localization for Markov chain couplings, under
standard Lean axioms.

## Main declarations

* `hittingTimeZero`, `hittingTimeZero_le_iff`, `lt_hittingTimeZero_iff`,
  `isStoppingTime_hittingTimeZero`.
* `expected_hittingTime_le_of_condExp_nonpos_condVar_ge`,
  `hittingTime_gt_inter_le_of_condExp_nonpos_condVar_ge`,
  `hittingTime_gt_le_of_condExp_nonpos_condVar_ge`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* Variance-based hitting-time tail bounds invoked in `\label{Thm:load_upper}` (line 915),
  `\label{Thm:upper}` (line 1881), and `\label{Prop:uniform}` (line 2228).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_06071

/-! ### 4. Variance-Based Supermartingale Hitting-Time Bounds -/

private noncomputable def firstTime {Ω : Type*} (P : ℕ → Ω → Prop) (ω : Ω) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m ω})

private lemma firstTime_le_iff {Ω : Type*} {P : ℕ → Ω → Prop} {ω : Ω} {t : ℕ} :
    firstTime P ω ≤ (t : ℕ∞) ↔ ∃ s ≤ t, P s ω := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hst, hs⟩ ↦
    (sInf_le ((Set.mem_image _ _ _).mpr ⟨s, hs, rfl⟩)).trans (Nat.cast_le.mpr hst)⟩
  by_contra! hall
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤ firstTime P ω :=
    le_sInf fun x hx ↦ by
      rcases hx with ⟨m, hm, rfl⟩
      exact Nat.cast_le.mpr (by by_contra! hmt; exact hall m (by omega) hm)
  have hlt : (t : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self t
  exact not_le_of_gt hlt (hge.trans h)

private lemma lt_firstTime_iff {Ω : Type*} {P : ℕ → Ω → Prop} {ω : Ω} {t : ℕ} :
    (t : ℕ∞) < firstTime P ω ↔ ∀ s ≤ t, ¬ P s ω := by
  rw [← not_iff_not]; push Not; exact firstTime_le_iff

private lemma firstTime_spec_of_le {Ω : Type*} {P : ℕ → Ω → Prop} {ω : Ω} {t : ℕ}
    (h : firstTime P ω ≤ (t : ℕ∞)) : P (minStoppingTime (firstTime P) t ω) ω := by
  classical
  have hex : ∃ m : ℕ, P m ω := let ⟨s, _, hs⟩ := firstTime_le_iff.mp h; ⟨s, hs⟩
  let m₀ := Nat.find hex
  have heq : firstTime P ω = (m₀ : ℕ∞) := le_antisymm
    (sInf_le ((Set.mem_image _ _ _).mpr ⟨m₀, Nat.find_spec hex, rfl⟩))
    (le_sInf fun x hx ↦ by
      rcases hx with ⟨m, hm, rfl⟩
      exact Nat.cast_le.mpr (Nat.find_min' hex hm))
  rw [minStoppingTime_of_le h, heq, ENat.toNat_natCast]; exact Nat.find_spec hex

private lemma isStoppingTime_firstTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : ℕ → Ω → Prop}
    (hP : ∀ s, MeasurableSet[ℱ s] {ω | P s ω}) : IsStoppingTime ℱ (firstTime P) := by
  intro t
  change MeasurableSet[ℱ t] {ω | firstTime P ω ≤ (t : ℕ∞)}
  have hset : {ω | firstTime P ω ≤ (t : ℕ∞)} = ⋃ s ∈ Finset.range (t + 1), {ω | P s ω} := by
    ext ω; simp [firstTime_le_iff]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun s hs ↦
    ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) _ (hP s)

private lemma enat_succ_le_of_lt {t : ℕ} {x : ℕ∞} (h : (t : ℕ∞) < x) :
    ((t + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe k => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h)

/-- First hitting time $\tau = \inf\{t \ge 0 : D_t \le 0\} \in \mathbb{N}_\infty$ of $(-\infty, 0]$.
-/
noncomputable def hittingTimeZero {Ω : Type*} (D : ℕ → Ω → ℝ) (ω : Ω) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | D m ω ≤ 0})
/-- Definitional equality for `hittingTimeZero`. -/
lemma hittingTimeZero_def {Ω : Type*} (D : ℕ → Ω → ℝ) (ω : Ω) :
    hittingTimeZero D ω = sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | D m ω ≤ 0}) := rfl

/-- Characterization of `hittingTimeZero D ω ≤ t`. -/
@[simp, grind =]
lemma hittingTimeZero_le_iff {Ω : Type*} {D : ℕ → Ω → ℝ} {ω : Ω} {t : ℕ} :
    hittingTimeZero D ω ≤ (t : ℕ∞) ↔ ∃ s ≤ t, D s ω ≤ 0 := firstTime_le_iff

/-- Characterization of `t < hittingTimeZero D ω`. -/
@[simp, grind =]
lemma lt_hittingTimeZero_iff {Ω : Type*} {D : ℕ → Ω → ℝ} {ω : Ω} {t : ℕ} :
    (t : ℕ∞) < hittingTimeZero D ω ↔ ∀ s ≤ t, 0 < D s ω := by
  change (t : ℕ∞) < firstTime (fun m ω ↦ D m ω ≤ 0) ω ↔ _
  simpa only [not_le] using (lt_firstTime_iff (P := fun m ω ↦ D m ω ≤ 0) (ω := ω) (t := t))

/-- For any adapted real process $D$, `hittingTimeZero D` is a stopping time. -/
theorem isStoppingTime_hittingTimeZero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} (hD : StronglyAdapted ℱ D) :
    IsStoppingTime ℱ (hittingTimeZero D) :=
  isStoppingTime_firstTime fun s ↦ (hD s).measurable measurableSet_Iic

private lemma stronglyMeasurable_stopped_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} (hD : StronglyAdapted ℱ D)
    {σ : Ω → ℕ∞} (hσ : IsStoppingTime ℱ σ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ D (minStoppingTime σ t ω) ω) := by
  have heq : (fun ω ↦ D (minStoppingTime σ t ω) ω) =
      ∑ k ∈ Finset.range (t + 1),
        Set.indicator {ω | (minStoppingTime σ t ω : ℕ∞) = (k : ℕ∞)} (D k) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (minStoppingTime σ t ω)
      (fun k _ hk ↦ Set.indicator_of_notMem
        (fun hm : (minStoppingTime σ t ω : ℕ∞) = (k : ℕ∞) ↦ hk (ENat.natCast_inj.mp hm).symm) _)
      (fun hnot ↦ absurd
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le σ t ω))) hnot)]
    exact (Set.indicator_of_mem rfl _).symm
  rw [heq]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  have hle : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmeas_set : MeasurableSet[ℱ t] {ω | (minStoppingTime σ t ω : ℕ∞) = (k : ℕ∞)} :=
    ℱ.mono hle _ ((isStoppingTime_minStoppingTime hσ t).measurableSet_eq_of_countable k)
  exact ((hD k).mono (ℱ.mono hle)).indicator hmeas_set

private lemma supermartingale_quadPotential_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_adp : StronglyAdapted ℱ D)
    (hD_int : ∀ t : ℕ, Integrable (D t) μ)
    (hD_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ (D (t + 1) ω - D t ω) ^ 2) μ)
    {σ : Ω → ℕ∞} (hσ : IsStoppingTime ℱ σ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hstop_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ D (minStoppingTime σ t ω) ω ∧
      D (minStoppingTime σ t ω) ω ≤ A)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < σ ω →
      μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω ≤ 0)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < σ ω →
      c ≤ μ[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | ℱ t] ω -
        (μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω) ^ 2) :
    Supermartingale (fun t ω ↦
      2 * A * D (minStoppingTime σ t ω) ω - (D (minStoppingTime σ t ω) ω) ^ 2 +
        c * (minStoppingTime σ t ω : ℝ)) ℱ μ := by
  let Ds : ℕ → Ω → ℝ := fun t ω ↦ D (minStoppingTime σ t ω) ω
  let V : ℝ → ℝ := fun x ↦ 2 * A * x - x ^ 2
  let M : ℕ → Ω → ℝ := fun t ω ↦ V (Ds t ω) + c * (minStoppingTime σ t ω : ℝ)
  have hDs_adp : StronglyAdapted ℱ Ds := fun t ↦ stronglyMeasurable_stopped_min hD_adp hσ t
  have htau_meas : ∀ t : ℕ, StronglyMeasurable[ℱ t] (fun ω ↦ (minStoppingTime σ t ω : ℝ)) :=
    fun t ↦ by
      have heq : (fun ω ↦ (minStoppingTime σ t ω : ℝ)) =
          ∑ k ∈ Finset.range (t + 1),
            Set.indicator {ω | (minStoppingTime σ t ω : ℕ∞) = (k : ℕ∞)} (fun _ ↦ (k : ℝ)) := by
        ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (minStoppingTime σ t ω)
          (fun k _ hk ↦ Set.indicator_of_notMem
            (fun hm : (minStoppingTime σ t ω : ℕ∞) = (k : ℕ∞) ↦
              hk (ENat.natCast_inj.mp hm).symm) _)
          (fun hnot ↦ absurd
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le σ t ω))) hnot)]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_true]
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦ stronglyMeasurable_const.indicator
        (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _
          ((isStoppingTime_minStoppingTime hσ t).measurableSet_eq_of_countable k))
  have hM_adp : StronglyAdapted ℱ M := fun t ↦
    (((hDs_adp t).const_mul (2 * A)).sub ((hDs_adp t).pow 2)).add ((htau_meas t).const_mul c)
  have hM_int : ∀ t : ℕ, Integrable (M t) μ := fun t ↦ by
    refine Integrable.of_bound ((hM_adp t).mono (ℱ.le t)).aestronglyMeasurable
      (2 * A * A + A ^ 2 + c * t) ?_
    filter_upwards [hstop_bdd t] with ω ⟨h0, hleA⟩
    have hτ_le : (minStoppingTime σ t ω : ℝ) ≤ t := by exact_mod_cast minStoppingTime_le σ t ω
    have hV_nn : 0 ≤ V (Ds t ω) := by dsimp only [V]; nlinarith
    have hV_le : V (Ds t ω) ≤ 2 * A * A + A ^ 2 := by dsimp only [V]; nlinarith
    rw [Real.norm_of_nonneg (add_nonneg hV_nn (mul_nonneg hc (Nat.cast_nonneg _)))]
    nlinarith
  refine supermartingale_nat hM_adp hM_int fun t ↦ ?_
  let E_act : Set Ω := {ω | (t : ℕ∞) < σ ω}
  have hE_meas : MeasurableSet[ℱ t] E_act := hσ.measurableSet_gt t
  let ind : Ω → ℝ := E_act.indicator fun _ ↦ 1
  have hind_sm : StronglyMeasurable[ℱ t] ind := stronglyMeasurable_const.indicator hE_meas
  let Δ : Ω → ℝ := fun ω ↦ D (t + 1) ω - D t ω
  have hΔ_int : Integrable Δ μ := (hD_int (t + 1)).sub (hD_int t)
  let W : Ω → ℝ := fun ω ↦ ind ω * (2 * (A - Ds t ω)) * Δ ω - ind ω * (Δ ω) ^ 2 + ind ω * c
  have hstep_eq : M (t + 1) - M t = W := by
    ext ω; simp only [Pi.sub_apply, M, V, Ds, W, ind, E_act]
    by_cases hgt : (t : ℕ∞) < σ ω
    · have h1 : minStoppingTime σ t ω = t := minStoppingTime_of_ge hgt.le
      have h2 : minStoppingTime σ (t + 1) ω = t + 1 :=
        minStoppingTime_of_ge (enat_succ_le_of_lt hgt)
      rw [Set.indicator_of_mem hgt, h1, h2]; push_cast; dsimp only [Δ]; ring
    · push Not at hgt
      have h1 : minStoppingTime σ t ω = (σ ω).toNat := minStoppingTime_of_le hgt
      have h2 : minStoppingTime σ (t + 1) ω = (σ ω).toNat :=
        minStoppingTime_of_le (hgt.trans (Nat.cast_le.mpr (Nat.le_succ t)))
      rw [Set.indicator_of_notMem (by simpa using hgt), h1, h2]; ring
  let coef : Ω → ℝ := fun ω ↦ ind ω * (2 * (A - Ds t ω))
  have hcoef_sm : StronglyMeasurable[ℱ t] coef :=
    hind_sm.mul ((stronglyMeasurable_const.sub (hDs_adp t)).const_mul 2)
  have hterm1_int : Integrable (fun ω ↦ coef ω * Δ ω) μ := by
    have hbdd_coef : ∀ᵐ ω ∂μ, ‖coef ω‖ ≤ 2 * A := by
      filter_upwards [hstop_bdd t] with ω ⟨h0, hleA⟩
      dsimp only [coef, ind]
      by_cases hω : ω ∈ E_act
      · rw [Set.indicator_of_mem hω, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      · rw [Set.indicator_of_notMem hω, zero_mul, norm_zero]; positivity
    exact hΔ_int.bdd_mul (hcoef_sm.mono (ℱ.le t)).aestronglyMeasurable hbdd_coef
  have hterm2_int : Integrable (fun ω ↦ ind ω * (Δ ω) ^ 2) μ :=
    (hD_sq_int t).bdd_mul (c := 1) (hind_sm.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num)
  have hterm3_int : Integrable (fun ω ↦ ind ω * c) μ :=
    (integrable_const c).bdd_mul (c := 1) (hind_sm.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num)
  have hce1 := condExp_mul_of_stronglyMeasurable_left hcoef_sm hterm1_int hΔ_int
  have hce2 := condExp_mul_of_stronglyMeasurable_left hind_sm hterm2_int (hD_sq_int t)
  have hce3 : μ[fun ω' ↦ ind ω' * c | ℱ t] = fun ω' ↦ ind ω' * c :=
    condExp_of_stronglyMeasurable (ℱ.le t) (hind_sm.mul stronglyMeasurable_const) hterm3_int
  have hW_ce : μ[W | ℱ t] ≤ᵐ[μ] 0 := by
    have hW_split : W = ((fun ω' ↦ coef ω' * Δ ω') - (fun ω' ↦ ind ω' * (Δ ω') ^ 2)) +
        (fun ω' ↦ ind ω' * c) := rfl
    filter_upwards [condExp_add (hterm1_int.sub hterm2_int) hterm3_int (ℱ t),
      condExp_sub hterm1_int hterm2_int (ℱ t), hce1, hce2, hstop_bdd t, hdrift t, hvar t]
      with ω hadd hsub hm1 hm2 ⟨h0, hleA⟩ hdr hv
    have hval : μ[W | ℱ t] ω = coef ω * μ[Δ | ℱ t] ω - ind ω * μ[fun ω' ↦ (Δ ω') ^ 2 | ℱ t] ω +
        ind ω * c := by
      have hce3_ω : μ[fun ω' ↦ ind ω' * c | ℱ t] ω = ind ω * c := congrFun hce3 ω
      rw [hW_split, hadd, Pi.add_apply, hce3_ω, hsub, Pi.sub_apply]
      have hm1' : μ[fun ω' ↦ coef ω' * Δ ω' | ℱ t] ω = coef ω * μ[Δ | ℱ t] ω := hm1
      have hm2' : μ[fun ω' ↦ ind ω' * (Δ ω') ^ 2 | ℱ t] ω =
          ind ω * μ[fun ω' ↦ (Δ ω') ^ 2 | ℱ t] ω := hm2
      rw [hm1', hm2']
    rw [Pi.zero_apply, hval]
    by_cases hact : ω ∈ E_act
    · have hgt : (t : ℕ∞) < σ ω := hact
      have hind1 : ind ω = 1 := Set.indicator_of_mem hact _
      have hcoef_nn : 0 ≤ coef ω := by dsimp only [coef]; rw [hind1, one_mul]; linarith
      have hdr' := hdr hgt
      have hv' : c ≤ μ[fun ω' ↦ (Δ ω') ^ 2 | ℱ t] ω := by
        have := hv hgt; have := sq_nonneg (μ[Δ | ℱ t] ω); linarith
      rw [hind1, one_mul, one_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hcoef_nn hdr']
    · have hind0 : ind ω = 0 := Set.indicator_of_notMem hact _
      have hcoef0 : coef ω = 0 := by dsimp only [coef]; rw [hind0, zero_mul]
      rw [hind0, hcoef0]; ring_nf; exact le_rfl
  change μ[M (t + 1) | ℱ t] ≤ᵐ[μ] M t
  rw [← condExp_of_stronglyMeasurable (ℱ.le t) (hM_adp t) (hM_int t)]
  have hsub_ce : μ[M (t + 1) - M t | ℱ t] ≤ᵐ[μ] 0 := by rwa [hstep_eq]
  filter_upwards [condExp_sub (hM_int (t + 1)) (hM_int t) (ℱ t), hsub_ce] with ω h1 h3
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 h3
  linarith

/-- Variance-based hitting-time expectation bound (Levin–Peres Proposition 17.19): if $0 \le D_t
\le B$ almost surely, and on $\{t < \tau\}$ the conditional drift is nonpositive while the
conditional variance is at least $c > 0$, then $\tau = \mathrm{hittingTimeZero}(D)$ is almost
surely finite and $\mathbb{E}[\tau] \le B^2 / c$. -/
theorem expected_hittingTime_le_of_condExp_nonpos_condVar_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_adp : StronglyAdapted ℱ D)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hbdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ D t ω ∧ D t ω ≤ B)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < hittingTimeZero D ω →
      μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω ≤ 0)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < hittingTimeZero D ω →
      c ≤ μ[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | ℱ t] ω -
        (μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω) ^ 2) :
    (∀ᵐ ω ∂μ, hittingTimeZero D ω < ⊤) ∧
      (∫⁻ ω, (hittingTimeZero D ω : ℝ≥0∞) ∂μ).toReal ≤ B ^ 2 / c := by
  let τ := hittingTimeZero D
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_hittingTimeZero hD_adp
  have hD_int : ∀ t : ℕ, Integrable (D t) μ := fun t ↦
    Integrable.of_bound ((hD_adp t).mono (ℱ.le t)).aestronglyMeasurable B <|
      (hbdd t).mono fun _ ⟨h0, hle⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact hle
  have hD_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ (D (t + 1) ω - D t ω) ^ 2) μ := fun t ↦
    Integrable.of_bound
      ((((hD_adp (t + 1)).mono (ℱ.le (t + 1))).sub
        ((hD_adp t).mono (ℱ.le t))).pow 2).aestronglyMeasurable (B ^ 2) <| by
        filter_upwards [hbdd (t + 1), hbdd t] with ω ⟨h0', hle'⟩ ⟨h0, hle⟩
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
  have hstop_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ D (minStoppingTime τ t ω) ω ∧
      D (minStoppingTime τ t ω) ω ≤ B := fun t ↦ by
    have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (t + 1), 0 ≤ D k ω ∧ D k ω ≤ B :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range (t + 1)))).mpr fun k _ ↦ hbdd k
    filter_upwards [hae] with ω hω
    exact hω (minStoppingTime τ t ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le τ t ω)))
  have hM := supermartingale_quadPotential_stopped hD_adp hD_int hD_sq_int hτ hB hc.le
    hstop_bdd hdrift hvar
  have htrunc : ∀ t : ℕ, ∫ ω, (minStoppingTime τ t ω : ℝ) ∂μ ≤ B ^ 2 / c := fun t ↦ by
    have hle0 : ∫ ω, (2 * B * D (minStoppingTime τ t ω) ω -
        (D (minStoppingTime τ t ω) ω) ^ 2 + c * (minStoppingTime τ t ω : ℝ)) ∂μ ≤
        ∫ ω, (2 * B * D 0 ω - (D 0 ω) ^ 2) ∂μ := by
      have h := hM.setIntegral_le (Nat.zero_le t) MeasurableSet.univ
      simp only [Measure.restrict_univ, minStoppingTime_zero, Nat.cast_zero, mul_zero,
        add_zero] at h
      exact h
    have hD0_sq_int : Integrable (fun ω ↦ (D 0 ω) ^ 2) μ :=
      Integrable.of_bound (((hD_adp 0).mono (ℱ.le 0)).pow 2).aestronglyMeasurable (B ^ 2)
        ((hbdd 0).mono fun _ ⟨h0, hle⟩ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
    have hV0_le : ∫ ω, (2 * B * D 0 ω - (D 0 ω) ^ 2) ∂μ ≤ B ^ 2 := by
      calc ∫ ω, (2 * B * D 0 ω - (D 0 ω) ^ 2) ∂μ ≤ ∫ _ : Ω, B ^ 2 ∂μ :=
            integral_mono_ae (((hD_int 0).const_mul _).sub hD0_sq_int)
              (integrable_const _) ((hbdd 0).mono fun ω _ ↦ by nlinarith [sq_nonneg (B - D 0 ω)])
        _ = B ^ 2 := by simp
    have hlow : c * ∫ ω, (minStoppingTime τ t ω : ℝ) ∂μ ≤
        ∫ ω, (2 * B * D (minStoppingTime τ t ω) ω -
          (D (minStoppingTime τ t ω) ω) ^ 2 + c * (minStoppingTime τ t ω : ℝ)) ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono_ae ((integrable_minStoppingTime hτ t).const_mul c) (hM.integrable t)
        ((hstop_bdd t).mono fun ω ⟨h0, hle⟩ ↦ by nlinarith)
    rw [le_div_iff₀ hc]; linarith
  have hlin_le : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (B ^ 2 / c) := by
    rw [lintegral_stoppingTime_eq_iSup hτ]
    exact iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (htrunc t)
  have hfin : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ ≠ ⊤ := (hlin_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_lt_top (measurable_toENNReal_stoppingTime hτ) hfin] with ω hω
    exact ENat.toENNReal_lt_top.mp hω
  · have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Variance-based hitting-time tail bound with good-event localization (Levin–Peres Proposition
17.20): if $D_t \ge 0$ a.e., $D_0 \le M$ a.e., $|D_{t+1} - D_t| \le K$ a.e., and on the
$\mathcal{F}_t$-measurable good event $G_t \cap \{t < \tau\}$ the conditional drift is nonpositive
while the conditional variance is at least $c > 0$, then for every horizon $T > 0$ satisfying
$2 K \le \sqrt{c T}$,
$\mathbb{P}(\{\tau > T\} \cap \bigcap_{s \le T} G_s) \le 4 M / \sqrt{c T}$. -/
theorem hittingTime_gt_inter_le_of_condExp_nonpos_condVar_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_adp : StronglyAdapted ℱ D)
    {G : ℕ → Set Ω} (hG : ∀ t : ℕ, MeasurableSet[ℱ t] (G t))
    {M K c : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hc : 0 < c)
    (hnn : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ D t ω)
    (h0_le : ∀ᵐ ω ∂μ, D 0 ω ≤ M)
    (hstep_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, |D (t + 1) ω - D t ω| ≤ K)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, ω ∈ G t → (t : ℕ∞) < hittingTimeZero D ω →
      μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω ≤ 0)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, ω ∈ G t → (t : ℕ∞) < hittingTimeZero D ω →
      c ≤ μ[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | ℱ t] ω -
        (μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω) ^ 2)
    {T : ℕ} (hT : 0 < T) (hKT : 2 * K ≤ Real.sqrt (c * (T : ℝ))) :
    μ.real ({ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ ⋂ s ≤ T, G s) ≤
      4 * M / Real.sqrt (c * (T : ℝ)) := by
  have hcT_pos : 0 < c * (T : ℝ) := mul_pos hc (Nat.cast_pos.mpr hT)
  have hsqrt_pos : 0 < Real.sqrt (c * (T : ℝ)) := Real.sqrt_pos.mpr hcT_pos
  let u : ℝ := Real.sqrt (c * (T : ℝ)) / 2
  have hu_pos : 0 < u := half_pos hsqrt_pos
  have hKu : K ≤ u := by dsimp only [u]; linarith
  by_cases hMu : u ≤ M
  · have hge1 : (1 : ℝ) ≤ 4 * M / Real.sqrt (c * (T : ℝ)) := by
      rw [one_le_div hsqrt_pos]; dsimp only [u] at hMu; linarith
    exact measureReal_le_one.trans hge1
  · push Not at hMu
    have hD_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, D t ω ≤ M + (t : ℝ) * K := by
      intro t; induction t with
      | zero => simpa using h0_le
      | succ t ih =>
        filter_upwards [ih, hstep_bdd t] with ω h1 h2
        push_cast; linarith [(abs_le.mp h2).2]
    have hD_int : ∀ t : ℕ, Integrable (D t) μ := fun t ↦
      Integrable.of_bound ((hD_adp t).mono (ℱ.le t)).aestronglyMeasurable (M + t * K) <| by
        filter_upwards [hnn t, hD_bdd t] with ω h0 hle
        rw [Real.norm_of_nonneg h0]; exact hle
    have hD_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ (D (t + 1) ω - D t ω) ^ 2) μ := fun t ↦
      Integrable.of_bound
        ((((hD_adp (t + 1)).mono (ℱ.le (t + 1))).sub
          ((hD_adp t).mono (ℱ.le t))).pow 2).aestronglyMeasurable (K ^ 2) <|
          (hstep_bdd t).mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    let τ₀ := hittingTimeZero D
    let τG := firstTime fun s ω ↦ ω ∉ G s
    have hτ₀ : IsStoppingTime ℱ τ₀ := isStoppingTime_hittingTimeZero hD_adp
    have hτG : IsStoppingTime ℱ τG := isStoppingTime_firstTime fun s ↦ (hG s).compl
    let σ₁ : Ω → ℕ∞ := fun ω ↦ min (τ₀ ω) (τG ω)
    have hσ₁ : IsStoppingTime ℱ σ₁ := hτ₀.min hτG
    let W : ℕ → Ω → ℝ := fun t ω ↦ D (minStoppingTime σ₁ t ω) ω
    have hW_adp : StronglyAdapted ℱ W := fun t ↦ stronglyMeasurable_stopped_min hD_adp hσ₁ t
    have hW_nn : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ W t ω := fun t ↦ by
      have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (t + 1), 0 ≤ D k ω :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range (t + 1)))).mpr fun k _ ↦ hnn k
      filter_upwards [hae] with ω hω
      exact hω _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le σ₁ t ω)))
    have hW_int : ∀ t : ℕ, Integrable (W t) μ := fun t ↦ by
      have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (t + 1), D k ω ≤ M + (t : ℝ) * K :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range (t + 1)))).mpr fun k hk ↦
          (hD_bdd k).mono fun _ h ↦ h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hK))
      refine Integrable.of_bound ((hW_adp t).mono (ℱ.le t)).aestronglyMeasurable (M + t * K) ?_
      filter_upwards [hW_nn t, hae] with ω h0 hle
      rw [Real.norm_of_nonneg h0]
      exact hle _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le σ₁ t ω)))
    have hW_super : Supermartingale W ℱ μ :=
      supermartingale_nat hW_adp hW_int fun t ↦ by
        let E₁ : Set Ω := {ω | (t : ℕ∞) < σ₁ ω}
        let ind₁ : Ω → ℝ := E₁.indicator fun _ ↦ 1
        have hind₁_sm : StronglyMeasurable[ℱ t] ind₁ :=
          stronglyMeasurable_const.indicator (hσ₁.measurableSet_gt t)
        have hstep_W : W (t + 1) - W t = fun ω ↦ ind₁ ω * (D (t + 1) ω - D t ω) := by
          ext ω; simp only [Pi.sub_apply, W, ind₁, E₁]
          by_cases hgt : (t : ℕ∞) < σ₁ ω
          · rw [Set.indicator_of_mem hgt, minStoppingTime_of_ge hgt.le,
              minStoppingTime_of_ge (enat_succ_le_of_lt hgt), one_mul]
          · push Not at hgt
            rw [Set.indicator_of_notMem (by simpa using hgt), minStoppingTime_of_le hgt,
              minStoppingTime_of_le (hgt.trans (Nat.cast_le.mpr (Nat.le_succ t))), zero_mul,
              sub_self]
        have hprod_int : Integrable (fun ω ↦ ind₁ ω * (D (t + 1) ω - D t ω)) μ :=
          ((hD_int (t + 1)).sub (hD_int t)).bdd_mul (c := 1)
            (hind₁_sm.mono (ℱ.le t)).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              dsimp only [ind₁]; simp only [Set.indicator_apply]; split_ifs <;> norm_num)
        have hce_pull : μ[W (t + 1) - W t | ℱ t] =ᵐ[μ]
            fun ω ↦ ind₁ ω * μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω := by
          rw [hstep_W]
          exact condExp_mul_of_stronglyMeasurable_left hind₁_sm hprod_int
            ((hD_int (t + 1)).sub (hD_int t))
        rw [← condExp_of_stronglyMeasurable (ℱ.le t) (hW_adp t) (hW_int t)]
        filter_upwards [condExp_sub (hW_int (t + 1)) (hW_int t) (ℱ t), hce_pull, hdrift t]
          with ω h1 h3 hdr
        simp only [Pi.sub_apply] at h1 h3
        by_cases hact : ω ∈ E₁
        · have hlt : (t : ℕ∞) < min (τ₀ ω) (τG ω) := hact
          have hlt₀ : (t : ℕ∞) < τ₀ ω := (lt_min_iff.mp hlt).1
          have hltG : (t : ℕ∞) < τG ω := (lt_min_iff.mp hlt).2
          have hmemG : ω ∈ G t := by
            have := (lt_firstTime_iff.mp hltG) t le_rfl; simpa using this
          have hind1 : ind₁ ω = 1 := Set.indicator_of_mem hact _
          have hhdr := hdr hmemG hlt₀
          rw [hind1, one_mul] at h3; linarith
        · have hind0 : ind₁ ω = 0 := Set.indicator_of_notMem hact _
          rw [hind0, zero_mul] at h3; linarith
    let τu := firstTime fun s ω ↦ u ≤ W s ω
    have hτu : IsStoppingTime ℱ τu :=
      isStoppingTime_firstTime fun s ↦ (hW_adp s).measurable measurableSet_Ici
    have hprob_u : μ.real {ω | τu ω ≤ (T : ℕ∞)} ≤ 2 * M / Real.sqrt (c * (T : ℝ)) := by
      have host := hW_super.integral_stoppedValue_min_le hτu T
      have hW0_le : ∫ ω, W 0 ω ∂μ ≤ M := by
        calc ∫ ω, W 0 ω ∂μ = ∫ ω, D 0 ω ∂μ := by congr 1; ext ω; simp [W]
          _ ≤ ∫ _ : Ω, M ∂μ := integral_mono_ae (hD_int 0) (integrable_const M) h0_le
          _ = M := by simp
      have hmeas_E : MeasurableSet {ω | τu ω ≤ (T : ℕ∞)} := ℱ.le T _ (hτu T)
      have hind_le : ∀ᵐ ω ∂μ, ({ω | τu ω ≤ (T : ℕ∞)}.indicator (fun _ ↦ u) ω) ≤
          stoppedValue W (fun ω' ↦ (minStoppingTime τu T ω' : ℕ∞)) ω := by
        have hae_nn : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (T + 1), 0 ≤ W k ω :=
          (ae_ball_iff (Finset.countable_toSet (Finset.range (T + 1)))).mpr fun k _ ↦ hW_nn k
        filter_upwards [hae_nn] with ω hω
        by_cases hle : τu ω ≤ (T : ℕ∞)
        · rw [Set.indicator_of_mem hle, stoppedValue_minStoppingTime]
          exact firstTime_spec_of_le hle
        · rw [Set.indicator_of_notMem hle, stoppedValue_minStoppingTime]
          exact hω _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le τu T ω)))
      have hint_ind : Integrable ({ω | τu ω ≤ (T : ℕ∞)}.indicator fun _ ↦ u) μ :=
        (integrable_const u).indicator hmeas_E
      have hlow : u * μ.real {ω | τu ω ≤ (T : ℕ∞)} ≤
          ∫ ω, stoppedValue W (fun ω' ↦ (minStoppingTime τu T ω' : ℕ∞)) ω ∂μ := by
        calc u * μ.real {ω | τu ω ≤ (T : ℕ∞)}
            = ∫ ω, ({ω | τu ω ≤ (T : ℕ∞)}.indicator (fun _ ↦ u) ω) ∂μ := by
              rw [integral_indicator_const _ hmeas_E, smul_eq_mul, mul_comm]
          _ ≤ _ := integral_mono_ae hint_ind
              (hW_super.integrable_stoppedValue_minStoppingTime hτu T) hind_le
      have hdiv : μ.real {ω | τu ω ≤ (T : ℕ∞)} ≤ M / u := (le_div_iff₀' hu_pos).mpr (by linarith)
      have heq_u : M / u = 2 * M / Real.sqrt (c * (T : ℝ)) := by dsimp only [u]; ring
      exact hdiv.trans_eq heq_u
    let σ : Ω → ℕ∞ := fun ω ↦ min (σ₁ ω) (τu ω)
    have hσ : IsStoppingTime ℱ σ := hσ₁.min hτu
    have hstop_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ D (minStoppingTime σ t ω) ω ∧
        D (minStoppingTime σ t ω) ω ≤ u + K := by
      intro t; induction t with
      | zero =>
        filter_upwards [hnn 0, h0_le] with ω h0 hle
        simp only [minStoppingTime_zero]; exact ⟨h0, by linarith⟩
      | succ t ih =>
        filter_upwards [ih, hnn (t + 1), hstep_bdd t] with ω ⟨ih0, ihle⟩ hnn1 hst
        by_cases hgt : (t : ℕ∞) < σ ω
        · have hlt₁ : (t : ℕ∞) < σ₁ ω := (lt_min_iff.mp hgt).1
          have hlt_u : (t : ℕ∞) < τu ω := (lt_min_iff.mp hgt).2
          have hWt_lt : W t ω < u := by
            have := (lt_firstTime_iff.mp hlt_u) t le_rfl; linarith
          have hWt_eq : W t ω = D t ω := by simp [W, minStoppingTime_of_ge hlt₁.le]
          rw [minStoppingTime_of_ge (enat_succ_le_of_lt hgt)]
          exact ⟨hnn1, by linarith [(abs_le.mp hst).2]⟩
        · push Not at hgt
          have heq_min : minStoppingTime σ (t + 1) ω = minStoppingTime σ t ω := by
            rw [minStoppingTime_of_le hgt,
              minStoppingTime_of_le (hgt.trans (Nat.cast_le.mpr (Nat.le_succ t)))]
          rw [heq_min]; exact ⟨ih0, ihle⟩
    have hσ_drift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < σ ω →
        μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω ≤ 0 := fun t ↦
      (hdrift t).mono fun ω hdr hgt ↦ by
        have hlt₁ : (t : ℕ∞) < min (τ₀ ω) (τG ω) := (lt_min_iff.mp hgt).1
        have hmemG : ω ∈ G t := by
          have := (lt_firstTime_iff.mp (lt_min_iff.mp hlt₁).2) t le_rfl; simpa using this
        exact hdr hmemG (lt_min_iff.mp hlt₁).1
    have hσ_var : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < σ ω →
        c ≤ μ[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | ℱ t] ω -
          (μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω) ^ 2 := fun t ↦
      (hvar t).mono fun ω hv hgt ↦ by
        have hlt₁ : (t : ℕ∞) < min (τ₀ ω) (τG ω) := (lt_min_iff.mp hgt).1
        have hmemG : ω ∈ G t := by
          have := (lt_firstTime_iff.mp (lt_min_iff.mp hlt₁).2) t le_rfl; simpa using this
        exact hv hmemG (lt_min_iff.mp hlt₁).1
    have hM_pot := supermartingale_quadPotential_stopped hD_adp hD_int hD_sq_int hσ
      (by linarith) hc.le hstop_bdd hσ_drift hσ_var
    have hprob_σ : μ.real {ω | (T : ℕ∞) < σ ω} ≤ 2 * M / Real.sqrt (c * (T : ℝ)) := by
      have host := hM_pot.setIntegral_le (Nat.zero_le T) MeasurableSet.univ
      have hr : (fun ω ↦ 2 * (u + K) * D (minStoppingTime σ 0 ω) ω -
          (D (minStoppingTime σ 0 ω) ω) ^ 2 + c * (minStoppingTime σ 0 ω : ℝ)) =
          fun ω ↦ 2 * (u + K) * D 0 ω - (D 0 ω) ^ 2 := by ext ω; simp
      simp only [Measure.restrict_univ, minStoppingTime_zero, Nat.cast_zero, mul_zero,
        add_zero] at host
      have hV0_le : ∫ ω, (2 * (u + K) * D 0 ω - (D 0 ω) ^ 2) ∂μ ≤ 2 * (u + K) * M := by
        calc ∫ ω, (2 * (u + K) * D 0 ω - (D 0 ω) ^ 2) ∂μ ≤ ∫ _ : Ω, 2 * (u + K) * M ∂μ :=
              integral_mono_ae (hM_pot.integrable 0 |> fun h ↦ by simpa [hr] using h)
                (integrable_const _) (h0_le.mono fun ω hω ↦ by
                  have : 0 ≤ u + K := by linarith
                  nlinarith [sq_nonneg (D 0 ω)])
          _ = 2 * (u + K) * M := by simp
      have hmeas_gt : MeasurableSet {ω | (T : ℕ∞) < σ ω} := ℱ.le T _ (hσ.measurableSet_gt T)
      have hind_le : ∀ᵐ ω ∂μ, ({ω | (T : ℕ∞) < σ ω}.indicator (fun _ ↦ c * (T : ℝ)) ω) ≤
          2 * (u + K) * D (minStoppingTime σ T ω) ω -
            (D (minStoppingTime σ T ω) ω) ^ 2 + c * (minStoppingTime σ T ω : ℝ) := by
        filter_upwards [hstop_bdd T] with ω ⟨h0, hle⟩
        have hV_nn : 0 ≤ 2 * (u + K) * D (minStoppingTime σ T ω) ω -
            (D (minStoppingTime σ T ω) ω) ^ 2 := by nlinarith
        by_cases hgt : (T : ℕ∞) < σ ω
        · rw [Set.indicator_of_mem hgt, minStoppingTime_of_ge hgt.le]
          rw [minStoppingTime_of_ge hgt.le] at hV_nn; linarith
        · rw [Set.indicator_of_notMem hgt]; positivity
      have hlow : c * (T : ℝ) * μ.real {ω | (T : ℕ∞) < σ ω} ≤ 2 * (u + K) * M := by
        calc c * (T : ℝ) * μ.real {ω | (T : ℕ∞) < σ ω}
            = ∫ ω, ({ω | (T : ℕ∞) < σ ω}.indicator (fun _ ↦ c * (T : ℝ)) ω) ∂μ := by
              rw [integral_indicator_const _ hmeas_gt, smul_eq_mul, mul_comm]
          _ ≤ _ := (integral_mono_ae ((integrable_const _).indicator hmeas_gt)
              (hM_pot.integrable T) hind_le).trans (host.trans hV0_le)
      have huK_le : 2 * (u + K) * M ≤ 2 * Real.sqrt (c * (T : ℝ)) * M := by
        have : u + K ≤ Real.sqrt (c * (T : ℝ)) := by dsimp only [u]; linarith
        nlinarith
      rw [le_div_iff₀ hsqrt_pos]
      have hsq : Real.sqrt (c * (T : ℝ)) * Real.sqrt (c * (T : ℝ)) = c * (T : ℝ) :=
        Real.mul_self_sqrt hcT_pos.le
      have hmul := mul_le_mul_of_nonneg_right (hlow.trans huK_le) hsqrt_pos.le
      nlinarith
    have hsub : {ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ (⋂ s ≤ T, G s) ⊆
        {ω | τu ω ≤ (T : ℕ∞)} ∪ {ω | (T : ℕ∞) < σ ω} := fun ω ⟨hgt₀, hallG⟩ ↦ by
      by_cases hle_u : τu ω ≤ (T : ℕ∞)
      · exact Or.inl hle_u
      · push Not at hle_u
        refine Or.inr (lt_min (lt_min hgt₀ ?_) hle_u)
        exact lt_firstTime_iff.mpr fun s hs hnot ↦ hnot (Set.mem_iInter₂.mp hallG s hs)
    calc μ.real ({ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ ⋂ s ≤ T, G s)
        ≤ μ.real ({ω | τu ω ≤ (T : ℕ∞)} ∪ {ω | (T : ℕ∞) < σ ω}) := measureReal_mono hsub
      _ ≤ μ.real {ω | τu ω ≤ (T : ℕ∞)} + μ.real {ω | (T : ℕ∞) < σ ω} := measureReal_union_le _ _
      _ ≤ 2 * M / Real.sqrt (c * (T : ℝ)) + 2 * M / Real.sqrt (c * (T : ℝ)) :=
          add_le_add hprob_u hprob_σ
      _ = 4 * M / Real.sqrt (c * (T : ℝ)) := by ring

/-- Global specialization of `hittingTime_gt_inter_le_of_condExp_nonpos_condVar_ge` when the drift
and variance conditions hold unconditionally on $\{t < \tau\}$ (Levin–Peres Proposition 17.20). -/
theorem hittingTime_gt_le_of_condExp_nonpos_condVar_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_adp : StronglyAdapted ℱ D)
    {M K c : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hc : 0 < c)
    (hnn : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 ≤ D t ω)
    (h0_le : ∀ᵐ ω ∂μ, D 0 ω ≤ M)
    (hstep_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, |D (t + 1) ω - D t ω| ≤ K)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < hittingTimeZero D ω →
      μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω ≤ 0)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < hittingTimeZero D ω →
      c ≤ μ[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | ℱ t] ω -
        (μ[fun ω' ↦ D (t + 1) ω' - D t ω' | ℱ t] ω) ^ 2)
    {T : ℕ} (hT : 0 < T) (hKT : 2 * K ≤ Real.sqrt (c * (T : ℝ))) :
    μ.real {ω | (T : ℕ∞) < hittingTimeZero D ω} ≤ 4 * M / Real.sqrt (c * (T : ℝ)) := by
  have h := hittingTime_gt_inter_le_of_condExp_nonpos_condVar_ge hD_adp
    (G := fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ) hM hK hc hnn h0_le hstep_bdd
    (fun t ↦ (hdrift t).mono fun _ h _ ↦ h) (fun t ↦ (hvar t).mono fun _ h _ ↦ h) hT hKT
  have heq : {ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ (⋂ _ ≤ T, (Set.univ : Set Ω)) =
      {ω | (T : ℕ∞) < hittingTimeZero D ω} := by ext ω; simp
  rwa [heq] at h


end Papers.arxiv_2502_06071
