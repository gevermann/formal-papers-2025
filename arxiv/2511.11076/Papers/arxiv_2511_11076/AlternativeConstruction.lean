module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.Defs

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Alternative Construction and Joined Paths for Birth-and-Death CTRWs

Formalization of the independent family construction and shifted-and-joined trajectories in
Section 5.1 of Pilipenko and Tkachenko (`arXiv:2511.11076`):
* Independent sequence `{Y_n}_{n ≥ 0}` with `Y_n(0) = n` (`AltCtrwFamilySpace`,
  `altCtrwFamilyMeasure`, `iIndepFun_altCtrwFamily`, `hasLaw_altCtrwCoord`).
* Downward first-hitting times `θ_n` (`downwardHitTime`), upward first-hitting times `η_n`
  (`upwardHitTime`), and total downward cascade time `ρ_∞ = ∑_{k=1}^∞ θ_k` (`altImplosionTime`).
* Measurable surrogate `canonicalCtrwHitTimeMeas` for `canonicalCtrwHitTime` and full-measure
  identities on `CanonicalCtrwSpace` and `AltCtrwFamilySpace`.
* Shifted-and-joined trajectory `Z_n(t)` (`joinedCtrwPath`, `\eqref{eqn: Z_n}`), piecewise
  evaluation (`joinedCtrwPath_eq_of_mem_Ico`), and terminal regime (`joinedCtrwPath_eq_of_ge_sum`).

## Main declarations

* `AltCtrwFamilySpace`, `altCtrwFamilyMeasure`, `altCtrwPath`, `downwardHitTime`,
  `upwardHitTime`, `altImplosionTime`.
* `canonicalCtrwHitTimeMeas`, `measurable_canonicalCtrwHitTimeMeas`,
  `ae_canonicalCtrwHitTime_eq_meas`, `ae_altImplosionTime_eq_tsum_meas`.
* `downwardPartialSum`, `joinedCtrwPath`, `joinedCtrwPath_eq_of_mem_Ico`,
  `joinedCtrwPath_add_eq_shift`, `joinedCtrwPath_eq_of_ge_sum`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Section 5.1, lines 342–498):
* Figures 1–2 (`fig: trajectories`, `fig: trajectory of Z3`) and `\eqref{eqn: Z_n}`:
  `downwardHitTime`, `downwardPartialSum`, `joinedCtrwPath`, `joinedCtrwPath_eq_of_mem_Ico`,
  `joinedCtrwPath_eq_of_ge_sum`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Independent Family of CTRWs and Stopping Times -/

/-- Sample space `ℕ → CanonicalCtrwSpace` carrying `{Y_n}_{n ≥ 0}` with `Y_n(0) = n`. -/
abbrev AltCtrwFamilySpace : Type := ℕ → CanonicalCtrwSpace

/-- Product measure on `AltCtrwFamilySpace` making `{Y_n}_{n ≥ 0}` independent with
`Y_n(0) = n`. -/
noncomputable def altCtrwFamilyMeasure (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    Measure AltCtrwFamilySpace :=
  Measure.infinitePi (fun n : ℕ ↦ canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus)

/-- Definitional expansion of `altCtrwFamilyMeasure`. -/
lemma altCtrwFamilyMeasure_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    altCtrwFamilyMeasure p μPlus μMinus =
      Measure.infinitePi (fun n : ℕ ↦ canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus) :=
  (rfl)

instance instIsProbabilityMeasureAltCtrwFamilyMeasure (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] :
    IsProbabilityMeasure (altCtrwFamilyMeasure p μPlus μMinus) := by
  rw [altCtrwFamilyMeasure_def]; infer_instance

/-- Trajectory `Y_n(t)` of the `n`-th independent CTRW in `AltCtrwFamilySpace`. -/
noncomputable def altCtrwPath (n : ℕ) (t : ℝ) (ω : AltCtrwFamilySpace) : WithTop ℕ :=
  canonicalCtrwPath t (ω n)

/-- Definitional expansion of `altCtrwPath`. -/
lemma altCtrwPath_def (n : ℕ) (t : ℝ) (ω : AltCtrwFamilySpace) :
    altCtrwPath n t ω = canonicalCtrwPath t (ω n) := (rfl)

/-- The coordinate processes `{Y_n}_{n ≥ 0}` on `AltCtrwFamilySpace` are mutually
independent under `altCtrwFamilyMeasure`. -/
theorem iIndepFun_altCtrwFamily (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] :
    iIndepFun (fun n (ω : AltCtrwFamilySpace) ↦ ω n) (altCtrwFamilyMeasure p μPlus μMinus) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Each coordinate `Y_n` has law `canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus`. -/
theorem hasLaw_altCtrwCoord (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] (n : ℕ) :
    HasLaw (fun ω : AltCtrwFamilySpace ↦ ω n)
      (canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus)
      (altCtrwFamilyMeasure p μPlus μMinus) :=
  (measurePreserving_eval_infinitePi
    (fun m : ℕ ↦ canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus) n).hasLaw

/-- Downward first-hitting time `θ_n = inf {t ≥ 0 | Y_n(t) = n - 1}` (`n ≥ 1`). -/
noncomputable def downwardHitTime (n : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ :=
  canonicalCtrwHitTime (n - 1) (ω n)

/-- Definitional expansion of `downwardHitTime`. -/
lemma downwardHitTime_def (n : ℕ) (ω : AltCtrwFamilySpace) :
    downwardHitTime n ω = canonicalCtrwHitTime (n - 1) (ω n) := (rfl)

/-- Upward first-hitting time `η_n = inf {t ≥ 0 | Y_n(t) = n + 1}` (`n ≥ 0`). -/
noncomputable def upwardHitTime (n : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ :=
  canonicalCtrwHitTime (n + 1) (ω n)

/-- Definitional expansion of `upwardHitTime`. -/
lemma upwardHitTime_def (n : ℕ) (ω : AltCtrwFamilySpace) :
    upwardHitTime n ω = canonicalCtrwHitTime (n + 1) (ω n) := (rfl)

/-- Total downward cascade time `ρ_∞ = ∑_{k=1}^∞ θ_k` from infinity to `0`. -/
noncomputable def altImplosionTime (ω : AltCtrwFamilySpace) : ℝ≥0∞ :=
  ∑' k : ℕ, downwardHitTime (k + 1) ω

/-- Definitional expansion of `altImplosionTime`. -/
lemma altImplosionTime_def (ω : AltCtrwFamilySpace) :
    altImplosionTime ω = ∑' k : ℕ, downwardHitTime (k + 1) ω := (rfl)

/-! ### 2. Measurable Hitting-Time Surrogate and Full-Measure Regularity -/

/-- Measurable hitting-time version of `canonicalCtrwHitTime` expressed via `hittingAfter`. -/
noncomputable def canonicalCtrwHitTimeMeas (n : ℕ) (ω : CanonicalCtrwSpace) : ℝ≥0∞ :=
  match hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {n} 0 ω.1 with
  | ⊤ => ⊤
  | (m : ℕ) => ENNReal.ofReal
      (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m ω)

/-- Definitional expansion of `canonicalCtrwHitTimeMeas`. -/
lemma canonicalCtrwHitTimeMeas_def (n : ℕ) (ω : CanonicalCtrwSpace) :
    canonicalCtrwHitTimeMeas n ω =
      match hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {n} 0 ω.1 with
      | ⊤ => ⊤
      | (m : ℕ) => ENNReal.ofReal
          (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m ω) := (rfl)

/-- Equivalence between `chainHitStep canonicalChain` and `hittingAfter` on `CanonicalCtrwSpace`. -/
lemma chainHitStep_canonicalChain_eq_hittingAfter (n : ℕ) (ω : CanonicalCtrwSpace) :
    chainHitStep canonicalChain n ω = hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {n} 0 ω.1 := by
  classical
  rw [chainHitStep_def, hittingAfter_def]; dsimp only
  by_cases h : ∃ j, 0 ≤ j ∧ ω.1 j ∈ ({n} : Set ℕ)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    refine le_antisymm ?_ (le_sInf fun m ⟨k, hk_eq, hk⟩ ↦
      hk_eq ▸ Nat.cast_le.mpr (Nat.sInf_le ⟨Nat.zero_le k, hk⟩))
    obtain ⟨j, _, hj⟩ := h
    exact sInf_le ⟨sInf {i : ℕ | 0 ≤ i ∧ ω.1 i ∈ ({n} : Set ℕ)}, rfl,
      (Nat.sInf_mem
        (⟨j, Nat.zero_le j, hj⟩ : Set.Nonempty {i : ℕ | 0 ≤ i ∧ ω.1 i ∈ ({n} : Set ℕ)})).2⟩
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    have hemp : {m : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = m ∧ canonicalChain k ω = n} = ∅ := by
      ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun k _ hk ↦ h ⟨k, Nat.zero_le k, hk⟩
    rw [hemp, sInf_empty]

private lemma measurable_canonicalCtrwJumpTime (m : ℕ) :
    Measurable fun ω : CanonicalCtrwSpace ↦
      ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m ω := by
  simp_rw [ctrwJumpTime_def, ctrwStepDuration_def, canonicalChain_def, canonicalTauPlus_def,
    canonicalTauMinus_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have heval : Measurable fun p : ℕ × ((ℕ × ℕ) → ℝ) ↦ p.2 (p.1, j) :=
    measurable_from_prod_countable_right (α := ℕ) (β := (ℕ × ℕ) → ℝ) fun i ↦
      measurable_pi_apply (i, j)
  let q1 : CanonicalCtrwSpace → ℕ × ((ℕ × ℕ) → ℝ) := fun ω ↦ (ω.1 j, ω.2.1)
  let q2 : CanonicalCtrwSpace → ℕ × ((ℕ × ℕ) → ℝ) := fun ω ↦ (ω.1 j, ω.2.2)
  have hq1 : Measurable q1 :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hq2 : Measurable q2 :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  exact Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply (j + 1)).comp measurable_fst)
      (((measurable_pi_apply j).comp measurable_fst).add_const 1))
    (heval.comp hq1) (heval.comp hq2)

/-- Measurability of `canonicalCtrwHitTimeMeas n`. -/
lemma measurable_canonicalCtrwHitTimeMeas (n : ℕ) :
    Measurable (canonicalCtrwHitTimeMeas n) := by
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {n} 0
  have hτ : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'
  have hpiece : Measurable fun ω : CanonicalCtrwSpace ↦
      (if τ ω.1 = ⊤ then (⊤ : ℝ≥0∞) else 0) +
        ∑' m : ℕ, if τ ω.1 = (m : WithTop ℕ) then
          ENNReal.ofReal (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m ω)
        else 0 :=
    Measurable.add
      (Measurable.ite ((measurableSet_singleton ⊤).preimage (hτ.comp measurable_fst))
        measurable_const measurable_const)
      (Measurable.tsum fun m ↦ Measurable.ite
        ((measurableSet_singleton (m : WithTop ℕ)).preimage (hτ.comp measurable_fst))
        (ENNReal.measurable_ofReal.comp (measurable_canonicalCtrwJumpTime m)) measurable_const)
  convert hpiece using 1; ext ω; rw [canonicalCtrwHitTimeMeas_def, ENNReal.tsum_eq_iSup_nat]
  rcases h : hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {n} 0 ω.1 with _ | m
  · have ht : τ ω.1 = ⊤ := h
    have h0 : ∀ N : ℕ, (∑ k ∈ Finset.range N, if τ ω.1 = (k : WithTop ℕ) then
        ENNReal.ofReal (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus k ω)
      else 0) = 0 := fun N ↦ Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun hk ↦ absurd (ht.symm.trans hk) (by simp)
    simp_rw [h0]; rw [iSup_const, ite_eq_left_iff.mpr (fun hn ↦ absurd ht hn), add_zero]
  · have hm : τ ω.1 = (m : WithTop ℕ) := h
    rw [ite_eq_right_iff.mpr (fun hp ↦ by simp [hm] at hp), zero_add]; symm
    refine le_antisymm (iSup_le fun N ↦ ?_) (le_iSup_of_le (m + 1) ?_)
    · by_cases hmN : m ∈ Finset.range N
      · rw [Finset.sum_eq_single m
          (fun k _ hkm ↦ ite_eq_right_iff.mpr fun hk ↦
            absurd (Nat.cast_injective (hm.symm.trans hk)) hkm.symm)
          (fun h ↦ absurd hmN h), ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn)]
      · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hmk ↦
          absurd (Nat.cast_injective (hm.symm.trans hmk) ▸ hk) hmN]; simp
    · rw [Finset.sum_eq_single m
        (fun k _ hkm ↦ ite_eq_right_iff.mpr fun hk ↦
          absurd (Nat.cast_injective (hm.symm.trans hk)) hkm.symm)
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn)]

/-- Under `canonicalCtrwMeasure (Measure.dirac x)`, the embedded chain starts at `x` a.s. -/
lemma ae_canonicalCtrw_eval_zero (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] (x : ℕ) :
    ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac x) p μPlus μMinus, ω.1 0 = x := by
  rw [canonicalCtrwMeasure_def, ae_iff]
  have hset : {a : CanonicalCtrwSpace | ¬a.1 0 = x} = {u : ℕ → ℕ | u 0 ≠ x} ×ˢ univ := by
    ext a; simp
  have h0 := ae_iff.mp
    (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := birthDeathKernel p) x)
  rw [hset, Measure.prod_prod, h0, zero_mul]

/-- Under `canonicalCtrwMeasure`, trajectories are nearest-neighbor and all waiting times are
strictly positive almost surely. -/
lemma ae_canonicalCtrw_pos_and_nearestNeighbor
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀] :
    ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
      IsNearestNeighborPath (fun k ↦ canonicalChain k ω) ∧
      ∀ i k : ℕ, 0 < canonicalTauPlus i k ω ∧ 0 < canonicalTauMinus i k ω := by
  have : ∀ i, IsProbabilityMeasure (μPlus i) := hμ.1
  have : ∀ i, IsProbabilityMeasure (μMinus i) := hμ.2.1
  have hnn : ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
      IsNearestNeighborPath (fun k ↦ canonicalChain k ω) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_iUnion_null (s := fun k : ℕ ↦
        {ω : CanonicalCtrwSpace | ¬(ω.1 (k + 1) = ω.1 k + 1 ∨ ω.1 (k + 1) + 1 = ω.1 k)})
        fun k ↦ ?_)
    · simp only [isNearestNeighborPath_def, canonicalChain_def, not_forall, mem_iUnion,
        mem_ofPred_eq] at hω ⊢
      exact hω
    · let B : Set (ℕ × ℕ) := {ab | ¬(ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1)}
      have hstep : markovChainLaw ν₀ (birthDeathKernel p)
          ((fun x : ℕ → ℕ ↦ (x k, x (k + 1))) ⁻¹' B) = 0 := by
        rw [← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
          TauCeti.Probability.markovChainLaw_map_pair_succ,
          Measure.compProd_apply MeasurableSet.of_discrete]
        have hker : ∀ a : ℕ, birthDeathKernel p a (Prod.mk a ⁻¹' B) = 0 := fun a ↦ by
          rcases a with _ | m
          · rw [birthDeathKernel_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp [B]
          · obtain ⟨h0, h1⟩ := hp.2 (m + 1) (by omega)
            rw [birthDeathKernel_succ_of_nonneg_of_le_one h0.le h1.le]; simp [B]
        simp_rw [hker]; exact lintegral_zero
      have hprod_set :
          {ω : CanonicalCtrwSpace | ¬(ω.1 (k + 1) = ω.1 k + 1 ∨ ω.1 (k + 1) + 1 = ω.1 k)} =
          ((fun x : ℕ → ℕ ↦ (x k, x (k + 1))) ⁻¹' B) ×ˢ univ := by ext ω; simp [B]
      rw [hprod_set, canonicalCtrwMeasure_def, Measure.prod_prod, hstep, zero_mul]
  have hpos_all : ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
      ∀ i k : ℕ, 0 < canonicalTauPlus i k ω ∧ 0 < canonicalTauMinus i k ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
    have hcompl : {x : ℝ | ¬0 < x} = (Ioi (0 : ℝ))ᶜ := by ext x; simp
    have hplus : ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus, 0 < canonicalTauPlus i k ω := by
      have hm : (canonicalCtrwMeasure ν₀ p μPlus μMinus).map (canonicalTauPlus i k) = μPlus i := by
        rw [canonicalCtrwMeasure_def]
        have hfn : canonicalTauPlus i k =
            (fun u : (ℕ × ℕ) → ℝ ↦ u (i, k)) ∘ Prod.fst ∘ Prod.snd :=
          funext (canonicalTauPlus_def i k)
        rw [hfn]
        exact ((measurePreserving_eval_infinitePi (fun ik : ℕ × ℕ ↦ μPlus ik.1) (i, k)).comp
          (measurePreserving_fst.comp measurePreserving_snd)).map_eq
      rw [← ae_map_iff (f := canonicalTauPlus i k)
          (by rw [show canonicalTauPlus i k =
              (fun u : (ℕ × ℕ) → ℝ ↦ u (i, k)) ∘ Prod.fst ∘ Prod.snd from
              funext (canonicalTauPlus_def i k)]
              exact ((measurable_pi_apply (i, k)).comp
                (measurable_fst.comp measurable_snd)).aemeasurable) measurableSet_Ioi,
        hm, ae_iff, hcompl, prob_compl_eq_zero_iff measurableSet_Ioi]; exact hμ.2.2.1 i
    have hminus : ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
        0 < canonicalTauMinus i k ω := by
      have hm : (canonicalCtrwMeasure ν₀ p μPlus μMinus).map (canonicalTauMinus i k) =
          μMinus i := by
        rw [canonicalCtrwMeasure_def]
        have hfn : canonicalTauMinus i k =
            (fun u : (ℕ × ℕ) → ℝ ↦ u (i, k)) ∘ Prod.snd ∘ Prod.snd :=
          funext (canonicalTauMinus_def i k)
        rw [hfn]
        exact ((measurePreserving_eval_infinitePi (fun ik : ℕ × ℕ ↦ μMinus ik.1) (i, k)).comp
          (measurePreserving_snd.comp measurePreserving_snd)).map_eq
      rw [← ae_map_iff (f := canonicalTauMinus i k)
          (by rw [show canonicalTauMinus i k =
              (fun u : (ℕ × ℕ) → ℝ ↦ u (i, k)) ∘ Prod.snd ∘ Prod.snd from
              funext (canonicalTauMinus_def i k)]
              exact ((measurable_pi_apply (i, k)).comp
                (measurable_snd.comp measurable_snd)).aemeasurable) measurableSet_Ioi,
        hm, ae_iff, hcompl, prob_compl_eq_zero_iff measurableSet_Ioi]; exact hμ.2.2.2 i
    exact hplus.and hminus
  exact hnn.and hpos_all

/-- Almost surely under `canonicalCtrwMeasure`, `canonicalCtrwHitTime n` coincides with the
measurable surrogate `canonicalCtrwHitTimeMeas n` for every `n : ℕ`. -/
lemma ae_canonicalCtrwHitTime_eq_meas
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀] :
    ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
      ∀ n : ℕ, canonicalCtrwHitTime n ω = canonicalCtrwHitTimeMeas n ω := by
  filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ ν₀] with ω ⟨_, hpos⟩ n
  rw [canonicalCtrwHitTime_def, canonicalCtrwHitTimeMeas_def,
    ctrwHitTime_eq_jumpTime_chainHitStep hpos n, chainHitStep_canonicalChain_eq_hittingAfter]
  cases hittingAfter (fun k x ↦ x k) {n} 0 ω.1 <;> rfl

/-- Almost surely under `altCtrwFamilyMeasure`, `canonicalCtrwHitTime b (ω a)` equals
`canonicalCtrwHitTimeMeas b (ω a)`. -/
lemma ae_eval_infinitePi_hitTime_eq_meas
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (a b : ℕ) :
    (fun ω : AltCtrwFamilySpace ↦ canonicalCtrwHitTime b (ω a)) =ᵐ[
      altCtrwFamilyMeasure p μPlus μMinus]
      fun ω ↦ canonicalCtrwHitTimeMeas b (ω a) := by
  have : ∀ i, IsProbabilityMeasure (μPlus i) := hμ.1
  have : ∀ i, IsProbabilityMeasure (μMinus i) := hμ.2.1
  exact (measurePreserving_eval_infinitePi
    (fun m : ℕ ↦ canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus) a).quasiMeasurePreserving.ae
    (p := fun w : CanonicalCtrwSpace ↦ canonicalCtrwHitTime b w = canonicalCtrwHitTimeMeas b w)
    ((ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac a)).mono fun _ hw ↦ hw b)

/-- Pushforward of `altCtrwFamilyMeasure` along `ω ↦ canonicalCtrwHitTimeMeas b (ω a)`. -/
lemma map_eval_infinitePi_hitTimeMeas
    (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)]
    (a b : ℕ) :
    (altCtrwFamilyMeasure p μPlus μMinus).map
        (fun ω : AltCtrwFamilySpace ↦ canonicalCtrwHitTimeMeas b (ω a)) =
      (canonicalCtrwMeasure (Measure.dirac a) p μPlus μMinus).map
        (canonicalCtrwHitTimeMeas b) := by
  have hm := (measurePreserving_eval_infinitePi
    (fun m : ℕ ↦ canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus) a).map_eq
  rw [altCtrwFamilyMeasure_def,
    show (fun ω : AltCtrwFamilySpace ↦ canonicalCtrwHitTimeMeas b (ω a)) =
      canonicalCtrwHitTimeMeas b ∘ (fun ω : AltCtrwFamilySpace ↦ ω a) from rfl,
    ← Measure.map_map (measurable_canonicalCtrwHitTimeMeas b) (measurable_pi_apply a), hm]

/-- Probability of never hitting `b` in terms of `markovChainLaw`. -/
lemma canonicalCtrwMeasure_hitTimeMeas_eq_top
    (ν₀ : Measure ℕ) (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] (b : ℕ) :
    canonicalCtrwMeasure ν₀ p μPlus μMinus {w | canonicalCtrwHitTimeMeas b w = ⊤} =
      markovChainLaw ν₀ (birthDeathKernel p)
        {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {b} 0 u = ⊤} := by
  rw [canonicalCtrwMeasure_def]
  have heq : {w : CanonicalCtrwSpace | canonicalCtrwHitTimeMeas b w = ⊤} =
      {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {b} 0 u = ⊤} ×ˢ univ := by
    ext w; simp only [canonicalCtrwHitTimeMeas_def, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    cases hittingAfter (fun k u ↦ u k) {b} 0 w.1 <;> simp
  rw [heq, Measure.prod_prod, measure_univ, mul_one]

/-- Probability of hitting `b` in finite time in terms of `markovChainLaw`. -/
lemma canonicalCtrwMeasure_hitTimeMeas_lt_top
    (ν₀ : Measure ℕ) (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] (b : ℕ) :
    canonicalCtrwMeasure ν₀ p μPlus μMinus {w | canonicalCtrwHitTimeMeas b w < ⊤} =
      markovChainLaw ν₀ (birthDeathKernel p)
        {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {b} 0 u ≠ ⊤} := by
  rw [canonicalCtrwMeasure_def]
  have heq : {w : CanonicalCtrwSpace | canonicalCtrwHitTimeMeas b w < ⊤} =
      {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {b} 0 u ≠ ⊤} ×ˢ univ := by
    ext w; simp only [canonicalCtrwHitTimeMeas_def, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    cases hittingAfter (fun k u ↦ u k) {b} 0 w.1 <;> simp
  rw [heq, Measure.prod_prod, measure_univ, mul_one]

private lemma ae_tsum_eq_of_ae_pointwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : ℕ → Ω → ℝ≥0∞} (hae : ∀ k : ℕ, f k =ᵐ[μ] g k) :
    (fun ω ↦ ∑' k : ℕ, f k ω) =ᵐ[μ] fun ω ↦ ∑' k : ℕ, g k ω := by
  rw [EventuallyEq, ae_iff]
  have hsub : {ω | (∑' k : ℕ, f k ω) ≠ ∑' k : ℕ, g k ω} ⊆ ⋃ k : ℕ, {ω | f k ω ≠ g k ω} := by
    intro ω hω; by_contra hall
    exact hω (tsum_congr fun k ↦ by_contra fun hk ↦ hall (mem_iUnion.mpr ⟨k, hk⟩))
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦ ae_iff.mp (hae k))

/-- Almost surely under `altCtrwFamilyMeasure`, `altImplosionTime` equals the countable sum
of measurable surrogates `canonicalCtrwHitTimeMeas k (ω (k + 1))`. -/
lemma ae_altImplosionTime_eq_tsum_meas
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    altImplosionTime =ᵐ[altCtrwFamilyMeasure p μPlus μMinus]
      fun ω ↦ ∑' k : ℕ, canonicalCtrwHitTimeMeas k (ω (k + 1)) := by
  have hdef : altImplosionTime = fun ω ↦ ∑' k : ℕ, downwardHitTime (k + 1) ω :=
    funext altImplosionTime_def
  rw [hdef]
  exact ae_tsum_eq_of_ae_pointwise _ fun k ↦ ae_eval_infinitePi_hitTime_eq_meas hp hμ (k + 1) k

/-! ### 3. Shifted-and-Joined Trajectory `Z_n(t)` (`\eqref{eqn: Z_n}`) -/

/-- Cumulative downward hitting time `θ_n + θ_{n-1} + ... + θ_{n-m+1}` (`0 ≤ m ≤ n`). -/
noncomputable def downwardPartialSum (n m : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range m, downwardHitTime (n - j) ω

/-- Definitional expansion of `downwardPartialSum`. -/
lemma downwardPartialSum_def (n m : ℕ) (ω : AltCtrwFamilySpace) :
    downwardPartialSum n m ω = ∑ j ∈ Finset.range m, downwardHitTime (n - j) ω := (rfl)

@[simp]
lemma downwardPartialSum_zero (n : ℕ) (ω : AltCtrwFamilySpace) :
    downwardPartialSum n 0 ω = 0 := by simp [downwardPartialSum_def]

lemma downwardPartialSum_succ (n m : ℕ) (ω : AltCtrwFamilySpace) :
    downwardPartialSum n (m + 1) ω = downwardPartialSum n m ω + downwardHitTime (n - m) ω := by
  simp [downwardPartialSum_def, Finset.sum_range_succ]

lemma downwardPartialSum_succ_succ (n m : ℕ) (ω : AltCtrwFamilySpace) :
    downwardPartialSum (n + 1) (m + 1) ω =
      downwardHitTime (n + 1) ω + downwardPartialSum n m ω := by
  simp only [downwardPartialSum_def, Finset.sum_range_succ']; rw [add_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp

lemma downwardPartialSum_self (n : ℕ) (ω : AltCtrwFamilySpace) :
    downwardPartialSum n n ω = ∑ k ∈ Finset.range n, downwardHitTime (k + 1) ω := by
  rw [downwardPartialSum_def,
    ← Finset.sum_range_reflect (fun k ↦ downwardHitTime (k + 1) ω) n]
  exact Finset.sum_congr rfl fun j hj ↦ congrArg (fun k ↦ downwardHitTime k ω)
    (by have := Finset.mem_range.mp hj; omega)

/-- Shifted-and-joined continuous-time random walk `Z_n(t)` (`\eqref{eqn: Z_n}`). -/
noncomputable def joinedCtrwPath : ℕ → ℝ → AltCtrwFamilySpace → WithTop ℕ
  | 0, t, ω => canonicalCtrwPath t (ω 0)
  | n + 1, t, ω =>
    if ENNReal.ofReal t < downwardHitTime (n + 1) ω then
      canonicalCtrwPath t (ω (n + 1))
    else if downwardHitTime (n + 1) ω = ⊤ then
      ⊤
    else
      joinedCtrwPath n (t - (downwardHitTime (n + 1) ω).toReal) ω

@[simp]
lemma joinedCtrwPath_zero (t : ℝ) (ω : AltCtrwFamilySpace) :
    joinedCtrwPath 0 t ω = canonicalCtrwPath t (ω 0) := (rfl)

lemma joinedCtrwPath_succ_of_lt {n : ℕ} {t : ℝ} {ω : AltCtrwFamilySpace}
    (ht : ENNReal.ofReal t < downwardHitTime (n + 1) ω) :
    joinedCtrwPath (n + 1) t ω = canonicalCtrwPath t (ω (n + 1)) := by
  simp [joinedCtrwPath, ht]

lemma joinedCtrwPath_succ_of_le {n : ℕ} {t : ℝ} {ω : AltCtrwFamilySpace}
    (ht : downwardHitTime (n + 1) ω ≤ ENNReal.ofReal t) :
    joinedCtrwPath (n + 1) t ω =
      joinedCtrwPath n (t - (downwardHitTime (n + 1) ω).toReal) ω := by
  have hnot_lt : ¬ENNReal.ofReal t < downwardHitTime (n + 1) ω := not_lt.mpr ht
  have hne_top : downwardHitTime (n + 1) ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  simp [joinedCtrwPath, hnot_lt, hne_top]

private lemma ofReal_sub_toReal {t : ℝ} {θ : ℝ≥0∞} (hθ : θ ≤ ENNReal.ofReal t) :
    ENNReal.ofReal (t - θ.toReal) = ENNReal.ofReal t - θ := by
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hθ)]

/-- Piecewise formula `\eqref{eqn: Z_n}` on `[θ_n + ... + θ_{n-m+1}, θ_n + ... + θ_{n-m})`. -/
theorem joinedCtrwPath_eq_of_mem_Ico :
    ∀ {n m : ℕ} {t : ℝ} {ω : AltCtrwFamilySpace},
      m < n →
      downwardPartialSum n m ω ≤ ENNReal.ofReal t →
      ENNReal.ofReal t < downwardPartialSum n (m + 1) ω →
      joinedCtrwPath n t ω =
        canonicalCtrwPath (t - (downwardPartialSum n m ω).toReal) (ω (n - m))
  | 0, _, _, _, hm, _, _ => by omega
  | n + 1, 0, t, ω, _, _, hlt => by
    rw [joinedCtrwPath_succ_of_lt (by simpa [downwardPartialSum_succ] using hlt)]; simp
  | n + 1, m + 1, t, ω, hm, hle, hlt => by
    rw [downwardPartialSum_succ_succ] at hle hlt
    have hθ_le : downwardHitTime (n + 1) ω ≤ ENNReal.ofReal t := le_self_add.trans hle
    have hθ_ne : downwardHitTime (n + 1) ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hθ_le
    have hsub := ofReal_sub_toReal hθ_le
    have hle' : downwardPartialSum n m ω ≤
        ENNReal.ofReal (t - (downwardHitTime (n + 1) ω).toReal) := by
      rw [hsub, ← ENNReal.add_le_add_iff_right hθ_ne, tsub_add_cancel_of_le hθ_le]; rwa [add_comm]
    have hlt' : ENNReal.ofReal (t - (downwardHitTime (n + 1) ω).toReal) <
        downwardPartialSum n (m + 1) ω := by
      rw [hsub]; exact ENNReal.sub_lt_of_lt_add hθ_le (by rwa [add_comm] at hlt)
    have hsum_ne : downwardPartialSum n m ω ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hle)
    rw [joinedCtrwPath_succ_of_le hθ_le,
      joinedCtrwPath_eq_of_mem_Ico (m := m) (by omega) hle' hlt']
    congr 1
    · rw [downwardPartialSum_succ_succ, ENNReal.toReal_add hθ_ne hsum_ne]; ring
    · congr 1; omega

/-- Recursive shift identity: `Z_{n+m}(t) = Z_n(t - (θ_{n+m} + ... + θ_{n+1}))`. -/
lemma joinedCtrwPath_add_eq_shift (n : ℕ) :
    ∀ (m : ℕ) {t : ℝ} {ω : AltCtrwFamilySpace},
      0 ≤ t →
      downwardPartialSum (n + m) m ω ≤ ENNReal.ofReal t →
      joinedCtrwPath (n + m) t ω =
        joinedCtrwPath n (t - (downwardPartialSum (n + m) m ω).toReal) ω
  | 0, t, ω, _, _ => by simp
  | m + 1, t, ω, ht, hle => by
    rw [Nat.add_succ] at hle ⊢; rw [downwardPartialSum_succ_succ] at hle
    have hθ_le : downwardHitTime (n + m + 1) ω ≤ ENNReal.ofReal t := le_self_add.trans hle
    have hθ_ne : downwardHitTime (n + m + 1) ω ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hθ_le
    have hθ_real : (downwardHitTime (n + m + 1) ω).toReal ≤ t :=
      (ENNReal.toReal_le_toReal hθ_ne ENNReal.ofReal_ne_top).mpr hθ_le |>.trans_eq
        (ENNReal.toReal_ofReal ht)
    have hsub := ofReal_sub_toReal hθ_le
    have hle' : downwardPartialSum (n + m) m ω ≤
        ENNReal.ofReal (t - (downwardHitTime (n + m + 1) ω).toReal) := by
      rw [hsub, ← ENNReal.add_le_add_iff_right hθ_ne, tsub_add_cancel_of_le hθ_le]; rwa [add_comm]
    have hsum_ne : downwardPartialSum (n + m) m ω ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hle)
    rw [joinedCtrwPath_succ_of_le hθ_le,
      joinedCtrwPath_add_eq_shift n m (sub_nonneg.mpr hθ_real) hle']
    congr 1; rw [downwardPartialSum_succ_succ, ENNReal.toReal_add hθ_ne hsum_ne]; ring

/-- Terminal regime of `\eqref{eqn: Z_n}`: `Z_n(t) = Y_0(t - (θ_n + ... + θ_1))` for
`t ≥ θ_n + ... + θ_1`. -/
theorem joinedCtrwPath_eq_of_ge_sum {n : ℕ} {t : ℝ} {ω : AltCtrwFamilySpace}
    (ht : 0 ≤ t) (hle : downwardPartialSum n n ω ≤ ENNReal.ofReal t) :
    joinedCtrwPath n t ω =
      canonicalCtrwPath (t - (downwardPartialSum n n ω).toReal) (ω 0) := by
  simpa using joinedCtrwPath_add_eq_shift 0 n ht (by simpa using hle)

end Papers.arxiv_2511_11076
