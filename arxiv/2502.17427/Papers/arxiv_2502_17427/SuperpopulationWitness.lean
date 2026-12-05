module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.ProbabilityConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp

/-!
# Non-Vacuity Witness for the I.I.D. Superpopulation Setting

This module constructs an unconditional non-degenerate probability space instantiation showing
joint satisfiability of all hypotheses of `superpopulation_neymanRegret_nonneg` and
`corollary2_superpopulation_convergence` (Corollary 2 of `arXiv:2502.17427v1`) with genuinely
random, non-constant i.i.d. potential outcomes and an adaptive `ClipOGD`^`SC` design.

## Main declarations

- `Papers.arxiv_2502_17427.nonvacuity_superpopulation_hypotheses`: simultaneous instantiation of
  all hypotheses of `superpopulation_neymanRegret_nonneg` and
  `corollary2_superpopulation_convergence` on `(ℕ × Bool) → ℝ` with i.i.d. `Uniform(0, 1)` draws
  for both treatment coin flips and two-point random potential outcomes.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section SuperpopulationWitness

private abbrev SuperpopSampleSpace := (ℕ × Bool) → ℝ

private noncomputable def superpopUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureSuperpopUnit :
    IsProbabilityMeasure superpopUnitMeasure where
  measure_univ := by
    simp [superpopUnitMeasure, Real.volume_Ioc]

private noncomputable def superpopMeasure : Measure SuperpopSampleSpace :=
  Measure.infinitePi (fun _ : ℕ × Bool ↦ superpopUnitMeasure)

private instance instIsProbabilityMeasureSuperpop :
    IsProbabilityMeasure superpopMeasure := by
  dsimp only [superpopMeasure]
  infer_instance

private noncomputable def superpopOutcomes (t : ℕ) (ω : SuperpopSampleSpace) (b : Bool) : ℝ :=
  if b then (if ω (t, false) ≤ 1 / 2 then 1 else 2) else 2

private lemma superpopOutcomes_measurable_coord (t : ℕ) (b : Bool) :
    Measurable[MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω (t, false)) inferInstance]
      (fun ω ↦ superpopOutcomes t ω b) := by
  have hcoord : Measurable[MeasurableSpace.comap
      (fun ω : SuperpopSampleSpace ↦ ω (t, false)) inferInstance]
      (fun ω : SuperpopSampleSpace ↦ ω (t, false)) :=
    measurable_iff_comap_le.mpr le_rfl
  cases b
  · simp only [superpopOutcomes, Bool.false_eq_true, ↓reduceIte]
    exact measurable_const
  · simp only [superpopOutcomes, ↓reduceIte]
    have hg : Measurable (fun x : ℝ ↦ if x ≤ 1 / 2 then (1 : ℝ) else 2) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact hg.comp hcoord

private noncomputable def superpopFiltration :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ × Bool ↦ ℝ)) where
  seq t := ⨆ i ∈ {i : ℕ × Bool | i.1 < t},
    MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω i) inferInstance
  mono' _ _ hab := iSup₂_le fun i hi ↦
    le_iSup₂_of_le i (Nat.lt_of_lt_of_le hi hab) le_rfl
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma superpop_coord_indep_iSup {j : ℕ × Bool} {T : Set (ℕ × Bool)} (hj : j ∉ T) :
    Indep (MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω j) inferInstance)
      (⨆ i ∈ T, MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω i) inferInstance)
      superpopMeasure := by
  have hi : iIndepFun (fun i (ω : SuperpopSampleSpace) ↦ ω i) superpopMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ × Bool ↦ superpopUnitMeasure)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({j} : Set (ℕ × Bool)) T := Set.disjoint_singleton_left.mpr hj
  have hind := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi.iIndep hdisj
  simpa only [iSup_singleton] using hind

private lemma superpopOutcomes_measurable (t : ℕ) (b : Bool) :
    Measurable[superpopFiltration (t + 1)] (fun ω ↦ superpopOutcomes t ω b) :=
  (superpopOutcomes_measurable_coord t b).mono
    (le_iSup₂_of_le (t, false) (Nat.lt_succ_self t) le_rfl) le_rfl

private lemma superpopOutcomes_indep (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (superpopOutcomes t ω false,
      superpopOutcomes t ω true)) inferInstance) (superpopFiltration t) superpopMeasure := by
  have hm_pair : Measurable[MeasurableSpace.comap
      (fun ω : SuperpopSampleSpace ↦ ω (t, false)) inferInstance]
      (fun ω ↦ (superpopOutcomes t ω false, superpopOutcomes t ω true)) :=
    (superpopOutcomes_measurable_coord t false).prodMk
      (superpopOutcomes_measurable_coord t true)
  exact indep_of_indep_of_le_left
    (superpop_coord_indep_iSup (j := (t, false)) (T := {i : ℕ × Bool | i.1 < t})
      (by simp))
    (measurable_iff_comap_le.mp hm_pair)

private lemma superpopOutcomes_identDistrib (t : ℕ) :
    IdentDistrib (fun ω ↦ (superpopOutcomes t ω false, superpopOutcomes t ω true))
      (fun ω ↦ (superpopOutcomes 0 ω false, superpopOutcomes 0 ω true))
      superpopMeasure superpopMeasure := by
  let g : ℝ → ℝ × ℝ := fun x ↦ (2, if x ≤ 1 / 2 then 1 else 2)
  have hg : Measurable g :=
    measurable_const.prodMk (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hbase : IdentDistrib (fun ω : SuperpopSampleSpace ↦ ω (t, false))
      (fun ω : SuperpopSampleSpace ↦ ω (0, false)) superpopMeasure superpopMeasure := by
    refine ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩
    dsimp only [superpopMeasure]
    rw [Measure.infinitePi_map_eval (fun _ : ℕ × Bool ↦ superpopUnitMeasure) (t, false),
      Measure.infinitePi_map_eval (fun _ : ℕ × Bool ↦ superpopUnitMeasure) (0, false)]
  simpa [g, superpopOutcomes, Function.comp_def] using hbase.comp hg

private lemma superpop_coin_indep (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω (t, true)) inferInstance)
      (withOutcomesFiltration superpopFiltration superpopOutcomes
        superpopOutcomes_measurable t)
      superpopMeasure := by
  let T : Set (ℕ × Bool) := {i : ℕ × Bool | i.1 < t ∨ i.2 = false}
  have hle_fil : superpopFiltration t ≤
      ⨆ i ∈ T, MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω i) inferInstance :=
    iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Or.inl hi) le_rfl
  have hle_out : outcomeSigmaAlgebra superpopOutcomes ≤
      ⨆ i ∈ T, MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω i) inferInstance := by
    refine iSup_le fun s ↦ iSup_le fun b ↦ ?_
    exact (measurable_iff_comap_le.mp (superpopOutcomes_measurable_coord s b)).trans
      (le_iSup₂_of_le (s, false) (Or.inr rfl) le_rfl)
  change Indep (MeasurableSpace.comap (fun ω : SuperpopSampleSpace ↦ ω (t, true)) inferInstance)
    (superpopFiltration t ⊔ outcomeSigmaAlgebra superpopOutcomes) superpopMeasure
  exact indep_of_indep_of_le_right
    (superpop_coord_indep_iSup (j := (t, true)) (T := T) (by simp [T]))
    (sup_le hle_fil hle_out)

private lemma measurable_decide_superpop {Ω : Type*} {m : MeasurableSpace Ω} (p : Ω → Prop)
    [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω}) :
    Measurable[m] (fun ω ↦ decide (p ω)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs_univ : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hs_univ, Set.preimage_univ]; exact MeasurableSet.univ
  · have hs_t : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun ω ↦ decide (p ω)) ⁻¹' s = {ω | p ω} := by ext ω; simp [hs_t]
    rw [hpre]; exact hp
  · have hs_f : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun ω ↦ decide (p ω)) ⁻¹' s = {ω | p ω}ᶜ := by ext ω; simp [hs_f]
    rw [hpre]; exact hp.compl
  · have hs_emp : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hs_emp, Set.preimage_empty]; exact MeasurableSet.empty

private noncomputable def superpopClip (x : ℝ) : ℝ :=
  4 * x ^ ((1 : ℝ) / 12)

private noncomputable def superpopClipInv (v : ℝ) : ℝ :=
  max 1 ((v / 4) ^ (12 : ℝ))

private lemma superpopClippingSchedule : ClippingSchedule superpopClip superpopClipInv where
  h_gt_two x hx := by
    have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 12) := Real.one_le_rpow hx (by norm_num)
    dsimp only [superpopClip]; linarith
  h_strictMono x hx y _ hxy := by
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    dsimp only [superpopClip]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx0 hxy (by norm_num)) (by norm_num)
  left_inv x hx := by
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    have hpow : (superpopClip x / 4) ^ (12 : ℝ) = x := by
      dsimp only [superpopClip]
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← Real.rpow_mul hx0]
      norm_num
    dsimp only [superpopClipInv]
    rw [hpow, max_eq_right hx]
  right_inv y hy := by
    have h1 : superpopClip 1 = 4 := by dsimp only [superpopClip]; norm_num
    have hy4 : 4 ≤ y := h1 ▸ hy
    have hq1 : 1 ≤ y / 4 := by linarith
    have hmax : max 1 ((y / 4) ^ (12 : ℝ)) = (y / 4) ^ (12 : ℝ) :=
      max_eq_right (Real.one_le_rpow hq1 (by norm_num))
    dsimp only [superpopClip, superpopClipInv]
    rw [hmax, ← Real.rpow_mul (by linarith : 0 ≤ y / 4)]
    norm_num
    ring
  hInv_ge_one v := le_max_left 1 _

private lemma superpopClip_rate :
    Filter.Tendsto
      (fun T : ℕ ↦ superpopClip (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ T : ℕ, 1 ≤ T →
      0 ≤ superpopClip (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ) ∧
      superpopClip (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ) ≤
        ((4 : ℝ) ^ 5 * 9) * (T : ℝ) ^ (-(1 : ℝ) / 3) := fun T hT ↦ by
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    have hT_ge : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith
    have hclip_pos : 0 < superpopClip (T : ℝ) := by
      dsimp only [superpopClip]; positivity
    have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    refine ⟨by positivity, ?_⟩
    have hlog_le : Real.log ((T : ℝ) + 1) ≤ 4 * ((T : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < (T : ℝ) + 1)
        ((1 : ℝ) / 4))
      rw [Real.log_rpow (by linarith : 0 < (T : ℝ) + 1)] at h1
      linarith
    have hTp1_le : ((T : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ 2 * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : ((T : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ (2 * (T : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by linarith) hT_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) hT_pos.le] at h1
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hT_pos.le _))
    have h1_le : (1 : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hT1 (by norm_num)
    have hlog1_le : Real.log ((T : ℝ) + 1) + 1 ≤ 9 * (T : ℝ) ^ ((1 : ℝ) / 4) := by linarith
    have hclip5 : superpopClip (T : ℝ) ^ 5 = (4 : ℝ) ^ 5 * (T : ℝ) ^ ((5 : ℝ) / 12) := by
      dsimp only [superpopClip]
      rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ ((1 : ℝ) / 12)) 5, ← Real.rpow_mul hT_pos.le]
      norm_num
    have hmul : superpopClip (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) ≤
        ((4 : ℝ) ^ 5 * 9) * ((T : ℝ) ^ ((5 : ℝ) / 12) * (T : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [hclip5]
      have := mul_le_mul_of_nonneg_left hlog1_le
        (by positivity : 0 ≤ (4 : ℝ) ^ 5 * (T : ℝ) ^ ((5 : ℝ) / 12))
      linarith [show (4 : ℝ) ^ 5 * (T : ℝ) ^ ((5 : ℝ) / 12) * (9 * (T : ℝ) ^ ((1 : ℝ) / 4)) =
        ((4 : ℝ) ^ 5 * 9) * ((T : ℝ) ^ ((5 : ℝ) / 12) * (T : ℝ) ^ ((1 : ℝ) / 4)) by ring]
    have hpow_div : (T : ℝ) ^ ((5 : ℝ) / 12) * (T : ℝ) ^ ((1 : ℝ) / 4) / (T : ℝ) =
        (T : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hT_pos, ← Real.rpow_sub_one hT_pos.ne']
      congr 1; norm_num
    calc superpopClip (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)
      _ ≤ ((4 : ℝ) ^ 5 * 9) * ((T : ℝ) ^ ((5 : ℝ) / 12) * (T : ℝ) ^ ((1 : ℝ) / 4)) / (T : ℝ) :=
          div_le_div_of_nonneg_right hmul hT_pos.le
      _ = ((4 : ℝ) ^ 5 * 9) * ((T : ℝ) ^ ((5 : ℝ) / 12) * (T : ℝ) ^ ((1 : ℝ) / 4) / (T : ℝ)) := by
          ring
      _ = ((4 : ℝ) ^ 5 * 9) * (T : ℝ) ^ (-(1 : ℝ) / 3) := by rw [hpow_div]
  have hneg_tendsto : Filter.Tendsto (fun T : ℕ ↦ ((4 : ℝ) ^ 5 * 9) * (T : ℝ) ^ (-(1 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
      simpa [show (-(1 : ℝ) / 3 : ℝ) = -((1 : ℝ) / 3) by ring] using
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul ((4 : ℝ) ^ 5 * 9)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg_tendsto ?_ ?_
  · exact Filter.Eventually.of_forall fun T ↦ by
      by_cases hT : T = 0
      · subst hT; simp
      · exact (hbound T (Nat.pos_of_ne_zero hT)).1
  · rw [Filter.eventually_atTop]
    exact ⟨1, fun T hT ↦ (hbound T hT).2⟩

private lemma clipOgdIterates_congr_outcomes {y₁ y₂ : ℕ → Bool → ℝ} {η δ : ℕ → ℝ}
    {Z₁ Z₂ : ℕ → Bool} (t : ℕ) (hy : ∀ s < t, ∀ b, y₁ s b = y₂ s b)
    (hZ : ∀ s < t, Z₁ s = Z₂ s) :
    clipOgdIterates y₁ η δ Z₁ t = clipOgdIterates y₂ η δ Z₂ t := by
  induction t with
  | zero => rw [clipOgdIterates_zero, clipOgdIterates_zero]
  | succ k ih =>
      have hk_lt : k < k + 1 := Nat.lt_succ_self k
      rw [clipOgdIterates_succ, clipOgdIterates_succ, clipOgdGradient_def, clipOgdGradient_def,
        hZ k hk_lt, hy k hk_lt true, hy k hk_lt false,
        ih (fun s hs b ↦ hy s (Nat.lt_trans hs hk_lt) b)
          (fun s hs ↦ hZ s (Nat.lt_trans hs hk_lt))]

private noncomputable def superpopSimZ (ω : SuperpopSampleSpace) : ℕ → Bool
  | 0 => decide (ω (0, true) ≤
      clipOgdSC (fun s b ↦ superpopOutcomes s ω b) 1 superpopClip (fun _ ↦ false) 0)
  | t + 1 =>
      let Zprev : ℕ → Bool := fun s ↦ if s ≤ t then superpopSimZ ω s else false
      decide (ω (t + 1, true) ≤
        clipOgdSC (fun s b ↦ superpopOutcomes s ω b) 1 superpopClip Zprev (t + 1))

private lemma superpopSim_properties :
    let p : ℕ → SuperpopSampleSpace → ℝ := fun t ω ↦
      clipOgdSC (fun s b ↦ superpopOutcomes s ω b) 1 superpopClip (fun s ↦ superpopSimZ ω s) t
    let Z : ℕ → SuperpopSampleSpace → Bool := fun t ω ↦ superpopSimZ ω t
    (∀ t : ℕ, StronglyMeasurable[superpopFiltration t] (p t)) ∧
    (∀ t : ℕ, Measurable[superpopFiltration (t + 1)] (Z t)) ∧
    IsAdaptiveDesign (withOutcomesFiltration superpopFiltration superpopOutcomes
      superpopOutcomes_measurable) superpopMeasure p Z := by
  intro p Z
  have hδ : ∀ t : ℕ, 0 < 1 / superpopClip (((t + 1 : ℕ) : ℝ)) ∧
      1 / superpopClip (((t + 1 : ℕ) : ℝ)) ≤ 1 - 1 / superpopClip (((t + 1 : ℕ) : ℝ)) := fun t ↦ by
    have hh2 : 2 < superpopClip ((t : ℝ) + 1) :=
      superpopClippingSchedule.h_gt_two _ (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hle : 1 / superpopClip ((t : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hh2.le
    push_cast
    exact ⟨one_div_pos.mpr (by linarith), by linarith⟩
  have hZ_eq : ∀ t ω, Z t ω = decide (ω (t, true) ≤ p t ω) := fun t ω ↦ by
    cases t with
    | zero =>
        simp only [Z, superpopSimZ, p, clipOgdSC_def, clipOgdIterates_zero]
    | succ k =>
        simp only [Z, superpopSimZ, p, clipOgdSC_def]
        congr 2
        exact clipOgdIterates_congr_outcomes (k + 1) (fun _ _ _ ↦ rfl) fun s hs ↦ by
          simp [Nat.lt_succ_iff.mp hs]
  have hp_Ioo : ∀ (t : ℕ) (ω : SuperpopSampleSpace), p t ω ∈ Set.Ioo (0 : ℝ) 1 := fun t ω ↦ by
    dsimp only [p]
    rw [clipOgdSC_def]
    have hm := clipOgdIterates_mem_clipped (fun s b ↦ superpopOutcomes s ω b)
      (fun s ↦ 1 / (2 * (1 : ℝ) ^ 2 * (s : ℝ))) (fun s ↦ 1 / superpopClip (s : ℝ))
      (fun s ↦ superpopSimZ ω s) (fun s ↦ (hδ s).2) t
    exact ⟨lt_of_lt_of_le (hδ t).1 hm.1, lt_of_le_of_lt hm.2 (by linarith [(hδ t).1])⟩
  have hboth : ∀ t : ℕ,
      StronglyMeasurable[superpopFiltration t] (p t) ∧
        Measurable[superpopFiltration (t + 1)] (Z t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        let ytr : ℕ → SuperpopSampleSpace → Bool → ℝ :=
          fun s ω b ↦ if s < t then superpopOutcomes s ω b else 0
        let Ztr : ℕ → SuperpopSampleSpace → Bool :=
          fun s ω ↦ if s < t then Z s ω else false
        have hytr : ∀ (s : ℕ) (b : Bool),
            StronglyMeasurable[superpopFiltration t] (fun ω ↦ ytr s ω b) := fun s b ↦ by
          by_cases hst : s < t
          · have hle : superpopFiltration (s + 1) ≤ superpopFiltration t :=
              superpopFiltration.mono hst
            have hsm : StronglyMeasurable[superpopFiltration (s + 1)]
                (fun ω ↦ superpopOutcomes s ω b) :=
              (superpopOutcomes_measurable s b).stronglyMeasurable
            simpa [ytr, hst] using hsm.mono hle
          · have heq : (fun ω ↦ ytr s ω b) = fun _ ↦ (0 : ℝ) := by
              ext ω; simp [ytr, hst]
            rw [heq]; exact stronglyMeasurable_const
        have hZtr : ∀ s : ℕ, Measurable[superpopFiltration t] (Ztr s) := fun s ↦ by
          by_cases hst : s < t
          · have hle : superpopFiltration (s + 1) ≤ superpopFiltration t :=
              superpopFiltration.mono hst
            simpa [Ztr, hst] using (ih s hst).2.mono hle le_rfl
          · simp [Ztr, hst]
        have hp_eq : p t = fun ω ↦ clipOgdSC (fun s b ↦ ytr s ω b) 1 superpopClip
            (fun s ↦ Ztr s ω) t := by
          ext ω
          simp only [p, clipOgdSC_def]
          exact clipOgdIterates_congr_outcomes t (fun s hs b ↦ by simp [ytr, hs])
            (fun s hs ↦ by simp [Ztr, hs, Z])
        let ℱconst : Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ × Bool ↦ ℝ)) := {
          seq := fun _ ↦ superpopFiltration t
          mono' := fun _ _ _ ↦ le_rfl
          le' := fun _ ↦ superpopFiltration.le t
        }
        have hp_sm : StronglyMeasurable[superpopFiltration t] (p t) := by
          rw [hp_eq]
          have hiter := clipOgdIterates_stronglyMeasurable_of_outcomes
            (ℱ := ℱconst) (y := fun ω s b ↦ ytr s ω b)
            hytr
            (fun s ↦ 1 / (2 * (1 : ℝ) ^ 2 * (s : ℝ))) (fun s ↦ 1 / superpopClip (s : ℝ)) hZtr t
          simpa only [clipOgdSC_def] using hiter
        refine ⟨hp_sm, ?_⟩
        have hcoin_m : Measurable[superpopFiltration (t + 1)]
            (fun ω : SuperpopSampleSpace ↦ ω (t, true)) :=
          measurable_iff_comap_le.mpr (le_iSup₂_of_le (t, true) (Nat.lt_succ_self t) le_rfl)
        have hp_m : Measurable[superpopFiltration (t + 1)] (p t) :=
          (hp_sm.mono (superpopFiltration.mono (Nat.le_succ t))).measurable
        have hZ_fun : Z t = fun ω ↦ decide (ω (t, true) ≤ p t ω) := funext (hZ_eq t)
        rw [hZ_fun]
        exact measurable_decide_superpop _ (measurableSet_le hcoin_m hp_m)
  let ℱY := withOutcomesFiltration superpopFiltration superpopOutcomes superpopOutcomes_measurable
  refine ⟨fun t ↦ (hboth t).1, fun t ↦ (hboth t).2, ?_⟩
  refine ⟨fun t ↦ ((hboth t).1).mono
      (le_sup_left : superpopFiltration t ≤ ℱY t),
    hp_Ioo,
    fun t ↦ ((hboth t).2).mono
      (le_sup_left : superpopFiltration (t + 1) ≤ ℱY (t + 1)) le_rfl,
    fun t ↦ ?_⟩
  let f : ℝ × ℝ → ℝ := fun q ↦ if q.2 ≤ q.1 then (1 : ℝ) else 0
  have hf_set : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hf_sm : StronglyMeasurable f := by
    have heq : f = ({q : ℝ × ℝ | q.2 ≤ q.1}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext q; by_cases hq : q.2 ≤ q.1 <;> simp [f, hq]
    rw [heq]; exact stronglyMeasurable_const.indicator hf_set
  have hind_eq : {ω : SuperpopSampleSpace | Z t ω = true}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ f (p t ω, ω (t, true)) := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hZ_eq t ω, decide_eq_true_eq, f]
  have hp_m : Measurable[ℱY t] (p t) := (((hboth t).1).mono le_sup_left).measurable
  have hcoin_m0 : Measurable (fun ω : SuperpopSampleSpace ↦ ω (t, true)) :=
    measurable_pi_apply (t, true)
  have hcomp_m : Measurable (fun ω ↦ f (p t ω, ω (t, true))) :=
    hf_sm.measurable.comp ((hp_m.mono (ℱY.le t) le_rfl).prodMk hcoin_m0)
  have hint : Integrable (fun ω ↦ f (p t ω, ω (t, true))) superpopMeasure :=
    Integrable.of_bound hcomp_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [f]; split_ifs <;> norm_num)
  rw [hind_eq]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱY.le t) hp_m hcoin_m0 (superpop_coin_indep t) hf_sm hint
  refine hce.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hmap : superpopMeasure.map (fun ω : SuperpopSampleSpace ↦ ω (t, true)) =
      superpopUnitMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ × Bool ↦ superpopUnitMeasure) (t, true)
  rw [hmap]
  have hx0 : 0 < p t ω := (hp_Ioo t ω).1
  have hx1 : p t ω < 1 := (hp_Ioo t ω).2
  have hf_slice : (fun y : ℝ ↦ f (p t ω, y)) =
      (Set.Iic (p t ω)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : y ≤ p t ω <;> simp [f, hy]
  rw [hf_slice, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]
  have hinter : Set.Iic (p t ω) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (p t ω) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro ⟨hy1, hy2, _⟩; exact ⟨hy2, hy1⟩
    · rintro ⟨hy1, hy2⟩; exact ⟨hy2, hy1, le_trans hy2 hx1.le⟩
  rw [Measure.real, superpopUnitMeasure, Measure.restrict_apply measurableSet_Iic, hinter,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx0.le]

/-- Unconditional non-degenerate joint-hypothesis witness for the random i.i.d. superpopulation
setting (`superpopulation_neymanRegret_nonneg` and `corollary2_superpopulation_convergence`):
on the infinite product probability space `(ℕ × Bool) → ℝ` with i.i.d. `Uniform(0, 1)` draws for
treatment coin flips and random potential outcomes (`y t ω true ∈ {1, 2}`, `y t ω false = 2`),
all standing boundedness, i.i.d. independence/identical-distribution, clipping-rate, and adaptive
`ClipOGD`^`SC` measurability hypotheses hold simultaneously. -/
theorem nonvacuity_superpopulation_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (y : ℕ → Ω → Bool → ℝ) (c C : ℝ) (h hInv : ℝ → ℝ) (Z : ℕ → Ω → Bool)
        (hy_meas : ∀ (t : ℕ) (b : Bool), Measurable[ℱ (t + 1)] (fun ω ↦ y t ω b)),
        0 < c ∧ c < C ∧
        (∃ (t : ℕ) (ω₁ ω₂ : Ω) (b : Bool), y t ω₁ b ^ 2 ≠ y t ω₂ b ^ 2) ∧
        (∀ (t : ℕ) (ω : Ω) (b : Bool), |y t ω b| ≤ C) ∧
        (∀ (t : ℕ) (ω : Ω), c ^ 2 ≤ y t ω true ^ 2 + y t ω false ^ 2) ∧
        (∀ b : Bool, c ^ 2 ≤ ∫ ω, y 0 ω b ^ 2 ∂P) ∧
        (∀ t : ℕ,
          Indep (MeasurableSpace.comap (fun ω ↦ (y t ω false, y t ω true)) inferInstance)
            (ℱ t) P) ∧
        (∀ t : ℕ,
          IdentDistrib (fun ω ↦ (y t ω false, y t ω true))
            (fun ω ↦ (y 0 ω false, y 0 ω true)) P P) ∧
        ClippingSchedule h hInv ∧
        (∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) ∧
        IsAdaptiveDesign (withOutcomesFiltration ℱ y hy_meas) P
          (fun t ω ↦ clipOgdSC (fun s b ↦ y s ω b) c h (fun s ↦ Z s ω) t) Z ∧
        Filter.Tendsto
          (fun T : ℕ ↦ h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ))
          Filter.atTop (nhds 0) := by
  obtain ⟨_, hZ_meas, hDY⟩ := superpopSim_properties
  refine ⟨SuperpopSampleSpace, MeasurableSpace.pi, superpopFiltration, superpopMeasure,
    inferInstance, superpopOutcomes, 1, 2, superpopClip, superpopClipInv,
    (fun t ω ↦ superpopSimZ ω t), superpopOutcomes_measurable, by norm_num, by norm_num,
    ⟨0, (fun _ ↦ 1 / 4), (fun _ ↦ 1), true, by simp [superpopOutcomes]; norm_num⟩,
    ?_, ?_, ?_, superpopOutcomes_indep, superpopOutcomes_identDistrib,
    superpopClippingSchedule, hZ_meas, hDY, superpopClip_rate⟩
  · intro t ω b
    cases b
    · simp [superpopOutcomes]
    · dsimp only [superpopOutcomes]; split_ifs <;> norm_num
  · intro t ω
    dsimp only [superpopOutcomes]; split_ifs <;> norm_num
  · intro b
    have hpt : ∀ ω : SuperpopSampleSpace, (1 : ℝ) ^ 2 ≤ superpopOutcomes 0 ω b ^ 2 := fun ω ↦ by
      cases b
      · simp [superpopOutcomes]
      · dsimp only [superpopOutcomes]; split_ifs <;> norm_num
    have hint : Integrable (fun ω ↦ superpopOutcomes 0 ω b ^ 2) superpopMeasure :=
      Integrable.of_bound
        (((superpopOutcomes_measurable 0 b).mono (superpopFiltration.le 1) le_rfl).pow_const
          2).aestronglyMeasurable 4 (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            cases b
            · simp [superpopOutcomes]; norm_num
            · dsimp only [superpopOutcomes]; split_ifs <;> norm_num)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const ((1 : ℝ) ^ 2)) hint hpt

end SuperpopulationWitness

end Papers.arxiv_2502_17427
