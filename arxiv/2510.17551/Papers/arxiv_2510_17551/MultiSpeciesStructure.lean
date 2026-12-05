module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.TrajectoryCompactness
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.StopGrid
public import Papers.arxiv_2510_17551.MultiSpecies

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_17551.FrontierGeometry
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Multi-Species Variational Structure, Chattering Density, Transit Bounds, and Stop Grids

Section 11 (`prop:multi-structure`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression
Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `rBarMS`, `rBarMS_def`, `multiSpecies_runningPenalty_le_rBarMS`,
  `multiSpecies_transit_risk_bound_pure`, `multiSpecies_transit_risk_bound_relaxed`,
  `multiSpecies_transit_risk_bound`: uniform reachable running penalty bound `r̄` and max-rate
  transit risk/cost bounds (`lem:transit`).
* `ms_exists_subseq_limit_relaxedProfile`, `multiSpecies_exists_relaxedScalarOptimal`: sequential
  compactness and weak-* existence of optimal multi-species relaxed profiles (`lem:existence`).

## Source correspondence

* `main.tex`: Section 11 (`prop:multi-structure`), lifting
  `lem:existence` and `lem:transit` to the two-species `(N2, He)` dynamics (continued in
  `MultiSpeciesDensity.lean`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

private lemma ambientPressure_val {G : Type*} (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl
private lemma clampedPath_val {G : Type*} {m : DecompressionModel G} {u : ℝ}
    (q : DepthTrajectory m u) (t : ℝ) :
    clampedPath q t = q.z (max 0 (min t q.horizon)) := rfl

private lemma continuous_inspiredSpecies {G : Type*} (m : MultiSpeciesModel G)
    (s : InertSpecies) (g : G) : Continuous (m.inspiredSpecies s g) := by
  rw [show m.inspiredSpecies s g = fun z => m.speciesFrac s g * (m.pSurf + m.gamma * z - m.w)
    from funext fun z => by rw [m.inspiredSpecies_def, ambientPressure_val]]
  exact continuous_const.mul
    ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const)

private def pwGas {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] : List α → ℝ → G
  | [], s => g0 s
  | a :: L, s => if s ∈ P a then v a else pwGas g0 P v L s

private lemma pwGas_measurable {α G : Type*} [MeasurableSpace G] {g0 : ℝ → G}
    (hg0 : Measurable g0) (P : α → Set ℝ) (v : α → G) [∀ a, DecidablePred (· ∈ P a)] :
    ∀ L : List α, (∀ a ∈ L, MeasurableSet (P a)) → Measurable (pwGas g0 P v L)
  | [], _ => hg0
  | a :: L, hP => Measurable.ite (hP a List.mem_cons_self) measurable_const
      (pwGas_measurable hg0 P v L fun b hb => hP b (List.mem_cons_of_mem a hb))

private lemma pwGas_eq_of_mem {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] :
    ∀ (L : List α) {a : α} {s : ℝ}, a ∈ L → s ∈ P a → (∀ b ∈ L, s ∈ P b → b = a) →
      pwGas g0 P v L s = v a
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | b :: L, a, s, ha, hs, huniq => by
    dsimp only [pwGas]; split_ifs with h
    · rw [huniq b List.mem_cons_self h]
    · have haL : a ∈ L := (List.mem_cons.mp ha).resolve_left fun hab => h (hab ▸ hs)
      exact pwGas_eq_of_mem g0 P v L haL hs fun c hc => huniq c (List.mem_cons_of_mem b hc)

private lemma pwGas_eq_default {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] :
    ∀ (L : List α) {s : ℝ}, (∀ a ∈ L, s ∉ P a) → pwGas g0 P v L s = g0 s
  | [], _, _ => rfl
  | b :: L, s, h => by
    dsimp only [pwGas]
    rw [ite_eq_right_iff.mpr fun hs => absurd hs (h b List.mem_cons_self)]
    exact pwGas_eq_default g0 P v L fun a ha => h a (List.mem_cons_of_mem b ha)

private lemma ms_fin_prefix_sum_succ {M : ℕ} (τ : Fin M → ℝ) (j : Fin M) :
    (∑ i : Fin M, if i.1 < j.1 + 1 then τ i else 0) =
      (∑ i : Fin M, if i.1 < j.1 then τ i else 0) + τ j := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases h : i.1 < j.1 <;> simp [h, show i.1 < j.1 + 1 ↔ i.1 < j.1 by omega]
  · simp

private lemma ms_fin_block_sum {R L : ℕ} (f : Fin (R * L) → ℝ) (r : Fin R) :
    (∑ j : Fin (R * L), if j.1 < (r.1 + 1) * L then f j else 0) -
      (∑ j : Fin (R * L), if j.1 < r.1 * L then f j else 0) =
    ∑ l : Fin L, f ⟨r.1 * L + l.1, by nlinarith [r.2, l.2]⟩ := by
  rw [← Finset.sum_sub_distrib]
  have heq : ∀ j : Fin (R * L),
      (if j.1 < (r.1 + 1) * L then f j else 0) - (if j.1 < r.1 * L then f j else 0) =
      if r.1 * L ≤ j.1 ∧ j.1 < (r.1 + 1) * L then f j else 0 := fun j => by
    by_cases h1 : j.1 < r.1 * L
    · have h2 : j.1 < (r.1 + 1) * L :=
        Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right L (Nat.le_succ r.1))
      simp [h1, h2, not_le.mpr h1]
    · by_cases h2 : j.1 < (r.1 + 1) * L
      · simp [h1, h2, not_lt.mp h1]
      · simp [h1, h2]
  simp_rw [heq, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => (⟨j.1 - r.1 * L, by
      have hm := (Finset.mem_filter.mp hj).2; rw [Nat.add_mul, one_mul] at hm; omega⟩ : Fin L))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ h
    have hm1 := (Finset.mem_filter.mp ha₁).2; have hm2 := (Finset.mem_filter.mp ha₂).2
    have hval : a₁.1 - r.1 * L = a₂.1 - r.1 * L := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro b _
    refine ⟨⟨r.1 * L + b.1, by nlinarith [r.2, b.2]⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_add_right _ _, by nlinarith [b.2]⟩, Fin.ext (by simp)⟩
  · intro a ha; have hm := (Finset.mem_filter.mp ha).2
    congr 1; exact Fin.ext (by simp [Nat.add_sub_of_le hm.1])

private lemma ms_isFeasibleGas_iff {G : Type*} (m : DecompressionModel G) (z : ℝ) (g : G) :
    m.IsFeasibleGas z g ↔
      m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl

private lemma feasGap_spec {G : Type*} (m : DecompressionModel G) (g : G) :
    let F : ℝ → ℝ := fun z => max (m.pMin - m.ppO2 g z)
      (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
    Continuous F ∧ ∀ z, (m.IsFeasibleGas z g ↔ F z ≤ 0) := by
  have hpp : Continuous (m.ppO2 g) := continuous_const.mul
    ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const)
  have hend : Continuous (m.endDepth g) := (((continuous_const.mul ((continuous_const.add
    (continuous_const.mul continuous_id)).sub continuous_const)).add continuous_const).sub
    continuous_const).div_const _
  exact ⟨(continuous_const.sub hpp).max ((hpp.sub continuous_const).max
    (hend.sub continuous_const)), fun z => by
    simp only [ms_isFeasibleGas_iff, max_le_iff, sub_nonpos]⟩

private lemma ms_isClosed_feasibleGas {G : Type*} (m : DecompressionModel G) (g : G) :
    IsClosed {z : ℝ | m.IsFeasibleGas z g} := by
  let F : ℝ → ℝ := fun z => max (m.pMin - m.ppO2 g z)
    (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
  have hspec := feasGap_spec m g
  rw [show {z : ℝ | m.IsFeasibleGas z g} = {z : ℝ | F z ≤ 0} from Set.ext hspec.2]
  exact isClosed_le hspec.1 continuous_const

private lemma ms_dense_ae_Icc {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : IsClosed S)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), f t ∈ S) :
    ∀ t ∈ Set.Icc a b, f t ∈ S := fun t ht => by
  have hex : ∀ k : ℕ, ∃ u ∈ Set.Icc a b, |u - t| ≤ 1 / ((k : ℝ) + 1) ∧ f u ∈ S := fun k => by
    set δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
    set lo := max a (t - δ); set hi := min b (t + δ)
    have hlt : lo < hi := max_lt (lt_min (hab.trans_le le_rfl) (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith))
    have hsub : Set.Ioo lo hi ⊆ Set.Icc a b := fun _ hx =>
      ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
    have hpos : 0 < volume (Set.Ioo lo hi) := by rw [Real.volume_Ioo]; simp [hlt]
    have hnull : volume {s ∈ Set.Icc a b | f s ∉ S} = 0 := by
      have h1 := ae_iff.mp hae
      rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h1
    by_contra hnone; push Not at hnone
    have hle := measure_mono (μ := volume) (s := Set.Ioo lo hi) (t := {s ∈ Set.Icc a b | f s ∉ S})
      (fun s hs => ⟨hsub hs, hnone s (hsub hs) (abs_le.mpr ⟨by
        linarith [le_max_right a (t - δ), hs.1], by linarith [min_le_right b (t + δ), hs.2]⟩)⟩)
    exact hpos.not_ge (hle.trans hnull.le)
  choose u hu_mem hu_dist hu_S using hex
  have hu_tend : Tendsto u atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    exact ⟨K, fun n hn => by
      rw [Real.dist_eq]
      exact (hu_dist n).trans_lt (hK.trans_le' (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)))⟩
  exact hS.mem_of_tendsto ((hf t ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
      (Eventually.of_forall hu_mem)))
    (Eventually.of_forall hu_S)

private lemma ms_staged_pwProfile {G : Type*} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : MultiSpeciesModel G} {M : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {t' z' : Fin (M + 1) → ℝ} (ht'_mono : Monotone t') (ht'0 : t' 0 = 0)
    (ht'M : t' (Fin.last M) = T) (hz'0 : z' 0 = m.zStart) (hz'M : z' (Fin.last M) = 0)
    (hz'_range : ∀ k, z' k ∈ Set.Icc 0 m.zMax)
    (isHold : Fin M → Prop) [DecidablePred isHold]
    (hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → m.zExit ≤ z' j.castSucc))
    (htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc))
    (segGas : Fin M → G)
    (hsegGas_feas : ∀ j : Fin M, t' j.castSucc < t' j.succ →
      ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), m.IsFeasibleGas
        (if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc))
        (segGas j)) :
    ∃ p : MultiSpeciesPureProfile m, MultiSpeciesIsSegmentedProfile p ∧ p.horizon = T ∧
      (∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), p.z s =
        if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc)) ∧
      (∀ j : Fin M, ∀ s ∈ Set.Ioo (t' j.castSucc) (t' j.succ), p.g s = segGas j) := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨traj, htraj_hor, htraj_seg⟩ := ms_pwTrajectory m hT ht'_mono ht'0 ht'M hz'0 hz'M
    hz'_range isHold hhold_spec htrans_spec
  let P : Fin M → Set ℝ := fun j => Set.Ioo (t' j.castSucc) (t' j.succ)
  let g0 : ℝ → G := fun s => m.envelopeSelector (clampedPath traj s)
  let g : ℝ → G := pwGas g0 P segGas (List.finRange M)
  have hP_uniq : ∀ (a b : Fin M) {s : ℝ}, s ∈ P a → s ∈ P b → a = b := fun a b {s} ha hb => by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [ha.2, hb.1, ht'_mono (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hb.2, ha.1, ht'_mono (Fin.succ_le_castSucc_iff.mpr hgt)]
  have hg_seg : ∀ j : Fin M, ∀ s ∈ Set.Ioo (t' j.castSucc) (t' j.succ), g s = segGas j :=
    fun j s hs => pwGas_eq_of_mem g0 P segGas (List.finRange M) (List.mem_finRange j) hs
      fun b _ hb => (hP_uniq j b hs hb).symm
  let pPure : PureProfile m.toDecompressionModel :=
    { toDepthTrajectory := traj, g := g,
      hg_meas := pwGas_measurable (m.envelopeSelector_measurable.comp (clampedPath_measurable traj))
        P segGas (List.finRange M) fun _ _ => measurableSet_Ioo,
      hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun s hs => by
        by_cases hex : ∃ j : Fin M, s ∈ P j
        · obtain ⟨j, hj⟩ := hex
          rw [hg_seg j s hj, htraj_seg j s ⟨hj.1.le, hj.2.le⟩]
          exact hsegGas_feas j (hj.1.trans hj.2) s ⟨hj.1.le, hj.2.le⟩
        · push Not at hex
          dsimp only [g]
          rw [pwGas_eq_default g0 P segGas (List.finRange M) fun b _ => hex b]
          dsimp only [g0]; rw [clampedPath_eq_on traj hs]
          exact (m.envelopeSelector_isMinInertGas (traj.hz_range s hs)).1 }
  let p : MultiSpeciesPureProfile m := ⟨pPure⟩
  refine ⟨p, (multiSpeciesIsSegmentedProfile_def p).mpr ⟨M, t', ht'_mono, ht'0,
    ht'M.trans htraj_hor.symm, fun j => ⟨?_, segGas j, hg_seg j⟩⟩, htraj_hor, htraj_seg, hg_seg⟩
  by_cases hj : isHold j
  · left; intro s hs; rw [show p.z s = traj.z s from rfl, show p.z (t' j.castSucc) =
      traj.z (t' j.castSucc) from rfl, htraj_seg j s hs,
      htraj_seg j _ ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩, ite_eq_left hj, ite_eq_left hj]
  · right; intro s hs; rw [show p.z s = traj.z s from rfl, show p.z (t' j.castSucc) =
      traj.z (t' j.castSucc) from rfl, htraj_seg j s hs,
      htraj_seg j _ ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩, ite_eq_right hj, ite_eq_right hj]
    ring

private lemma ms_interval_overlap_l1_bound {T a b a' b' d B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hda : |a' - a| ≤ d) (hdb : |b' - b| ≤ d) {diff : ℝ → ℝ}
    (hint : IntervalIntegrable diff volume 0 T) (hbdd : ∀ s ∈ Set.Icc a b, diff s ≤ B)
    (hov : ∀ s ∈ Set.Ioo a b ∩ Set.Ioo a' b', diff s ≤ C) :
    ∫ s in a..b, diff s ≤ 2 * B * d + (b - a) * C := by
  let u := min b (max a a'); let v := max u (min b b')
  have hau : a ≤ u := le_min hab (le_max_left _ _); have huv : u ≤ v := le_max_left _ _
  have hvb : v ≤ b := max_le (min_le_left _ _) (min_le_left _ _)
  have hint_sub : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable diff volume x y :=
    fun hax hxy hyb => hint.mono_set (Set.uIcc_of_le (ha.trans (hab.trans hb)) ▸
      Set.uIcc_of_le hxy ▸ Set.Icc_subset_Icc (ha.trans hax) (hyb.trans hb))
  have h_int_bdd : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → ∫ s in x..y, diff s ≤ (y - x) * B :=
    fun hax hxy hyb => (intervalIntegral.integral_mono_on hxy (hint_sub hax hxy hyb)
      intervalIntegrable_const fun s hs => hbdd s ⟨hax.trans hs.1, hs.2.trans hyb⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have h1 : ∫ s in a..u, diff s ≤ B * d := by
    have hlen : u - a ≤ d := (sub_le_sub_right (min_le_right b _) a).trans
      (sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right hd)
        (by linarith [(abs_le.mp hda).2])))
    exact (h_int_bdd le_rfl hau (huv.trans hvb)).trans
      ((mul_le_mul_of_nonneg_right hlen hB).trans_eq (mul_comm _ _))
  have h3 : ∫ s in v..b, diff s ≤ B * d := by
    have hlen : b - v ≤ d := (sub_le_sub_left (le_max_right u _) b).trans
      (by linarith [(abs_le.mp hdb).1, min_le_right b b', min_le_left b b',
        le_min (sub_le_self b hd) (by linarith [(abs_le.mp hdb).1] : b - d ≤ b')])
    exact (h_int_bdd (hau.trans huv) hvb le_rfl).trans
      ((mul_le_mul_of_nonneg_right hlen hB).trans_eq (mul_comm _ _))
  have h2 : ∫ s in u..v, diff s ≤ (b - a) * C := by
    rcases eq_or_lt_of_le huv with huv_eq | huv_lt
    · rw [huv_eq, intervalIntegral.integral_same]; exact mul_nonneg (sub_nonneg.mpr hab) hC
    · have hu_lt : u < min b b' := (lt_max_iff.mp huv_lt).resolve_left (lt_irrefl u)
      have hv_eq : v = min b b' := max_eq_right_of_lt hu_lt
      have hu_eq : u = max a a' := min_eq_right_of_lt (by
        have hlt_b : u < b := hu_lt.trans_le (min_le_left _ _)
        by_contra hle; exact absurd (min_eq_left (not_lt.mp hle) ▸ hlt_b) (lt_irrefl b))
      have hae : diff ≤ᵐ[volume.restrict (Set.Icc u v)] fun _ => C := by
        change ∀ᵐ s ∂volume.restrict (Set.Icc u v), diff s ≤ C
        have hno_u : ∀ᵐ s : ℝ, s ≠ u := by simp [ae_iff, measure_singleton]
        have hno_v : ∀ᵐ s : ℝ, s ≠ v := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hno_u, hno_v] with s hsu hsv hs
        have hsu' : u < s := lt_of_le_of_ne hs.1 hsu.symm
        have hsv' : s < v := lt_of_le_of_ne hs.2 hsv
        exact hov s ⟨⟨hau.trans_lt hsu', hsv'.trans_le hvb⟩,
          ⟨(le_max_right a a').trans_lt (hu_eq ▸ hsu'), hsv'.trans_le (hv_eq ▸ min_le_right _ _)⟩⟩
      refine (intervalIntegral.integral_mono_ae_restrict huv_lt.le (hint_sub hau huv hvb)
        intervalIntegrable_const hae).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hC
  have hadd : ∫ s in a..b, diff s =
      (∫ s in a..u, diff s) + (∫ s in u..v, diff s) + ∫ s in v..b, diff s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (hau.trans huv) hvb) (hint_sub (hau.trans huv) hvb le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hau (huv.trans hvb)) (hint_sub hau huv hvb)]
  linarith

private lemma ms_mem_endpoints_or_Ioo {G : Type*} [Fintype G] (m : DecompressionModel G) {z : ℝ}
    (hz : z ∈ Set.Icc 0 m.zMax) :
    (∃ j : Fin (m.feasibilityPartition.numCells + 1), z = m.feasibilityPartition.endpoints j) ∨
      ∃ k : Fin m.feasibilityPartition.numCells,
        z ∈ Set.Ioo (m.feasibilityPartition.endpoints k.castSucc)
          (m.feasibilityPartition.endpoints k.succ) := by
  classical
  let P := m.feasibilityPartition
  let S := Finset.univ.filter fun j : Fin (P.numCells + 1) => P.endpoints j ≤ z
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, P.hzero.symm ▸ hz.1⟩⟩
  let j := S.max' hS; have hj_le : P.endpoints j ≤ z := (Finset.mem_filter.mp (S.max'_mem hS)).2
  rcases eq_or_lt_of_le hj_le with hjeq | hjlt; · exact Or.inl ⟨j, hjeq.symm⟩
  · have hj_lt : j.1 < P.numCells := by
      by_contra hge
      have hjlast : j = Fin.last P.numCells := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      linarith [P.hzMax ▸ hjlast ▸ hjlt, hz.2]
    refine Or.inr ⟨⟨j.1, hj_lt⟩, hjlt, ?_⟩; by_contra hle
    have hmax := Finset.le_max' S ⟨j.1 + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    rw [Fin.le_def] at hmax; change j.1 + 1 ≤ j.1 at hmax; omega

private lemma ms_Ioo_cell_unique {G : Type*} [Fintype G] {m : DecompressionModel G} {z : ℝ}
    {k₁ k₂ : Fin m.feasibilityPartition.numCells}
    (h1 : z ∈ Set.Ioo (m.feasibilityPartition.endpoints k₁.castSucc)
      (m.feasibilityPartition.endpoints k₁.succ))
    (h2 : z ∈ Set.Ioo (m.feasibilityPartition.endpoints k₂.castSucc)
      (m.feasibilityPartition.endpoints k₂.succ)) : k₁ = k₂ := by
  let P := m.feasibilityPartition; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := P.hmono.monotone (Fin.le_def.mpr hlt : k₁.succ ≤ k₂.castSucc); linarith [h1.2, h2.1]
  · have := P.hmono.monotone (Fin.le_def.mpr hgt : k₂.succ ≤ k₁.castSucc); linarith [h1.1, h2.2]

/-! ## Running Penalty Bound and Max-Rate Transit Risk Bounds (`lem:transit`) -/

section TransitBounds

/-- Uniform upper bound `r̄` on the running oversaturation penalty over
`[0, Z_max] × reachableBoxMS m` (`lem:transit`). -/
noncomputable def rBarMS {G : Type*} (m : MultiSpeciesModel G) : ℝ :=
  sSup ((fun zp : ℝ × EuclideanSpace ℝ (Fin m.n) =>
    m.toDecompressionModel.runningPenalty zp.1 zp.2) ''
    (Set.Icc (0 : ℝ) m.zMax ×ˢ m.reachableBoxMS))

/-- Defining equality for `rBarMS`. -/
theorem rBarMS_def {G : Type*} (m : MultiSpeciesModel G) :
    rBarMS m = sSup ((fun zp : ℝ × EuclideanSpace ℝ (Fin m.n) =>
      m.toDecompressionModel.runningPenalty zp.1 zp.2) ''
      (Set.Icc (0 : ℝ) m.zMax ×ˢ m.reachableBoxMS)) := by rfl

/-- Nonnegativity and uniform upper bound `r̄` on `runningPenalty` over
`[0, Z_max] × reachableBoxMS m` (`lem:transit`). -/
theorem multiSpecies_runningPenalty_le_rBarMS {G : Type*} (m : MultiSpeciesModel G) :
    0 ≤ rBarMS m ∧
    ∀ z ∈ Set.Icc (0 : ℝ) m.zMax, ∀ P ∈ m.reachableBoxMS,
      m.runningPenalty z P ≤ rBarMS m := by
  have h0P : (0 : EuclideanSpace ℝ (Fin m.n)) ∈ m.reachableBoxMS :=
    m.mem_reachableBoxMS_iff.mpr fun _ => ⟨le_rfl, m.pBarMS_nonneg⟩
  have hsup := exists_runningPenalty_sup_compact m.toDecompressionModel
    (K := Set.Icc (0 : ℝ) m.zMax ×ˢ m.reachableBoxMS)
    ⟨(0, 0), ⟨le_rfl, m.hzMax⟩, h0P⟩ (isCompact_Icc.prod m.isCompact_reachableBoxMS)
    fun _ hp => ⟨hp.1.1, Set.mem_univ _⟩
  exact ⟨hsup.1, fun z hz P hP => hsup.2 (z, P) ⟨hz, hP⟩⟩

private lemma ms_traj_transit_bounds {G : Type*} (m : MultiSpeciesModel G)
    (traj : DepthTrajectory m.toDecompressionModel 0) (P : ℝ → EuclideanSpace ℝ (Fin m.n))
    (hP_box : ∀ t ∈ Set.Icc 0 traj.horizon, P t ∈ m.reachableBoxMS)
    (hint : IntervalIntegrable (fun t => m.runningPenalty (traj.z t) (P t)) volume 0 traj.horizon) :
    (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 traj.horizon → t₂ ∈ Set.Icc 0 traj.horizon → t₁ ≤ t₂ →
      (∀ᵐ t ∂volume.restrict (Set.Icc t₁ t₂), deriv traj.z t = -m.zDotMax) →
      t₂ - t₁ = (traj.z t₁ - traj.z t₂) / m.zDotMax ∧
      ∫ t in t₁..t₂, m.runningPenalty (traj.z t) (P t) ≤
        rBarMS m * (traj.z t₁ - traj.z t₂) / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → (t₂ - t₁) + lam * ∫ t in t₁..t₂,
        m.runningPenalty (traj.z t) (P t) ≤
        (1 + lam * rBarMS m) * (traj.z t₁ - traj.z t₂) / m.zDotMax) ∧
    (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc 0 traj.horizon →
      (∀ᵐ t ∂volume.restrict E, deriv traj.z t = -m.zDotMax) →
      (volume E).toReal ≤ m.zMax / m.zDotMax ∧
      ∫ t in E, m.runningPenalty (traj.z t) (P t) ≤ rBarMS m * m.zMax / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → (volume E).toReal + lam * ∫ t in E,
        m.runningPenalty (traj.z t) (P t) ≤ (1 + lam * rBarMS m) * m.zMax / m.zDotMax) ∧
    (∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ j, a j ∈ Set.Icc 0 traj.horizon) → (∀ j, b j ∈ Set.Icc 0 traj.horizon) →
      (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
      (∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc (a j) (b j)), deriv traj.z t = -m.zDotMax) →
      ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax ∧
      ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (traj.z t) (P t) ≤
        rBarMS m * m.zMax / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → ∑ j : Fin k, ((b j - a j) + lam * ∫ t in a j..b j,
        m.runningPenalty (traj.z t) (P t)) ≤ (1 + lam * rBarMS m) * m.zMax / m.zDotMax) := by
  have hrBar := multiSpecies_runningPenalty_le_rBarMS m
  have hsub : ∀ {u v : ℝ}, u ∈ Set.Icc 0 traj.horizon → v ∈ Set.Icc 0 traj.horizon → u ≤ v →
      IntervalIntegrable (fun t => m.runningPenalty (traj.z t) (P t)) volume u v :=
    fun {u v} hu hv huv => hint.mono_set
      (Set.uIcc_of_le traj.hhorizon ▸ Set.uIcc_of_le huv ▸ Set.Icc_subset_Icc hu.1 hv.2)
  have htot := transitRunningRisk_total_bound m.toDecompressionModel traj P hrBar.1
  refine ⟨fun {t₁ t₂} ht₁ ht₂ h12 hmax => ?_, fun E hEm hEsub hEdrv => ?_,
    fun k a b ha hb hab hord hmax => ?_⟩
  · exact transitRunningRisk_edge_bound m.toDecompressionModel traj P ht₁ ht₂ h12 hmax
      (hsub ht₁ ht₂ h12) fun t ht =>
        have htm : t ∈ Set.Icc 0 traj.horizon := ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
        hrBar.2 (traj.z t) (traj.hz_range t htm) (P t) (hP_box t htm)
  · have hint_on : IntegrableOn (fun t => m.runningPenalty (traj.z t) (P t))
        (Set.Icc 0 traj.horizon) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le traj.hhorizon).mp hint
    exact htot.1 E hEm hEsub hEdrv (hint_on.mono_set hEsub) fun t ht =>
      hrBar.2 (traj.z t) (traj.hz_range t (hEsub ht)) (P t) (hP_box t (hEsub ht))
  · exact htot.2 k a b ha hb hab hord hmax (fun j => hsub (ha j) (hb j) (hab j)) fun j t ht =>
      have htm : t ∈ Set.Icc 0 traj.horizon := ⟨(ha j).1.trans ht.1, ht.2.trans (hb j).2⟩
      hrBar.2 (traj.z t) (traj.hz_range t htm) (P t) (hP_box t htm)

/-- Single-edge and total max-rate ascent transit bounds for multi-species pure profiles
(`prop:multi-structure`, `lem:transit`). -/
theorem multiSpecies_transit_risk_bound_pure {G : Type*} {m : MultiSpeciesModel G}
    [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G] (p : MultiSpeciesPureProfile m) :
    (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 p.horizon → t₂ ∈ Set.Icc 0 p.horizon → t₁ ≤ t₂ →
      (∀ᵐ t ∂volume.restrict (Set.Icc t₁ t₂), deriv p.z t = -m.zDotMax) →
      t₂ - t₁ = (p.z t₁ - p.z t₂) / m.zDotMax ∧
      ∫ t in t₁..t₂, m.runningPenalty (p.z t) (p.tissueState t) ≤
        rBarMS m * (p.z t₁ - p.z t₂) / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → (t₂ - t₁) + lam * ∫ t in t₁..t₂,
        m.runningPenalty (p.z t) (p.tissueState t) ≤
        (1 + lam * rBarMS m) * (p.z t₁ - p.z t₂) / m.zDotMax) ∧
    (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc 0 p.horizon →
      (∀ᵐ t ∂volume.restrict E, deriv p.z t = -m.zDotMax) →
      (volume E).toReal ≤ m.zMax / m.zDotMax ∧
      ∫ t in E, m.runningPenalty (p.z t) (p.tissueState t) ≤ rBarMS m * m.zMax / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → (volume E).toReal + lam * ∫ t in E,
        m.runningPenalty (p.z t) (p.tissueState t) ≤ (1 + lam * rBarMS m) * m.zMax / m.zDotMax) ∧
    (∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ j, a j ∈ Set.Icc 0 p.horizon) → (∀ j, b j ∈ Set.Icc 0 p.horizon) →
      (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
      (∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc (a j) (b j)), deriv p.z t = -m.zDotMax) →
      ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax ∧
      ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (p.z t) (p.tissueState t) ≤
        rBarMS m * m.zMax / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → ∑ j : Fin k, ((b j - a j) + lam * ∫ t in a j..b j,
        m.runningPenalty (p.z t) (p.tissueState t)) ≤ (1 + lam * rBarMS m) * m.zMax / m.zDotMax) :=
  ms_traj_transit_bounds m p.toDepthTrajectory p.tissueState
    (fun _ ht => p.tissueState_mem_reachableBoxMS ht) p.runningPenalty_intervalIntegrable

/-- Single-edge and total max-rate ascent transit bounds for multi-species relaxed profiles
(`prop:multi-structure`, `lem:transit`). -/
theorem multiSpecies_transit_risk_bound_relaxed {G : Type*} {m : MultiSpeciesModel G}
    [Fintype G] (p : MultiSpeciesRelaxedProfile m) :
    (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 p.horizon → t₂ ∈ Set.Icc 0 p.horizon → t₁ ≤ t₂ →
      (∀ᵐ t ∂volume.restrict (Set.Icc t₁ t₂), deriv p.z t = -m.zDotMax) →
      t₂ - t₁ = (p.z t₁ - p.z t₂) / m.zDotMax ∧
      ∫ t in t₁..t₂, m.runningPenalty (p.z t) (p.tissueState t) ≤
        rBarMS m * (p.z t₁ - p.z t₂) / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → (t₂ - t₁) + lam * ∫ t in t₁..t₂,
        m.runningPenalty (p.z t) (p.tissueState t) ≤
        (1 + lam * rBarMS m) * (p.z t₁ - p.z t₂) / m.zDotMax) ∧
    (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc 0 p.horizon →
      (∀ᵐ t ∂volume.restrict E, deriv p.z t = -m.zDotMax) →
      (volume E).toReal ≤ m.zMax / m.zDotMax ∧
      ∫ t in E, m.runningPenalty (p.z t) (p.tissueState t) ≤ rBarMS m * m.zMax / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → (volume E).toReal + lam * ∫ t in E,
        m.runningPenalty (p.z t) (p.tissueState t) ≤ (1 + lam * rBarMS m) * m.zMax / m.zDotMax) ∧
    (∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ j, a j ∈ Set.Icc 0 p.horizon) → (∀ j, b j ∈ Set.Icc 0 p.horizon) →
      (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
      (∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc (a j) (b j)), deriv p.z t = -m.zDotMax) →
      ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax ∧
      ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (p.z t) (p.tissueState t) ≤
        rBarMS m * m.zMax / m.zDotMax ∧
      ∀ {lam : ℝ}, 0 ≤ lam → ∑ j : Fin k, ((b j - a j) + lam * ∫ t in a j..b j,
        m.runningPenalty (p.z t) (p.tissueState t)) ≤ (1 + lam * rBarMS m) * m.zMax / m.zDotMax) :=
  ms_traj_transit_bounds m p.toDepthTrajectory p.tissueState
    (fun _ ht => p.tissueState_mem_reachableBoxMS ht) p.runningPenalty_intervalIntegrable

/-- Combined max-rate ascent transit risk and scalarized cost bounds for multi-species pure and
relaxed profiles (`prop:multi-structure`, `lem:transit`). -/
theorem multiSpecies_transit_risk_bound {G : Type*} {m : MultiSpeciesModel G}
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : MultiSpeciesPureProfile m) (q : MultiSpeciesRelaxedProfile m) :
    ((∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 p.horizon → t₂ ∈ Set.Icc 0 p.horizon → t₁ ≤ t₂ →
        (∀ᵐ t ∂volume.restrict (Set.Icc t₁ t₂), deriv p.z t = -m.zDotMax) →
        t₂ - t₁ = (p.z t₁ - p.z t₂) / m.zDotMax ∧
        ∫ t in t₁..t₂, m.runningPenalty (p.z t) (p.tissueState t) ≤
          rBarMS m * (p.z t₁ - p.z t₂) / m.zDotMax ∧
        ∀ {lam : ℝ}, 0 ≤ lam → (t₂ - t₁) + lam * ∫ t in t₁..t₂,
          m.runningPenalty (p.z t) (p.tissueState t) ≤
          (1 + lam * rBarMS m) * (p.z t₁ - p.z t₂) / m.zDotMax) ∧
      (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc 0 p.horizon →
        (∀ᵐ t ∂volume.restrict E, deriv p.z t = -m.zDotMax) →
        (volume E).toReal ≤ m.zMax / m.zDotMax ∧
        ∫ t in E, m.runningPenalty (p.z t) (p.tissueState t) ≤ rBarMS m * m.zMax / m.zDotMax ∧
        ∀ {lam : ℝ}, 0 ≤ lam → (volume E).toReal + lam * ∫ t in E,
          m.runningPenalty (p.z t) (p.tissueState t) ≤
          (1 + lam * rBarMS m) * m.zMax / m.zDotMax) ∧
      (∀ (k : ℕ) (a b : Fin k → ℝ),
        (∀ j, a j ∈ Set.Icc 0 p.horizon) → (∀ j, b j ∈ Set.Icc 0 p.horizon) →
        (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
        (∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc (a j) (b j)), deriv p.z t = -m.zDotMax) →
        ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax ∧
        ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (p.z t) (p.tissueState t) ≤
          rBarMS m * m.zMax / m.zDotMax ∧
        ∀ {lam : ℝ}, 0 ≤ lam → ∑ j : Fin k, ((b j - a j) + lam * ∫ t in a j..b j,
          m.runningPenalty (p.z t) (p.tissueState t)) ≤
          (1 + lam * rBarMS m) * m.zMax / m.zDotMax)) ∧
    ((∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 q.horizon → t₂ ∈ Set.Icc 0 q.horizon → t₁ ≤ t₂ →
        (∀ᵐ t ∂volume.restrict (Set.Icc t₁ t₂), deriv q.z t = -m.zDotMax) →
        t₂ - t₁ = (q.z t₁ - q.z t₂) / m.zDotMax ∧
        ∫ t in t₁..t₂, m.runningPenalty (q.z t) (q.tissueState t) ≤
          rBarMS m * (q.z t₁ - q.z t₂) / m.zDotMax ∧
        ∀ {lam : ℝ}, 0 ≤ lam → (t₂ - t₁) + lam * ∫ t in t₁..t₂,
          m.runningPenalty (q.z t) (q.tissueState t) ≤
          (1 + lam * rBarMS m) * (q.z t₁ - q.z t₂) / m.zDotMax) ∧
      (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc 0 q.horizon →
        (∀ᵐ t ∂volume.restrict E, deriv q.z t = -m.zDotMax) →
        (volume E).toReal ≤ m.zMax / m.zDotMax ∧
        ∫ t in E, m.runningPenalty (q.z t) (q.tissueState t) ≤ rBarMS m * m.zMax / m.zDotMax ∧
        ∀ {lam : ℝ}, 0 ≤ lam → (volume E).toReal + lam * ∫ t in E,
          m.runningPenalty (q.z t) (q.tissueState t) ≤
          (1 + lam * rBarMS m) * m.zMax / m.zDotMax) ∧
      (∀ (k : ℕ) (a b : Fin k → ℝ),
        (∀ j, a j ∈ Set.Icc 0 q.horizon) → (∀ j, b j ∈ Set.Icc 0 q.horizon) →
        (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
        (∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc (a j) (b j)), deriv q.z t = -m.zDotMax) →
        ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax ∧
        ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (q.z t) (q.tissueState t) ≤
          rBarMS m * m.zMax / m.zDotMax ∧
        ∀ {lam : ℝ}, 0 ≤ lam → ∑ j : Fin k, ((b j - a j) + lam * ∫ t in a j..b j,
          m.runningPenalty (q.z t) (q.tissueState t)) ≤
          (1 + lam * rBarMS m) * m.zMax / m.zDotMax)) :=
  ⟨multiSpecies_transit_risk_bound_pure p, multiSpecies_transit_risk_bound_relaxed q⟩

end TransitBounds

/-! ## Weak-* Compactness and Relaxed Existence (`lem:existence`) -/

section RelaxedExistence

private lemma compact_simplex (N : ℕ) :
    IsCompact {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := by
  have hcl : IsClosed ((⋂ j : Fin N, {w : Fin N → ℝ | 0 ≤ w j}) ∩
      {w : Fin N → ℝ | ∑ j, w j = 1}) :=
    (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)
        continuous_const)
  rw [show (⋂ j : Fin N, {w : Fin N → ℝ | 0 ≤ w j}) ∩ {w : Fin N → ℝ | ∑ j, w j = 1} =
    {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} from by ext; simp] at hcl
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl fun w hw j _ =>
    ⟨hw.1 j, (Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)).trans_eq hw.2⟩

private lemma convex_simplex (N : ℕ) :
    Convex ℝ {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := fun _ hx _ hy _ _ ha hb hab =>
  ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, mul_one]; exact hab⟩

private lemma simplex_mul_cont_intervalIntegrable {T_bar t C : ℝ} (ht : t ∈ Set.Icc 0 T_bar)
    {w : ℝ → ℝ} (hw_m : Measurable w)
    (hw_b : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar), 0 ≤ w s ∧ w s ≤ 1)
    {ψ : ℝ → ℝ} (hψ_c : ContinuousOn ψ (Set.Icc 0 T_bar))
    (hψ_b : ∀ s ∈ Set.Icc 0 T_bar, |ψ s| ≤ C) :
    IntervalIntegrable (fun s => w s * ψ s) volume 0 t := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right ht.2
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le ht.1 ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C))
    (hw_m.aestronglyMeasurable.mul
      (((hψ_c.mono hsub).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans hsub) hw_b,
    ae_restrict_mem measurableSet_Ioc] with s hsm hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsm.1]
  exact (mul_le_mul hsm.2 (hψ_b s (hsub (Set.Ioc_subset_Icc_self hs))) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

private lemma alpha_support_closed_ae {G : Type*} [Fintype G] {m : MultiSpeciesModel G}
    {T_bar : ℝ} {p : ℕ → MultiSpeciesRelaxedProfile m}
    (zStar : DepthTrajectory m.toDecompressionModel 0) (hzStar_le : zStar.horizon ≤ T_bar)
    (hT_tend : Tendsto (fun r => (p r).horizon) atTop (𝓝 zStar.horizon))
    (hz_unif : TendstoUniformlyOn (fun r => clampedPath (p r).toDepthTrajectory)
      zStar.z atTop (Set.Icc 0 T_bar))
    {alphaExt : ℕ → ℝ → G → ℝ} {alphaStar : ℝ → G → ℝ}
    (halpha_eq : ∀ r, ∀ t ≤ (p r).horizon, ∀ g, alphaExt r t g = (p r).alpha t g)
    (halpha_meas : ∀ g, Measurable (fun t => alphaStar t g))
    (halpha_s_mem : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      (∀ g, 0 ≤ alphaStar t g) ∧ ∑ g, alphaStar t g = 1)
    (hsub : ∀ g (c d : ℝ), c ∈ Set.Icc 0 T_bar → d ∈ Set.Icc 0 T_bar → c ≤ d →
      Tendsto (fun r => ∫ t in c..d, alphaExt r t g) atTop (𝓝 (∫ t in c..d, alphaStar t g))) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 zStar.horizon),
      ∀ g, ¬m.IsFeasibleGas (zStar.z t) g → alphaStar t g = 0 := by
  have hsub_TStar : Set.Icc 0 zStar.horizon ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right hzStar_le
  refine ae_all_iff.mpr fun g => ?_
  let F : ℝ → ℝ := fun z => max (m.pMin - m.ppO2 g z)
    (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
  have hF_spec := feasGap_spec m.toDecompressionModel g
  have hF_cont : Continuous F := hF_spec.1
  have hF_iff : ∀ z, m.IsFeasibleGas z g ↔ F z ≤ 0 := hF_spec.2
  let Og : Set ℝ := {t ∈ Set.Ioo 0 zStar.horizon | ¬m.IsFeasibleGas (zStar.z t) g}
  have hOg_open : IsOpen Og := by
    have h1 := (hF_cont.comp_continuousOn
      (zStar.z_continuousOn.mono Set.Ioo_subset_Icc_self)).isOpen_inter_preimage
      isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
    convert h1 using 1; ext t
    simp only [Og, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hF_iff, not_le,
      Set.mem_Ioi, Function.comp_apply]
  have hrat_zero : ∀ q : ℚ × ℚ, (q.1 : ℝ) < q.2 → Set.Icc (q.1 : ℝ) q.2 ⊆ Og →
      ∀ᵐ t ∂volume.restrict (Set.Icc (q.1 : ℝ) q.2), alphaStar t g = 0 := fun q hq12 hqsub => by
    obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(q.1 : ℝ), le_rfl, hq12.le⟩
      (hF_cont.comp_continuousOn (zStar.z_continuousOn.mono
        (hqsub.trans fun _ h => Set.Ioo_subset_Icc_self h.1)))
    have hδ : 0 < F (zStar.z s₀) := not_le.mp ((hF_iff _).not.mp (hqsub hs₀).2)
    obtain ⟨ε, hε_pos, hε_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn :
        UniformContinuousOn F (Set.Icc 0 m.zMax)) (F (zStar.z s₀) / 2) (half_pos hδ)
    obtain ⟨R₁, hR₁⟩ :=
      Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hz_unif ε hε_pos)
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.1 hT_tend).1 (q.2 : ℝ) (hqsub ⟨hq12.le, le_rfl⟩).1.2)
    have hq1_pos : (0 : ℝ) ≤ q.1 := (hqsub ⟨le_rfl, hq12.le⟩).1.1.le
    have hsub_bar : Set.Icc (q.1 : ℝ) q.2 ⊆ Set.Icc 0 T_bar :=
      (hqsub.trans fun _ h => Set.Ioo_subset_Icc_self h.1).trans hsub_TStar
    have hev_zero : ∀ᶠ r in atTop, ∫ t in (q.1 : ℝ)..q.2, alphaExt r t g = 0 := by
      refine Filter.eventually_atTop.mpr ⟨max R₁ R₂, fun r hr => ?_⟩
      have hsub_q : Set.Icc (q.1 : ℝ) q.2 ⊆ Set.Icc 0 (p r).horizon := fun s hs =>
        ⟨hq1_pos.trans hs.1, hs.2.trans (hR₂ r ((le_max_right R₁ R₂).trans hr)).le⟩
      have hae_q : ∀ᵐ t ∂volume.restrict (Set.Icc (q.1 : ℝ) q.2), alphaExt r t g = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_q (p r).halpha_supp,
          ae_restrict_mem measurableSet_Icc] with s hsupp hs
        have hsm := hsub_q hs; rw [halpha_eq r s hsm.2 g]; refine hsupp g ?_; rw [hF_iff, not_le]
        have hd := hR₁ r ((le_max_left R₁ R₂).trans hr) s
          (hsub_TStar (Set.Ioo_subset_Icc_self (hqsub hs).1))
        rw [clampedPath_eq_on _ hsm] at hd
        have hFd := hε_spec (zStar.z s) (zStar.hz_range s (Set.Ioo_subset_Icc_self (hqsub hs).1))
          ((p r).z s) ((p r).hz_range s hsm) hd
        have hle : F (zStar.z s₀) ≤ F (zStar.z s) := hs₀_min hs
        rw [Real.dist_eq, abs_lt] at hFd; linarith
      rw [intervalIntegral.integral_of_le hq12.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Icc).mp hae_q)
    have hlim0 : ∫ t in (q.1 : ℝ)..q.2, alphaStar t g = 0 := tendsto_nhds_unique
      (hsub g q.1 q.2 (hsub_bar ⟨le_rfl, hq12.le⟩) (hsub_bar ⟨hq12.le, le_rfl⟩) hq12.le)
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm))
    rw [intervalIntegral.integral_of_le hq12.le, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hlim0
    have hmem_q := ae_restrict_of_ae_restrict_of_subset hsub_bar halpha_s_mem
    have hint_q : IntegrableOn (fun t => alphaStar t g) (Set.Icc (q.1 : ℝ) q.2) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1)).mono'
        (halpha_meas g).aestronglyMeasurable
        (hmem_q.mono fun _ ht => by
          rw [Real.norm_of_nonneg (ht.1 g)]
          exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ g)).trans_eq ht.2)
    exact (integral_eq_zero_iff_of_nonneg_ae (hmem_q.mono fun _ ht => ht.1 g) hint_q).mp hlim0
  let Q : Set (ℚ × ℚ) := {q | (q.1 : ℝ) < q.2 ∧ Set.Icc (q.1 : ℝ) q.2 ⊆ Og}
  have hN_null : volume {t ∈ Og | alphaStar t g ≠ 0} = 0 := by
    refine measure_mono_null (fun t ht => ?_)
      ((measure_biUnion_null_iff (s := fun q : ℚ × ℚ =>
        {t ∈ Set.Icc (q.1 : ℝ) q.2 | alphaStar t g ≠ 0}) (Set.to_countable Q)).2 fun q hq => ?_)
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hOg_open t ht.1
      obtain ⟨q₁, _, hq1b⟩ := exists_rat_btwn (sub_lt_self t (half_pos hδ_pos))
      obtain ⟨q₂, hq2a, _⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hδ_pos))
      refine Set.mem_iUnion₂.mpr ⟨(q₁, q₂), ⟨hq1b.trans hq2a, fun s hs => hδ_sub ?_⟩,
        ⟨hq1b.le, hq2a.le⟩, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · have h1 := ae_iff.mp (hrat_zero q hq.1 hq.2)
      rw [Measure.restrict_apply' measurableSet_Icc] at h1
      convert h1 using 2; ext t; simp [and_comm]
  rw [ae_restrict_iff' measurableSet_Icc]
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hT : ∀ᵐ t : ℝ, t ≠ zStar.horizon := by simp [ae_iff, measure_singleton]
  filter_upwards [h0, hT, compl_mem_ae_iff.mpr hN_null] with t ht0 htT htN hm hnf
  by_contra hne; exact htN ⟨⟨⟨lt_of_le_of_ne hm.1 ht0.symm, lt_of_le_of_ne hm.2 htT⟩, hnf⟩, hne⟩

/-- Sequential compactness of horizon-bounded multi-species relaxed profiles
(`prop:multi-structure`, `lem:existence`). -/
theorem ms_exists_subseq_limit_relaxedProfile {G : Type*} [Fintype G] {m : MultiSpeciesModel G}
    (hzS : 0 < m.zStart) (p : ℕ → MultiSpeciesRelaxedProfile m) {T_bar : ℝ}
    (hp_le : ∀ k, (p k).horizon ≤ T_bar) :
    ∃ (φ : ℕ → ℕ) (pStar : MultiSpeciesRelaxedProfile m),
      StrictMono φ ∧ Tendsto (fun r => (p (φ r)).horizon) atTop (𝓝 pStar.horizon) ∧
      Tendsto (fun r => (p (φ r)).totalRisk) atTop (𝓝 pStar.totalRisk) := by
  classical
  obtain ⟨ψ, zStar, hψ_mono, hzStar_le, hz_cont_bar, hz_range_bar, hT_tend, hz_unif⟩ :=
    ms_exists_subseq_depthTrajectory_limit hzS (fun k => (p k).toDepthTrajectory) hp_le
  have hTbar_pos : 0 < T_bar := (div_pos hzS m.hzDotMax).trans_le
    (((p 0).toDepthTrajectory.horizon_ge_transit m.hzDotMax.le).trans (hp_le 0))
  obtain ⟨gSurf, _⟩ := m.exists_feasibleGas ⟨le_rfl, m.hzMax⟩
  let N := Fintype.card G; let e : G ≃ Fin N := Fintype.equivFin G
  let alphaExt : ℕ → ℝ → G → ℝ := fun r t g =>
    if t ≤ (p (ψ r)).horizon then (p (ψ r)).alpha t g else if g = gSurf then 1 else 0
  let u : ℕ → ℝ → (Fin N → ℝ) := fun r t j => alphaExt r t (e.symm j)
  have hu_meas : ∀ r, AEStronglyMeasurable (u r) (volume.restrict (Set.Icc 0 T_bar)) := fun r =>
    (measurable_pi_iff.mpr fun j => Measurable.ite measurableSet_Iic
      ((p (ψ r)).halpha_meas (e.symm j)) measurable_const).aestronglyMeasurable
  have hu_mem : ∀ r, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      u r t ∈ {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := fun r => by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (p (ψ r)).halpha_nonneg,
      (ae_restrict_iff' measurableSet_Icc).mp (p (ψ r)).halpha_sum] with t hnn hs ht
    by_cases hle : t ≤ (p (ψ r)).horizon
    · refine ⟨fun j => by simp only [u, alphaExt, hle, ↓reduceIte]; exact hnn ⟨ht.1, hle⟩ _, ?_⟩
      simp only [u, alphaExt, hle, ↓reduceIte]
      exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (hs ⟨ht.1, hle⟩)
    · refine ⟨fun j => by simp only [u, alphaExt, hle, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
      simp only [u, alphaExt, hle, ↓reduceIte]
      exact (Fintype.sum_equiv e.symm _ (fun g => if g = gSurf then (1 : ℝ) else 0)
        fun _ => rfl).trans (by simp)
  obtain ⟨η, u_lim, hη_mono, hu_lim_meas, hu_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hTbar_pos.le (compact_simplex N)
      (convex_simplex N) hu_meas hu_mem
  let uMeas : ℝ → (Fin N → ℝ) := hu_lim_meas.mk u_lim
  have hu_ae : uMeas =ᵐ[volume.restrict (Set.Icc 0 T_bar)] u_lim := hu_lim_meas.ae_eq_mk.symm
  let alphaStar : ℝ → G → ℝ := fun t g => uMeas t (e g)
  have halpha_meas : ∀ g, Measurable (fun t => alphaStar t g) := fun g =>
    (continuous_apply (e g)).measurable.comp hu_lim_meas.stronglyMeasurable_mk.measurable
  have hsub_TStar : Set.Icc 0 zStar.horizon ⊆ Set.Icc 0 T_bar :=
    Set.Icc_subset_Icc_right hzStar_le
  have halpha_s_mem : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      (∀ g, 0 ≤ alphaStar t g) ∧ ∑ g, alphaStar t g = 1 :=
    (hu_ae.and hu_lim_mem).mono fun t ⟨h1, h2⟩ =>
      ⟨fun g => (h1 ▸ h2).1 (e g), (Fintype.sum_equiv e _ _ fun g => by
        dsimp only [alphaStar]; rw [h1]).trans h2.2⟩
  have halpha_r_mem : ∀ r, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      (∀ g, 0 ≤ alphaExt (η r) t g) ∧ ∑ g, alphaExt (η r) t g = 1 := fun r =>
    (hu_mem (η r)).mono fun t ht =>
      ⟨fun g => by simpa only [u, e.symm_apply_apply] using ht.1 (e g),
       (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm.trans ht.2⟩
  have hweak_g : ∀ (g : G) (ψ_t : ℝ → ℝ), IntegrableOn ψ_t (Set.Icc 0 T_bar) →
      Tendsto (fun r => ∫ t in (0 : ℝ)..T_bar, alphaExt (η r) t g * ψ_t t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T_bar, alphaStar t g * ψ_t t)) := fun g ψ_t hψt => by
    have hcr : ∀ r, (∫ t in (0 : ℝ)..T_bar, u (η r) t (e g) * ψ_t t) =
        ∫ t in (0 : ℝ)..T_bar, alphaExt (η r) t g * ψ_t t := fun r => by
      simp only [u, e.symm_apply_apply]
    have hcl : (∫ t in (0 : ℝ)..T_bar, u_lim t (e g) * ψ_t t) =
        ∫ t in (0 : ℝ)..T_bar, alphaStar t g * ψ_t t := by
      rw [intervalIntegral.integral_of_le hTbar_pos.le,
        intervalIntegral.integral_of_le hTbar_pos.le]
      refine integral_congr_ae ?_; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [hu_ae] with t ht; simp only [alphaStar, ht]
    simpa only [hcr, hcl] using hweak (e g) ψ_t hψt
  have hweak_sub : ∀ (g : G) (c d : ℝ), c ∈ Set.Icc 0 T_bar → d ∈ Set.Icc 0 T_bar → c ≤ d →
      ∀ (ψ_t : ℝ → ℝ), IntegrableOn ψ_t (Set.Icc 0 T_bar) →
      Tendsto (fun r => ∫ t in c..d, alphaExt (η r) t g * ψ_t t) atTop
        (𝓝 (∫ t in c..d, alphaStar t g * ψ_t t)) := fun g c d hc hd hcd ψ_t hψt => by
    simpa only [smul_eq_mul] using Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul (R := 1)
      hTbar_pos.le hc hd hcd
      (fun r => (Measurable.ite measurableSet_Iic ((p (ψ (η r))).halpha_meas g)
        measurable_const).aestronglyMeasurable)
      (fun r => (halpha_r_mem r).mono fun t ht => by
        rw [abs_of_nonneg (ht.1 g)]
        exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ g)).trans_eq ht.2)
      (halpha_meas g).aestronglyMeasurable
      (halpha_s_mem.mono fun t ht => by
        rw [abs_of_nonneg (ht.1 g)]
        exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ g)).trans_eq ht.2)
      (hweak_g g) hψt
  let φ := ψ ∘ η
  have hT_tend_φ : Tendsto (fun r => (p (φ r)).horizon) atTop (𝓝 zStar.horizon) :=
    hT_tend.comp hη_mono.tendsto_atTop
  have hz_unif_φ : TendstoUniformlyOn (fun r => clampedPath (p (φ r)).toDepthTrajectory)
      zStar.z atTop (Set.Icc 0 T_bar) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hz_unif ε hε)
    exact Filter.eventually_atTop.mpr
      ⟨N₀, fun r hr t ht => hN₀ (η r) (hr.trans (hη_mono.id_le r)) t ht⟩
  let pStar : MultiSpeciesRelaxedProfile m :=
    { toDepthTrajectory := zStar, alpha := alphaStar, halpha_meas := halpha_meas,
      halpha_nonneg := (ae_restrict_of_ae_restrict_of_subset hsub_TStar halpha_s_mem).mono
        fun _ ht => ht.1,
      halpha_sum := (ae_restrict_of_ae_restrict_of_subset hsub_TStar halpha_s_mem).mono
        fun _ ht => ht.2,
      halpha_supp := alpha_support_closed_ae (p := fun r => p (φ r))
        (alphaExt := fun r => alphaExt (η r)) zStar hzStar_le hT_tend_φ hz_unif_φ
        (fun r t ht g => by
          dsimp only [alphaExt, φ] at ht ⊢
          exact ite_eq_left ht)
        halpha_meas halpha_s_mem (fun g c d hc hd hcd => by
          simpa only [mul_one] using hweak_sub g c d hc hd hcd (fun _ => 1)
            (integrableOn_const (hs := measure_Icc_lt_top.ne))) }
  let qExt : ℕ → InertSpecies → ℝ → ℝ := fun r s u_t =>
    ∑ g : G, alphaExt (η r) u_t g *
      m.inspiredSpecies s g (clampedPath (p (φ r)).toDepthTrajectory u_t)
  let qStar : InertSpecies → ℝ → ℝ := fun s u_t =>
    ∑ g : G, alphaStar u_t g * m.inspiredSpecies s g (pStar.z u_t)
  set Qmax : ℝ := qMax m.toDecompressionModel
  have hqExt_meas : ∀ r s, Measurable (qExt r s) := fun r s =>
    Finset.measurable_sum Finset.univ fun g _ =>
      (Measurable.ite measurableSet_Iic ((p (φ r)).halpha_meas g) measurable_const).mul
        ((continuous_inspiredSpecies m s g).measurable.comp
          (clampedPath_measurable (p (φ r)).toDepthTrajectory))
  have hqExt_bi : ∀ r s, (∀ᵐ u_t ∂volume.restrict (Set.Icc 0 T_bar),
        0 ≤ qExt r s u_t ∧ qExt r s u_t ≤ Qmax) ∧
      IntervalIntegrable (qExt r s) volume 0 T_bar := fun r s => by
    have hbdd : ∀ᵐ u_t ∂volume.restrict (Set.Icc 0 T_bar),
        0 ≤ qExt r s u_t ∧ qExt r s u_t ≤ Qmax := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (halpha_r_mem r)] with u_t hsm hu
      have hsm' := hsm hu; have hz_u := clampedPath_range (p (φ r)).toDepthTrajectory u_t
      refine ⟨Finset.sum_nonneg fun g _ =>
          mul_nonneg (hsm'.1 g) (m.inspiredSpecies_nonneg s g hz_u.1),
        (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
          (m.inspiredSpecies_le s hz_u.1 hz_u.2) (hsm'.1 g)).trans_eq ?_⟩
      dsimp only [Qmax]; rw [← Finset.sum_mul, hsm'.2, one_mul, qMax_def]
    refine ⟨hbdd, intervalIntegrable_iff.mpr <| Set.uIoc_of_le hTbar_pos.le ▸
      MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Qmax))
        ((hqExt_meas r s).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hbdd).mono
          fun _ hu => by rw [Real.norm_of_nonneg hu.1]; exact hu.2)⟩
  have hint_pt : ∀ (i : Fin m.n) (s : InertSpecies) (t : ℝ), t ∈ Set.Icc 0 T_bar →
      Tendsto (fun r => ∫ u_t in (0 : ℝ)..t, Real.exp (m.rateSpecies i s * u_t) * qExt r s u_t)
        atTop (𝓝 (∫ u_t in (0 : ℝ)..t, Real.exp (m.rateSpecies i s * u_t) * qStar s u_t)) :=
    fun i s t ht => by
      set k := m.rateSpecies i s; have hk_pos : 0 < k := m.rateSpecies_pos i s
      have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right ht.2
      let ψg : G → ℝ → ℝ := fun g u_t =>
        Real.exp (k * u_t) * m.inspiredSpecies s g (pStar.z u_t)
      have hcont_g : ∀ g : G, ContinuousOn (ψg g) (Set.Icc 0 T_bar) := fun g =>
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((continuous_inspiredSpecies m s g).continuousOn.comp hz_cont_bar
            fun _ _ => Set.mem_univ _)
      have hψ_b : ∀ g : G, ∀ u_t ∈ Set.Icc 0 T_bar, |ψg g u_t| ≤ Real.exp (k * T_bar) * Qmax :=
        fun g u_t hu => by
          have hz_u := hz_range_bar u_t hu
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (m.inspiredSpecies_nonneg s g hz_u.1)]
          exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hk_pos.le))
            ((m.inspiredSpecies_le s hz_u.1 hz_u.2).trans_eq (qMax_def _).symm)
            (m.inspiredSpecies_nonneg s g hz_u.1) (Real.exp_pos _).le
      let qMid : ℕ → ℝ → ℝ := fun r u_t =>
        ∑ g : G, alphaExt (η r) u_t g * m.inspiredSpecies s g (pStar.z u_t)
      have hqMid_int : ∀ r (g : G),
          IntervalIntegrable (fun u_t => alphaExt (η r) u_t g * ψg g u_t) volume 0 t :=
        fun r g => simplex_mul_cont_intervalIntegrable ht
          (Measurable.ite measurableSet_Iic ((p (φ r)).halpha_meas g) measurable_const)
          ((halpha_r_mem r).mono fun _ hm => ⟨hm.1 g, (Finset.single_le_sum (fun g' _ => hm.1 g')
            (Finset.mem_univ g)).trans_eq hm.2⟩) (hcont_g g) (hψ_b g)
      have hqS_g : ∀ g : G,
          IntervalIntegrable (fun u_t => alphaStar u_t g * ψg g u_t) volume 0 t := fun g =>
        simplex_mul_cont_intervalIntegrable ht (halpha_meas g)
          (halpha_s_mem.mono fun _ hm => ⟨hm.1 g, (Finset.single_le_sum (fun g' _ => hm.1 g')
            (Finset.mem_univ g)).trans_eq hm.2⟩) (hcont_g g) (hψ_b g)
      have hsum_eq : ∀ (w : ℝ → G → ℝ) (qw : ℝ → ℝ),
          (∀ u_t, qw u_t = ∑ g : G, w u_t g * m.inspiredSpecies s g (pStar.z u_t)) →
          (∀ g, IntervalIntegrable (fun u_t => w u_t g * ψg g u_t) volume 0 t) →
          (∫ u_t in (0 : ℝ)..t, Real.exp (k * u_t) * qw u_t) =
            ∑ g : G, ∫ u_t in (0 : ℝ)..t, w u_t g * ψg g u_t := fun w qw hqw hwi => by
        rw [show (fun u_t => Real.exp (k * u_t) * qw u_t) = fun u_t => ∑ g : G, w u_t g * ψg g u_t
          from by ext u_t; rw [hqw, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun g _ => by dsimp only [ψg]; ring]
        exact intervalIntegral.integral_finsetSum fun g _ => hwi g
      have hweak_mid : Tendsto (fun r => ∫ u_t in (0 : ℝ)..t, Real.exp (k * u_t) * qMid r u_t)
          atTop (𝓝 (∫ u_t in (0 : ℝ)..t, Real.exp (k * u_t) * qStar s u_t)) := by
        simp_rw [fun r => hsum_eq (alphaExt (η r)) (qMid r) (fun _ => rfl) (hqMid_int r),
          hsum_eq alphaStar (qStar s) (fun _ => rfl) hqS_g]
        exact tendsto_finsetSum Finset.univ fun g _ => hweak_sub g 0 t
          (Set.left_mem_Icc.mpr hTbar_pos.le) ht ht.1 _ (hcont_g g).integrableOn_Icc
      have hdiff_zero : Tendsto (fun r => (∫ u_t in (0 : ℝ)..t, Real.exp (k * u_t) * qExt r s u_t) -
          ∫ u_t in (0 : ℝ)..t, Real.exp (k * u_t) * qMid r u_t) atTop (𝓝 0) := by
        have hqM_sum : ∀ r, IntervalIntegrable (fun u_t => Real.exp (k * u_t) * qMid r u_t)
            volume 0 t := fun r => by
          rw [show (fun u_t => Real.exp (k * u_t) * qMid r u_t) = fun u_t => ∑ g : G,
            alphaExt (η r) u_t g * ψg g u_t from by
              ext u_t; simp only [qMid, ψg, Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ => by ring]
          convert IntervalIntegrable.sum Finset.univ fun g _ => hqMid_int r g using 1
          ext u_t; simp
        have hqE_sub : ∀ r, IntervalIntegrable (fun u_t => Real.exp (k * u_t) * qExt r s u_t)
            volume 0 t := fun r => ((hqExt_bi r s).2.continuousOn_mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn).mono_set
            (Set.uIcc_of_le hTbar_pos.le ▸ Set.uIcc_of_le ht.1 ▸ hsub_t)
        refine squeeze_zero_norm (fun r => by
          rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (hqE_sub r) (hqM_sum r)]) ?_
        rw [Metric.tendsto_atTop]; intro ε hε
        have hdpos : 0 < Real.exp (k * T_bar) * m.gamma * T_bar + 1 := by
          have := m.hgamma; positivity
        set η_z := ε / (Real.exp (k * T_bar) * m.gamma * T_bar + 1)
        obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hz_unif_φ η_z (div_pos hε hdpos))
        refine ⟨R, fun r hr => ?_⟩; rw [Real.dist_eq, sub_zero, abs_abs]
        have hle_int : |∫ u_t in (0 : ℝ)..t, (Real.exp (k * u_t) * qExt r s u_t -
            Real.exp (k * u_t) * qMid r u_t)| ≤ t * (Real.exp (k * T_bar) * m.gamma * η_z) := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
            intervalIntegrable_const).trans_eq (by rw [intervalIntegral.integral_const,
              smul_eq_mul, sub_zero])
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (halpha_r_mem r)]
            with u_t hsm_all hu
          have hu_bar := hsub_t (Set.Ioc_subset_Icc_self hu); have hsm := hsm_all hu_bar
          have hz_d := hR r hr u_t hu_bar; rw [dist_comm, Real.dist_eq] at hz_d
          have hq_d : |qExt r s u_t - qMid r u_t| ≤ m.gamma * η_z := by
            dsimp only [qExt, qMid]; rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ => ?_).trans_eq
              (by rw [← Finset.sum_mul, hsm.2, one_mul]))
            rw [← mul_sub, abs_mul, abs_of_nonneg (hsm.1 g)]
            exact mul_le_mul_of_nonneg_left ((m.inspiredSpecies_lip s g _ _).trans
              (mul_le_mul_of_nonneg_left hz_d.le m.hgamma.le)) (hsm.1 g)
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
          exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_bar.2 hk_pos.le))
            hq_d (abs_nonneg _) (Real.exp_pos _).le
        have hpos_prod : 0 ≤ Real.exp (k * T_bar) * m.gamma * η_z :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le m.hgamma.le) (div_pos hε hdpos).le
        have h1 : t * (Real.exp (k * T_bar) * m.gamma * η_z) ≤
            T_bar * (Real.exp (k * T_bar) * m.gamma * η_z) :=
          mul_le_mul_of_nonneg_right ht.2 hpos_prod
        have h2 : T_bar * (Real.exp (k * T_bar) * m.gamma * η_z) < ε := by
          dsimp only [η_z]; rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hdpos]; nlinarith
        exact hle_int.trans_lt (h1.trans_lt h2)
      simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hweak_mid
  have hS_toLp : ∀ q t, m.speciesPath q t =
      WithLp.toLp 2 (fun idx =>
        tissueCoord (m.rateSpecies idx.1 idx.2) (m.pInitSpecies idx) (q idx.2) t) := fun _ _ => by
    ext idx; exact m.speciesPath_apply _ _ idx
  have hq_eq : pStar.drivingInput = qStar :=
    funext fun s => funext fun u_t => pStar.drivingInput_def s u_t
  have hP_pt : ∀ t ∈ Set.Icc 0 T_bar,
      Tendsto (fun r => m.totalInertPressure (m.speciesPath (qExt r) t)) atTop
        (𝓝 (m.totalInertPressure (m.speciesPath qStar t))) := fun t ht => by
    refine m.continuous_totalInertPressure.continuousAt.tendsto.comp ?_
    simp_rw [hS_toLp]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m.n × InertSpecies => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun idx => ?_)
    simp_rw [tissueCoord_eq_exp_mul]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add ((hint_pt idx.1 idx.2 t ht).const_mul _))
  have hP_eq_r : ∀ r, ∀ t ∈ Set.Icc 0 (p (φ r)).horizon,
      (p (φ r)).tissueState t = m.totalInertPressure (m.speciesPath (qExt r) t) := fun r t ht => by
    rw [MultiSpeciesRelaxedProfile.tissueState_def, MultiSpeciesRelaxedProfile.speciesState_def]
    congr 1; ext idx
    rw [m.speciesPath_apply, m.speciesPath_apply, tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul]
    congr 3; refine intervalIntegral.integral_congr fun u_t hu => ?_
    have hu_Icc : u_t ∈ Set.Icc 0 (p (φ r)).horizon :=
      Set.uIcc_of_le ht.1 ▸ hu |> fun h => ⟨h.1, h.2.trans ht.2⟩
    congr 1; dsimp only [qExt, φ]; rw [MultiSpeciesRelaxedProfile.drivingInput_def]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [alphaExt]
    have hu2 : u_t ≤ (p (ψ (η r))).horizon := hu_Icc.2
    rw [ite_eq_left_iff.mpr fun h => absurd hu2 h, clampedPath_eq_on _ hu_Icc]; rfl
  have hterm_tend : Tendsto (fun r => m.psi ((p (φ r)).tissueState (p (φ r)).horizon)) atTop
      (𝓝 (m.psi (pStar.tissueState pStar.horizon))) := by
    have hP_lim : Tendsto (fun r => (p (φ r)).tissueState (p (φ r)).horizon) atTop
        (𝓝 (pStar.tissueState pStar.horizon)) := by
      simp_rw [fun r => hP_eq_r r _ (Set.right_mem_Icc.mpr (p (φ r)).hhorizon)]
      rw [MultiSpeciesRelaxedProfile.tissueState_def, MultiSpeciesRelaxedProfile.speciesState_def,
        hq_eq]
      refine m.continuous_totalInertPressure.continuousAt.tendsto.comp ?_
      simp_rw [hS_toLp]
      refine (PiLp.continuous_toLp 2
          (fun _ : Fin m.n × InertSpecies => ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun idx => ?_)
      set k := m.rateSpecies idx.1 idx.2; have hk_pos : 0 < k := m.rateSpecies_pos idx.1 idx.2
      set C_is := Real.exp (k * T_bar) * Qmax
      have hint_r : ∀ r, IntervalIntegrable
          (fun u_t => Real.exp (k * u_t) * qExt r idx.2 u_t) volume 0 T_bar := fun r =>
        (hqExt_bi r idx.2).2.continuousOn_mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have htail_I : Tendsto (fun r => (∫ u_t in (0 : ℝ)..(p (φ r)).horizon,
          Real.exp (k * u_t) * qExt r idx.2 u_t) -
          ∫ u_t in (0 : ℝ)..zStar.horizon, Real.exp (k * u_t) * qExt r idx.2 u_t) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun r => ?_) (by simpa only [sub_self, norm_zero, mul_zero] using
          ((hT_tend_φ.sub (tendsto_const_nhds (x := zStar.horizon))).norm).const_mul C_is)
        rw [intervalIntegral.integral_interval_sub_left
          ((hint_r r).mono_set (Set.uIcc_of_le hTbar_pos.le ▸
            Set.uIcc_of_le (p (φ r)).hhorizon ▸ Set.Icc_subset_Icc_right (hp_le (φ r))))
          ((hint_r r).mono_set (Set.uIcc_of_le hTbar_pos.le ▸
            Set.uIcc_of_le pStar.hhorizon ▸ hsub_TStar))]
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have hsub_u : Set.uIoc zStar.horizon (p (φ r)).horizon ⊆ Set.Icc 0 T_bar :=
          Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨zStar.hhorizon, hzStar_le⟩
            ⟨(p (φ r)).hhorizon, hp_le (φ r)⟩)
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hqExt_bi r idx.2).1]
          with u_t hu hsu
        have hm := hsub_u hsu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hu hm).1]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm.2 hk_pos.le))
          (hu hm).2 (hu hm).1 (Real.exp_pos _).le
      have hI_lim : Tendsto (fun r => ∫ u_t in (0 : ℝ)..(p (φ r)).horizon,
          Real.exp (k * u_t) * qExt r idx.2 u_t) atTop
          (𝓝 (∫ u_t in (0 : ℝ)..zStar.horizon, Real.exp (k * u_t) * qStar idx.2 u_t)) := by
        have hpt := hint_pt idx.1 idx.2 zStar.horizon ⟨zStar.hhorizon, hzStar_le⟩
        change Tendsto (fun r => ∫ u_t in (0 : ℝ)..zStar.horizon,
          Real.exp (k * u_t) * qExt r idx.2 u_t) atTop _ at hpt
        simpa only [sub_add_cancel, zero_add] using htail_I.add hpt
      simp_rw [tissueCoord_eq_exp_mul]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _ |>.comp
        hT_tend_φ).mul (tendsto_const_nhds.add (hI_lim.const_mul k))
    exact (m.hpsi_cont _ (pStar.tissueState_mem_nonnegOrthant
      (Set.right_mem_Icc.mpr pStar.hhorizon))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hP_lim
        (Eventually.of_forall fun r => (p (φ r)).tissueState_mem_nonnegOrthant
          (Set.right_mem_Icc.mpr (p (φ r)).hhorizon)))
  have hrun_tend : Tendsto (fun r => ∫ t in (0 : ℝ)..(p (φ r)).horizon,
        m.runningPenalty ((p (φ r)).z t) ((p (φ r)).tissueState t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..pStar.horizon, m.runningPenalty (pStar.z t) (pStar.tissueState t))) := by
    have hrBar := multiSpecies_runningPenalty_le_rBarMS m
    let f : ℕ → ℝ → ℝ := fun r t => (Set.Iic (p (φ r)).horizon).indicator (fun u_t =>
      m.runningPenalty (clampedPath (p (φ r)).toDepthTrajectory u_t)
        (m.totalInertPressure (m.speciesPath (qExt r) u_t))) t
    let fStar : ℝ → ℝ := (Set.Iic zStar.horizon).indicator
      (fun u_t => m.runningPenalty (zStar.z u_t) (m.totalInertPressure (m.speciesPath qStar u_t)))
    have hfr_eq : ∀ r, (∫ t in (0 : ℝ)..(p (φ r)).horizon,
        m.runningPenalty ((p (φ r)).z t) ((p (φ r)).tissueState t)) =
        ∫ t in Set.Ioc 0 T_bar, f r t := fun r => by
      rw [intervalIntegral.integral_of_le (p (φ r)).hhorizon,
        show Set.Ioc 0 (p (φ r)).horizon = Set.Ioc 0 T_bar ∩ Set.Iic (p (φ r)).horizon from by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          exact ⟨fun h => ⟨⟨h.1, h.2.trans (hp_le (φ r))⟩, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩,
        ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      dsimp only [f]; by_cases hle : t ≤ (p (φ r)).horizon
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle),
          Set.indicator_of_mem (Set.mem_Iic.mpr hle),
          clampedPath_eq_on _ ⟨(Set.Ioc_subset_Icc_self ht).1, hle⟩,
          hP_eq_r r t ⟨(Set.Ioc_subset_Icc_self ht).1, hle⟩]
      · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle),
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle)]
    have hfs_eq : (∫ t in (0 : ℝ)..pStar.horizon,
        m.runningPenalty (pStar.z t) (pStar.tissueState t)) =
        ∫ t in Set.Ioc 0 T_bar, fStar t := by
      rw [intervalIntegral.integral_of_le zStar.hhorizon,
        show Set.Ioc 0 zStar.horizon = Set.Ioc 0 T_bar ∩ Set.Iic zStar.horizon from by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          exact ⟨fun h => ⟨⟨h.1, h.2.trans hzStar_le⟩, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩,
        ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      dsimp only [fStar]; by_cases hle : t ≤ zStar.horizon
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle),
          Set.indicator_of_mem (Set.mem_Iic.mpr hle), MultiSpeciesRelaxedProfile.tissueState_def,
          MultiSpeciesRelaxedProfile.speciesState_def, hq_eq]
      · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle),
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle)]
    simp_rw [hfr_eq, hfs_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => rBarMS m) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro r
      have hsp := Set.uIcc_of_le hTbar_pos.le ▸ m.speciesPath_continuousOn fun s =>
        (hqExt_bi r s).2
      have hts := m.continuous_totalInertPressure.comp_continuousOn hsp
      have hcomp := m.runningPenalty_continuousOn.comp
        ((((p (φ r)).z_continuousOn.comp_continuous (continuous_const.max
          (continuous_id.min continuous_const)) fun _ =>
          ⟨le_max_left _ _, max_le (p (φ r)).hhorizon (min_le_right _ _)⟩).continuousOn).prodMk
          hts) fun t _ => ⟨(clampedPath_range _ t).1, Set.mem_univ _⟩
      exact ((hcomp.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).indicator measurableSet_Iic
    · intro r; filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hle : t ≤ (p (φ r)).horizon
      · dsimp only [f]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle), Real.norm_of_nonneg
          (m.runningPenalty_nonneg _ _)]
        have ht_Icc := Set.Ioc_subset_Icc_self ht
        have hsub_t : Set.uIcc 0 t ⊆ Set.uIcc 0 T_bar :=
          Set.uIcc_of_le ht_Icc.1 ▸ Set.uIcc_of_le hTbar_pos.le ▸ Set.Icc_subset_Icc_right ht_Icc.2
        have hbox := m.totalInertPressure_speciesPath_mem_reachableBoxMS ht_Icc.1
          (fun s => (hqExt_bi r s).2.mono_set hsub_t)
          (fun s => ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht_Icc.2)
            (hqExt_bi r s).1)
        exact hrBar.2 _ (clampedPath_range _ t) _ hbox
      · dsimp only [f]; rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle), norm_zero]
        exact hrBar.1
    · have hne : ∀ᵐ t : ℝ, t ≠ zStar.horizon := by simp [ae_iff, measure_singleton]
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [hne] with t hne_t ht
      have hm := Set.Ioc_subset_Icc_self ht
      have hcont : Tendsto (fun x : ℝ × EuclideanSpace ℝ (Fin m.n) => m.runningPenalty x.1 x.2)
          (𝓝[Set.Ici 0 ×ˢ Set.univ] (zStar.z t, m.totalInertPressure (m.speciesPath qStar t)))
          (𝓝 (m.runningPenalty (zStar.z t) (m.totalInertPressure (m.speciesPath qStar t)))) :=
        (m.runningPenalty_continuousOn (zStar.z t, m.totalInertPressure (m.speciesPath qStar t))
          ⟨(hz_range_bar t hm).1, Set.mem_univ _⟩).tendsto
      have hrun_pt := hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hz_unif_φ.tendsto_at hm).prodMk_nhds (hP_pt t hm))
        (Eventually.of_forall fun r => ⟨(clampedPath_range _ t).1, Set.mem_univ _⟩))
      dsimp only [Function.comp_def] at hrun_pt
      rcases lt_or_gt_of_ne hne_t with hlt | hgt
      · have h1 : Tendsto (fun r => f r t) atTop
            (𝓝 (m.runningPenalty (zStar.z t) (m.totalInertPressure (m.speciesPath qStar t)))) :=
          hrun_pt.congr' (((tendsto_order.1 hT_tend_φ).1 t hlt).mono fun r hr => by
            dsimp only [f]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hr.le)])
        simpa only [fStar, Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le)] using h1
      · have h1 : Tendsto (fun r => f r t) atTop (𝓝 0) :=
          tendsto_const_nhds.congr' (((tendsto_order.1 hT_tend_φ).2 t hgt).mono fun r hr => by
            dsimp only [f]; rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hr))])
        simpa only [fStar, Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgt))] using h1
  refine ⟨φ, pStar, hψ_mono.comp hη_mono, hT_tend_φ, ?_⟩
  simp_rw [MultiSpeciesRelaxedProfile.totalRisk_def]; exact hrun_tend.add hterm_tend

private lemma tendsto_sInf_seq {S : Set ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hS : BddBelow S)
    {v : ℕ → ℝ} (hv_mem : ∀ k, v k ∈ S) (hv_lt : ∀ k, v k < sInf S + 1 / ((k : ℝ) + 1)) :
    Tendsto (fun r => v (φ r)) atTop (𝓝 (sInf S)) := by
  have hdiv : Tendsto (fun r => (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hhi : Tendsto (fun r => sInf S + 1 / ((φ r : ℝ) + 1)) atTop (𝓝 (sInf S)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun r => csInf_le hS (hv_mem (φ r)))
    (Eventually.of_forall fun r => (hv_lt (φ r)).le)

/-- Existence of a relaxed optimal profile for `(P_λ)` in the two-species model for every
`0 ≤ λ` (`prop:multi-structure`, `lem:existence`). -/
theorem multiSpecies_exists_relaxedScalarOptimal {G : Type*} (m : MultiSpeciesModel G)
    [Fintype G] {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ p : MultiSpeciesRelaxedProfile m, IsMultiSpeciesRelaxedScalarOptimal lam p := by
  classical
  let _ : MeasurableSpace G := ⊤
  let _ : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let _ : DecidableEq G := Classical.decEq G
  let p0 : MultiSpeciesRelaxedProfile m :=
    (⟨noHoldProfile m.toDecompressionModel⟩ : MultiSpeciesPureProfile m).toRelaxed
  have hp0_hor : p0.horizon = m.zStart / m.zDotMax := by
    dsimp only [p0]; rw [MultiSpeciesPureProfile.toRelaxed_horizon]; rfl
  rcases m.hzStart.1.eq_or_lt with hz0 | hzS
  · refine ⟨p0, (isMultiSpeciesRelaxedScalarOptimal_iff).mpr fun q => ?_⟩
    have hT0 : p0.horizon = 0 := p0.toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm
    have hqT0 : q.horizon = 0 := q.toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm
    have hR0 : p0.totalRisk = m.psi m.pInit := by
      rw [MultiSpeciesRelaxedProfile.totalRisk_def, hT0, intervalIntegral.integral_same, zero_add,
        MultiSpeciesRelaxedProfile.tissueState_def, MultiSpeciesRelaxedProfile.speciesState_def,
        m.speciesPath_zero, m.totalInertPressure_pInitSpecies]
    have hqR0 : q.totalRisk = m.psi m.pInit := by
      rw [MultiSpeciesRelaxedProfile.totalRisk_def, hqT0, intervalIntegral.integral_same, zero_add,
        MultiSpeciesRelaxedProfile.tissueState_def, MultiSpeciesRelaxedProfile.speciesState_def,
        m.speciesPath_zero, m.totalInertPressure_pInitSpecies]
    simp only [MultiSpeciesRelaxedProfile.scalarCost_def, hT0, hqT0, hR0, hqR0, le_rfl]
  rcases hlam.eq_or_lt with rfl | _
  · refine ⟨p0, (isMultiSpeciesRelaxedScalarOptimal_iff).mpr fun q => ?_⟩
    simp only [MultiSpeciesRelaxedProfile.scalarCost_def, zero_mul, add_zero, hp0_hor]
    exact q.toDepthTrajectory.horizon_ge_transit m.hzDotMax.le
  let S : Set ℝ := {v : ℝ | ∃ q : MultiSpeciesRelaxedProfile m, q.scalarCost lam = v}
  have hS_bdd : BddBelow S :=
    ⟨0, fun _ ⟨q, hq⟩ => hq ▸ q.hhorizon.trans (q.horizon_le_scalarCost hlam)⟩
  have hex : ∀ k : ℕ, ∃ q : MultiSpeciesRelaxedProfile m,
      q.scalarCost lam < sInf S + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (csInf_lt_iff hS_bdd ⟨_, p0, rfl⟩).mp
      (lt_add_of_pos_right (sInf S) (by positivity : 0 < 1 / ((k : ℝ) + 1)))
    exact ⟨q, hq⟩
  choose p hp using hex
  have hp_le : ∀ k, (p k).horizon ≤ sInf S + 1 := fun k => by
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [(p k).horizon_le_scalarCost hlam, hp k]
  obtain ⟨φ, pStar, hφ_mono, hT_tend, hR_tend⟩ :=
    ms_exists_subseq_limit_relaxedProfile hzS p hp_le
  have hJ_tend : Tendsto (fun r => (p (φ r)).scalarCost lam) atTop (𝓝 (pStar.scalarCost lam)) := by
    simp_rw [MultiSpeciesRelaxedProfile.scalarCost_def]; exact hT_tend.add (hR_tend.const_mul lam)
  exact ⟨pStar, (isMultiSpeciesRelaxedScalarOptimal_iff).mpr fun q =>
    (tendsto_nhds_unique hJ_tend (tendsto_sInf_seq hφ_mono hS_bdd
      (fun k => ⟨p k, rfl⟩) hp)).symm ▸ csInf_le hS_bdd ⟨q, rfl⟩⟩

end RelaxedExistence

end Papers.arxiv_2510_17551
