module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Aniket Murhekar, "Existence of
   2-EFX Allocations of Chores", arXiv:2507.19461, https://arxiv.org/abs/2507.19461. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19461.Defs
import CslibFrontier.Foundations.Analysis.Brouwer.Simplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2507_19461.MPBExistence

/-!
# Earning-Restricted (ER) Competitive Equilibrium Existence and Rounding

This module formalizes:

1. **Theorem 1 (`main.tex:267-269`, Garg–Murhekar–Qin 2025)**:
   `ChoreInstance.exists_er_equilibrium_iff` — for any positive earning requirements `e` and
   competitive equilibrium `(x, p)` exists if and only if `∑ i, e i ≤ ∑ j, c j`.
   Proved unconditionally under standard Lean axioms via a power-weight Brouwer fixed-point
   argument (`Cslib.Brouwer.exists_isFixedPt_pi_simplex`) for `∑ e < ∑ c`, followed by compactness.
2. **ER Equilibrium Rounding (`main.tex:514-521`, Garg–Murhekar–Qin 2025)**:
   `ChoreInstance.round_er_equilibrium` — any ER equilibrium `(x^0, p)` with `e_i = 1` and
   `c_j = 1 / 2` can be rounded to a complete integral MPB allocation `(X, p)` satisfying
   properties (i)–(v) of `main.tex:516-520` and `|{j | p_j > 1/2}| ≤ 2n`, via cycle elimination
   on payment flows and the bipartite forest parent-orientation lemma (`exists_parent_orientation`).
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible BundleAllocation ChoreInstance
open Filter Topology

/-! ### Part 1: Strict-inequality existence of ER equilibrium (`∑ e < ∑ c`) -/

private theorem continuous_finset_max'_er {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → α → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous fun x ↦ (S.image fun j ↦ f j x).max' (hS.image _) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hcont_a := hf a (Finset.mem_insert_self a s)
      have hcont_s := ih hs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have heq : (fun x ↦ ((insert a s).image fun j ↦ f j x).max' (hS.image _)) =
          fun x ↦ max (f a x) ((s.image fun j ↦ f j x).max' (hs.image _)) := by
        funext x
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
          rcases Finset.mem_insert.1 hj with rfl | hjs
          · exact le_max_left _ _
          · exact le_max_of_le_right
              (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j ↦ f j x) hjs))
        · refine max_le ?_ ?_
          · exact Finset.le_max' _ _
              (Finset.mem_image_of_mem (fun j ↦ f j x) (Finset.mem_insert_self a s))
          · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
            obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.1 hy
            exact Finset.le_max' _ _
              (Finset.mem_image_of_mem (fun j ↦ f j x) (Finset.mem_insert_of_mem hjs))
      rw [heq]
      exact hcont_a.max hcont_s

private theorem continuousOn_unique_root_Icc {α : Type*} [PseudoMetricSpace α]
    {Δ : Set α} {tLo tHi y₀ : ℝ} {G : α → ℝ → ℝ} {tStar : α → ℝ}
    (hG : ContinuousOn (fun p : α × ℝ ↦ G p.1 p.2) (Δ ×ˢ Set.Icc tLo tHi))
    (hmem : ∀ x ∈ Δ, tStar x ∈ Set.Icc tLo tHi)
    (heq : ∀ x ∈ Δ, G x (tStar x) = y₀)
    (huniq : ∀ x ∈ Δ, ∀ t ∈ Set.Icc tLo tHi, G x t = y₀ → t = tStar x) :
    ContinuousOn tStar Δ := by
  rw [Metric.continuousOn_iff]
  intro lam hlam eps heps
  by_contra hnot
  push Not at hnot
  have hbad : ∀ s : ℕ, ∃ lam' ∈ Δ, dist lam' lam < 1 / (s + 1 : ℝ) ∧
      eps ≤ dist (tStar lam') (tStar lam) := fun s ↦ hnot (1 / (s + 1 : ℝ)) (by positivity)
  choose lamSeq hlamSeq_mem hlamSeq_dist hlamSeq_far using hbad
  have hlamSeq_tendsto : Tendsto lamSeq atTop (𝓝 lam) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun s hs ↦ (hlamSeq_dist s).trans ?_⟩
    have hpos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have hNle : (N : ℝ) ≤ (s : ℝ) := Nat.cast_le.2 hs
    have := (div_lt_iff₀ hδ).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (s : ℝ) + 1))
    linarith
  obtain ⟨tLim, htLim_mem, φ, hφ_mono, ht_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq fun s ↦ hmem (lamSeq s) (hlamSeq_mem s)
  have hpair_tendsto : Tendsto (fun s ↦ (lamSeq (φ s), tStar (lamSeq (φ s)))) atTop
      (𝓝 (lam, tLim)) := (hlamSeq_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds ht_tendsto
  have hG_lim : Tendsto (fun s ↦ G (lamSeq (φ s)) (tStar (lamSeq (φ s)))) atTop
      (𝓝 (G lam tLim)) :=
    (hG (lam, tLim) ⟨hlam, htLim_mem⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tendsto
        (Eventually.of_forall fun s ↦ ⟨hlamSeq_mem (φ s), hmem _ (hlamSeq_mem (φ s))⟩))
  have hG_const : Tendsto (fun s ↦ G (lamSeq (φ s)) (tStar (lamSeq (φ s)))) atTop (𝓝 y₀) := by
    have hEq : (fun s ↦ G (lamSeq (φ s)) (tStar (lamSeq (φ s)))) = fun _ ↦ y₀ :=
      funext fun s ↦ heq _ (hlamSeq_mem (φ s))
    rw [hEq]; exact tendsto_const_nhds
  have hGtLim : G lam tLim = y₀ := tendsto_nhds_unique hG_lim hG_const
  have htEq : tLim = tStar lam := huniq lam hlam tLim htLim_mem hGtLim
  have hdist_tendsto : Tendsto (fun s ↦ dist (tStar (lamSeq (φ s))) (tStar lam)) atTop (𝓝 0) := by
    rw [← htEq]
    simpa only [dist_self, Function.comp_apply] using
      ht_tendsto.dist (tendsto_const_nhds (x := tLim))
  have hge : eps ≤ 0 :=
    ge_of_tendsto hdist_tendsto (Eventually.of_forall fun s ↦ hlamSeq_far (φ s))
  linarith

private theorem exists_er_equilibrium_of_lt {n m : ℕ} (I : ChoreInstance n m) (hn : 0 < n)
    {e : Fin n → ℝ} {c : Fin m → ℝ} (he : ∀ i, 0 < e i) (hc : ∀ j, 0 < c j)
    (hlt : ∑ i : Fin n, e i < ∑ j : Fin m, c j) :
    ∃ (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ), I.IsEREquilibrium e c x p := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Etot : ℝ := ∑ i : Fin n, e i
  let Ctot : ℝ := ∑ j : Fin m, c j
  have hEtot_pos : 0 < Etot := Finset.sum_pos (fun i _ ↦ he i) Finset.univ_nonempty
  have hm : 0 < m := by
    by_contra hm0
    have hmEq : m = 0 := by omega
    subst hmEq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlt
    linarith
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- Simplex `Δ = {lam : Fin n → ℝ | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1}`
  let Δ : Set (Fin n → ℝ) := {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1}
  have hΔ_closed : IsClosed Δ := by
    have hEq : Δ = (⋂ i : Fin n, {lam : Fin n → ℝ | 0 ≤ lam i}) ∩
        {lam : Fin n → ℝ | ∑ i : Fin n, lam i = 1} := by ext lam; simp [Δ]
    rw [hEq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
      intro lam ⟨hnn, hs⟩
      refine ⟨hnn, fun i ↦ ?_⟩
      calc lam i ≤ ∑ h : Fin n, lam h :=
            Finset.single_le_sum (fun h _ ↦ hnn h) (Finset.mem_univ i)
        _ = 1 := hs
    exact isCompact_Icc.of_isClosed_subset hΔ_closed hsub
  -- Inverse-pain max `q lam j = max_i (lam i / d_{ij})` and uniform positive bounds
  let q : (Fin n → ℝ) → Fin m → ℝ := fun lam j ↦
    (Finset.univ.image fun i : Fin n ↦ lam i / I.disutility i j).max'
      (Finset.univ_nonempty.image _)
  have hq_le : ∀ lam i j, lam i / I.disutility i j ≤ q lam j := fun lam i j ↦
    Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun h : Fin n ↦ lam h / I.disutility h j) (Finset.mem_univ i))
  have hq_exists : ∀ lam j, ∃ i : Fin n, lam i / I.disutility i j = q lam j := fun lam j ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1
      ((Finset.univ.image fun h : Fin n ↦ lam h / I.disutility h j).max'_mem
        (Finset.univ_nonempty.image _))
    exact ⟨i, hi⟩
  have hq_cont : ∀ j : Fin m, Continuous fun lam : Fin n → ℝ ↦ q lam j := fun j ↦
    continuous_finset_max'_er Finset.univ Finset.univ_nonempty
      (fun i (lam : Fin n → ℝ) ↦ lam i / I.disutility i j)
      fun i _ ↦ (continuous_apply i : Continuous fun lam : Fin n → ℝ ↦ lam i).div_const _
  -- Uniform positive lower and upper bounds on `q lam j` over `Δ`
  let allD : Finset ℝ :=
    (Finset.univ : Finset (Fin n × Fin m)).image fun p ↦ I.disutility p.1 p.2
  have hallD_ne : allD.Nonempty := (Finset.univ_nonempty (α := Fin n × Fin m)).image _
  let dMax : ℝ := allD.max' hallD_ne
  let dMin : ℝ := allD.min' hallD_ne
  have hdMax_ge : ∀ i j, I.disutility i j ≤ dMax := fun i j ↦
    Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun p : Fin n × Fin m ↦ I.disutility p.1 p.2)
        (Finset.mem_univ (i, j)))
  have hdMin_le : ∀ i j, dMin ≤ I.disutility i j := fun i j ↦
    Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun p : Fin n × Fin m ↦ I.disutility p.1 p.2)
        (Finset.mem_univ (i, j)))
  have hdMin_pos : 0 < dMin := by
    obtain ⟨⟨i, j⟩, _, hEq⟩ := Finset.mem_image.1 (allD.min'_mem hallD_ne)
    dsimp only [dMin]
    rw [← hEq]; exact I.disutility_pos i j
  have hdMax_pos : 0 < dMax :=
    lt_of_lt_of_le hdMin_pos ((hdMin_le ⟨0, hn⟩ ⟨0, hm⟩).trans (hdMax_ge _ _))
  let qMin : ℝ := (1 / (n : ℝ)) / dMax
  let qMax : ℝ := 1 / dMin
  have hqMin_pos : 0 < qMin := by positivity
  have hqMax_pos : 0 < qMax := by positivity
  have hq_bounds : ∀ lam ∈ Δ, ∀ j : Fin m, qMin ≤ q lam j ∧ q lam j ≤ qMax := by
    intro lam ⟨hnn, hsum⟩ j
    constructor
    · -- Some `i` has `lam i ≥ 1 / n`
      have hex : ∃ i : Fin n, 1 / (n : ℝ) ≤ lam i := by
        by_contra hno
        push Not at hno
        have hlt1 : ∑ i : Fin n, lam i < ∑ _i : Fin n, (1 / (n : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hno i
        have hsum1 : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
          field_simp
        linarith
      obtain ⟨i, hi⟩ := hex
      have h1 : (1 / (n : ℝ)) / dMax ≤ lam i / I.disutility i j := by
        calc
          (1 / (n : ℝ)) / dMax ≤ (1 / (n : ℝ)) / I.disutility i j :=
            div_le_div_of_nonneg_left (by positivity) (I.disutility_pos i j) (hdMax_ge i j)
          _ ≤ lam i / I.disutility i j :=
            div_le_div_of_nonneg_right hi (I.disutility_pos i j).le
      exact h1.trans (hq_le lam i j)
    · obtain ⟨i, hiEq⟩ := hq_exists lam j
      rw [← hiEq]
      have hlam_le1 : lam i ≤ 1 := by
        calc lam i ≤ ∑ h : Fin n, lam h :=
              Finset.single_le_sum (fun h _ ↦ hnn h) (Finset.mem_univ i)
          _ = 1 := hsum
      calc
        lam i / I.disutility i j ≤ 1 / I.disutility i j :=
          div_le_div_of_nonneg_right hlam_le1 (I.disutility_pos i j).le
        _ ≤ 1 / dMin := div_le_div_of_nonneg_left zero_le_one hdMin_pos (hdMin_le i j)
  -- Revenue function `G lam t = ∑ j, min (1 / (t * q lam j)) (c j)` and unique root `tStar lam`
  let G : (Fin n → ℝ) → ℝ → ℝ := fun lam t ↦
    ∑ j : Fin m, min (1 / (t * q lam j)) (c j)
  let cMax : ℝ := (Finset.univ.image c).max' (Finset.univ_nonempty.image _)
  have hcMax_ge : ∀ j : Fin m, c j ≤ cMax := fun j ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem c (Finset.mem_univ j))
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le (hc ⟨0, hm⟩) (hcMax_ge ⟨0, hm⟩)
  let tLo : ℝ := 1 / (2 * qMax * cMax)
  let tHi : ℝ := max ((2 * (m : ℝ)) / (qMin * Etot)) (tLo + 1)
  have htLo_pos : 0 < tLo := by positivity
  have htLo_lt_tHi : tLo < tHi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hG_lo : ∀ lam ∈ Δ, G lam tLo = Ctot := by
    intro lam hlam
    dsimp only [G, Ctot]
    refine Finset.sum_congr rfl fun j _ ↦ min_eq_right ?_
    have hq_pos : 0 < q lam j := lt_of_lt_of_le hqMin_pos (hq_bounds lam hlam j).1
    have hq_u : q lam j ≤ qMax := (hq_bounds lam hlam j).2
    have hprod : tLo * q lam j ≤ 1 / (2 * cMax) := by
      dsimp only [tLo]
      have h1 : 1 / (2 * qMax * cMax) * q lam j ≤ 1 / (2 * qMax * cMax) * qMax :=
        mul_le_mul_of_nonneg_left hq_u (by positivity)
      have h2 : 1 / (2 * qMax * cMax) * qMax = 1 / (2 * cMax) := by field_simp
      linarith
    have hprod_pos : 0 < tLo * q lam j := mul_pos htLo_pos hq_pos
    rw [le_div_iff₀ hprod_pos]
    have hcj : c j ≤ cMax := hcMax_ge j
    calc c j * (tLo * q lam j) ≤ cMax * (1 / (2 * cMax)) :=
          mul_le_mul hcj hprod hprod_pos.le hcMax_pos.le
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  have hG_hi : ∀ lam ∈ Δ, G lam tHi ≤ Etot / 2 := by
    intro lam hlam
    have htHi_ge : (2 * (m : ℝ)) / (qMin * Etot) ≤ tHi := le_max_left _ _
    have hterm : ∀ j : Fin m, min (1 / (tHi * q lam j)) (c j) ≤ Etot / (2 * (m : ℝ)) := by
      intro j
      refine (min_le_left _ _).trans ?_
      have hq_l : qMin ≤ q lam j := (hq_bounds lam hlam j).1
      have hprod_ge : (2 * (m : ℝ)) / Etot ≤ tHi * q lam j := by
        have h1 : (2 * (m : ℝ)) / (qMin * Etot) * qMin ≤ tHi * q lam j :=
          mul_le_mul htHi_ge hq_l hqMin_pos.le (by linarith)
        have h2 : (2 * (m : ℝ)) / (qMin * Etot) * qMin = (2 * (m : ℝ)) / Etot := by field_simp
        linarith
      have hpos1 : (0 : ℝ) < (2 * (m : ℝ)) / Etot := by positivity
      calc
        1 / (tHi * q lam j) ≤ 1 / ((2 * (m : ℝ)) / Etot) :=
          one_div_le_one_div_of_le hpos1 hprod_ge
        _ = Etot / (2 * (m : ℝ)) := by field_simp
    calc
      G lam tHi ≤ ∑ _j : Fin m, (Etot / (2 * (m : ℝ))) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℝ) * (Etot / (2 * (m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Etot / 2 := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
          field_simp
  have hG_cont_joint : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ G p.1 p.2)
      (Δ ×ˢ Set.Icc tLo tHi) := by
    have hterm : ∀ j : Fin m, ContinuousOn
        (fun p : (Fin n → ℝ) × ℝ ↦ min (1 / (p.2 * q p.1 j)) (c j)) (Δ ×ˢ Set.Icc tLo tHi) := by
      intro j
      refine (continuous_id.min continuous_const).comp_continuousOn ?_
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact continuousOn_snd.mul ((hq_cont j).comp continuous_fst).continuousOn
      · rintro ⟨lam, t⟩ ⟨hlam, ht⟩
        exact (mul_pos (lt_of_lt_of_le htLo_pos ht.1)
          (lt_of_lt_of_le hqMin_pos (hq_bounds lam hlam j).1)).ne'
    exact continuousOn_finsetSum Finset.univ fun j _ ↦ hterm j
  -- Existence and uniqueness of `t ∈ [tLo, tHi]` with `G lam t = Etot` for every `lam ∈ Δ`
  have hG_strict_anti : ∀ lam ∈ Δ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → G lam t₁ < Ctot →
      G lam t₂ < G lam t₁ := by
    intro lam hlam t₁ t₂ ht1 h12 hltC
    have hex_j : ∃ j : Fin m, 1 / (t₁ * q lam j) < c j := by
      by_contra hno
      push Not at hno
      have hEq : G lam t₁ = Ctot := Finset.sum_congr rfl fun j _ ↦ min_eq_right (hno j)
      linarith
    have hq_pos : ∀ j : Fin m, 0 < q lam j := fun j ↦
      lt_of_lt_of_le hqMin_pos (hq_bounds lam hlam j).1
    refine Finset.sum_lt_sum (fun j _ ↦ min_le_min_right _ ?_) ?_
    · exact one_div_le_one_div_of_le (mul_pos ht1 (hq_pos j))
        (mul_le_mul_of_nonneg_right h12.le (hq_pos j).le)
    · obtain ⟨j₀, hj₀⟩ := hex_j
      refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      have hlt1 : 1 / (t₂ * q lam j₀) < 1 / (t₁ * q lam j₀) :=
        one_div_lt_one_div_of_lt (mul_pos ht1 (hq_pos j₀))
          (mul_lt_mul_of_pos_right h12 (hq_pos j₀))
      rw [min_eq_left hj₀.le, min_eq_left (hlt1.le.trans hj₀.le)]
      exact hlt1
  have hex_t : ∀ lam ∈ Δ, ∃ t ∈ Set.Icc tLo tHi, G lam t = Etot := by
    intro lam hlam
    have hcont_t : ContinuousOn (G lam) (Set.Icc tLo tHi) :=
      hG_cont_joint.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht ↦ ⟨hlam, ht⟩)
    have hmem : Etot ∈ Set.Icc (G lam tHi) (G lam tLo) := by
      rw [hG_lo lam hlam]
      exact ⟨by linarith [hG_hi lam hlam], hlt.le⟩
    exact intermediate_value_Icc' htLo_lt_tHi.le hcont_t hmem
  let tStar : (Fin n → ℝ) → ℝ := fun lam ↦
    if h : lam ∈ Δ then (hex_t lam h).choose else tLo
  have htStar_mem : ∀ lam ∈ Δ, tStar lam ∈ Set.Icc tLo tHi := fun lam h ↦ by
    dsimp only [tStar]; rw [dite_eq_left h]; exact (hex_t lam h).choose_spec.1
  have htStar_eq : ∀ lam ∈ Δ, G lam (tStar lam) = Etot := fun lam h ↦ by
    dsimp only [tStar]; rw [dite_eq_left h]; exact (hex_t lam h).choose_spec.2
  have htStar_pos : ∀ lam ∈ Δ, 0 < tStar lam := fun lam h ↦
    lt_of_lt_of_le htLo_pos (htStar_mem lam h).1
  have htStar_uniq : ∀ lam ∈ Δ, ∀ t : ℝ, 0 < t → G lam t = Etot → t = tStar lam := by
    intro lam hlam t ht hGt
    rcases lt_trichotomy t (tStar lam) with h1 | hEq | h2
    · have := hG_strict_anti lam hlam t (tStar lam) ht h1 (by rw [hGt]; exact hlt)
      linarith [htStar_eq lam hlam]
    · exact hEq
    · have := hG_strict_anti lam hlam (tStar lam) t (htStar_pos lam hlam) h2
        (by rw [htStar_eq lam hlam]; exact hlt)
      linarith [htStar_eq lam hlam]
  -- Continuity of `tStar` on `Δ` via compactness of `[tLo, tHi]`
  have htStar_cont : ContinuousOn tStar Δ :=
    continuousOn_unique_root_Icc hG_cont_joint htStar_mem htStar_eq
      fun lam hlam t ht hGt ↦ htStar_uniq lam hlam t (lt_of_lt_of_le htLo_pos ht.1) hGt
  -- Step 2: For each `k : ℕ`, solve the power-`k + 1` smoothed earning fixed point via Brouwer
  let pFn : (Fin n → ℝ) → Fin m → ℝ := fun lam j ↦ 1 / (tStar lam * q lam j)
  let rFn : (Fin n → ℝ) → Fin m → ℝ := fun lam j ↦ min (pFn lam j) (c j)
  have hrFn_cont : ∀ j : Fin m, ContinuousOn (fun lam ↦ rFn lam j) Δ := fun j ↦ by
    refine (continuous_id.min continuous_const).comp_continuousOn ?_
    refine ContinuousOn.div continuousOn_const (htStar_cont.mul (hq_cont j).continuousOn) ?_
    intro lam hlam
    exact (mul_pos (htStar_pos lam hlam) (lt_of_lt_of_le hqMin_pos (hq_bounds lam hlam j).1)).ne'
  have hrFn_sum : ∀ lam ∈ Δ, ∑ j : Fin m, rFn lam j = Etot := htStar_eq
  have hfixed : ∀ k : ℕ, ∃ lam ∈ Δ,
      let w : Fin n → Fin m → ℝ := fun i j ↦
        (lam i / I.disutility i j) ^ (k + 1) / ∑ h : Fin n, (lam h / I.disutility h j) ^ (k + 1)
      ∀ i : Fin n, ∑ j : Fin m, rFn lam j * w i j = e i := by
    intro k
    let denom : (Fin n → ℝ) → Fin m → ℝ := fun lam j ↦
      ∑ h : Fin n, (lam h / I.disutility h j) ^ (k + 1)
    have hdenom_pos : ∀ lam ∈ Δ, ∀ j : Fin m, 0 < denom lam j := by
      intro lam hlam j
      obtain ⟨i₀, hi₀⟩ := hq_exists lam j
      have hqpos : 0 < q lam j := lt_of_lt_of_le hqMin_pos (hq_bounds lam hlam j).1
      have hterm_pos : 0 < (lam i₀ / I.disutility i₀ j) ^ (k + 1) := by
        rw [hi₀]; positivity
      have hnonneg : ∀ h : Fin n, 0 ≤ (lam h / I.disutility h j) ^ (k + 1) := fun h ↦
        pow_nonneg (div_nonneg (hlam.1 h) (I.disutility_pos h j).le) _
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun h _ ↦ hnonneg h) (Finset.mem_univ i₀))
    let wFn : (Fin n → ℝ) → Fin n → Fin m → ℝ := fun lam i j ↦
      (lam i / I.disutility i j) ^ (k + 1) / denom lam j
    let earnFn : (Fin n → ℝ) → Fin n → ℝ := fun lam i ↦
      ∑ j : Fin m, rFn lam j * wFn lam i j
    let excess : (Fin n → ℝ) → Fin n → ℝ := fun lam i ↦ max 0 (e i - earnFn lam i)
    let phi : (Fin n → ℝ) → (Fin n → ℝ) := fun lam i ↦
      (lam i + excess lam i) / (1 + ∑ h : Fin n, excess lam h)
    have hdenom_cont : ∀ j : Fin m, Continuous fun lam : Fin n → ℝ ↦ denom lam j := fun j ↦
      continuous_finsetSum Finset.univ fun h _ ↦
        ((continuous_apply h : Continuous fun lam : Fin n → ℝ ↦ lam h).div_const _).pow (k + 1)
    have hw_cont : ∀ i j, ContinuousOn (fun lam ↦ wFn lam i j) Δ := fun i j ↦
      ContinuousOn.div
        (((continuous_apply i : Continuous fun lam : Fin n → ℝ ↦ lam i).div_const _).pow
          (k + 1)).continuousOn
        (hdenom_cont j).continuousOn (fun lam hlam ↦ (hdenom_pos lam hlam j).ne')
    have hearn_cont : ∀ i, ContinuousOn (fun lam ↦ earnFn lam i) Δ := fun i ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ (hrFn_cont j).mul (hw_cont i j)
    have hexcess_cont : ∀ i, ContinuousOn (fun lam ↦ excess lam i) Δ := fun i ↦
      (continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub (hearn_cont i))
    have hphi_cont : ContinuousOn phi Δ := by
      refine continuousOn_pi.2 fun i ↦ ContinuousOn.div ?_ ?_ ?_
      · exact (continuous_apply i).continuousOn.add (hexcess_cont i)
      · exact continuousOn_const.add (continuousOn_finsetSum Finset.univ fun h _ ↦ hexcess_cont h)
      · intro lam _
        have hnn : 0 ≤ ∑ h : Fin n, excess lam h := Finset.sum_nonneg fun h _ ↦ le_max_left _ _
        linarith
    have hphi_maps : Set.MapsTo phi Δ Δ := by
      intro lam hlam
      have hSnn : 0 ≤ ∑ h : Fin n, excess lam h := Finset.sum_nonneg fun h _ ↦ le_max_left _ _
      have hden_pos : 0 < 1 + ∑ h : Fin n, excess lam h := by linarith
      refine ⟨fun i ↦ div_nonneg (add_nonneg (hlam.1 i) (le_max_left _ _)) hden_pos.le, ?_⟩
      dsimp only [phi]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hlam.2, div_self hden_pos.ne']
    -- Apply Brouwer's fixed point theorem on the 1-factor product simplex `Unit → (Fin n → ℝ)`
    let F_pi : (Unit → Fin n → ℝ) → (Unit → Fin n → ℝ) := fun p _ ↦ phi (p ())
    have hF_maps : Set.MapsTo F_pi
        {p | ∀ u : Unit, (∀ i, 0 ≤ p u i) ∧ ∑ i, p u i = 1}
        {p | ∀ u : Unit, (∀ i, 0 ≤ p u i) ∧ ∑ i, p u i = 1} := fun p hp _ ↦ hphi_maps (hp ())
    have hF_cont : ContinuousOn F_pi {p | ∀ u : Unit, (∀ i, 0 ≤ p u i) ∧ ∑ i, p u i = 1} :=
      continuousOn_pi.2 fun _ ↦
        hphi_cont.comp (continuous_apply ()).continuousOn fun p hp ↦ hp ()
    obtain ⟨pStar, hpStar_mem, hpStar_fix⟩ :=
      Cslib.Brouwer.exists_isFixedPt_pi_simplex hF_maps hF_cont
    let lam : Fin n → ℝ := pStar ()
    have hlam_mem : lam ∈ Δ := hpStar_mem ()
    have hlam_fix : phi lam = lam := congrFun hpStar_fix ()
    -- Prove `earnFn lam i = e i` for all `i`!
    have hearn_sum : ∑ i : Fin n, earnFn lam i = Etot := by
      calc
        ∑ i : Fin n, earnFn lam i
            = ∑ j : Fin m, ∑ i : Fin n, rFn lam j * wFn lam i j := Finset.sum_comm
        _ = ∑ j : Fin m, rFn lam j * ∑ i : Fin n, wFn lam i j :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin m, rFn lam j * 1 := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (rFn lam j * ·) ?_
            dsimp only [wFn]
            rw [← Finset.sum_div, div_self (hdenom_pos lam hlam_mem j).ne']
        _ = Etot := by simp only [mul_one]; exact hrFn_sum lam hlam_mem
    let S : ℝ := ∑ h : Fin n, excess lam h
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun h _ ↦ le_max_left _ _
    have hfix_eq : ∀ i : Fin n, S * lam i = excess lam i := by
      intro i
      have h1 : (lam i + excess lam i) / (1 + S) = lam i := congrFun hlam_fix i
      have hden_pos : 0 < 1 + S := by linarith
      rw [div_eq_iff hden_pos.ne'] at h1
      linarith
    have hS_zero : S = 0 := by
      by_contra hSne
      have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hSne)
      have hall_lt : ∀ i : Fin n, earnFn lam i < e i := by
        intro i
        have hlam_pos : 0 < lam i := by
          by_contra hle
          have h0 : lam i = 0 := le_antisymm (not_lt.1 hle) (hlam_mem.1 i)
          have hearn0 : earnFn lam i = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hw0 : wFn lam i j = 0 := by
              dsimp only [wFn]
              rw [h0, zero_div, zero_pow (Nat.succ_ne_zero k), zero_div]
            rw [hw0, mul_zero]
          have hfx := hfix_eq i
          rw [h0, mul_zero] at hfx
          have hex_eq : excess lam i = e i := by
            dsimp only [excess]; rw [hearn0, sub_zero, max_eq_right (he i).le]
          linarith [he i]
        have hex_pos : 0 < excess lam i := by rw [← hfix_eq i]; exact mul_pos hS_pos hlam_pos
        dsimp only [excess] at hex_pos
        rcases lt_max_iff.1 hex_pos with h0 | hlt_i
        · linarith
        · linarith
      have hsum_lt : ∑ i : Fin n, earnFn lam i < ∑ i : Fin n, e i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall_lt i
      linarith
    have hall_ge : ∀ i : Fin n, e i ≤ earnFn lam i := by
      intro i
      have hex0 : excess lam i = 0 := by
        have h1 := hfix_eq i
        rw [hS_zero, zero_mul] at h1
        exact h1.symm
      have hle : e i - earnFn lam i ≤ 0 := by
        have := le_max_right (0 : ℝ) (e i - earnFn lam i)
        linarith
      linarith
    refine ⟨lam, hlam_mem, fun i ↦ ?_⟩
    by_contra hne
    have hgt : e i < earnFn lam i := lt_of_le_of_ne (hall_ge i) (Ne.symm hne)
    have hsum_gt : ∑ h : Fin n, e h < ∑ h : Fin n, earnFn lam h :=
      Finset.sum_lt_sum (fun h _ ↦ hall_ge h) ⟨i, Finset.mem_univ i, hgt⟩
    linarith
  -- Step 3: Extract convergent subsequence `(lam_{φ s}, f_{φ s}) → (lam*, f*)` as `k → ∞`
  choose lamK hlamK_mem hlamK_earn using hfixed
  let fK : ℕ → Fin n × Fin m → ℝ := fun k p ↦
    rFn (lamK k) p.2 *
      ((lamK k p.1 / I.disutility p.1 p.2) ^ (k + 1) /
        ∑ h : Fin n, (lamK k h / I.disutility h p.2) ^ (k + 1))
  have hfK_bounds : ∀ k p, fK k p ∈ Set.Icc (0 : ℝ) cMax := by
    intro k ⟨i, j⟩
    have hlam := hlamK_mem k
    have hden_pos : 0 < ∑ h : Fin n, (lamK k h / I.disutility h j) ^ (k + 1) := by
      obtain ⟨i₀, hi₀⟩ := hq_exists (lamK k) j
      have hqpos : 0 < q (lamK k) j := lt_of_lt_of_le hqMin_pos (hq_bounds _ hlam j).1
      have hterm : 0 < (lamK k i₀ / I.disutility i₀ j) ^ (k + 1) := by rw [hi₀]; positivity
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun h _ ↦ pow_nonneg (div_nonneg (hlam.1 h) (I.disutility_pos h j).le) _)
        (Finset.mem_univ i₀))
    have hnum_nn : 0 ≤ (lamK k i / I.disutility i j) ^ (k + 1) :=
      pow_nonneg (div_nonneg (hlam.1 i) (I.disutility_pos i j).le) _
    have hw_nn : 0 ≤ (lamK k i / I.disutility i j) ^ (k + 1) /
        ∑ h : Fin n, (lamK k h / I.disutility h j) ^ (k + 1) := div_nonneg hnum_nn hden_pos.le
    have hw_le1 : (lamK k i / I.disutility i j) ^ (k + 1) /
        ∑ h : Fin n, (lamK k h / I.disutility h j) ^ (k + 1) ≤ 1 := by
      rw [div_le_one hden_pos]
      exact Finset.single_le_sum
        (fun h _ ↦ pow_nonneg (div_nonneg (hlam.1 h) (I.disutility_pos h j).le) _)
        (Finset.mem_univ i)
    have hr_nn : 0 ≤ rFn (lamK k) j := by
      refine le_min (div_nonneg zero_le_one (mul_pos (htStar_pos _ hlam)
        (lt_of_lt_of_le hqMin_pos (hq_bounds _ hlam j).1)).le) (hc j).le
    have hr_le : rFn (lamK k) j ≤ cMax := (min_le_right _ _).trans (hcMax_ge j)
    refine ⟨mul_nonneg hr_nn hw_nn, ?_⟩
    calc fK k (i, j) ≤ rFn (lamK k) j * 1 := mul_le_mul_of_nonneg_left hw_le1 hr_nn
      _ ≤ cMax := by linarith
  have hcomp_prod : IsCompact (Δ ×ˢ Set.Icc (0 : Fin n × Fin m → ℝ) (fun _ ↦ cMax)) :=
    hΔ_compact.prod isCompact_Icc
  have hseq_mem : ∀ k : ℕ, (lamK k, fK k) ∈ Δ ×ˢ Set.Icc (0 : Fin n × Fin m → ℝ) (fun _ ↦ cMax) :=
    fun k ↦ ⟨hlamK_mem k, ⟨fun p ↦ (hfK_bounds k p).1, fun p ↦ (hfK_bounds k p).2⟩⟩
  obtain ⟨⟨lamStar, fStar⟩, ⟨hlamStar_mem, hfStar_mem⟩, φ, hφ_mono, hpair_tendsto⟩ :=
    hcomp_prod.tendsto_subseq hseq_mem
  have hlam_tendsto : Tendsto (fun s ↦ lamK (φ s)) atTop (𝓝 lamStar) :=
    continuous_fst.continuousAt.tendsto.comp hpair_tendsto
  have hf_tendsto : ∀ i j, Tendsto (fun s ↦ fK (φ s) (i, j)) atTop (𝓝 (fStar (i, j))) := fun i j ↦
    ((continuous_apply (i, j)).comp continuous_snd).continuousAt.tendsto.comp hpair_tendsto
  have hr_tendsto : ∀ j : Fin m, Tendsto (fun s ↦ rFn (lamK (φ s)) j) atTop (𝓝 (rFn lamStar j)) :=
    fun j ↦ (hrFn_cont j lamStar hlamStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_tendsto
        (Eventually.of_forall fun s ↦ hlamK_mem (φ s)))
  -- Limit properties of `fStar`: nonnegative, row sums `e i`, col sums `rFn lamStar j`
  have hfStar_nn : ∀ i j, 0 ≤ fStar (i, j) := fun i j ↦ hfStar_mem.1 (i, j)
  have hfStar_row : ∀ i : Fin n, ∑ j : Fin m, fStar (i, j) = e i := by
    intro i
    have h1 : Tendsto (fun s ↦ ∑ j : Fin m, fK (φ s) (i, j)) atTop
        (𝓝 (∑ j : Fin m, fStar (i, j))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ hf_tendsto i j
    have h2 : (fun s ↦ ∑ j : Fin m, fK (φ s) (i, j)) = fun _ ↦ e i :=
      funext fun s ↦ hlamK_earn (φ s) i
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hfStar_col : ∀ j : Fin m, ∑ i : Fin n, fStar (i, j) = rFn lamStar j := by
    intro j
    have h1 : Tendsto (fun s ↦ ∑ i : Fin n, fK (φ s) (i, j)) atTop
        (𝓝 (∑ i : Fin n, fStar (i, j))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ hf_tendsto i j
    have hEq : ∀ s : ℕ, ∑ i : Fin n, fK (φ s) (i, j) = rFn (lamK (φ s)) j := by
      intro s
      have hlam := hlamK_mem (φ s)
      have hden_pos : 0 < ∑ h : Fin n, (lamK (φ s) h / I.disutility h j) ^ (φ s + 1) := by
        obtain ⟨i₀, hi₀⟩ := hq_exists (lamK (φ s)) j
        have hqpos : 0 < q (lamK (φ s)) j := lt_of_lt_of_le hqMin_pos (hq_bounds _ hlam j).1
        have hterm : 0 < (lamK (φ s) i₀ / I.disutility i₀ j) ^ (φ s + 1) := by rw [hi₀]; positivity
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun h _ ↦ pow_nonneg (div_nonneg (hlam.1 h) (I.disutility_pos h j).le) _)
          (Finset.mem_univ i₀))
      dsimp only [fK]
      rw [← Finset.mul_sum, ← Finset.sum_div, div_self hden_pos.ne', mul_one]
    have h2 : Tendsto (fun s ↦ ∑ i : Fin n, fK (φ s) (i, j)) atTop (𝓝 (rFn lamStar j)) := by
      simpa only [hEq] using hr_tendsto j
    exact tendsto_nhds_unique h1 h2
  -- Exact MPB support of `fStar`: `0 < fStar (i, j) → lamStar i / d_{ij} = q lamStar j`
  have hfStar_mpb : ∀ i j, 0 < fStar (i, j) → lamStar i / I.disutility i j = q lamStar j := by
    intro i j hpos
    apply le_antisymm (hq_le lamStar i j)
    by_contra hlt_q
    push Not at hlt_q
    have hq_pos : 0 < q lamStar j := lt_of_lt_of_le hqMin_pos (hq_bounds lamStar hlamStar_mem j).1
    let θ : ℝ := (lamStar i / I.disutility i j) / q lamStar j
    have hθ_nn : 0 ≤ θ :=
      div_nonneg (div_nonneg (hlamStar_mem.1 i) (I.disutility_pos i j).le) hq_pos.le
    have hθ_lt1 : θ < 1 := (div_lt_one hq_pos).2 hlt_q
    let θ' : ℝ := (θ + 1) / 2
    have hθ_lt_θ' : θ < θ' := by dsimp only [θ']; linarith
    have hθ'_nn : 0 ≤ θ' := by dsimp only [θ']; linarith
    have hθ'_lt1 : θ' < 1 := by dsimp only [θ']; linarith
    -- Ratio `(lamK (φ s) i / d_{ij}) / q (lamK (φ s)) j` converges to `θ < θ'`
    have hrat_tendsto : Tendsto
        (fun s ↦ (lamK (φ s) i / I.disutility i j) / q (lamK (φ s)) j) atTop (𝓝 θ) := by
      refine Tendsto.div ?_ ((hq_cont j).continuousAt.tendsto.comp hlam_tendsto) hq_pos.ne'
      exact ((continuous_apply i).continuousAt.tendsto.comp hlam_tendsto).div_const _
    have hev : ∀ᶠ s in atTop, (lamK (φ s) i / I.disutility i j) / q (lamK (φ s)) j < θ' :=
      hrat_tendsto.eventually (Iio_mem_nhds hθ_lt_θ')
    -- On eventually all `s`, `fK (φ s) (i, j) ≤ c j * θ' ^ (φ s + 1)`
    have hbound : ∀ᶠ s in atTop, fK (φ s) (i, j) ≤ c j * θ' ^ (φ s + 1) := by
      filter_upwards [hev] with s hs
      have hlam := hlamK_mem (φ s)
      have hqs_pos : 0 < q (lamK (φ s)) j := lt_of_lt_of_le hqMin_pos (hq_bounds _ hlam j).1
      obtain ⟨i₀, hi₀⟩ := hq_exists (lamK (φ s)) j
      have hden_ge : (q (lamK (φ s)) j) ^ (φ s + 1) ≤
          ∑ h : Fin n, (lamK (φ s) h / I.disutility h j) ^ (φ s + 1) := by
        rw [← hi₀]
        exact Finset.single_le_sum
          (fun h _ ↦ pow_nonneg (div_nonneg (hlam.1 h) (I.disutility_pos h j).le) _)
          (Finset.mem_univ i₀)
      have hqpow_pos : 0 < (q (lamK (φ s)) j) ^ (φ s + 1) := pow_pos hqs_pos _
      have hw_le : (lamK (φ s) i / I.disutility i j) ^ (φ s + 1) /
          ∑ h : Fin n, (lamK (φ s) h / I.disutility h j) ^ (φ s + 1) ≤ θ' ^ (φ s + 1) := by
        have h1 : (lamK (φ s) i / I.disutility i j) ^ (φ s + 1) /
            ∑ h : Fin n, (lamK (φ s) h / I.disutility h j) ^ (φ s + 1) ≤
            (lamK (φ s) i / I.disutility i j) ^ (φ s + 1) / (q (lamK (φ s)) j) ^ (φ s + 1) :=
          div_le_div_of_nonneg_left
            (pow_nonneg (div_nonneg (hlam.1 i) (I.disutility_pos i j).le) _) hqpow_pos hden_ge
        rw [← div_pow] at h1
        exact h1.trans (pow_le_pow_left₀
          (div_nonneg (div_nonneg (hlam.1 i) (I.disutility_pos i j).le) hqs_pos.le) hs.le _)
      have hr_nn : 0 ≤ rFn (lamK (φ s)) j :=
        le_min (div_nonneg zero_le_one (mul_pos (htStar_pos _ hlam) hqs_pos).le) (hc j).le
      calc
        fK (φ s) (i, j) ≤ rFn (lamK (φ s)) j * θ' ^ (φ s + 1) :=
          mul_le_mul_of_nonneg_left hw_le hr_nn
        _ ≤ c j * θ' ^ (φ s + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hθ'_nn _)
    have hpow_zero : Tendsto (fun s ↦ c j * θ' ^ (φ s + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ θ' ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ'_nn hθ'_lt1
      have h2 : Tendsto (fun s ↦ θ' ^ (φ s + 1)) atTop (𝓝 0) :=
        h1.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa using h2.const_mul (c j)
    have hf_le0 : fStar (i, j) ≤ 0 :=
      le_of_tendsto_of_tendsto (hf_tendsto i j) hpow_zero hbound
    linarith
  -- Construct `(xStar, pStar)` and verify all ER equilibrium conditions!
  let pStar : Fin m → ℝ := pFn lamStar
  let xStar : Fin n → Fin m → ℝ := fun i j ↦ fStar (i, j) / pStar j
  have hpStar_pos : ∀ j : Fin m, 0 < pStar j := fun j ↦
    div_pos one_pos (mul_pos (htStar_pos lamStar hlamStar_mem)
      (lt_of_lt_of_le hqMin_pos (hq_bounds lamStar hlamStar_mem j).1))
  refine ⟨xStar, pStar, (I.isEREquilibrium_iff).2 ⟨?_, ?_, ?_, ?_⟩⟩
  · -- Partial fractional allocation
    rw [isPartialFractionalAllocation_iff]
    refine ⟨fun i j ↦ div_nonneg (hfStar_nn i j) (hpStar_pos j).le, fun j ↦ ?_⟩
    dsimp only [xStar]
    rw [← Finset.sum_div, hfStar_col j, div_le_one (hpStar_pos j)]
    exact min_le_left _ _
  · -- MPB fractional
    rw [I.isMPBFrac_iff]
    refine ⟨hpStar_pos, fun i j k hxpos ↦ ?_⟩
    have hfpos : 0 < fStar (i, j) := (div_pos_iff_of_pos_right (hpStar_pos j)).1 hxpos
    have hmpb_eq := hfStar_mpb i j hfpos
    have hmpb_le := hq_le lamStar i k
    have htpos := htStar_pos lamStar hlamStar_mem
    have hqj_pos : 0 < q lamStar j := lt_of_lt_of_le hqMin_pos (hq_bounds lamStar hlamStar_mem j).1
    have hqk_pos : 0 < q lamStar k := lt_of_lt_of_le hqMin_pos (hq_bounds lamStar hlamStar_mem k).1
    have hlam_pos : 0 < lamStar i := by
      have : 0 < lamStar i / I.disutility i j := by rw [hmpb_eq]; exact hqj_pos
      exact (div_pos_iff_of_pos_right (I.disutility_pos i j)).1 this
    -- `d_{ij} / p*_j = d_{ij} * t* * q_j = lam*_i * t* ≤ d_{ik} * t* * q_k = d_{ik} / p*_k`
    have h1 : I.disutility i j / pStar j = lamStar i * tStar lamStar := by
      dsimp only [pStar, pFn]
      rw [one_div, div_inv_eq_mul]
      have := congrArg (fun z ↦ z * (I.disutility i j * tStar lamStar)) hmpb_eq
      have hdj := (I.disutility_pos i j).ne'
      field_simp at this ⊢
      linarith
    have h2 : lamStar i * tStar lamStar ≤ I.disutility i k / pStar k := by
      dsimp only [pStar, pFn]
      rw [one_div, div_inv_eq_mul]
      have hmul : lamStar i ≤ q lamStar k * I.disutility i k :=
        (div_le_iff₀ (I.disutility_pos i k)).1 hmpb_le
      nlinarith
    linarith
  · -- Agent earnings `∑ j, pStar j * xStar i j = e i`
    intro i
    have hEq : ∀ j : Fin m, pStar j * xStar i j = fStar (i, j) := fun j ↦
      mul_div_cancel₀ _ (hpStar_pos j).ne'
    simp only [hEq]
    exact hfStar_row i
  · -- Chore payment caps `∑ i, pStar j * xStar i j = min (pStar j) (c j)`
    intro j
    have hEq : ∀ i : Fin n, pStar j * xStar i j = fStar (i, j) := fun i ↦
      mul_div_cancel₀ _ (hpStar_pos j).ne'
    simp only [hEq]
    exact hfStar_col j

/-! ### Part 2: Theorem 1 — Necessary and sufficient condition for ER equilibrium -/

/-- **Theorem 1 (`main.tex:267-269`, Garg–Murhekar–Qin 2025)**: For any chore instance with
`n ≥ 1` agents, positive earning requirements `e`, and positive payment caps `c`, an
earning-restricted competitive equilibrium `(x, p)` exists if and only if
`∑ i, e i ≤ ∑ j, c j`. -/
theorem ChoreInstance.exists_er_equilibrium_iff {n m : ℕ} (I : ChoreInstance n m) (hn : 0 < n)
    {e : Fin n → ℝ} {c : Fin m → ℝ} (he : ∀ i, 0 < e i) (hc : ∀ j, 0 < c j) :
    (∃ (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ), I.IsEREquilibrium e c x p) ↔
      ∑ i : Fin n, e i ≤ ∑ j : Fin m, c j := by
  classical
  constructor
  · rintro ⟨x, p, hER⟩
    obtain ⟨_, _, hearn, hcap⟩ := (I.isEREquilibrium_iff).1 hER
    calc
      ∑ i : Fin n, e i = ∑ i : Fin n, ∑ j : Fin m, p j * x i j :=
        Finset.sum_congr rfl fun i _ ↦ (hearn i).symm
      _ = ∑ j : Fin m, ∑ i : Fin n, p j * x i j := Finset.sum_comm
      _ = ∑ j : Fin m, min (p j) (c j) := Finset.sum_congr rfl fun j _ ↦ hcap j
      _ ≤ ∑ j : Fin m, c j := Finset.sum_le_sum fun j _ ↦ min_le_right _ _
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact exists_er_equilibrium_of_lt I hn he hc hlt
    · -- Equality case `∑ i, e i = ∑ j, c j`: pass to limit from `(1 - 1/(k + 2)) • e`
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hEtot_pos : 0 < ∑ i : Fin n, e i := Finset.sum_pos (fun i _ ↦ he i) Finset.univ_nonempty
      have hm : 0 < m := by
        by_contra hm0
        have hmEq : m = 0 := by omega
        subst hmEq
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
        linarith
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let cMax : ℝ := (Finset.univ.image c).max' (Finset.univ_nonempty.image _)
      have hcMax_ge : ∀ j : Fin m, c j ≤ cMax := fun j ↦
        Finset.le_max' _ _ (Finset.mem_image_of_mem c (Finset.mem_univ j))
      let α : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
      have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by
        dsimp only [α]
        have hge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        linarith
      have hα_lt1 : ∀ k : ℕ, α k < 1 := fun k ↦ by
        dsimp only [α]
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have happrox : ∀ k : ℕ, ∃ (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ),
          I.IsEREquilibrium (fun i ↦ α k * e i) c x p := by
        intro k
        refine exists_er_equilibrium_of_lt I hn (fun i ↦ mul_pos (hα_pos k) (he i)) hc ?_
        rw [← Finset.mul_sum, heq]
        have hCpos : 0 < ∑ j : Fin m, c j := heq ▸ hEtot_pos
        nlinarith [hα_lt1 k]
      choose xK pK hERK using happrox
      let pNorm : ℕ → Fin m → ℝ := fun k j ↦ pK k j / ∑ c' : Fin m, pK k c'
      let fK : ℕ → Fin n × Fin m → ℝ := fun k ij ↦ pK k ij.2 * xK k ij.1 ij.2
      let Δm : Set (Fin m → ℝ) := {q | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1}
      have hΔm_compact : IsCompact Δm := by
        have hcl : IsClosed Δm := by
          have hEq : Δm = (⋂ j : Fin m, {q : Fin m → ℝ | 0 ≤ q j}) ∩
              {q : Fin m → ℝ | ∑ j : Fin m, q j = 1} := by ext q; simp [Δm]
          rw [hEq]
          exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
            (isClosed_eq (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
              continuous_const)
        have hsub : Δm ⊆ Set.Icc (0 : Fin m → ℝ) 1 := by
          intro q ⟨hnn, hs⟩
          refine ⟨hnn, fun j ↦ ?_⟩
          calc q j ≤ ∑ c' : Fin m, q c' :=
                Finset.single_le_sum (fun c' _ ↦ hnn c') (Finset.mem_univ j)
            _ = 1 := hs
        exact isCompact_Icc.of_isClosed_subset hcl hsub
      have hpK_pos : ∀ k j, 0 < pK k j := fun k j ↦
        ((I.isMPBFrac_iff).1 ((I.isEREquilibrium_iff).1 (hERK k)).2.1).1 j
      have hseq_mem : ∀ k : ℕ,
          (pNorm k, fK k) ∈ Δm ×ˢ Set.Icc (0 : Fin n × Fin m → ℝ) (fun _ ↦ cMax) := by
        intro k
        obtain ⟨hxpart, _, _, hcap⟩ := (I.isEREquilibrium_iff).1 (hERK k)
        have hxnn := (isPartialFractionalAllocation_iff.1 hxpart).1
        have hSpos : 0 < ∑ c' : Fin m, pK k c' :=
          Finset.sum_pos (fun c' _ ↦ hpK_pos k c') Finset.univ_nonempty
        refine ⟨⟨fun j ↦ div_nonneg (hpK_pos k j).le hSpos.le, ?_⟩, ?_, ?_⟩
        · dsimp only [pNorm]; rw [← Finset.sum_div, div_self hSpos.ne']
        · intro ⟨i, j⟩; exact mul_nonneg (hpK_pos k j).le (hxnn i j)
        · intro ⟨i, j⟩
          calc
            pK k j * xK k i j ≤ ∑ h : Fin n, pK k j * xK k h j :=
              Finset.single_le_sum (fun h _ ↦ mul_nonneg (hpK_pos k j).le (hxnn h j))
                (Finset.mem_univ i)
            _ = min (pK k j) (c j) := hcap j
            _ ≤ c j := min_le_right _ _
            _ ≤ cMax := hcMax_ge j
      obtain ⟨⟨pTilde, fStar⟩, ⟨hpTilde_mem, hfStar_mem⟩, φ, hφ_mono, hpair_tendsto⟩ :=
        (hΔm_compact.prod isCompact_Icc).tendsto_subseq hseq_mem
      have hp_tendsto : ∀ j : Fin m, Tendsto (fun s ↦ pNorm (φ s) j) atTop (𝓝 (pTilde j)) :=
        fun j ↦ ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hpair_tendsto
      have hf_tendsto : ∀ i j, Tendsto (fun s ↦ fK (φ s) (i, j)) atTop (𝓝 (fStar (i, j))) :=
        fun i j ↦ ((continuous_apply (i, j)).comp continuous_snd).continuousAt.tendsto.comp
          hpair_tendsto
      have hα_tendsto : Tendsto (fun s ↦ α (φ s)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hadd
        have h1 : Tendsto α atTop (𝓝 1) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub hinv
        exact h1.comp hφ_mono.tendsto_atTop
      -- Row sums equal `e i`
      have hfStar_row : ∀ i : Fin n, ∑ j : Fin m, fStar (i, j) = e i := by
        intro i
        have h1 : Tendsto (fun s ↦ ∑ j : Fin m, fK (φ s) (i, j)) atTop
            (𝓝 (∑ j : Fin m, fStar (i, j))) :=
          tendsto_finsetSum Finset.univ fun j _ ↦ hf_tendsto i j
        have hEq : (fun s ↦ ∑ j : Fin m, fK (φ s) (i, j)) = fun s ↦ α (φ s) * e i :=
          funext fun s ↦ ((I.isEREquilibrium_iff).1 (hERK (φ s))).2.2.1 i
        have h2 : Tendsto (fun s ↦ ∑ j : Fin m, fK (φ s) (i, j)) atTop (𝓝 (1 * e i)) := by
          rw [hEq]; exact hα_tendsto.mul_const (e i)
        simpa using tendsto_nhds_unique h1 h2
      -- Column sums `≤ c j` and total sum equals `∑ c j`, so every column sum equals `c j`!
      have hfStar_col_le : ∀ j : Fin m, ∑ i : Fin n, fStar (i, j) ≤ c j := by
        intro j
        have h1 : Tendsto (fun s ↦ ∑ i : Fin n, fK (φ s) (i, j)) atTop
            (𝓝 (∑ i : Fin n, fStar (i, j))) :=
          tendsto_finsetSum Finset.univ fun i _ ↦ hf_tendsto i j
        refine le_of_tendsto h1 (Eventually.of_forall fun s ↦ ?_)
        have hcap := ((I.isEREquilibrium_iff).1 (hERK (φ s))).2.2.2 j
        exact (hcap ▸ min_le_right (pK (φ s) j) (c j))
      have hfStar_col : ∀ j : Fin m, ∑ i : Fin n, fStar (i, j) = c j := by
        intro j
        by_contra hne
        have hlt_j : ∑ i : Fin n, fStar (i, j) < c j := lt_of_le_of_ne (hfStar_col_le j) hne
        have hsum_lt : ∑ j' : Fin m, ∑ i : Fin n, fStar (i, j') < ∑ j' : Fin m, c j' :=
          Finset.sum_lt_sum (fun j' _ ↦ hfStar_col_le j') ⟨j, Finset.mem_univ j, hlt_j⟩
        have hsum_eq : ∑ j' : Fin m, ∑ i : Fin n, fStar (i, j') = ∑ i : Fin n, e i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ hfStar_row i
        linarith
      -- Cross-multiplied MPB holds for `(fStar, pTilde)`
      have hmpb_cross : ∀ i j c', 0 < fStar (i, j) →
          I.disutility i j * pTilde c' ≤ I.disutility i c' * pTilde j := by
        intro i j c' hpos
        have hev : ∀ᶠ s in atTop, 0 < fK (φ s) (i, j) :=
          (hf_tendsto i j).eventually (Ioi_mem_nhds hpos)
        refine le_of_tendsto_of_tendsto
          ((hp_tendsto c').const_mul (I.disutility i j))
          ((hp_tendsto j).const_mul (I.disutility i c')) ?_
        filter_upwards [hev] with s hs
        have hmpb := (I.isMPBFrac_iff).1 ((I.isEREquilibrium_iff).1 (hERK (φ s))).2.1
        have hxpos : 0 < xK (φ s) i j := (mul_pos_iff_of_pos_left (hpK_pos (φ s) j)).1 hs
        have h1 := hmpb.2 i j c' hxpos
        have hSpos : 0 < ∑ d' : Fin m, pK (φ s) d' :=
          Finset.sum_pos (fun d' _ ↦ hpK_pos (φ s) d') Finset.univ_nonempty
        have hcross : I.disutility i j * pK (φ s) c' ≤ I.disutility i c' * pK (φ s) j :=
          (div_le_div_iff₀ (hpK_pos (φ s) j) (hpK_pos (φ s) c')).1 h1
        dsimp only [pNorm]
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hcross hSpos.le
      -- Every `pTilde j > 0`!
      have hpTilde_pos : ∀ j : Fin m, 0 < pTilde j := by
        have hex0 : ∃ j₀ : Fin m, 0 < pTilde j₀ := by
          by_contra hno
          push Not at hno
          have hle0 : ∑ j : Fin m, pTilde j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hno j
          linarith [hpTilde_mem.2]
        obtain ⟨j₀, hj₀⟩ := hex0
        intro j
        have hex_i : ∃ i : Fin n, 0 < fStar (i, j) := by
          by_contra hno
          push Not at hno
          have hle0 : ∑ i : Fin n, fStar (i, j) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hno i
          linarith [hfStar_col j, hc j]
        obtain ⟨i, hi⟩ := hex_i
        have hcr := hmpb_cross i j j₀ hi
        have hposL : 0 < I.disutility i j * pTilde j₀ := mul_pos (I.disutility_pos i j) hj₀
        exact (mul_pos_iff_of_pos_left (I.disutility_pos i j₀)).1 (lt_of_lt_of_le hposL hcr)
      -- Rescale `pStar j = M * pTilde j` so `pStar j ≥ c j` for every `j`!
      let M : ℝ := (Finset.univ.image fun j : Fin m ↦ c j / pTilde j).max'
        (Finset.univ_nonempty.image _)
      have hM_ge : ∀ j : Fin m, c j / pTilde j ≤ M := fun j ↦
        Finset.le_max' _ _
          (Finset.mem_image_of_mem (fun j' : Fin m ↦ c j' / pTilde j') (Finset.mem_univ j))
      have hM_pos : 0 < M :=
        lt_of_lt_of_le (div_pos (hc ⟨0, hm⟩) (hpTilde_pos ⟨0, hm⟩)) (hM_ge ⟨0, hm⟩)
      let pStar : Fin m → ℝ := fun j ↦ M * pTilde j
      let xStar : Fin n → Fin m → ℝ := fun i j ↦ fStar (i, j) / pStar j
      have hpStar_pos : ∀ j : Fin m, 0 < pStar j := fun j ↦ mul_pos hM_pos (hpTilde_pos j)
      have hc_le_pStar : ∀ j : Fin m, c j ≤ pStar j := fun j ↦ by
        have h1 := (div_le_iff₀ (hpTilde_pos j)).1 (hM_ge j)
        dsimp only [pStar]; linarith
      refine ⟨xStar, pStar, (I.isEREquilibrium_iff).2 ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [isPartialFractionalAllocation_iff]
        refine ⟨fun i j ↦ div_nonneg (hfStar_mem.1 (i, j)) (hpStar_pos j).le, fun j ↦ ?_⟩
        dsimp only [xStar]
        rw [← Finset.sum_div, hfStar_col j, div_le_one (hpStar_pos j)]
        exact hc_le_pStar j
      · rw [I.isMPBFrac_iff]
        refine ⟨hpStar_pos, fun i j c' hxpos ↦ ?_⟩
        have hfpos : 0 < fStar (i, j) := (div_pos_iff_of_pos_right (hpStar_pos j)).1 hxpos
        rw [div_le_div_iff₀ (hpStar_pos j) (hpStar_pos c')]
        dsimp only [pStar]
        have hcr := hmpb_cross i j c' hfpos
        nlinarith
      · intro i
        have hEq : ∀ j : Fin m, pStar j * xStar i j = fStar (i, j) := fun j ↦
          mul_div_cancel₀ _ (hpStar_pos j).ne'
        simp only [hEq]; exact hfStar_row i
      · intro j
        have hEq : ∀ i : Fin n, pStar j * xStar i j = fStar (i, j) := fun i ↦
          mul_div_cancel₀ _ (hpStar_pos j).ne'
        simp only [hEq, min_eq_right (hc_le_pStar j)]
        exact hfStar_col j

/-! ### Part 3: Cycle elimination and ER equilibrium rounding (`main.tex:514-521`) -/

private theorem exists_acyclic_flow {n m : ℕ} (f0 : Fin n → Fin m → ℝ)
    (e : Fin n → ℝ) (w : Fin m → ℝ)
    (hf0_nn : ∀ i j, 0 ≤ f0 i j)
    (hf0_row : ∀ i, ∑ j : Fin m, f0 i j = e i)
    (hf0_col : ∀ j, ∑ i : Fin n, f0 i j = w j) :
    ∃ f : Fin n → Fin m → ℝ,
      (∀ i j, 0 ≤ f i j) ∧
      (∀ i j, 0 < f i j → 0 < f0 i j) ∧
      (∀ i, ∑ j : Fin m, f i j = e i) ∧
      (∀ j, ∑ i : Fin n, f i j = w j) ∧
      ¬ HasAltCycle (fun i j ↦ 0 < f i j) := by
  classical
  -- Strong induction on the support size `N = |{(i, j) | 0 < f i j}|`
  let supp : (Fin n → Fin m → ℝ) → Finset (Fin n × Fin m) := fun f ↦
    Finset.univ.filter fun p : Fin n × Fin m ↦ 0 < f p.1 p.2
  suffices h : ∀ N : ℕ, ∀ f : Fin n → Fin m → ℝ,
      (supp f).card = N →
      (∀ i j, 0 ≤ f i j) →
      (∀ i j, 0 < f i j → 0 < f0 i j) →
      (∀ i, ∑ j : Fin m, f i j = e i) →
      (∀ j, ∑ i : Fin n, f i j = w j) →
      ∃ f' : Fin n → Fin m → ℝ,
        (∀ i j, 0 ≤ f' i j) ∧
        (∀ i j, 0 < f' i j → 0 < f0 i j) ∧
        (∀ i, ∑ j : Fin m, f' i j = e i) ∧
        (∀ j, ∑ i : Fin n, f' i j = w j) ∧
        ¬ HasAltCycle (fun i j ↦ 0 < f' i j) by
    exact h (supp f0).card f0 rfl hf0_nn (fun _ _ h ↦ h) hf0_row hf0_col
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f hcard hnn hsupp hrow hcol
    by_cases hcyc : HasAltCycle (fun i j ↦ 0 < f i j)
    · obtain ⟨k, hk, a, b, ha, hb, hedge⟩ := hasAltCycle_iff.1 hcyc
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      let nextIdx : Fin k → Fin k := fun r ↦ ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_ne : ∀ r : Fin k, nextIdx r ≠ r := by
        intro r hEq
        have hv : (r.val + 1) % k = r.val := congrArg Fin.val hEq
        have hlt := r.isLt
        by_cases h : r.val + 1 < k
        · rw [Nat.mod_eq_of_lt h] at hv; omega
        · have : r.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hv; omega
      -- Minimum flow `δ = min_r f (a r) (b r) > 0`
      obtain ⟨r₀, _, hr₀_min⟩ :=
        Finset.exists_min_image Finset.univ (fun r : Fin k ↦ f (a r) (b r)) Finset.univ_nonempty
      let δ : ℝ := f (a r₀) (b r₀)
      have hδ_pos : 0 < δ := (hedge r₀).1
      -- Subtract `δ` on `M_minus = {(a r, b r)}` and add `δ` on `M_plus = {(a (nextIdx r), b r)}`
      let Minus : Finset (Fin n × Fin m) := Finset.univ.image fun r : Fin k ↦ (a r, b r)
      let Plus : Finset (Fin n × Fin m) := Finset.univ.image fun r : Fin k ↦ (a (nextIdx r), b r)
      have hdisj : Disjoint Minus Plus := by
        rw [Finset.disjoint_left]
        intro p hpM hpP
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hpM
        obtain ⟨r₂, _, hEq⟩ := Finset.mem_image.1 hpP
        rcases Prod.mk.inj hEq with ⟨haEq, hbEq⟩
        have hr_eq : r₂ = r₁ := hb hbEq
        have hshift_eq : nextIdx r₂ = r₁ := ha haEq
        exact hnext_ne r₂ (hshift_eq.trans hr_eq.symm)
      let f' : Fin n → Fin m → ℝ := fun i j ↦
        if (i, j) ∈ Minus then f i j - δ else if (i, j) ∈ Plus then f i j + δ else f i j
      have hf'_nn : ∀ i j, 0 ≤ f' i j := by
        intro i j
        dsimp only [f']
        split_ifs with hM hP
        · obtain ⟨r, _, hEq⟩ := Finset.mem_image.1 hM
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          linarith [hr₀_min r (Finset.mem_univ r)]
        · linarith [hnn i j]
        · exact hnn i j
      have hf'_supp : ∀ i j, 0 < f' i j → 0 < f i j := by
        intro i j hpos
        dsimp only [f'] at hpos
        split_ifs at hpos with hM hP
        · linarith
        · obtain ⟨r, _, hEq⟩ := Finset.mem_image.1 hP
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact (hedge r).2
        · exact hpos
      have hf'_zero_r0 : f' (a r₀) (b r₀) = 0 := by
        have hmemM : (a r₀, b r₀) ∈ Minus :=
          Finset.mem_image.2 ⟨r₀, Finset.mem_univ r₀, rfl⟩
        dsimp only [f']
        rw [ite_eq_left hmemM]
        linarith
      have hsupp_lt : (supp f').card < N := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
        · intro p hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ p, hf'_supp p.1 p.2 (Finset.mem_filter.1 hp).2⟩
        · intro hEq
          have hIn : (a r₀, b r₀) ∈ supp f := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hedge r₀).1⟩
          rw [← hEq] at hIn
          linarith [(Finset.mem_filter.1 hIn).2, hf'_zero_r0]
      -- Verify row sums and column sums are preserved
      have hdiff_eq : ∀ i j, f' i j - f i j =
          (if (i, j) ∈ Plus then δ else 0) - (if (i, j) ∈ Minus then δ else 0) := by
        intro i j
        dsimp only [f']
        by_cases hM : (i, j) ∈ Minus
        · have hnotP : (i, j) ∉ Plus := Finset.disjoint_left.1 hdisj hM
          rw [ite_eq_left hM, ite_eq_right hnotP, ite_eq_left hM]
          ring
        · rw [ite_eq_right hM, ite_eq_right hM]
          by_cases hP : (i, j) ∈ Plus
          · rw [ite_eq_left hP, ite_eq_left hP]; ring
          · rw [ite_eq_right hP, ite_eq_right hP]; ring
      have hf'_row : ∀ i : Fin n, ∑ j : Fin m, f' i j = e i := by
        intro i
        suffices h0 : ∑ j : Fin m, (f' i j - f i j) = 0 by
          rw [Finset.sum_sub_distrib] at h0; linarith [hrow i]
        simp_rw [hdiff_eq]
        rw [Finset.sum_sub_distrib]
        by_cases hi : ∃ r : Fin k, a r = i
        · obtain ⟨r, rfl⟩ := hi
          -- Previous index `rPrev` satisfies `nextIdx rPrev = r`
          let rPrev : Fin k := ⟨(r.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          have hrPrev : nextIdx rPrev = r := Fin.ext <| by
            dsimp only [nextIdx, rPrev]
            have hlt := r.isLt
            by_cases hr0 : r.val = 0
            · rw [hr0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                show k - 1 + 1 = k by omega, Nat.mod_self]
            · rw [show r.val + k - 1 = (r.val - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : r.val - 1 < k), show r.val - 1 + 1 = r.val by omega,
                Nat.mod_eq_of_lt hlt]
          have hPsum : ∑ j : Fin m, (if (a r, j) ∈ Plus then δ else 0) = δ := by
            rw [Finset.sum_eq_single (b rPrev)]
            · have hm : (a r, b rPrev) ∈ Plus :=
                Finset.mem_image.2 ⟨rPrev, Finset.mem_univ _, by rw [hrPrev]⟩
              rw [ite_eq_left hm]
            · intro j _ hjne
              refine ite_eq_right fun hm ↦ ?_
              obtain ⟨r', _, hEq⟩ := Finset.mem_image.1 hm
              rcases Prod.mk.inj hEq with ⟨haEq, hbEq⟩
              have hnextEq : nextIdx r' = nextIdx rPrev := (ha haEq).trans hrPrev.symm
              have hr'Eq : r' = rPrev := by
                have hv := congrArg Fin.val hnextEq
                dsimp only [nextIdx] at hv
                have hlt1 := r'.isLt; have hlt2 := rPrev.isLt
                by_cases h1 : r'.val + 1 < k <;> by_cases h2 : rPrev.val + 1 < k
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
                · rw [Nat.mod_eq_of_lt h1, show rPrev.val + 1 = k by omega, Nat.mod_self] at hv
                  omega
                · rw [show r'.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv
                  omega
                · exact Fin.ext (by omega)
              exact hjne (hbEq.symm.trans (congrArg b hr'Eq))
            · intro h; exact absurd (Finset.mem_univ _) h
          have hMsum : ∑ j : Fin m, (if (a r, j) ∈ Minus then δ else 0) = δ := by
            rw [Finset.sum_eq_single (b r)]
            · exact ite_eq_left (Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩)
            · intro j _ hjne
              refine ite_eq_right fun hm ↦ ?_
              obtain ⟨r', _, hEq⟩ := Finset.mem_image.1 hm
              rcases Prod.mk.inj hEq with ⟨haEq, hbEq⟩
              exact hjne (hbEq.symm.trans (congrArg b (ha haEq)))
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hPsum, hMsum, sub_self]
        · have hP0 : ∑ j : Fin m, (if (i, j) ∈ Plus then δ else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hm ↦ by
              obtain ⟨r, _, hEq⟩ := Finset.mem_image.1 hm
              exact hi ⟨nextIdx r, (Prod.mk.inj hEq).1⟩
          have hM0 : ∑ j : Fin m, (if (i, j) ∈ Minus then δ else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hm ↦ by
              obtain ⟨r, _, hEq⟩ := Finset.mem_image.1 hm
              exact hi ⟨r, (Prod.mk.inj hEq).1⟩
          rw [hP0, hM0, sub_self]
      have hf'_col : ∀ j : Fin m, ∑ i : Fin n, f' i j = w j := by
        intro j
        suffices h0 : ∑ i : Fin n, (f' i j - f i j) = 0 by
          rw [Finset.sum_sub_distrib] at h0; linarith [hcol j]
        simp_rw [hdiff_eq]
        rw [Finset.sum_sub_distrib]
        by_cases hj : ∃ r : Fin k, b r = j
        · obtain ⟨r, rfl⟩ := hj
          have hPsum : ∑ i : Fin n, (if (i, b r) ∈ Plus then δ else 0) = δ := by
            rw [Finset.sum_eq_single (a (nextIdx r))]
            · exact ite_eq_left (Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩)
            · intro i _ hine
              refine ite_eq_right fun hm ↦ ?_
              obtain ⟨r', _, hEq⟩ := Finset.mem_image.1 hm
              rcases Prod.mk.inj hEq with ⟨haEq, hbEq⟩
              exact hine (haEq.symm.trans (congrArg (fun x ↦ a (nextIdx x)) (hb hbEq)))
            · intro h; exact absurd (Finset.mem_univ _) h
          have hMsum : ∑ i : Fin n, (if (i, b r) ∈ Minus then δ else 0) = δ := by
            rw [Finset.sum_eq_single (a r)]
            · exact ite_eq_left (Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩)
            · intro i _ hine
              refine ite_eq_right fun hm ↦ ?_
              obtain ⟨r', _, hEq⟩ := Finset.mem_image.1 hm
              rcases Prod.mk.inj hEq with ⟨haEq, hbEq⟩
              exact hine (haEq.symm.trans (congrArg a (hb hbEq)))
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hPsum, hMsum, sub_self]
        · have hP0 : ∑ i : Fin n, (if (i, j) ∈ Plus then δ else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hm ↦ by
              obtain ⟨r, _, hEq⟩ := Finset.mem_image.1 hm
              exact hj ⟨r, (Prod.mk.inj hEq).2⟩
          have hM0 : ∑ i : Fin n, (if (i, j) ∈ Minus then δ else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hm ↦ by
              obtain ⟨r, _, hEq⟩ := Finset.mem_image.1 hm
              exact hj ⟨r, (Prod.mk.inj hEq).2⟩
          rw [hP0, hM0, sub_self]
      exact ih (supp f').card hsupp_lt f' rfl hf'_nn
        (fun i j hpos ↦ hsupp i j (hf'_supp i j hpos)) hf'_row hf'_col
    · exact ⟨f, hnn, hsupp, hrow, hcol, hcyc⟩

/-- **ER Equilibrium Rounding (`main.tex:514-521`, Garg–Murhekar–Qin 2025)**:
Given an earning-restricted competitive equilibrium `(x0, p)` with `e_i = 1` and `c_j = 1 / 2`
(`0 < n`), letting `H = {j | 1 / 2 < p j}`, there exists a complete integral MPB allocation
`(X, p)` satisfying properties (i)–(v) of `main.tex:516-520` together with `|H| ≤ 2n`. -/
theorem ChoreInstance.round_er_equilibrium {n m : ℕ} (I : ChoreInstance n m) (hn : 0 < n)
    {x0 : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hER : I.IsEREquilibrium (fun _ ↦ 1) (fun _ ↦ 1 / 2) x0 p) :
    let H : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (1 / 2 : ℝ) < p j
    H.card ≤ 2 * n ∧
      ∃ X : BundleAllocation n m,
        X.IsComplete ∧ I.IsMPB X p ∧
        (∀ i : Fin n, (X.bundle i ∩ H).card ≤ 2) ∧
        (∀ i : Fin n, (X.bundle i ∩ H).card = 2 → priceSum p (X.bundle i \ H) ≤ 1 / 2) ∧
        (∀ i : Fin n, (X.bundle i ∩ H).card = 1 → priceSum p (X.bundle i \ H) ≤ 1) ∧
        (∀ i : Fin n, (X.bundle i ∩ H).card = 0 → priceSum p (X.bundle i \ H) ≤ 3 / 2) ∧
        (∀ i : Fin n, (1 / 2 : ℝ) ≤ priceSum p (X.bundle i)) := by
  classical
  intro H
  obtain ⟨hxpart, hmpb, hearn, hcap⟩ := (I.isEREquilibrium_iff).1 hER
  have hxnn := (isPartialFractionalAllocation_iff.1 hxpart).1
  have hmpb' := (I.isMPBFrac_iff).1 hmpb
  have hp_pos : ∀ j : Fin m, 0 < p j := hmpb'.1
  let w : Fin m → ℝ := fun j ↦ min (p j) (1 / 2)
  have hw_pos : ∀ j : Fin m, 0 < w j := fun j ↦ lt_min (hp_pos j) (by norm_num)
  have hw_le_half : ∀ j : Fin m, w j ≤ 1 / 2 := fun j ↦ min_le_right _ _
  have hw_le_p : ∀ j : Fin m, w j ≤ p j := fun j ↦ min_le_left _ _
  have hw_on_H : ∀ j ∈ H, w j = 1 / 2 := fun j hj ↦
    min_eq_right (Finset.mem_filter.1 hj).2.le
  have hw_off_H : ∀ j ∉ H, w j = p j := fun j hj ↦ by
    have hle : p j ≤ 1 / 2 := not_lt.1 fun hlt ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
    exact min_eq_left hle
  -- Bound `H.card ≤ 2 * n` from total payment `∑ w j = n`
  have hw_sum : ∑ j : Fin m, w j = (n : ℝ) := by
    calc
      ∑ j : Fin m, w j = ∑ j : Fin m, ∑ i : Fin n, p j * x0 i j :=
        Finset.sum_congr rfl fun j _ ↦ (hcap j).symm
      _ = ∑ i : Fin n, ∑ j : Fin m, p j * x0 i j := Finset.sum_comm
      _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hearn i
      _ = (n : ℝ) := by simp
  have hH_card : H.card ≤ 2 * n := by
    have hle : (H.card : ℝ) * (1 / 2) ≤ (n : ℝ) := by
      calc
        (H.card : ℝ) * (1 / 2) = ∑ _j ∈ H, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ H, w j := Finset.sum_congr rfl fun j hj ↦ (hw_on_H j hj).symm
        _ ≤ ∑ j : Fin m, w j :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hw_pos j).le
        _ = (n : ℝ) := hw_sum
    have hle2 : (H.card : ℝ) ≤ (2 * n : ℕ) := by push_cast; linarith
    exact Nat.cast_le.1 hle2
  refine ⟨hH_card, ?_⟩
  -- Step 1: Eliminate cycles in `f0 i j = p j * x0 i j` to get an acyclic flow `f`
  let f0 : Fin n → Fin m → ℝ := fun i j ↦ p j * x0 i j
  obtain ⟨f, hf_nn, hf_supp, hf_row, hf_col, hf_acyc⟩ :=
    exists_acyclic_flow f0 (fun _ ↦ 1) w
      (fun i j ↦ mul_nonneg (hp_pos j).le (hxnn i j)) hearn hcap
  -- Step 2: Obtain bipartite forest orientation `(par, pchore)` on `E i j := 0 < f i j`
  let E : Fin n → Fin m → Prop := fun i j ↦ 0 < f i j
  have hE_cov : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∃ i ∈ (Finset.univ : Finset (Fin n)), E i j := by
    intro j _
    by_contra hno
    push Not at hno
    have hle0 : ∑ i : Fin n, f i j ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ not_lt.1 (hno i (Finset.mem_univ i))
    linarith [hf_col j, hw_pos j]
  obtain ⟨par, pchore, hpar_spec, hpch_spec⟩ :=
    exists_parent_orientation hn E hf_acyc Finset.univ Finset.univ hE_cov
  have hpar_E : ∀ j : Fin m, E (par j) j := fun j ↦ (hpar_spec j (Finset.mem_univ j)).2
  -- Step 3: Family `𝒢` of valid assignments on `E` with `w(B_i) ≤ 3/2` and `|B_i ∩ H| ≤ 2`
  let 𝒢 : Finset (Fin m → Fin n) := Finset.univ.filter fun a : Fin m → Fin n ↦
    (∀ j : Fin m, E (a j) j) ∧
    (∀ i : Fin n, priceSum w ((ofAssignment a).bundle i) ≤ 3 / 2 ∧
      ((ofAssignment a).bundle i ∩ H).card ≤ 2)
  -- Initial assignment `a0 ∈ 𝒢`: leaf chores go to unique owner, non-leaf chores to a child agent
  let a0 : Fin m → Fin n := fun j ↦
    if h : ∃ i : Fin n, i ≠ par j ∧ E i j then h.choose else par j
  have ha0_E : ∀ j : Fin m, E (a0 j) j := by
    intro j; dsimp only [a0]
    split_ifs with h
    · exact h.choose_spec.2
    · exact hpar_E j
  have ha0_mem : a0 ∈ 𝒢 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ a0, ha0_E, fun u ↦ ?_⟩
    -- Partition `B_u` into unique-owner chores `U` (`f u j = w j`) and shared chores `Sh`
    let Bu : Finset (Fin m) := (ofAssignment a0).bundle u
    let U : Finset (Fin m) := Bu.filter fun j ↦ ∀ i : Fin n, E i j → i = u
    let Sh : Finset (Fin m) := Bu \ U
    have hU_eq : ∀ j ∈ U, f u j = w j := by
      intro j hj
      have huniq : ∀ i : Fin n, E i j → i = u := (Finset.mem_filter.1 hj).2
      rw [← hf_col j, Finset.sum_eq_single u]
      · intro i _ hiu
        exact le_antisymm (not_lt.1 fun hpos ↦ hiu (huniq i hpos)) (hf_nn i j)
      · intro h; exact absurd (Finset.mem_univ u) h
    have hSh_pch : ∀ j ∈ Sh, pchore u = some j := by
      intro j hj
      obtain ⟨hjBu, hjNotU⟩ := Finset.mem_sdiff.1 hj
      have ha0_eq : a0 j = u := mem_ofAssignment.1 hjBu
      have hEu : E u j := ha0_eq ▸ ha0_E j
      -- Show `u ≠ par j`, because if `∃ i ≠ par j, E i j` then `a0 j ≠ par j`; else `j ∈ U`
      have hne_par : u ≠ par j := by
        by_cases hch : ∃ i : Fin n, i ≠ par j ∧ E i j
        · rw [← ha0_eq]; dsimp only [a0]; rw [dite_eq_left hch]; exact hch.choose_spec.1
        · exfalso
          have hu_par : u = par j := by
            rw [← ha0_eq]; dsimp only [a0]; rw [dite_eq_right hch]
          refine hjNotU (Finset.mem_filter.2 ⟨hjBu, fun i hi ↦ ?_⟩)
          by_contra hiu
          exact hch ⟨i, hu_par ▸ hiu, hi⟩
      rcases hpch_spec u (Finset.mem_univ u) j (Finset.mem_univ j) hEu with hEq | hopt
      · exact absurd hEq.symm hne_par
      · exact hopt
    have hSh_card : Sh.card ≤ 1 := by
      refine Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ ↦ ?_
      have h1 := hSh_pch j₁ hj₁
      have h2 := hSh_pch j₂ hj₂
      exact Option.some.inj (h1.symm.trans h2)
    have hU_wsum : priceSum w U = ∑ j ∈ U, f u j := by
      rw [priceSum_eq_sum]
      exact Finset.sum_congr rfl fun j hj ↦ (hU_eq j hj).symm
    have hU_le1 : priceSum w U ≤ 1 := by
      rw [hU_wsum, ← hf_row u]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ hf_nn u j
    have hBu_eq : Bu = U ∪ Sh := (Finset.union_sdiff_of_subset (Finset.filter_subset _ Bu)).symm
    have hdisj_USh : Disjoint U Sh := Finset.disjoint_sdiff
    have hSh_wsum : priceSum w Sh ≤ 1 / 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hSh_card with h0 | h1
      · rw [Finset.card_eq_zero.1 h0, priceSum_empty]; norm_num
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 h1
        rw [hj₀, priceSum_singleton]; exact hw_le_half j₀
    constructor
    · rw [show (ofAssignment a0).bundle u = U ∪ Sh from hBu_eq,
        priceSum_eq_sum, Finset.sum_union hdisj_USh, ← priceSum_eq_sum, ← priceSum_eq_sum]
      linarith
    · -- Bound `|Bu ∩ H| ≤ 2`: if `Sh = ∅` then `|U ∩ H| ≤ 2`, else `w(U) < 1` so `|U ∩ H| ≤ 1`
      have hcard_split : (Bu ∩ H).card = (U ∩ H).card + (Sh ∩ H).card := by
        rw [hBu_eq, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          (hdisj_USh.mono Finset.inter_subset_left Finset.inter_subset_left)]
      have hShH_le : (Sh ∩ H).card ≤ Sh.card := Finset.card_le_card Finset.inter_subset_left
      rcases Sh.eq_empty_or_nonempty with hShEmp | ⟨j₀, hj₀Sh⟩
      · have hUH_le2 : (U ∩ H).card ≤ 2 := by
          have h1 : ((U ∩ H).card : ℝ) * (1 / 2) ≤ 1 := by
            calc
              ((U ∩ H).card : ℝ) * (1 / 2) = ∑ _j ∈ U ∩ H, (1 / 2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ j ∈ U ∩ H, w j :=
                Finset.sum_congr rfl fun j hj ↦ (hw_on_H j (Finset.mem_inter.1 hj).2).symm
              _ ≤ priceSum w U := by
                rw [priceSum_eq_sum]
                exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                  fun j _ _ ↦ (hw_pos j).le
              _ ≤ 1 := hU_le1
          have h2 : ((U ∩ H).card : ℝ) ≤ (2 : ℕ) := by push_cast; linarith
          exact Nat.cast_le.1 h2
        rw [hcard_split, hShEmp, Finset.empty_inter, Finset.card_empty]
        omega
      · -- `j₀ ∈ Sh ⊆ Bu` has `f u j₀ > 0` and `j₀ ∉ U`, so `∑_{j ∈ U} f u j < 1`!
        have hj₀NotU : j₀ ∉ U := (Finset.mem_sdiff.1 hj₀Sh).2
        have hj₀Bu : j₀ ∈ Bu := (Finset.mem_sdiff.1 hj₀Sh).1
        have hf_j0_pos : 0 < f u j₀ := (mem_ofAssignment.1 hj₀Bu) ▸ ha0_E j₀
        have hU_lt1 : priceSum w U < 1 := by
          rw [hU_wsum, ← hf_row u]
          have hsub : insert j₀ U ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf_nn u j
          rw [Finset.sum_insert hj₀NotU] at hle
          linarith
        have hUH_le1 : (U ∩ H).card ≤ 1 := by
          have h1 : ((U ∩ H).card : ℝ) * (1 / 2) < 1 := by
            calc
              ((U ∩ H).card : ℝ) * (1 / 2) = ∑ _j ∈ U ∩ H, (1 / 2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ j ∈ U ∩ H, w j :=
                Finset.sum_congr rfl fun j hj ↦ (hw_on_H j (Finset.mem_inter.1 hj).2).symm
              _ ≤ priceSum w U := by
                rw [priceSum_eq_sum]
                exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                  fun j _ _ ↦ (hw_pos j).le
              _ < 1 := hU_lt1
          by_contra hge2
          have h2nat : 2 ≤ (U ∩ H).card := by omega
          have : (2 : ℝ) ≤ ((U ∩ H).card : ℝ) := by exact_mod_cast h2nat
          linarith
        rw [hcard_split]
        omega
  -- Step 4: Maximize `Ψ(a) = |{j | a j = par j}|` over `𝒢`
  let Ψ : (Fin m → Fin n) → ℕ := fun a ↦ (Finset.univ.filter fun j : Fin m ↦ a j = par j).card
  obtain ⟨aStar, haStar_mem, haStar_max⟩ := Finset.exists_max_image 𝒢 Ψ ⟨a0, ha0_mem⟩
  obtain ⟨haStar_E, haStar_bd⟩ := (Finset.mem_filter.1 haStar_mem).2
  -- Prove `1 / 2 ≤ priceSum w ((ofAssignment aStar).bundle u)` for every agent `u`
  have hhalf_le : ∀ u : Fin n, (1 / 2 : ℝ) ≤ priceSum w ((ofAssignment aStar).bundle u) := by
    intro u
    by_contra hlt
    push Not at hlt
    let Cu : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ E u j ∧ par j = u
    have hhalf_le_Cu : (1 / 2 : ℝ) ≤ priceSum w Cu := by
      -- `1 = ∑_j f u j ≤ ∑_{j ∈ Cu} f u j + (if pchore u = some j₀ then f u j₀ else 0)`
      have hfu_le_w : ∀ j : Fin m, f u j ≤ w j := fun j ↦ by
        rw [← hf_col j]
        exact Finset.single_le_sum (fun i _ ↦ hf_nn i j) (Finset.mem_univ u)
      cases hpch : pchore u with
      | none =>
        have hsum_Cu : ∑ j ∈ Cu, f u j = 1 := by
          rw [← hf_row u]
          refine Finset.sum_subset (Finset.subset_univ Cu) fun j _ hjNot ↦ ?_
          refine le_antisymm (not_lt.1 fun hpos ↦ hjNot ?_) (hf_nn u j)
          refine Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos, ?_⟩
          rcases hpch_spec u (Finset.mem_univ u) j (Finset.mem_univ j) hpos with hpar | hopt
          · exact hpar
          · rw [hpch] at hopt; exact absurd hopt (by simp)
        calc
          (1 / 2 : ℝ) ≤ 1 := by norm_num
          _ = ∑ j ∈ Cu, f u j := hsum_Cu.symm
          _ ≤ ∑ j ∈ Cu, w j := Finset.sum_le_sum fun j _ ↦ hfu_le_w j
          _ = priceSum w Cu := (priceSum_eq_sum w Cu).symm
      | some j₀ =>
        have hsum_ins : ∑ j ∈ insert j₀ Cu, f u j = 1 := by
          rw [← hf_row u]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjNot ↦ ?_
          refine le_antisymm (not_lt.1 fun hpos ↦ hjNot ?_) (hf_nn u j)
          rcases hpch_spec u (Finset.mem_univ u) j (Finset.mem_univ j) hpos with hpar | hopt
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos, hpar⟩)
          · rw [hpch] at hopt
            rw [(Option.some.inj hopt).symm]
            exact Finset.mem_insert_self j₀ Cu
        have hCu_ge : (1 / 2 : ℝ) ≤ ∑ j ∈ Cu, f u j := by
          by_cases hj₀Cu : j₀ ∈ Cu
          · rw [Finset.insert_eq_of_mem hj₀Cu] at hsum_ins; linarith
          · rw [Finset.sum_insert hj₀Cu] at hsum_ins
            have hj0_le : f u j₀ ≤ 1 / 2 := (hfu_le_w j₀).trans (hw_le_half j₀)
            linarith
        calc
          (1 / 2 : ℝ) ≤ ∑ j ∈ Cu, f u j := hCu_ge
          _ ≤ ∑ j ∈ Cu, w j := Finset.sum_le_sum fun j _ ↦ hfu_le_w j
          _ = priceSum w Cu := (priceSum_eq_sum w Cu).symm
    -- Pick `j ∈ Cu \ (ofAssignment aStar).bundle u` and reassign `j` to `u = par j`
    have hex_j : ∃ j ∈ Cu, j ∉ (ofAssignment aStar).bundle u := by
      by_contra hsub
      push Not at hsub
      have hle := priceSum_mono (fun j ↦ (hw_pos j).le) hsub
      linarith
    obtain ⟨j, hjCu, hjNot⟩ := hex_j
    obtain ⟨hEuj, hpar_j⟩ := (Finset.mem_filter.1 hjCu).2
    have haj_ne_u : aStar j ≠ u := fun hEq ↦ hjNot (mem_ofAssignment.2 hEq)
    let a' : Fin m → Fin n := Function.update aStar j u
    have ha'_mem : a' ∈ 𝒢 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ a', fun c ↦ ?_, fun h ↦ ?_⟩
      · by_cases hcj : c = j
        · subst hcj; simp [a', hEuj]
        · simp [a', hcj, haStar_E c]
      · by_cases hhu : h = u
        · rw [hhu]
          have hb_eq : (ofAssignment a').bundle u = insert j ((ofAssignment aStar).bundle u) := by
            ext c
            simp only [mem_ofAssignment, Finset.mem_insert, a', Function.update_apply]
            by_cases hcj : c = j
            · subst hcj; simp
            · simp [hcj]
          have hBH_emp : (ofAssignment aStar).bundle u ∩ H = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            obtain ⟨hcB, hcH⟩ := Finset.mem_inter.1 hc
            have h1 : (1 / 2 : ℝ) ≤ priceSum w ((ofAssignment aStar).bundle u) := by
              rw [← hw_on_H c hcH, ← priceSum_singleton w c]
              exact priceSum_mono (fun x ↦ (hw_pos x).le) (Finset.singleton_subset_iff.2 hcB)
            linarith
          constructor
          · rw [hb_eq, priceSum_eq_sum, Finset.sum_insert hjNot, ← priceSum_eq_sum]
            linarith [hw_le_half j]
          · rw [hb_eq]
            have hsub : insert j ((ofAssignment aStar).bundle u) ∩ H ⊆ {j} := by
              intro c hc
              obtain ⟨hcIns, hcH⟩ := Finset.mem_inter.1 hc
              rcases Finset.mem_insert.1 hcIns with rfl | hcB
              · exact Finset.mem_singleton_self c
              · exact absurd (Finset.mem_inter.2 ⟨hcB, hcH⟩) (hBH_emp ▸ Finset.notMem_empty c)
            exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : (ofAssignment a').bundle h ⊆ (ofAssignment aStar).bundle h := by
            intro c hc
            rw [mem_ofAssignment] at hc ⊢
            by_cases hcj : c = j
            · subst hcj
              simp only [a', Function.update_self] at hc
              exact absurd hc.symm hhu
            · simpa [a', hcj] using hc
          exact ⟨(priceSum_mono (fun x ↦ (hw_pos x).le) hsub).trans (haStar_bd h).1,
            (Finset.card_le_card (Finset.inter_subset_inter hsub Finset.Subset.rfl)).trans
              (haStar_bd h).2⟩
    have hfilt_eq : (Finset.univ.filter fun c : Fin m ↦ a' c = par c) =
        insert j (Finset.univ.filter fun c : Fin m ↦ aStar c = par c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, a',
        Function.update_apply]
      by_cases hcj : c = j
      · subst hcj; simp [hpar_j]
      · simp [hcj]
    have hj_not_filt : j ∉ Finset.univ.filter fun c : Fin m ↦ aStar c = par c := by
      simp [hpar_j, haj_ne_u]
    have hΨ_gt : Ψ aStar < Ψ a' := by
      dsimp only [Ψ]
      rw [hfilt_eq, Finset.card_insert_of_notMem hj_not_filt]
      omega
    have hΨ_le := haStar_max a' ha'_mem
    omega
  -- Step 5: Assemble properties (i)–(v) for `X = ofAssignment aStar`
  let X : BundleAllocation n m := ofAssignment aStar
  -- Key identity: `priceSum w (X.bundle i) = priceSum p (X.bundle i \ H) + |X_i ∩ H| * (1/2)`
  have hw_decomp : ∀ i : Fin n,
      priceSum w (X.bundle i) =
        priceSum p (X.bundle i \ H) + ((X.bundle i ∩ H).card : ℝ) * (1 / 2) := by
    intro i
    have hpart : X.bundle i = (X.bundle i \ H) ∪ (X.bundle i ∩ H) :=
      (Finset.sdiff_union_inter (X.bundle i) H).symm
    have hdisj : Disjoint (X.bundle i \ H) (X.bundle i ∩ H) := Finset.disjoint_sdiff_inter _ _
    conv_lhs => rw [hpart]
    rw [priceSum_eq_sum, Finset.sum_union hdisj, priceSum_eq_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ hw_off_H j (Finset.mem_sdiff.1 hj).2
    · rw [Finset.sum_congr rfl fun j hj ↦ hw_on_H j (Finset.mem_inter.1 hj).2,
        Finset.sum_const, nsmul_eq_mul]
  refine ⟨X, isComplete_ofAssignment aStar, ?_, fun i ↦ (haStar_bd i).2, ?_, ?_, ?_, ?_⟩
  · -- `I.IsMPB X p`
    rw [I.isMPB_iff]
    refine ⟨hp_pos, fun i j hj c ↦ ?_⟩
    have haEq : aStar j = i := mem_ofAssignment.1 hj
    have hf0pos : 0 < p j * x0 i j := hf_supp i j (haEq ▸ haStar_E j)
    have hxpos : 0 < x0 i j := (mul_pos_iff_of_pos_left (hp_pos j)).1 hf0pos
    exact hmpb'.2 i j c hxpos
  · intro i h2
    have h1 := (haStar_bd i).1
    rw [hw_decomp i, h2] at h1
    norm_num at h1; linarith
  · intro i h1c
    have h1 := (haStar_bd i).1
    rw [hw_decomp i, h1c] at h1
    norm_num at h1; linarith
  · intro i h0
    have h1 := (haStar_bd i).1
    rw [hw_decomp i, h0] at h1
    norm_num at h1; linarith
  · intro i
    calc
      (1 / 2 : ℝ) ≤ priceSum w (X.bundle i) := hhalf_le i
      _ ≤ priceSum p (X.bundle i) := by
        rw [priceSum_eq_sum, priceSum_eq_sum]
        exact Finset.sum_le_sum fun j _ ↦ hw_le_p j

end Papers.arxiv_2507_19461
