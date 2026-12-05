module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.Continuum
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2502_02778.ExampleGeometry

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Sequences

/-!
# Planar Stars, Finite-Stage Unions, and Wazewski's Dendrite Set $D_\infty$

This module defines the planar stars `starSet`, the finite-stage sets `DLevel d` ($D_1, D_2,
\dots$), the union `DUnionSet = \bigcup_{n=1}^\infty D_n`, and the ambient set
`DInftySet = \cl_{\mathbb{R}^2}(DUnionSet)` (`DInfty := ↥DInftySet`) from Section~4 of
`arXiv:2502.02778` (`main.tex:397-468`).

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Definition of a planar star and $D_1, D_2, D_3, D_n, D_\infty$ (`main.tex:399-468`):
  `Papers.arxiv_2502_02778.IsStar`, `Papers.arxiv_2502_02778.starSet`,
  `Papers.arxiv_2502_02778.DLevel`, `Papers.arxiv_2502_02778.DUnionSet`,
  `Papers.arxiv_2502_02778.DInftySet`, `Papers.arxiv_2502_02778.DInfty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section ClosedUnionAndStars

/-- Sequential closedness criterion for `A ∪ ⋃ n, K n` when `A` and each `K n` are closed and
every point in `K n` lies within distance `r n → 0` of `A`. -/
lemma isClosed_union_of_dist_tendsto {A : Set Plane} (hA : IsClosed A) {K : ℕ → Set Plane}
    (hK : ∀ n, IsClosed (K n)) {r : ℕ → ℝ} (hr : Tendsto r atTop (nhds 0))
    (hdist : ∀ n, ∀ x ∈ K n, ∃ a ∈ A, dist x a ≤ r n) :
    IsClosed (A ∪ ⋃ n, K n) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  by_cases hA_freq : ∃ᶠ k in atTop, u k ∈ A
  · let S_A : Set ℕ := {k : ℕ | u k ∈ A}
    have hSA_inf : S_A.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro M
      obtain ⟨k, hkA, hk_gt⟩ := (hA_freq.and_eventually (eventually_ge_atTop (M + 1))).exists
      exact ⟨k, hkA, by omega⟩
    let φ : ℕ → ℕ := Nat.nth (· ∈ S_A)
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hSA_inf
    have hφ_mem : ∀ j, u (φ j) ∈ A := fun j ↦ Nat.nth_mem_of_infinite hSA_inf j
    exact Or.inl (hA.mem_of_tendsto (hu_lim.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall hφ_mem))
  · rw [Filter.not_frequently, eventually_atTop] at hA_freq
    obtain ⟨N₀, hN₀⟩ := hA_freq
    have hK_ex : ∀ k ≥ N₀, ∃ n : ℕ, u k ∈ K n := fun k hk ↦ by
      rcases hu_mem k with h | h
      · exact absurd h (hN₀ k hk)
      · exact mem_iUnion.mp h
    let idx : ℕ → ℕ := fun k ↦ if hk : N₀ ≤ k then (hK_ex k hk).choose else 0
    have hidx_mem : ∀ k ≥ N₀, u k ∈ K (idx k) := fun k hk ↦ by
      simpa [idx, hk] using (hK_ex k hk).choose_spec
    by_cases hbdd : ∃ B : ℕ, ∃ᶠ k in atTop, idx k ≤ B
    · obtain ⟨B, hB⟩ := hbdd
      let S : Set ℕ := {k : ℕ | N₀ ≤ k ∧ idx k ≤ B}
      have hS_inf : S.Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro M
        obtain ⟨k, hk_le, hk_ge⟩ :=
          (hB.and_eventually (eventually_ge_atTop (max M N₀ + 1))).exists
        exact ⟨k, ⟨le_trans (by omega) hk_ge, hk_le⟩, by omega⟩
      let _ : Infinite S := hS_inf.to_subtype
      let fS : S → Set.Iic B := fun k ↦ ⟨idx k.1, k.2.2⟩
      obtain ⟨m, hm_inf⟩ := Finite.exists_infinite_fiber fS
      let T : Set ℕ := {k : ℕ | N₀ ≤ k ∧ idx k = m.1}
      have hT_inf : T.Infinite := by
        have hinj : InjOn (Subtype.val : S → ℕ) (fS ⁻¹' {m}) := Subtype.coe_injective.injOn
        have hm_set : (fS ⁻¹' {m}).Infinite := Set.infinite_coe_iff.mp hm_inf
        refine (hm_set.image hinj).mono ?_
        rintro k ⟨⟨k', hk', _⟩, hmk, rfl⟩
        exact ⟨hk', congrArg Subtype.val hmk⟩
      let φ : ℕ → ℕ := Nat.nth (· ∈ T)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hT_inf
      have hφ_mem : ∀ j, u (φ j) ∈ K m.1 := fun j ↦ by
        have hTj := Nat.nth_mem_of_infinite hT_inf j
        exact hTj.2 ▸ hidx_mem (φ j) hTj.1
      exact Or.inr (mem_iUnion.mpr ⟨m.1,
        (hK m.1).mem_of_tendsto (hu_lim.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall hφ_mem)⟩)
    · push Not at hbdd
      have htend_idx : Tendsto idx atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hbdd (B - 1))
        refine ⟨max N₀ N₁, fun k hk ↦ ?_⟩
        by_cases hB0 : B = 0
        · simp [hB0]
        · have := hN₁ k (le_trans (le_max_right _ _) hk)
          omega
      have ha_ex : ∀ k ≥ N₀, ∃ a ∈ A, dist (u k) a ≤ r (idx k) := fun k hk ↦
        hdist (idx k) (u k) (hidx_mem k hk)
      choose a_fn ha_mem ha_dist using ha_ex
      let a_seq : ℕ → Plane := fun k ↦ if hk : N₀ ≤ k then a_fn k hk else u k
      have ha_seq_mem : ∀ k ≥ N₀, a_seq k ∈ A := fun k hk ↦ by simp [a_seq, hk, ha_mem k hk]
      have hdist_lim : Tendsto (fun k ↦ dist (u k) (a_seq k)) atTop (nhds 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
          (hr.comp htend_idx)
        filter_upwards [eventually_ge_atTop N₀] with k hk
        simpa [a_seq, hk] using ha_dist k hk
      have ha_lim : Tendsto a_seq atTop (nhds z) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have h1 := hdist_lim.congr (fun k ↦ dist_comm (u k) (a_seq k))
        have h2 := tendsto_iff_dist_tendsto_zero.mp hu_lim
        have hsum : Tendsto (fun k ↦ dist (a_seq k) (u k) + dist (u k) z) atTop (nhds 0) := by
          simpa using h1.add h2
        exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ dist_triangle (a_seq k) (u k) z) hsum
      have ha_tail : Tendsto (fun k ↦ a_seq (k + N₀)) atTop (nhds z) :=
        ha_lim.comp (tendsto_add_atTop_nat N₀)
      exact Or.inl (hA.mem_of_tendsto ha_tail
        (Eventually.of_forall fun k ↦ ha_seq_mem (k + N₀) (by omega)))

/-- Paper definition of a planar star (`main.tex:399-403`): countable union of convex arcs
sharing only the center `c`, with `diam(B_j) → 0`. -/
def IsStar (c : Plane) (S : Set Plane) (B : ℕ → Set Plane) : Prop :=
  S = (⋃ j, B j) ∧
    (∀ j, IsArcSubset (B j) ∧ c ∈ subEndPoints (B j)) ∧
    (∀ j k, j ≠ k → B j ∩ B k = {c}) ∧
    Tendsto (fun j ↦ Metric.diam (B j)) atTop (nhds 0)

lemma isStar_def (c : Plane) (S : Set Plane) (B : ℕ → Set Plane) :
    IsStar c S B = (S = (⋃ j, B j) ∧
      (∀ j, IsArcSubset (B j) ∧ c ∈ subEndPoints (B j)) ∧
      (∀ j k, j ≠ k → B j ∩ B k = {c}) ∧
      Tendsto (fun j ↦ Metric.diam (B j)) atTop (nhds 0)) := by
  unfold IsStar; rfl

/-- The countable star `⋃ n, (beamAt p n).segment` centered at `starCenter p`. -/
noncomputable def starSet (p : List (ℕ × ℕ)) : Set Plane :=
  ⋃ n : ℕ, (beamAt p n).segment

lemma starSet_def (p : List (ℕ × ℕ)) :
    starSet p = ⋃ n : ℕ, (beamAt p n).segment := by
  unfold starSet; rfl

@[simp, grind =]
lemma mem_starSet_iff {p : List (ℕ × ℕ)} {z : Plane} :
    z ∈ starSet p ↔ ∃ n : ℕ, z ∈ (beamAt p n).segment := by
  rw [starSet_def, mem_iUnion]

lemma starCenter_mem_starSet (p : List (ℕ × ℕ)) : starCenter p ∈ starSet p :=
  mem_starSet_iff.mpr ⟨0, starCenter_mem_beamAt_segment p 0⟩

lemma starSet_subset_starCone (p : List (ℕ × ℕ)) : starSet p ⊆ starCone p := by
  rintro z hz
  obtain ⟨n, hn⟩ := mem_starSet_iff.mp hz
  exact beamAt_segment_subset_starCone p n hn

lemma isStar_starSet (p : List (ℕ × ℕ)) :
    IsStar (starCenter p) (starSet p) (fun n ↦ (beamAt p n).segment) := by
  refine ⟨starSet_def p, fun j ↦ ?_, fun j k hjk ↦ beamAt_segment_inter p hjk, ?_⟩
  · have harc := (beamAt p j).isArcBetween_segment
    refine ⟨harc.isArcSubset, ?_⟩
    rw [harc.subEndPoints_eq, (beamAt p j).point_zero, beamAt_base_eq_starCenter p j]
    exact mem_insert _ _
  · have htend0 : Tendsto (fun n : ℕ ↦
        8 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p + n)) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun n : ℕ ↦
          (8 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p)) * (1 / 2 : ℝ) ^ n)
          atTop (nhds ((8 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p)) * 0)) :=
        tendsto_const_nhds.mul hpow
      rw [mul_zero] at hmul
      refine hmul.congr fun n ↦ ?_
      rw [pow_add]
      ring
    refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun n ↦ ?_) htend0
    exact (Metric.diam_mono (beamAt p n).segment_subset_cone
      (beamAt p n).isCompact_cone.isBounded).trans (beamAt_cone_diam_le p n)

lemma isClosed_starSet (p : List (ℕ × ℕ)) : IsClosed (starSet p) := by
  have heq : starSet p = ({starCenter p} : Set Plane) ∪ ⋃ n : ℕ, (beamAt p n).segment := by
    ext z
    simp only [mem_starSet_iff, mem_union, mem_singleton_iff, mem_iUnion]
    exact ⟨fun h ↦ Or.inr h,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ ⟨0, starCenter_mem_beamAt_segment p 0⟩) id⟩
  rw [heq]
  have hr : Tendsto (fun n : ℕ ↦ 2 * (beamAt p n).len) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ ↦
        (4 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p)) * (1 / 2 : ℝ) ^ n)
        atTop (nhds ((4 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p)) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    have h4 : Tendsto (fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p + n))
        atTop (nhds 0) :=
      hmul.congr fun n ↦ by rw [mul_assoc, ← pow_add]
    exact squeeze_zero (fun n ↦ mul_nonneg (by norm_num) (beamAt p n).len_pos.le)
      (fun n ↦ by have hl := beamAt_len_le p n; linarith) h4
  refine isClosed_union_of_dist_tendsto isClosed_singleton (fun n ↦ (beamAt p n).isClosed_segment)
    hr fun n z hz ↦ ?_
  refine ⟨starCenter p, rfl, ?_⟩
  rw [← beamAt_base_eq_starCenter p n]
  exact Metric.mem_closedBall.mp ((beamAt p n).cone_subset_closedBall
    ((beamAt p n).segment_subset_cone hz))

lemma isCompact_starSet (p : List (ℕ × ℕ)) : IsCompact (starSet p) :=
  (starCone_isCompact p).of_isClosed_subset (isClosed_starSet p) (starSet_subset_starCone p)

lemma isConnected_starSet (p : List (ℕ × ℕ)) : IsConnected (starSet p) := by
  refine ⟨⟨starCenter p, starCenter_mem_starSet p⟩, ?_⟩
  refine isPreconnected_iUnion ⟨starCenter p, mem_iInter.mpr (starCenter_mem_beamAt_segment p)⟩
    fun n ↦ (beamAt p n).isArcBetween_segment.isContinuum.isConnected.isPreconnected

/-- Finite-stage sets $D_d$ (`DLevel 1 = D_1`, `DLevel 2 = D_2`, `DLevel 3 = D_3`, ...). -/
noncomputable def DLevel : ℕ → Set Plane
  | 0 => {0}
  | d + 1 => DLevel d ∪ ⋃ (p : List (ℕ × ℕ)), ⋃ (_ : p.length = d), starSet p

lemma DLevel_zero : DLevel 0 = {0} := by unfold DLevel; rfl

lemma DLevel_succ (d : ℕ) :
    DLevel (d + 1) = DLevel d ∪ ⋃ (p : List (ℕ × ℕ)), ⋃ (_ : p.length = d), starSet p := by
  simp [DLevel]

lemma DLevel_one : DLevel 1 = starSet [] := by
  rw [DLevel_succ, DLevel_zero]
  ext z
  simp only [mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
  constructor
  · rintro (rfl | ⟨p, hp, hzp⟩)
    · exact starCenter_nil ▸ starCenter_mem_starSet []
    · rw [List.length_eq_zero_iff] at hp; exact hp ▸ hzp
  · intro hz
    exact Or.inr ⟨[], rfl, hz⟩

lemma DLevel_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : DLevel d₁ ⊆ DLevel d₂ := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (by rw [DLevel_succ]; exact subset_union_left)

lemma mem_DLevel_iff {d : ℕ} {z : Plane} :
    z ∈ DLevel d ↔ (d = 0 ∧ z = 0) ∨ ∃ p : List (ℕ × ℕ), p.length < d ∧ z ∈ starSet p := by
  induction d with
  | zero =>
    rw [DLevel_zero]
    simp [mem_singleton_iff]
  | succ d ih =>
    rw [DLevel_succ, mem_union, ih]
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨p, hp, hzp⟩) | ⟨p, hp, hzp⟩)
      · exact Or.inr ⟨[], Nat.zero_lt_succ 0, starCenter_nil ▸ starCenter_mem_starSet []⟩
      · exact Or.inr ⟨p, Nat.lt_succ_of_lt hp, hzp⟩
      · exact Or.inr ⟨p, by omega, hzp⟩
    · rintro (⟨h0, _⟩ | ⟨p, hp, hzp⟩)
      · exact absurd h0 (Nat.succ_ne_zero d)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
        · exact Or.inl (Or.inr ⟨p, hlt, hzp⟩)
        · exact Or.inr ⟨p, heq, hzp⟩

/-- Countable union $\bigcup_{n=1}^\infty D_n$. -/
noncomputable def DUnionSet : Set Plane := ⋃ p : List (ℕ × ℕ), starSet p

lemma DUnionSet_def : DUnionSet = ⋃ p : List (ℕ × ℕ), starSet p := by
  unfold DUnionSet; rfl

@[simp, grind =]
lemma mem_DUnionSet_iff {z : Plane} :
    z ∈ DUnionSet ↔ ∃ (p : List (ℕ × ℕ)) (n : ℕ), z ∈ (beamAt p n).segment := by
  rw [DUnionSet_def, mem_iUnion]
  simp only [mem_starSet_iff]

lemma starSet_subset_DUnionSet (p : List (ℕ × ℕ)) : starSet p ⊆ DUnionSet :=
  subset_iUnion starSet p

lemma beamAt_segment_subset_DUnionSet (p : List (ℕ × ℕ)) (n : ℕ) :
    (beamAt p n).segment ⊆ DUnionSet :=
  (subset_iUnion (fun m ↦ (beamAt p m).segment) n).trans (starSet_subset_DUnionSet p)

lemma starCenter_mem_DUnionSet (p : List (ℕ × ℕ)) : starCenter p ∈ DUnionSet :=
  starSet_subset_DUnionSet p (starCenter_mem_starSet p)

lemma DUnionSet_eq_iUnion_DLevel : DUnionSet = ⋃ d : ℕ, DLevel (d + 1) := by
  ext z
  simp only [mem_iUnion, mem_DLevel_iff, Nat.succ_ne_zero, false_and, false_or]
  constructor
  · intro hz
    rw [DUnionSet_def, mem_iUnion] at hz
    obtain ⟨p, hzp⟩ := hz
    exact ⟨p.length, p, Nat.lt_succ_self _, hzp⟩
  · rintro ⟨_, p, _, hzp⟩
    exact starSet_subset_DUnionSet p hzp

/-- Ambient planar set $D_\infty = \cl_{\mathbb{R}^2}(\bigcup_{n=1}^\infty D_n)$. -/
noncomputable def DInftySet : Set Plane := closure DUnionSet

lemma DInftySet_def : DInftySet = closure DUnionSet := by
  unfold DInftySet; rfl

/-- Wazewski's universal dendrite $D_\infty$ as a compact subspace of $\mathbb{R}^2$. -/
abbrev DInfty : Type := ↥DInftySet

lemma DUnionSet_subset_DInftySet : DUnionSet ⊆ DInftySet :=
  subset_closure

lemma DUnionSet_subset_closedBall : DUnionSet ⊆ Metric.closedBall 0 2 := by
  rintro z hz
  obtain ⟨p, n, hzp⟩ := mem_DUnionSet_iff.mp hz
  have hz1 : z ∈ starCone p := beamAt_segment_subset_starCone p n hzp
  have hz2 : z ∈ starCone ([] ++ p) := by simpa using hz1
  exact starCone_nil ▸ starCone_append_subset [] p hz2

lemma DInftySet_subset_closedBall : DInftySet ⊆ Metric.closedBall 0 2 :=
  closure_minimal DUnionSet_subset_closedBall Metric.isClosed_closedBall

lemma isClosed_DInftySet : IsClosed DInftySet := by
  rw [DInftySet_def]; exact isClosed_closure

lemma isCompact_DInftySet : IsCompact DInftySet :=
  (isCompact_closedBall 0 2).of_isClosed_subset isClosed_DInftySet DInftySet_subset_closedBall

instance instCompactSpaceDInfty : CompactSpace DInfty :=
  isCompact_iff_compactSpace.mp isCompact_DInftySet

lemma zero_mem_DInftySet : (0 : Plane) ∈ DInftySet :=
  DUnionSet_subset_DInftySet (starCenter_nil ▸ starCenter_mem_DUnionSet [])

lemma neg_one_zero_mem_DInftySet : vec2 (-1) 0 ∈ DInftySet := by
  refine DUnionSet_subset_DInftySet (beamAt_segment_subset_DUnionSet [] 0 ?_)
  rw [beamAt_nil, rootBeam_zero_segment, mem_ofPred_eq]
  simp

instance instNontrivialDInfty : Nontrivial DInfty :=
  ⟨⟨⟨0, zero_mem_DInftySet⟩, ⟨vec2 (-1) 0, neg_one_zero_mem_DInftySet⟩, fun h ↦ by
    have h0 := congrArg (fun x : DInfty ↦ (x.1 : Plane) 0) h
    simp at h0⟩⟩

end ClosedUnionAndStars

end Papers.arxiv_2502_02778
