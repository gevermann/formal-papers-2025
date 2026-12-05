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

public import Papers.arxiv_2502_02778.ExampleStars

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Protective Cone Separation, Open Cones, and Branch Connectedness in $D_\infty$

This module establishes the topological separation properties of the protective cones `starCone p`
and `(beamAt p n).cone` inside `DInfty`:

- `Papers.arxiv_2502_02778.closure_DUnionSet_sdiff_starCone_inter` and
  `Papers.arxiv_2502_02778.closure_DUnionSet_sdiff_beamCone_inter`: points outside a cone only
  accumulate on it at its base star center.
- `Papers.arxiv_2502_02778.isOpen_DInfty_starCone_sdiff` and
  `Papers.arxiv_2502_02778.isOpen_DInfty_beamCone_sdiff`: punctured cones are open in `DInfty`.
- `Papers.arxiv_2502_02778.isConnected_DInfty_inter_starCone` and
  `Papers.arxiv_2502_02778.isConnected_DInfty_inter_beamCone`: every cone intersection is
  connected in `DInfty`.
- `Papers.arxiv_2502_02778.mem_DInftySet_inter_starCone_branch`: branching off finite stars.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Section 4 cone openness, connectedness, and branching (`main.tex:421-516`):
  `Papers.arxiv_2502_02778.closure_DUnionSet_sdiff_starCone_inter`,
  `Papers.arxiv_2502_02778.isOpen_DInfty_starCone_sdiff`,
  `Papers.arxiv_2502_02778.isConnected_DInfty_inter_starCone`,
  `Papers.arxiv_2502_02778.mem_DInftySet_inter_starCone_branch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section ConeSeparation

private lemma DUnionSet_inter_starCone_mem (p : List (ℕ × ℕ)) {z : Plane}
    (hz : z ∈ DUnionSet ∩ starCone p) :
    z ∈ starSet p ∨ ∃ n i : ℕ, z ∈ DUnionSet ∩ starCone (p ++ [(n, i)]) := by
  obtain ⟨hzD, hzp⟩ := hz
  obtain ⟨q, m, hqm⟩ := mem_DUnionSet_iff.mp hzD
  by_cases hpq : p <+: q
  · obtain ⟨r, rfl⟩ := hpq
    cases r with
    | nil => exact Or.inl (mem_starSet_iff.mpr ⟨m, by simpa using hqm⟩)
    | cons a r' =>
      refine Or.inr ⟨a.1, a.2, hzD, ?_⟩
      have h1 : z ∈ starCone ((p ++ [a]) ++ r') := by
        simpa [List.append_assoc] using beamAt_segment_subset_starCone (p ++ a :: r') m hqm
      have h2 := starCone_append_subset (p ++ [a]) r' h1
      simpa [Prod.eta] using h2
  · by_cases hqp : q <+: p
    · obtain ⟨r, rfl⟩ := hqp
      cases r with
      | nil => exact Or.inl (mem_starSet_iff.mpr ⟨m, by rw [List.append_nil]; exact hqm⟩)
      | cons hd tl =>
        by_cases hcond : hd.1 = m ∧ tl = []
        · rcases hcond with ⟨h1, rfl⟩
          have hinter := starCone_inter_beamAt_segment_eq_singleton q hd.1 hd.2
          have hhd : hd = (hd.1, hd.2) := Prod.eta hd
          have hz_eq : z = starCenter (q ++ [hd]) :=
            mem_singleton_iff.mp (hhd ▸ (hinter ▸ ⟨hhd.symm ▸ hzp, h1 ▸ hqm⟩))
          exact Or.inl (hz_eq ▸ starCenter_mem_starSet (q ++ [hd]))
        · have hcond' : hd.1 ≠ m ∨ tl ≠ [] := by
            by_cases h1 : hd.1 = m
            · exact Or.inr fun htl ↦ hcond ⟨h1, htl⟩
            · exact Or.inl h1
          exact absurd hqm (disjoint_left.mp (starCone_disjoint_beamAt_segment_of q m hcond') hzp)
    · exact absurd (beamAt_segment_subset_starCone q m hqm)
        (disjoint_left.mp (starCone_disjoint_of_incomparable hpq hqp) hzp)

private lemma isClosed_union_beamCone_ne (p : List (ℕ × ℕ)) (n₀ : ℕ) :
    IsClosed (({starCenter p} : Set Plane) ∪
      ⋃ (n : ℕ), ⋃ (_ : n ≠ n₀), (beamAt p n).cone) := by
  have heq : (({starCenter p} : Set Plane) ∪
      ⋃ (n : ℕ), ⋃ (_ : n ≠ n₀), (beamAt p n).cone) =
      ({starCenter p} : Set Plane) ∪
        ⋃ n : ℕ, (if n ≠ n₀ then (beamAt p n).cone else {starCenter p}) := by
    ext z
    simp only [mem_union, mem_singleton_iff, mem_iUnion]
    constructor
    · rintro (rfl | ⟨n, hn, hzn⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨n, by split_ifs; exact hzn⟩
    · rintro (rfl | ⟨n, hzn⟩)
      · exact Or.inl rfl
      · by_cases hn : n ≠ n₀
        · split_ifs at hzn
          exact Or.inr ⟨n, hn, hzn⟩
        · split_ifs at hzn
          rw [mem_singleton_iff] at hzn
          exact Or.inl hzn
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
  refine isClosed_union_of_dist_tendsto isClosed_singleton
    (fun n ↦ by split_ifs <;> [exact (beamAt p n).isClosed_cone; exact isClosed_singleton])
    hr fun n z hz ↦ ?_
  by_cases hn : n ≠ n₀
  · split_ifs at hz
    refine ⟨starCenter p, rfl, ?_⟩
    rw [← beamAt_base_eq_starCenter p n]
    exact Metric.mem_closedBall.mp ((beamAt p n).cone_subset_closedBall hz)
  · split_ifs at hz
    rw [mem_singleton_iff] at hz
    have hpos := (beamAt p n).len_pos
    exact ⟨starCenter p, rfl, by rw [hz, dist_self]; positivity⟩

private lemma isClosed_union_childSector_ne (p : List (ℕ × ℕ)) (n₀ i₀ : ℕ) :
    IsClosed ((beamAt p n₀).segment ∪
      ⋃ (i : ℕ), ⋃ (_ : i ≠ i₀), starCone (p ++ [(n₀, i)])) := by
  have heq : ((beamAt p n₀).segment ∪
      ⋃ (i : ℕ), ⋃ (_ : i ≠ i₀), starCone (p ++ [(n₀, i)])) =
      (beamAt p n₀).segment ∪
        ⋃ i : ℕ, (if i ≠ i₀ then starCone (p ++ [(n₀, i)])
          else {(beamAt p n₀).childCenter i}) := by
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hz | ⟨i, hi, hzi⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨i, by split_ifs; exact hzi⟩
    · rintro (hz | ⟨i, hzi⟩)
      · exact Or.inl hz
      · by_cases hi : i ≠ i₀
        · split_ifs at hzi
          exact Or.inr ⟨i, hi, hzi⟩
        · split_ifs at hzi
          rw [mem_singleton_iff] at hzi
          exact Or.inl (hzi ▸ (beamAt p n₀).childCenter_mem_segment i)
  rw [heq]
  have hr : Tendsto (fun i : ℕ ↦ 2 * (beamAt p n₀).childRad i) atTop (nhds 0) := by
    have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun i : ℕ ↦ ((1 / 4 : ℝ) * (beamAt p n₀).len) * (1 / 2 : ℝ) ^ i)
        atTop (nhds (((1 / 4 : ℝ) * (beamAt p n₀).len) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    refine squeeze_zero (fun i ↦ mul_nonneg (by norm_num) ((beamAt p n₀).childRad_pos i).le)
      (fun i ↦ ?_) hmul
    have hr1 := (beamAt p n₀).childRad_le_half_pow i
    linarith
  refine isClosed_union_of_dist_tendsto (beamAt p n₀).isClosed_segment
    (fun i ↦ by
      split_ifs <;> [exact starCone_isClosed (p ++ [(n₀, i)]); exact isClosed_singleton])
    hr fun i z hz ↦ ?_
  by_cases hi : i ≠ i₀
  · split_ifs at hz
    rw [starCone_append_singleton] at hz
    refine ⟨(beamAt p n₀).childCenter i, (beamAt p n₀).childCenter_mem_segment i, ?_⟩
    have hcb := ((beamAt p n₀).childSector i).cone_subset_closedBall hz
    rw [Beam.childSector_base, Beam.childSector_len] at hcb
    exact Metric.mem_closedBall.mp hcb
  · split_ifs at hz
    rw [mem_singleton_iff] at hz
    have hpos := (beamAt p n₀).childRad_pos i
    exact ⟨(beamAt p n₀).childCenter i, (beamAt p n₀).childCenter_mem_segment i,
      by rw [hz, dist_self]; positivity⟩

/-- Key separation lemma: `DUnionSet \ starCone p` only accumulates on `starCone p` at
`starCenter p`. -/
theorem closure_DUnionSet_sdiff_starCone_inter (p : List (ℕ × ℕ)) :
    closure (DUnionSet \ starCone p) ∩ starCone p ⊆ {starCenter p} := by
  induction p using List.reverseRecOn with
  | nil =>
    have hdiff : DUnionSet \ starCone [] = ∅ := by
      rw [Set.sdiff_eq_empty, starCone_nil]
      exact DUnionSet_subset_closedBall
    simp [hdiff]
  | append_singleton q a ih =>
    rcases a with ⟨n₀, i₀⟩
    have hsplit : DUnionSet \ starCone (q ++ [(n₀, i₀)]) =
        (DUnionSet \ starCone q) ∪ ((DUnionSet ∩ starCone q) \ starCone (q ++ [(n₀, i₀)])) := by
      ext z
      simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
      by_cases hz : z ∈ starCone q
      · tauto
      · have hnot : z ∉ starCone (q ++ [(n₀, i₀)]) :=
          fun h ↦ hz (starCone_append_subset q [(n₀, i₀)] h)
        tauto
    rw [hsplit, closure_union, union_inter_distrib_right]
    refine union_subset ?_ ?_
    · have hsub1 : closure (DUnionSet \ starCone q) ∩ starCone (q ++ [(n₀, i₀)]) ⊆
          closure (DUnionSet \ starCone q) ∩ starCone q :=
        inter_subset_inter_right _ (starCone_append_subset q [(n₀, i₀)])
      intro z hz
      have hz_eq : z = starCenter q := mem_singleton_iff.mp (ih (hsub1 hz))
      exact absurd (hz_eq ▸ hz.2) (starCenter_notMem_starCone_append q (n₀, i₀) [])
    · let K₁ : Set Plane := ({starCenter q} : Set Plane) ∪
          ⋃ (n : ℕ), ⋃ (_ : n ≠ n₀), (beamAt q n).cone
      let K₂ : Set Plane := (beamAt q n₀).segment ∪
          ⋃ (i : ℕ), ⋃ (_ : i ≠ i₀), starCone (q ++ [(n₀, i)])
      have hsub2 : (DUnionSet ∩ starCone q) \ starCone (q ++ [(n₀, i₀)]) ⊆ K₁ ∪ K₂ := by
        rintro z ⟨hz_int, hz_not⟩
        rcases DUnionSet_inter_starCone_mem q hz_int with hstar | ⟨n, i, _, hsc⟩
        · obtain ⟨n, hseg⟩ := mem_starSet_iff.mp hstar
          by_cases hn : n = n₀
          · exact Or.inr (Or.inl (hn ▸ hseg))
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn,
              (beamAt q n).segment_subset_cone hseg⟩⟩))
        · by_cases hn : n = n₀
          · subst hn
            have hi : i ≠ i₀ := fun hi_eq ↦ hz_not (hi_eq ▸ hsc)
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hsc⟩⟩))
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn,
              starCone_cons_subset_cone q n i hsc⟩⟩))
      have hcl_sub : closure ((DUnionSet ∩ starCone q) \ starCone (q ++ [(n₀, i₀)])) ⊆
          K₁ ∪ K₂ :=
        closure_minimal hsub2 ((isClosed_union_beamCone_ne q n₀).union
          (isClosed_union_childSector_ne q n₀ i₀))
      intro z ⟨hz_cl, hz_sc⟩
      rcases hcl_sub hz_cl with hzK₁ | hzK₂
      · rcases hzK₁ with hzq | hz_beam
        · exact absurd ((mem_singleton_iff.mp hzq) ▸ hz_sc)
            (starCenter_notMem_starCone_append q (n₀, i₀) [])
        · obtain ⟨n, hz_cone⟩ := mem_iUnion.mp hz_beam
          obtain ⟨hn', hz_cone⟩ := mem_iUnion.mp hz_cone
          exact absurd hz_sc (disjoint_left.mp
            (beamAt_cone_disjoint_starCone_append q hn') hz_cone)
      · rcases hzK₂ with hz_seg | hz_sc2
        · have hinter := starCone_inter_beamAt_segment_eq_singleton q n₀ i₀
          exact hinter ▸ ⟨hz_sc, hz_seg⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hz_sc2
          obtain ⟨hi', hzi⟩ := mem_iUnion.mp hi
          rw [starCone_append_singleton] at hz_sc hzi
          exact absurd hzi (disjoint_left.mp
            ((beamAt q n₀).childSector_cone_disjoint hi'.symm) hz_sc)

/-- Beam cone separation lemma: `DUnionSet \ (beamAt p n).cone` only accumulates on
`(beamAt p n).cone` at `starCenter p`. -/
theorem closure_DUnionSet_sdiff_beamCone_inter (p : List (ℕ × ℕ)) (n₀ : ℕ) :
    closure (DUnionSet \ (beamAt p n₀).cone) ∩ (beamAt p n₀).cone ⊆ {starCenter p} := by
  have hsplit : DUnionSet \ (beamAt p n₀).cone =
      (DUnionSet \ starCone p) ∪ ((DUnionSet ∩ starCone p) \ (beamAt p n₀).cone) := by
    ext z
    simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
    by_cases hz : z ∈ starCone p
    · tauto
    · have hnot : z ∉ (beamAt p n₀).cone := fun h ↦ hz (beamAt_cone_subset_starCone p n₀ h)
      tauto
  rw [hsplit, closure_union, union_inter_distrib_right]
  refine union_subset ?_ ?_
  · exact (inter_subset_inter_right _ (beamAt_cone_subset_starCone p n₀)).trans
      (closure_DUnionSet_sdiff_starCone_inter p)
  · let K₁ : Set Plane := ({starCenter p} : Set Plane) ∪
        ⋃ (n : ℕ), ⋃ (_ : n ≠ n₀), (beamAt p n).cone
    have hsub : (DUnionSet ∩ starCone p) \ (beamAt p n₀).cone ⊆ K₁ := by
      rintro z ⟨hz_int, hz_not⟩
      rcases DUnionSet_inter_starCone_mem p hz_int with hstar | ⟨n, i, _, hsc⟩
      · obtain ⟨n, hseg⟩ := mem_starSet_iff.mp hstar
        have hn : n ≠ n₀ := fun h ↦ hz_not ((beamAt p n₀).segment_subset_cone (h ▸ hseg))
        exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn,
          (beamAt p n).segment_subset_cone hseg⟩⟩)
      · have hn : n ≠ n₀ := fun h ↦ hz_not (starCone_cons_subset_cone p n i hsc |> (h ▸ ·))
        exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn,
          starCone_cons_subset_cone p n i hsc⟩⟩)
    have hcl_sub := closure_minimal hsub (isClosed_union_beamCone_ne p n₀)
    intro z ⟨hz_cl, hz_cone⟩
    rcases hcl_sub hz_cl with hzp | hz_other
    · exact hzp
    · obtain ⟨n, hz_other⟩ := mem_iUnion.mp hz_other
      obtain ⟨hn, hzn⟩ := mem_iUnion.mp hz_other
      exact beamAt_cone_inter p hn ▸ ⟨hzn, hz_cone⟩

lemma closure_DUnionSet_inter_starCone (p : List (ℕ × ℕ)) :
    closure (DUnionSet ∩ starCone p) = DInftySet ∩ starCone p := by
  rw [DInftySet_def]
  refine Subset.antisymm
    (subset_inter (closure_mono inter_subset_left)
      (closure_minimal inter_subset_right (starCone_isClosed p))) ?_
  intro z ⟨hzD, hzp⟩
  have hcov : closure DUnionSet =
      closure (DUnionSet ∩ starCone p) ∪ closure (DUnionSet \ starCone p) := by
    rw [← closure_union]
    congr 1
    ext w
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    by_cases hw : w ∈ starCone p <;> tauto
  rw [hcov] at hzD
  rcases hzD with hz_in | hz_out
  · exact hz_in
  · have hz_eq : z = starCenter p :=
      mem_singleton_iff.mp (closure_DUnionSet_sdiff_starCone_inter p ⟨hz_out, hzp⟩)
    exact hz_eq ▸ subset_closure ⟨starCenter_mem_DUnionSet p, starCenter_mem_starCone p⟩

lemma closure_DUnionSet_inter_beamCone (p : List (ℕ × ℕ)) (n : ℕ) :
    closure (DUnionSet ∩ (beamAt p n).cone) = DInftySet ∩ (beamAt p n).cone := by
  rw [DInftySet_def]
  refine Subset.antisymm
    (subset_inter (closure_mono inter_subset_left)
      (closure_minimal inter_subset_right (beamAt p n).isClosed_cone)) ?_
  intro z ⟨hzD, hzp⟩
  have hcov : closure DUnionSet =
      closure (DUnionSet ∩ (beamAt p n).cone) ∪ closure (DUnionSet \ (beamAt p n).cone) := by
    rw [← closure_union]
    congr 1
    ext w
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    by_cases hw : w ∈ (beamAt p n).cone <;> tauto
  rw [hcov] at hzD
  rcases hzD with hz_in | hz_out
  · exact hz_in
  · have hz_eq : z = starCenter p :=
      mem_singleton_iff.mp (closure_DUnionSet_sdiff_beamCone_inter p n ⟨hz_out, hzp⟩)
    have hmem : starCenter p ∈ (beamAt p n).cone :=
      (beamAt p n).segment_subset_cone (starCenter_mem_beamAt_segment p n)
    exact hz_eq ▸ subset_closure ⟨starCenter_mem_DUnionSet p, hmem⟩

lemma isOpen_DInfty_starCone_sdiff (p : List (ℕ × ℕ)) :
    IsOpen {x : DInfty | (x.1 : Plane) ∈ starCone p \ {starCenter p}} := by
  have hcompl : ({x : DInfty | (x.1 : Plane) ∈ starCone p \ {starCenter p}} : Set DInfty)ᶜ =
      Subtype.val ⁻¹' (closure (DUnionSet \ starCone p) ∪ {starCenter p}) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_preimage,
      mem_union, not_and, not_not]
    constructor
    · intro hx
      by_cases hxp : x.1 ∈ starCone p
      · exact Or.inr (hx hxp)
      · have hcov : DInftySet =
            closure (DUnionSet ∩ starCone p) ∪ closure (DUnionSet \ starCone p) := by
          rw [DInftySet_def, ← closure_union]
          congr 1
          ext w
          simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
          by_cases hw : w ∈ starCone p <;> tauto
        have hxD' := (Set.ext_iff.mp hcov x.1).mp x.2
        rw [mem_union, closure_DUnionSet_inter_starCone] at hxD'
        rcases hxD' with hx_in | hx_out
        · exact absurd hx_in.2 hxp
        · exact Or.inl hx_out
    · rintro (hx_out | hx_ctr) hxp
      · exact mem_singleton_iff.mp (closure_DUnionSet_sdiff_starCone_inter p ⟨hx_out, hxp⟩)
      · exact hx_ctr
  rw [← isClosed_compl_iff, hcompl]
  exact (isClosed_closure.union isClosed_singleton).preimage continuous_subtype_val

lemma isOpen_DInfty_beamCone_sdiff (p : List (ℕ × ℕ)) (n : ℕ) :
    IsOpen {x : DInfty | (x.1 : Plane) ∈ (beamAt p n).cone \ {starCenter p}} := by
  have hcompl :
      ({x : DInfty | (x.1 : Plane) ∈ (beamAt p n).cone \ {starCenter p}} : Set DInfty)ᶜ =
        Subtype.val ⁻¹' (closure (DUnionSet \ (beamAt p n).cone) ∪ {starCenter p}) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_preimage,
      mem_union, not_and, not_not]
    constructor
    · intro hx
      by_cases hxp : x.1 ∈ (beamAt p n).cone
      · exact Or.inr (hx hxp)
      · have hcov : DInftySet =
            closure (DUnionSet ∩ (beamAt p n).cone) ∪
              closure (DUnionSet \ (beamAt p n).cone) := by
          rw [DInftySet_def, ← closure_union]
          congr 1
          ext w
          simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
          by_cases hw : w ∈ (beamAt p n).cone <;> tauto
        have hxD' := (Set.ext_iff.mp hcov x.1).mp x.2
        rw [mem_union, closure_DUnionSet_inter_beamCone] at hxD'
        rcases hxD' with hx_in | hx_out
        · exact absurd hx_in.2 hxp
        · exact Or.inl hx_out
    · rintro (hx_out | hx_ctr) hxp
      · exact mem_singleton_iff.mp (closure_DUnionSet_sdiff_beamCone_inter p n ⟨hx_out, hxp⟩)
      · exact hx_ctr
  rw [← isClosed_compl_iff, hcompl]
  exact (isClosed_closure.union isClosed_singleton).preimage continuous_subtype_val

private lemma isPreconnected_DUnionSet_inter_starCone (p : List (ℕ × ℕ)) :
    IsPreconnected (DUnionSet ∩ starCone p) := by
  refine isPreconnected_of_forall (starCenter p) fun z hz ↦ ?_
  obtain ⟨hzD, hzp⟩ := hz
  obtain ⟨q, m, hzm⟩ := mem_DUnionSet_iff.mp hzD
  by_cases hpq : p <+: q
  · obtain ⟨r, rfl⟩ := hpq
    suffices hrec : ∀ (r : List (ℕ × ℕ)) (m : ℕ) {w : Plane}, w ∈ (beamAt (p ++ r) m).segment →
        ∃ t : Set Plane, t ⊆ DUnionSet ∩ starCone p ∧ starCenter p ∈ t ∧ w ∈ t ∧
          IsPreconnected t from hrec r m hzm
    intro r
    induction r using List.reverseRecOn with
    | nil =>
      intro m w hw
      rw [List.append_nil] at hw
      refine ⟨(beamAt p m).segment, subset_inter (beamAt_segment_subset_DUnionSet p m)
        (beamAt_segment_subset_starCone p m), starCenter_mem_beamAt_segment p m, hw, ?_⟩
      exact (beamAt p m).isArcBetween_segment.isContinuum.isConnected.isPreconnected
    | append_singleton r' a ih =>
      intro m w hw
      have hctr_mem : starCenter (p ++ (r' ++ [a])) ∈ (beamAt (p ++ r') a.1).segment := by
        rw [← List.append_assoc, starCenter_append_singleton]
        exact (beamAt (p ++ r') a.1).childCenter_mem_segment a.2
      obtain ⟨t₁, ht₁_sub, ht₁_ctr, ht₁_end, ht₁_conn⟩ := ih a.1 hctr_mem
      let t₂ : Set Plane := (beamAt (p ++ (r' ++ [a])) m).segment
      have ht₂_sub : t₂ ⊆ DUnionSet ∩ starCone p := by
        refine subset_inter (beamAt_segment_subset_DUnionSet _ m) ?_
        exact (beamAt_segment_subset_starCone _ m).trans (starCone_append_subset p (r' ++ [a]))
      have ht₂_ctr : starCenter (p ++ (r' ++ [a])) ∈ t₂ := starCenter_mem_beamAt_segment _ m
      have ht₂_conn : IsPreconnected t₂ :=
        (beamAt (p ++ (r' ++ [a])) m).isArcBetween_segment.isContinuum.isConnected.isPreconnected
      exact ⟨t₁ ∪ t₂, union_subset ht₁_sub ht₂_sub, Or.inl ht₁_ctr, Or.inr hw,
        ht₁_conn.union' ⟨starCenter (p ++ (r' ++ [a])), ht₁_end, ht₂_ctr⟩ ht₂_conn⟩
  · by_cases hqp : q <+: p
    · obtain ⟨r, rfl⟩ := hqp
      cases r with
      | nil => exact absurd (by rw [List.append_nil]) hpq
      | cons hd tl =>
        by_cases hcond : hd.1 = m ∧ tl = []
        · rcases hcond with ⟨h1, rfl⟩
          have hinter := starCone_inter_beamAt_segment_eq_singleton q hd.1 hd.2
          have hhd : hd = (hd.1, hd.2) := Prod.eta hd
          have hz_eq : z = starCenter (q ++ [hd]) :=
            mem_singleton_iff.mp (hhd ▸ (hinter ▸ ⟨hhd.symm ▸ hzp, h1 ▸ hzm⟩))
          refine ⟨(beamAt (q ++ [hd]) 0).segment,
            subset_inter (beamAt_segment_subset_DUnionSet _ 0)
              (beamAt_segment_subset_starCone _ 0),
            starCenter_mem_beamAt_segment _ 0,
            hz_eq ▸ starCenter_mem_beamAt_segment _ 0, ?_⟩
          exact (beamAt (q ++ [hd]) 0).isArcBetween_segment.isContinuum.isConnected.isPreconnected
        · have hcond' : hd.1 ≠ m ∨ tl ≠ [] := by
            by_cases h1 : hd.1 = m
            · exact Or.inr fun htl ↦ hcond ⟨h1, htl⟩
            · exact Or.inl h1
          exact absurd hzm (disjoint_left.mp (starCone_disjoint_beamAt_segment_of q m hcond') hzp)
    · exact absurd (beamAt_segment_subset_starCone q m hzm)
        (disjoint_left.mp (starCone_disjoint_of_incomparable hpq hqp) hzp)

lemma isConnected_DInfty_inter_starCone (p : List (ℕ × ℕ)) :
    IsConnected (DInftySet ∩ starCone p) := by
  rw [← closure_DUnionSet_inter_starCone p]
  exact IsConnected.closure ⟨⟨starCenter p, starCenter_mem_DUnionSet p,
    starCenter_mem_starCone p⟩, isPreconnected_DUnionSet_inter_starCone p⟩

lemma isConnected_DInfty_inter_beamCone (p : List (ℕ × ℕ)) (n : ℕ) :
    IsConnected (DInftySet ∩ (beamAt p n).cone) := by
  rw [← closure_DUnionSet_inter_beamCone p n]
  refine IsConnected.closure ⟨⟨starCenter p, starCenter_mem_DUnionSet p,
    (beamAt p n).segment_subset_cone (starCenter_mem_beamAt_segment p n)⟩, ?_⟩
  have heq : DUnionSet ∩ (beamAt p n).cone =
      ⋃ i : ℕ, ((beamAt p n).segment ∪ (DUnionSet ∩ starCone (p ++ [(n, i)]))) := by
    ext z
    simp only [mem_inter_iff, mem_iUnion, mem_union]
    constructor
    · rintro ⟨hzD, hzc⟩
      rcases DUnionSet_inter_starCone_mem p ⟨hzD, beamAt_cone_subset_starCone p n hzc⟩ with
          hstar | ⟨m, i, hzmi, hsc⟩
      · obtain ⟨m, hm⟩ := mem_starSet_iff.mp hstar
        by_cases hmn : m = n
        · exact ⟨0, Or.inl (hmn ▸ hm)⟩
        · have hz_ctr : z = starCenter p :=
            mem_singleton_iff.mp
              (beamAt_cone_inter p hmn ▸ ⟨(beamAt p m).segment_subset_cone hm, hzc⟩)
          exact ⟨0, Or.inl (hz_ctr ▸ starCenter_mem_beamAt_segment p n)⟩
      · by_cases hmn : m = n
        · exact ⟨i, Or.inr ⟨hzmi, hmn ▸ hsc⟩⟩
        · have hz_ctr : z = starCenter p :=
            mem_singleton_iff.mp
              (beamAt_cone_inter p hmn ▸ ⟨starCone_cons_subset_cone p m i hsc, hzc⟩)
          exact ⟨0, Or.inl (hz_ctr ▸ starCenter_mem_beamAt_segment p n)⟩
    · rintro ⟨i, hz_seg | ⟨hzD, hsc⟩⟩
      · exact ⟨beamAt_segment_subset_DUnionSet p n hz_seg, (beamAt p n).segment_subset_cone hz_seg⟩
      · exact ⟨hzD, starCone_cons_subset_cone p n i hsc⟩
  rw [heq]
  refine isPreconnected_iUnion ⟨starCenter p, mem_iInter.mpr fun _ ↦ Or.inl
    (starCenter_mem_beamAt_segment p n)⟩ fun i ↦ ?_
  have hseg_conn : IsPreconnected (beamAt p n).segment :=
    (beamAt p n).isArcBetween_segment.isContinuum.isConnected.isPreconnected
  have hsc_conn : IsPreconnected (DUnionSet ∩ starCone (p ++ [(n, i)])) :=
    isPreconnected_DUnionSet_inter_starCone (p ++ [(n, i)])
  exact hseg_conn.union' ⟨starCenter (p ++ [(n, i)]),
    by rw [starCenter_append_singleton]; exact (beamAt p n).childCenter_mem_segment i,
    starCenter_mem_DUnionSet _, starCenter_mem_starCone _⟩ hsc_conn

lemma mem_DInftySet_inter_starCone_branch {p : List (ℕ × ℕ)} {z : Plane}
    (hz : z ∈ DInftySet ∩ starCone p) (hz_not : z ∉ starSet p) :
    ∃ n i : ℕ, z ∈ DInftySet ∩ starCone (p ++ [(n, i)]) := by
  have hz_cl : z ∈ closure (DUnionSet ∩ starCone p) :=
    (closure_DUnionSet_inter_starCone p).symm ▸ hz
  let K : ℕ → Set Plane := fun m ↦ starCone (p ++ [Nat.unpair m])
  let r : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + (Nat.unpair m).2)
  have hsub : DUnionSet ∩ starCone p ⊆ starSet p ∪ ⋃ m, K m := by
    rintro w hw
    rcases DUnionSet_inter_starCone_mem p hw with hstar | ⟨n, i, _, hsc⟩
    · exact Or.inl hstar
    · refine Or.inr (mem_iUnion.mpr ⟨Nat.pair n i, ?_⟩)
      simpa [K, Nat.unpair_pair] using hsc
  have hr : Tendsto r atTop (nhds 0) := by
    have hsum : Tendsto (fun m : ℕ ↦ (Nat.unpair m).1 + (Nat.unpair m).2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      let S : Set ℕ := {m : ℕ | (Nat.unpair m).1 + (Nat.unpair m).2 < B}
      have hS_fin : S.Finite := by
        let e : S → Fin (B + 1) × Fin (B + 1) := fun m ↦
          ⟨⟨(Nat.unpair m.1).1,
              by have hm : (Nat.unpair m.1).1 + (Nat.unpair m.1).2 < B := m.2; omega⟩,
            ⟨(Nat.unpair m.1).2,
              by have hm : (Nat.unpair m.1).1 + (Nat.unpair m.1).2 < B := m.2; omega⟩⟩
        have he_inj : Function.Injective e := fun a b hab ↦ Subtype.ext <| by
          have h1 := congrArg (fun x : Fin (B + 1) × Fin (B + 1) ↦ x.1.1) hab
          have h2 := congrArg (fun x : Fin (B + 1) × Fin (B + 1) ↦ x.2.1) hab
          have hpair := Prod.ext h1 h2
          rw [← Nat.pair_unpair a.1, ← Nat.pair_unpair b.1, hpair]
        exact Finite.of_injective e he_inj
      by_cases hSne : S.Nonempty
      · obtain ⟨M, hM⟩ := hS_fin.bddAbove
        refine ⟨M + 1, fun m hm ↦ ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have := hM hlt
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hSne
        refine ⟨0, fun m _ ↦ ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have : m ∈ S := hlt
        rw [hSne] at this
        exact this
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsum
  have hclosed : IsClosed (starSet p ∪ ⋃ m, K m) := by
    refine isClosed_union_of_dist_tendsto (isClosed_starSet p)
      (fun m ↦ starCone_isClosed _) hr fun m x hx ↦ ?_
    rcases hpq : Nat.unpair m with ⟨n, i⟩
    have hx' : x ∈ ((beamAt p n).childSector i).cone := by
      simpa [K, hpq, starCone_append_singleton] using hx
    refine ⟨(beamAt p n).childCenter i,
      mem_starSet_iff.mpr ⟨n, (beamAt p n).childCenter_mem_segment i⟩, ?_⟩
    have hcb := ((beamAt p n).childSector i).cone_subset_closedBall hx'
    rw [Beam.childSector_base, Beam.childSector_len] at hcb
    have hrad := (beamAt p n).childRad_le_half_pow i
    have hbl := beamAt_len_le p n
    have hpow_le : (1 / 2 : ℝ) ^ (5 * p.length + coordSum p + n) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hlen_le : (beamAt p n).len ≤ 2 * (1 / 2 : ℝ) ^ n := by linarith
    have hpow_add : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ i =
        (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + (Nat.unpair m).2) := by
      rw [hpq, pow_add]
    have hdist_le : dist x ((beamAt p n).childCenter i) ≤ 2 * (beamAt p n).childRad i :=
      Metric.mem_closedBall.mp hcb
    have hrad2 :
        2 * (beamAt p n).childRad i ≤ (1 / 4 : ℝ) * (beamAt p n).len * (1 / 2 : ℝ) ^ i := by
      linarith
    have h1 : (1 / 4 : ℝ) * (beamAt p n).len * (1 / 2 : ℝ) ^ i ≤
        (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ i := by gcongr
    have h2 : (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ i =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ i) := by ring
    have h3 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + (Nat.unpair m).2) ≤
        (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + (Nat.unpair m).2) := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + (Nat.unpair m).2) := by positivity
      linarith
    calc dist x ((beamAt p n).childCenter i) ≤ 2 * (beamAt p n).childRad i := hdist_le
      _ ≤ (1 / 4 : ℝ) * (beamAt p n).len * (1 / 2 : ℝ) ^ i := hrad2
      _ ≤ (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ i := h1
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ i) := h2
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + (Nat.unpair m).2) := by rw [hpow_add]
      _ ≤ r m := h3
  have hz_in := (closure_minimal hsub hclosed) hz_cl
  rcases hz_in with hzA | hzK
  · exact absurd hzA hz_not
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hzK
    exact ⟨(Nat.unpair m).1, (Nat.unpair m).2, hz.1, hm⟩

end ConeSeparation

end Papers.arxiv_2502_02778
