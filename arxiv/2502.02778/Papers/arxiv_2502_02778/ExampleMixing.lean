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

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Papers.arxiv_2502_02778.ExampleShift

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Topological Exactness, Mixing, and Transitivity of $f : D_\infty \to D_\infty$

This module formalizes Proposition~4.2 (`\label{transitive}`, `main.tex:493-500`) of
`arXiv:2502.02778`, proving directly from the itinerary dynamics of `fMap` and `shiftOne` that
`fMap : DInfty → DInfty` is topologically exact, topologically mixing (giving a self-contained
proof of Theorem~3.7 of Martínez-de-la-Vega–Martínez-Montejano–Mouron cited in `main.tex:499`),
positively topologically transitive, and topologically transitive:

- `Papers.arxiv_2502_02778.exists_starCone_subset_of_isOpen`: every nonempty open set in
  $D_\infty$ contains a nontrivial `starCone` neighborhood `Subtype.val ⁻¹' starCone p` (`p ≠ []`).
- `Papers.arxiv_2502_02778.exists_iterate_image_starCone_eq_univ`: for every nonempty prefix
  `p`, some positive iterate of `fMap` maps `Subtype.val ⁻¹' starCone p` onto all of $D_\infty$.
- `Papers.arxiv_2502_02778.isTopologicallyExact_fMap`,
  `Papers.arxiv_2502_02778.isTopologicallyMixing_fMap`,
  `Papers.arxiv_2502_02778.isPosTopologicallyTransitive_fMap`,
  `Papers.arxiv_2502_02778.isTopologicallyTransitive_fMap`: topological exactness, mixing,
  positive transitivity, and transitivity of `fMap`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Proposition 4.2 (`main.tex:493-500`):
  `Papers.arxiv_2502_02778.isTopologicallyExact_fMap`,
  `Papers.arxiv_2502_02778.isTopologicallyMixing_fMap`,
  `Papers.arxiv_2502_02778.isPosTopologicallyTransitive_fMap`,
  `Papers.arxiv_2502_02778.isTopologicallyTransitive_fMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace Dynamics

section ConeImages

private lemma prefixOf_cons_eq {σ : ℕ → ℕ × ℕ} :
    ∀ k : ℕ, prefixOf σ (k + 1) = σ 0 :: prefixOf (fun t ↦ σ (t + 1)) k
  | 0 => by simp
  | k + 1 => by rw [prefixOf_succ, prefixOf_cons_eq k, List.cons_append, prefixOf_succ]

private lemma fMap_image_starCone_cons_succ (n₀ i₀ : ℕ) (rest : List (ℕ × ℕ)) :
    fMap '' (Subtype.val ⁻¹' starCone ((n₀ + 1, i₀) :: rest) : Set DInfty) =
      Subtype.val ⁻¹' starCone ((n₀, i₀) :: rest) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_starCone_itin_iff] at hx ⊢
    rcases hx with rfl | ⟨s, n, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · rw [fMap_itinEquiv, fItin_itinOfStarCenter_cons_succ]
      exact Or.inl rfl
    · rw [List.cons_append, fMap_itinEquiv, fItin_fin_cons_succ]
      exact Or.inr (Or.inl ⟨s, n, r, by rw [List.cons_append]⟩)
    · rw [List.length_cons, prefixOf_cons_eq, List.cons.injEq] at hσ
      have h0 : (σ 0).1 = n₀ + 1 := congrArg Prod.fst hσ.1
      have h0_snd : (σ 0).2 = i₀ := congrArg Prod.snd hσ.1
      refine Or.inr (Or.inr ⟨fInfSeq σ, ?_, by rw [fMap_itinEquiv, fItin_inf]⟩)
      rw [List.length_cons, prefixOf_cons_eq, fInfSeq_zero_of_succ h0, h0_snd]
      congr 1
      have htail : (fun t ↦ fInfSeq σ (t + 1)) = fun t ↦ σ (t + 1) := by
        funext t; exact fInfSeq_succ_of_succ h0 t
      rw [htail, hσ.2]
  · intro y hy
    refine ⟨shiftOne y, ?_, fMap_shiftOne y⟩
    rw [mem_preimage, mem_starCone_itin_iff] at hy ⊢
    rcases hy with rfl | ⟨s, n, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · cases rest with
      | nil =>
        rw [shiftOne_itinEquiv, shiftOneItin_itinOfStarCenter_nil]
        exact Or.inl rfl
      | cons b tl =>
        rw [shiftOne_itinEquiv, shiftOneItin_itinOfStarCenter_cons _ _ _ (List.cons_ne_nil _ _)]
        exact Or.inl rfl
    · rw [List.cons_append, shiftOne_itinEquiv, shiftOneItin_fin_cons]
      exact Or.inr (Or.inl ⟨s, n, r, by rw [List.cons_append]⟩)
    · rw [List.length_cons, prefixOf_cons_eq, List.cons.injEq] at hσ
      refine Or.inr (Or.inr ⟨shiftOneInfSeq σ, ?_, by rw [shiftOne_itinEquiv, shiftOneItin_inf]⟩)
      rw [List.length_cons, prefixOf_cons_eq, shiftOneInfSeq_zero, hσ.1]
      congr 1
      have htail : (fun t ↦ shiftOneInfSeq σ (t + 1)) = fun t ↦ σ (t + 1) := by
        funext t; exact shiftOneInfSeq_succ σ t
      rw [htail, hσ.2]

private lemma fMap_iterate_starCone_zero_head (n₀ i₀ : ℕ) (rest : List (ℕ × ℕ)) :
    fMap^[n₀] '' (Subtype.val ⁻¹' starCone ((n₀, i₀) :: rest) : Set DInfty) =
      Subtype.val ⁻¹' starCone ((0, i₀) :: rest) := by
  induction n₀ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, Set.image_comp, fMap_image_starCone_cons_succ, ih]

private lemma fMap_image_starCone_zero_cons (i₀ m j : ℕ) (tl : List (ℕ × ℕ)) :
    fMap '' (Subtype.val ⁻¹' starCone ((0, i₀) :: (m, j) :: tl) : Set DInfty) =
      Subtype.val ⁻¹' starCone ((m + dyadicExp i₀, j) :: tl) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_starCone_itin_iff] at hx ⊢
    rcases hx with rfl | ⟨s, n, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · rw [fMap_itinEquiv, fItin_itinOfStarCenter_cons_zero_cons]
      exact Or.inl rfl
    · rw [List.cons_append, List.cons_append, fMap_itinEquiv, fItin_fin_cons_zero_cons]
      exact Or.inr (Or.inl ⟨s, n, r, by rw [List.cons_append]⟩)
    · rw [List.length_cons, List.length_cons, prefixOf_cons_eq, prefixOf_cons_eq,
        List.cons.injEq, List.cons.injEq] at hσ
      have h0 : (σ 0).1 = 0 := congrArg Prod.fst hσ.1
      have h0_snd : (σ 0).2 = i₀ := congrArg Prod.snd hσ.1
      have h1 : σ 1 = (m, j) := hσ.2.1
      refine Or.inr (Or.inr ⟨fInfSeq σ, ?_, by rw [fMap_itinEquiv, fItin_inf]⟩)
      rw [List.length_cons, prefixOf_cons_eq, fInfSeq_zero_of_zero h0, h0_snd, h1]
      congr 1
      have htail : (fun t ↦ fInfSeq σ (t + 1)) = fun t ↦ σ (t + 2) := by
        funext t; exact fInfSeq_succ_of_zero h0 t
      rw [htail]
      exact hσ.2.2
  · intro y hy
    rw [mem_preimage, mem_starCone_itin_iff] at hy
    rcases hy with rfl | ⟨s, n, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · refine ⟨itinEquiv (itinOfStarCenter ((0, i₀) :: (m, j) :: tl)), ?_, ?_⟩
      · rw [mem_preimage, mem_starCone_itin_iff]
        exact Or.inl rfl
      · rw [fMap_itinEquiv, fItin_itinOfStarCenter_cons_zero_cons]
    · refine ⟨itinEquiv (.fin (((0, i₀) :: (m, j) :: tl) ++ s) n r), ?_, ?_⟩
      · rw [mem_preimage, mem_starCone_itin_iff]
        exact Or.inr (Or.inl ⟨s, n, r, rfl⟩)
      · rw [List.cons_append, List.cons_append, fMap_itinEquiv, fItin_fin_cons_zero_cons,
          List.cons_append]
    · rw [List.length_cons, prefixOf_cons_eq, List.cons.injEq] at hσ
      let τ : ℕ → ℕ × ℕ := fun t ↦
        match t with
        | 0 => (0, i₀)
        | 1 => (m, j)
        | t' + 2 => σ (t' + 1)
      have hτ_f : fInfSeq τ = σ := by
        funext t
        cases t with
        | zero =>
          rw [fInfSeq_zero_of_zero rfl]
          exact hσ.1.symm
        | succ t' =>
          rw [fInfSeq_succ_of_zero rfl]
      refine ⟨itinEquiv (.inf τ), ?_, ?_⟩
      · rw [mem_preimage, mem_starCone_itin_iff]
        refine Or.inr (Or.inr ⟨τ, ?_, rfl⟩)
        rw [List.length_cons, List.length_cons, prefixOf_cons_eq, prefixOf_cons_eq]
        exact congrArg ((0, i₀) :: (m, j) :: ·) hσ.2
      · rw [fMap_itinEquiv, fItin_inf, hτ_f]

private lemma fMap_iterate_iUnion_branchE_ge (k : ℕ) :
    fMap^[k] '' (⋃ (n : ℕ), ⋃ (_ : k ≤ n), branchE n) = Set.univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  let e := iUnion_branchE_ge_homeomorph k
  refine ⟨(e.symm y).1, (e.symm y).2, ?_⟩
  rw [← iUnion_branchE_ge_homeomorph_apply k (e.symm y), e.apply_symm_apply]

/-- Every nontrivial cone neighborhood `Subtype.val ⁻¹' starCone p` (`p ≠ []`) maps onto all of
$D_\infty$ in finitely many iterates of `fMap`. -/
theorem exists_iterate_image_starCone_eq_univ {p : List (ℕ × ℕ)} (hp : p ≠ []) :
    ∃ N : ℕ, 1 ≤ N ∧
      fMap^[N] '' (Subtype.val ⁻¹' starCone p : Set DInfty) = Set.univ := by
  suffices h : ∀ (len : ℕ) (p : List (ℕ × ℕ)), p.length = len + 1 →
      ∃ N : ℕ, 1 ≤ N ∧ fMap^[N] '' (Subtype.val ⁻¹' starCone p : Set DInfty) = Set.univ by
    obtain ⟨len, hlen⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hp).ne'
    exact h len p hlen
  intro len
  induction len with
  | zero =>
    intro p hlen
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    rcases a with ⟨n₀, i₀⟩
    refine ⟨dyadicExp i₀ + (1 + n₀), by omega, ?_⟩
    rw [Function.iterate_add, Set.image_comp, Function.iterate_add, Set.image_comp,
      Function.iterate_one, fMap_iterate_starCone_zero_head, ← subDendriteEa_eq_starCone,
      fMap_image_subDendriteEa_eq, fMap_iterate_iUnion_branchE_ge]
  | succ len ih =>
    intro p hlen
    rcases p with _ | ⟨⟨n₀, i₀⟩, _ | ⟨⟨m, j⟩, tl⟩⟩
    · simp at hlen
    · simp at hlen
    · have hlen' : ((m + dyadicExp i₀, j) :: tl).length = len + 1 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      obtain ⟨N₁, hN₁, himg⟩ := ih ((m + dyadicExp i₀, j) :: tl) hlen'
      refine ⟨N₁ + (1 + n₀), by omega, ?_⟩
      rw [Function.iterate_add, Set.image_comp, Function.iterate_add, Set.image_comp,
        Function.iterate_one, fMap_iterate_starCone_zero_head, fMap_image_starCone_zero_cons,
        himg]

end ConeImages

section OpenSubsetAndMixing

/-- Every nonempty open subset of $D_\infty$ contains `Subtype.val ⁻¹' starCone p` for some
nonempty prefix `p`. -/
theorem exists_starCone_subset_of_isOpen {U : Set DInfty} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ p : List (ℕ × ℕ), p ≠ [] ∧ (Subtype.val ⁻¹' starCone p : Set DInfty) ⊆ U := by
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨q, n, r⟩ | ⟨σ⟩
  · have hx0 : x = originPt := by
      have : x = itinEquiv .origin := by rw [← hι]; simp
      rwa [itinEquiv_origin_eq] at this
    have htend : Tendsto (fun k : ℕ ↦ 8 * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul hpow
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨[(k, 0)], List.cons_ne_nil _ _, fun z hz ↦ hball ?_⟩
    have hz_cone : z.1 ∈ (beamAt [] k).cone := starCone_cons_subset_cone [] k 0 hz
    have h0_cone : (0 : Plane) ∈ (beamAt [] k).cone :=
      (beamAt [] k).segment_subset_cone (starCenter_nil ▸ starCenter_mem_beamAt_segment [] k)
    have hdist : dist z x < ε := by
      rw [Subtype.dist_eq, hx0, originPt_coe]
      exact (dist_le_eight_pow_of_mem_beamCone (q := []) (by rw [coordSum_nil]; omega)
        hz_cone h0_cone).trans_lt (hk k le_rfl)
    exact Metric.mem_ball.mpr hdist
  · have hx_eq : x = itinEquiv (.fin q n r) := by rw [← hι]; simp
    have hr_mem : r.1 ∈ seqOmegaLimit dyadicSeq := by
      rw [seqOmegaLimit_dyadicSeq]
      exact ⟨r.2.1.le, r.2.2⟩
    obtain ⟨_, φ, hφ_mono, hφ_lim⟩ := mem_seqOmegaLimit_iff.mp hr_mem
    have htend_pow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htend_dist : Tendsto (fun k : ℕ ↦ |dyadicSeq (φ k) - r.1| * (beamAt q n).len)
        atTop (nhds 0) := by
      have hsub : Tendsto (fun k : ℕ ↦ |dyadicSeq (φ k) - r.1|) atTop (nhds 0) := by
        simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hφ_lim
      simpa using hsub.mul tendsto_const_nhds
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (htend_pow.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (htend_dist.eventually (gt_mem_nhds (half_pos hε)))
    let k : ℕ := max k₁ k₂
    let p : List (ℕ × ℕ) := q ++ [(n, φ k)]
    have hp_ne : p ≠ [] := List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil _ _)
    refine ⟨p, hp_ne, fun z hz ↦ hball ?_⟩
    have hctr_mem : starCenter p ∈ starCone p := starCenter_mem_starCone p
    have hz_ctr : dist z.1 (starCenter p) < ε / 2 := by
      have hd1 : dist z.1 (starCenter p) ≤ Metric.diam (starCone p) :=
        Metric.dist_le_diam_of_mem (starCone_isCompact p).isBounded hz hctr_mem
      have hdiam : Metric.diam (starCone p) ≤ (1 / 2 : ℝ) ^ (φ k) := by
        have hlen : 1 ≤ p.length := by simp [p]
        have hcs : φ k ≤ coordSum p := by
          simp only [p, coordSum_append, coordSum_cons, coordSum_nil]
          omega
        have hle := starCone_diam_le p hp_ne
        have hpow : (1 / 2 : ℝ) ^ (5 * p.length + coordSum p - 5) ≤ (1 / 2 : ℝ) ^ (φ k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        exact hle.trans hpow
      have hk1' : (1 / 2 : ℝ) ^ k < ε / 2 := hk₁ k (le_max_left k₁ k₂)
      exact (hd1.trans (hdiam.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (hφ_mono.id_le k)))).trans_lt hk1'
    have hctr_x : dist (starCenter p) x.1 < ε / 2 := by
      rw [hx_eq, coe_itinEquiv, evalItin_fin, starCenter_append_singleton, Beam.childCenter_def,
        (beamAt q n).dist_point_point]
      exact hk₂ k (le_max_right k₁ k₂)
    refine Metric.mem_ball.mpr ?_
    rw [Subtype.dist_eq]
    exact (dist_triangle z.1 (starCenter p) x.1).trans_lt (by linarith)
  · have hx_eq : x = itinEquiv (.inf σ) := by rw [← hι]; simp
    have h5k : Tendsto (fun k : ℕ ↦ 5 * k) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (5 * k)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h5k
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨prefixOf σ (k + 1), prefixOf_ne_nil (by omega), fun z hz ↦ hball ?_⟩
    have hx_mem : x.1 ∈ starCone (prefixOf σ (k + 1)) := by
      rw [hx_eq, coe_itinEquiv, evalItin_inf]
      exact evalInf_mem_starCone σ (k + 1)
    have hdist : dist z x < ε := by
      rw [Subtype.dist_eq]
      exact ((Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded hz hx_mem).trans
        (starCone_prefixOf_diam_le σ k)).trans_lt (hk k le_rfl)
    exact Metric.mem_ball.mpr hdist

/-- The dendrite self-map `fMap : DInfty → DInfty` is topologically exact: every nonempty open
set covers $D_\infty$ after some iterate. -/
theorem isTopologicallyExact_fMap : IsTopologicallyExact fMap := by
  rw [isTopologicallyExact_iff]
  intro U hUo hUne
  obtain ⟨p, hp_ne, hp_sub⟩ := exists_starCone_subset_of_isOpen hUo hUne
  obtain ⟨N, _, hN⟩ := exists_iterate_image_starCone_eq_univ hp_ne
  refine ⟨N, eq_univ_of_univ_subset ?_⟩
  rw [← hN]
  exact Set.image_mono hp_sub

/-- **Proposition 4.2 / Theorem 3.7 of \cite{vero}** (`main.tex:493-500`): `fMap` is
topologically mixing. -/
theorem isTopologicallyMixing_fMap : IsTopologicallyMixing fMap :=
  isTopologicallyExact_fMap.isTopologicallyMixing

/-- **Proposition 4.2** (`main.tex:493-500`): `fMap : DInfty → DInfty`
is positively topologically transitive ($n \ge 1$). -/
theorem isPosTopologicallyTransitive_fMap : IsPosTopologicallyTransitive fMap :=
  isTopologicallyMixing_fMap.isPosTopologicallyTransitive

/-- **Proposition 4.2** (`main.tex:493-500`): `fMap : DInfty → DInfty`
is topologically transitive. -/
theorem isTopologicallyTransitive_fMap : IsTopologicallyTransitive fMap :=
  isPosTopologicallyTransitive_fMap.isTopologicallyTransitive

end OpenSubsetAndMixing

end Papers.arxiv_2502_02778
