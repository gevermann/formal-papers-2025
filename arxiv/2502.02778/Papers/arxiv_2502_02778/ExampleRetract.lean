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

public import Papers.arxiv_2502_02778.ExampleBranches

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite-Tree Truncations and Continuous Retractions on $D_\infty$

This module constructs the finite-depth, finite-width planar trees `finiteTreeSet d M` inside
$D_\infty$ and the continuous retractions `retract d M : DInfty → DInfty` with uniform
approximation error `dist_retract_le`, used to prove continuity of the transitive/mixing map
`fMap` on $D_\infty$ in Section~4 of `arXiv:2502.02778`
(`main.tex:414-526`).

## Main declarations

- `Papers.arxiv_2502_02778.prefixSet`, `Papers.arxiv_2502_02778.finiteTreeSet`: bounded
  coordinate prefix family and compact tree $\bigcup_{(p, n)} B_{p, n} \subset D_\infty$ of
  depth `< d` and coordinate bound `< M`.
- `Papers.arxiv_2502_02778.retractItin`, `Papers.arxiv_2502_02778.retract`: retraction onto
  `finiteTreeSet d M`.
- `Papers.arxiv_2502_02778.continuous_retract`,
  `Papers.arxiv_2502_02778.retract_mem_finiteTreeSet`,
  `Papers.arxiv_2502_02778.dist_retract_le`: continuity, image containment, and uniform
  distance bound.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Section 4 finite approximations of $D_\infty$ (`main.tex:397-490`):
  `Papers.arxiv_2502_02778.finiteTreeSet`, `Papers.arxiv_2502_02778.retract`,
  `Papers.arxiv_2502_02778.continuous_retract`, `Papers.arxiv_2502_02778.dist_retract_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section FiniteTreePrefix

/-- Bound predicate asserting every `(n, i)` pair in prefix `p` has both entries `< M`. -/
def allLt (M : ℕ) (p : List (ℕ × ℕ)) : Prop :=
  ∀ a ∈ p, a.1 < M ∧ a.2 < M

lemma allLt_def (M : ℕ) (p : List (ℕ × ℕ)) :
    allLt M p = (∀ a ∈ p, a.1 < M ∧ a.2 < M) := (rfl)

lemma allLt_nil (M : ℕ) : allLt M [] := fun _ h ↦ (List.not_mem_nil h).elim

lemma allLt_cons {M : ℕ} {a : ℕ × ℕ} {p : List (ℕ × ℕ)} :
    allLt M (a :: p) ↔ a.1 < M ∧ a.2 < M ∧ allLt M p := by
  rw [allLt_def, allLt_def]
  simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

lemma allLt_append {M : ℕ} {p q : List (ℕ × ℕ)} :
    allLt M (p ++ q) ↔ allLt M p ∧ allLt M q := by
  rw [allLt_def, allLt_def, allLt_def]
  simp only [List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨hp, hq⟩ a ha ↦ ha.elim (hp a) (hq a)⟩

/-- Finset of all coordinate prefixes `p` of exact length `k` with `allLt M p`. -/
def prefixesOfLen (M : ℕ) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | k + 1 =>
    (prefixesOfLen M k).biUnion fun p ↦
      (Finset.range M ×ˢ Finset.range M).image fun a ↦ a :: p

lemma mem_prefixesOfLen_iff {M k : ℕ} {p : List (ℕ × ℕ)} :
    p ∈ prefixesOfLen M k ↔ p.length = k ∧ allLt M p := by
  induction k generalizing p with
  | zero =>
    simp only [prefixesOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, allLt_nil M⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [prefixesOfLen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨tl, htl, a, ⟨ha1, ha2⟩, rfl⟩
      obtain ⟨hlen, halt⟩ := ih.mp htl
      exact ⟨by simp [hlen], allLt_cons.mpr ⟨ha1, ha2, halt⟩⟩
    · rintro ⟨hlen, halt⟩
      cases p with
      | nil => simp at hlen
      | cons a tl =>
        rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨ha1, ha2, halt'⟩ := allLt_cons.mp halt
        exact ⟨tl, ih.mpr ⟨hlen, halt'⟩, a, ⟨ha1, ha2⟩, rfl⟩

/-- Finset of all coordinate prefixes `p` of length `< d` with all coordinates `< M`. -/
def prefixSet (d M : ℕ) : Finset (List (ℕ × ℕ)) :=
  (Finset.range d).biUnion (prefixesOfLen M)

lemma mem_prefixSet_iff {d M : ℕ} {p : List (ℕ × ℕ)} :
    p ∈ prefixSet d M ↔ p.length < d ∧ allLt M p := by
  simp only [prefixSet, Finset.mem_biUnion, Finset.mem_range, mem_prefixesOfLen_iff]
  exact ⟨fun ⟨k, hk, hlen, halt⟩ ↦ ⟨hlen ▸ hk, halt⟩,
    fun ⟨hlen, halt⟩ ↦ ⟨p.length, hlen, rfl, halt⟩⟩

/-- Finite union of planar beam segments of depth `< d` and index `< M`. -/
noncomputable def finiteTreeSet (d M : ℕ) : Set Plane :=
  ({0} : Set Plane) ∪ ⋃ p ∈ prefixSet d M, ⋃ n ∈ Finset.range M, (beamAt p n).segment

lemma finiteTreeSet_def (d M : ℕ) :
    finiteTreeSet d M =
      ({0} : Set Plane) ∪ ⋃ p ∈ prefixSet d M, ⋃ n ∈ Finset.range M, (beamAt p n).segment :=
  (rfl)

@[simp]
lemma zero_mem_finiteTreeSet (d M : ℕ) : (0 : Plane) ∈ finiteTreeSet d M :=
  Or.inl (mem_singleton 0)

lemma finiteTreeSet_subset_DUnionSet (d M : ℕ) : finiteTreeSet d M ⊆ DUnionSet := by
  rintro z (rfl | hz)
  · exact starCenter_nil ▸ starCenter_mem_DUnionSet []
  · obtain ⟨p, -, hz1⟩ := mem_iUnion₂.mp hz
    obtain ⟨n, -, hzn⟩ := mem_iUnion₂.mp hz1
    exact beamAt_segment_subset_DUnionSet p n hzn

lemma finiteTreeSet_subset_DInftySet (d M : ℕ) : finiteTreeSet d M ⊆ DInftySet :=
  (finiteTreeSet_subset_DUnionSet d M).trans DUnionSet_subset_DInftySet

lemma isClosed_finiteTreeSet (d M : ℕ) : IsClosed (finiteTreeSet d M) := by
  rw [finiteTreeSet_def]
  refine isClosed_singleton.union ((Finset.finite_toSet _).isClosed_biUnion fun p _ ↦ ?_)
  exact (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦ (beamAt p n).isClosed_segment

end FiniteTreePrefix

section RetractDefinition

/-- Retract a finite itinerary `(acc ++ p, n, r)` within remaining depth `rem` and bound `M`. -/
noncomputable def retractFin : ℕ → ℕ → List (ℕ × ℕ) →
    List (ℕ × ℕ) → ℕ → Set.Ioc (0 : ℝ) 1 → DendriteItin
  | 0, _, acc, _, _, _ => itinOfStarCenter acc
  | _ + 1, M, acc, [], n, r =>
    if n < M then .fin acc n r else itinOfStarCenter acc
  | rem' + 1, M, acc, (n₀, i₀) :: rest, n, r =>
    if n₀ < M then
      if i₀ < M then retractFin rem' M (acc ++ [(n₀, i₀)]) rest n r
      else .fin acc n₀ ⟨dyadicSeq i₀, dyadicSeq_pos i₀, (dyadicSeq_lt_one i₀).le⟩
    else itinOfStarCenter acc

/-- Retract an infinite itinerary `σ` from index `idx` within remaining depth `rem` and bound `M`.
-/
noncomputable def retractInf : ℕ → ℕ → List (ℕ × ℕ) → (ℕ → ℕ × ℕ) → ℕ → DendriteItin
  | 0, _, acc, _, _ => itinOfStarCenter acc
  | rem' + 1, M, acc, σ, idx =>
    if (σ idx).1 < M then
      if (σ idx).2 < M then retractInf rem' M (acc ++ [σ idx]) σ (idx + 1)
      else .fin acc (σ idx).1
        ⟨dyadicSeq (σ idx).2, dyadicSeq_pos (σ idx).2, (dyadicSeq_lt_one (σ idx).2).le⟩
    else itinOfStarCenter acc

/-- Symbolic retraction of `DendriteItin` onto `finiteTreeSet d M`. -/
noncomputable def retractItin (d M : ℕ) : DendriteItin → DendriteItin
  | .origin => .origin
  | .fin p n r => retractFin d M [] p n r
  | .inf σ => retractInf d M [] σ 0

/-- Continuous retraction of `DInfty` onto `Subtype.val ⁻¹' finiteTreeSet d M`. -/
noncomputable def retract (d M : ℕ) (x : DInfty) : DInfty :=
  itinEquiv (retractItin d M (itinEquiv.symm x))

lemma retract_def (d M : ℕ) (x : DInfty) :
    retract d M x = itinEquiv (retractItin d M (itinEquiv.symm x)) := (rfl)

@[simp]
lemma retract_itinEquiv (d M : ℕ) (ι : DendriteItin) :
    retract d M (itinEquiv ι) = itinEquiv (retractItin d M ι) := by
  rw [retract_def, Equiv.symm_apply_apply]

@[simp]
lemma retractItin_origin (d M : ℕ) : retractItin d M .origin = .origin := by
  rw [retractItin]

@[simp]
lemma retractItin_fin (d M : ℕ) (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    retractItin d M (.fin p n r) = retractFin d M [] p n r := by
  rw [retractItin]

@[simp]
lemma retractItin_inf (d M : ℕ) (σ : ℕ → ℕ × ℕ) :
    retractItin d M (.inf σ) = retractInf d M [] σ 0 := by
  rw [retractItin]

lemma retractFin_zero (M : ℕ) (acc p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    retractFin 0 M acc p n r = itinOfStarCenter acc := by
  rw [retractFin]

lemma retractFin_succ_nil (rem M : ℕ) (acc : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    retractFin (rem + 1) M acc [] n r =
      if n < M then .fin acc n r else itinOfStarCenter acc := by
  rw [retractFin]

lemma retractFin_succ_cons (rem M : ℕ) (acc : List (ℕ × ℕ)) (n₀ i₀ : ℕ)
    (rest : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    retractFin (rem + 1) M acc ((n₀, i₀) :: rest) n r =
      if n₀ < M then
        if i₀ < M then retractFin rem M (acc ++ [(n₀, i₀)]) rest n r
        else .fin acc n₀ ⟨dyadicSeq i₀, dyadicSeq_pos i₀, (dyadicSeq_lt_one i₀).le⟩
      else itinOfStarCenter acc := by
  rw [retractFin]

lemma retractInf_zero (M : ℕ) (acc : List (ℕ × ℕ)) (σ : ℕ → ℕ × ℕ) (idx : ℕ) :
    retractInf 0 M acc σ idx = itinOfStarCenter acc := by
  rw [retractInf]

lemma retractInf_succ (rem M : ℕ) (acc : List (ℕ × ℕ)) (σ : ℕ → ℕ × ℕ) (idx : ℕ) :
    retractInf (rem + 1) M acc σ idx =
      if (σ idx).1 < M then
        if (σ idx).2 < M then retractInf rem M (acc ++ [σ idx]) σ (idx + 1)
        else .fin acc (σ idx).1
          ⟨dyadicSeq (σ idx).2, dyadicSeq_pos (σ idx).2, (dyadicSeq_lt_one (σ idx).2).le⟩
      else itinOfStarCenter acc := by
  rw [retractInf]

private lemma retractFin_append {M : ℕ} :
    ∀ (p : List (ℕ × ℕ)) (rem : ℕ) (acc s : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1),
      allLt M p → p.length ≤ rem →
      retractFin rem M acc (p ++ s) n r = retractFin (rem - p.length) M (acc ++ p) s n r
  | [], rem, acc, s, n, r, _, _ => by simp
  | (n₀, i₀) :: p', 0, _, _, _, _, _, hlen => by simp at hlen
  | (n₀, i₀) :: p', rem' + 1, acc, s, n, r, hp, hlen => by
    obtain ⟨hn₀, hi₀, hp'⟩ := allLt_cons.mp hp
    simp only [List.cons_append, retractFin_succ_cons, hn₀, ↓reduceIte, hi₀]
    have hrec := retractFin_append p' rem' (acc ++ [(n₀, i₀)]) s n r hp' (by simpa using hlen)
    simpa [List.append_assoc, Nat.succ_sub_succ_eq_sub] using hrec

private lemma retractInf_prefixOf {M : ℕ} (σ : ℕ → ℕ × ℕ) :
    ∀ (k rem : ℕ), k ≤ rem → allLt M (prefixOf σ k) →
      retractInf rem M [] σ 0 = retractInf (rem - k) M (prefixOf σ k) σ k
  | 0, rem, _, _ => by simp
  | k + 1, rem, hk, hall => by
    have hk' : k ≤ rem := Nat.le_of_succ_le hk
    have hall' : allLt M (prefixOf σ k) := by
      rw [prefixOf_succ] at hall
      exact (allLt_append.mp hall).1
    have hpair : (σ k).1 < M ∧ (σ k).2 < M := by
      rw [prefixOf_succ] at hall
      exact (allLt_append.mp hall).2 (σ k) (List.mem_singleton.mpr rfl)
    have hrec := retractInf_prefixOf σ k rem hk' hall'
    have hsub : rem - k = (rem - (k + 1)) + 1 := by omega
    rw [hrec, hsub, retractInf_succ]
    simp only [hpair.1, hpair.2, ↓reduceIte, prefixOf_succ]

lemma retractItin_itinOfStarCenter {d M : ℕ} {p : List (ℕ × ℕ)} (hp : allLt M p)
    (hlen : p.length ≤ d) :
    retractItin d M (itinOfStarCenter p) = itinOfStarCenter p := by
  induction p using List.reverseRecOn with
  | nil => simp [retractItin]
  | append_singleton q a _ =>
    rcases a with ⟨n, i⟩
    obtain ⟨hq, ha⟩ := allLt_append.mp hp
    have hna : n < M ∧ i < M := ha (n, i) (List.mem_singleton.mpr rfl)
    have hq_len : q.length ≤ d := by simp at hlen; omega
    have hd_sub : d - q.length = (d - q.length - 1) + 1 := by simp at hlen; omega
    rw [itinOfStarCenter_append_singleton, retractItin]
    have hrf := retractFin_append (M := M) q d [] [] n
      ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩ hq hq_len
    rw [List.append_nil, List.nil_append] at hrf
    rw [hrf, hd_sub, retractFin_succ_nil]
    simp only [hna.1, ↓reduceIte]

end RetractDefinition

section RetractProperties

lemma retract_eq_starCenter_of_mem_starCone {M : ℕ} {p : List (ℕ × ℕ)} (hp : allLt M p)
    {x : DInfty} (hx : x.1 ∈ starCone p) :
    retract p.length M x = itinEquiv (itinOfStarCenter p) := by
  rcases mem_starCone_itin_iff.mp hx with rfl | ⟨s, n, r, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [retract_itinEquiv, retractItin_itinOfStarCenter hp le_rfl]
  · rw [retract_itinEquiv, retractItin]
    have hrf := retractFin_append (M := M) p p.length [] s n r hp le_rfl
    rw [List.nil_append, Nat.sub_self, retractFin_zero] at hrf
    rw [hrf]
  · rw [retract_itinEquiv, retractItin]
    have hall : allLt M (prefixOf σ p.length) := by rw [hσ]; exact hp
    have hri := retractInf_prefixOf (M := M) σ p.length p.length le_rfl hall
    rw [Nat.sub_self, hσ, retractInf_zero] at hri
    rw [hri]

lemma retract_eq_starCenter_of_mem_beamCone_ge {M k n : ℕ} {p : List (ℕ × ℕ)} (hp : allLt M p)
    (hn : M ≤ n) {x : DInfty} (hx : x.1 ∈ (beamAt p n).cone) :
    retract (p.length + k + 1) M x = itinEquiv (itinOfStarCenter p) := by
  rcases mem_beamCone_itin_iff.mp hx with rfl | ⟨r, rfl⟩ | ⟨i, s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [retract_itinEquiv, retractItin_itinOfStarCenter hp (by omega)]
  · rw [retract_itinEquiv, retractItin]
    have hrf := retractFin_append (M := M) p (p.length + k + 1) [] [] n r hp (by omega)
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    rw [List.nil_append, List.append_nil, hsub, retractFin_succ_nil] at hrf
    simp only [not_lt.mpr hn, ↓reduceIte] at hrf
    rw [hrf]
  · rw [retract_itinEquiv, retractItin]
    have hrf := retractFin_append (M := M) p (p.length + k + 1) [] ((n, i) :: s) m r hp (by omega)
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    rw [List.nil_append, hsub, retractFin_succ_cons] at hrf
    simp only [not_lt.mpr hn, ↓reduceIte] at hrf
    rw [hrf]
  · rw [retract_itinEquiv, retractItin]
    have hpref_len : prefixOf σ p.length = p := by
      have htake := congrArg (List.take p.length) hσ
      rw [prefixOf_succ, List.take_left' (prefixOf_length σ p.length), List.take_left] at htake
      exact htake
    have hall : allLt M (prefixOf σ p.length) := by rw [hpref_len]; exact hp
    have hri := retractInf_prefixOf (M := M) σ p.length (p.length + k + 1) (by omega) hall
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    have hfst : (σ p.length).1 = n := by
      have hlast := congrArg (fun l : List (ℕ × ℕ) ↦ l.getLast?) hσ
      rw [prefixOf_succ, List.getLast?_concat, List.getLast?_concat] at hlast
      exact congrArg Prod.fst (Option.some.inj hlast)
    conv_rhs at hri => rw [hsub, hpref_len, retractInf_succ]
    simp only [hfst, not_lt.mpr hn, ↓reduceIte] at hri
    rw [hri]

lemma retract_eq_self_of_mem_segment {M k n : ℕ} {p : List (ℕ × ℕ)} (hp : allLt M p)
    (hn : n < M) {x : DInfty} (hx : x.1 ∈ (beamAt p n).segment) :
    retract (p.length + k + 1) M x = x := by
  obtain ⟨t, ht, htx⟩ := (beamAt p n).mem_segment_iff_exists.mp hx
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(beamAt p n).point_zero, beamAt_base_eq_starCenter] at htx
    have hx_eq : x = itinEquiv (itinOfStarCenter p) :=
      Subtype.ext (htx.symm.trans (coe_itinOfStarCenter p).symm)
    rw [hx_eq, retract_itinEquiv, retractItin_itinOfStarCenter hp (by omega)]
  · have hx_eq : x = itinEquiv (.fin p n ⟨t, ht0, ht.2⟩) :=
      Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
    rw [hx_eq, retract_itinEquiv, retractItin]
    have hrf := retractFin_append (M := M) p (p.length + k + 1) [] [] n ⟨t, ht0, ht.2⟩ hp
      (by omega)
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    rw [List.nil_append, List.append_nil, hsub, retractFin_succ_nil] at hrf
    simp only [hn, ↓reduceIte] at hrf
    rw [hrf]

lemma retract_eq_childCenter_of_ge {M k n i : ℕ} {p : List (ℕ × ℕ)} (hp : allLt M p)
    (hn : n < M) (hi : M ≤ i) {x : DInfty} (hx : x.1 ∈ starCone (p ++ [(n, i)])) :
    retract (p.length + k + 1) M x = itinEquiv (itinOfStarCenter (p ++ [(n, i)])) := by
  rcases mem_starCone_itin_iff.mp hx with rfl | ⟨s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [itinOfStarCenter_append_singleton, retract_itinEquiv, retractItin]
    have hrf := retractFin_append (M := M) p (p.length + k + 1) [] [] n
      ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩ hp (by omega)
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    rw [List.nil_append, List.append_nil, hsub, retractFin_succ_nil] at hrf
    simp only [hn, ↓reduceIte] at hrf
    rw [hrf]
  · rw [List.append_assoc, List.cons_append, List.nil_append, retract_itinEquiv, retractItin]
    have hrf := retractFin_append (M := M) p (p.length + k + 1) [] ((n, i) :: s) m r hp (by omega)
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    rw [List.nil_append, hsub, retractFin_succ_cons] at hrf
    simp only [hn, not_lt.mpr hi, ↓reduceIte] at hrf
    rw [← itinOfStarCenter_append_singleton] at hrf
    rw [hrf]
  · rw [retract_itinEquiv, retractItin]
    have hlen : (p ++ [(n, i)]).length = p.length + 1 := by simp
    rw [hlen] at hσ
    have hpref_len : prefixOf σ p.length = p := by
      have htake := congrArg (List.take p.length) hσ
      rw [prefixOf_succ, List.take_left' (prefixOf_length σ p.length), List.take_left] at htake
      exact htake
    have hall : allLt M (prefixOf σ p.length) := by rw [hpref_len]; exact hp
    have hri := retractInf_prefixOf (M := M) σ p.length (p.length + k + 1) (by omega) hall
    have hsub : p.length + k + 1 - p.length = k + 1 := by omega
    have hlast_eq : σ p.length = (n, i) := by
      have hlast := congrArg (fun l : List (ℕ × ℕ) ↦ l.getLast?) hσ
      rw [prefixOf_succ, List.getLast?_concat, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    conv_rhs at hri => rw [hsub, hpref_len, retractInf_succ, hlast_eq]
    simp only [hn, not_lt.mpr hi, ↓reduceIte] at hri
    rw [hri, itinOfStarCenter_append_singleton]

private lemma continuousOn_finset_biUnion_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {ι : Type*} (s : Finset ι)
    {F : ι → Set X} (hFc : ∀ i ∈ s, IsClosed (F i)) (hFf : ∀ i ∈ s, ContinuousOn f (F i)) :
    ContinuousOn f (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, exists_prop, mem_union]
      exact ⟨fun ⟨i, hi, hxi⟩ ↦ hi.elim (fun h ↦ Or.inl (h ▸ hxi)) (fun h ↦ Or.inr ⟨i, h, hxi⟩),
        fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) fun ⟨i, hi, hxi⟩ ↦ ⟨i, Or.inr hi, hxi⟩⟩
    rw [heq]
    have hFs_closed : IsClosed (⋃ i ∈ s, F i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi)
    exact ContinuousOn.union_of_isClosed (hFf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hFf i (Finset.mem_insert_of_mem hi)))
      (hFc a (Finset.mem_insert_self a s)) hFs_closed

private lemma isClosed_Ltail (p : List (ℕ × ℕ)) (n M : ℕ) :
    IsClosed ((beamAt p n).segment ∪
      ⋃ (i : ℕ), ⋃ (_ : M ≤ i), starCone (p ++ [(n, i)])) := by
  have heq : ((beamAt p n).segment ∪
      ⋃ (i : ℕ), ⋃ (_ : M ≤ i), starCone (p ++ [(n, i)])) =
      (beamAt p n).segment ∪ ⋃ i : ℕ, (if M ≤ i then starCone (p ++ [(n, i)])
        else {(beamAt p n).childCenter i}) := by
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hz | ⟨i, hi, hzi⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨i, by simp only [hi, ↓reduceIte]; exact hzi⟩
    · rintro (hz | ⟨i, hzi⟩)
      · exact Or.inl hz
      · by_cases hi : M ≤ i
        · simp only [hi, ↓reduceIte] at hzi
          exact Or.inr ⟨i, hi, hzi⟩
        · simp only [hi, ↓reduceIte, mem_singleton_iff] at hzi
          exact Or.inl (hzi ▸ (beamAt p n).childCenter_mem_segment i)
  rw [heq]
  have hr : Tendsto (fun i : ℕ ↦ 2 * (beamAt p n).childRad i) atTop (nhds 0) := by
    have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun i : ℕ ↦ ((1 / 4 : ℝ) * (beamAt p n).len) * (1 / 2 : ℝ) ^ i)
        atTop (nhds (((1 / 4 : ℝ) * (beamAt p n).len) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    refine squeeze_zero (fun i ↦ mul_nonneg (by norm_num) ((beamAt p n).childRad_pos i).le)
      (fun i ↦ ?_) hmul
    have hr1 := (beamAt p n).childRad_le_half_pow i
    linarith
  refine isClosed_union_of_dist_tendsto (beamAt p n).isClosed_segment
    (fun i ↦ by
      split_ifs <;> [exact starCone_isClosed (p ++ [(n, i)]); exact isClosed_singleton])
    hr fun i z hz ↦ ?_
  by_cases hi : M ≤ i
  · simp only [hi, ↓reduceIte] at hz
    rw [starCone_append_singleton] at hz
    refine ⟨(beamAt p n).childCenter i, (beamAt p n).childCenter_mem_segment i, ?_⟩
    have hcb := ((beamAt p n).childSector i).cone_subset_closedBall hz
    rw [Beam.childSector_base, Beam.childSector_len] at hcb
    exact Metric.mem_closedBall.mp hcb
  · simp only [hi, ↓reduceIte, mem_singleton_iff] at hz
    have hpos := (beamAt p n).childRad_pos i
    exact ⟨(beamAt p n).childCenter i, (beamAt p n).childCenter_mem_segment i,
      by rw [hz, dist_self]; positivity⟩

private lemma isClosed_Ftail (p : List (ℕ × ℕ)) (M : ℕ) :
    IsClosed (({starCenter p} : Set Plane) ∪
      ⋃ (n : ℕ), ⋃ (_ : M ≤ n), (beamAt p n).cone) := by
  have heq : (({starCenter p} : Set Plane) ∪
      ⋃ (n : ℕ), ⋃ (_ : M ≤ n), (beamAt p n).cone) =
      ({starCenter p} : Set Plane) ∪
        ⋃ n : ℕ, (if M ≤ n then (beamAt p n).cone else {starCenter p}) := by
    ext z
    simp only [mem_union, mem_singleton_iff, mem_iUnion]
    constructor
    · rintro (rfl | ⟨n, hn, hzn⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨n, by simp only [hn, ↓reduceIte]; exact hzn⟩
    · rintro (rfl | ⟨n, hzn⟩)
      · exact Or.inl rfl
      · by_cases hn : M ≤ n
        · simp only [hn, ↓reduceIte] at hzn
          exact Or.inr ⟨n, hn, hzn⟩
        · simp only [hn, ↓reduceIte, mem_singleton_iff] at hzn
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
  by_cases hn : M ≤ n
  · simp only [hn, ↓reduceIte] at hz
    refine ⟨starCenter p, rfl, ?_⟩
    rw [← beamAt_base_eq_starCenter p n]
    exact Metric.mem_closedBall.mp ((beamAt p n).cone_subset_closedBall hz)
  · simp only [hn, ↓reduceIte, mem_singleton_iff] at hz
    have hpos := (beamAt p n).len_pos
    exact ⟨starCenter p, rfl, by rw [hz, dist_self]; positivity⟩

private lemma continuousOn_retract_Ltail {M k n : ℕ} {p : List (ℕ × ℕ)} (hp : allLt M p)
    (hn : n < M) :
    ContinuousOn (retract (p.length + k + 1) M)
      (Subtype.val ⁻¹' ((beamAt p n).segment ∪
        ⋃ (i : ℕ), ⋃ (_ : M ≤ i), starCone (p ++ [(n, i)]))) := by
  let L_tail : Set DInfty := Subtype.val ⁻¹' ((beamAt p n).segment ∪
    ⋃ (i : ℕ), ⋃ (_ : M ≤ i), starCone (p ++ [(n, i)]))
  change ContinuousOn (retract (p.length + k + 1) M) L_tail
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  by_cases hx_seg : x.1 ∈ (beamAt p n).segment
  · have hrx : retract (p.length + k + 1) M x = x :=
      retract_eq_self_of_mem_segment hp hn hx_seg
    have ht : Tendsto (fun i : ℕ ↦ 2 * (beamAt p n).childRad i) atTop (nhds 0) := by
      have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun i : ℕ ↦ ((1 / 4 : ℝ) * (beamAt p n).len) * (1 / 2 : ℝ) ^ i)
          atTop (nhds (((1 / 4 : ℝ) * (beamAt p n).len) * 0)) :=
        tendsto_const_nhds.mul hpow
      rw [mul_zero] at hmul
      refine squeeze_zero (fun i ↦ mul_nonneg (by norm_num) ((beamAt p n).childRad_pos i).le)
        (fun i ↦ ?_) hmul
      have hr1 := (beamAt p n).childRad_le_half_pow i
      linarith
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by linarith : 0 < ε / 2)))
    let F_bad : Set Plane := ⋃ i ∈ Finset.Ico M I₀,
      if x.1 = starCenter (p ++ [(n, i)]) then ∅ else starCone (p ++ [(n, i)])
    have hF_closed : IsClosed F_bad := (Finset.finite_toSet _).isClosed_biUnion fun i _ ↦ by
      split_ifs <;> [exact isClosed_empty; exact starCone_isClosed _]
    have hx_not_bad : x ∉ Subtype.val ⁻¹' F_bad := by
      rw [mem_preimage, mem_iUnion₂]
      rintro ⟨i, _, hi⟩
      split_ifs at hi with heq
      · exact hi
      · have hinter := starCone_inter_beamAt_segment_eq_singleton p n i
        exact heq (mem_singleton_iff.mp (hinter ▸ ⟨hi, hx_seg⟩))
    obtain ⟨δ₁, hδ₁, hball_bad⟩ := Metric.isOpen_iff.mp
      (hF_closed.isOpen_compl.preimage continuous_subtype_val) x hx_not_bad
    refine ⟨min (ε / 2) δ₁, lt_min (by linarith) hδ₁, fun y hy hyd ↦ ?_⟩
    have hy_bad : y.1 ∉ F_bad := hball_bad (Metric.mem_ball.mpr (hyd.trans_le (min_le_right _ _)))
    have hy_eps : dist y x < ε / 2 := hyd.trans_le (min_le_left _ _)
    rw [hrx]
    rcases hy with hy_seg | hy_sc
    · rw [retract_eq_self_of_mem_segment hp hn hy_seg]
      exact hy_eps.trans (by linarith)
    · obtain ⟨i, hiM, hyi⟩ := mem_iUnion₂.mp hy_sc
      rw [retract_eq_childCenter_of_ge hp hn hiM hyi, Subtype.dist_eq, coe_itinOfStarCenter]
      by_cases hiI : i < I₀
      · have hxc : x.1 = starCenter (p ++ [(n, i)]) := by
          by_contra hne
          apply hy_bad
          refine mem_iUnion₂.mpr ⟨i, Finset.mem_Ico.mpr ⟨hiM, hiI⟩, ?_⟩
          simp only [hne, ↓reduceIte]
          exact hyi
        rw [← hxc, dist_self]
        exact hε
      · have hi_ge : I₀ ≤ i := not_lt.mp hiI
        have hcb := ((beamAt p n).childSector i).cone_subset_closedBall
          (starCone_append_singleton p n i ▸ hyi)
        rw [Beam.childSector_base, Beam.childSector_len, ← starCenter_append_singleton p n i]
          at hcb
        have hd1 : dist (starCenter (p ++ [(n, i)])) y.1 ≤ 2 * (beamAt p n).childRad i := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hcb
        have hd2 : 2 * (beamAt p n).childRad i < ε / 2 := hI₀ i hi_ge
        have hd_y : dist y.1 x.1 < ε / 2 := hy_eps
        linarith [dist_triangle (starCenter (p ++ [(n, i)])) y.1 x.1]
  · have hx_ex : ∃ i ≥ M, x.1 ∈ starCone (p ++ [(n, i)]) := by
      rcases hx with hx_s | hx_u
      · exact absurd hx_s hx_seg
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx_u
        exact ⟨i, hi, hxi⟩
    obtain ⟨i, hiM, hxi⟩ := hx_ex
    have hx_ne : x.1 ≠ starCenter (p ++ [(n, i)]) := fun h ↦ by
      apply hx_seg
      rw [h, starCenter_append_singleton]
      exact (beamAt p n).childCenter_mem_segment i
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_DInfty_starCone_sdiff (p ++ [(n, i)])) x ⟨hxi, hx_ne⟩
    refine ⟨δ, hδ, fun y _ hyd ↦ ?_⟩
    have hyi : y.1 ∈ starCone (p ++ [(n, i)]) := (hball (Metric.mem_ball.mpr hyd)).1
    rw [retract_eq_childCenter_of_ge hp hn hiM hxi, retract_eq_childCenter_of_ge hp hn hiM hyi,
      dist_self]
    exact hε

private lemma continuousOn_retract_starCone (M : ℕ) :
    ∀ (k : ℕ) (p : List (ℕ × ℕ)), allLt M p →
      ContinuousOn (retract (p.length + k) M) (Subtype.val ⁻¹' starCone p)
  | 0, p, hp => by
    rw [Nat.add_zero]
    exact continuousOn_const.congr fun x hx ↦ retract_eq_starCenter_of_mem_starCone hp hx
  | k + 1, p, hp => by
    let d := p.length + k + 1
    let F_tail : Set DInfty := Subtype.val ⁻¹'
      (starCone p ∩ (({starCenter p} : Set Plane) ∪ ⋃ (n : ℕ), ⋃ (_ : M ≤ n), (beamAt p n).cone))
    let K : ℕ → Set DInfty := fun n ↦ Subtype.val ⁻¹' (beamAt p n).cone
    have hF_closed : IsClosed F_tail :=
      ((starCone_isClosed p).inter (isClosed_Ftail p M)).preimage continuous_subtype_val
    have hF_cont : ContinuousOn (retract d M) F_tail := by
      refine (continuousOn_const :
        ContinuousOn (fun _ : DInfty ↦ itinEquiv (itinOfStarCenter p)) F_tail).congr
        fun x hx ↦ ?_
      rcases hx.2 with hx0 | hxn
      · have hx_eq : x = itinEquiv (itinOfStarCenter p) :=
          Subtype.ext ((mem_singleton_iff.mp hx0).trans (coe_itinOfStarCenter p).symm)
        rw [hx_eq, retract_itinEquiv, retractItin_itinOfStarCenter hp (by omega)]
      · obtain ⟨n, hnM, hxc⟩ := mem_iUnion₂.mp hxn
        exact retract_eq_starCenter_of_mem_beamCone_ge hp hnM hxc
    have hK_closed : ∀ n ∈ Finset.range M, IsClosed (K n) := fun n _ ↦
      (beamAt p n).isClosed_cone.preimage continuous_subtype_val
    have hK_cont : ∀ n ∈ Finset.range M, ContinuousOn (retract d M) (K n) := fun n hn ↦ by
      have hnM : n < M := Finset.mem_range.mp hn
      let L_tail : Set DInfty := Subtype.val ⁻¹' ((beamAt p n).segment ∪
        ⋃ (i : ℕ), ⋃ (_ : M ≤ i), starCone (p ++ [(n, i)]))
      let C : ℕ → Set DInfty := fun i ↦ Subtype.val ⁻¹' starCone (p ++ [(n, i)])
      have hL_closed : IsClosed L_tail := (isClosed_Ltail p n M).preimage continuous_subtype_val
      have hL_cont : ContinuousOn (retract d M) L_tail := continuousOn_retract_Ltail hp hnM
      have hC_closed : ∀ i ∈ Finset.range M, IsClosed (C i) := fun i _ ↦
        (starCone_isClosed _).preimage continuous_subtype_val
      have hC_cont : ∀ i ∈ Finset.range M, ContinuousOn (retract d M) (C i) := fun i hi ↦ by
        have hiM : i < M := Finset.mem_range.mp hi
        have hpi : allLt M (p ++ [(n, i)]) :=
          allLt_append.mpr ⟨hp, fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact ⟨hnM, hiM⟩⟩
        have hlen : (p ++ [(n, i)]).length + k = d := by
          rw [List.length_append, List.length_singleton]
          dsimp [d]
          omega
        exact hlen ▸ continuousOn_retract_starCone M k (p ++ [(n, i)]) hpi
      have hUnion_cont : ContinuousOn (retract d M) (L_tail ∪ ⋃ i ∈ Finset.range M, C i) :=
        ContinuousOn.union_of_isClosed hL_cont
          (continuousOn_finset_biUnion_of_isClosed (Finset.range M) hC_closed hC_cont) hL_closed
          ((Finset.finite_toSet _).isClosed_biUnion hC_closed)
      refine hUnion_cont.mono fun x hx ↦ ?_
      rcases DInftySet_inter_beamCone_subset_coneCov p n ⟨x.2, hx⟩ with hseg | hsc
      · exact Or.inl (Or.inl hseg)
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hsc
        by_cases hiM : i < M
        · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiM, hxi⟩)
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, not_lt.mp hiM, hxi⟩))
    have hUnion_cont : ContinuousOn (retract d M) (F_tail ∪ ⋃ n ∈ Finset.range M, K n) :=
      ContinuousOn.union_of_isClosed hF_cont
        (continuousOn_finset_biUnion_of_isClosed (Finset.range M) hK_closed hK_cont) hF_closed
        ((Finset.finite_toSet _).isClosed_biUnion hK_closed)
    refine hUnion_cont.mono fun x hx ↦ ?_
    obtain ⟨n, hnc⟩ := mem_iUnion.mp (DInftySet_inter_starCone_subset_iUnion_beamCone p ⟨x.2, hx⟩)
    by_cases hnM : n < M
    · exact Or.inr (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hnM, hnc⟩)
    · exact Or.inl ⟨hx, Or.inr (mem_iUnion₂.mpr ⟨n, not_lt.mp hnM, hnc⟩)⟩

theorem continuous_retract (d M : ℕ) : Continuous (retract d M) := by
  rw [← continuousOn_univ]
  have huniv : (Set.univ : Set DInfty) = Subtype.val ⁻¹' starCone [] := by
    ext x
    simp only [mem_univ, mem_preimage, starCone_nil, true_iff]
    exact DInftySet_subset_closedBall x.2
  rw [huniv]
  simpa using continuousOn_retract_starCone M d [] (allLt_nil M)

private lemma coe_itinOfStarCenter_mem_finiteTreeSet {d M : ℕ} {acc : List (ℕ × ℕ)}
    (hacc : allLt M acc) (hlen : acc.length ≤ d) :
    (evalItin (itinOfStarCenter acc)) ∈ finiteTreeSet d M := by
  rw [← coe_itinEquiv, coe_itinOfStarCenter]
  induction acc using List.reverseRecOn with
  | nil => rw [starCenter_nil]; exact zero_mem_finiteTreeSet d M
  | append_singleton q a _ =>
    rcases a with ⟨n, i⟩
    obtain ⟨hq, ha⟩ := allLt_append.mp hacc
    have hni := ha (n, i) (List.mem_singleton.mpr rfl)
    have hq_len : q.length < d := by simp at hlen; omega
    rw [starCenter_append_singleton]
    refine Or.inr (mem_iUnion₂.mpr ⟨q, mem_prefixSet_iff.mpr ⟨hq_len, hq⟩, ?_⟩)
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hni.1, (beamAt q n).childCenter_mem_segment i⟩

theorem retract_mem_finiteTreeSet (d M : ℕ) (x : DInfty) :
    (retract d M x).1 ∈ finiteTreeSet d M := by
  rw [retract_def, coe_itinEquiv]
  rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨p, n, r⟩ | ⟨σ⟩
  · simp [retractItin]
  · suffices hfin : ∀ (rem : ℕ) (acc p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1),
        allLt M acc → acc.length + rem = d →
        evalItin (retractFin rem M acc p n r) ∈ finiteTreeSet d M from
      hfin d [] p n r (allLt_nil M) (by simp)
    intro rem
    induction rem with
    | zero =>
      intro acc p n r hacc hlen
      rw [retractFin_zero]
      exact coe_itinOfStarCenter_mem_finiteTreeSet hacc (by omega)
    | succ rem ih =>
      intro acc p n r hacc hlen
      cases p with
      | nil =>
        rw [retractFin_succ_nil]
        by_cases hn : n < M
        · simp only [hn, ↓reduceIte, evalItin_fin]
          refine Or.inr (mem_iUnion₂.mpr ⟨acc, mem_prefixSet_iff.mpr ⟨by omega, hacc⟩, ?_⟩)
          exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn,
            (beamAt acc n).point_mem_segment ⟨r.2.1.le, r.2.2⟩⟩
        · simp only [hn, ↓reduceIte]
          exact coe_itinOfStarCenter_mem_finiteTreeSet hacc (by omega)
      | cons a rest =>
        rcases a with ⟨n₀, i₀⟩
        rw [retractFin_succ_cons]
        by_cases hn₀ : n₀ < M
        · by_cases hi₀ : i₀ < M
          · simp only [hn₀, hi₀, ↓reduceIte]
            have hacc' : allLt M (acc ++ [(n₀, i₀)]) :=
              allLt_append.mpr ⟨hacc, fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact ⟨hn₀, hi₀⟩⟩
            exact ih (acc ++ [(n₀, i₀)]) rest n r hacc' (by simp; omega)
          · simp only [hn₀, hi₀, ↓reduceIte, evalItin_fin]
            refine Or.inr (mem_iUnion₂.mpr ⟨acc, mem_prefixSet_iff.mpr ⟨by omega, hacc⟩, ?_⟩)
            exact mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hn₀,
              (beamAt acc n₀).point_mem_segment ⟨(dyadicSeq_pos i₀).le, (dyadicSeq_lt_one i₀).le⟩⟩
        · simp only [hn₀, ↓reduceIte]
          exact coe_itinOfStarCenter_mem_finiteTreeSet hacc (by omega)
  · suffices hinf : ∀ (rem : ℕ) (acc : List (ℕ × ℕ)) (idx : ℕ),
        allLt M acc → acc.length + rem = d →
        evalItin (retractInf rem M acc σ idx) ∈ finiteTreeSet d M from
      hinf d [] 0 (allLt_nil M) (by simp)
    intro rem
    induction rem with
    | zero =>
      intro acc idx hacc hlen
      rw [retractInf_zero]
      exact coe_itinOfStarCenter_mem_finiteTreeSet hacc (by omega)
    | succ rem ih =>
      intro acc idx hacc hlen
      rw [retractInf_succ]
      by_cases h1 : (σ idx).1 < M
      · by_cases h2 : (σ idx).2 < M
        · simp only [h1, h2, ↓reduceIte]
          have hacc' : allLt M (acc ++ [σ idx]) :=
            allLt_append.mpr ⟨hacc, fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact ⟨h1, h2⟩⟩
          exact ih (acc ++ [σ idx]) (idx + 1) hacc' (by simp; omega)
        · simp only [h1, h2, ↓reduceIte, evalItin_fin]
          refine Or.inr (mem_iUnion₂.mpr ⟨acc, mem_prefixSet_iff.mpr ⟨by omega, hacc⟩, ?_⟩)
          exact mem_iUnion₂.mpr ⟨(σ idx).1, Finset.mem_range.mpr h1,
            (beamAt acc (σ idx).1).point_mem_segment
              ⟨(dyadicSeq_pos _).le, (dyadicSeq_lt_one _).le⟩⟩
      · simp only [h1, ↓reduceIte]
        exact coe_itinOfStarCenter_mem_finiteTreeSet hacc (by omega)

theorem dist_retract_le {d M : ℕ} (hd : 1 ≤ d) (x : DInfty) :
    dist (retract d M x).1 x.1 ≤ max ((1 / 2 : ℝ) ^ (5 * (d - 1))) (8 * (1 / 2 : ℝ) ^ M) := by
  have hmax_nonneg : 0 ≤ max ((1 / 2 : ℝ) ^ (5 * (d - 1))) (8 * (1 / 2 : ℝ) ^ M) := by
    positivity
  rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨p, n, r⟩ | ⟨σ⟩
  · have hx_eq : x = itinEquiv .origin := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv]
    simp only [retractItin, dist_self]
    exact hmax_nonneg
  · have hx_eq : x = itinEquiv (.fin p n r) := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, coe_itinEquiv, coe_itinEquiv, retractItin]
    suffices hfin : ∀ (rem : ℕ) (acc p : List (ℕ × ℕ)),
        acc.length + rem = d →
        dist (evalItin (retractFin rem M acc p n r)) (evalItin (.fin (acc ++ p) n r)) ≤
          max ((1 / 2 : ℝ) ^ (5 * (d - 1))) (8 * (1 / 2 : ℝ) ^ M) by
      simpa using hfin d [] p (by simp)
    intro rem
    induction rem with
    | zero =>
      intro acc p hlen
      rw [retractFin_zero, ← coe_itinEquiv, coe_itinOfStarCenter, evalItin_fin]
      have hne : acc ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h1 : starCenter acc ∈ starCone acc := starCenter_mem_starCone acc
      have h2 : (beamAt (acc ++ p) n).point r.1 ∈ starCone acc :=
        starCone_append_subset acc p (beamAt_segment_subset_starCone (acc ++ p) n
          ((beamAt (acc ++ p) n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
      have hd_le := Metric.dist_le_diam_of_mem (starCone_isCompact acc).isBounded h1 h2
      have hdiam := starCone_diam_le acc hne
      have hpow : (1 / 2 : ℝ) ^ (5 * acc.length + coordSum acc - 5) ≤
          (1 / 2 : ℝ) ^ (5 * (d - 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact (hd_le.trans (hdiam.trans hpow)).trans (le_max_left _ _)
    | succ rem ih =>
      intro acc p hlen
      cases p with
      | nil =>
        rw [retractFin_succ_nil, List.append_nil]
        by_cases hn : n < M
        · simp only [hn, ↓reduceIte, dist_self]
          exact hmax_nonneg
        · simp only [hn, ↓reduceIte]
          rw [← coe_itinEquiv, coe_itinOfStarCenter, evalItin_fin]
          have h1 : starCenter acc ∈ (beamAt acc n).cone :=
            (beamAt acc n).segment_subset_cone (starCenter_mem_beamAt_segment acc n)
          have h2 : (beamAt acc n).point r.1 ∈ (beamAt acc n).cone :=
            (beamAt acc n).segment_subset_cone ((beamAt acc n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)
          have hd_le := Metric.dist_le_diam_of_mem (beamAt acc n).isCompact_cone.isBounded h1 h2
          have hdiam := beamAt_cone_diam_le acc n
          have hpow : (1 / 2 : ℝ) ^ (5 * acc.length + coordSum acc + n) ≤ (1 / 2 : ℝ) ^ M :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := not_lt.mp hn; omega)
          have hmul : 8 * (1 / 2 : ℝ) ^ (5 * acc.length + coordSum acc + n) ≤
              8 * (1 / 2 : ℝ) ^ M := by gcongr
          exact (hd_le.trans (hdiam.trans hmul)).trans (le_max_right _ _)
      | cons a rest =>
        rcases a with ⟨n₀, i₀⟩
        rw [retractFin_succ_cons]
        by_cases hn₀ : n₀ < M
        · by_cases hi₀ : i₀ < M
          · simp only [hn₀, hi₀, ↓reduceIte]
            simpa [List.append_assoc] using ih (acc ++ [(n₀, i₀)]) rest (by simp; omega)
          · simp only [hn₀, hi₀, ↓reduceIte, evalItin_fin]
            have h1 : (beamAt acc n₀).point (dyadicSeq i₀) ∈ starCone (acc ++ [(n₀, i₀)]) := by
              rw [← Beam.childCenter_def, ← starCenter_append_singleton]
              exact starCenter_mem_starCone _
            have h2 : (beamAt (acc ++ (n₀, i₀) :: rest) n).point r.1 ∈
                starCone (acc ++ [(n₀, i₀)]) := by
              have hsub : acc ++ (n₀, i₀) :: rest = (acc ++ [(n₀, i₀)]) ++ rest := by
                simp [List.append_assoc]
              rw [hsub]
              exact starCone_append_subset (acc ++ [(n₀, i₀)]) rest
                (beamAt_segment_subset_starCone _ n
                  ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
            have hd_le := Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded h1 h2
            have hdiam := starCone_diam_le (acc ++ [(n₀, i₀)])
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
            have hcs : coordSum (acc ++ [(n₀, i₀)]) = coordSum acc + n₀ + i₀ := by
              rw [coordSum_append, coordSum_cons, coordSum_nil]; omega
            have hpow : (1 / 2 : ℝ) ^ (5 * (acc ++ [(n₀, i₀)]).length +
                coordSum (acc ++ [(n₀, i₀)]) - 5) ≤ (1 / 2 : ℝ) ^ M := by
              refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
              rw [List.length_append, List.length_singleton, hcs]
              have := not_lt.mp hi₀
              omega
            have h8 : (1 / 2 : ℝ) ^ M ≤ 8 * (1 / 2 : ℝ) ^ M := by
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
              linarith
            exact (hd_le.trans (hdiam.trans (hpow.trans h8))).trans (le_max_right _ _)
        · simp only [hn₀, ↓reduceIte]
          rw [← coe_itinEquiv, coe_itinOfStarCenter, evalItin_fin]
          have h1 : starCenter acc ∈ (beamAt acc n₀).cone :=
            (beamAt acc n₀).segment_subset_cone (starCenter_mem_beamAt_segment acc n₀)
          have h2 : (beamAt (acc ++ (n₀, i₀) :: rest) n).point r.1 ∈ (beamAt acc n₀).cone := by
            have hsub : acc ++ (n₀, i₀) :: rest = (acc ++ [(n₀, i₀)]) ++ rest := by
              simp [List.append_assoc]
            rw [hsub]
            exact starCone_cons_subset_cone acc n₀ i₀
              (starCone_append_subset (acc ++ [(n₀, i₀)]) rest
                (beamAt_segment_subset_starCone _ n
                  ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
          have hd_le := Metric.dist_le_diam_of_mem (beamAt acc n₀).isCompact_cone.isBounded h1 h2
          have hdiam := beamAt_cone_diam_le acc n₀
          have hpow : (1 / 2 : ℝ) ^ (5 * acc.length + coordSum acc + n₀) ≤ (1 / 2 : ℝ) ^ M :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := not_lt.mp hn₀; omega)
          have hmul : 8 * (1 / 2 : ℝ) ^ (5 * acc.length + coordSum acc + n₀) ≤
              8 * (1 / 2 : ℝ) ^ M := by gcongr
          exact (hd_le.trans (hdiam.trans hmul)).trans (le_max_right _ _)
  · have hx_eq : x = itinEquiv (.inf σ) := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, coe_itinEquiv, coe_itinEquiv, retractItin, evalItin_inf]
    suffices hinf : ∀ (rem idx : ℕ),
        idx + rem = d →
        dist (evalItin (retractInf rem M (prefixOf σ idx) σ idx)) (evalInf σ) ≤
          max ((1 / 2 : ℝ) ^ (5 * (d - 1))) (8 * (1 / 2 : ℝ) ^ M) by
      simpa using hinf d 0 (by simp)
    intro rem
    induction rem with
    | zero =>
      intro idx hlen
      rw [retractInf_zero, ← coe_itinEquiv, coe_itinOfStarCenter]
      have hne : prefixOf σ idx ≠ [] := prefixOf_ne_nil (by omega)
      have h1 : starCenter (prefixOf σ idx) ∈ starCone (prefixOf σ idx) :=
        starCenter_mem_starCone _
      have h2 : evalInf σ ∈ starCone (prefixOf σ idx) := evalInf_mem_starCone σ idx
      have hd_le := Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded h1 h2
      have hdiam := starCone_diam_le _ hne
      have hpow : (1 / 2 : ℝ) ^ (5 * (prefixOf σ idx).length +
          coordSum (prefixOf σ idx) - 5) ≤ (1 / 2 : ℝ) ^ (5 * (d - 1)) := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        rw [prefixOf_length]
        omega
      exact (hd_le.trans (hdiam.trans hpow)).trans (le_max_left _ _)
    | succ rem ih =>
      intro idx hlen
      rw [retractInf_succ]
      by_cases h1 : (σ idx).1 < M
      · by_cases h2 : (σ idx).2 < M
        · simp only [h1, h2, ↓reduceIte]
          simpa [prefixOf_succ] using ih (idx + 1) (by omega)
        · simp only [h1, h2, ↓reduceIte, evalItin_fin]
          have hc1 : (beamAt (prefixOf σ idx) (σ idx).1).point (dyadicSeq (σ idx).2) ∈
              starCone (prefixOf σ (idx + 1)) := by
            rw [prefixOf_succ, ← Beam.childCenter_def, ← starCenter_append_singleton]
            exact starCenter_mem_starCone _
          have hc2 : evalInf σ ∈ starCone (prefixOf σ (idx + 1)) :=
            evalInf_mem_starCone σ (idx + 1)
          have hd_le := Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded hc1 hc2
          have hdiam := starCone_diam_le (prefixOf σ (idx + 1)) (prefixOf_ne_nil (by omega))
          have hcs : coordSum (prefixOf σ (idx + 1)) =
              coordSum (prefixOf σ idx) + (σ idx).1 + (σ idx).2 := by
            rw [prefixOf_succ, coordSum_append, coordSum_cons, coordSum_nil]; omega
          have hpow : (1 / 2 : ℝ) ^ (5 * (prefixOf σ (idx + 1)).length +
              coordSum (prefixOf σ (idx + 1)) - 5) ≤ (1 / 2 : ℝ) ^ M := by
            refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
            rw [prefixOf_length, hcs]
            have := not_lt.mp h2
            omega
          have h8 : (1 / 2 : ℝ) ^ M ≤ 8 * (1 / 2 : ℝ) ^ M := by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
            linarith
          exact (hd_le.trans (hdiam.trans (hpow.trans h8))).trans (le_max_right _ _)
      · simp only [h1, ↓reduceIte, ← coe_itinEquiv, coe_itinOfStarCenter]
        have hc1 : starCenter (prefixOf σ idx) ∈ (beamAt (prefixOf σ idx) (σ idx).1).cone :=
          (beamAt _ _).segment_subset_cone (starCenter_mem_beamAt_segment _ _)
        have hc2 : evalInf σ ∈ (beamAt (prefixOf σ idx) (σ idx).1).cone := by
          have hmem := evalInf_mem_starCone σ (idx + 1)
          rw [prefixOf_succ] at hmem
          exact starCone_cons_subset_cone (prefixOf σ idx) (σ idx).1 (σ idx).2 hmem
        have hd_le := Metric.dist_le_diam_of_mem (beamAt _ _).isCompact_cone.isBounded hc1 hc2
        have hdiam := beamAt_cone_diam_le (prefixOf σ idx) (σ idx).1
        have hpow : (1 / 2 : ℝ) ^ (5 * (prefixOf σ idx).length +
            coordSum (prefixOf σ idx) + (σ idx).1) ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := not_lt.mp h1; omega)
        have hmul : 8 * (1 / 2 : ℝ) ^ (5 * (prefixOf σ idx).length +
            coordSum (prefixOf σ idx) + (σ idx).1) ≤ 8 * (1 / 2 : ℝ) ^ M := by gcongr
        exact (hd_le.trans (hdiam.trans hmul)).trans (le_max_right _ _)

end RetractProperties

end Papers.arxiv_2502_02778
