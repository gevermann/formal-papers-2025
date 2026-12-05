module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.Defs

/-!
# Subcube Closures, Closed Sets, and Nested Internally Spanned Sequences

This module formalizes the Section 2 subcube closure theory for `2`-neighbor bootstrap
percolation on the `q`-ary hypercube `Q_{n, q} = SimpleGraph.uniformHammingGraph n q`, under
standard Lean axioms:

1. **Subcube closure containment**: every subset of a subcube `c` has `2`-neighbor closure inside
   `c`, and every subset of `c₁ ∪ c₂` with `c₁.subcubeDist c₂ ≤ 2` has closure inside `c₁ ⊔ c₂`
   of dimension at most `c₁.dim + c₂.dim + 2`.
2. **Exact closure of two nearby subcubes**: `⟨c₁ ∪ c₂⟩ = c₁ ⊔ c₂` whenever
   `c₁.subcubeDist c₂ ≤ 2`.
3. **Closed sets and minimum seed cardinality**: `2`-neighbor closed sets are precisely unions of
   subcubes at pairwise distance at least `3`, and `⟨S⟩ = c` implies `c.dim + 2 ≤ 2 * S.card`.
4. **Internally spanned subcubes and nested sequences**: every `2`-neighbor percolating set
   produces a nested sequence of internally spanned subcubes from dimension `0` to `⊤` with
   `cs[j + 1] = cs[j] ⊔ ds[j]`, yielding an internally spanned subcube of dimension in `[k, 2k]`
   for every `k ≤ n`.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 252--336).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section BasicClosure

/-- If `S ⊆ c.vertFinset`, then the `2`-neighbor bootstrap closure of `S` in `Q_{n, q}` is
contained in `c.vertFinset` (`lemma:closed`, `main.tex:252`). -/
theorem neighborBootstrapClosure_subset_subcube {n q : ℕ} {S : Finset (Fin n → Fin q)}
    {c : HammingSubcube (Fin n) (Fin q)} (hS : S ⊆ c.vertFinset) :
    (uniformHammingGraph n q).neighborBootstrapClosure 2 S ⊆ c.vertFinset := by
  refine neighborBootstrapClosure_subset_of_isNeighborClosed hS ?_
  rw [isNeighborClosed_iff, uniformHammingGraph_eq_hammingGraph]
  exact HammingSubcube.neighborBootstrapStep_two_vertFinset c

/-- If `c₁.subcubeDist c₂ ≤ 2` and `S ⊆ c₁.vertFinset ∪ c₂.vertFinset`, then the `2`-neighbor
bootstrap closure of `S` is contained in `(c₁ ⊔ c₂).vertFinset` and
`(c₁ ⊔ c₂).dim ≤ c₁.dim + c₂.dim + 2` (`lemma:S`, `main.tex:263`). -/
theorem neighborBootstrapClosure_subset_sup_of_subcubeDist_le_two {n q : ℕ}
    {S : Finset (Fin n → Fin q)} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd : c₁.subcubeDist c₂ ≤ 2) (hS : S ⊆ c₁.vertFinset ∪ c₂.vertFinset) :
    (uniformHammingGraph n q).neighborBootstrapClosure 2 S ⊆ (c₁ ⊔ c₂).vertFinset ∧
      (c₁ ⊔ c₂).dim ≤ c₁.dim + c₂.dim + 2 := by
  refine ⟨neighborBootstrapClosure_subset_subcube ?_, ?_⟩
  · refine hS.trans fun x hx ↦ ?_
    simp only [Finset.mem_union, HammingSubcube.mem_vertFinset_iff] at hx ⊢
    exact HammingSubcube.verts_union_subset_verts_sup c₁ c₂ hx
  · exact (HammingSubcube.dim_sup_le_add_add_subcubeDist c₁ c₂).trans (Nat.add_le_add_left hd _)

/-- Any vertex having at least two neighbors in `A` lies in the `2`-neighbor bootstrap closure of
`A` (`claim:A be a subset`, `main.tex:286`). -/
theorem mem_neighborBootstrapClosure_of_two_neighbors {n q : ℕ}
    {A : Finset (Fin n → Fin q)} {u : Fin n → Fin q}
    (hdeg : 2 ≤ #{v ∈ A | (uniformHammingGraph n q).Adj u v}) :
    u ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2 A := by
  have hstep : u ∈ (uniformHammingGraph n q).neighborBootstrapStep 2 A :=
    mem_neighborBootstrapStep.mpr (Or.inr hdeg)
  change u ∈ (uniformHammingGraph n q).neighborBootstrapSet 2 A 1 at hstep
  exact neighborBootstrapSet_subset_neighborBootstrapClosure 2 A 1 hstep

private lemma mem_neighborBootstrapClosure_of_two_mem {n q : ℕ}
    {A : Finset (Fin n → Fin q)} {u v₁ v₂ : Fin n → Fin q}
    (hv₁ : v₁ ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2 A)
    (hv₂ : v₂ ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2 A)
    (hne : v₁ ≠ v₂)
    (ha₁ : (uniformHammingGraph n q).Adj u v₁)
    (ha₂ : (uniformHammingGraph n q).Adj u v₂) :
    u ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2 A := by
  classical
  let K := (uniformHammingGraph n q).neighborBootstrapClosure 2 A
  have hsub : ({v₁, v₂} : Finset (Fin n → Fin q)) ⊆
      K.filter fun v ↦ (uniformHammingGraph n q).Adj u v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hv₁, ha₁⟩
    · exact Finset.mem_filter.mpr ⟨hv₂, ha₂⟩
  have hdeg : 2 ≤ #{v ∈ K | (uniformHammingGraph n q).Adj u v} := by
    calc 2 = ({v₁, v₂} : Finset (Fin n → Fin q)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hstep : u ∈ (uniformHammingGraph n q).neighborBootstrapStep 2 K :=
    mem_neighborBootstrapStep.mpr (Or.inr hdeg)
  have hcl : (uniformHammingGraph n q).neighborBootstrapStep 2 K = K :=
    isNeighborClosed_iff.mp
      ((uniformHammingGraph n q).isNeighborClosed_neighborBootstrapClosure 2 A)
  rwa [hcl] at hstep

end BasicClosure

section TwoSubcubeClosure

private def conflictFinset {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ HammingSubcube.coordDist (c₁ i) (c₂ i) = 1

private lemma mem_conflictFinset {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} {i : Fin n} :
    i ∈ conflictFinset c₁ c₂ ↔ ∃ a b, c₁ i = some a ∧ c₂ i = some b ∧ a ≠ b := by
  simp only [conflictFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hc₁ : c₁ i with
  | none => simp [HammingSubcube.coordDist_none_left]
  | some a =>
    cases hc₂ : c₂ i with
    | none => simp [HammingSubcube.coordDist_none_right]
    | some b =>
      rw [HammingSubcube.coordDist_some_some]
      by_cases hab : a = b <;> simp [hab]

private lemma card_conflictFinset_eq_subcubeDist {n q : ℕ}
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (conflictFinset c₁ c₂).card = c₁.subcubeDist c₂ := by
  rw [conflictFinset, Finset.card_filter, HammingSubcube.subcubeDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle := HammingSubcube.coordDist_le_one (c₁ i) (c₂ i)
  cases h : HammingSubcube.coordDist (c₁ i) (c₂ i) with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp

private def mismatchFinset {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (u : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (∃ a, c₁ i = some a ∧ u i ≠ a) ∧ c₂ i = none

private lemma mem_mismatchFinset {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} {i : Fin n} :
    i ∈ mismatchFinset c₁ c₂ u ↔ ∃ a, c₁ i = some a ∧ c₂ i = none ∧ u i ≠ a := by
  simp only [mismatchFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨a, h₁, hne⟩, h₂⟩ ↦ ⟨a, h₁, h₂, hne⟩, fun ⟨a, h₁, h₂, hne⟩ ↦ ⟨⟨a, h₁, hne⟩, h₂⟩⟩

private lemma update_mem_sup_verts {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} (hu : u ∈ (c₁ ⊔ c₂).verts) {i : Fin n} (hnone : (c₁ ⊔ c₂) i = none)
    (a : Fin q) : Function.update u i a ∈ (c₁ ⊔ c₂).verts := by
  rw [HammingSubcube.mem_verts_iff]
  intro j b hj
  by_cases hji : j = i
  · subst hji; rw [hnone] at hj; cases hj
  · rw [Function.update_of_ne hji]; exact HammingSubcube.mem_verts_iff.mp hu j b hj

private lemma sup_eq_none_of_mem_mismatch {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} {i : Fin n} (hi : i ∈ mismatchFinset c₁ c₂ u) :
    (c₁ ⊔ c₂) i = none := by
  obtain ⟨a, h₁, h₂, -⟩ := mem_mismatchFinset.mp hi
  exact HammingSubcube.sup_apply_of_ne (by rw [h₁, h₂]; simp)

private lemma sup_eq_none_of_mem_conflict {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {i : Fin n} (hi : i ∈ conflictFinset c₁ c₂) :
    (c₁ ⊔ c₂) i = none := by
  obtain ⟨a, b, h₁, h₂, hab⟩ := mem_conflictFinset.mp hi
  exact HammingSubcube.sup_apply_of_ne (by rw [h₁, h₂]; simpa using hab)

private lemma mismatchFinset_update_self {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} {i : Fin n} {a : Fin q} (h₁ : c₁ i = some a) :
    mismatchFinset c₁ c₂ (Function.update u i a) = (mismatchFinset c₁ c₂ u).erase i := by
  ext j
  simp only [mem_mismatchFinset, Finset.mem_erase]
  by_cases hji : j = i
  · subst hji; simp [h₁]
  · simp [hji]

private lemma mismatchFinset_update_other {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} {i : Fin n} (h₁ : c₁ i ≠ none) (a : Fin q) :
    mismatchFinset c₂ c₁ (Function.update u i a) = mismatchFinset c₂ c₁ u := by
  ext j
  simp only [mem_mismatchFinset]
  by_cases hji : j = i
  · subst hji; simp [h₁]
  · simp [Function.update_of_ne hji]

private lemma mismatchFinset_update_conflict {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} {d : Fin n} (hd : d ∈ conflictFinset c₁ c₂) (x : Fin q) :
    mismatchFinset c₁ c₂ (Function.update u d x) = mismatchFinset c₁ c₂ u := by
  obtain ⟨_, _, _, h₂, _⟩ := mem_conflictFinset.mp hd
  exact mismatchFinset_update_other (by simp [h₂]) x

private lemma mem_verts_of_mismatch_empty {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {u : Fin n → Fin q} (hu : u ∈ (c₁ ⊔ c₂).verts) (hm : mismatchFinset c₁ c₂ u = ∅)
    (hD : ∀ d ∈ conflictFinset c₁ c₂, ∀ a, c₁ d = some a → u d = a) :
    u ∈ c₁.verts := by
  rw [HammingSubcube.mem_verts_iff]
  intro i a h₁
  cases h₂ : c₂ i with
  | none =>
    by_contra hne
    have hi : i ∈ mismatchFinset c₁ c₂ u := mem_mismatchFinset.mpr ⟨a, h₁, h₂, hne⟩
    rw [hm] at hi
    simp at hi
  | some b =>
    by_cases hab : a = b
    · have hsup : (c₁ ⊔ c₂) i = some a := by
        rw [HammingSubcube.sup_apply_of_eq (by rw [h₁, h₂, hab]), h₁]
      exact HammingSubcube.mem_verts_iff.mp hu i a hsup
    · have hi : i ∈ conflictFinset c₁ c₂ := mem_conflictFinset.mpr ⟨a, b, h₁, h₂, hab⟩
      exact hD i hi a h₁

private lemma sup_closure_base {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd : c₁.subcubeDist c₂ ≤ 2) {u : Fin n → Fin q} (hu : u ∈ (c₁ ⊔ c₂).verts)
    (hm₁ : mismatchFinset c₁ c₂ u = ∅) (hm₂ : mismatchFinset c₂ c₁ u = ∅) :
    u ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2 (c₁.vertFinset ∪ c₂.vertFinset) := by
  classical
  let K := (uniformHammingGraph n q).neighborBootstrapClosure 2 (c₁.vertFinset ∪ c₂.vertFinset)
  have hmem₁ : ∀ v, v ∈ c₁.verts → v ∈ K := fun v hv ↦
    subset_neighborBootstrapClosure 2 _ (Finset.mem_union_left _
      (HammingSubcube.mem_vertFinset_iff.mpr hv))
  have hmem₂ : ∀ v, v ∈ c₂.verts → v ∈ K := fun v hv ↦
    subset_neighborBootstrapClosure 2 _ (Finset.mem_union_right _
      (HammingSubcube.mem_vertFinset_iff.mpr hv))
  have hcard : (conflictFinset c₁ c₂).card ≤ 2 := by
    rwa [card_conflictFinset_eq_subcubeDist]
  have hD_cases : (conflictFinset c₁ c₂).card = 0 ∨ (conflictFinset c₁ c₂).card = 1 ∨
      (conflictFinset c₁ c₂).card = 2 := by omega
  rcases hD_cases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    exact hmem₁ u
      (mem_verts_of_mismatch_empty hu hm₁ (fun d hd' ↦ by rw [h0] at hd'; simp at hd'))
  · obtain ⟨d, hD⟩ := Finset.card_eq_one.mp h1
    have hd_mem : d ∈ conflictFinset c₁ c₂ := hD ▸ Finset.mem_singleton_self d
    obtain ⟨a, b, h₁, h₂, hab⟩ := mem_conflictFinset.mp hd_mem
    by_cases hua : u d = a
    · refine hmem₁ u (mem_verts_of_mismatch_empty hu hm₁ fun d' hd' a' ha' ↦ ?_)
      rw [hD, Finset.mem_singleton] at hd'; subst hd'
      rw [h₁, Option.some.injEq] at ha'; exact ha' ▸ hua
    · by_cases hub : u d = b
      · refine hmem₂ u
          (mem_verts_of_mismatch_empty (by rwa [sup_comm]) hm₂ fun d' hd' b' hb' ↦ ?_)
        have hd'' : d' ∈ conflictFinset c₁ c₂ := by
          obtain ⟨x, y, hx, hy, hxy⟩ := mem_conflictFinset.mp hd'
          exact mem_conflictFinset.mpr ⟨y, x, hy, hx, hxy.symm⟩
        rw [hD, Finset.mem_singleton] at hd''; subst hd''
        rw [h₂, Option.some.injEq] at hb'; exact hb' ▸ hub
      · have hsupd : (c₁ ⊔ c₂) d = none := sup_eq_none_of_mem_conflict hd_mem
        let v₁ := Function.update u d a
        let v₂ := Function.update u d b
        have hv₁_verts : v₁ ∈ c₁.verts := by
          refine mem_verts_of_mismatch_empty (update_mem_sup_verts hu hsupd a) ?_ ?_
          · rw [mismatchFinset_update_conflict hd_mem, hm₁]
          · intro d' hd' a' ha'
            rw [hD, Finset.mem_singleton] at hd'; subst hd'
            rw [h₁, Option.some.injEq] at ha'; subst ha'; simp [v₁]
        have hv₂_verts : v₂ ∈ c₂.verts := by
          refine mem_verts_of_mismatch_empty
            (by rw [sup_comm]; exact update_mem_sup_verts hu hsupd b) ?_ ?_
          · rw [mismatchFinset_update_other (by simp [h₁]), hm₂]
          · intro d' hd' b' hb'
            have hd'' : d' ∈ conflictFinset c₁ c₂ := by
              obtain ⟨x, y, hx, hy, hxy⟩ := mem_conflictFinset.mp hd'
              exact mem_conflictFinset.mpr ⟨y, x, hy, hx, hxy.symm⟩
            rw [hD, Finset.mem_singleton] at hd''; subst hd''
            rw [h₂, Option.some.injEq] at hb'; subst hb'; simp [v₂]
        have hne : v₁ ≠ v₂ := fun heq ↦ hab (by simpa [v₁, v₂] using congrFun heq d)
        exact mem_neighborBootstrapClosure_of_two_mem (hmem₁ v₁ hv₁_verts) (hmem₂ v₂ hv₂_verts)
          hne (adj_uniformHammingGraph_update u d (Ne.symm hua))
          (adj_uniformHammingGraph_update u d (Ne.symm hub))
  · obtain ⟨d₁, d₂, hdne, hD⟩ := Finset.card_eq_two.mp h2
    have hd₁_mem : d₁ ∈ conflictFinset c₁ c₂ := hD ▸ Finset.mem_insert_self d₁ {d₂}
    have hd₂_mem : d₂ ∈ conflictFinset c₁ c₂ :=
      hD ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₂)
    obtain ⟨a₁, b₁, hc₁₁, hc₂₁, hab₁⟩ := mem_conflictFinset.mp hd₁_mem
    obtain ⟨a₂, b₂, hc₁₂, hc₂₂, hab₂⟩ := mem_conflictFinset.mp hd₂_mem
    have hsup₁ : (c₁ ⊔ c₂) d₁ = none := sup_eq_none_of_mem_conflict hd₁_mem
    have hsup₂ : (c₁ ⊔ c₂) d₂ = none := sup_eq_none_of_mem_conflict hd₂_mem
    let Good (v : Fin n → Fin q) : Prop :=
      v ∈ (c₁ ⊔ c₂).verts ∧ mismatchFinset c₁ c₂ v = ∅ ∧ mismatchFinset c₂ c₁ v = ∅
    have hGood_u : Good u := ⟨hu, hm₁, hm₂⟩
    have hGood_upd₁ : ∀ {v} (x : Fin q), Good v → Good (Function.update v d₁ x) := by
      intro v x ⟨hv, hmv₁, hmv₂⟩
      exact ⟨update_mem_sup_verts hv hsup₁ x,
        by rw [mismatchFinset_update_conflict hd₁_mem, hmv₁],
        by rw [mismatchFinset_update_other (by simp [hc₁₁]), hmv₂]⟩
    have hGood_upd₂ : ∀ {v} (x : Fin q), Good v → Good (Function.update v d₂ x) := by
      intro v x ⟨hv, hmv₁, hmv₂⟩
      exact ⟨update_mem_sup_verts hv hsup₂ x,
        by rw [mismatchFinset_update_conflict hd₂_mem, hmv₁],
        by rw [mismatchFinset_update_other (by simp [hc₁₂]), hmv₂]⟩
    have mem_aa : ∀ {v}, Good v → v d₁ = a₁ → v d₂ = a₂ → v ∈ K := by
      intro v ⟨hv, hmv₁, _⟩ hv₁ hv₂
      refine hmem₁ v (mem_verts_of_mismatch_empty hv hmv₁ fun d hd' a ha ↦ ?_)
      rw [hD, Finset.mem_insert, Finset.mem_singleton] at hd'
      rcases hd' with rfl | rfl
      · rw [hc₁₁, Option.some.injEq] at ha; exact ha ▸ hv₁
      · rw [hc₁₂, Option.some.injEq] at ha; exact ha ▸ hv₂
    have mem_bb : ∀ {v}, Good v → v d₁ = b₁ → v d₂ = b₂ → v ∈ K := by
      intro v ⟨hv, _, hmv₂⟩ hv₁ hv₂
      refine hmem₂ v (mem_verts_of_mismatch_empty (by rwa [sup_comm]) hmv₂ fun d hd' b hb ↦ ?_)
      have hd'' : d ∈ conflictFinset c₁ c₂ := by
        obtain ⟨x, y, hx, hy, hxy⟩ := mem_conflictFinset.mp hd'
        exact mem_conflictFinset.mpr ⟨y, x, hy, hx, hxy.symm⟩
      rw [hD, Finset.mem_insert, Finset.mem_singleton] at hd''
      rcases hd'' with rfl | rfl
      · rw [hc₂₁, Option.some.injEq] at hb; exact hb ▸ hv₁
      · rw [hc₂₂, Option.some.injEq] at hb; exact hb ▸ hv₂
    have mem_ab : ∀ {v}, Good v → v d₁ = a₁ → v d₂ = b₂ → v ∈ K := by
      intro v hv hv₁ hv₂
      let w₁ := Function.update v d₂ a₂
      let w₂ := Function.update v d₁ b₁
      have hw₁ : w₁ ∈ K := mem_aa (hGood_upd₂ a₂ hv) (by simp [w₁, hdne, hv₁]) (by simp [w₁])
      have hw₂ : w₂ ∈ K := mem_bb (hGood_upd₁ b₁ hv) (by simp [w₂]) (by simp [w₂, hdne.symm, hv₂])
      have hne : w₁ ≠ w₂ := fun h ↦ hab₁ (by simpa [w₁, w₂, hdne, hv₁] using congrFun h d₁)
      exact mem_neighborBootstrapClosure_of_two_mem hw₁ hw₂ hne
        (adj_uniformHammingGraph_update v d₂ (hv₂ ▸ hab₂))
        (adj_uniformHammingGraph_update v d₁ (hv₁ ▸ hab₁.symm))
    have mem_ba : ∀ {v}, Good v → v d₁ = b₁ → v d₂ = a₂ → v ∈ K := by
      intro v hv hv₁ hv₂
      let w₁ := Function.update v d₁ a₁
      let w₂ := Function.update v d₂ b₂
      have hw₁ : w₁ ∈ K := mem_aa (hGood_upd₁ a₁ hv) (by simp [w₁]) (by simp [w₁, hdne.symm, hv₂])
      have hw₂ : w₂ ∈ K := mem_bb (hGood_upd₂ b₂ hv) (by simp [w₂, hdne, hv₁]) (by simp [w₂])
      have hne : w₁ ≠ w₂ := fun h ↦ hab₁ (by simpa [w₁, w₂, hdne, hv₁] using congrFun h d₁)
      exact mem_neighborBootstrapClosure_of_two_mem hw₁ hw₂ hne
        (adj_uniformHammingGraph_update v d₁ (hv₁ ▸ hab₁))
        (adj_uniformHammingGraph_update v d₂ (hv₂ ▸ hab₂.symm))
    have mem_d₁_eq_a : ∀ {v}, Good v → v d₁ = a₁ → v ∈ K := by
      intro v hv hv₁
      by_cases hva : v d₂ = a₂
      · exact mem_aa hv hv₁ hva
      · by_cases hvb : v d₂ = b₂
        · exact mem_ab hv hv₁ hvb
        · let w₁ := Function.update v d₂ a₂
          let w₂ := Function.update v d₂ b₂
          have hw₁ : w₁ ∈ K := mem_aa (hGood_upd₂ a₂ hv) (by simp [w₁, hdne, hv₁]) (by simp [w₁])
          have hw₂ : w₂ ∈ K := mem_ab (hGood_upd₂ b₂ hv) (by simp [w₂, hdne, hv₁]) (by simp [w₂])
          have hne : w₁ ≠ w₂ := fun h ↦ hab₂ (by simpa [w₁, w₂] using congrFun h d₂)
          exact mem_neighborBootstrapClosure_of_two_mem hw₁ hw₂ hne
            (adj_uniformHammingGraph_update v d₂ (Ne.symm hva))
            (adj_uniformHammingGraph_update v d₂ (Ne.symm hvb))
    have mem_d₁_eq_b : ∀ {v}, Good v → v d₁ = b₁ → v ∈ K := by
      intro v hv hv₁
      by_cases hva : v d₂ = a₂
      · exact mem_ba hv hv₁ hva
      · by_cases hvb : v d₂ = b₂
        · exact mem_bb hv hv₁ hvb
        · let w₁ := Function.update v d₂ a₂
          let w₂ := Function.update v d₂ b₂
          have hw₁ : w₁ ∈ K := mem_ba (hGood_upd₂ a₂ hv) (by simp [w₁, hdne, hv₁]) (by simp [w₁])
          have hw₂ : w₂ ∈ K := mem_bb (hGood_upd₂ b₂ hv) (by simp [w₂, hdne, hv₁]) (by simp [w₂])
          have hne : w₁ ≠ w₂ := fun h ↦ hab₂ (by simpa [w₁, w₂] using congrFun h d₂)
          exact mem_neighborBootstrapClosure_of_two_mem hw₁ hw₂ hne
            (adj_uniformHammingGraph_update v d₂ (Ne.symm hva))
            (adj_uniformHammingGraph_update v d₂ (Ne.symm hvb))
    have mem_d₂_eq_b : ∀ {v}, Good v → v d₂ = b₂ → v ∈ K := by
      intro v hv hv₂
      by_cases hva : v d₁ = a₁
      · exact mem_ab hv hva hv₂
      · by_cases hvb : v d₁ = b₁
        · exact mem_bb hv hvb hv₂
        · let w₁ := Function.update v d₁ a₁
          let w₂ := Function.update v d₁ b₁
          have hw₁ : w₁ ∈ K :=
            mem_ab (hGood_upd₁ a₁ hv) (by simp [w₁]) (by simp [w₁, hdne.symm, hv₂])
          have hw₂ : w₂ ∈ K :=
            mem_bb (hGood_upd₁ b₁ hv) (by simp [w₂]) (by simp [w₂, hdne.symm, hv₂])
          have hne : w₁ ≠ w₂ := fun h ↦ hab₁ (by simpa [w₁, w₂] using congrFun h d₁)
          exact mem_neighborBootstrapClosure_of_two_mem hw₁ hw₂ hne
            (adj_uniformHammingGraph_update v d₁ (Ne.symm hva))
            (adj_uniformHammingGraph_update v d₁ (Ne.symm hvb))
    by_cases hu₁a : u d₁ = a₁
    · exact mem_d₁_eq_a hGood_u hu₁a
    · by_cases hu₁b : u d₁ = b₁
      · exact mem_d₁_eq_b hGood_u hu₁b
      · by_cases hu₂b : u d₂ = b₂
        · exact mem_d₂_eq_b hGood_u hu₂b
        · let w₁ := Function.update u d₁ a₁
          let w₂ := Function.update u d₂ b₂
          have hw₁ : w₁ ∈ K := mem_d₁_eq_a (hGood_upd₁ a₁ hGood_u) (by simp [w₁])
          have hw₂ : w₂ ∈ K := mem_d₂_eq_b (hGood_upd₂ b₂ hGood_u) (by simp [w₂])
          have hne : w₁ ≠ w₂ := fun h ↦ hu₁a (by simpa [w₁, w₂, hdne] using (congrFun h d₁).symm)
          exact mem_neighborBootstrapClosure_of_two_mem hw₁ hw₂ hne
            (adj_uniformHammingGraph_update u d₁ (Ne.symm hu₁a))
            (adj_uniformHammingGraph_update u d₂ (Ne.symm hu₂b))

private lemma sup_closure_of_mismatch_right_empty {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd : c₁.subcubeDist c₂ ≤ 2) :
    ∀ k₁ : ℕ, ∀ u : Fin n → Fin q, u ∈ (c₁ ⊔ c₂).verts →
      mismatchFinset c₂ c₁ u = ∅ → (mismatchFinset c₁ c₂ u).card = k₁ →
      u ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2
        (c₁.vertFinset ∪ c₂.vertFinset) := by
  classical
  intro k₁
  induction k₁ with
  | zero =>
    intro u hu hm₂ hk₁
    rw [Finset.card_eq_zero] at hk₁
    exact sup_closure_base hd hu hk₁ hm₂
  | succ k₁ ih₁ =>
    let conflict₂ (v : Fin n → Fin q) : Finset (Fin n) :=
      (conflictFinset c₁ c₂).filter fun d ↦ some (v d) ≠ c₂ d
    have hinner : ∀ k₂ : ℕ, ∀ u : Fin n → Fin q, u ∈ (c₁ ⊔ c₂).verts →
        mismatchFinset c₂ c₁ u = ∅ → (mismatchFinset c₁ c₂ u).card = k₁ + 1 →
        (conflict₂ u).card = k₂ →
        u ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2
          (c₁.vertFinset ∪ c₂.vertFinset) := by
      intro k₂
      induction k₂ with
      | zero =>
        intro u hu hm₂ _ hk₂
        rw [Finset.card_eq_zero] at hk₂
        have hverts : u ∈ c₂.verts := by
          refine mem_verts_of_mismatch_empty (by rwa [sup_comm]) hm₂ fun d hd b hb ↦ ?_
          have hd' : d ∈ conflictFinset c₁ c₂ := by
            obtain ⟨x, y, hx, hy, hxy⟩ := mem_conflictFinset.mp hd
            exact mem_conflictFinset.mpr ⟨y, x, hy, hx, hxy.symm⟩
          by_contra hne
          have hmem : d ∈ conflict₂ u :=
            Finset.mem_filter.mpr ⟨hd', by rw [hb]; exact fun h ↦ hne (Option.some.inj h)⟩
          rw [hk₂] at hmem
          simp at hmem
        exact subset_neighborBootstrapClosure 2 _
          (Finset.mem_union_right _ (HammingSubcube.mem_vertFinset_iff.mpr hverts))
      | succ k₂ ih₂ =>
        intro u hu hm₂ hk₁ hk₂
        have hpos₁ : (mismatchFinset c₁ c₂ u).Nonempty := Finset.card_pos.mp (by omega)
        have hpos₂ : (conflict₂ u).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i₁, hi₁⟩ := hpos₁
        obtain ⟨d, hd⟩ := hpos₂
        obtain ⟨a, hc₁i, hc₂i, hua⟩ := mem_mismatchFinset.mp hi₁
        obtain ⟨hd_conf, hdc⟩ := Finset.mem_filter.mp hd
        obtain ⟨a', b, hc₁d, hc₂d, hab⟩ := mem_conflictFinset.mp hd_conf
        have hub : u d ≠ b := fun h ↦ hdc (by rw [h, hc₂d])
        let v₁ := Function.update u i₁ a
        let v₂ := Function.update u d b
        have hv₁_verts : v₁ ∈ (c₁ ⊔ c₂).verts :=
          update_mem_sup_verts hu (sup_eq_none_of_mem_mismatch hi₁) a
        have hv₁_hm₂ : mismatchFinset c₂ c₁ v₁ = ∅ := by
          rw [mismatchFinset_update_other (by simp [hc₁i]), hm₂]
        have hv₁_card : (mismatchFinset c₁ c₂ v₁).card = k₁ := by
          rw [mismatchFinset_update_self hc₁i]
          have hsub := Finset.card_erase_add_one hi₁
          omega
        have hv₁ : v₁ ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2
            (c₁.vertFinset ∪ c₂.vertFinset) := ih₁ v₁ hv₁_verts hv₁_hm₂ hv₁_card
        have hv₂_verts : v₂ ∈ (c₁ ⊔ c₂).verts :=
          update_mem_sup_verts hu (sup_eq_none_of_mem_conflict hd_conf) b
        have hv₂_hm₂ : mismatchFinset c₂ c₁ v₂ = ∅ := by
          rw [mismatchFinset_update_other (by simp [hc₁d]), hm₂]
        have hv₂_card : (mismatchFinset c₁ c₂ v₂).card = k₁ + 1 := by
          rw [mismatchFinset_update_conflict hd_conf, hk₁]
        have hv₂_conf : conflict₂ v₂ = (conflict₂ u).erase d := by
          ext j
          simp only [conflict₂, Finset.mem_filter, Finset.mem_erase]
          by_cases hjd : j = d
          · subst hjd; simp [v₂, hc₂d]
          · simp [v₂, hjd]
        have hv₂_conf_card : (conflict₂ v₂).card = k₂ := by
          rw [hv₂_conf]
          have hsub := Finset.card_erase_add_one hd
          omega
        have hv₂ : v₂ ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2
            (c₁.vertFinset ∪ c₂.vertFinset) :=
          ih₂ v₂ hv₂_verts hv₂_hm₂ hv₂_card hv₂_conf_card
        have hid : i₁ ≠ d := fun heq ↦ by rw [heq, hc₂d] at hc₂i; simp at hc₂i
        have hne : v₁ ≠ v₂ := fun heq ↦
          hua (by simpa [v₁, v₂, hid] using (congrFun heq i₁).symm)
        exact mem_neighborBootstrapClosure_of_two_mem hv₁ hv₂ hne
          (adj_uniformHammingGraph_update u i₁ hua.symm)
          (adj_uniformHammingGraph_update u d hub.symm)
    intro u hu hm₂ hk₁
    exact hinner (conflict₂ u).card u hu hm₂ hk₁ rfl

/-- The `2`-neighbor bootstrap closure of the union of two subcubes at distance at most `2` equals
their cubical join `c₁ ⊔ c₂` (`lemma:Q^x Q^y`, `main.tex:272`). -/
theorem neighborBootstrapClosure_union_subcube_eq_sup {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd : c₁.subcubeDist c₂ ≤ 2) :
    (uniformHammingGraph n q).neighborBootstrapClosure 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).vertFinset := by
  refine Finset.Subset.antisymm
    (neighborBootstrapClosure_subset_sup_of_subcubeDist_le_two hd Subset.rfl).1 ?_
  have hmain : ∀ s : ℕ, ∀ u : Fin n → Fin q, u ∈ (c₁ ⊔ c₂).verts →
      (mismatchFinset c₁ c₂ u).card + (mismatchFinset c₂ c₁ u).card = s →
      u ∈ (uniformHammingGraph n q).neighborBootstrapClosure 2
        (c₁.vertFinset ∪ c₂.vertFinset) := by
    intro s
    induction s with
    | zero =>
      intro u hu hs
      have hm₁ : mismatchFinset c₁ c₂ u = ∅ := Finset.card_eq_zero.mp (by omega)
      have hm₂ : mismatchFinset c₂ c₁ u = ∅ := Finset.card_eq_zero.mp (by omega)
      exact sup_closure_base hd hu hm₁ hm₂
    | succ s ih =>
      intro u hu hs
      by_cases hm₁ : (mismatchFinset c₁ c₂ u).card = 0
      · have hm₁' : mismatchFinset c₁ c₂ u = ∅ := Finset.card_eq_zero.mp hm₁
        have hsym := sup_closure_of_mismatch_right_empty
          (by rwa [HammingSubcube.subcubeDist_comm])
          (mismatchFinset c₂ c₁ u).card u (by rwa [sup_comm]) hm₁' rfl
        rwa [Finset.union_comm] at hsym
      · by_cases hm₂ : (mismatchFinset c₂ c₁ u).card = 0
        · exact sup_closure_of_mismatch_right_empty hd _ u hu (Finset.card_eq_zero.mp hm₂) rfl
        · obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm₁)
          obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm₂)
          obtain ⟨a, hc₁₁, hc₂₁, hua⟩ := mem_mismatchFinset.mp hi₁
          obtain ⟨b, hc₂₂, hc₁₂, hub⟩ := mem_mismatchFinset.mp hi₂
          let v₁ := Function.update u i₁ a
          let v₂ := Function.update u i₂ b
          have hv₁_card :
              (mismatchFinset c₁ c₂ v₁).card + (mismatchFinset c₂ c₁ v₁).card = s := by
            rw [mismatchFinset_update_self hc₁₁, mismatchFinset_update_other (by simp [hc₁₁])]
            have hsub := Finset.card_erase_add_one hi₁
            omega
          have hv₂_card :
              (mismatchFinset c₁ c₂ v₂).card + (mismatchFinset c₂ c₁ v₂).card = s := by
            rw [mismatchFinset_update_self hc₂₂, mismatchFinset_update_other (by simp [hc₂₂])]
            have hsub := Finset.card_erase_add_one hi₂
            omega
          have hv₁ := ih v₁ (update_mem_sup_verts hu (sup_eq_none_of_mem_mismatch hi₁) a) hv₁_card
          have hv₂ := ih v₂
            (update_mem_sup_verts hu (by rw [sup_comm]; exact sup_eq_none_of_mem_mismatch hi₂) b)
            hv₂_card
          have hii : i₁ ≠ i₂ := fun heq ↦ by rw [heq, hc₁₂] at hc₁₁; simp at hc₁₁
          have hne : v₁ ≠ v₂ := fun heq ↦
            hua (by simpa [v₁, v₂, hii] using (congrFun heq i₁).symm)
          exact mem_neighborBootstrapClosure_of_two_mem hv₁ hv₂ hne
            (adj_uniformHammingGraph_update u i₁ hua.symm)
            (adj_uniformHammingGraph_update u i₂ hub.symm)
  intro u hu
  exact hmain _ u (HammingSubcube.mem_vertFinset_iff.mp hu) rfl

end TwoSubcubeClosure

section ClosedAndSeedBound

private lemma dim_lt_of_lt {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (h : c₁ < c₂) : c₁.dim < c₂.dim := by
  rw [HammingSubcube.dim_eq_card_freeFinset, HammingSubcube.dim_eq_card_freeFinset]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨HammingSubcube.freeFinset_mono h.le, fun heq ↦ h.ne (HammingSubcube.ext fun i ↦ ?_)⟩)
  cases hc₂ : c₂ i with
  | none =>
    have hi : i ∈ c₁.freeFinset := heq.symm ▸ (HammingSubcube.mem_freeFinset_iff.mpr hc₂)
    exact HammingSubcube.mem_freeFinset_iff.mp hi
  | some a => exact h.le i a hc₂

/-- A subset `S` of `Q_{n, q}` is `2`-neighbor closed if and only if it is a union of subcubes at
pairwise subcube distance at least `3` (`lemma:The only subsets` (i), `main.tex:319`). -/
theorem isNeighborClosed_two_iff_exists_pairwise_dist_ge_three {n q : ℕ}
    {S : Finset (Fin n → Fin q)} :
    (uniformHammingGraph n q).IsNeighborClosed 2 S ↔
      ∃ C : Finset (HammingSubcube (Fin n) (Fin q)),
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 3 ≤ c₁.subcubeDist c₂) ∧
          S = C.biUnion HammingSubcube.vertFinset := by
  classical
  constructor
  · intro hS
    let F : Finset (HammingSubcube (Fin n) (Fin q)) :=
      Finset.univ.filter fun c ↦ c.vertFinset ⊆ S
    let C : Finset (HammingSubcube (Fin n) (Fin q)) :=
      F.filter fun c ↦ ∀ d ∈ F, c ≤ d → d = c
    refine ⟨C, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, Finset.Subset.antisymm ?_ ?_⟩
    · by_contra! hle
      have hc₁F : c₁ ∈ F := (Finset.mem_filter.mp hc₁).1
      have hc₂F : c₂ ∈ F := (Finset.mem_filter.mp hc₂).1
      have hmax₁ := (Finset.mem_filter.mp hc₁).2
      have hmax₂ := (Finset.mem_filter.mp hc₂).2
      have hsub : c₁.vertFinset ∪ c₂.vertFinset ⊆ S :=
        Finset.union_subset (Finset.mem_filter.mp hc₁F).2 (Finset.mem_filter.mp hc₂F).2
      have hsupS : (c₁ ⊔ c₂).vertFinset ⊆ S := by
        rw [← neighborBootstrapClosure_union_subcube_eq_sup (Nat.le_of_lt_succ hle)]
        exact neighborBootstrapClosure_subset_of_isNeighborClosed hsub hS
      have hsupF : c₁ ⊔ c₂ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupS⟩
      exact hne ((hmax₁ (c₁ ⊔ c₂) hsupF le_sup_left).symm.trans
        (hmax₂ (c₁ ⊔ c₂) hsupF le_sup_right))
    · intro x hx
      let P := F.filter fun d ↦ HammingSubcube.vertex x ≤ d
      have hP : P.Nonempty := by
        refine ⟨HammingSubcube.vertex x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, le_rfl⟩⟩
        intro y hy
        rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.verts_vertex,
          Set.mem_singleton_iff] at hy
        exact hy ▸ hx
      obtain ⟨m, hmP, hm_max⟩ := Finset.exists_max_image P HammingSubcube.dim hP
      obtain ⟨hmF, hxm⟩ := Finset.mem_filter.mp hmP
      have hmC : m ∈ C := by
        refine Finset.mem_filter.mpr ⟨hmF, fun d hd hmd ↦ ?_⟩
        by_contra hne
        have hdP : d ∈ P := Finset.mem_filter.mpr ⟨hd, hxm.trans hmd⟩
        have hlt := dim_lt_of_lt (lt_of_le_of_ne hmd (Ne.symm hne))
        have hle := hm_max d hdP
        omega
      refine Finset.mem_biUnion.mpr ⟨m, hmC, HammingSubcube.mem_vertFinset_iff.mpr ?_⟩
      exact HammingSubcube.vertex_le_iff.mp hxm
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 hxc
  · rintro ⟨C, hdist, rfl⟩
    rw [isNeighborClosed_iff_forall]
    intro u hu
    by_contra! hge
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hge)
    obtain ⟨hv₁C, hadj₁⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨hv₂C, hadj₂⟩ := Finset.mem_filter.mp hv₂
    obtain ⟨c₁, hc₁, hvc₁⟩ := Finset.mem_biUnion.mp hv₁C
    obtain ⟨c₂, hc₂, hvc₂⟩ := Finset.mem_biUnion.mp hv₂C
    by_cases hceq : c₁ = c₂
    · subst hceq
      have hu_not : u ∉ c₁.verts := fun h ↦
        hu (Finset.mem_biUnion.mpr ⟨c₁, hc₁, HammingSubcube.mem_vertFinset_iff.mpr h⟩)
      have hsub : ({v₁, v₂} : Finset (Fin n → Fin q)) ⊆
          c₁.vertFinset.filter fun w ↦ (hammingGraph (Fin n) (Fin q)).Adj u w := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hvc₁, hadj₁⟩
        · exact Finset.mem_filter.mpr ⟨hvc₂, hadj₂⟩
      have hcard := HammingSubcube.card_filter_adj_vertFinset_le_one hu_not
      have hpair : 2 ≤ ({v₁, v₂} : Finset (Fin n → Fin q)).card := (Finset.card_pair hne).ge
      exact absurd (hpair.trans ((Finset.card_le_card hsub).trans hcard)) (by decide)
    · have hd := hdist c₁ hc₁ c₂ hc₂ hceq
      have hd_le := HammingSubcube.subcubeDist_le_hammingDist
        (HammingSubcube.mem_vertFinset_iff.mp hvc₁)
        (HammingSubcube.mem_vertFinset_iff.mp hvc₂)
      have h1 : hammingDist v₁ u = 1 := by
        rw [hammingDist_comm, ← uniformHammingGraph_adj_iff_hammingDist_eq_one]
        exact hadj₁
      have h2 : hammingDist u v₂ = 1 :=
        uniformHammingGraph_adj_iff_hammingDist_eq_one.mp hadj₂
      have htri : hammingDist v₁ v₂ ≤ hammingDist v₁ u + hammingDist u v₂ :=
        hammingDist_triangle v₁ u v₂
      omega

private lemma mem_of_biUnion_eq_vertFinset {n q : ℕ} (hq : 2 ≤ q)
    {C : Finset (HammingSubcube (Fin n) (Fin q))} {c : HammingSubcube (Fin n) (Fin q)}
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 3 ≤ c₁.subcubeDist c₂)
    (hunion : C.biUnion HammingSubcube.vertFinset = c.vertFinset) :
    c ∈ C := by
  have : NeZero q := ⟨by omega⟩
  have hnt : Nontrivial (Fin q) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h⟩⟩
  obtain ⟨x, hx⟩ := c.verts_nonempty
  have hx' : x ∈ C.biUnion HammingSubcube.vertFinset :=
    hunion.symm ▸ HammingSubcube.mem_vertFinset_iff.mpr hx
  obtain ⟨d₁, hd₁, hxd₁⟩ := Finset.mem_biUnion.mp hx'
  by_cases heq : d₁ = c
  · exact heq ▸ hd₁
  · have hle : d₁ ≤ c := by
      rw [HammingSubcube.le_iff_verts_subset]
      intro z hz
      have hz' : z ∈ C.biUnion HammingSubcube.vertFinset :=
        Finset.mem_biUnion.mpr ⟨d₁, hd₁, HammingSubcube.mem_vertFinset_iff.mpr hz⟩
      rw [hunion, HammingSubcube.mem_vertFinset_iff] at hz'
      exact hz'
    have hdiff : ∃ i, d₁ i ≠ c i := by
      by_contra hall; push Not at hall; exact heq (HammingSubcube.ext hall)
    obtain ⟨i, hi⟩ := hdiff
    have hci : c i = none := by
      rcases HammingSubcube.le_iff_forall_eq_or_eq_none.mp hle i with h | h
      · exact absurd h hi
      · exact h
    cases hd₁i : d₁ i with
    | none => exact absurd (hd₁i.trans hci.symm) hi
    | some a =>
      obtain ⟨b, hba⟩ := exists_ne a
      let y := Function.update x i b
      have hy_verts : y ∈ c.verts := by
        rw [HammingSubcube.mem_verts_iff]
        intro j a' hj
        have hji : j ≠ i := fun h ↦ by rw [h, hci] at hj; cases hj
        dsimp only [y]
        rw [Function.update_of_ne hji]
        exact HammingSubcube.mem_verts_iff.mp hx j a' hj
      have hy' : y ∈ C.biUnion HammingSubcube.vertFinset :=
        hunion.symm ▸ HammingSubcube.mem_vertFinset_iff.mpr hy_verts
      obtain ⟨d₂, hd₂, hyd₂⟩ := Finset.mem_biUnion.mp hy'
      have hdne : d₁ ≠ d₂ := by
        rintro rfl
        have hya :=
          HammingSubcube.mem_verts_iff.mp (HammingSubcube.mem_vertFinset_iff.mp hyd₂) i a hd₁i
        have hyi : y i = b := by simp [y]
        exact hba (hyi.symm.trans hya)
      have h3 := hdist d₁ hd₁ d₂ hd₂ hdne
      have hdist_le := HammingSubcube.subcubeDist_le_hammingDist
        (HammingSubcube.mem_vertFinset_iff.mp hxd₁)
        (HammingSubcube.mem_vertFinset_iff.mp hyd₂)
      have hxa : x i = a :=
        HammingSubcube.mem_verts_iff.mp (HammingSubcube.mem_vertFinset_iff.mp hxd₁) i a hd₁i
      have hadj : (uniformHammingGraph n q).Adj x y :=
        adj_uniformHammingGraph_update x i (hxa ▸ hba)
      have hxy : hammingDist x y = 1 :=
        uniformHammingGraph_adj_iff_hammingDist_eq_one.mp hadj
      omega

private lemma closure_biUnion_mergeStep {n q : ℕ}
    {C : Finset (HammingSubcube (Fin n) (Fin q))}
    {d₁ d₂ : HammingSubcube (Fin n) (Fin q)}
    (hd₁ : d₁ ∈ C) (hd₂ : d₂ ∈ C) (hdist : d₁.subcubeDist d₂ ≤ 2) :
    (uniformHammingGraph n q).neighborBootstrapClosure 2
        ((insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)).biUnion HammingSubcube.vertFinset) =
      (uniformHammingGraph n q).neighborBootstrapClosure 2
        (C.biUnion HammingSubcube.vertFinset) := by
  let C' := insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)
  refine Finset.Subset.antisymm ?_ (neighborBootstrapClosure_mono 2 fun x hx ↦ ?_)
  · have hsub : C'.biUnion HammingSubcube.vertFinset ⊆
        (uniformHammingGraph n q).neighborBootstrapClosure 2
          (C.biUnion HammingSubcube.vertFinset) := by
      intro x hx
      obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · rw [← neighborBootstrapClosure_union_subcube_eq_sup hdist] at hxd
        refine neighborBootstrapClosure_mono 2 (fun y hy ↦ ?_) hxd
        rcases Finset.mem_union.mp hy with hy₁ | hy₂
        · exact Finset.mem_biUnion.mpr ⟨d₁, hd₁, hy₁⟩
        · exact Finset.mem_biUnion.mpr ⟨d₂, hd₂, hy₂⟩
      · have hdC : d ∈ C :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd')
        exact subset_neighborBootstrapClosure 2 _ (Finset.mem_biUnion.mpr ⟨d, hdC, hxd⟩)
    calc (uniformHammingGraph n q).neighborBootstrapClosure 2
          (C'.biUnion HammingSubcube.vertFinset)
        ⊆ (uniformHammingGraph n q).neighborBootstrapClosure 2
            ((uniformHammingGraph n q).neighborBootstrapClosure 2
              (C.biUnion HammingSubcube.vertFinset)) := neighborBootstrapClosure_mono 2 hsub
      _ = _ := neighborBootstrapClosure_idem 2 _
  · obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hx
    by_cases h1 : d = d₁
    · rw [h1] at hxd
      refine Finset.mem_biUnion.mpr ⟨d₁ ⊔ d₂, Finset.mem_insert_self _ _, ?_⟩
      exact HammingSubcube.mem_vertFinset_iff.mpr
        (HammingSubcube.verts_subset_verts_sup_left _ _
          (HammingSubcube.mem_vertFinset_iff.mp hxd))
    · by_cases h2 : d = d₂
      · rw [h2] at hxd
        refine Finset.mem_biUnion.mpr ⟨d₁ ⊔ d₂, Finset.mem_insert_self _ _, ?_⟩
        exact HammingSubcube.mem_vertFinset_iff.mpr
          (HammingSubcube.verts_subset_verts_sup_right _ _
            (HammingSubcube.mem_vertFinset_iff.mp hxd))
      · refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hd⟩⟩), hxd⟩

private lemma exists_pairwise_dist_ge_three_of_mergeClosed {n q : ℕ}
    (Q : Finset (HammingSubcube (Fin n) (Fin q)) → Prop)
    (hstep : ∀ C d₁ d₂, Q C → d₁ ∈ C → d₂ ∈ C → d₁ ≠ d₂ → d₁.subcubeDist d₂ ≤ 2 →
      Q (insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂))) :
    ∀ k : ℕ, ∀ C : Finset (HammingSubcube (Fin n) (Fin q)), C.card ≤ k → Q C →
      ∃ C' : Finset (HammingSubcube (Fin n) (Fin q)),
        Q C' ∧
        (uniformHammingGraph n q).neighborBootstrapClosure 2
          (C'.biUnion HammingSubcube.vertFinset) =
        (uniformHammingGraph n q).neighborBootstrapClosure 2
          (C.biUnion HammingSubcube.vertFinset) ∧
        (∀ c₁ ∈ C', ∀ c₂ ∈ C', c₁ ≠ c₂ → 3 ≤ c₁.subcubeDist c₂) := by
  intro k
  induction k with
  | zero =>
    intro C hcard hQ
    have h0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst h0
    exact ⟨∅, hQ, rfl, fun _ h ↦ by simp at h⟩
  | succ k ih =>
    intro C hcard hQ
    by_cases hex : ∃ d₁ ∈ C, ∃ d₂ ∈ C, d₁ ≠ d₂ ∧ d₁.subcubeDist d₂ ≤ 2
    · obtain ⟨d₁, hd₁, d₂, hd₂, hne, hdist⟩ := hex
      have hd₂_erase : d₂ ∈ C.erase d₁ := Finset.mem_erase.mpr ⟨hne.symm, hd₂⟩
      have hC₁_card : (insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)).card ≤ k := by
        have h1 := Finset.card_erase_add_one hd₁
        have h2 := Finset.card_erase_add_one hd₂_erase
        have h3 := Finset.card_insert_le (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)
        omega
      obtain ⟨C', hQC', hcl', hdist'⟩ :=
        ih (insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)) hC₁_card
          (hstep C d₁ d₂ hQ hd₁ hd₂ hne hdist)
      exact ⟨C', hQC', hcl'.trans (closure_biUnion_mergeStep hd₁ hd₂ hdist), hdist'⟩
    · refine ⟨C, hQ, rfl, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
      by_contra! hle
      exact hex ⟨c₁, hc₁, c₂, hc₂, hne, Nat.le_of_lt_succ hle⟩

/-- If the `2`-neighbor bootstrap closure of `S` is a subcube `c`, then
`c.dim + 2 ≤ 2 * S.card` (`lemma:The only subsets` (ii), `main.tex:321`). -/
theorem dim_add_two_le_two_mul_card_of_closure_eq_subcube {n q : ℕ} (hq : 2 ≤ q)
    {S : Finset (Fin n → Fin q)} {c : HammingSubcube (Fin n) (Fin q)}
    (hc : (uniformHammingGraph n q).neighborBootstrapClosure 2 S = c.vertFinset) :
    c.dim + 2 ≤ 2 * S.card := by
  classical
  let Q (C : Finset (HammingSubcube (Fin n) (Fin q))) : Prop :=
    ∑ d ∈ C, (d.dim + 2) ≤ 2 * S.card
  have hstep : ∀ C d₁ d₂, Q C → d₁ ∈ C → d₂ ∈ C → d₁ ≠ d₂ → d₁.subcubeDist d₂ ≤ 2 →
      Q (insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)) := by
    intro C d₁ d₂ hQ hd₁ hd₂ hne hdist
    have hd₂_erase : d₂ ∈ C.erase d₁ := Finset.mem_erase.mpr ⟨hne.symm, hd₂⟩
    have hsum_ins : ∑ d ∈ insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂), (d.dim + 2) ≤
        ((d₁ ⊔ d₂).dim + 2) + ∑ d ∈ (C.erase d₁).erase d₂, (d.dim + 2) := by
      by_cases hmem : d₁ ⊔ d₂ ∈ (C.erase d₁).erase d₂
      · rw [Finset.insert_eq_of_mem hmem]; omega
      · rw [Finset.sum_insert hmem]
    have hsup_dim : (d₁ ⊔ d₂).dim + 2 ≤ (d₁.dim + 2) + (d₂.dim + 2) := by
      have h := HammingSubcube.dim_sup_le_add_add_subcubeDist d₁ d₂
      omega
    have hsum1 : (d₂.dim + 2) + ∑ d ∈ (C.erase d₁).erase d₂, (d.dim + 2) =
        ∑ d ∈ C.erase d₁, (d.dim + 2) :=
      Finset.add_sum_erase _ (fun d : HammingSubcube (Fin n) (Fin q) ↦ d.dim + 2) hd₂_erase
    have hsum2 : (d₁.dim + 2) + ∑ d ∈ C.erase d₁, (d.dim + 2) = ∑ d ∈ C, (d.dim + 2) :=
      Finset.add_sum_erase _ (fun d : HammingSubcube (Fin n) (Fin q) ↦ d.dim + 2) hd₁
    dsimp only [Q]
    omega
  let C₀ : Finset (HammingSubcube (Fin n) (Fin q)) := S.image HammingSubcube.vertex
  have hQ₀ : Q C₀ := by
    dsimp only [Q, C₀]
    rw [Finset.sum_image (fun x _ y _ h ↦ HammingSubcube.vertex_injective h)]
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbi₀ : C₀.biUnion HammingSubcube.vertFinset = S := by
    ext x
    simp only [C₀, Finset.mem_biUnion, Finset.mem_image, HammingSubcube.mem_vertFinset_iff]
    refine ⟨?_, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, by simp⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    rw [HammingSubcube.verts_vertex, Set.mem_singleton_iff] at hxy
    rwa [hxy]
  obtain ⟨C', hQC', hcl', hdist'⟩ :=
    exists_pairwise_dist_ge_three_of_mergeClosed Q hstep C₀.card C₀ le_rfl hQ₀
  rw [hbi₀, hc] at hcl'
  have hclosed : (uniformHammingGraph n q).IsNeighborClosed 2
      (C'.biUnion HammingSubcube.vertFinset) :=
    isNeighborClosed_two_iff_exists_pairwise_dist_ge_three.mpr ⟨C', hdist', rfl⟩
  rw [neighborBootstrapClosure_eq_of_isNeighborClosed hclosed] at hcl'
  have hc_mem : c ∈ C' := mem_of_biUnion_eq_vertFinset hq hdist' hcl'
  have hle : c.dim + 2 ≤ ∑ d ∈ C', (d.dim + 2) :=
    Finset.single_le_sum (f := fun d : HammingSubcube (Fin n) (Fin q) ↦ d.dim + 2)
      (fun d _ ↦ Nat.zero_le _) hc_mem
  exact hle.trans hQC'

end ClosedAndSeedBound

section InternallySpannedAndNested

/-- Merging two internally spanned subcubes at distance at most `2` yields an internally spanned
subcube. -/
theorem IsInternallySpanned.sup {n q : ℕ} {A : Finset (Fin n → Fin q)}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁ : IsInternallySpanned A c₁) (hc₂ : IsInternallySpanned A c₂)
    (hd : c₁.subcubeDist c₂ ≤ 2) :
    IsInternallySpanned A (c₁ ⊔ c₂) := by
  rw [isInternallySpanned_iff_subset]
  have h₁ : c₁.vertFinset ⊆
      (uniformHammingGraph n q).neighborBootstrapClosure 2 (A ∩ (c₁ ⊔ c₂).vertFinset) := by
    rw [← isInternallySpanned_iff.mp hc₁]
    exact neighborBootstrapClosure_mono 2 (Finset.inter_subset_inter_left fun x hx ↦
      HammingSubcube.mem_vertFinset_iff.mpr (HammingSubcube.verts_subset_verts_sup_left c₁ c₂
        (HammingSubcube.mem_vertFinset_iff.mp hx)))
  have h₂ : c₂.vertFinset ⊆
      (uniformHammingGraph n q).neighborBootstrapClosure 2 (A ∩ (c₁ ⊔ c₂).vertFinset) := by
    rw [← isInternallySpanned_iff.mp hc₂]
    exact neighborBootstrapClosure_mono 2 (Finset.inter_subset_inter_left fun x hx ↦
      HammingSubcube.mem_vertFinset_iff.mpr (HammingSubcube.verts_subset_verts_sup_right c₁ c₂
        (HammingSubcube.mem_vertFinset_iff.mp hx)))
  calc (c₁ ⊔ c₂).vertFinset
      = (uniformHammingGraph n q).neighborBootstrapClosure 2
          (c₁.vertFinset ∪ c₂.vertFinset) :=
        (neighborBootstrapClosure_union_subcube_eq_sup hd).symm
    _ ⊆ (uniformHammingGraph n q).neighborBootstrapClosure 2
          ((uniformHammingGraph n q).neighborBootstrapClosure 2
            (A ∩ (c₁ ⊔ c₂).vertFinset)) :=
        neighborBootstrapClosure_mono 2 (Finset.union_subset h₁ h₂)
    _ = _ := neighborBootstrapClosure_idem 2 _

private inductive MergeTree (n q : ℕ) : Type
  | leaf (x : Fin n → Fin q) : MergeTree n q
  | node (l r : MergeTree n q) : MergeTree n q

private noncomputable def MergeTree.cube {n q : ℕ} :
    MergeTree n q → HammingSubcube (Fin n) (Fin q)
  | .leaf x => HammingSubcube.vertex x
  | .node l r => l.cube ⊔ r.cube

private def MergeTree.Valid {n q : ℕ} (A : Finset (Fin n → Fin q)) : MergeTree n q → Prop
  | .leaf x => x ∈ A
  | .node l r => l.Valid A ∧ r.Valid A ∧ l.cube.subcubeDist r.cube ≤ 2

private lemma MergeTree.Valid.isInternallySpanned {n q : ℕ} {A : Finset (Fin n → Fin q)} :
    ∀ {t : MergeTree n q}, t.Valid A → IsInternallySpanned A t.cube
  | .leaf _, hx => isInternallySpanned_vertex_iff.mpr hx
  | .node _ _, ⟨hl, hr, hdist⟩ =>
    (hl.isInternallySpanned).sup hr.isInternallySpanned hdist

private noncomputable def MergeTree.toNested {n q : ℕ} :
    MergeTree n q →
      List (HammingSubcube (Fin n) (Fin q)) × List (HammingSubcube (Fin n) (Fin q))
  | .leaf x => ([HammingSubcube.vertex x], [])
  | .node l r =>
    if l.cube = l.cube ⊔ r.cube then l.toNested
    else if r.cube = l.cube ⊔ r.cube then r.toNested
    else if r.cube.dim ≤ l.cube.dim then
      let p := l.toNested
      (p.1 ++ [l.cube ⊔ r.cube], p.2 ++ [r.cube])
    else
      let p := r.toNested
      (p.1 ++ [l.cube ⊔ r.cube], p.2 ++ [l.cube])

private lemma MergeTree.toNested_spec {n q : ℕ} {A : Finset (Fin n → Fin q)}
    (t : MergeTree n q) (ht : t.Valid A) :
    let cs := t.toNested.1
    let ds := t.toNested.2
    cs ≠ [] ∧ ∃ (hlen : ds.length + 1 = cs.length),
      (∀ h : cs ≠ [], (cs.head h).dim = 0) ∧
      (∀ h : cs ≠ [], cs.getLast h = t.cube) ∧
      (∀ c ∈ cs, IsInternallySpanned A c) ∧
      (∀ d ∈ ds, IsInternallySpanned A d) ∧
      (∀ j, (hj : j + 1 < cs.length) →
        cs[j] < cs[j + 1] ∧ cs[j + 1] = cs[j] ⊔ ds[j] ∧
          (cs[j]).subcubeDist (ds[j]) ≤ 2 ∧ (ds[j]).dim ≤ (cs[j]).dim ∧
          (cs[j + 1]).dim ≤ 2 * (cs[j]).dim + 2) := by
  induction t with
  | leaf x =>
    refine ⟨by simp [MergeTree.toNested], by simp [MergeTree.toNested],
      fun _ ↦ by simp [MergeTree.toNested], fun _ ↦ rfl, ?_,
      fun _ h ↦ by simp [MergeTree.toNested] at h,
      fun j hj ↦ by simp [MergeTree.toNested] at hj⟩
    intro c hc
    simp only [MergeTree.toNested, List.mem_singleton] at hc
    subst hc
    exact isInternallySpanned_vertex_iff.mpr ht
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hdist⟩ := ht
    obtain ⟨hl_ne, hl_len, hl_head, hl_last, hl_sp, hl_dsp, hl_step⟩ := ihl hl
    obtain ⟨hr_ne, hr_len, hr_head, hr_last, hr_sp, hr_dsp, hr_step⟩ := ihr hr
    simp only [MergeTree.toNested, MergeTree.cube]
    split_ifs with hle hre hdim
    · exact ⟨hl_ne, hl_len, hl_head, fun h ↦ (hl_last h).trans hle, hl_sp, hl_dsp, hl_step⟩
    · exact ⟨hr_ne, hr_len, hr_head, fun h ↦ (hr_last h).trans hre, hr_sp, hr_dsp, hr_step⟩
    · refine ⟨by simp, by simp [hl_len], fun _ ↦ ?_, fun _ ↦ List.getLast_append_singleton _,
        fun c hc ↦ ?_, fun d hd ↦ ?_, fun j hj ↦ ?_⟩
      · rw [List.head_append_of_ne_nil hl_ne]; exact hl_head hl_ne
      · rcases List.mem_append.mp hc with hc | hc
        · exact hl_sp c hc
        · rw [List.mem_singleton.mp hc]
          exact (hl.isInternallySpanned).sup hr.isInternallySpanned hdist
      · rcases List.mem_append.mp hd with hd | hd
        · exact hl_dsp d hd
        · rw [List.mem_singleton.mp hd]; exact hr.isInternallySpanned
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hj' : j + 1 < l.toNested.1.length
        · have hjd : j < l.toNested.2.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_left hj',
            List.getElem_append_left hjd]
          exact hl_step j hj'
        · have hjeq : j + 1 = l.toNested.1.length := by omega
          have hj_l : j = l.toNested.1.length - 1 := by omega
          have hj_d : j = l.toNested.2.length := by omega
          have hj_ds : j < (l.toNested.2 ++ [r.cube]).length := by simp [hj_d]
          have hcsj : (l.toNested.1 ++ [l.cube ⊔ r.cube])[j] = l.cube := by
            rw [List.getElem_append_left (by omega)]
            simpa [hj_l, List.getLast_eq_getElem] using hl_last hl_ne
          have hcsj1 : (l.toNested.1 ++ [l.cube ⊔ r.cube])[j + 1] = l.cube ⊔ r.cube := by
            rw [List.getElem_append_right (by omega)]
            simp [hjeq]
          have hdsj : (l.toNested.2 ++ [r.cube])[j] = r.cube := by
            rw [List.getElem_append_right (by omega)]
            simp [hj_d]
          simp only [hcsj, hcsj1, hdsj]
          have hdim_sup : (l.cube ⊔ r.cube).dim ≤ 2 * l.cube.dim + 2 := by
            have h := HammingSubcube.dim_sup_le_add_add_subcubeDist l.cube r.cube
            omega
          exact ⟨lt_of_le_of_ne le_sup_left hle, trivial, hdist, hdim, hdim_sup⟩
    · have hdim' : l.cube.dim ≤ r.cube.dim := Nat.le_of_not_ge hdim
      refine ⟨by simp, by simp [hr_len], fun _ ↦ ?_, fun _ ↦ List.getLast_append_singleton _,
        fun c hc ↦ ?_, fun d hd ↦ ?_, fun j hj ↦ ?_⟩
      · rw [List.head_append_of_ne_nil hr_ne]; exact hr_head hr_ne
      · rcases List.mem_append.mp hc with hc | hc
        · exact hr_sp c hc
        · rw [List.mem_singleton.mp hc]
          exact (hl.isInternallySpanned).sup hr.isInternallySpanned hdist
      · rcases List.mem_append.mp hd with hd | hd
        · exact hr_dsp d hd
        · rw [List.mem_singleton.mp hd]; exact hl.isInternallySpanned
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hj' : j + 1 < r.toNested.1.length
        · have hjd : j < r.toNested.2.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_left hj',
            List.getElem_append_left hjd]
          exact hr_step j hj'
        · have hjeq : j + 1 = r.toNested.1.length := by omega
          have hj_r : j = r.toNested.1.length - 1 := by omega
          have hj_d : j = r.toNested.2.length := by omega
          have hj_ds : j < (r.toNested.2 ++ [l.cube]).length := by simp [hj_d]
          have hcsj : (r.toNested.1 ++ [l.cube ⊔ r.cube])[j] = r.cube := by
            rw [List.getElem_append_left (by omega)]
            simpa [hj_r, List.getLast_eq_getElem] using hr_last hr_ne
          have hcsj1 : (r.toNested.1 ++ [l.cube ⊔ r.cube])[j + 1] = l.cube ⊔ r.cube := by
            rw [List.getElem_append_right (by omega)]
            simp [hjeq]
          have hdsj : (r.toNested.2 ++ [l.cube])[j] = l.cube := by
            rw [List.getElem_append_right (by omega)]
            simp [hj_d]
          simp only [hcsj, hcsj1, hdsj]
          have hcomm_dist : r.cube.subcubeDist l.cube ≤ 2 := by
            rwa [HammingSubcube.subcubeDist_comm]
          have hdim_sup : (l.cube ⊔ r.cube).dim ≤ 2 * r.cube.dim + 2 := by
            have h := HammingSubcube.dim_sup_le_add_add_subcubeDist l.cube r.cube
            omega
          exact ⟨lt_of_le_of_ne le_sup_right hre, sup_comm l.cube r.cube,
            hcomm_dist, hdim', hdim_sup⟩

private lemma list_le_of_chain_lt {α : Type*} [PartialOrder α] (cs : List α)
    (hlt : ∀ j, (hj : j + 1 < cs.length) → cs[j] < cs[j + 1])
    {i j : ℕ} (hij : i ≤ j) (hj : j < cs.length) : cs[i] ≤ cs[j] := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt_ij) (by omega)) (le_of_lt (hlt j hj))

/-- Any `2`-neighbor percolating set `A` on `Q_{n, q}` (`q ≥ 2`) yields a nested sequence of
internally spanned subcubes from dimension `0` to `⊤`
(`lemma:nested sequence`, `main.tex:333`). -/
theorem exists_nested_internallySpanned_sequence {n q : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A) :
    ∃ (cs ds : List (HammingSubcube (Fin n) (Fin q))),
      cs ≠ [] ∧ ∃ (hlen : ds.length + 1 = cs.length),
        (∀ h : cs ≠ [], (cs.head h).dim = 0) ∧
        (∀ h : cs ≠ [], cs.getLast h = ⊤) ∧ (∀ c ∈ cs, IsInternallySpanned A c) ∧
        (∀ d ∈ ds, IsInternallySpanned A d) ∧
        (∀ j, (hj : j + 1 < cs.length) →
          cs[j] < cs[j + 1] ∧ cs[j + 1] = cs[j] ⊔ ds[j] ∧
            (cs[j]).subcubeDist (ds[j]) ≤ 2 ∧ (ds[j]).dim ≤ (cs[j]).dim ∧
            (cs[j + 1]).dim ≤ 2 * (cs[j]).dim + 2 ∧ ds[j] ∉ cs) := by
  classical
  let Q (C : Finset (HammingSubcube (Fin n) (Fin q))) : Prop :=
    ∀ d ∈ C, ∃ t : MergeTree n q, t.Valid A ∧ t.cube = d
  have hstep : ∀ C d₁ d₂, Q C → d₁ ∈ C → d₂ ∈ C → d₁ ≠ d₂ → d₁.subcubeDist d₂ ≤ 2 →
      Q (insert (d₁ ⊔ d₂) ((C.erase d₁).erase d₂)) := by
    intro C d₁ d₂ hQ hd₁ hd₂ _ hdist d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · obtain ⟨t₁, ht₁, rfl⟩ := hQ d₁ hd₁
      obtain ⟨t₂, ht₂, rfl⟩ := hQ d₂ hd₂
      exact ⟨MergeTree.node t₁ t₂, ⟨ht₁, ht₂, hdist⟩, rfl⟩
    · exact hQ d (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd'))
  let C₀ : Finset (HammingSubcube (Fin n) (Fin q)) := A.image HammingSubcube.vertex
  have hQ₀ : Q C₀ := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨MergeTree.leaf x, hx, rfl⟩
  have hbi₀ : C₀.biUnion HammingSubcube.vertFinset = A := by
    ext x
    simp only [C₀, Finset.mem_biUnion, Finset.mem_image, HammingSubcube.mem_vertFinset_iff]
    refine ⟨?_, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, by simp⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    rw [HammingSubcube.verts_vertex, Set.mem_singleton_iff] at hxy
    rwa [hxy]
  obtain ⟨C', hQC', hcl', hdist'⟩ :=
    exists_pairwise_dist_ge_three_of_mergeClosed Q hstep C₀.card C₀ le_rfl hQ₀
  have hperc : (uniformHammingGraph n q).neighborBootstrapClosure 2 A =
      (⊤ : HammingSubcube (Fin n) (Fin q)).vertFinset := by
    rw [HammingSubcube.vertFinset_top,
      ← isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ]
    exact hA
  rw [hbi₀, hperc] at hcl'
  have hclosed : (uniformHammingGraph n q).IsNeighborClosed 2
      (C'.biUnion HammingSubcube.vertFinset) :=
    isNeighborClosed_two_iff_exists_pairwise_dist_ge_three.mpr ⟨C', hdist', rfl⟩
  rw [neighborBootstrapClosure_eq_of_isNeighborClosed hclosed] at hcl'
  have htop_mem : (⊤ : HammingSubcube (Fin n) (Fin q)) ∈ C' :=
    mem_of_biUnion_eq_vertFinset hq hdist' hcl'
  obtain ⟨t, ht_valid, ht_cube⟩ := hQC' ⊤ htop_mem
  obtain ⟨hne, hlen, hhead, hlast, hsp, hdsp, hstep_t⟩ := t.toNested_spec ht_valid
  refine ⟨t.toNested.1, t.toNested.2, hne, hlen, hhead,
    fun h ↦ (hlast h).trans ht_cube, hsp, hdsp, fun j hj ↦ ?_⟩
  obtain ⟨hlt, hsup, hdistj, hdimj, hdim_sup⟩ := hstep_t j hj
  refine ⟨hlt, hsup, hdistj, hdimj, hdim_sup, fun hmem ↦ ?_⟩
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  have hchain : ∀ i, (hi : i + 1 < t.toNested.1.length) → t.toNested.1[i] < t.toNested.1[i + 1] :=
    fun i hi ↦ (hstep_t i hi).1
  rcases le_or_gt k j with hkj | hjk
  · have hle : t.toNested.2[j] ≤ t.toNested.1[j] := by
      rw [← hkeq]
      exact list_le_of_chain_lt t.toNested.1 hchain hkj (by omega)
    have hsup_eq : t.toNested.1[j + 1] = t.toNested.1[j] := by
      rw [hsup, sup_eq_left.mpr hle]
    exact absurd hsup_eq hlt.ne'
  · have hlt_kj : t.toNested.1[j] < t.toNested.2[j] := by
      rw [← hkeq]
      exact lt_of_lt_of_le hlt (list_le_of_chain_lt t.toNested.1 hchain hjk hk)
    have hdim_lt := dim_lt_of_lt hlt_kj
    omega

/-- If `A` is `2`-neighbor percolating on `Q_{n, q}` (`q ≥ 2`), then for every `k ≤ n` there
exists an internally spanned subcube `c` with `k ≤ c.dim ≤ 2 * k`
(`lemma: internally spanned`, `main.tex:328`). -/
theorem exists_dim_le_two_mul_isInternallySpanned {n q : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin n → Fin q)} (hA : (uniformHammingGraph n q).IsNeighborPercolating 2 A)
    {k : ℕ} (hk : k ≤ n) :
    ∃ c : HammingSubcube (Fin n) (Fin q),
      k ≤ c.dim ∧ c.dim ≤ 2 * k ∧ IsInternallySpanned A c := by
  obtain ⟨cs, _, hne, _, hhead, hlast, hsp, _, hstep⟩ :=
    exists_nested_internallySpanned_sequence hq hA
  have hex : ∃ j : ℕ, ∃ hj : j < cs.length, k ≤ cs[j].dim := by
    refine ⟨cs.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos, ?_⟩
    have hlast_eq : cs[cs.length - 1] = ⊤ := by
      simpa [List.getLast_eq_getElem] using hlast hne
    rw [hlast_eq, HammingSubcube.dim_top, Fintype.card_fin]
    exact hk
  let j₀ := Nat.find hex
  obtain ⟨hj₀, hk_ge⟩ := Nat.find_spec hex
  cases hj₀_eq : j₀ with
  | zero =>
    refine ⟨cs[0], ?_, ?_, hsp _ (List.getElem_mem (by omega))⟩
    · simpa [j₀, hj₀_eq] using hk_ge
    · have h0 : cs[0].dim = 0 := by simpa [List.head_eq_getElem_zero] using hhead hne
      omega
  | succ j =>
    have hmin := Nat.find_min hex (show j < j₀ by omega)
    push Not at hmin
    have hlt_k : cs[j].dim < k := hmin (by omega)
    have hdim_le : cs[j + 1].dim ≤ 2 * cs[j].dim + 2 :=
      (hstep j (by omega)).2.2.2.2.1
    refine ⟨cs[j + 1], ?_, by omega, hsp _ (List.getElem_mem (by omega))⟩
    simpa [j₀, hj₀_eq] using hk_ge

end InternallySpannedAndNested

end

end Papers.arxiv_2503_00990
