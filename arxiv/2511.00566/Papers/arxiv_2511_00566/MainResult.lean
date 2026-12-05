module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Macalister Brough, Marianne Johnson,
   Mark Kambites, Carl-Fredrik Nyberg-Brodda, "Free inverse monoids are co-context-free",
   arXiv:2511.00566 (v1), https://arxiv.org/abs/2511.00566v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.ContextFree.WordProblem
public import Papers.arxiv_2511_00566.Idempotents

import TauCeti.GroupTheory.FreeGroup.GeodesicEdges

/-!
# Free Inverse Monoids Are Co-Context-Free (`arXiv:2511.00566`, Sections 1 & 4)

Formalization of Section 4 ("Main Result") and the Section 1 / Abstract headline theorems of
Tara Macalister Brough, Marianne Johnson, Mark Kambites, and Carl-Fredrik Nyberg-Brodda,
*"Free inverse monoids are co-context-free"* (`arXiv:2511.00566v1`,
`fimcocf.tex`, lines 45–67 and 106–154) in
`namespace Papers.arxiv_2511_00566`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2511_00566`:

- **Edge-difference languages $K_1, K_2$ & co-word decomposition**: `edgeDiffLanguageLeft`,
  `edgeDiffLanguageRight`, `mem_edgeDiffLanguageLeft_iff_subgraph`,
  `mem_edgeDiffLanguageRight_iff_subgraph`, `coWordProblem_eq_union`,
  `edgeDiffLanguageRight_eq_map_reverse`, `isContextFree_edgeDiffLanguageRight_of_left`.
- **Slice languages $K_{m, n}$ & $K_1 = \bigcup_{m, n} K_{m, n}$**: `edgeDiffSlice`,
  `edgeDiffSlice_le_edgeDiffLanguageLeft`, `edgeDiffLanguageLeft_eq_iUnion_edgeDiffSlice`.
- **Explicit grammar $\Gamma$ for $K_1$**: `EdgeDiffNT`, `edgeDiffCFG`, `mem_rules_edgeDiffCFG_iff`,
  `language_edgeDiffCFG`, `isContextFree_edgeDiffLanguageLeft`,
  `isContextFree_edgeDiffLanguageRight`.
- **Main theorem & Section 1 / Abstract corollaries**: `isContextFree_coWordProblem`,
  `isCoContextFree_symmWordProblem`, `isCoContextFree_wordProblem`, `isCoContextFreeMonoid`,
  `isCoContextFree_wordProblem_of_surjective`, `isContextFree_coWordProblem_of_surjective`,
  `isContextFree_coWordProblem_fin`, `isCoContextFree_symmWordProblem_fin`,
  `isCoContextFree_wordProblem_fin`, `isCoContextFreeMonoid_fin`,
  `rankTwo_coWordProblem_decomposition_witness`.

## Source correspondence

- `fimcocf.tex` (`arXiv:2511.00566v1`):
  - Abstract & Section 1 (lines 45–67): `isContextFree_coWordProblem`,
    `isCoContextFree_symmWordProblem`, `isCoContextFree_wordProblem`, `isCoContextFreeMonoid`,
    `isCoContextFree_wordProblem_of_surjective`, `isContextFree_coWordProblem_of_surjective`,
    `isCoContextFreeMonoid_fin`.
  - Section 4, lines 111–118: `edgeDiffLanguageLeft`, `edgeDiffLanguageRight`,
    `coWordProblem_eq_union`, `edgeDiffLanguageRight_eq_map_reverse`,
    `isContextFree_edgeDiffLanguageRight_of_left`.
  - Section 4, lines 119–132 (`\label{u}`–`\label{v}`): `edgeDiffSlice`,
    `edgeDiffSlice_le_edgeDiffLanguageLeft`, `edgeDiffLanguageLeft_eq_iUnion_edgeDiffSlice`.
  - Section 4, lines 133–153 (`\label{S}`–`\label{Z}`): `EdgeDiffNT`, `edgeDiffCFG`,
    `language_edgeDiffCFG`, `isContextFree_edgeDiffLanguageLeft`,
    `isContextFree_edgeDiffLanguageRight` (in the $(m, n)$-derivation display at line 150,
    $y_{i+1} \neq y_i$ is a benign display typo for $y_{i+1} \neq \overline{y_i}$, matching
    production `\label{Q}` at line 138).

## Formalization notes

None.
-/
@[expose] public section

namespace Papers.arxiv_2511_00566

open scoped Computability
open PaperLib
open FreeInverseMonoid PaperLib.FreeInverseMonoid

/-! ### 1. Edge-Difference Languages $K_1, K_2$ and Co-Word Problem Decomposition -/
section EdgeDiffLanguages

/-- Left Munn-edge difference language $K_1$: words `u # v⁻¹` with `FreeGroup.mk u = FreeGroup.mk v`
and an edge in `munnEdgesWord u` absent from `munnEdgesWord v`. -/
def edgeDiffLanguageLeft (X : Type*) : Language (Option (X × Bool)) :=
  {W | ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
    (∃ e ∈ munnEdgesWord u, e ∉ munnEdgesWord v) ∧
      W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some}
theorem edgeDiffLanguageLeft_def (X : Type*) :
    edgeDiffLanguageLeft X = {W | ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
      (∃ e ∈ munnEdgesWord u, e ∉ munnEdgesWord v) ∧
        W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := rfl
@[simp, grind =] theorem mem_edgeDiffLanguageLeft_iff {X : Type*} {W : List (Option (X × Bool))} :
    W ∈ edgeDiffLanguageLeft X ↔ ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
      (∃ e ∈ munnEdgesWord u, e ∉ munnEdgesWord v) ∧
        W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := Iff.rfl

/-- Right Munn-edge difference language $K_2$: words `u # v⁻¹` with
`FreeGroup.mk u = FreeGroup.mk v` and an edge in `munnEdgesWord v` absent from `munnEdgesWord u`. -/
def edgeDiffLanguageRight (X : Type*) : Language (Option (X × Bool)) :=
  {W | ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
    (∃ e ∈ munnEdgesWord v, e ∉ munnEdgesWord u) ∧
      W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some}
theorem edgeDiffLanguageRight_def (X : Type*) :
    edgeDiffLanguageRight X = {W | ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
      (∃ e ∈ munnEdgesWord v, e ∉ munnEdgesWord u) ∧
        W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := rfl
@[simp, grind =] theorem mem_edgeDiffLanguageRight_iff {X : Type*} {W : List (Option (X × Bool))} :
    W ∈ edgeDiffLanguageRight X ↔ ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
      (∃ e ∈ munnEdgesWord v, e ∉ munnEdgesWord u) ∧
        W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := Iff.rfl

private lemma exists_edge_notMem_iff_subgraph {X : Type*} {u v : List (X × Bool)} :
    (∃ e ∈ munnEdgesWord u, e ∉ munnEdgesWord v) ↔
      ∃ g h : FreeGroup X, (munnSubgraphWord u).Adj g h ∧ ¬ (munnSubgraphWord v).Adj g h :=
  ⟨fun ⟨e, heu, hev⟩ ↦ ⟨e.1, e.1 * FreeGroup.of e.2, ⟨e, heu, rfl⟩,
    fun ⟨_, he', hs⟩ ↦ hev (FreeGroup.cayleySym2OfEdge_injective hs.symm ▸ he')⟩,
   fun ⟨_, _, ⟨e, heu, hs⟩, hnv⟩ ↦ ⟨e, heu, fun hev ↦ hnv ⟨e, hev, hs⟩⟩⟩

/-- Subgraph-adjacency characterization of `edgeDiffLanguageLeft X`. -/
theorem mem_edgeDiffLanguageLeft_iff_subgraph {X : Type*} {W : List (Option (X × Bool))} :
    W ∈ edgeDiffLanguageLeft X ↔ ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
      (∃ g h : FreeGroup X, (munnSubgraphWord u).Adj g h ∧ ¬ (munnSubgraphWord v).Adj g h) ∧
        W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := by
  simp only [mem_edgeDiffLanguageLeft_iff, exists_edge_notMem_iff_subgraph]

/-- Subgraph-adjacency characterization of `edgeDiffLanguageRight X`. -/
theorem mem_edgeDiffLanguageRight_iff_subgraph {X : Type*} {W : List (Option (X × Bool))} :
    W ∈ edgeDiffLanguageRight X ↔ ∃ u v : List (X × Bool), FreeGroup.mk u = FreeGroup.mk v ∧
      (∃ g h : FreeGroup X, (munnSubgraphWord v).Adj g h ∧ ¬ (munnSubgraphWord u).Adj g h) ∧
        W = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := by
  simp only [mem_edgeDiffLanguageRight_iff, exists_edge_notMem_iff_subgraph]

/-- Decomposition of `InverseMonoid.coWordProblem FreeInverseMonoid.of` into
`edgeDiffLanguageLeft X + edgeDiffLanguageRight X + Group.coWordProblem FreeGroup.of`. -/
theorem coWordProblem_eq_union (X : Type*) :
    InverseMonoid.coWordProblem (FreeInverseMonoid.of : X → FreeInverseMonoid X) =
      edgeDiffLanguageLeft X + edgeDiffLanguageRight X +
        Group.coWordProblem (FreeGroup.of : X → FreeGroup X) := by
  ext W; simp only [Language.mem_add, InverseMonoid.mem_coWordProblem_iff, evalSignedWord_of, ne_eq,
    mk_ofList_eq_iff_munnEdges, Group.mem_coWordProblem_iff, FreeGroup.lift_of_apply,
    mem_edgeDiffLanguageLeft_iff, mem_edgeDiffLanguageRight_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hne, rfl⟩; by_cases hfg : FreeGroup.mk u = FreeGroup.mk v
    · have hed : munnEdgesWord u ≠ munnEdgesWord v := fun he ↦ hne ⟨he, hfg⟩
      by_cases hsub : munnEdgesWord u ⊆ munnEdgesWord v
      · obtain ⟨e, hev, heu⟩ : ∃ e ∈ munnEdgesWord v, e ∉ munnEdgesWord u := by
          by_contra hall; push Not at hall
          exact hed (Finset.Subset.antisymm hsub fun e he ↦ hall e he)
        exact Or.inl (Or.inr ⟨u, v, hfg, ⟨e, hev, heu⟩, rfl⟩)
      · obtain ⟨e, heu, hev⟩ := Finset.not_subset.mp hsub
        exact Or.inl (Or.inl ⟨u, v, hfg, ⟨e, heu, hev⟩, rfl⟩)
    · exact Or.inr ⟨u, v, hfg, rfl⟩
  · rintro ((⟨u, v, _, ⟨e, heu, hev⟩, rfl⟩ | ⟨u, v, _, ⟨e, hev, heu⟩, rfl⟩) | ⟨u, v, hfg, rfl⟩)
    · exact ⟨u, v, fun ⟨heq, _⟩ ↦ hev (heq ▸ heu), rfl⟩
    · exact ⟨u, v, fun ⟨heq, _⟩ ↦ heu (heq.symm ▸ hev), rfl⟩
    · exact ⟨u, v, fun ⟨_, h⟩ ↦ hfg h, rfl⟩

/-- `edgeDiffLanguageRight X` is the letterwise sign-flip image of
`(edgeDiffLanguageLeft X).reverse`. -/
theorem edgeDiffLanguageRight_eq_map_reverse (X : Type*) :
    edgeDiffLanguageRight X = Language.map
      (Option.map fun p : X × Bool ↦ (p.1, !p.2)) (edgeDiffLanguageLeft X).reverse := by
  let flip : Option (X × Bool) → Option (X × Bool) := Option.map fun p ↦ (p.1, !p.2)
  have hflip_pair : ∀ a b : List (X × Bool),
      (a.map some ++ [none] ++ b.map some).reverse.map flip =
        (FreeGroup.invRev b).map some ++ [none] ++ (FreeGroup.invRev a).map some := fun a b ↦ by
    simp [flip, FreeGroup.invRev, List.reverse_append, List.map_append, List.map_reverse,
      Function.comp_def, List.append_assoc]
  ext W; change W ∈ edgeDiffLanguageRight X ↔
    ∃ Z : List (Option (X × Bool)), Z.reverse ∈ edgeDiffLanguageLeft X ∧ Z.map flip = W
  refine ⟨fun ⟨u, v, hfg, ⟨e, hev, heu⟩, hW⟩ ↦ hW ▸
    ⟨(v.map some ++ [none] ++ (FreeGroup.invRev u).map some).reverse,
      by rw [List.reverse_reverse]; exact ⟨v, u, hfg.symm, ⟨e, hev, heu⟩, rfl⟩,
      by rw [hflip_pair, FreeGroup.invRev_invRev]⟩, ?_⟩
  rintro ⟨Z, hZ, rfl⟩
  obtain ⟨u', v', hfg', ⟨e, heu', hev'⟩, hZrev⟩ := mem_edgeDiffLanguageLeft_iff.mp hZ
  have hZeq : Z.map flip =
      (u'.map some ++ [none] ++ (FreeGroup.invRev v').map some).reverse.map flip := by
    rw [← hZrev, List.reverse_reverse]
  rw [hZeq, hflip_pair, FreeGroup.invRev_invRev]; exact ⟨v', u', hfg'.symm, ⟨e, heu', hev'⟩, rfl⟩

/-- Context-freeness of `edgeDiffLanguageLeft X` implies context-freeness of
`edgeDiffLanguageRight X`. -/
theorem isContextFree_edgeDiffLanguageRight_of_left {X : Type*}
    (h : (edgeDiffLanguageLeft X).IsContextFree) : (edgeDiffLanguageRight X).IsContextFree := by
  rw [edgeDiffLanguageRight_eq_map_reverse]; exact h.reverse.map _
end EdgeDiffLanguages

/-! ### 2. Bi-Indexed Slice Languages $K_{m, n}$ and $K_1 = \bigcup_{m, n} K_{m, n}$ -/
section SliceDecomposition

/-- Bi-indexed slice language `edgeDiffSlice X m n` ($K_{m, n}$). -/
def edgeDiffSlice (X : Type*) (m n : ℕ) : Language (Option (X × Bool)) :=
  {W | ∃ (xs : Fin m → X × Bool) (x : X × Bool) (ys : Fin n → X × Bool)
      (es es' : Fin m → List (X × Bool)) (p₀ p₁ p₂ qx : List (X × Bool))
      (fs fs' : Fin n → List (X × Bool)),
    FreeGroup.IsReduced (List.ofFn xs) ∧ FreeGroup.IsReduced (List.ofFn ys) ∧
    (∀ h : 0 < m, xs ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ (x.1, !x.2)) ∧
    (∀ h : 0 < n, ys ⟨0, h⟩ ≠ x) ∧
    (∀ i, es i ∈ idempotentLanguage X) ∧ p₀ ∈ idempotentLanguage X ∧
    p₁ ∈ idempotentLanguage X ∧ p₂ ∈ idempotentLanguage X ∧ (∀ j, fs j ∈ idempotentLanguage X) ∧
    (∀ i, es' i ∈ avoidingIdempotentLanguage (xs i)) ∧
    (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) ∧
    qx ∈ avoidingIdempotentLanguage x ∧
    W = ((List.ofFn fun i ↦ es i ++ [xs i]).flatten ++
          (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
          (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
        (FreeGroup.invRev ((List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++
          qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some}
theorem edgeDiffSlice_def (X : Type*) (m n : ℕ) :
    edgeDiffSlice X m n =
      {W | ∃ (xs : Fin m → X × Bool) (x : X × Bool) (ys : Fin n → X × Bool)
          (es es' : Fin m → List (X × Bool)) (p₀ p₁ p₂ qx : List (X × Bool))
          (fs fs' : Fin n → List (X × Bool)),
        FreeGroup.IsReduced (List.ofFn xs) ∧ FreeGroup.IsReduced (List.ofFn ys) ∧
        (∀ h : 0 < m, xs ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ (x.1, !x.2)) ∧
        (∀ h : 0 < n, ys ⟨0, h⟩ ≠ x) ∧
        (∀ i, es i ∈ idempotentLanguage X) ∧ p₀ ∈ idempotentLanguage X ∧
        p₁ ∈ idempotentLanguage X ∧ p₂ ∈ idempotentLanguage X ∧
        (∀ j, fs j ∈ idempotentLanguage X) ∧
        (∀ i, es' i ∈ avoidingIdempotentLanguage (xs i)) ∧
        (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) ∧
        qx ∈ avoidingIdempotentLanguage x ∧
        W = ((List.ofFn fun i ↦ es i ++ [xs i]).flatten ++
              (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
              (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
            (FreeGroup.invRev ((List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++
              qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some} := rfl
@[simp, grind =] theorem mem_edgeDiffSlice_iff {X : Type*} {m n : ℕ}
    {W : List (Option (X × Bool))} :
    W ∈ edgeDiffSlice X m n ↔
      ∃ (xs : Fin m → X × Bool) (x : X × Bool) (ys : Fin n → X × Bool)
          (es es' : Fin m → List (X × Bool)) (p₀ p₁ p₂ qx : List (X × Bool))
          (fs fs' : Fin n → List (X × Bool)),
        FreeGroup.IsReduced (List.ofFn xs) ∧ FreeGroup.IsReduced (List.ofFn ys) ∧
        (∀ h : 0 < m, xs ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ (x.1, !x.2)) ∧
        (∀ h : 0 < n, ys ⟨0, h⟩ ≠ x) ∧
        (∀ i, es i ∈ idempotentLanguage X) ∧ p₀ ∈ idempotentLanguage X ∧
        p₁ ∈ idempotentLanguage X ∧ p₂ ∈ idempotentLanguage X ∧
        (∀ j, fs j ∈ idempotentLanguage X) ∧
        (∀ i, es' i ∈ avoidingIdempotentLanguage (xs i)) ∧
        (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) ∧
        qx ∈ avoidingIdempotentLanguage x ∧
        W = ((List.ofFn fun i ↦ es i ++ [xs i]).flatten ++
              (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
              (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
            (FreeGroup.invRev ((List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++
              qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some := Iff.rfl

private lemma mk_flatten_pre {X : Type*} {m : ℕ} (es : Fin m → List (X × Bool))
    (xs : Fin m → X × Bool) (hes : ∀ i, FreeGroup.mk (es i) = 1) :
    FreeGroup.mk (List.ofFn fun i ↦ es i ++ [xs i]).flatten = FreeGroup.mk (List.ofFn xs) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hes 0, one_mul,
      ih (fun i ↦ es i.succ) (fun i ↦ xs i.succ) (fun i ↦ hes i.succ), List.ofFn_succ]; rfl

private lemma mk_flatten_post {X : Type*} {n : ℕ} (ys : Fin n → X × Bool)
    (fs : Fin n → List (X × Bool)) (hfs : ∀ j, FreeGroup.mk (fs j) = 1) :
    FreeGroup.mk (List.ofFn fun j ↦ [ys j] ++ fs j).flatten = FreeGroup.mk (List.ofFn ys) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hfs 0, mul_one,
      ih (fun j ↦ ys j.succ) (fun j ↦ fs j.succ) (fun j ↦ hfs j.succ), List.ofFn_succ]; rfl

private lemma isReduced_pair_ne_inv {X : Type*} {a b : X × Bool} (hne : a ≠ (b.1, !b.2)) :
    a.1 = b.1 → a.2 = b.2 := fun h1 ↦ by
  by_contra h2; apply hne; rcases a with ⟨a₁, b₁⟩; rcases b with ⟨a₂, b₂⟩
  dsimp only at h1 h2; subst h1; cases b₁ <;> cases b₂ <;> simp_all

private lemma isReduced_append_singleton_of_last {X : Type*} {m : ℕ} {xs : Fin m → X × Bool}
    {x : X × Bool} (hred : FreeGroup.IsReduced (List.ofFn xs))
    (hlast : ∀ h : 0 < m, xs ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ (x.1, !x.2)) :
    FreeGroup.IsReduced (List.ofFn xs ++ [x]) := by
  induction m with
  | zero => simp [FreeGroup.IsReduced.singleton]
  | succ k ih => cases k with
    | zero =>
      simp only [List.ofFn_succ, List.ofFn_zero, List.singleton_append]
      exact FreeGroup.isReduced_cons_cons.mpr
        ⟨isReduced_pair_ne_inv (hlast (Nat.succ_pos 0)), FreeGroup.IsReduced.singleton⟩
    | succ k' =>
      have htail_red : FreeGroup.IsReduced (List.ofFn (fun i : Fin (k' + 1) ↦ xs i.succ)) := by
        rw [List.ofFn_succ] at hred; exact hred.infix (List.suffix_cons _ _).isInfix
      have hih := ih htail_red fun _ ↦ by
        simpa only [Fin.succ_mk, Nat.add_sub_cancel] using hlast (Nat.succ_pos _)
      rw [List.ofFn_succ, List.ofFn_succ] at hred
      rw [List.ofFn_succ, List.ofFn_succ, List.cons_append, List.cons_append]
      rw [List.ofFn_succ, List.cons_append] at hih
      exact FreeGroup.isReduced_cons_cons.mpr ⟨(FreeGroup.isReduced_cons_cons.mp hred).1, hih⟩

private lemma isReduced_inv_cons_ofFn {X : Type*} {n : ℕ} {x : X × Bool} {ys : Fin n → X × Bool}
    (hred : FreeGroup.IsReduced (List.ofFn ys)) (hfirst : ∀ h : 0 < n, ys ⟨0, h⟩ ≠ x) :
    FreeGroup.IsReduced ((x.1, !x.2) :: List.ofFn ys) := by
  cases n with
  | zero => simp [FreeGroup.IsReduced.singleton]
  | succ k =>
    rw [List.ofFn_succ] at hred ⊢; refine FreeGroup.isReduced_cons_cons.mpr ⟨fun h1 ↦ ?_, hred⟩
    by_contra h2; apply hfirst (Nat.succ_pos k); rcases hy0 : ys 0 with ⟨a₁, b₁⟩
    rcases x with ⟨a₂, b₂⟩; rw [hy0] at h1 h2; dsimp only at h1 h2; subst h1
    cases b₁ <;> cases b₂ <;> simp_all

private lemma notMem_munnVertsWord_pre {X : Type*} {m : ℕ} {xs : Fin m → X × Bool}
    {es' : Fin m → List (X × Bool)} {x : X × Bool}
    (hred_wx : FreeGroup.IsReduced (List.ofFn xs ++ [x]))
    (hes' : ∀ i, es' i ∈ avoidingIdempotentLanguage (xs i)) :
    FreeGroup.mk (List.ofFn xs ++ [x]) ∉
      munnVertsWord (List.ofFn fun i ↦ es' i ++ [xs i]).flatten := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.nil_append, List.flatten_nil, munnVertsWord_nil,
      Finset.mem_singleton]
    rcases x with ⟨a, _ | _⟩
    · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ :=
        (FreeGroup.inv_mk_singleton (w := (a, true))).symm
      rw [hinv]; exact inv_ne_one.mpr (FreeGroup.of_ne_one a)
    · exact FreeGroup.of_ne_one a
  | succ k ih =>
    rw [List.ofFn_succ (f := xs), List.cons_append] at hred_wx ⊢
    rw [List.ofFn_succ, List.flatten_cons, mem_munnVertsWord_append]
    obtain ⟨he0_mk, he0_not⟩ := mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mp (hes' 0)
    rw [← FreeGroup.mul_mk, he0_mk, one_mul]; rintro (h1 | h2)
    · rw [mem_munnVertsWord_append, he0_mk, inv_one, one_mul, mem_munnVertsWord_singleton] at h1
      rcases h1 with he0_mem | h_one | h_single
      · exact he0_not (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
          ⟨_, he0_mem, List.ofFn (fun i ↦ xs i.succ) ++ [x], hred_wx, rfl⟩)
      · nomatch hred_wx.eq_of_mk_eq FreeGroup.IsReduced.nil (h_one.trans FreeGroup.one_eq_mk)
      · injection hred_wx.eq_of_mk_eq FreeGroup.IsReduced.singleton h_single with _ hnil
        simp at hnil
    · have hmul : (FreeGroup.mk [xs 0])⁻¹ *
          FreeGroup.mk (xs 0 :: (List.ofFn (fun i ↦ xs i.succ) ++ [x])) =
          FreeGroup.mk (List.ofFn (fun i ↦ xs i.succ) ++ [x]) := by
        change (FreeGroup.mk [xs 0])⁻¹ *
          (FreeGroup.mk [xs 0] * FreeGroup.mk (List.ofFn (fun i ↦ xs i.succ) ++ [x])) = _
        rw [inv_mul_cancel_left]
      rw [hmul] at h2
      exact ih (hred_wx.infix (List.suffix_cons _ _).isInfix) (fun i ↦ hes' i.succ) h2

private lemma notMem_munnVertsWord_post {X : Type*} {n : ℕ} {ys : Fin n → X × Bool}
    {fs' : Fin n → List (X × Bool)}
    (hfs' : ∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) :
    ∀ {r : List (X × Bool)}, FreeGroup.IsReduced ((FreeGroup.invRev r) ++ List.ofFn ys) →
      r ≠ [] → FreeGroup.mk r ∉ munnVertsWord (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten := by
  induction n with
  | zero =>
    intro r hr hr_ne hmem
    simp only [List.ofFn_zero, List.append_nil] at hr
    simp only [List.ofFn_zero, List.flatten_nil, munnVertsWord_nil, Finset.mem_singleton] at hmem
    have hr_red : FreeGroup.IsReduced r := by simpa only [FreeGroup.invRev_invRev] using hr.invRev
    exact hr_ne (hr_red.eq_of_mk_eq FreeGroup.IsReduced.nil (hmem.trans FreeGroup.one_eq_mk))
  | succ k ih =>
    intro r hr hr_ne hmem; rw [List.ofFn_succ] at hr
    rw [List.ofFn_succ, List.flatten_cons, mem_munnVertsWord_append] at hmem
    obtain ⟨hf0_mk, hf0_not⟩ := mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mp (hfs' 0)
    have hmk_yf : FreeGroup.mk ([ys 0] ++ fs' 0) = FreeGroup.mk [ys 0] := by
      rw [← FreeGroup.mul_mk, hf0_mk, mul_one]
    have hr_y0 : FreeGroup.IsReduced (FreeGroup.invRev r ++ [ys 0]) := by
      have hpre : FreeGroup.invRev r ++ [ys 0] <+:
          FreeGroup.invRev r ++ ys 0 :: List.ofFn fun j : Fin k ↦ ys j.succ :=
        ⟨List.ofFn fun j ↦ ys j.succ, by simp only [List.append_assoc, List.singleton_append]⟩
      exact hr.infix hpre.isInfix
    have hr_red : FreeGroup.IsReduced r := by
      simpa only [FreeGroup.invRev_invRev] using (hr.infix (List.prefix_append _ _).isInfix).invRev
    have hy0_cons_r : FreeGroup.IsReduced (((ys 0).1, !(ys 0).2) :: r) := by
      simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev,
        show FreeGroup.invRev [ys 0] = [((ys 0).1, !(ys 0).2)] from rfl,
        List.singleton_append] using hr_y0.invRev
    have hmul : (FreeGroup.mk [ys 0])⁻¹ * FreeGroup.mk r =
        FreeGroup.mk (((ys 0).1, !(ys 0).2) :: r) := by rw [FreeGroup.inv_mk_singleton]; rfl
    rw [hmk_yf] at hmem; rcases hmem with h1 | h2
    · rw [mem_munnVertsWord_append, mem_munnVertsWord_singleton] at h1
      rcases h1 with (h_one | h_eq) | hf_mem
      · exact hr_ne (hr_red.eq_of_mk_eq FreeGroup.IsReduced.nil (h_one.trans FreeGroup.one_eq_mk))
      · have hm0 : FreeGroup.mk (((ys 0).1, !(ys 0).2) :: r) = FreeGroup.mk [] := by
          change FreeGroup.mk [((ys 0).1, !(ys 0).2)] * FreeGroup.mk r = FreeGroup.mk []
          rw [← FreeGroup.inv_mk_singleton, ← h_eq, inv_mul_cancel, FreeGroup.one_eq_mk]
        nomatch hy0_cons_r.eq_of_mk_eq FreeGroup.IsReduced.nil hm0
      · rw [hmul] at hf_mem
        exact hf0_not (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
          ⟨_, hf_mem, r, hy0_cons_r, rfl⟩)
    · have hrev_cons : FreeGroup.invRev (((ys 0).1, !(ys 0).2) :: r) =
          FreeGroup.invRev r ++ [ys 0] := by simp [FreeGroup.invRev]
      have hr' : FreeGroup.IsReduced
          (FreeGroup.invRev (((ys 0).1, !(ys 0).2) :: r) ++ List.ofFn (fun j ↦ ys j.succ)) := by
        rwa [hrev_cons, List.append_assoc, List.singleton_append]
      rw [hmul] at h2; exact ih (fun j ↦ hfs' j.succ) hr' (List.cons_ne_nil _ _) h2

/-- Every slice `edgeDiffSlice X m n` is contained in `edgeDiffLanguageLeft X`. -/
theorem edgeDiffSlice_le_edgeDiffLanguageLeft (X : Type*) (m n : ℕ) :
    edgeDiffSlice X m n ≤ edgeDiffLanguageLeft X := by
  intro W hW; rcases mem_edgeDiffSlice_iff.mp hW with
    ⟨xs, x, ys, es, es', p₀, p₁, p₂, qx, fs, fs', hred_xs, hred_ys, hlast, hfirst,
      hes, hp₀, hp₁, hp₂, hfs, hes', hfs', hqx, rfl⟩
  let uPre := (List.ofFn fun i ↦ es i ++ [xs i]).flatten
  let uMid := p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂
  let uPost := (List.ofFn fun j ↦ [ys j] ++ fs j).flatten
  let vPre := (List.ofFn fun i ↦ es' i ++ [xs i]).flatten
  let vPost := (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten
  have hp₀_1 := mem_idempotentLanguage_iff_mk_eq_one.mp hp₀
  have hp₁_1 := mem_idempotentLanguage_iff_mk_eq_one.mp hp₁
  have hp₂_1 := mem_idempotentLanguage_iff_mk_eq_one.mp hp₂
  have hqx_pair := mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mp hqx
  have huPre_mk : FreeGroup.mk uPre = FreeGroup.mk (List.ofFn xs) :=
    mk_flatten_pre es xs fun i ↦ mem_idempotentLanguage_iff_mk_eq_one.mp (hes i)
  have hvPre_mk : FreeGroup.mk vPre = FreeGroup.mk (List.ofFn xs) :=
    mk_flatten_pre es' xs fun i ↦ mem_idempotentLanguage_iff_mk_eq_one.mp (hes' i).1
  have huMid_mk : FreeGroup.mk uMid = 1 := by
    simp only [uMid, ← FreeGroup.mul_mk, hp₀_1, hp₁_1, hp₂_1, one_mul, mul_one,
      ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
  have huPost_mk : FreeGroup.mk uPost = FreeGroup.mk (List.ofFn ys) :=
    mk_flatten_post ys fs fun j ↦ mem_idempotentLanguage_iff_mk_eq_one.mp (hfs j)
  have hvPost_mk : FreeGroup.mk vPost = FreeGroup.mk (List.ofFn ys) :=
    mk_flatten_post ys fs' fun j ↦ mem_idempotentLanguage_iff_mk_eq_one.mp (hfs' j).1
  refine mem_edgeDiffLanguageLeft_iff.mpr
    ⟨uPre ++ uMid ++ uPost, vPre ++ qx ++ vPost, ?_, ?_, rfl⟩
  · simp only [← FreeGroup.mul_mk, huPre_mk, hvPre_mk, huMid_mk, hqx_pair.1, huPost_mk, hvPost_mk]
  · refine ⟨FreeGroup.letterEdge (FreeGroup.mk (List.ofFn xs)) x, ?_, ?_⟩
    · rw [letterEdge_mem_munnEdgesWord_iff]; refine ⟨?_, ?_⟩
      · rw [mem_munnVertsWord_append]; left; rw [mem_munnVertsWord_append]; left
        rw [← huPre_mk]; exact mk_mem_munnVertsWord uPre
      · rw [mem_munnVertsWord_append]; left; rw [mem_munnVertsWord_append]; right
        rw [huPre_mk, inv_mul_cancel_left]
        exact mem_munnVertsWord_iff_prefix.mpr ⟨p₀ ++ [x],
          ⟨p₁ ++ [(x.1, !x.2)] ++ p₂, by simp [uMid, List.append_assoc]⟩,
          by rw [← FreeGroup.mul_mk, hp₀_1, one_mul]⟩
    · rw [letterEdge_mem_munnEdgesWord_iff, not_and]; intro _ hmem_gx
      have hred_wx := isReduced_append_singleton_of_last hred_xs hlast
      have hvPre_qx_mk : FreeGroup.mk (vPre ++ qx) = FreeGroup.mk (List.ofFn xs) := by
        rw [← FreeGroup.mul_mk, hvPre_mk, hqx_pair.1, mul_one]
      rw [mem_munnVertsWord_append, hvPre_qx_mk, inv_mul_cancel_left, mem_munnVertsWord_append,
        hvPre_mk, inv_mul_cancel_left] at hmem_gx
      rcases hmem_gx with (hvPre_mem | hqx_mem) | hvPost_mem
      · rw [FreeGroup.mul_mk] at hvPre_mem; exact notMem_munnVertsWord_pre hred_wx hes' hvPre_mem
      · exact hqx_pair.2 hqx_mem
      · have hred_iy : FreeGroup.IsReduced (FreeGroup.invRev [x] ++ List.ofFn ys) := by
          simpa only [show FreeGroup.invRev [x] = [(x.1, !x.2)] from rfl,
            List.singleton_append] using isReduced_inv_cons_ofFn hred_ys hfirst
        exact notMem_munnVertsWord_post hfs' hred_iy (List.cons_ne_nil _ _) hvPost_mem

/-- Exact slice decomposition $K_1 = \bigcup_{m, n \ge 0} K_{m, n}$ of `edgeDiffLanguageLeft X`. -/
theorem edgeDiffLanguageLeft_eq_iUnion_edgeDiffSlice (X : Type*) :
    edgeDiffLanguageLeft X = ⋃ (m : ℕ) (n : ℕ), edgeDiffSlice X m n := by
  apply le_antisymm
  · intro W hW; classical
    obtain ⟨u, v, hfg, ⟨e₀, he₀u, he₀v⟩, rfl⟩ := mem_edgeDiffLanguageLeft_iff.mp hW
    have hnsub : ¬ munnVertsWord u ⊆ munnVertsWord v := by
      rw [← munnEdgesWord_subset_iff_munnVertsWord_subset]; exact fun hs ↦ he₀v (hs he₀u)
    obtain ⟨h₀, hh₀u, hh₀v⟩ := Finset.not_subset.mp hnsub
    have hex_norm : ∃ k : ℕ, ∃ h ∈ munnVertsWord u, h ∉ munnVertsWord v ∧ FreeGroup.norm h = k :=
      ⟨FreeGroup.norm h₀, h₀, hh₀u, hh₀v, rfl⟩
    let k := Nat.find hex_norm; obtain ⟨h, hhu, hhv, hnorm⟩ := Nat.find_spec hex_norm
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have hn0 : FreeGroup.norm h = 0 := hnorm.trans hk0
      rw [FreeGroup.norm_eq_zero] at hn0; exact hhv (hn0 ▸ one_mem_munnVertsWord v)
    have htw_ne : h.toWord ≠ [] := fun hnil ↦ by
      have h0 : FreeGroup.norm h = 0 := by simp [FreeGroup.norm, hnil]
      omega
    let wList := h.toWord.dropLast; let x := h.toWord.getLast htw_ne
    have htw_eq : h.toWord = wList ++ [x] := (List.dropLast_append_getLast htw_ne).symm
    have hred_wx : FreeGroup.IsReduced (wList ++ [x]) := htw_eq ▸ FreeGroup.isReduced_toWord
    have hred_w : FreeGroup.IsReduced wList := hred_wx.infix (List.prefix_append _ _).isInfix
    have hh_mk : FreeGroup.mk (wList ++ [x]) = h := by rw [← htw_eq, FreeGroup.mk_toWord]
    have hw_norm : FreeGroup.norm (FreeGroup.mk wList) < k := by
      have hl := congrArg List.length htw_eq
      rw [List.length_append, List.length_singleton] at hl
      rw [FreeGroup.norm, FreeGroup.toWord_mk, hred_w.reduce_eq]
      have hnh : FreeGroup.norm h = h.toWord.length := rfl; omega
    have hw_u : FreeGroup.mk wList ∈ munnVertsWord u :=
      munnVertsWord_subset_of_isReduced hred_wx (hh_mk ▸ hhu)
        (mem_munnVertsWord_iff_prefix.mpr ⟨wList, ⟨[x], rfl⟩, rfl⟩)
    have hw_v : FreeGroup.mk wList ∈ munnVertsWord v := by
      by_contra hw_nv; exact Nat.find_min hex_norm hw_norm ⟨FreeGroup.mk wList, hw_u, hw_nv, rfl⟩
    obtain ⟨es, U, hu_eq, hes_prop⟩ := exists_firstVisit_isReduced hred_w hw_u
    obtain ⟨es', V, hv_eq, hes'_prop⟩ := exists_firstVisit_isReduced hred_w hw_v
    let m := wList.length; let xs : Fin m → X × Bool := fun i ↦ wList[i]
    have hxs_eq : List.ofFn xs = wList := List.ofFn_getElem
    have huPre_mk : FreeGroup.mk (List.ofFn fun i : Fin m ↦ es i ++ [xs i]).flatten =
        FreeGroup.mk wList := by rw [mk_flatten_pre es xs (fun i ↦ (hes_prop i).1), hxs_eq]
    have hvPre_mk : FreeGroup.mk (List.ofFn fun i : Fin m ↦ es' i ++ [xs i]).flatten =
        FreeGroup.mk wList := by rw [mk_flatten_pre es' xs (fun i ↦ (hes'_prop i).1), hxs_eq]
    have hUV_mk : FreeGroup.mk U = FreeGroup.mk V := by
      have h1 := congrArg FreeGroup.mk hu_eq; have h2 := congrArg FreeGroup.mk hv_eq
      change FreeGroup.mk u =
        FreeGroup.mk ((List.ofFn fun i : Fin m ↦ es i ++ [xs i]).flatten ++ U) at h1
      change FreeGroup.mk v =
        FreeGroup.mk ((List.ofFn fun i : Fin m ↦ es' i ++ [xs i]).flatten ++ V) at h2
      rw [← FreeGroup.mul_mk, huPre_mk] at h1; rw [← FreeGroup.mul_mk, hvPre_mk] at h2
      exact mul_left_cancel (h1.symm.trans (hfg.trans h2))
    have hx_not_V : FreeGroup.mk [x] ∉ munnVertsWord V := fun hxV ↦ hhv <| by
      rw [← hh_mk, FreeGroup.mul_mk.symm, hv_eq]
      change FreeGroup.mk wList * FreeGroup.mk [x] ∈
        munnVertsWord ((List.ofFn fun i : Fin m ↦ es' i ++ [xs i]).flatten ++ V)
      rw [mem_munnVertsWord_append, hvPre_mk, inv_mul_cancel_left]; exact Or.inr hxV
    have hx_mem_U : FreeGroup.mk [x] ∈ munnVertsWord U := by
      have hh_mem_u : FreeGroup.mk wList * FreeGroup.mk [x] ∈ munnVertsWord u := by
        rwa [FreeGroup.mul_mk, hh_mk]
      rw [hu_eq] at hh_mem_u
      change FreeGroup.mk wList * FreeGroup.mk [x] ∈
        munnVertsWord ((List.ofFn fun i : Fin m ↦ es i ++ [xs i]).flatten ++ U) at hh_mem_u
      rw [mem_munnVertsWord_append, huPre_mk, inv_mul_cancel_left] at hh_mem_u
      rcases hh_mem_u with hpre_mem | hU_mem
      · rw [FreeGroup.mul_mk, ← hxs_eq] at hpre_mem
        exact False.elim (notMem_munnVertsWord_pre (hxs_eq.symm ▸ hred_wx)
          (fun i ↦ mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mpr (hes_prop i))
          hpre_mem)
      · exact hU_mem
    obtain ⟨p₀, U₁, hU_eq, hp₀_one, -, -⟩ := exists_firstVisit_singleton hx_mem_U
    have hxi_mem_U₁ : FreeGroup.mk [(x.1, !x.2)] ∈ munnVertsWord U₁ := by
      by_contra hxi_not; cases htw_u1 : (FreeGroup.mk U₁).toWord with
      | nil =>
        have h1 : FreeGroup.mk U₁ = 1 := FreeGroup.toWord_eq_nil_iff.mp htw_u1
        have hV_mk : FreeGroup.mk V = FreeGroup.mk [x] := by
          rw [← hUV_mk, hU_eq, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hp₀_one, one_mul, h1,
            mul_one]
        exact hx_not_V (hV_mk ▸ mk_mem_munnVertsWord V)
      | cons c cs =>
        have hred_c : FreeGroup.IsReduced (c :: cs) :=
          htw_u1 ▸ FreeGroup.isReduced_toWord (x := FreeGroup.mk U₁)
        have hc_ne_xi : c ≠ (x.1, !x.2) := fun hc ↦ hxi_not <|
          mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
            ⟨FreeGroup.mk U₁, mk_mem_munnVertsWord U₁, cs, hc ▸ hred_c,
              by rw [← hc, ← htw_u1, FreeGroup.mk_toWord]⟩
        have hred_xc : FreeGroup.IsReduced (x :: c :: cs) :=
          FreeGroup.isReduced_cons_cons.mpr ⟨isReduced_pair_ne_inv fun hxEq ↦ hc_ne_xi <| by
            rw [hxEq]; simp, hred_c⟩
        have hV_mk : FreeGroup.mk V = FreeGroup.mk (x :: c :: cs) := by
          rw [← hUV_mk, hU_eq, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hp₀_one, one_mul,
            ← FreeGroup.mk_toWord (x := FreeGroup.mk U₁), htw_u1]; rfl
        exact hx_not_V (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
          ⟨FreeGroup.mk V, mk_mem_munnVertsWord V, c :: cs, hred_xc, hV_mk⟩)
    obtain ⟨p₁, U₂, hU₁_eq, hp₁_one, -, -⟩ := exists_firstVisit_singleton hxi_mem_U₁
    let yList := (FreeGroup.mk V).toWord
    have hred_y : FreeGroup.IsReduced yList := FreeGroup.isReduced_toWord
    have hU₂_mk : FreeGroup.mk U₂ = FreeGroup.mk yList := by
      have hU_mk : FreeGroup.mk U = FreeGroup.mk U₂ := by
        rw [hU_eq, hU₁_eq]; simp only [← FreeGroup.mul_mk, hp₀_one, hp₁_one, one_mul,
          ← FreeGroup.inv_mk_singleton, mul_inv_cancel_left]
      rw [← hU_mk, hUV_mk, FreeGroup.mk_toWord]
    obtain ⟨p₂, fs, hU₂_eq, hp₂_one, hfs_prop⟩ := exists_lastVisit_isReduced hred_y hU₂_mk
    obtain ⟨qx, fs', hV_eq, hqx_one, hfs'_prop⟩ :=
      exists_lastVisit_isReduced hred_y (FreeGroup.mk_toWord (x := FreeGroup.mk V)).symm
    let n := yList.length; let ys : Fin n → X × Bool := fun j ↦ yList[j]
    have hys_eq : List.ofFn ys = yList := List.ofFn_getElem
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨n, mem_edgeDiffSlice_iff.mpr ?_⟩⟩
    refine ⟨xs, x, ys, es, es', p₀, p₁, p₂, qx, fs, fs', hxs_eq.symm ▸ hred_w,
      hys_eq.symm ▸ hred_y, ?_, ?_,
      fun i ↦ mem_idempotentLanguage_iff_mk_eq_one.mpr (hes_prop i).1,
      mem_idempotentLanguage_iff_mk_eq_one.mpr hp₀_one,
      mem_idempotentLanguage_iff_mk_eq_one.mpr hp₁_one,
      mem_idempotentLanguage_iff_mk_eq_one.mpr hp₂_one,
      fun j ↦ mem_idempotentLanguage_iff_mk_eq_one.mpr (hfs_prop j).1,
      fun i ↦ mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mpr (hes'_prop i),
      fun j ↦ invRev_mem_avoidingIdempotentLanguage_iff.mp
        (mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mpr
          ⟨by rw [← FreeGroup.inv_mk, (hfs'_prop j).1, inv_one], (hfs'_prop j).2⟩),
      mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mpr
        ⟨hqx_one, fun hqx_mem ↦ hx_not_V
          (by rw [hV_eq, mem_munnVertsWord_append]; left; exact hqx_mem)⟩,
      ?_⟩
    · intro hm_pos; have hlt : m - 1 < wList.length := Nat.sub_lt hm_pos Nat.one_pos
      have hlast_eq : wList ++ [x] = wList.take (m - 1) ++ [xs ⟨m - 1, hlt⟩, x] := by
        have htd : wList = wList.take (m - 1) ++ [wList[m - 1]] :=
          (List.take_append_drop (m - 1) wList).symm.trans (congrArg (wList.take (m - 1) ++ ·)
            (by rw [List.drop_eq_getElem_cons hlt, show m - 1 + 1 = wList.length by omega,
              List.drop_length]))
        exact (congrArg (· ++ [x]) htd).trans (by rw [List.append_assoc]; rfl)
      have hpair_red : FreeGroup.IsReduced [xs ⟨m - 1, hlt⟩, x] :=
        hred_wx.infix (by rw [hlast_eq]; exact (List.suffix_append _ _).isInfix)
      intro heq_inv
      have hf1 : (xs ⟨m - 1, hlt⟩).1 = x.1 := by simpa only using congrArg Prod.fst heq_inv
      have hsame := (FreeGroup.isReduced_cons_cons.mp hpair_red).1 hf1
      have hf2 : (xs ⟨m - 1, hlt⟩).2 = !x.2 := by simpa only using congrArg Prod.snd heq_inv
      rw [hf2] at hsame; exact Bool.not_ne_self x.2 hsame
    · intro hn_pos hys0_eq; apply hx_not_V
      have hy_cons : yList = x :: yList.drop 1 := by
        rw [← List.take_append_drop 1 yList, List.take_one, List.head?_eq_some_head
          (List.ne_nil_of_length_pos hn_pos)]
        have hh0 : yList.head (List.ne_nil_of_length_pos hn_pos) = ys ⟨0, hn_pos⟩ := by
          simp [ys, List.head_eq_getElem]
        simp [hh0, hys0_eq]
      exact mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
        ⟨FreeGroup.mk V, mk_mem_munnVertsWord V, yList.drop 1, hy_cons ▸ hred_y,
          by rw [← hy_cons, FreeGroup.mk_toWord]⟩
    · have hu_full : u = (List.ofFn fun i ↦ es i ++ [xs i]).flatten ++
          (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
          (List.ofFn fun j ↦ [ys j] ++ fs j).flatten := by
        rw [hu_eq, hU_eq, hU₁_eq, hU₂_eq]; simp only [List.append_assoc]; rfl
      have hv_full : v = (List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++
          qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten := by
        rw [hv_eq, hV_eq]; simp only [List.append_assoc]; rfl
      rw [hu_full, hv_full]
  · exact Set.iUnion₂_subset fun m n ↦ edgeDiffSlice_le_edgeDiffLanguageLeft X m n
end SliceDecomposition

/-! ### 3. Explicit Context-Free Grammar $\Gamma$ for $K_1$ -/
section EdgeDiffGrammar

/-- Nonterminal symbols `{S, E, P_x, Q_x, Z_x}` of `edgeDiffCFG X`, over `Fin k × Bool`. -/
inductive EdgeDiffNT (k : ℕ) : Type
  | S : EdgeDiffNT k
  | E : EdgeDiffNT k
  | P : Fin k × Bool → EdgeDiffNT k
  | Q : Fin k × Bool → EdgeDiffNT k
  | Z : Fin k × Bool → EdgeDiffNT k
  deriving DecidableEq

private noncomputable def enumS (X : Type*) [Finite X] : List (X × Bool) :=
  let eX := (Finite.exists_equiv_fin X).choose_spec.some
  (List.finRange (Finite.exists_equiv_fin X).choose).flatMap fun i ↦
    [(eX.symm i, true), (eX.symm i, false)]
private lemma mem_enumS {X : Type*} [Finite X] (s : X × Bool) : s ∈ enumS X := by
  rcases s with ⟨a, b⟩; simp only [enumS, List.mem_flatMap]
  refine ⟨(Finite.exists_equiv_fin X).choose_spec.some a, List.mem_finRange _, ?_⟩; cases b <;> simp

private noncomputable def symOfNT {X : Type*} [Finite X]
    (q : Fin (Finite.exists_equiv_fin X).choose × Bool) : X × Bool :=
  ((Finite.exists_equiv_fin X).choose_spec.some.symm q.1, q.2)
private lemma symOfNT_avoidingNT {X : Type*} [Finite X] (a : X × Bool) :
    symOfNT (avoidingNT a) = a := by rcases a with ⟨x, b⟩; simp [avoidingNT_def, symOfNT]

/-- Explicit context-free grammar $\Gamma$ over `Option (X × Bool)` with start symbol `EdgeDiffNT.S`
generating `edgeDiffLanguageLeft X` ($K_1$). -/
noncomputable def edgeDiffCFG (X : Type*) [Finite X] :
    ContextFreeGrammar (Option (X × Bool)) where
  NT := EdgeDiffNT (Finite.exists_equiv_fin X).choose
  initial := .S
  rules :=
    let k := (Finite.exists_equiv_fin X).choose
    let _ := Classical.typeDecidableEq (ContextFreeRule (Option (X × Bool)) (EdgeDiffNT k))
    let eX := (Finite.exists_equiv_fin X).choose_spec.some
    let allS := (List.finRange k).flatMap fun i ↦ [(eX.symm i, true), (eX.symm i, false)]
    let rS : List (ContextFreeRule (Option (X × Bool)) (EdgeDiffNT k)) :=
      allS.map fun x ↦ ⟨.S, [.nonterminal (.P (avoidingNT x))]⟩
    let rP1 := allS.flatMap fun x ↦
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT (x.1, !x.2))).map fun y ↦
        ⟨.P (avoidingNT x), [.nonterminal .E, .terminal (some x), .nonterminal (.P (avoidingNT y)),
          .terminal (some (x.1, !x.2)), .nonterminal (.Z (avoidingNT x))]⟩
    let rP2 := allS.flatMap fun x ↦
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT x)).map fun y ↦
        ⟨.P (avoidingNT x), [.nonterminal .E, .terminal (some x), .nonterminal .E,
          .terminal (some (x.1, !x.2)), .nonterminal .E, .nonterminal (.Q (avoidingNT y)),
          .nonterminal (.Z (avoidingNT x))]⟩
    let rQ := allS.flatMap fun x ↦ ⟨.Q (avoidingNT x), [.terminal none]⟩ ::
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT (x.1, !x.2))).map fun y ↦
        ⟨.Q (avoidingNT x), [.terminal (some x), .nonterminal .E, .nonterminal (.Q (avoidingNT y)),
          .nonterminal (.Z (avoidingNT (x.1, !x.2))), .terminal (some (x.1, !x.2))]⟩
    let rE := ⟨.E, []⟩ :: ⟨.E, [.nonterminal .E, .nonterminal .E]⟩ ::
      allS.map fun x ↦ ⟨.E, [.terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2))]⟩
    let rZ := allS.flatMap fun x ↦ ⟨.Z (avoidingNT x), []⟩ ::
      ⟨.Z (avoidingNT x), [.nonterminal (.Z (avoidingNT x)), .nonterminal (.Z (avoidingNT x))]⟩ ::
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT x)).map fun y ↦
        ⟨.Z (avoidingNT x), [.terminal (some y), .nonterminal (.Z (avoidingNT (y.1, !y.2))),
          .terminal (some (y.1, !y.2))]⟩
    (rS ++ rP1 ++ rP2 ++ rQ ++ rE ++ rZ).toFinset
theorem edgeDiffCFG_def (X : Type*) [Finite X] : edgeDiffCFG X =
    { NT := EdgeDiffNT (Finite.exists_equiv_fin X).choose, initial := .S
      rules := (edgeDiffCFG X).rules } := rfl

private def IsEdgeDiffRule {X : Type*} [Finite X]
    (r : ContextFreeRule (Option (X × Bool)) (EdgeDiffNT (Finite.exists_equiv_fin X).choose)) :
    Prop :=
  (∃ x : X × Bool, r = ⟨.S, [.nonterminal (.P (avoidingNT x))]⟩) ∨
  (∃ x y : X × Bool, y ≠ (x.1, !x.2) ∧ r = ⟨.P (avoidingNT x),
    [.nonterminal .E, .terminal (some x), .nonterminal (.P (avoidingNT y)),
      .terminal (some (x.1, !x.2)), .nonterminal (.Z (avoidingNT x))]⟩) ∨
  (∃ x y : X × Bool, y ≠ x ∧ r = ⟨.P (avoidingNT x),
    [.nonterminal .E, .terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2)),
      .nonterminal .E, .nonterminal (.Q (avoidingNT y)), .nonterminal (.Z (avoidingNT x))]⟩) ∨
  (∃ x : X × Bool, r = ⟨.Q (avoidingNT x), [.terminal none]⟩ ∨
    ∃ y : X × Bool, y ≠ (x.1, !x.2) ∧ r = ⟨.Q (avoidingNT x),
      [.terminal (some x), .nonterminal .E, .nonterminal (.Q (avoidingNT y)),
        .nonterminal (.Z (avoidingNT (x.1, !x.2))), .terminal (some (x.1, !x.2))]⟩) ∨
  (r = ⟨.E, []⟩ ∨ r = ⟨.E, [.nonterminal .E, .nonterminal .E]⟩ ∨
    ∃ x : X × Bool,
      r = ⟨.E, [.terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2))]⟩) ∨
  (∃ x : X × Bool, r = ⟨.Z (avoidingNT x), []⟩ ∨
    r = ⟨.Z (avoidingNT x),
      [.nonterminal (.Z (avoidingNT x)), .nonterminal (.Z (avoidingNT x))]⟩ ∨
    ∃ y : X × Bool, y ≠ x ∧ r = ⟨.Z (avoidingNT x),
      [.terminal (some y), .nonterminal (.Z (avoidingNT (y.1, !y.2))),
        .terminal (some (y.1, !y.2))]⟩)

/-- Characterization of the production rules of `edgeDiffCFG X`. -/
theorem mem_rules_edgeDiffCFG_iff {X : Type*} [Finite X]
    {r : ContextFreeRule (Option (X × Bool)) (edgeDiffCFG X).NT} :
    r ∈ (edgeDiffCFG X).rules ↔
      (∃ x : X × Bool, r = ⟨.S, [.nonterminal (.P (avoidingNT x))]⟩) ∨
      (∃ x y : X × Bool, y ≠ (x.1, !x.2) ∧ r = ⟨.P (avoidingNT x),
        [.nonterminal .E, .terminal (some x), .nonterminal (.P (avoidingNT y)),
          .terminal (some (x.1, !x.2)), .nonterminal (.Z (avoidingNT x))]⟩) ∨
      (∃ x y : X × Bool, y ≠ x ∧ r = ⟨.P (avoidingNT x),
        [.nonterminal .E, .terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2)),
          .nonterminal .E, .nonterminal (.Q (avoidingNT y)), .nonterminal (.Z (avoidingNT x))]⟩) ∨
      (∃ x : X × Bool, r = ⟨.Q (avoidingNT x), [.terminal none]⟩ ∨
        ∃ y : X × Bool, y ≠ (x.1, !x.2) ∧ r = ⟨.Q (avoidingNT x),
          [.terminal (some x), .nonterminal .E, .nonterminal (.Q (avoidingNT y)),
            .nonterminal (.Z (avoidingNT (x.1, !x.2))), .terminal (some (x.1, !x.2))]⟩) ∨
      (r = ⟨.E, []⟩ ∨ r = ⟨.E, [.nonterminal .E, .nonterminal .E]⟩ ∨
        ∃ x : X × Bool,
          r = ⟨.E, [.terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2))]⟩) ∨
      (∃ x : X × Bool, r = ⟨.Z (avoidingNT x), []⟩ ∨
        r = ⟨.Z (avoidingNT x),
          [.nonterminal (.Z (avoidingNT x)), .nonterminal (.Z (avoidingNT x))]⟩ ∨
        ∃ y : X × Bool, y ≠ x ∧ r = ⟨.Z (avoidingNT x),
          [.terminal (some y), .nonterminal (.Z (avoidingNT (y.1, !y.2))),
            .terminal (some (y.1, !y.2))]⟩) := by
  let k := (Finite.exists_equiv_fin X).choose
  let r₀ : ContextFreeRule (Option (X × Bool)) (EdgeDiffNT k) := r
  change r₀ ∈ @List.toFinset _ (Classical.typeDecidableEq _) _ ↔ IsEdgeDiffRule r₀
  rw [@List.mem_toFinset _ (Classical.typeDecidableEq _)]
  let allS := enumS X
  change r₀ ∈
    (allS.map fun x ↦ ⟨.S, [.nonterminal (.P (avoidingNT x))]⟩) ++
    (allS.flatMap fun x ↦
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT (x.1, !x.2))).map fun y ↦
        ⟨.P (avoidingNT x), [.nonterminal .E, .terminal (some x), .nonterminal (.P (avoidingNT y)),
          .terminal (some (x.1, !x.2)), .nonterminal (.Z (avoidingNT x))]⟩) ++
    (allS.flatMap fun x ↦
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT x)).map fun y ↦
        ⟨.P (avoidingNT x), [.nonterminal .E, .terminal (some x), .nonterminal .E,
          .terminal (some (x.1, !x.2)), .nonterminal .E, .nonterminal (.Q (avoidingNT y)),
          .nonterminal (.Z (avoidingNT x))]⟩) ++
    (allS.flatMap fun x ↦ ⟨.Q (avoidingNT x), [.terminal none]⟩ ::
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT (x.1, !x.2))).map fun y ↦
        ⟨.Q (avoidingNT x), [.terminal (some x), .nonterminal .E, .nonterminal (.Q (avoidingNT y)),
          .nonterminal (.Z (avoidingNT (x.1, !x.2))), .terminal (some (x.1, !x.2))]⟩) ++
    (⟨.E, []⟩ :: ⟨.E, [.nonterminal .E, .nonterminal .E]⟩ ::
      allS.map fun x ↦ ⟨.E, [.terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2))]⟩) ++
    (allS.flatMap fun x ↦ ⟨.Z (avoidingNT x), []⟩ ::
      ⟨.Z (avoidingNT x), [.nonterminal (.Z (avoidingNT x)), .nonterminal (.Z (avoidingNT x))]⟩ ::
      (allS.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT x)).map fun y ↦
        ⟨.Z (avoidingNT x), [.terminal (some y), .nonterminal (.Z (avoidingNT (y.1, !y.2))),
          .terminal (some (y.1, !y.2))]⟩) ↔ IsEdgeDiffRule r₀
  simp only [IsEdgeDiffRule, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
    List.mem_filter, decide_eq_true_eq, ne_eq, avoidingNT_inj, allS, mem_enumS, true_and,
    eq_comm (b := r₀), or_assoc]

private def MainSymInv {T N : Type*} (P : N → List T → Prop) : Symbol T N → List T → Prop
  | .terminal a, part => part = [a]
  | .nonterminal A, part => P A part

private lemma main_f2_app {T N : Type*} {P : N → List T → Prop}
    {u₁ u₂ : List (Symbol T N)} {ps : List (List T)} :
    List.Forall₂ (MainSymInv P) (u₁ ++ u₂) ps ↔ ∃ ps₁ ps₂, ps = ps₁ ++ ps₂ ∧
      List.Forall₂ (MainSymInv P) u₁ ps₁ ∧ List.Forall₂ (MainSymInv P) u₂ ps₂ := by
  induction u₁ generalizing ps with
  | nil => simp
  | cons _ _ ih =>
    refine ⟨fun h ↦ ?_, fun ⟨_, _, heq, h₁, h₂⟩ ↦ ?_⟩
    · cases h with | @cons _ p _ _ hp hr =>
        obtain ⟨ps₁, ps₂, rfl, h₁, h₂⟩ := ih.mp hr; exact ⟨p :: ps₁, ps₂, rfl, .cons hp h₁, h₂⟩
    · subst heq; cases h₁ with | @cons _ _ _ _ hp hr => exact .cons hp (ih.mpr ⟨_, _, rfl, hr, h₂⟩)

private lemma main_derives_nt_ind {T : Type*} {g : ContextFreeGrammar T}
    {P : g.NT → List T → Prop}
    (hstep : ∀ r ∈ g.rules, ∀ ps : List (List T),
      List.Forall₂ (MainSymInv P) r.output ps → P r.input ps.flatten)
    {A : g.NT} {w : List T} (h : g.Derives [.nonterminal A] (w.map Symbol.terminal)) : P A w := by
  have hterm : ∀ v : List T, List.Forall₂ (MainSymInv P) (v.map Symbol.terminal)
      (v.map (· :: [])) ∧ (v.map (· :: [])).flatten = v := fun v ↦ by
    induction v with
    | nil => exact ⟨.nil, rfl⟩
    | cons a _ ih => exact ⟨.cons rfl ih.1, congrArg (a :: ·) ih.2⟩
  suffices hchain : ∀ {u : List (Symbol T g.NT)} {v : List T},
      g.Derives u (v.map Symbol.terminal) →
        ∃ ps : List (List T), List.Forall₂ (MainSymInv P) u ps ∧ ps.flatten = v by
    obtain ⟨ps, hps, rfl⟩ := hchain h; cases hps with | @cons _ p _ _ hp hnil =>
      cases hnil
      simpa only [MainSymInv, List.flatten_cons, List.flatten_nil, List.append_nil] using hp
  intro u v huv; refine Relation.ReflTransGen.head_induction_on huv
    ⟨v.map (· :: []), (hterm v).1, (hterm v).2⟩ ?_
  rintro _ _ ⟨r, hr, hrew⟩ - ⟨ps, hps, rfl⟩
  obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew; rw [List.append_assoc] at hps ⊢
  obtain ⟨ps₁, ps₂₃, rfl, h₁, h₂₃⟩ := main_f2_app.mp hps
  obtain ⟨ps₂, ps₃, rfl, h₂, h₃⟩ := main_f2_app.mp h₂₃
  refine ⟨ps₁ ++ [ps₂.flatten] ++ ps₃, ?_, by simp [List.flatten_append, List.append_assoc]⟩
  rw [List.append_assoc]
  exact main_f2_app.mpr ⟨ps₁, [ps₂.flatten] ++ ps₃, rfl, h₁, .cons (hstep r hr ps₂ h₂) h₃⟩

private lemma derives_out_chain {T : Type*} {g : ContextFreeGrammar T} {A : g.NT}
    {out : List (Symbol T g.NT)} (hr : ⟨A, out⟩ ∈ g.rules) {ps : List (List T)}
    (hps : List.Forall₂ (MainSymInv fun B u ↦ g.Derives [.nonterminal B] (u.map Symbol.terminal))
      out ps) : g.Derives [.nonterminal A] (ps.flatten.map Symbol.terminal) := by
  refine ContextFreeGrammar.Produces.trans_derives ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩ ?_
  clear hr; induction hps with
  | nil => exact .refl []
  | @cons s p u _ hs _ ih =>
    rw [List.flatten_cons]
    refine ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨p, _, rfl, ?_, ih⟩
    cases s with | terminal => subst hs; exact .refl _ | nonterminal => exact hs

private def EdgeDiffInv {X : Type*} [Finite X] :
    EdgeDiffNT (Finite.exists_equiv_fin X).choose → List (Option (X × Bool)) → Prop
  | .S, W => W ∈ edgeDiffLanguageLeft X
  | .E, W => ∃ e ∈ idempotentLanguage X, W = e.map some
  | .Z q, W => ∃ z ∈ avoidingIdempotentLanguage (symOfNT (X := X) q), W = z.map some
  | .Q q, W => ∃ (n : ℕ) (ys : Fin n → X × Bool) (fs fs' : Fin n → List (X × Bool)),
      FreeGroup.IsReduced (List.ofFn ys) ∧ (∀ h : 0 < n, ys ⟨0, h⟩ = symOfNT (X := X) q) ∧
      (∀ j, fs j ∈ idempotentLanguage X) ∧
      (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) ∧
      W = ((List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
        (FreeGroup.invRev ((List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some
  | .P q, W => ∃ (m n : ℕ) (xs : Fin m → X × Bool) (x : X × Bool) (ys : Fin n → X × Bool)
        (es es' : Fin m → List (X × Bool)) (p₀ p₁ p₂ qx : List (X × Bool))
        (fs fs' : Fin n → List (X × Bool)),
      (if h : 0 < m then xs ⟨0, h⟩ = symOfNT (X := X) q else x = symOfNT (X := X) q) ∧
      FreeGroup.IsReduced (List.ofFn xs) ∧ FreeGroup.IsReduced (List.ofFn ys) ∧
      (∀ h : 0 < m, xs ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ (x.1, !x.2)) ∧
      (∀ h : 0 < n, ys ⟨0, h⟩ ≠ x) ∧
      (∀ i, es i ∈ idempotentLanguage X) ∧ p₀ ∈ idempotentLanguage X ∧
      p₁ ∈ idempotentLanguage X ∧ p₂ ∈ idempotentLanguage X ∧ (∀ j, fs j ∈ idempotentLanguage X) ∧
      (∀ i, es' i ∈ avoidingIdempotentLanguage (xs i)) ∧
      (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) ∧
      qx ∈ avoidingIdempotentLanguage x ∧
      W = ((List.ofFn fun i ↦ es i ++ [xs i]).flatten ++
            (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
            (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
          (FreeGroup.invRev ((List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++
            qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some

private lemma ne_inv_symm {X : Type*} {a b : X × Bool} (h : a ≠ (b.1, !b.2)) :
    b ≠ (a.1, !a.2) := by rintro rfl; apply h; simp

private lemma isReduced_ofFn_fin_cons {X : Type*} {k : ℕ} {x : X × Bool} {xs : Fin k → X × Bool}
    (hr : FreeGroup.IsReduced (List.ofFn xs)) (h0 : ∀ hk : 0 < k, xs ⟨0, hk⟩ ≠ (x.1, !x.2)) :
    FreeGroup.IsReduced (List.ofFn (Fin.cons x xs)) := by
  cases k with
  | zero => simp [FreeGroup.IsReduced.singleton]
  | succ k' =>
    have hfn : List.ofFn (Fin.cons x xs) = x :: xs 0 :: List.ofFn (fun i ↦ xs i.succ) := by
      rw [List.ofFn_succ, List.ofFn_succ]; rfl
    rw [hfn]; rw [List.ofFn_succ] at hr
    exact FreeGroup.isReduced_cons_cons.mpr
      ⟨isReduced_pair_ne_inv (ne_inv_symm (h0 (Nat.succ_pos k'))), hr⟩

private lemma p1_word_eq {X : Type*} {m : ℕ} (e₀ z₀ : List (X × Bool)) (x : X × Bool)
    (es es' : Fin m → List (X × Bool)) (xs : Fin m → X × Bool)
    (mid uPost vPost qx : List (X × Bool)) :
    [e₀.map some, [some x],
      (((List.ofFn fun i ↦ es i ++ [xs i]).flatten ++ mid ++ uPost).map some ++ [none] ++
        (FreeGroup.invRev ((List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++ qx ++ vPost)).map some),
      [some (x.1, !x.2)], z₀.map some].flatten =
    (((List.ofFn fun i ↦ Fin.cons (α := fun _ ↦ List (X × Bool)) e₀ es i ++
        [Fin.cons (α := fun _ ↦ X × Bool) x xs i]).flatten ++ mid ++ uPost).map some ++ [none] ++
      (FreeGroup.invRev ((List.ofFn fun i ↦
        Fin.cons (α := fun _ ↦ List (X × Bool)) (FreeGroup.invRev z₀) es' i ++
          [Fin.cons (α := fun _ ↦ X × Bool) x xs i]).flatten ++ qx ++ vPost)).map some) := by
  have h1 : (List.ofFn fun i ↦ Fin.cons (α := fun _ ↦ List (X × Bool)) e₀ es i ++
      [Fin.cons (α := fun _ ↦ X × Bool) x xs i]).flatten =
      e₀ ++ ([x] ++ (List.ofFn fun i ↦ es i ++ [xs i]).flatten) := by
    rw [List.ofFn_succ]; simp [List.append_assoc]
  have h2 : (List.ofFn fun i ↦
      Fin.cons (α := fun _ ↦ List (X × Bool)) (FreeGroup.invRev z₀) es' i ++
        [Fin.cons (α := fun _ ↦ X × Bool) x xs i]).flatten =
      FreeGroup.invRev z₀ ++ ([x] ++ (List.ofFn fun i ↦ es' i ++ [xs i]).flatten) := by
    rw [List.ofFn_succ]; simp [List.append_assoc]
  rw [h1, h2]
  have hinv : FreeGroup.invRev (FreeGroup.invRev z₀ ++
      ([x] ++ (List.ofFn fun i ↦ es' i ++ [xs i]).flatten) ++ qx ++ vPost) =
      FreeGroup.invRev vPost ++ FreeGroup.invRev qx ++
        FreeGroup.invRev (List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++ [(x.1, !x.2)] ++ z₀ := by
    simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev,
      show FreeGroup.invRev [x] = [(x.1, !x.2)] from rfl, List.append_assoc]
  rw [hinv]; simp only [List.flatten_cons, List.flatten_nil, FreeGroup.invRev_append,
    List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil]

private lemma q_word_eq {X : Type*} {n : ℕ} (x : X × Bool) (f₀ z₀ : List (X × Bool))
    (ys : Fin n → X × Bool) (fs fs' : Fin n → List (X × Bool)) :
    [[some x], f₀.map some,
      ((List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
        (FreeGroup.invRev ((List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some,
      z₀.map some, [some (x.1, !x.2)]].flatten =
    ((List.ofFn fun j ↦ [Fin.cons (α := fun _ ↦ X × Bool) x ys j] ++
      Fin.cons (α := fun _ ↦ List (X × Bool)) f₀ fs j).flatten).map some ++ [none] ++
      (FreeGroup.invRev ((List.ofFn fun j ↦ [Fin.cons (α := fun _ ↦ X × Bool) x ys j] ++
        Fin.cons (α := fun _ ↦ List (X × Bool)) (FreeGroup.invRev z₀) fs' j).flatten)).map
          some := by
  have h1 : (List.ofFn fun j ↦ [Fin.cons (α := fun _ ↦ X × Bool) x ys j] ++
      Fin.cons (α := fun _ ↦ List (X × Bool)) f₀ fs j).flatten =
      [x] ++ (f₀ ++ (List.ofFn fun j ↦ [ys j] ++ fs j).flatten) := by rw [List.ofFn_succ]; simp
  have h2 : (List.ofFn fun j ↦ [Fin.cons (α := fun _ ↦ X × Bool) x ys j] ++
      Fin.cons (α := fun _ ↦ List (X × Bool)) (FreeGroup.invRev z₀) fs' j).flatten =
      [x] ++ (FreeGroup.invRev z₀ ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten) := by
    rw [List.ofFn_succ]; simp
  rw [h1, h2]
  have hinv : FreeGroup.invRev ([x] ++ (FreeGroup.invRev z₀ ++
      (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)) =
      FreeGroup.invRev (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten ++ z₀ ++ [(x.1, !x.2)] := by
    simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev,
      show FreeGroup.invRev [x] = [(x.1, !x.2)] from rfl, List.append_assoc]
  rw [hinv]; simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

private lemma derives_edgeDiffCFG_sound {X : Type*} [Finite X]
    {A : (edgeDiffCFG X).NT} {W : List (Option (X × Bool))}
    (h : (edgeDiffCFG X).Derives [.nonterminal A] (W.map Symbol.terminal)) :
    EdgeDiffInv (X := X) A W := by
  refine main_derives_nt_ind (g := edgeDiffCFG X) (P := EdgeDiffInv)
    (fun r hr ps hps ↦ ?_) h
  rw [mem_rules_edgeDiffCFG_iff] at hr
  rcases hr with ⟨x, rfl⟩ | ⟨x, y, hy, rfl⟩ | ⟨x, y, hy, rfl⟩ |
      ⟨x, rfl | ⟨y, hy, rfl⟩⟩ | (rfl | rfl | ⟨x, rfl⟩) | ⟨x, rfl | rfl | ⟨y, hy, rfl⟩⟩
  · cases hps with | @cons _ _ _ _ hP hnil =>
      cases hnil; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rcases hP with ⟨m, n, xs, x', ys, es, es', p₀, p₁, p₂, qx, fs, fs',
        -, hrx, hry, hlast, hfirst, hes, hp₀, hp₁, hp₂, hfs, hes', hfs', hqx, rfl⟩
      exact edgeDiffSlice_le_edgeDiffLanguageLeft X m n (mem_edgeDiffSlice_iff.mpr
        ⟨xs, x', ys, es, es', p₀, p₁, p₂, qx, fs, fs', hrx, hry, hlast, hfirst,
          hes, hp₀, hp₁, hp₂, hfs, hes', hfs', hqx, rfl⟩)
  · cases hps with | @cons _ _ _ _ hE hr₁ => cases hr₁ with | @cons _ _ _ _ hx hr₂ =>
    cases hr₂ with | @cons _ _ _ _ hP hr₃ => cases hr₃ with | @cons _ _ _ _ hxi hr₄ =>
    cases hr₄ with | @cons _ _ _ _ hZ hnil =>
      cases hnil; subst hx hxi; obtain ⟨e₀, he₀, rfl⟩ := hE; obtain ⟨z₀, hz₀, rfl⟩ := hZ
      rw [symOfNT_avoidingNT] at hz₀
      rcases hP with ⟨m, n, xs, x', ys, es, es', p₀, p₁, p₂, qx, fs, fs',
        hhead, hrx, hry, hlast, hfirst, hes, hp₀, hp₁, hp₂, hfs, hes', hfs', hqx, rfl⟩
      rw [symOfNT_avoidingNT] at hhead
      let xs' : Fin (m + 1) → X × Bool := Fin.cons x xs
      have hred_xs' : FreeGroup.IsReduced (List.ofFn xs') :=
        isReduced_ofFn_fin_cons (x := x) hrx fun hm ↦ by
          simp only [hm, ↓reduceDIte] at hhead; rwa [hhead]
      have hlast' : ∀ hpos : 0 < m + 1,
          xs' ⟨m + 1 - 1, Nat.sub_lt hpos Nat.one_pos⟩ ≠ (x'.1, !x'.2) := fun _ ↦ by
        cases m with
        | zero => simp only [Nat.lt_irrefl, ↓reduceDIte] at hhead; subst hhead; exact ne_inv_symm hy
        | succ m' =>
          have hidx : (⟨m' + 1 + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ :
              Fin (m' + 2)) = Fin.succ ⟨m', Nat.lt_succ_self m'⟩ := rfl
          rw [hidx]; exact hlast (Nat.succ_pos m')
      exact ⟨m + 1, n, xs', x', ys, Fin.cons e₀ es, Fin.cons (FreeGroup.invRev z₀) es',
        p₀, p₁, p₂, qx, fs, fs', by simp [xs', symOfNT_avoidingNT], hred_xs', hry, hlast', hfirst,
        Fin.cases he₀ hes, hp₀, hp₁, hp₂, hfs,
        Fin.cases (invRev_mem_avoidingIdempotentLanguage_iff.mpr hz₀) hes', hfs', hqx,
        p1_word_eq e₀ z₀ x es es' xs _ _ _ _⟩
  · cases hps with | @cons _ _ _ _ hE₀ hr₁ => cases hr₁ with | @cons _ _ _ _ hx hr₂ =>
    cases hr₂ with | @cons _ _ _ _ hE₁ hr₃ => cases hr₃ with | @cons _ _ _ _ hxi hr₄ =>
    cases hr₄ with | @cons _ _ _ _ hE₂ hr₅ => cases hr₅ with | @cons _ _ _ _ hQ hr₆ =>
    cases hr₆ with | @cons _ _ _ _ hZ hnil =>
      cases hnil; subst hx hxi; obtain ⟨p₀, hp₀, rfl⟩ := hE₀; obtain ⟨p₁, hp₁, rfl⟩ := hE₁
      obtain ⟨p₂, hp₂, rfl⟩ := hE₂; obtain ⟨z₀, hz₀, rfl⟩ := hZ
      rw [symOfNT_avoidingNT] at hz₀
      rcases hQ with ⟨n, ys, fs, fs', hry, hy_head, hfs, hfs', rfl⟩
      rw [symOfNT_avoidingNT] at hy_head
      let xs0 : Fin 0 → X × Bool := Fin.elim0; let es0 : Fin 0 → List (X × Bool) := Fin.elim0
      have h0_red : FreeGroup.IsReduced (List.ofFn xs0) := by
        rw [List.ofFn_zero]; exact FreeGroup.IsReduced.nil
      have h0_last : ∀ h0 : 0 < 0, xs0 ⟨0 - 1, Nat.sub_lt h0 Nat.one_pos⟩ ≠ (x.1, !x.2) :=
        fun h0 ↦ nomatch h0
      have hfirst0 : ∀ hn : 0 < n, ys ⟨0, hn⟩ ≠ x := fun hn ↦ by rw [hy_head hn]; exact hy
      refine ⟨0, n, xs0, x, ys, es0, es0, p₀, p₁, p₂, FreeGroup.invRev z₀,
        fs, fs', by simp [symOfNT_avoidingNT], h0_red, hry, h0_last, hfirst0,
        fun i ↦ Fin.elim0 i, hp₀, hp₁, hp₂, hfs, fun i ↦ Fin.elim0 i, hfs',
        invRev_mem_avoidingIdempotentLanguage_iff.mpr hz₀, ?_⟩
      simp only [List.ofFn_zero, List.flatten_cons, List.flatten_nil, FreeGroup.invRev_append,
        FreeGroup.invRev_invRev, List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append, List.append_nil]
  · cases hps with | @cons _ _ _ _ hnone hnil =>
      cases hnil; subst hnone
      let ys0 : Fin 0 → X × Bool := Fin.elim0; let fs0 : Fin 0 → List (X × Bool) := Fin.elim0
      have h0_red : FreeGroup.IsReduced (List.ofFn ys0) := by
        rw [List.ofFn_zero]; exact FreeGroup.IsReduced.nil
      have h0_head : ∀ h0 : 0 < 0, ys0 ⟨0, h0⟩ = symOfNT (avoidingNT x) := fun h0 ↦ nomatch h0
      exact ⟨0, ys0, fs0, fs0, h0_red, h0_head, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        by simp only [List.ofFn_zero, List.flatten_cons, List.flatten_nil, FreeGroup.invRev_empty,
          List.map_nil, List.nil_append, List.append_nil]⟩
  · cases hps with | @cons _ _ _ _ hx hr₁ => cases hr₁ with | @cons _ _ _ _ hE hr₂ =>
    cases hr₂ with | @cons _ _ _ _ hQ hr₃ => cases hr₃ with | @cons _ _ _ _ hZ hr₄ =>
    cases hr₄ with | @cons _ _ _ _ hxi hnil =>
      cases hnil; subst hx hxi; obtain ⟨f₀, hf₀, rfl⟩ := hE; obtain ⟨z₀, hz₀, rfl⟩ := hZ
      rw [symOfNT_avoidingNT] at hz₀
      rcases hQ with ⟨n, ys, fs, fs', hry, hy_head, hfs, hfs', rfl⟩
      rw [symOfNT_avoidingNT] at hy_head
      have hred_ys' := isReduced_ofFn_fin_cons (x := x) hry fun hn ↦ by rw [hy_head hn]; exact hy
      exact ⟨n + 1, Fin.cons x ys, Fin.cons f₀ fs, Fin.cons (FreeGroup.invRev z₀) fs', hred_ys',
        fun _ ↦ by simp [symOfNT_avoidingNT], Fin.cases hf₀ hfs,
        Fin.cases (invRev_mem_avoidingIdempotentLanguage_iff.mpr hz₀) hfs',
        q_word_eq x f₀ z₀ ys fs fs'⟩
  · cases hps; exact ⟨[], nil_mem_idempotentLanguage, rfl⟩
  · cases hps with | @cons _ _ _ _ h₁ hr₁ => cases hr₁ with | @cons _ _ _ _ h₂ hnil =>
      cases hnil; obtain ⟨e₁, he₁, rfl⟩ := h₁; obtain ⟨e₂, he₂, rfl⟩ := h₂
      refine ⟨e₁ ++ e₂, ?_, by simp⟩
      rw [mem_idempotentLanguage_iff_mk_eq_one] at he₁ he₂ ⊢
      rw [← FreeGroup.mul_mk, he₁, he₂, mul_one]
  · cases hps with | @cons _ _ _ _ hx hr₁ => cases hr₁ with | @cons _ _ _ _ hE hr₂ =>
    cases hr₂ with | @cons _ _ _ _ hxi hnil =>
      cases hnil; subst hx hxi; obtain ⟨e₀, he₀, rfl⟩ := hE
      refine ⟨[x] ++ e₀ ++ [(x.1, !x.2)], ?_, by simp⟩
      rw [mem_idempotentLanguage_iff_mk_eq_one] at he₀ ⊢
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, he₀, mul_one,
        ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
  · cases hps; change ∃ z ∈ avoidingIdempotentLanguage (symOfNT (avoidingNT x)), [] = z.map some
    exact ⟨[], by rw [symOfNT_avoidingNT]; exact nil_mem_avoidingIdempotentLanguage x, rfl⟩
  · cases hps with | @cons _ _ _ _ h₁ hr₁ => cases hr₁ with | @cons _ _ _ _ h₂ hnil =>
      cases hnil; obtain ⟨z₁, hz₁, rfl⟩ := h₁; obtain ⟨z₂, hz₂, rfl⟩ := h₂
      change ∃ z ∈ avoidingIdempotentLanguage (symOfNT (avoidingNT x)), _
      rw [symOfNT_avoidingNT] at hz₁ hz₂ ⊢; refine ⟨z₁ ++ z₂, ?_, by simp⟩
      rw [mem_avoidingIdempotentLanguage_iff, FreeMonoid.ofList_append, map_mul]
      exact ⟨InverseSemigroup.mul_mem_idempotents hz₁.1 hz₂.1,
        avoidsBranch_mul_of_isIdempotentElem hz₁.1 hz₁.2 hz₂.2⟩
  · cases hps with | @cons _ _ _ _ hyT hr₁ => cases hr₁ with | @cons _ _ _ _ hZ hr₂ =>
    cases hr₂ with | @cons _ _ _ _ hyiT hnil =>
      cases hnil; subst hyT hyiT; obtain ⟨z₀, hz₀, rfl⟩ := hZ
      change ∃ z ∈ avoidingIdempotentLanguage (symOfNT (avoidingNT x)), _
      rw [symOfNT_avoidingNT] at hz₀ ⊢; refine ⟨[y] ++ z₀ ++ [(y.1, !y.2)], ?_, by simp⟩
      rw [mem_avoidingIdempotentLanguage_iff, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
        map_mul, map_mul, FreeMonoid.ofList_singleton, FreeMonoid.ofList_singleton]
      exact ⟨isIdempotentElem_conj_of_signed hz₀.1 y,
        avoidsBranch_conj_of_isIdempotentElem hz₀.1 hz₀.2 hy⟩

private lemma lift_some_derives {T : Type*} {g₁ : ContextFreeGrammar T}
    {g₂ : ContextFreeGrammar (Option T)} (ntMap : g₁.NT → g₂.NT)
    (hrules : ∀ r ∈ g₁.rules,
      ⟨ntMap r.input, r.output.map fun s ↦ match s with
        | .terminal c => .terminal (some c) | .nonterminal q => .nonterminal (ntMap q)⟩ ∈ g₂.rules)
    {u : List (Symbol T g₁.NT)} {w : List T}
    (hder : g₁.Derives u (w.map Symbol.terminal)) :
    g₂.Derives (u.map fun s ↦ match s with
      | .terminal c => .terminal (some c) | .nonterminal q => .nonterminal (ntMap q))
      ((w.map some).map Symbol.terminal) := by
  refine Relation.ReflTransGen.head_induction_on hder ?_ ?_
  · simp only [List.map_map, Function.comp_def]; exact .refl _
  · rintro _ _ ⟨r, hr, hrew⟩ - ih; obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
    refine ContextFreeGrammar.Produces.trans_derives ⟨_, hrules r hr, ?_⟩ ih
    simpa [List.map_append] using ContextFreeRule.rewrites_of_exists_parts _ (p.map _) (q.map _)

private lemma derives_edgeDiffCFG_E {X : Type*} [Finite X] {e : List (X × Bool)}
    (he : e ∈ idempotentLanguage X) :
    (edgeDiffCFG X).Derives [.nonterminal .E] ((e.map some).map Symbol.terminal) :=
  lift_some_derives (g₁ := idempotentCFG X) (g₂ := edgeDiffCFG X) (fun _ ↦ .E) (fun r hr ↦ by
    rw [mem_rules_idempotentCFG_iff] at hr; rw [mem_rules_edgeDiffCFG_iff]
    rcases hr with rfl | rfl | ⟨x, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨x, rfl⟩)))))))
    ((derives_idempotentCFG_iff (X := X) (w := e)).mpr he)

private lemma derives_edgeDiffCFG_Z {X : Type*} [Finite X] {a : X × Bool} {z : List (X × Bool)}
    (hz : z ∈ avoidingIdempotentLanguage a) :
    (edgeDiffCFG X).Derives [.nonterminal (.Z (avoidingNT a))]
      ((z.map some).map Symbol.terminal) :=
  lift_some_derives (g₁ := avoidingIdempotentCFG a) (g₂ := edgeDiffCFG X) EdgeDiffNT.Z
    (fun r hr ↦ by
      rw [mem_rules_avoidingIdempotentCFG_iff] at hr; rw [mem_rules_edgeDiffCFG_iff]
      rcases hr with ⟨b, rfl | rfl | ⟨y, hyb, rfl⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, Or.inl rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, Or.inr (Or.inl rfl)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, Or.inr (Or.inr ⟨y, hyb, rfl⟩)⟩)))))
    ((derives_avoidingIdempotentCFG_iff (X := X) (x := a) (a := a) (w := z)).mpr hz)

private lemma next_ne_inv_of_isReduced {X : Type*} {k : ℕ} {zs : Fin (k + 2) → X × Bool}
    (hr : FreeGroup.IsReduced (List.ofFn zs)) :
    zs ⟨1, Nat.succ_lt_succ (Nat.succ_pos k)⟩ ≠ ((zs 0).1, !(zs 0).2) := by
  rw [List.ofFn_succ, List.ofFn_succ] at hr; intro hEq
  have hidx : (⟨1, Nat.succ_lt_succ (Nat.succ_pos k)⟩ : Fin (k + 2)) = Fin.succ 0 := rfl
  rw [hidx] at hEq
  have h1 : (zs 0).1 = (zs (Fin.succ 0)).1 := by simpa only using (congrArg Prod.fst hEq).symm
  have hs := (FreeGroup.isReduced_cons_cons.mp hr).1 h1
  have h2 : (zs (Fin.succ 0)).2 = !(zs 0).2 := by simpa only using congrArg Prod.snd hEq
  rw [h2] at hs; exact Bool.not_ne_self (zs 0).2 hs.symm

private lemma derives_edgeDiffCFG_Q {X : Type*} [Finite X] :
    ∀ (n : ℕ) (y₀ : X × Bool) (ys : Fin n → X × Bool) (fs fs' : Fin n → List (X × Bool)),
      FreeGroup.IsReduced (List.ofFn ys) → (∀ h : 0 < n, ys ⟨0, h⟩ = y₀) →
      (∀ j, fs j ∈ idempotentLanguage X) →
      (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) →
      (edgeDiffCFG X).Derives [.nonterminal (.Q (avoidingNT y₀))]
        ((((List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
          (FreeGroup.invRev ((List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some).map
            Symbol.terminal)
  | 0, y₀, _, _, _, _, _, _, _ => by
    simp only [List.ofFn_zero, List.flatten_nil, FreeGroup.invRev_empty, List.map_nil,
      List.nil_append, List.append_nil]
    exact ContextFreeGrammar.Produces.single ⟨⟨.Q (avoidingNT y₀), [.terminal none]⟩,
      mem_rules_edgeDiffCFG_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y₀, Or.inl rfl⟩)))),
      ContextFreeRule.Rewrites.input_output⟩
  | n + 1, y₀, ys, fs, fs', hry, hy_head, hfs, hfs' => by
    have hy0 : ys 0 = y₀ := hy_head (Nat.succ_pos n); subst hy0
    let yNext : X × Bool := if h : 0 < n then ys ⟨1, Nat.succ_lt_succ h⟩ else ys 0
    have hyNext_ne : yNext ≠ ((ys 0).1, !(ys 0).2) := by
      cases n with
      | zero =>
        simp only [yNext, Nat.lt_irrefl, ↓reduceDIte]
        rintro hEq; exact Bool.not_ne_self (ys 0).2 (congrArg Prod.snd hEq).symm
      | succ n' =>
        simp only [yNext, Nat.succ_pos, ↓reduceDIte]; exact next_ne_inv_of_isReduced hry
    have htail_red : FreeGroup.IsReduced (List.ofFn fun j : Fin n ↦ ys j.succ) := by
      rw [List.ofFn_succ] at hry; exact hry.infix (List.suffix_cons _ _).isInfix
    have hih := derives_edgeDiffCFG_Q n yNext (fun j ↦ ys j.succ) (fun j ↦ fs j.succ)
      (fun j ↦ fs' j.succ) htail_red (fun hn ↦ by simp [yNext, hn])
      (fun j ↦ hfs j.succ) (fun j ↦ hfs' j.succ)
    have hrQ : ⟨.Q (avoidingNT (ys 0)),
        [.terminal (some (ys 0)), .nonterminal .E, .nonterminal (.Q (avoidingNT yNext)),
          .nonterminal (.Z (avoidingNT ((ys 0).1, !(ys 0).2))),
          .terminal (some ((ys 0).1, !(ys 0).2))]⟩ ∈ (edgeDiffCFG X).rules :=
      mem_rules_edgeDiffCFG_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨ys 0, Or.inr ⟨yNext, hyNext_ne, rfl⟩⟩))))
    have hps := derives_out_chain hrQ
      (ps := [[some (ys 0)], (fs 0).map some,
        ((List.ofFn fun j : Fin n ↦ [ys j.succ] ++ fs j.succ).flatten).map some ++ [none] ++
          (FreeGroup.invRev ((List.ofFn fun j : Fin n ↦ [ys j.succ] ++ fs' j.succ).flatten)).map
            some,
        (FreeGroup.invRev (fs' 0)).map some, [some ((ys 0).1, !(ys 0).2)]])
      (.cons rfl (.cons (derives_edgeDiffCFG_E (hfs 0))
        (.cons hih (.cons (derives_edgeDiffCFG_Z
          (invRev_mem_avoidingIdempotentLanguage_iff.mpr (hfs' 0))) (.cons rfl .nil)))))
    have heq := q_word_eq (ys 0) (fs 0) (FreeGroup.invRev (fs' 0))
      (fun j : Fin n ↦ ys j.succ) (fun j : Fin n ↦ fs j.succ) (fun j : Fin n ↦ fs' j.succ)
    rw [FreeGroup.invRev_invRev] at heq
    have hcons_y : Fin.cons (ys 0) (fun j : Fin n ↦ ys j.succ) = ys := Fin.cons_self_tail ys
    have hcons_f : Fin.cons (fs 0) (fun j : Fin n ↦ fs j.succ) = fs := Fin.cons_self_tail fs
    have hcons_f' : Fin.cons (fs' 0) (fun j : Fin n ↦ fs' j.succ) = fs' := Fin.cons_self_tail fs'
    rw [hcons_y, hcons_f, hcons_f'] at heq; rwa [heq] at hps

private lemma derives_edgeDiffCFG_P {X : Type*} [Finite X] :
    ∀ (m n : ℕ) (x₀ : X × Bool) (xs : Fin m → X × Bool) (x : X × Bool) (ys : Fin n → X × Bool)
      (es es' : Fin m → List (X × Bool)) (p₀ p₁ p₂ qx : List (X × Bool))
      (fs fs' : Fin n → List (X × Bool)),
      (if h : 0 < m then xs ⟨0, h⟩ else x) = x₀ →
      FreeGroup.IsReduced (List.ofFn xs) → FreeGroup.IsReduced (List.ofFn ys) →
      (∀ h : 0 < m, xs ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ (x.1, !x.2)) →
      (∀ h : 0 < n, ys ⟨0, h⟩ ≠ x) →
      (∀ i, es i ∈ idempotentLanguage X) → p₀ ∈ idempotentLanguage X →
      p₁ ∈ idempotentLanguage X → p₂ ∈ idempotentLanguage X →
      (∀ j, fs j ∈ idempotentLanguage X) →
      (∀ i, es' i ∈ avoidingIdempotentLanguage (xs i)) →
      (∀ j, fs' j ∈ avoidingIdempotentLanguage ((ys j).1, !(ys j).2)) →
      qx ∈ avoidingIdempotentLanguage x →
      (edgeDiffCFG X).Derives [.nonterminal (.P (avoidingNT x₀))]
        ((((List.ofFn fun i ↦ es i ++ [xs i]).flatten ++
          (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
          (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
        (FreeGroup.invRev ((List.ofFn fun i ↦ es' i ++ [xs i]).flatten ++
          qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some).map Symbol.terminal)
  | 0, n, x₀, _, x, ys, _, _, p₀, p₁, p₂, qx, fs, fs', hx₀, _, hry, _, hfirst,
      _, hp₀, hp₁, hp₂, hfs, _, hfs', hqx => by
    simp only [Nat.lt_irrefl, ↓reduceDIte] at hx₀; subst hx₀
    simp only [List.ofFn_zero, List.flatten_nil, List.nil_append]
    let y₀ : X × Bool := if h : 0 < n then ys ⟨0, h⟩ else (x.1, !x.2)
    have hy₀_ne : y₀ ≠ x := by
      by_cases hn : 0 < n
      · simp only [y₀, hn, ↓reduceDIte]; exact hfirst hn
      · simp only [y₀, hn, ↓reduceDIte]
        rintro hEq; exact Bool.not_ne_self x.2 (congrArg Prod.snd hEq)
    have hQ := derives_edgeDiffCFG_Q n y₀ ys fs fs' hry (fun hn ↦ by simp [y₀, hn]) hfs hfs'
    have hrP2 : ⟨.P (avoidingNT x),
        [.nonterminal .E, .terminal (some x), .nonterminal .E, .terminal (some (x.1, !x.2)),
          .nonterminal .E, .nonterminal (.Q (avoidingNT y₀)),
          .nonterminal (.Z (avoidingNT x))]⟩ ∈ (edgeDiffCFG X).rules :=
      mem_rules_edgeDiffCFG_iff.mpr (Or.inr (Or.inr (Or.inl ⟨x, y₀, hy₀_ne, rfl⟩)))
    have hps := derives_out_chain hrP2
      (ps := [p₀.map some, [some x], p₁.map some, [some (x.1, !x.2)], p₂.map some,
        ((List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
          (FreeGroup.invRev ((List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some,
        (FreeGroup.invRev qx).map some])
      (.cons (derives_edgeDiffCFG_E hp₀) (.cons rfl (.cons (derives_edgeDiffCFG_E hp₁)
        (.cons rfl (.cons (derives_edgeDiffCFG_E hp₂) (.cons hQ
          (.cons (derives_edgeDiffCFG_Z (invRev_mem_avoidingIdempotentLanguage_iff.mpr hqx))
            .nil)))))))
    have heq : [p₀.map some, [some x], p₁.map some, [some (x.1, !x.2)], p₂.map some,
        ((List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
          (FreeGroup.invRev ((List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some,
        (FreeGroup.invRev qx).map some].flatten =
        (((p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
          (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
          (FreeGroup.invRev (qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some) := by
      simp only [List.flatten_cons, List.flatten_nil, FreeGroup.invRev_append, List.map_append,
        List.map_cons, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    rwa [heq] at hps
  | m + 1, n, x₀, xs, x, ys, es, es', p₀, p₁, p₂, qx, fs, fs', hx₀, hrx, hry, hlast, hfirst,
      hes, hp₀, hp₁, hp₂, hfs, hes', hfs', hqx => by
    simp only [Nat.succ_pos, ↓reduceDIte] at hx₀; subst hx₀
    let xNext : X × Bool := if h : 0 < m then xs ⟨1, Nat.succ_lt_succ h⟩ else x
    have hxNext_ne : xNext ≠ ((xs 0).1, !(xs 0).2) := by
      cases m with
      | zero =>
        simp only [xNext, Nat.lt_irrefl, ↓reduceDIte]; exact ne_inv_symm (hlast (Nat.succ_pos 0))
      | succ m' => simp only [xNext, Nat.succ_pos, ↓reduceDIte]; exact next_ne_inv_of_isReduced hrx
    have htail_red : FreeGroup.IsReduced (List.ofFn fun i : Fin m ↦ xs i.succ) := by
      rw [List.ofFn_succ] at hrx; exact hrx.infix (List.suffix_cons _ _).isInfix
    have htail_last : ∀ hm : 0 < m,
        (fun i : Fin m ↦ xs i.succ) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≠ (x.1, !x.2) := by
      intro hm; cases m with
      | zero => nomatch hm
      | succ m' => simpa only [Fin.succ_mk, Nat.add_sub_cancel] using hlast (Nat.succ_pos (m' + 1))
    have hxNext_eq : (if h : 0 < m then (fun i : Fin m ↦ xs i.succ) ⟨0, h⟩ else x) = xNext := by
      by_cases hm : 0 < m <;> simp [xNext, hm]
    have hih := derives_edgeDiffCFG_P m n xNext (fun i ↦ xs i.succ) x ys (fun i ↦ es i.succ)
      (fun i ↦ es' i.succ) p₀ p₁ p₂ qx fs fs' hxNext_eq htail_red hry htail_last hfirst
      (fun i ↦ hes i.succ) hp₀ hp₁ hp₂ hfs (fun i ↦ hes' i.succ) hfs' hqx
    have hrP1 : ⟨.P (avoidingNT (xs 0)),
        [.nonterminal .E, .terminal (some (xs 0)), .nonterminal (.P (avoidingNT xNext)),
          .terminal (some ((xs 0).1, !(xs 0).2)),
          .nonterminal (.Z (avoidingNT (xs 0)))]⟩ ∈ (edgeDiffCFG X).rules :=
      mem_rules_edgeDiffCFG_iff.mpr (Or.inr (Or.inl ⟨xs 0, xNext, hxNext_ne, rfl⟩))
    have hps := derives_out_chain hrP1
      (ps := [(es 0).map some, [some (xs 0)],
        (((List.ofFn fun i : Fin m ↦ es i.succ ++ [xs i.succ]).flatten ++
          (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂) ++
          (List.ofFn fun j ↦ [ys j] ++ fs j).flatten).map some ++ [none] ++
        (FreeGroup.invRev ((List.ofFn fun i : Fin m ↦ es' i.succ ++ [xs i.succ]).flatten ++
          qx ++ (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten)).map some),
        [some ((xs 0).1, !(xs 0).2)], (FreeGroup.invRev (es' 0)).map some])
      (.cons (derives_edgeDiffCFG_E (hes 0)) (.cons rfl (.cons hih
        (.cons rfl (.cons (derives_edgeDiffCFG_Z
          (invRev_mem_avoidingIdempotentLanguage_iff.mpr (hes' 0))) .nil)))))
    have heq := p1_word_eq (es 0) (FreeGroup.invRev (es' 0)) (xs 0)
      (fun i : Fin m ↦ es i.succ) (fun i : Fin m ↦ es' i.succ) (fun i : Fin m ↦ xs i.succ)
      (p₀ ++ [x] ++ p₁ ++ [(x.1, !x.2)] ++ p₂)
      (List.ofFn fun j ↦ [ys j] ++ fs j).flatten
      (List.ofFn fun j ↦ [ys j] ++ fs' j).flatten qx
    rw [FreeGroup.invRev_invRev] at heq
    have hc_e : Fin.cons (es 0) (fun i : Fin m ↦ es i.succ) = es := Fin.cons_self_tail es
    have hc_e' : Fin.cons (es' 0) (fun i : Fin m ↦ es' i.succ) = es' := Fin.cons_self_tail es'
    have hc_x : Fin.cons (xs 0) (fun i : Fin m ↦ xs i.succ) = xs := Fin.cons_self_tail xs
    rw [hc_e, hc_e', hc_x] at heq; rwa [heq] at hps

/-- For every finite alphabet `X`, `edgeDiffCFG X` generates `edgeDiffLanguageLeft X`. -/
theorem language_edgeDiffCFG (X : Type*) [Finite X] :
    (edgeDiffCFG X).language = edgeDiffLanguageLeft X := by
  ext W; rw [ContextFreeGrammar.mem_language_iff]
  refine ⟨fun h ↦ derives_edgeDiffCFG_sound h, fun hW ↦ ?_⟩
  have hmem : ∃ m n : ℕ, W ∈ edgeDiffSlice X m n := by
    have hW' := Eq.mp (congrArg (fun L : Language (Option (X × Bool)) ↦ W ∈ L)
      (edgeDiffLanguageLeft_eq_iUnion_edgeDiffSlice X)) hW
    rcases Set.mem_iUnion.mp hW' with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨n, hn⟩; exact ⟨m, n, hn⟩
  rcases hmem with ⟨m, n, hWSlice⟩
  rcases mem_edgeDiffSlice_iff.mp hWSlice with
    ⟨xs, x, ys, es, es', p₀, p₁, p₂, qx, fs, fs', hrx, hry, hlast, hfirst,
      hes, hp₀, hp₁, hp₂, hfs, hes', hfs', hqx, rfl⟩
  let x₀ := if h : 0 < m then xs ⟨0, h⟩ else x
  have hrS : ⟨.S, [.nonterminal (.P (avoidingNT x₀))]⟩ ∈ (edgeDiffCFG X).rules :=
    mem_rules_edgeDiffCFG_iff.mpr (Or.inl ⟨x₀, rfl⟩)
  exact ContextFreeGrammar.Produces.trans_derives ⟨_, hrS, ContextFreeRule.Rewrites.input_output⟩
    (derives_edgeDiffCFG_P m n x₀ xs x ys es es' p₀ p₁ p₂ qx fs fs' rfl hrx hry hlast hfirst
      hes hp₀ hp₁ hp₂ hfs hes' hfs' hqx)

/-- Over any finite alphabet `X`, `edgeDiffLanguageLeft X` ($K_1$) is context-free. -/
theorem isContextFree_edgeDiffLanguageLeft (X : Type*) [Finite X] :
    (edgeDiffLanguageLeft X).IsContextFree := ⟨edgeDiffCFG X, language_edgeDiffCFG X⟩

/-- Over any finite alphabet `X`, `edgeDiffLanguageRight X` ($K_2$) is context-free. -/
theorem isContextFree_edgeDiffLanguageRight (X : Type*) [Finite X] :
    (edgeDiffLanguageRight X).IsContextFree :=
  isContextFree_edgeDiffLanguageRight_of_left (isContextFree_edgeDiffLanguageLeft X)
end EdgeDiffGrammar

/-! ### 4. Main Theorem and Section 1 / Abstract Corollaries -/
section MainTheorems

/-- For every finite alphabet `X`, the inverse-monoid co-word problem of `FreeInverseMonoid X`
with respect to its canonical generators is context-free. -/
theorem isContextFree_coWordProblem (X : Type*) [Finite X] :
    (InverseMonoid.coWordProblem
      (FreeInverseMonoid.of : X → FreeInverseMonoid X)).IsContextFree := by
  rw [coWordProblem_eq_union]
  exact ((isContextFree_edgeDiffLanguageLeft X).add
    (isContextFree_edgeDiffLanguageRight X)).add (FreeGroup.isContextFree_coWordProblem X)

/-- For every finite alphabet `X`, the symmetric word problem of `FreeInverseMonoid X` is
co-context-free. -/
theorem isCoContextFree_symmWordProblem (X : Type*) [Finite X] :
    (InverseMonoid.symmWordProblem
      (FreeInverseMonoid.of : X → FreeInverseMonoid X)).IsCoContextFree :=
  (InverseMonoid.isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem _).mpr
    (isContextFree_coWordProblem X)

/-- For every finite alphabet `X`, the reversal-form monoid word problem of `FreeInverseMonoid X`
with respect to its signed generators `X × Bool` is co-context-free. -/
theorem isCoContextFree_wordProblem (X : Type*) [Finite X] :
    (Monoid.wordProblem
      (InverseMonoid.signedGen (FreeInverseMonoid.of : X → FreeInverseMonoid X))).IsCoContextFree :=
  (InverseMonoid.isCoContextFree_wordProblem_signedGen_iff _).mpr (isContextFree_coWordProblem X)

/-- **Main Theorem**: every finite-rank free inverse monoid `FreeInverseMonoid X` (`[Finite X]`) is
a co-context-free monoid. -/
theorem isCoContextFreeMonoid (X : Type*) [Finite X] :
    Monoid.IsCoContextFreeMonoid (FreeInverseMonoid X) := by
  have hid : FreeInverseMonoid.lift (FreeInverseMonoid.of : X → FreeInverseMonoid X) =
      MonoidHom.id (FreeInverseMonoid X) := FreeInverseMonoid.hom_ext fun _ ↦ rfl
  have hsurj : Function.Surjective
      (FreeInverseMonoid.lift (FreeInverseMonoid.of : X → FreeInverseMonoid X)) := by
    rw [hid]; exact Function.surjective_id
  exact (InverseMonoid.isContextFree_coWordProblem_iff_isCoContextFreeMonoid hsurj).mp
    (isContextFree_coWordProblem X)

/-- For any finite monoid generating set `gen : A → FreeInverseMonoid X` of a finite-rank free
inverse monoid, `Monoid.wordProblem gen` is co-context-free. -/
theorem isCoContextFree_wordProblem_of_surjective {X A : Type*} [Finite X] [Finite A]
    (gen : A → FreeInverseMonoid X) (hgen : Function.Surjective (FreeMonoid.lift gen)) :
    (Monoid.wordProblem gen).IsCoContextFree :=
  (Monoid.isCoContextFree_wordProblem_iff_isCoContextFreeMonoid hgen).mpr
    (isCoContextFreeMonoid X)

/-- For any finite inverse-monoid generating set `gen : Y → FreeInverseMonoid X` of a finite-rank
free inverse monoid, `InverseMonoid.coWordProblem gen` is context-free. -/
theorem isContextFree_coWordProblem_of_surjective {X Y : Type*} [Finite X] [Finite Y]
    (gen : Y → FreeInverseMonoid X) (hgen : Function.Surjective (FreeInverseMonoid.lift gen)) :
    (InverseMonoid.coWordProblem gen).IsContextFree :=
  (InverseMonoid.isContextFree_coWordProblem_iff_isCoContextFreeMonoid hgen).mpr
    (isCoContextFreeMonoid X)

/-- For every `r : ℕ`, the inverse-monoid co-word problem of `FreeInverseMonoid (Fin r)` is
context-free. -/
theorem isContextFree_coWordProblem_fin (r : ℕ) :
    (InverseMonoid.coWordProblem
      (FreeInverseMonoid.of : Fin r → FreeInverseMonoid (Fin r))).IsContextFree :=
  isContextFree_coWordProblem (Fin r)

/-- For every `r : ℕ`, the symmetric word problem of `FreeInverseMonoid (Fin r)` is
co-context-free. -/
theorem isCoContextFree_symmWordProblem_fin (r : ℕ) :
    (InverseMonoid.symmWordProblem
      (FreeInverseMonoid.of : Fin r → FreeInverseMonoid (Fin r))).IsCoContextFree :=
  isCoContextFree_symmWordProblem (Fin r)

/-- For every `r : ℕ`, the monoid word problem of `FreeInverseMonoid (Fin r)` over `Fin r × Bool`
is co-context-free. -/
theorem isCoContextFree_wordProblem_fin (r : ℕ) :
    (Monoid.wordProblem (InverseMonoid.signedGen
      (FreeInverseMonoid.of : Fin r → FreeInverseMonoid (Fin r)))).IsCoContextFree :=
  isCoContextFree_wordProblem (Fin r)

/-- For every `r : ℕ`, `FreeInverseMonoid (Fin r)` is a co-context-free monoid. -/
theorem isCoContextFreeMonoid_fin (r : ℕ) :
    Monoid.IsCoContextFreeMonoid (FreeInverseMonoid (Fin r)) := isCoContextFreeMonoid (Fin r)

/-- Concrete rank-2 witness on `FreeInverseMonoid (Fin 2)` separating all three summands
`edgeDiffLanguageLeft (Fin 2)`, `edgeDiffLanguageRight (Fin 2)`, and
`Group.coWordProblem FreeGroup.of` inside `InverseMonoid.coWordProblem FreeInverseMonoid.of`. -/
theorem rankTwo_coWordProblem_decomposition_witness :
    let W₁ : List (Option (Fin 2 × Bool)) := [some (0, true), some (0, false), none]
    let W₂ : List (Option (Fin 2 × Bool)) := [none, some (0, true), some (0, false)]
    let W₃ : List (Option (Fin 2 × Bool)) := [some (0, true), none, some (1, false)]
    (W₁ ∈ edgeDiffLanguageLeft (Fin 2) ∧ W₁ ∉ edgeDiffLanguageRight (Fin 2) ∧
      W₁ ∉ Group.coWordProblem (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) ∧
    (W₂ ∈ edgeDiffLanguageRight (Fin 2) ∧ W₂ ∉ edgeDiffLanguageLeft (Fin 2) ∧
      W₂ ∉ Group.coWordProblem (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) ∧
    (W₃ ∈ Group.coWordProblem (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) ∧
      W₃ ∉ edgeDiffLanguageLeft (Fin 2) ∧ W₃ ∉ edgeDiffLanguageRight (Fin 2)) := by
  have h10 : FreeGroup.mk ([(0, true), (0, false)] : List (Fin 2 × Bool)) = FreeGroup.mk [] := by
    have hinv0 : FreeGroup.mk ([(0, false)] : List (Fin 2 × Bool)) = (FreeGroup.of 0)⁻¹ :=
      (FreeGroup.inv_mk_singleton (w := ((0 : Fin 2), true))).symm
    rw [show ([(0, true), (0, false)] : List (Fin 2 × Bool)) = [(0, true)] ++ [(0, false)] from rfl,
      ← FreeGroup.mul_mk, hinv0]
    exact (mul_inv_cancel (FreeGroup.of (0 : Fin 2))).trans FreeGroup.one_eq_mk
  have hedge : (1, (0 : Fin 2)) ∈
      munnEdgesWord ([(0, true), (0, false)] : List (Fin 2 × Bool)) := by
    rw [show (1, (0 : Fin 2)) = FreeGroup.letterEdge 1 (0, true) from rfl,
      letterEdge_one_mem_munnEdgesWord_iff]
    exact mem_munnVertsWord_iff_prefix.mpr ⟨[(0, true)], ⟨[(0, false)], rfl⟩, rfl⟩
  have h0_ne_1 : FreeGroup.mk ([(0, true)] : List (Fin 2 × Bool)) ≠
      FreeGroup.mk ([(1, true)] : List (Fin 2 × Bool)) := fun hEq ↦ by
    have hr0 : FreeGroup.IsReduced ([(0, true)] : List (Fin 2 × Bool)) :=
      FreeGroup.IsReduced.singleton
    have hr1 : FreeGroup.IsReduced ([(1, true)] : List (Fin 2 × Bool)) :=
      FreeGroup.IsReduced.singleton
    have hc := hr0.eq_of_mk_eq hr1 hEq; simp at hc
  have hinv_pair : FreeGroup.invRev ([(0, true), (0, false)] : List (Fin 2 × Bool)) =
      [(0, true), (0, false)] := rfl
  have hinv_one : FreeGroup.invRev ([(1, false)] : List (Fin 2 × Bool)) = [(1, true)] := rfl
  have hdisj : ∀ (u₀ v₀ : List (Fin 2 × Bool)) {u v : List (Fin 2 × Bool)},
      u₀.map some ++ [none] ++ v₀.map some = u.map some ++ [none] ++ (FreeGroup.invRev v).map some →
      u = u₀ ∧ v = FreeGroup.invRev v₀ := fun _ _ _ _ hEq ↦ by
    obtain ⟨rfl, hinv⟩ := Language.append_none_append_inj.mp hEq
    exact ⟨rfl, by simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hinv.symm⟩
  refine ⟨⟨⟨[(0, true), (0, false)], [], h10, ⟨(1, 0), hedge, by simp⟩, rfl⟩, ?_, ?_⟩,
    ⟨⟨[], [(0, true), (0, false)], h10.symm, ⟨(1, 0), hedge, by simp⟩, rfl⟩, ?_, ?_⟩,
    ⟨⟨[(0, true)], [(1, true)],
      by rw [FreeGroup.lift_of_apply, FreeGroup.lift_of_apply]; exact h0_ne_1, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨u, v, -, ⟨e, hev, -⟩, hEq⟩
    obtain ⟨-, rfl⟩ := hdisj [(0, true), (0, false)] [] hEq; simp at hev
  · rintro ⟨u, v, hne, hEq⟩; obtain ⟨rfl, rfl⟩ := hdisj [(0, true), (0, false)] [] hEq
    rw [FreeGroup.lift_of_apply, FreeGroup.lift_of_apply, FreeGroup.invRev_empty] at hne
    exact hne h10
  · rintro ⟨u, v, -, ⟨e, heu, -⟩, hEq⟩
    obtain ⟨rfl, -⟩ := hdisj [] [(0, true), (0, false)] hEq; simp at heu
  · rintro ⟨u, v, hne, hEq⟩; obtain ⟨rfl, rfl⟩ := hdisj [] [(0, true), (0, false)] hEq
    rw [FreeGroup.lift_of_apply, FreeGroup.lift_of_apply, hinv_pair] at hne; exact hne h10.symm
  · rintro ⟨u, v, hfg, -, hEq⟩; obtain ⟨rfl, rfl⟩ := hdisj [(0, true)] [(1, false)] hEq
    rw [hinv_one] at hfg; exact h0_ne_1 hfg
  · rintro ⟨u, v, hfg, -, hEq⟩; obtain ⟨rfl, rfl⟩ := hdisj [(0, true)] [(1, false)] hEq
    rw [hinv_one] at hfg; exact h0_ne_1 hfg

end MainTheorems
end Papers.arxiv_2511_00566
