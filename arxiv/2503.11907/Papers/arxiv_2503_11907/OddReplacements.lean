module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2503_11907.CriticalHypergraphs
public import Papers.arxiv_2503_11907.Substructures

/-!
# `k`-Odd Replacements, Class `𝒜`, and Matchings Avoiding Fixed-Degree Vertices

Formalization of `k`-odd replacement, the family `𝒜` (`InClassA`), its structural invariants,
matchings `M(A, x)` avoiding `x ∈ X(A)`, and Dominator's winning strategy on `(A, insert x Xᶜ)`
from `arXiv:2503.11907v1` (`main.tex:881-997`, `\label{thm:cC}`; `main.tex:1031-1039`,
`\label{def:cA}`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».kOddReplace`, `Papers.«arxiv-2503.11907».kOddReplaceBlack`,
  `Papers.«arxiv-2503.11907».isBipartiteWith_kOddReplace`,
  `Papers.«arxiv-2503.11907».kOddReplaceSwapIso`
- `Papers.«arxiv-2503.11907».InClassA`, `Papers.«arxiv-2503.11907».InClassA.isBipartiteWith`,
  `Papers.«arxiv-2503.11907».InClassA.isIndepSet_black`,
  `Papers.«arxiv-2503.11907».InClassA.connected`,
  `Papers.«arxiv-2503.11907».InClassA.x_nonempty`,
  `Papers.«arxiv-2503.11907».InClassA.deg_ge_two_white`,
  `Papers.«arxiv-2503.11907».InClassA.exists_matching_avoiding`,
  `Papers.«arxiv-2503.11907».InClassA.dominatorWins_insert`

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{thm:cC}` (`main.tex:881-997`): matchings avoiding `x ∈ X` and Dominator pairing.
  - `\label{def:cA}` (`main.tex:1031-1039`): `k`-odd replacements and family `𝒜`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

private abbrev KOddV (V : Type*) {k : ℕ} (r : Fin k → ℕ) := V ⊕ Σ i : Fin k, Fin (2 * r i)

/-! ### 1. `k`-Odd Replacement Operator -/

section KOddReplacement

variable {V W : Type*} {k : ℕ}

/-- The `k`-odd replacement of `{u, v}` in `G` by `k` internally vertex-disjoint `u, v`-paths
of odd lengths `2 * r i + 1` (keeping `s(u, v)` as an edge when some `r i = 0`). -/
def kOddReplace (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ) :
    SimpleGraph (V ⊕ Σ i : Fin k, Fin (2 * r i)) where
  Adj a b := match a, b with
    | .inl x, .inl y => G.Adj x y ∧ (s(x, y) ≠ s(u, v) ∨ ∃ i, r i = 0)
    | .inl x, .inr p | .inr p, .inl x => (x = u ∧ p.2.1 = 0) ∨ (x = v ∧ p.2.1 + 1 = 2 * r p.1)
    | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ (p₁.2.1 + 1 = p₂.2.1 ∨ p₂.2.1 + 1 = p₁.2.1)
  symm := ⟨by rintro (x | p₁) (y | p₂) h <;> first
    | exact h | exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩ | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | p) h <;> first | exact G.loopless.irrefl x h.1 | omega⟩

@[simp] theorem kOddReplace_adj_inl_inl (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ) (x y : V) :
    (kOddReplace G u v r).Adj (.inl x) (.inl y) ↔
      G.Adj x y ∧ (s(x, y) ≠ s(u, v) ∨ ∃ i, r i = 0) := by rfl

@[simp] theorem kOddReplace_adj_inl_inr (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ) (x : V)
    (p : Σ i : Fin k, Fin (2 * r i)) : (kOddReplace G u v r).Adj (.inl x) (.inr p) ↔
      (x = u ∧ p.2.1 = 0) ∨ (x = v ∧ p.2.1 + 1 = 2 * r p.1) := by rfl

@[simp] theorem kOddReplace_adj_inr_inl (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ)
    (p : Σ i : Fin k, Fin (2 * r i)) (x : V) : (kOddReplace G u v r).Adj (.inr p) (.inl x) ↔
      (x = u ∧ p.2.1 = 0) ∨ (x = v ∧ p.2.1 + 1 = 2 * r p.1) := by rfl

@[simp] theorem kOddReplace_adj_inr_inr (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ)
    (p₁ p₂ : Σ i : Fin k, Fin (2 * r i)) : (kOddReplace G u v r).Adj (.inr p₁) (.inr p₂) ↔
      p₁.1 = p₂.1 ∧ (p₁.2.1 + 1 = p₂.2.1 ∨ p₂.2.1 + 1 = p₁.2.1) := by rfl

/-- The black bipartition class induced on `kOddReplace G u v r` by a black vertex set `X` of `G`
at the replaced edge `s(u, v)`. -/
def kOddReplaceBlack (X : Set V) (u _v : V) (r : Fin k → ℕ) :
    Set (V ⊕ Σ i : Fin k, Fin (2 * r i)) :=
  {z | match z with | .inl x => x ∈ X | .inr p => (u ∈ X ∧ Odd p.2.1) ∨ (u ∉ X ∧ Even p.2.1)}

lemma kOddReplaceBlack_def (X : Set V) (u v : V) (r : Fin k → ℕ) :
    kOddReplaceBlack X u v r = {z | match z with
      | .inl x => x ∈ X | .inr p => (u ∈ X ∧ Odd p.2.1) ∨ (u ∉ X ∧ Even p.2.1)} := by rfl

@[simp] theorem mem_kOddReplaceBlack_inl (X : Set V) (u v : V) (r : Fin k → ℕ) (x : V) :
    Sum.inl x ∈ kOddReplaceBlack X u v r ↔ x ∈ X := by rfl

@[simp] theorem mem_kOddReplaceBlack_inr (X : Set V) (u v : V) (r : Fin k → ℕ)
    (p : Σ i : Fin k, Fin (2 * r i)) : Sum.inr p ∈ kOddReplaceBlack X u v r ↔
      (u ∈ X ∧ Odd p.2.1) ∨ (u ∉ X ∧ Even p.2.1) := by rfl

private lemma mem_kOddReplaceBlack_inr_iff {X : Set V} {u v : V} {r : Fin k → ℕ}
    {p : Σ i : Fin k, Fin (2 * r i)} :
    Sum.inr p ∈ kOddReplaceBlack X u v r ↔ (u ∈ X ↔ Odd p.2.1) := by
  simp only [mem_kOddReplaceBlack_inr, ← Nat.not_odd_iff_even]; tauto

private lemma bicoloring_adj_iff_not_iff {G : SimpleGraph V} {X : Set V}
    (hBip : G.IsBipartiteWith X Xᶜ) {u v : V} (huv : G.Adj u v) : v ∈ X ↔ u ∉ X := by
  rcases hBip.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> tauto

/-- `k`-odd replacement of an edge `s(u, v)` preserves bipartiteness with bipartition
`(kOddReplaceBlack X u v r, (kOddReplaceBlack X u v r)ᶜ)`. -/
theorem isBipartiteWith_kOddReplace {G : SimpleGraph V} {X : Set V}
    (hBip : G.IsBipartiteWith X Xᶜ) {u v : V} (huv : G.Adj u v) (r : Fin k → ℕ) :
    (kOddReplace G u v r).IsBipartiteWith
      (kOddReplaceBlack X u v r) (kOddReplaceBlack X u v r)ᶜ := by
  refine ⟨Disjoint.symm disjoint_compl_left, fun a b hadj ↦ ?_⟩
  have hvu : v ∈ X ↔ u ∉ X := bicoloring_adj_iff_not_iff hBip huv
  have hInlInr : ∀ {x : V} {p : Σ i : Fin k, Fin (2 * r i)},
      (kOddReplace G u v r).Adj (.inl x) (.inr p) →
      (Sum.inl x ∈ kOddReplaceBlack X u v r ∧ Sum.inr p ∈ (kOddReplaceBlack X u v r)ᶜ) ∨
      (Sum.inl x ∈ (kOddReplaceBlack X u v r)ᶜ ∧ Sum.inr p ∈ kOddReplaceBlack X u v r) := by
    intro x ⟨i, j⟩ hAdj; rw [kOddReplace_adj_inl_inr] at hAdj
    simp only [Set.mem_compl_iff, mem_kOddReplaceBlack_inl, mem_kOddReplaceBlack_inr_iff]
    rcases hAdj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · have : ¬ Odd j.1 := by dsimp only at hj; simp [hj]
      tauto
    · have : Odd j.1 := ⟨r i - 1, by have := j.2; dsimp only at hj; omega⟩
      tauto
  rcases a with x | p₁ <;> rcases b with y | p₂
  · exact hBip.2 ((kOddReplace_adj_inl_inl G u v r x y).mp hadj).1
  · exact hInlInr hadj
  · exact (hInlInr hadj.symm).symm.imp And.symm And.symm
  · rw [kOddReplace_adj_inr_inr] at hadj
    simp only [Set.mem_compl_iff, mem_kOddReplaceBlack_inr_iff]
    let hNot : ∀ P : Prop, ¬ (P ↔ ¬ P) := fun P h ↦ let hn : ¬ P := fun p ↦ h.mp p p; hn (h.mpr hn)
    have hDiff : ¬ (Odd p₁.2.1 ↔ Odd p₂.2.1) := fun h ↦ by
      rcases hadj.2 with hS | hS
      · rw [← hS, Nat.odd_add_one] at h; exact hNot _ h
      · rw [← hS, Nat.odd_add_one] at h; exact hNot _ h.symm
    tauto

/-- Swapping the endpoints `u` and `v` in `kOddReplace G u v r` yields an isomorphic graph by
reversing each path `Fin (2 * r i)`. -/
def kOddReplaceSwapIso (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ) :
    kOddReplace G u v r ≃g kOddReplace G v u r where
  toFun z := match z with | .inl x => .inl x | .inr ⟨i, j⟩ => .inr ⟨i, j.rev⟩
  invFun z := match z with | .inl x => .inl x | .inr ⟨i, j⟩ => .inr ⟨i, j.rev⟩
  left_inv z := by rcases z with x | ⟨i, j⟩ <;> simp
  right_inv z := by rcases z with x | ⟨i, j⟩ <;> simp
  map_rel_iff' {a b} := by
    have hEdge : ∀ x (i : Fin k) (j : Fin (2 * r i)),
        ((x = v ∧ j.rev.1 = 0) ∨ (x = u ∧ j.rev.1 + 1 = 2 * r i)) ↔
          ((x = u ∧ j.1 = 0) ∨ (x = v ∧ j.1 + 1 = 2 * r i)) := fun x i j ↦ by
      rw [Fin.val_rev]; have := j.2
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        first | exact Or.inr ⟨h1, by omega⟩ | exact Or.inl ⟨h1, by omega⟩
    rcases a with x | ⟨i₁, j₁⟩ <;> rcases b with y | ⟨i₂, j₂⟩ <;> dsimp
    · simp [Sym2.eq_swap]
    · simpa [kOddReplace_adj_inl_inr] using hEdge x i₂ j₂
    · simpa [kOddReplace_adj_inr_inl] using hEdge y i₁ j₁
    · simp only [kOddReplace_adj_inr_inr]; refine and_congr_right fun hi ↦ ?_
      subst hi; simp only [Fin.val_rev]; have := j₁.2; have := j₂.2; omega

@[simp] theorem kOddReplaceSwapIso_apply_inl (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ)
    (x : V) : kOddReplaceSwapIso G u v r (.inl x) = .inl x := by rfl

@[simp] theorem kOddReplaceSwapIso_apply_inr (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ)
    (i : Fin k) (j : Fin (2 * r i)) :
    kOddReplaceSwapIso G u v r (.inr ⟨i, j⟩) = .inr ⟨i, j.rev⟩ := by rfl

private lemma even_rev_iff_odd {n : ℕ} (j : Fin (2 * n)) : Even j.rev.1 ↔ Odd j.1 := by
  have := j.2; rw [Fin.val_rev]; rcases Nat.even_or_odd j.1 with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact iff_of_false (Nat.not_even_iff_odd.mpr ⟨n - 1 - t, by omega⟩)
      (Nat.not_odd_iff_even.mpr ⟨t, ht⟩)
  · exact iff_of_true ⟨n - 1 - t, by omega⟩ ⟨t, by omega⟩

theorem image_kOddReplaceSwapIso_kOddReplaceBlack {G : SimpleGraph V} {X : Set V}
    (hBip : G.IsBipartiteWith X Xᶜ) {u v : V} (huv : G.Adj u v) (r : Fin k → ℕ) :
    kOddReplaceSwapIso G u v r '' kOddReplaceBlack X u v r = kOddReplaceBlack X v u r := by
  have hvu : v ∈ X ↔ u ∉ X := bicoloring_adj_iff_not_iff hBip huv
  let e := kOddReplaceSwapIso G u v r
  have hInv : ∀ z, e.symm z ∈ kOddReplaceBlack X u v r ↔ z ∈ kOddReplaceBlack X v u r := by
    rintro (x | ⟨i, j⟩)
    · rw [show e.symm (.inl x) = .inl x from e.injective (by simp [e])]; simp
    · rw [show e.symm (.inr ⟨i, j⟩) = .inr ⟨i, j.rev⟩ from e.injective (by simp [e]),
        mem_kOddReplaceBlack_inr_iff, mem_kOddReplaceBlack_inr_iff]
      have : Odd j.rev.1 ↔ ¬ Odd j.1 := by rw [← Nat.not_even_iff_odd, even_rev_iff_odd]
      tauto
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact (hInv _).mp (by simpa [e] using hw)
  · intro hz; exact ⟨_, (hInv z).mpr hz, e.apply_symm_apply z⟩

private lemma reachable_kOddReplace_inl_inr (G : SimpleGraph V) (u v : V) (r : Fin k → ℕ)
    (i : Fin k) (m : ℕ) (hm : m < 2 * r i) :
    (kOddReplace G u v r).Reachable (.inl u) (.inr ⟨i, ⟨m, hm⟩⟩) := by
  induction m with
  | zero =>
    exact Adj.reachable ((kOddReplace_adj_inl_inr G u v r u ⟨i, ⟨0, hm⟩⟩).mpr (Or.inl ⟨rfl, rfl⟩))
  | succ m ih =>
    exact (ih (by omega)).trans
      (Adj.reachable ((kOddReplace_adj_inr_inr _ _ _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩))

/-- `k`-odd replacement of an edge `s(u, v)` (`k ≥ 2`) preserves connectedness. -/
theorem connected_kOddReplace {G : SimpleGraph V} (hConn : G.Connected) {u v : V} (huv : G.Adj u v)
    {r : Fin k → ℕ} (hk : 2 ≤ k) : (kOddReplace G u v r).Connected := by
  have huvReach : (kOddReplace G u v r).Reachable (.inl u) (.inl v) := by
    let i₀ : Fin k := ⟨0, by omega⟩; by_cases hr₀ : r i₀ = 0
    · exact Adj.reachable ((kOddReplace_adj_inl_inl G u v r u v).mpr ⟨huv, Or.inr ⟨i₀, hr₀⟩⟩)
    · refine (reachable_kOddReplace_inl_inr G u v r i₀ (2 * r i₀ - 1) (by omega)).trans
        (Adj.reachable ?_)
      rw [kOddReplace_adj_inr_inl]; exact Or.inr ⟨rfl, by dsimp; omega⟩
  have hWalkInl : ∀ {a b : V}, G.Reachable a b →
      (kOddReplace G u v r).Reachable (.inl a) (.inl b) := by
    intro a b ⟨p⟩; induction p with
    | nil => exact Reachable.refl _
    | @cons x y _ hxy _ ih =>
      refine Reachable.trans ?_ ih
      by_cases hEq : s(x, y) = s(u, v)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huvReach
        · exact huvReach.symm
      · exact Adj.reachable ((kOddReplace_adj_inl_inl G u v r x y).mpr ⟨hxy, Or.inl hEq⟩)
  have hFromU : ∀ z : KOddV V r, (kOddReplace G u v r).Reachable (.inl u) z := by
    rintro (x | ⟨i, j⟩)
    · exact hWalkInl (hConn u x)
    · exact reachable_kOddReplace_inl_inr G u v r i j.1 j.2
  exact @SimpleGraph.Connected.mk _ (kOddReplace G u v r)
    (fun a b ↦ (hFromU a).symm.trans (hFromU b)) ⟨.inl u⟩

end KOddReplacement

/-! ### 2. Inductive Family `𝒜` and Its Structural Invariants -/

section ClassA

universe u

/-- The class `𝒜` (Definition 6.1): the smallest family of pairs `(A, X)` containing `𝒮` and
closed under graph isomorphisms and `k`-odd replacements of edges (`k ≥ 2`, with at most one path
of length `1`). -/
inductive InClassA : ∀ {W : Type u}, SimpleGraph W → Set W → Prop
  | of_inClassS {W : Type u} {F : SimpleGraph W} {X : Set W} : InClassS F X → InClassA F X
  | iso {W W' : Type u} {A : SimpleGraph W} {A' : SimpleGraph W'} {X : Set W} :
      InClassA A X → (e : A ≃g A') → InClassA A' (e '' X)
  | kOddReplace {W : Type u} {A : SimpleGraph W} {X : Set W} {u v : W} {k : ℕ} {r : Fin k → ℕ} :
      InClassA A X → A.Adj u v → 2 ≤ k → (∀ i j, r i = 0 → r j = 0 → i = j) →
      InClassA (kOddReplace A u v r) (kOddReplaceBlack X u v r)

private lemma isBipartiteWith_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {X : Set V} (hBip : G.IsBipartiteWith X Xᶜ) (e : G ≃g G') :
    G'.IsBipartiteWith (e '' X) (e '' X)ᶜ := by
  refine ⟨Disjoint.symm disjoint_compl_left, fun a b hab ↦ ?_⟩
  have hMem : ∀ z : W, z ∈ e '' X ↔ e.symm z ∈ X := fun z ↦
    ⟨fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy, fun h ↦ ⟨e.symm z, h, by simp⟩⟩
  rcases hBip.2 (e.symm.map_rel_iff.mpr hab) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨(hMem a).mpr ha, fun hb' ↦ hb ((hMem b).mp hb')⟩
  · exact Or.inr ⟨fun ha' ↦ ha ((hMem a).mp ha'), (hMem b).mpr hb⟩

/-- Every `(A, X) ∈ 𝒜` is bipartite with bipartition `(X, Xᶜ)`. -/
theorem InClassA.isBipartiteWith {W : Type u} {A : SimpleGraph W} {X : Set W}
    (h : InClassA A X) : A.IsBipartiteWith X Xᶜ := by
  induction h with
  | of_inClassS hS => exact hS.nonempty_and_bipartite_and_deg_two.2.1
  | iso _ e ih => exact isBipartiteWith_iso ih e
  | kOddReplace _ huv _ _ ih => exact isBipartiteWith_kOddReplace ih huv _

/-- Every `(A, X) ∈ 𝒜` has `X` as an independent set. -/
theorem InClassA.isIndepSet_black {W : Type u} {A : SimpleGraph W} {X : Set W}
    (h : InClassA A X) : A.IsIndepSet X := by
  rw [SimpleGraph.isIndepSet_iff]; intro x hx y hy _ hadj
  rcases h.isBipartiteWith.2 hadj with ⟨_, hny⟩ | ⟨hnx, _⟩ <;> first | exact hny hy | exact hnx hx

/-- Every `(A, X) ∈ 𝒜` is connected. -/
theorem InClassA.connected {W : Type u} {A : SimpleGraph W} {X : Set W}
    (h : InClassA A X) : A.Connected := by
  induction h with
  | of_inClassS hS => exact hS.isTree.connected
  | iso _ e ih => exact e.connected_iff.mp ih
  | kOddReplace _ huv hk _ ih => exact connected_kOddReplace ih huv hk

/-- Every `(A, X) ∈ 𝒜` has nonempty black vertex set `X`. -/
theorem InClassA.x_nonempty {W : Type u} {A : SimpleGraph W} {X : Set W}
    (h : InClassA A X) : X.Nonempty := by
  induction h with
  | of_inClassS hS => exact hS.nonempty_and_bipartite_and_deg_two.1
  | iso _ e ih => exact ih.image e
  | kOddReplace _ _ _ _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨.inl x, hx⟩

private lemma sum_inr_val_eq {V : Type*} {k : ℕ} {r : Fin k → ℕ}
    {i₁ i₂ : Fin k} {j₁ : Fin (2 * r i₁)} {j₂ : Fin (2 * r i₂)}
    (h : (Sum.inr ⟨i₁, j₁⟩ : KOddV V r) = .inr ⟨i₂, j₂⟩) : i₁ = i₂ ∧ j₁.1 = j₂.1 := by
  have hPair := Sum.inr.inj h; have hi : i₁ = i₂ := congrArg Sigma.fst hPair
  refine ⟨hi, ?_⟩; subst hi; exact congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hPair).2)

private lemma two_le_ncard_neighborSet_kOddReplace_inr {V : Type*} {G : SimpleGraph V} {u v : V}
    {k : ℕ} {r : Fin k → ℕ} (i : Fin k) (j : Fin (2 * r i)) :
    2 ≤ ((kOddReplace G u v r).neighborSet (.inr ⟨i, j⟩)).ncard := by
  have hjLt := j.2; have hrPos : 2 ≤ 2 * r i := by omega
  have hFin : ((kOddReplace G u v r).neighborSet (.inr ⟨i, j⟩)).Finite := by
    refine ((Set.toFinite ({.inl u, .inl v} : Set (KOddV V r))).union
      (Set.finite_range fun j' : Fin (2 * r i) ↦ Sum.inr ⟨i, j'⟩)).subset fun z hz ↦ ?_
    rcases z with x | ⟨i', j'⟩
    · rw [SimpleGraph.mem_neighborSet, kOddReplace_adj_inr_inl] at hz
      rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · rw [SimpleGraph.mem_neighborSet, kOddReplace_adj_inr_inr] at hz
      have hi : i = i' := hz.1; subst hi; exact Or.inr ⟨j', rfl⟩
  let p₁ : KOddV V r := if h0 : j.1 = 0 then .inl u else .inr ⟨i, ⟨j.1 - 1, by omega⟩⟩
  let p₂ : KOddV V r := if hL : j.1 + 1 = 2 * r i then .inl v else .inr ⟨i, ⟨j.1 + 1, by omega⟩⟩
  have hNe : p₁ ≠ p₂ := by dsimp only [p₁, p₂]; split_ifs with h0 hL hL <;> first | omega | simp
  refine (Set.ncard_pair hNe).symm.trans_le (Set.ncard_le_ncard (Set.pair_subset ?_ ?_) hFin)
  · dsimp only [p₁]; split_ifs with h0
    · rw [SimpleGraph.mem_neighborSet, kOddReplace_adj_inr_inl]; exact Or.inl ⟨rfl, h0⟩
    · rw [SimpleGraph.mem_neighborSet, kOddReplace_adj_inr_inr]
      exact ⟨rfl, Or.inr (by dsimp only; omega)⟩
  · dsimp only [p₂]; split_ifs with hL
    · rw [SimpleGraph.mem_neighborSet, kOddReplace_adj_inr_inl]; exact Or.inr ⟨rfl, hL⟩
    · rw [SimpleGraph.mem_neighborSet, kOddReplace_adj_inr_inr]; exact ⟨rfl, Or.inl rfl⟩

private lemma two_le_ncard_neighborSet_kOddReplace_inl {V : Type*} {G : SimpleGraph V}
    {u v : V} {k : ℕ} {r : Fin k → ℕ} (hk : 2 ≤ k) {a : V}
    (ha : 2 ≤ (G.neighborSet a).ncard) :
    2 ≤ ((kOddReplace G u v r).neighborSet (.inl a)).ncard := by
  classical
  have hFinG : (G.neighborSet a).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hFinRep : ((kOddReplace G u v r).neighborSet (.inl a)).Finite := by
    refine ((hFinG.image Sum.inl).union (Set.finite_range Sum.inr)).subset fun z hz ↦ ?_
    rcases z with b | p
    · exact Or.inl ⟨b, hz.1, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  by_cases hSub : (∃ i, r i = 0) ∨ (a ≠ u ∧ a ≠ v)
  · refine ha.trans ((Set.ncard_image_of_injective _ Sum.inl_injective).symm.trans_le
      (Set.ncard_le_ncard (fun _ ⟨b, hb, hEq⟩ ↦ hEq ▸
        (kOddReplace_adj_inl_inl G u v r a b).mpr ⟨hb, hSub.symm.imp (fun hNot hEq' ↦ ?_) id⟩)
        hFinRep))
    have haMem : a ∈ s(u, v) := hEq' ▸ Sym2.mem_mk_left a b
    rw [Sym2.mem_iff] at haMem; exact haMem.elim hNot.1 hNot.2
  · push Not at hSub; obtain ⟨hr, hUV⟩ := hSub
    let f : Fin k → KOddV V r := fun i ↦
      if a = u then .inr ⟨i, ⟨0, by have := hr i; omega⟩⟩
      else .inr ⟨i, ⟨2 * r i - 1, by have := hr i; omega⟩⟩
    have hfInj : Function.Injective f := fun i₁ i₂ hEq ↦ by
      dsimp only [f] at hEq; split_ifs at hEq <;> exact congrArg Sigma.fst (Sum.inr.inj hEq)
    calc 2 ≤ k := hk
      _ = (Set.univ : Set (Fin k)).ncard := by simp
      _ = (f '' Set.univ).ncard := (Set.ncard_image_of_injective _ hfInj).symm
      _ ≤ ((kOddReplace G u v r).neighborSet (.inl a)).ncard := by
        refine Set.ncard_le_ncard (fun _ ⟨i, _, hEq⟩ ↦ ?_) hFinRep
        subst hEq; dsimp only [f]; split_ifs with hau
        · exact (kOddReplace_adj_inl_inr G u v r a _).mpr (Or.inl ⟨hau, rfl⟩)
        · exact (kOddReplace_adj_inl_inr G u v r a _).mpr
            (Or.inr ⟨hUV hau, by have := hr i; dsimp only; omega⟩)

/-- Every white vertex `w ∉ X` in `(A, X) ∈ 𝒜` has degree at least `2`. -/
theorem InClassA.deg_ge_two_white {W : Type u} {A : SimpleGraph W} {X : Set W}
    (h : InClassA A X) : ∀ w ∈ Xᶜ, 2 ≤ (A.neighborSet w).ncard := by
  induction h with
  | of_inClassS hS => intro w hw; exact (hS.nonempty_and_bipartite_and_deg_two.2.2 w hw).ge
  | @iso W W' A A' X _ e ih =>
    intro w hw; have hw' : e.symm w ∈ Xᶜ := fun hmem ↦ hw ⟨e.symm w, hmem, by simp⟩
    have hImg : A'.neighborSet w = e '' A.neighborSet (e.symm w) := by
      ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      exact ⟨fun hz ↦ ⟨e.symm z, (e.symm.map_rel_iff.mpr hz.symm).symm, by simp⟩,
        fun ⟨y, hy, hyz⟩ ↦ by simpa [hyz] using e.map_rel_iff.mpr hy⟩
    rw [hImg, Set.ncard_image_of_injective _ e.injective]; exact ih (e.symm w) hw'
  | kOddReplace _ _ hk _ ih =>
    intro w hw; rcases w with a | ⟨i, j⟩
    · exact two_le_ncard_neighborSet_kOddReplace_inl hk (ih a hw)
    · exact two_le_ncard_neighborSet_kOddReplace_inr i j

end ClassA

/-! ### 3. Matchings Avoiding `x ∈ X` and Dominator Win on `(A, insert x Xᶜ)` -/

section Matchings

universe u

private lemma isMatchingSet_union {V : Type*} {G : SimpleGraph V} {M₁ M₂ : Set (Sym2 V)}
    (h₁ : G.IsMatchingSet M₁) (h₂ : G.IsMatchingSet M₂)
    (hDisj : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, Disjoint (e₁ : Set V) (e₂ : Set V)) :
    G.IsMatchingSet (M₁ ∪ M₂) := by
  refine ⟨Set.union_subset h₁.1 h₂.1, ?_⟩
  rintro e₁ (he₁ | he₁) e₂ (he₂ | he₂) hne
  · exact h₁.2 he₁ he₂ hne
  · exact hDisj e₁ he₁ e₂ he₂
  · exact (hDisj e₂ he₂ e₁ he₁).symm
  · exact h₂.2 he₁ he₂ hne

private lemma isMatchingSet_map_inl {W : Type*} {A : SimpleGraph W} {u v : W} {k : ℕ}
    {r : Fin k → ℕ} {M : Set (Sym2 W)} (hM : A.IsMatchingSet M)
    (hKeep : ∀ e ∈ M, e ≠ s(u, v) ∨ ∃ i, r i = 0) :
    (kOddReplace A u v r).IsMatchingSet (Sym2.map Sum.inl '' M) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b =>
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, kOddReplace_adj_inl_inl]
    exact ⟨A.mem_edgeSet.mp (hM.1 he), hKeep s(a, b) he⟩
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨a, ha₁, rfl⟩ := Sym2.mem_map.mp hz₁; obtain ⟨b, hb₂, hEq⟩ := Sym2.mem_map.mp hz₂
    obtain rfl := Sum.inl.inj hEq
    exact hne (congrArg (Sym2.map Sum.inl) <| Classical.byContradiction fun hneE ↦
      Set.disjoint_left.mp (hM.2 he₁ he₂ hneE) ha₁ hb₂)

private lemma disjoint_map_inl {V : Type*} {k : ℕ} {r : Fin k → ℕ}
    {m : Sym2 V} {e : Sym2 (KOddV V r)} (h : ∀ a ∈ m, Sum.inl a ∉ e) :
    Disjoint (Sym2.map (Sum.inl : V → KOddV V r) m : Set (KOddV V r))
      (e : Set (KOddV V r)) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz₁; exact h a ha hz₂

private lemma disjoint_edge_pathSegPairs {V : Type*} {k : ℕ} {r : Fin k → ℕ}
    {i₀ : Fin k} {w : V} {jx : Fin (2 * r i₀)} {lo hi : ℕ} (hOut : jx.1 < lo ∨ hi ≤ jx.1)
    {e : Sym2 (KOddV V r)}
    (he : ∀ z ∈ e, ∃ j : Fin (2 * r i₀), lo ≤ j.1 ∧ j.1 < hi ∧ z = (Sum.inr ⟨i₀, j⟩ : KOddV V r)) :
    Disjoint (s(Sum.inl w, (Sum.inr ⟨i₀, jx⟩ : KOddV V r)) : Set (KOddV V r))
      (e : Set (KOddV V r)) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂; obtain ⟨j, hj₁, hj₂, rfl⟩ := he z hz₂
  simp only [SetLike.mem_coe, Sym2.mem_iff] at hz₁
  rcases hz₁ with h | h
  · cases h
  · have := (sum_inr_val_eq h).2; omega

private lemma isMatchingSet_eU {W : Type*} {A : SimpleGraph W} {u v : W} {k : ℕ}
    {r : Fin k → ℕ} (i₀ : Fin k) (h : 0 < 2 * r i₀) :
    (kOddReplace A u v r).IsMatchingSet
      {(s(Sum.inl u, (Sum.inr ⟨i₀, ⟨0, h⟩⟩ : KOddV W r)) : Sym2 (KOddV W r))} := by
  rw [isMatchingSet_singleton_iff, SimpleGraph.mem_edgeSet, kOddReplace_adj_inl_inr]
  exact Or.inl ⟨rfl, rfl⟩

private lemma exists_matching_avoiding_subdivideGraph {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (x₀ : W) :
    ∃ M : Set (Sym2 (W ⊕ T.edgeSet)),
      (subdivideGraph T).IsMatchingSet M ∧ (∀ e ∈ M, Sum.inl x₀ ∉ e) ∧
      ∀ z : W ⊕ T.edgeSet, z ≠ Sum.inl x₀ → ∃ e ∈ M, z ∈ e := by
  let pairOf : ∀ y : W, y ≠ x₀ → Sym2 (W ⊕ T.edgeSet) := fun y hy ↦
    s(Sum.inl y, Sum.inr ⟨s(y, hT.treeParent x₀ y),
      T.mem_edgeSet.mpr (hT.adj_treeParent hy).symm⟩)
  let M : Set (Sym2 (W ⊕ T.edgeSet)) := {e | ∃ (y : W) (hy : y ≠ x₀), e = pairOf y hy}
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; rw [SimpleGraph.mem_edgeSet, subdivideGraph_adj_inl_inr]
    exact Sym2.mem_mk_left y (hT.treeParent x₀ y)
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    simp only [pairOf, SetLike.mem_coe, Sym2.mem_iff] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · obtain rfl := Sum.inl.inj h; exact hne rfl
    · cases h
    · cases h
    · have hSym : s(y₁, hT.treeParent x₀ y₁) = s(y₂, hT.treeParent x₀ y₂) :=
        congrArg Subtype.val (Sum.inr.inj h)
      rw [Sym2.eq_iff] at hSym; rcases hSym with ⟨rfl, _⟩ | ⟨hy₁₂, hy₂₁⟩
      · exact hne rfl
      · have := (hy₂₁ ▸ hT.isChild_treeParent hy₁).vertexLength_eq
        have := (hy₁₂ ▸ hT.isChild_treeParent hy₂).vertexLength_eq; omega
  · rintro _ ⟨y, hy, rfl⟩ hMem; simp only [pairOf, Sym2.mem_iff] at hMem
    rcases hMem with hEq | hEq <;> first | exact hy (Sum.inl.inj hEq).symm | cases hEq
  · intro z hz; rcases z with y | ⟨s, hs⟩
    · exact ⟨pairOf y (fun h ↦ hz (congrArg Sum.inl h)),
        ⟨y, fun h ↦ hz (congrArg Sum.inl h), rfl⟩, Sym2.mem_mk_left _ _⟩
    · have hSide : ∀ {p q : W}, hT.IsChild x₀ p q → s(p, q) = s →
          ∃ e ∈ M, Sum.inr ⟨s, hs⟩ ∈ e := fun {p q} hc hEq ↦ by
        have hq := hc.ne_root
        have hEd : (⟨s(q, hT.treeParent x₀ q),
            T.mem_edgeSet.mpr (hT.adj_treeParent hq).symm⟩ : T.edgeSet) = ⟨s, hs⟩ :=
          Subtype.ext (by change s(q, _) = s; rw [hT.isAncestor_treeParent_of_isChild hc,
            Sym2.eq_swap, hEq])
        refine ⟨pairOf q hq, ⟨q, hq, rfl⟩, ?_⟩; simp [pairOf, hEd]
      induction s using Sym2.ind with | _ a b =>
      rcases hT.adj_iff_isChild_or_isChild.mp (T.mem_edgeSet.mp hs) with hc | hc <;>
        first | exact hSide hc rfl | exact hSide hc Sym2.eq_swap

private lemma exists_matching_avoiding_of_iso {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {x : V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) (hAvoid : ∀ m ∈ M, x ∉ m) (hCov : ∀ w, w ≠ x → ∃ m ∈ M, w ∈ m) :
    G'.IsMatchingSet (Sym2.map e '' M) ∧ (∀ m ∈ Sym2.map e '' M, e x ∉ m) ∧
      ∀ w', w' ≠ e x → ∃ m ∈ Sym2.map e '' M, w' ∈ m := by
  refine ⟨(e.isMatchingSet_image_iff M).mpr hM, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩ hex
    obtain ⟨y, hym, hyx⟩ := Sym2.mem_map.mp hex; exact hAvoid m hm (e.injective hyx ▸ hym)
  · intro w' hw'; have hne : e.symm w' ≠ x := fun hEq ↦ hw' (by simpa using congrArg e hEq)
    obtain ⟨m, hm, hmem⟩ := hCov (e.symm w') hne
    exact ⟨Sym2.map e m, ⟨m, hm, rfl⟩, Sym2.mem_map.mpr ⟨e.symm w', hmem, by simp⟩⟩

private def pathSegPairs (V : Type*) {k : ℕ} (r : Fin k → ℕ) (i : Fin k) (lo hi : ℕ) :
    Set (Sym2 (KOddV V r)) :=
  {e | ∃ (t : ℕ) (hlo : lo ≤ t) (hhi : t + 1 < hi) (hLt : t + 1 < 2 * r i),
    t % 2 = lo % 2 ∧ e = s(.inr ⟨i, ⟨t, by omega⟩⟩, .inr ⟨i, ⟨t + 1, hLt⟩⟩)}

private lemma pathSegPairs_spec {V : Type*} (G : SimpleGraph V) (u v : V) {k : ℕ}
    (r : Fin k → ℕ) (i : Fin k) (lo hi : ℕ) (hHi : hi ≤ 2 * r i) (hPar : lo % 2 = hi % 2) :
    (kOddReplace G u v r).IsMatchingSet (pathSegPairs V r i lo hi) ∧
      (∀ e ∈ pathSegPairs V r i lo hi, ∀ z ∈ e,
        ∃ j : Fin (2 * r i), lo ≤ j.1 ∧ j.1 < hi ∧ z = (Sum.inr ⟨i, j⟩ : KOddV V r)) ∧
      ∀ j : Fin (2 * r i), lo ≤ j.1 → j.1 < hi →
        ∃ e ∈ pathSegPairs V r i lo hi, (Sum.inr ⟨i, j⟩ : KOddV V r) ∈ e := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨t, _, _, hLt, _, rfl⟩
    rw [SimpleGraph.mem_edgeSet, kOddReplace_adj_inr_inr]; exact ⟨rfl, Or.inl rfl⟩
  · rintro _ ⟨t₁, _, _, _, hp₁, rfl⟩ _ ⟨t₂, _, _, _, hp₂, rfl⟩ hne
    rw [Set.disjoint_left]; intro z hz₁ hz₂; simp only [SetLike.mem_coe, Sym2.mem_iff] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
      obtain ⟨_, hj⟩ := sum_inr_val_eq h <;> dsimp only at hj <;>
      · have htEq : t₁ = t₂ := by omega
        subst htEq; exact hne rfl
  · rintro _ ⟨t, hlo, hhi, hLt, _, rfl⟩ z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
    · exact ⟨⟨t, by omega⟩, hlo, by dsimp only; omega, rfl⟩
    · exact ⟨⟨t + 1, hLt⟩, by dsimp only; omega, hhi, rfl⟩
  · intro j hjLo hjHi; by_cases hp : j.1 % 2 = lo % 2
    · exact ⟨s(.inr ⟨i, ⟨j.1, by omega⟩⟩, .inr ⟨i, ⟨j.1 + 1, by omega⟩⟩),
        ⟨j.1, hjLo, by omega, by omega, hp, rfl⟩, Sym2.mem_mk_left _ _⟩
    · refine ⟨s(.inr ⟨i, ⟨j.1 - 1, by omega⟩⟩, .inr ⟨i, ⟨j.1 - 1 + 1, by omega⟩⟩),
        ⟨j.1 - 1, by omega, by omega, by omega, by omega, rfl⟩, ?_⟩
      have hjEq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * r i)) = j := Fin.ext (by dsimp only; omega)
      rw [← hjEq]; exact Sym2.mem_mk_right _ _

private def restInternalPairs (V : Type*) {k : ℕ} (r : Fin k → ℕ) (S : Set (Fin k)) :
    Set (Sym2 (KOddV V r)) :=
  ⋃ i ∈ S, pathSegPairs V r i 0 (2 * r i)

private lemma restInternalPairs_spec {V : Type*} (G : SimpleGraph V) (u v : V) {k : ℕ}
    (r : Fin k → ℕ) (S : Set (Fin k)) :
    (kOddReplace G u v r).IsMatchingSet (restInternalPairs V r S) ∧
      (∀ e ∈ restInternalPairs V r S, ∀ z ∈ e,
        ∃ i ∈ S, ∃ j : Fin (2 * r i), z = (Sum.inr ⟨i, j⟩ : KOddV V r)) ∧
      ∀ i ∈ S, ∀ j : Fin (2 * r i),
        ∃ e ∈ restInternalPairs V r S, (Sum.inr ⟨i, j⟩ : KOddV V r) ∈ e := by
  have hP := fun i ↦ pathSegPairs_spec G u v r i 0 (2 * r i) le_rfl (by omega)
  refine ⟨⟨Set.iUnion₂_subset fun i _ ↦ (hP i).1.1, ?_⟩, ?_, ?_⟩
  · simp only [Set.Pairwise, restInternalPairs, Set.mem_iUnion, exists_prop]
    rintro e₁ ⟨i₁, _, he₁⟩ e₂ ⟨i₂, _, he₂⟩ hne; by_cases hi : i₁ = i₂
    · subst hi; exact (hP i₁).1.2 he₁ he₂ hne
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      obtain ⟨_, _, _, rfl⟩ := (hP i₁).2.1 e₁ he₁ z hz₁
      obtain ⟨_, _, _, hEq⟩ := (hP i₂).2.1 e₂ he₂ _ hz₂; exact hi (sum_inr_val_eq hEq).1
  · intro e he z hz; simp only [restInternalPairs, Set.mem_iUnion, exists_prop] at he
    obtain ⟨i, hi, hei⟩ := he; obtain ⟨j, _, _, rfl⟩ := (hP i).2.1 e hei z hz; exact ⟨i, hi, j, rfl⟩
  · intro i hi j; obtain ⟨e, he, hm⟩ := (hP i).2.2 j (Nat.zero_le _) j.2
    exact ⟨e, Set.mem_iUnion₂.mpr ⟨i, hi, he⟩, hm⟩

private lemma kOddReplace_matching_combine {W : Type*} {A : SimpleGraph W} {u v : W}
    {k : ℕ} {r : Fin k → ℕ} {i₀ : Fin k} {M₀ : Set (Sym2 W)} (hM₀ : A.IsMatchingSet M₀)
    (hKeep : ∀ e ∈ M₀, e ≠ s(u, v) ∨ ∃ i, r i = 0) {P : Set (Sym2 (KOddV W r))}
    (hP : (kOddReplace A u v r).IsMatchingSet P)
    (hPSub : ∀ e ∈ P, ∀ z ∈ e,
      (∃ x : W, z = .inl x) ∨ ∃ j : Fin (2 * r i₀), z = (Sum.inr ⟨i₀, j⟩ : KOddV W r))
    (hDisjInlP : ∀ m ∈ M₀, ∀ e ∈ P, ∀ a ∈ m, Sum.inl a ∉ e)
    (x' : KOddV W r) (hxInl : ∀ m ∈ M₀, ∀ a ∈ m, Sum.inl a ≠ x') (hxP : ∀ e ∈ P, x' ∉ e)
    (hxRest : ∀ i ∈ ({i₀}ᶜ : Set (Fin k)), ∀ j : Fin (2 * r i), (Sum.inr ⟨i, j⟩ : KOddV W r) ≠ x') :
    (kOddReplace A u v r).IsMatchingSet
      (Sym2.map Sum.inl '' M₀ ∪ (P ∪ restInternalPairs W r ({i₀}ᶜ))) ∧
      ∀ e ∈ Sym2.map Sum.inl '' M₀ ∪ (P ∪ restInternalPairs W r ({i₀}ᶜ)), x' ∉ e := by
  have hM_inl := isMatchingSet_map_inl (u := u) (v := v) (r := r) hM₀ hKeep
  have hRest := restInternalPairs_spec A u v r ({i₀}ᶜ)
  refine ⟨isMatchingSet_union hM_inl (isMatchingSet_union hP hRest.1 fun e₁ he₁ e₂ he₂ ↦ ?_) ?_, ?_⟩
  · rw [Set.disjoint_left]; intro z hz₁ hz₂; obtain ⟨i, hi, _, rfl⟩ := hRest.2.1 e₂ he₂ z hz₂
    rcases hPSub e₁ he₁ _ hz₁ with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact hi (sum_inr_val_eq h).1
  · rintro _ ⟨m, hm, rfl⟩ e₂ (he₂ | he₂)
    · exact disjoint_map_inl (hDisjInlP m hm e₂ he₂)
    · exact disjoint_map_inl fun a _ ha ↦ by
        obtain ⟨_, _, _, hBad⟩ := hRest.2.1 e₂ he₂ _ ha; cases hBad
  · rintro e (⟨m, hm, rfl⟩ | he | he) hx
    · obtain ⟨a, ha, hEq⟩ := Sym2.mem_map.mp hx; exact hxInl m hm a ha hEq
    · exact hxP e he hx
    · obtain ⟨i, hi, j, hEq⟩ := hRest.2.1 e he x' hx; exact hxRest i hi j hEq.symm

private lemma exists_matching_avoiding_kOddReplace_inl {W : Type*} {A : SimpleGraph W}
    {u v x₀ : W} (huv : A.Adj u v) {k : ℕ} (hk : 2 ≤ k) (r : Fin k → ℕ)
    {M : Set (Sym2 W)} (hM : A.IsMatchingSet M) (hAvoid : ∀ e ∈ M, x₀ ∉ e)
    (hCov : ∀ w, w ≠ x₀ → ∃ e ∈ M, w ∈ e) :
    ∃ M' : Set (Sym2 (KOddV W r)),
      (kOddReplace A u v r).IsMatchingSet M' ∧ (∀ e ∈ M', Sum.inl x₀ ∉ e) ∧
      ∀ z, z ≠ Sum.inl x₀ → ∃ e ∈ M', z ∈ e := by
  by_cases hKeep : s(u, v) ∉ M ∨ ∃ i, r i = 0
  · have hInt := restInternalPairs_spec A u v r Set.univ
    refine ⟨Sym2.map Sum.inl '' M ∪ restInternalPairs W r Set.univ,
      isMatchingSet_union (isMatchingSet_map_inl (u := u) (v := v) (r := r) hM fun e he ↦
        hKeep.imp (fun hNot hEq ↦ hNot (hEq ▸ he)) id) hInt.1 (fun _ he₁ e₂ he₂ ↦ by
          obtain ⟨_, _, rfl⟩ := he₁
          exact disjoint_map_inl fun a _ ha ↦ by
            obtain ⟨_, _, _, hBad⟩ := hInt.2.1 e₂ he₂ _ ha; cases hBad),
      ?_, ?_⟩
    · rintro e (⟨e₁, he₁, rfl⟩ | he₂) hx₀
      · obtain ⟨a, ha, hEq⟩ := Sym2.mem_map.mp hx₀; exact hAvoid e₁ he₁ ((Sum.inl.inj hEq) ▸ ha)
      · obtain ⟨_, _, _, hEq⟩ := hInt.2.1 e he₂ _ hx₀; cases hEq
    · intro z hz; rcases z with w | ⟨i, j⟩
      · obtain ⟨e, he, hw⟩ := hCov w (fun hEq ↦ hz (congrArg Sum.inl hEq))
        exact ⟨Sym2.map Sum.inl e, Or.inl ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨w, hw, rfl⟩⟩
      · obtain ⟨e, he, hj⟩ := hInt.2.2 i trivial j; exact ⟨e, Or.inr he, hj⟩
  · push Not at hKeep; obtain ⟨hsu, hNoZero⟩ := hKeep
    let i₀ : Fin k := ⟨0, by omega⟩; have hr₀ : 0 < r i₀ := Nat.pos_of_ne_zero (hNoZero i₀)
    let eU : Sym2 (KOddV W r) := s(.inl u, .inr ⟨i₀, ⟨0, by omega⟩⟩)
    let eV : Sym2 (KOddV W r) := s(.inr ⟨i₀, ⟨2 * r i₀ - 1, by omega⟩⟩, .inl v)
    let P_mid := pathSegPairs W r i₀ 1 (2 * r i₀ - 1)
    let P_shift : Set (Sym2 (KOddV W r)) := {eU} ∪ ({eV} ∪ P_mid)
    have hMidSpec := pathSegPairs_spec A u v r i₀ 1 (2 * r i₀ - 1) (by omega) (by omega)
    have hEV : (kOddReplace A u v r).IsMatchingSet {eV} := by
      rw [isMatchingSet_singleton_iff, SimpleGraph.mem_edgeSet, kOddReplace_adj_inr_inl]
      exact Or.inr ⟨rfl, by dsimp only; omega⟩
    have hShift : (kOddReplace A u v r).IsMatchingSet P_shift := by
      refine isMatchingSet_union (isMatchingSet_eU i₀ (by omega))
        (isMatchingSet_union hEV hMidSpec.1 ?_) ?_
      · rintro _ rfl e₂ he₂; dsimp only [eV]; rw [Sym2.eq_swap]
        exact disjoint_edge_pathSegPairs (Or.inr le_rfl) (hMidSpec.2.1 e₂ he₂)
      · rintro _ rfl e₂ (rfl | he₂)
        · rw [Set.disjoint_left]; intro z hz₁ hz₂
          simp only [eU, eV, SetLike.mem_coe, Sym2.mem_iff] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
            first | exact huv.ne (Sum.inl.inj h) | cases h |
              (have := (sum_inr_val_eq h).2; dsimp only at this; omega)
        · exact disjoint_edge_pathSegPairs (Or.inl (by dsimp only; omega)) (hMidSpec.2.1 e₂ he₂)
    have hShiftMem : ∀ e ∈ P_shift, ∀ z ∈ e,
        z = .inl u ∨ z = .inl v ∨ ∃ j : Fin (2 * r i₀), z = (Sum.inr ⟨i₀, j⟩ : KOddV W r) := by
      rintro e (rfl | rfl | he) z hz
      · rw [Sym2.mem_iff] at hz; exact hz.elim Or.inl (fun h ↦ Or.inr (Or.inr ⟨⟨0, by omega⟩, h⟩))
      · rw [Sym2.mem_iff] at hz
        exact hz.elim (fun h ↦ Or.inr (Or.inr ⟨⟨2 * r i₀ - 1, by omega⟩, h⟩))
          (fun h ↦ Or.inr (Or.inl h))
      · obtain ⟨j, _, _, rfl⟩ := hMidSpec.2.1 e he z hz; exact Or.inr (Or.inr ⟨j, rfl⟩)
    have hRest := restInternalPairs_spec A u v r ({i₀}ᶜ)
    have hComb := kOddReplace_matching_combine (hM.mono Set.sdiff_subset)
      (fun _ ⟨_, hne⟩ ↦ Or.inl (fun h ↦ hne (Set.mem_singleton_iff.mpr h))) hShift
      (fun e he z hz ↦ (hShiftMem e he z hz).elim (fun h ↦ Or.inl ⟨u, h⟩)
        (fun h ↦ h.elim (fun h ↦ Or.inl ⟨v, h⟩) Or.inr))
      (fun e₁ ⟨he₁, hne⟩ e₂ he₂ a ha haz ↦ by
        have hneUV : e₁ ≠ s(u, v) := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
        rcases hShiftMem e₂ he₂ (.inl a) haz with h | h | ⟨_, h⟩
        · exact Set.disjoint_left.mp (hM.2 he₁ hsu hneUV) ha
            ((Sum.inl.inj h) ▸ Sym2.mem_mk_left u v)
        · exact Set.disjoint_left.mp (hM.2 he₁ hsu hneUV) ha
            ((Sum.inl.inj h) ▸ Sym2.mem_mk_right u v)
        · cases h)
      (.inl x₀) (fun m ⟨hm, _⟩ a ha hEq ↦ by obtain rfl := Sum.inl.inj hEq; exact hAvoid m hm ha)
      (fun e he hx₀ ↦ by
        rcases hShiftMem e he (.inl x₀) hx₀ with hEq | hEq | ⟨_, h⟩
        · exact hAvoid s(u, v) hsu ((Sum.inl.inj hEq) ▸ Sym2.mem_mk_left u v)
        · exact hAvoid s(u, v) hsu ((Sum.inl.inj hEq) ▸ Sym2.mem_mk_right u v)
        · cases h) (fun _ _ _ h ↦ by cases h)
    refine ⟨_, hComb.1, hComb.2, fun z hz ↦ ?_⟩; rcases z with w | ⟨i, j⟩
    · by_cases hwu : w = u
      · subst hwu; exact ⟨eU, Or.inr (Or.inl (Or.inl rfl)), Sym2.mem_mk_left _ _⟩
      · by_cases hwv : w = v
        · subst hwv; exact ⟨eV, Or.inr (Or.inl (Or.inr (Or.inl rfl))), Sym2.mem_mk_right _ _⟩
        · obtain ⟨e, he, hw⟩ := hCov w (fun hEq ↦ hz (congrArg Sum.inl hEq))
          have hneUV : e ≠ s(u, v) := fun hEq ↦ (Sym2.mem_iff.mp (hEq ▸ hw)).elim hwu hwv
          exact ⟨Sym2.map Sum.inl e, Or.inl ⟨e, ⟨he, hneUV⟩, rfl⟩, Sym2.mem_map.mpr ⟨w, hw, rfl⟩⟩
    · by_cases hi : i = i₀
      · subst hi; by_cases hj0 : j.1 = 0
        · have hjEq : j = ⟨0, by omega⟩ := Fin.ext hj0
          exact ⟨eU, Or.inr (Or.inl (Or.inl rfl)), hjEq ▸ Sym2.mem_mk_right _ _⟩
        · by_cases hjLast : j.1 + 1 = 2 * r i₀
          · have hjEq : j = ⟨2 * r i₀ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact ⟨eV, Or.inr (Or.inl (Or.inr (Or.inl rfl))), hjEq ▸ Sym2.mem_mk_left _ _⟩
          · have := j.2; obtain ⟨e, he, hm⟩ := hMidSpec.2.2 j (by omega) (by omega)
            exact ⟨e, Or.inr (Or.inl (Or.inr (Or.inr he))), hm⟩
      · obtain ⟨e, he, hj⟩ := hRest.2.2 i hi j; exact ⟨e, Or.inr (Or.inr he), hj⟩

private lemma exists_matching_avoiding_kOddReplace_inr_of_mem {W : Type*} {A : SimpleGraph W}
    {X : Set W} {u v : W} (hu : u ∈ X) {k : ℕ} (r : Fin k → ℕ)
    (i₀ : Fin k) (j₀ : Fin (2 * r i₀)) (hx : Sum.inr ⟨i₀, j₀⟩ ∈ kOddReplaceBlack X u v r)
    {M : Set (Sym2 W)} (hM : A.IsMatchingSet M) (hAvoid : ∀ e ∈ M, u ∉ e)
    (hCov : ∀ w, w ≠ u → ∃ e ∈ M, w ∈ e) :
    ∃ M' : Set (Sym2 (KOddV W r)),
      (kOddReplace A u v r).IsMatchingSet M' ∧ (∀ e ∈ M', Sum.inr ⟨i₀, j₀⟩ ∉ e) ∧
      ∀ z, z ≠ Sum.inr ⟨i₀, j₀⟩ → ∃ e ∈ M', z ∈ e := by
  have hj₀Odd : Odd j₀.1 := by
    rw [mem_kOddReplaceBlack_inr] at hx; exact hx.elim And.right fun hNot ↦ False.elim (hNot.1 hu)
  obtain ⟨q, hq⟩ := hj₀Odd; have hj₀Lt : j₀.1 < 2 * r i₀ := j₀.2
  let eU : Sym2 (KOddV W r) := s(.inl u, .inr ⟨i₀, ⟨0, by omega⟩⟩)
  let P_left := pathSegPairs W r i₀ 1 j₀.1; let P_right := pathSegPairs W r i₀ (j₀.1 + 1) (2 * r i₀)
  let P_split : Set (Sym2 (KOddV W r)) := {eU} ∪ (P_left ∪ P_right)
  have hLeft := pathSegPairs_spec A u v r i₀ 1 j₀.1 (by omega) (by omega)
  have hRight := pathSegPairs_spec A u v r i₀ (j₀.1 + 1) (2 * r i₀) le_rfl (by omega)
  have hSplit : (kOddReplace A u v r).IsMatchingSet P_split := by
    refine isMatchingSet_union (isMatchingSet_eU i₀ (by omega))
      (isMatchingSet_union hLeft.1 hRight.1 fun e₁ he₁ e₂ he₂ ↦ ?_) ?_
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      obtain ⟨j₁, _, hj₁, rfl⟩ := hLeft.2.1 e₁ he₁ z hz₁
      obtain ⟨j₂, hj₂, _, hEq⟩ := hRight.2.1 e₂ he₂ _ hz₂; have := (sum_inr_val_eq hEq).2; omega
    · rintro _ rfl e₂ (he₂ | he₂)
      · exact disjoint_edge_pathSegPairs (Or.inl (by dsimp only; omega)) (hLeft.2.1 e₂ he₂)
      · exact disjoint_edge_pathSegPairs (Or.inl (by dsimp only; omega)) (hRight.2.1 e₂ he₂)
  have hSplitMem : ∀ e ∈ P_split, ∀ z ∈ e,
      z = .inl u ∨ ∃ j : Fin (2 * r i₀), j ≠ j₀ ∧ z = (Sum.inr ⟨i₀, j⟩ : KOddV W r) := by
    rintro e (rfl | he | he) z hz
    · rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, by omega⟩, fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp only at this; omega, rfl⟩
    · obtain ⟨j, _, hj, rfl⟩ := hLeft.2.1 e he z hz
      exact Or.inr ⟨j, fun hEq ↦ by subst hEq; omega, rfl⟩
    · obtain ⟨j, hj, _, rfl⟩ := hRight.2.1 e he z hz
      exact Or.inr ⟨j, fun hEq ↦ by subst hEq; omega, rfl⟩
  have hRest := restInternalPairs_spec A u v r ({i₀}ᶜ)
  have hComb := kOddReplace_matching_combine hM
    (fun e he ↦ Or.inl fun hEq ↦ hAvoid e he (hEq ▸ Sym2.mem_mk_left u v)) hSplit
    (fun e he z hz ↦ (hSplitMem e he z hz).elim (fun h ↦ Or.inl ⟨u, h⟩)
      (fun ⟨j, _, h⟩ ↦ Or.inr ⟨j, h⟩))
    (fun e₁ he₁ e₂ he₂ a ha haz ↦ by
      rcases hSplitMem e₂ he₂ (.inl a) haz with hEq | ⟨_, _, h⟩
      · exact hAvoid e₁ he₁ ((Sum.inl.inj hEq) ▸ ha)
      · cases h)
    (.inr ⟨i₀, j₀⟩) (fun _ _ _ _ h ↦ by cases h)
    (fun e he hMem ↦ by
      rcases hSplitMem e he _ hMem with hBad | ⟨j, hj, hEq⟩
      · cases hBad
      · exact hj (Fin.ext (sum_inr_val_eq hEq).2.symm))
    (fun i hi _ hEq ↦ hi (sum_inr_val_eq hEq).1)
  refine ⟨_, hComb.1, hComb.2, fun z hz ↦ ?_⟩
  rcases z with w | ⟨i, j⟩
  · by_cases hwu : w = u
    · subst hwu; exact ⟨eU, Or.inr (Or.inl (Or.inl rfl)), Sym2.mem_mk_left _ _⟩
    · obtain ⟨e, he, hw⟩ := hCov w hwu
      exact ⟨Sym2.map Sum.inl e, Or.inl ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨w, hw, rfl⟩⟩
  · by_cases hi : i = i₀
    · subst hi
      have hjValNe : j.1 ≠ j₀.1 := fun hEq ↦ hz (congrArg
        (fun x : Fin (2 * r i) ↦ (Sum.inr ⟨i, x⟩ : KOddV W r)) (Fin.ext hEq))
      by_cases hj0 : j.1 = 0
      · have hjEq : j = ⟨0, by omega⟩ := Fin.ext hj0
        exact ⟨eU, Or.inr (Or.inl (Or.inl rfl)), hjEq ▸ Sym2.mem_mk_right _ _⟩
      · by_cases hjLt : j.1 < j₀.1
        · obtain ⟨e, he, hm⟩ := hLeft.2.2 j (by omega) hjLt
          exact ⟨e, Or.inr (Or.inl (Or.inr (Or.inl he))), hm⟩
        · obtain ⟨e, he, hm⟩ := hRight.2.2 j (by omega) j.2
          exact ⟨e, Or.inr (Or.inl (Or.inr (Or.inr he))), hm⟩
    · obtain ⟨e, he, hmem⟩ := hRest.2.2 i hi j; exact ⟨e, Or.inr (Or.inr he), hmem⟩

/-- Every `(A, X) ∈ 𝒜` admits a matching `M(A, x)` avoiding any given `x ∈ X` and covering every
vertex in `Set.univ \ {x}`. -/
theorem InClassA.exists_matching_avoiding {W : Type u} {A : SimpleGraph W} {X : Set W}
    (hA : InClassA A X) {x : W} (hx : x ∈ X) :
    ∃ M : Set (Sym2 W), A.IsMatchingSet M ∧ (∀ e ∈ M, x ∉ e) ∧
      ∀ w : W, w ≠ x → ∃ e ∈ M, w ∈ e := by
  suffices h : A.IsBipartiteWith X Xᶜ ∧
      ∀ y ∈ X, ∃ M : Set (Sym2 W), A.IsMatchingSet M ∧ (∀ e ∈ M, y ∉ e) ∧
        ∀ w : W, w ≠ y → ∃ e ∈ M, w ∈ e from h.2 x hx
  clear x hx; induction hA with
  | of_inClassS hS =>
    refine ⟨hS.nonempty_and_bipartite_and_deg_two.2.1, fun x hx ↦ ?_⟩
    rw [inClassS_iff] at hS; obtain ⟨T, e, hT, hX⟩ := hS
    have hx' : x ∈ e '' subdivideBlackSet T := hX.symm ▸ hx
    rw [subdivideBlackSet_def] at hx'; obtain ⟨_, ⟨x₀, rfl⟩, rfl⟩ := hx'
    obtain ⟨M₀, hM₀, hAvoid₀, hCov₀⟩ := exists_matching_avoiding_subdivideGraph hT x₀
    exact ⟨Sym2.map e '' M₀, exists_matching_avoiding_of_iso e hM₀ hAvoid₀ hCov₀⟩
  | iso _ e ih =>
    refine ⟨isBipartiteWith_iso ih.1 e, fun x' hx' ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hx'; obtain ⟨M, hM, hAvoid, hCov⟩ := ih.2 x hx
    exact ⟨Sym2.map e '' M, exists_matching_avoiding_of_iso e hM hAvoid hCov⟩
  | @kOddReplace W A X u v k r _ huv hk _ ih =>
    refine ⟨isBipartiteWith_kOddReplace ih.1 huv r, fun x hx ↦ ?_⟩
    rcases x with x₀ | ⟨i₀, j₀⟩
    · rw [mem_kOddReplaceBlack_inl] at hx; obtain ⟨M, hM, hAvoid, hCov⟩ := ih.2 x₀ hx
      exact exists_matching_avoiding_kOddReplace_inl huv hk r hM hAvoid hCov
    · by_cases hu : u ∈ X
      · obtain ⟨M, hM, hAvoid, hCov⟩ := ih.2 u hu
        exact exists_matching_avoiding_kOddReplace_inr_of_mem hu r i₀ j₀ hx hM hAvoid hCov
      · have hv : v ∈ X := (bicoloring_adj_iff_not_iff ih.1 huv).mpr hu
        let e := kOddReplaceSwapIso A v u r
        have hx' : Sum.inr ⟨i₀, j₀.rev⟩ ∈ kOddReplaceBlack X v u r := by
          obtain ⟨y, hy, hyEq⟩ := (image_kOddReplaceSwapIso_kOddReplaceBlack ih.1 huv.symm r
            |>.symm ▸ hx : Sum.inr ⟨i₀, j₀⟩ ∈ e '' kOddReplaceBlack X v u r)
          have hSymm : e.symm (.inr ⟨i₀, j₀⟩) = .inr ⟨i₀, j₀.rev⟩ := e.injective (by simp [e])
          exact hSymm ▸ (e.symm_apply_eq.mpr hyEq.symm) ▸ hy
        obtain ⟨M, hM, hAvoid, hCov⟩ := ih.2 v hv
        obtain ⟨M', hM', hAvoid', hCov'⟩ :=
          exists_matching_avoiding_kOddReplace_inr_of_mem hv r i₀ j₀.rev hx' hM hAvoid hCov
        refine ⟨Sym2.map e '' M', ?_⟩
        simpa [show e (.inr ⟨i₀, j₀.rev⟩) = .inr ⟨i₀, j₀⟩ by simp [e]] using
          exists_matching_avoiding_of_iso e hM' hAvoid' hCov'

/-- For every finite `(A, X) ∈ 𝒜` and every `x ∈ X`, Dominator wins the Maker–Breaker domination
game on `(A, insert x Xᶜ)` via the pairing strategy induced by `M(A, x)`. -/
theorem InClassA.dominatorWins_insert {W : Type u} [Finite W] {A : SimpleGraph W} {X : Set W}
    (hA : InClassA A X) {x : W} (hx : x ∈ X) : DominatorWins A (insert x Xᶜ) := by
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph]
  obtain ⟨M, hMatch, _, hCov⟩ := hA.exists_matching_avoiding hx
  refine Hypergraph.BreakerWins.of_pairing
    (P := (fun e : Sym2 W ↦ (e : Set W)) '' M) (Set.toFinite _) ?_ ?_ ?_
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    exact hMatch.2 he₁ he₂ fun hEq ↦ hne (congrArg (fun e : Sym2 W ↦ (e : Set W)) hEq)
  · rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b =>
    rw [closedNeighborHypergraph_vertexSet]; refine ⟨Set.subset_univ _, ?_⟩
    have hPair : (s(a, b) : Set W) = {a, b} := by ext z; simp
    dsimp only; rw [hPair, Set.ncard_pair (A.ne_of_adj (A.mem_edgeSet.mp (hMatch.1 he)))]
  · intro e he; rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
    obtain ⟨w, hw, rfl⟩ := he; obtain ⟨m, hm, hwm⟩ := hCov w fun hEq ↦ hw (Or.inl hEq)
    refine ⟨(m : Set W), ⟨m, hm, rfl⟩, fun z hz ↦ ?_⟩; induction m using Sym2.ind with | _ a b =>
    have hab : A.Adj a b := A.mem_edgeSet.mp (hMatch.1 hm)
    simp only [SetLike.mem_coe, Sym2.mem_iff] at hwm hz; rw [SimpleGraph.mem_closedNeighborSet]
    rcases hwm with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr hab | exact Or.inr hab.symm

end Matchings

end Papers.arxiv_2503_11907
