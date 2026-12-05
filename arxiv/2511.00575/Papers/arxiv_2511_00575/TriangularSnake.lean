module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarbari Mitra, Soumya Bhoumik, "On Perrin
   Cordial Labeling: A New Approach in Graph Labeling Theory", arXiv:2511.00575,
   https://arxiv.org/abs/2511.00575v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00575.Basic

/-!
# Perrin Cordiality of Triangular Snake Graphs

This module formalizes the definition of the triangular snake graph $\mathrm{TS}_n$ and the
complete characterization of its Perrin cordiality from Mitra and Bhoumik (`arXiv:2511.00575`,
Section 2):

- $\mathrm{TS}_n$ is formed from a base path $P_{n+1}$ on vertices $v_0, \dots, v_n$ by attaching
  a degree-$2$ apex vertex $u_k$ adjacent to $v_k$ and $v_{k+1}$ for each $0 \le k < n$.
- $\mathrm{TS}_n$ has $2n + 1$ vertices and $3n$ edges, partitioned into $n$ triangular blades
  $(v_k, v_{k+1}, u_k)$.
- Every `ZMod 2` vertex parity assignment on $\mathrm{TS}_n$ induces an even number (`0` or `2`)
  of odd edges on each triangular blade, and hence an even total number of odd edges.
- $\mathrm{TS}_n$ is Perrin cordial if and only if $n \not\equiv 2 \pmod 4$.

## Main declarations

- `triangularSnakeGraph`: the triangular snake graph $\mathrm{TS}_n$ as a `SimpleGraph` on
  `Fin (n + 1) ⊕ Fin n`.
- `instDecidableRelTriangularSnakeGraphAdj`: decidability of adjacency in `triangularSnakeGraph n`.
- `graphEdgeCount_triangularSnakeGraph`: edge count formula `graphEdgeCount (triangularSnakeGraph n)
  = 3 * n`.
- `even_parityOddEdgeCount_triangularSnakeGraph`: parity invariant showing that every `ZMod 2`
  vertex labeling of `triangularSnakeGraph n` yields an even number of odd edges.
- `isPerrinCordial_triangularSnakeGraph_iff`: characterization
  `IsPerrinCordial (triangularSnakeGraph n) ↔ n % 4 ≠ 2`.

## Source correspondence

- Definition of $\mathrm{TS}_n$ (`main.tex`, line 600): `triangularSnakeGraph`.
- Theorem 2.10 (`main.tex`, lines 601–614): `isPerrinCordial_triangularSnakeGraph_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_00575

open SimpleGraph

/-! ### Definition and basic adjacency of $\mathrm{TS}_n$ -/

/-- The triangular snake graph $\mathrm{TS}_n$ on `Fin (n + 1) ⊕ Fin n`, obtained from the base
path $P_{n+1}$ on `.inl 0, ..., .inl n` by attaching a degree-$2$ apex `.inr k` adjacent to
`.inl k.castSucc` and `.inl k.succ` for each `k : Fin n` (`arXiv:2511.00575`, Section 2). -/
def triangularSnakeGraph (n : ℕ) : SimpleGraph (Fin (n + 1) ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl i, .inr k => i.val = k.val ∨ i.val = k.val + 1
    | .inr k, .inl i => i.val = k.val ∨ i.val = k.val + 1
    | .inr _, .inr _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> simp [or_comm]⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Decidability of the adjacency relation of `triangularSnakeGraph n`. -/
instance instDecidableRelTriangularSnakeGraphAdj (n : ℕ) :
    DecidableRel (triangularSnakeGraph n).Adj
  | .inl i, .inl j =>
      inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))
  | .inl i, .inr k =>
      inferInstanceAs (Decidable (i.val = k.val ∨ i.val = k.val + 1))
  | .inr k, .inl i =>
      inferInstanceAs (Decidable (i.val = k.val ∨ i.val = k.val + 1))
  | .inr _, .inr _ =>
      inferInstanceAs (Decidable False)

@[simp] theorem triangularSnakeGraph_adj_inl_inl (n : ℕ) (i j : Fin (n + 1)) :
    (triangularSnakeGraph n).Adj (.inl i) (.inl j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

@[simp] theorem triangularSnakeGraph_adj_inl_inr (n : ℕ) (i : Fin (n + 1)) (k : Fin n) :
    (triangularSnakeGraph n).Adj (.inl i) (.inr k) ↔
      i.val = k.val ∨ i.val = k.val + 1 := Iff.rfl

@[simp] theorem triangularSnakeGraph_adj_inr_inl (n : ℕ) (k : Fin n) (i : Fin (n + 1)) :
    (triangularSnakeGraph n).Adj (.inr k) (.inl i) ↔
      i.val = k.val ∨ i.val = k.val + 1 := Iff.rfl

@[simp] theorem not_triangularSnakeGraph_adj_inr_inr (n : ℕ) (k₁ k₂ : Fin n) :
    ¬ (triangularSnakeGraph n).Adj (.inr k₁) (.inr k₂) := not_false

/-! ### Blade decomposition and edge count -/

private lemma graphEdgeCount_triangularSnakeGraph_eq (n : ℕ) :
    graphEdgeCount (triangularSnakeGraph n) = (triangularSnakeGraph n).edgeFinset.card := by
  classical
  exact congrArg (fun inst ↦ (@SimpleGraph.edgeFinset _ (triangularSnakeGraph n) inst).card)
    (Subsingleton.elim _ _)

private lemma parityOddEdgeCount_triangularSnakeGraph_eq (n : ℕ)
    (c : Fin (n + 1) ⊕ Fin n → ZMod 2) :
    parityOddEdgeCount (triangularSnakeGraph n) c =
      ((triangularSnakeGraph n).edgeFinset.filter (fun e ↦ parityEdgeVal c e = 1)).card := by
  classical
  exact congrArg (fun inst ↦ ((@SimpleGraph.edgeFinset _ (triangularSnakeGraph n) inst).filter
    (fun e ↦ parityEdgeVal c e = 1)).card) (Subsingleton.elim _ _)

private lemma parityEvenVertexCount_eq {V : Type*} [Fintype V] (c : V → ZMod 2) :
    parityEvenVertexCount c = (Finset.univ.filter (fun v ↦ c v = 0)).card := by
  classical
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private lemma parityOddVertexCount_eq {V : Type*} [Fintype V] (c : V → ZMod 2) :
    parityOddVertexCount c = (Finset.univ.filter (fun v ↦ c v = 1)).card := by
  classical
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private def snakeBladeEdge (n : ℕ) : Fin n × Fin 3 → Sym2 (Fin (n + 1) ⊕ Fin n)
  | (k, 0) => s(.inl k.castSucc, .inl k.succ)
  | (k, 1) => s(.inl k.castSucc, .inr k)
  | (k, 2) => s(.inl k.succ, .inr k)

private lemma snakeBladeEdge_injective (n : ℕ) : Function.Injective (snakeBladeEdge n) := by
  rintro ⟨k₁, t₁⟩ ⟨k₂, t₂⟩ h
  fin_cases t₁ <;> fin_cases t₂
  · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ] at h
    rcases h with ⟨hk, _⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Fin.ext hk) rfl
    · omega
  · simp [snakeBladeEdge] at h
  · simp [snakeBladeEdge] at h
  · simp [snakeBladeEdge] at h
  · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      and_false, or_false] at h
    exact Prod.ext h.2 rfl
  · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, reduceCtorEq, and_false, or_false] at h
    omega
  · simp [snakeBladeEdge] at h
  · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, reduceCtorEq, and_false, or_false] at h
    omega
  · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      and_false, or_false] at h
    exact Prod.ext h.2 rfl

private lemma edgeFinset_triangularSnakeGraph (n : ℕ) :
    (triangularSnakeGraph n).edgeFinset =
      (Finset.univ : Finset (Fin n × Fin 3)).image (snakeBladeEdge n) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists]
    rcases x with i | k₁ <;> rcases y with j | k₂
    · simp only [triangularSnakeGraph_adj_inl_inl]
      constructor
      · rintro (hij | hji)
        · refine ⟨⟨i.val, by omega⟩, 0, ?_⟩
          simp [snakeBladeEdge, hij]
        · refine ⟨⟨j.val, by omega⟩, 0, ?_⟩
          rw [Sym2.eq_swap]
          simp [snakeBladeEdge, hji]
      · rintro ⟨k, t, ht⟩
        fin_cases t
        · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc,
            Fin.val_succ] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · simp [snakeBladeEdge] at ht
        · simp [snakeBladeEdge] at ht
    · simp only [triangularSnakeGraph_adj_inl_inr]
      constructor
      · rintro (hik | hik)
        · refine ⟨k₂, 1, ?_⟩
          simp [snakeBladeEdge, Fin.ext_iff, hik]
        · refine ⟨k₂, 2, ?_⟩
          simp [snakeBladeEdge, Fin.ext_iff, hik]
      · rintro ⟨k, t, ht⟩
        fin_cases t
        · simp [snakeBladeEdge] at ht
        · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
            Fin.val_castSucc, reduceCtorEq, and_false, or_false] at ht
          rcases ht with ⟨h1, h2⟩
          omega
        · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
            Fin.val_succ, reduceCtorEq, and_false, or_false] at ht
          rcases ht with ⟨h1, h2⟩
          omega
    · simp only [triangularSnakeGraph_adj_inr_inl]
      constructor
      · rintro (hjk | hjk)
        · refine ⟨k₁, 1, ?_⟩
          rw [Sym2.eq_swap]
          simp [snakeBladeEdge, Fin.ext_iff, hjk]
        · refine ⟨k₁, 2, ?_⟩
          rw [Sym2.eq_swap]
          simp [snakeBladeEdge, Fin.ext_iff, hjk]
      · rintro ⟨k, t, ht⟩
        fin_cases t
        · simp [snakeBladeEdge] at ht
        · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
            Fin.val_castSucc, reduceCtorEq, and_false] at ht
          rcases ht with ⟨h1, h2⟩
          omega
        · simp only [snakeBladeEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
            Fin.val_succ, reduceCtorEq, and_false] at ht
          rcases ht with ⟨h1, h2⟩
          omega
    · simp only [not_triangularSnakeGraph_adj_inr_inr, false_iff, not_exists]
      intro k t ht
      fin_cases t <;> simp [snakeBladeEdge] at ht

/-- The triangular snake graph $\mathrm{TS}_n$ has `3 * n` edges (`arXiv:2511.00575`,
Section 2). -/
theorem graphEdgeCount_triangularSnakeGraph (n : ℕ) :
    graphEdgeCount (triangularSnakeGraph n) = 3 * n := by
  rw [graphEdgeCount_triangularSnakeGraph_eq, edgeFinset_triangularSnakeGraph n,
    Finset.card_image_of_injective _ (snakeBladeEdge_injective n), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma blade_odd_count_even (a b d : ZMod 2) :
    Even ((if a + b = 1 then 1 else 0) +
      (if a + d = 1 then 1 else 0) +
      (if b + d = 1 then 1 else 0)) := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> decide

private lemma sum_fin_three (f : Fin 3 → ℕ) : ∑ y : Fin 3, f y = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
  have h0 : (0 : Fin 3) ∉ (insert 1 {2} : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  omega

private lemma parityOddEdgeCount_triangularSnakeGraph (n : ℕ)
    (c : Fin (n + 1) ⊕ Fin n → ZMod 2) :
    parityOddEdgeCount (triangularSnakeGraph n) c =
      ∑ k : Fin n,
        ((if c (.inl k.castSucc) + c (.inl k.succ) = 1 then 1 else 0) +
          (if c (.inl k.castSucc) + c (.inr k) = 1 then 1 else 0) +
          (if c (.inl k.succ) + c (.inr k) = 1 then 1 else 0)) := by
  rw [parityOddEdgeCount_triangularSnakeGraph_eq, edgeFinset_triangularSnakeGraph n,
    Finset.filter_image, Finset.card_image_of_injective _ (snakeBladeEdge_injective n),
    ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_fin_three]
  simp only [snakeBladeEdge, parityEdgeVal_mk]
  rfl

/-- Every `ZMod 2` vertex parity assignment on the triangular snake graph $\mathrm{TS}_n$ induces
an even number of odd edges (`arXiv:2511.00575`, Section 2). -/
theorem even_parityOddEdgeCount_triangularSnakeGraph (n : ℕ)
    (c : Fin (n + 1) ⊕ Fin n → ZMod 2) :
    Even (parityOddEdgeCount (triangularSnakeGraph n) c) := by
  rw [parityOddEdgeCount_triangularSnakeGraph]
  refine Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) Even.zero fun k _ ↦ ?_
  simpa [Nat.add_assoc] using
    blade_odd_count_even (c (.inl k.castSucc)) (c (.inl k.succ)) (c (.inr k))

/-! ### Constructive labeling and Theorem 2.10 -/

private def snakeParity (n a s : ℕ) (z : ZMod 2) : Fin (n + 1) ⊕ Fin n → ZMod 2
  | .inl i => if i.val < a then 0 else 1
  | .inr k =>
    if k.val = a - 1 then z
    else if k.val < a + s - 1 then 0
    else 1

private lemma parityEvenVertexCount_sum {α β : Type*} [Fintype α] [Fintype β]
    (c : α ⊕ β → ZMod 2) :
    parityEvenVertexCount c =
      (Finset.univ.filter (fun i : α ↦ c (.inl i) = 0)).card +
      (Finset.univ.filter (fun k : β ↦ c (.inr k) = 0)).card := by
  classical
  rw [parityEvenVertexCount_eq]
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      Finset.univ.image Sum.inl ∪ Finset.univ.image Sum.inr := by
    ext x
    cases x <;> simp
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : α → α ⊕ β))
      (Finset.univ.image (Sum.inr : β → α ⊕ β)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  rw [huniv, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.filter_image, Finset.card_image_of_injective _ Sum.inr_injective]

private lemma card_fin_lt {m b : ℕ} (hb : b ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < b)).card = b := by
  have himg : ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < b)).image Fin.val =
      Finset.range b := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma snakeParity_evenVertexCount {n a s : ℕ} {z : ZMod 2}
    (ha1 : 1 ≤ a) (hs1 : 1 ≤ s) (has : a + s - 1 ≤ n) (hz : z = 0 ∨ z = 1) :
    parityEvenVertexCount (snakeParity n a s z) =
      2 * a + s - 2 + (if z = 0 then 1 else 0) := by
  rw [parityEvenVertexCount_sum]
  have hinl :
      (Finset.univ.filter (fun i : Fin (n + 1) ↦ snakeParity n a s z (.inl i) = 0)).card = a := by
    have hfilt :
        Finset.univ.filter (fun i : Fin (n + 1) ↦ snakeParity n a s z (.inl i) = 0) =
          Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < a) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      dsimp only [snakeParity]
      split_ifs <;> simp_all
    rw [hfilt, card_fin_lt (by omega)]
  rw [hinl]
  rcases hz with rfl | rfl
  · have hfilt :
        Finset.univ.filter (fun k : Fin n ↦ snakeParity n a s 0 (.inr k) = 0) =
          Finset.univ.filter (fun k : Fin n ↦ k.val < a + s - 1) := by
      refine Finset.filter_congr fun k _ ↦ ?_
      dsimp only [snakeParity]
      split_ifs <;> simp_all; omega
    rw [hfilt, card_fin_lt has]
    simp only [↓reduceIte]
    omega
  · let k₀ : Fin n := ⟨a - 1, by omega⟩
    have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < a + s - 1) := by
      simp only [k₀, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hfilt :
        Finset.univ.filter (fun k : Fin n ↦ snakeParity n a s 1 (.inr k) = 0) =
          (Finset.univ.filter (fun k : Fin n ↦ k.val < a + s - 1)).erase k₀ := by
      ext k
      simp only [k₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff]
      dsimp only [snakeParity]
      split_ifs <;> simp_all
    rw [hfilt, Finset.card_erase_of_mem hk₀_mem, card_fin_lt has]
    simp only [one_ne_zero, ↓reduceIte]
    omega

private lemma snakeParity_oddVertexCount {n a s : ℕ} {z : ZMod 2}
    (ha1 : 1 ≤ a) (hs1 : 1 ≤ s) (has : a + s - 1 ≤ n) (hz : z = 0 ∨ z = 1) :
    parityOddVertexCount (snakeParity n a s z) =
      2 * n + 1 - (2 * a + s - 2 + (if z = 0 then 1 else 0)) := by
  have hsum := parityEvenVertexCount_add_parityOddVertexCount (snakeParity n a s z)
  rw [snakeParity_evenVertexCount ha1 hs1 has hz, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hsum
  omega

private lemma snakeParity_blade_odd_count {n a s : ℕ} {z : ZMod 2}
    (ha1 : 1 ≤ a) (hs1 : 1 ≤ s) (hz : z = 0 ∨ z = 1) (k : Fin n) :
    ((if snakeParity n a s z (.inl k.castSucc) + snakeParity n a s z (.inl k.succ) = 1
        then 1 else 0) +
      (if snakeParity n a s z (.inl k.castSucc) + snakeParity n a s z (.inr k) = 1
        then 1 else 0) +
      (if snakeParity n a s z (.inl k.succ) + snakeParity n a s z (.inr k) = 1
        then 1 else 0)) =
    if a - 1 ≤ k.val ∧ k.val < a + s - 1 then 2 else 0 := by
  rcases hz with rfl | rfl <;>
  · simp only [snakeParity, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> omega

private lemma snakeParity_oddEdgeCount {n a s : ℕ} {z : ZMod 2}
    (ha1 : 1 ≤ a) (hs1 : 1 ≤ s) (has : a + s - 1 ≤ n) (hz : z = 0 ∨ z = 1) :
    parityOddEdgeCount (triangularSnakeGraph n) (snakeParity n a s z) = 2 * s := by
  rw [parityOddEdgeCount_triangularSnakeGraph]
  simp_rw [snakeParity_blade_odd_count ha1 hs1 hz]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have himg :
      ((Finset.univ : Finset (Fin n)).filter
        (fun k ↦ a - 1 ≤ k.val ∧ k.val < a + s - 1)).image Fin.val =
      Finset.Ico (a - 1) (a + s - 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨_, hm, heq⟩ ↦ heq ▸ hm, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  omega

private lemma two_mul_div_two_add_ite (d s : ℕ) (hs : 1 ≤ s) :
    2 * (d / 2 + 1) + s - 2 + (if d % 2 = 0 then 0 else 1) = d + s := by
  rw [Nat.mul_add]
  split_ifs <;> omega

private lemma snake_count_bounds {n : ℕ} (hn : 1 ≤ n) (hmod : n % 4 ≠ 2) :
    let s := (3 * n + 1) / 4
    let E := evenPerrinCount (2 * n + 1)
    let T := min E (2 * n + 1 - s)
    1 ≤ s ∧ s ≤ T ∧ T ≤ 2 * n + 1 - s ∧ E - 1 ≤ T ∧ T ≤ E ∧
      3 * n - 1 ≤ 4 * s ∧ 4 * s ≤ 3 * n + 1 := by
  have hev_eq :=
    evenPerrinCount_eq ((2 * n + 1) / 7) ((2 * n + 1) % 7) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at hev_eq
  dsimp only
  by_cases h10 : 10 ≤ n
  · split_ifs at hev_eq <;> omega
  · interval_cases n <;> simp_all

/-- The triangular snake graph $\mathrm{TS}_n$ is Perrin cordial if and only if
$n \not\equiv 2 \pmod 4$ (`arXiv:2511.00575`, Section 2). -/
theorem isPerrinCordial_triangularSnakeGraph_iff (n : ℕ) :
    IsPerrinCordial (triangularSnakeGraph n) ↔ n % 4 ≠ 2 := by
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcard : n + 1 + n = 2 * n + 1 := by omega
  rw [hcard]
  constructor
  · rintro ⟨c, _, _, himb⟩ hmod
    have heven := even_parityOddEdgeCount_triangularSnakeGraph n c
    rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_triangularSnakeGraph, abs_le] at himb
    rcases heven with ⟨k, hk⟩
    obtain ⟨m, hm⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
    subst hm
    rw [hk] at himb
    push_cast at himb
    omega
  · intro hmod
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
      · have hev : evenPerrinCount 1 = 1 := evenPerrinCount_eq 0 1 (by omega)
        rw [parityEvenVertexCount_eq, hev]
        decide
      · have hodd : oddPerrinCount 1 = 1 := oddPerrinCount_eq 0 1 (by omega)
        rw [parityOddVertexCount_eq, hodd]
        decide
      · rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_triangularSnakeGraph,
          parityOddEdgeCount_triangularSnakeGraph]
        norm_num
    · have hsum_eo := evenPerrinCount_add_oddPerrinCount (2 * n + 1)
      let s := (3 * n + 1) / 4
      let E := evenPerrinCount (2 * n + 1)
      let T := min E (2 * n + 1 - s)
      have hsT := snake_count_bounds hn hmod
      dsimp only at hsT
      let a := (T - s) / 2 + 1
      let z : ZMod 2 := if (T - s) % 2 = 0 then 1 else 0
      have ha1 : 1 ≤ a := by dsimp [a]; omega
      have hs1 : 1 ≤ s := hsT.1
      have has : a + s - 1 ≤ n := by dsimp [a, T, s] at hsT ⊢; omega
      have hz : z = 0 ∨ z = 1 := by
        dsimp [z]
        split_ifs <;> simp
      have hcount : 2 * a + s - 2 + (if z = 0 then 1 else 0) = T := by
        dsimp [a, z]
        have hite : (if (if (T - s) % 2 = 0 then (1 : ZMod 2) else 0) = 0 then 1 else 0) =
            if (T - s) % 2 = 0 then 0 else 1 := by
          by_cases h : (T - s) % 2 = 0 <;> simp [h]
        rw [hite, two_mul_div_two_add_ite (T - s) s hs1]
        omega
      refine ⟨snakeParity n a s z, ?_, ?_, ?_⟩
      · rw [snakeParity_evenVertexCount ha1 hs1 has hz, hcount]
        exact hsT.2.2.2.2.1
      · rw [snakeParity_oddVertexCount ha1 hs1 has hz, hcount]
        dsimp [T, E] at hsT hsum_eo ⊢
        omega
      · rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_triangularSnakeGraph,
          snakeParity_oddEdgeCount ha1 hs1 has hz, abs_le]
        omega

end Papers.arxiv_2511_00575
