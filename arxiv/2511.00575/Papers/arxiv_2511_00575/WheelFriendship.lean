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
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph

/-!
# Perrin Cordiality of Wheel Graphs, Triangle Blades, and Friendship Graphs

This module formalizes the Section 2 results of Mitra and Bhoumik (`arXiv:2511.00575`) on wheel
graphs $W_n$, triangular blades $C_3$, and friendship graphs $F_n$:

- Every wheel graph $W_n$ (`SimpleGraph.wheelGraph n`) is Perrin cordial for all $n \ge 3$ (and
  for all $n \ge 1$).
- Every `ZMod 2` vertex parity assignment on $C_3$ (`SimpleGraph.cycleGraph 3`) or $K_3$
  (`⊤ : SimpleGraph (Fin 3)`) induces an even number (`0` or `2`) of odd edges.
- The friendship graph $F_n$ (`SimpleGraph.friendshipGraph n`) is Perrin cordial if and only if
  $n \not\equiv 2 \pmod 4$.

## Main declarations

- `even_parityOddEdgeCount_top_three`, `even_parityOddEdgeCount_cycleGraph_three`,
  `even_oddEdgeCount_cycleGraph_three`, `even_oddEdgeCount_map_cycleGraph_three`: parity
  invariance showing that every `ZMod 2` vertex labeling or injective Perrin labeling of $K_3$,
  $C_3$, or any embedded triangle blade $C_3 \hookrightarrow G$ yields an even number of odd edges.
- `isPerrinCordial_wheelGraph`, `isPerrinCordial_wheelGraph_of_pos`,
  `isPerrinCordial_wheelGraph_zero`, `isPerrinCordial_wheelGraph_all`: Perrin cordiality of wheel
  graphs `SimpleGraph.wheelGraph n` for `3 ≤ n`, `1 ≤ n`, `n = 0`, and all `n : ℕ`.
- `even_parityOddEdgeCount_friendshipGraph`: every `ZMod 2` vertex labeling of
  `SimpleGraph.friendshipGraph n` induces an even number of odd edges.
- `isPerrinCordial_friendshipGraph_iff`: characterization `IsPerrinCordial (friendshipGraph n) ↔
  n % 4 ≠ 2`.

## Source correspondence

- Theorem 2.8 (`main.tex`, lines 467–504): `isPerrinCordial_wheelGraph`,
  `isPerrinCordial_wheelGraph_of_pos`, `isPerrinCordial_wheelGraph_zero`,
  `isPerrinCordial_wheelGraph_all`.
- Proposition 2.9 (`main.tex`, lines 543–545):
  `even_parityOddEdgeCount_cycleGraph_three`, `even_oddEdgeCount_cycleGraph_three`,
  `even_oddEdgeCount_map_cycleGraph_three`, `even_parityOddEdgeCount_top_three`.
- Theorem 2.11 (`main.tex`, lines 640–653): `isPerrinCordial_friendshipGraph_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_00575

open SimpleGraph

/-! ### Triangle blade edge parity (Proposition 2.9) -/

private lemma triangle_odd_count_even (a b d : ZMod 2) :
    Even ((if a + b = 1 then 1 else 0) +
      (if b + d = 1 then 1 else 0) +
      (if a + d = 1 then 1 else 0)) := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> decide

private lemma edgeFinset_top_three :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(1, 2), s(0, 2)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b => fin_cases a <;> fin_cases b <;> decide

private lemma parityOddEdgeCount_top_three (c : Fin 3 → ZMod 2) :
    parityOddEdgeCount (⊤ : SimpleGraph (Fin 3)) c =
      (if c 0 + c 1 = 1 then 1 else 0) +
      (if c 1 + c 2 = 1 then 1 else 0) +
      (if c 0 + c 2 = 1 then 1 else 0) := by
  classical
  have h1 : (s(0, 1) : Sym2 (Fin 3)) ∉ ({s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
    decide
  have h2 : (s(1, 2) : Sym2 (Fin 3)) ∉ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by
    decide
  have hedge : ∀ (inst : Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet),
      @SimpleGraph.edgeFinset _ (⊤ : SimpleGraph (Fin 3)) inst = {s(0, 1), s(1, 2), s(0, 2)} := by
    intro inst
    rw [Subsingleton.elim inst (⊤ : SimpleGraph (Fin 3)).fintypeEdgeSet]
    exact edgeFinset_top_three
  rw [parityOddEdgeCount_def]
  rw [hedge]
  by_cases hc01 : parityEdgeVal c s(0, 1) = 1 <;>
    by_cases hc12 : parityEdgeVal c s(1, 2) = 1 <;>
    by_cases hc02 : parityEdgeVal c s(0, 2) = 1
  all_goals
    simp only [Finset.filter_insert, hc01, hc12, hc02, ↓reduceIte, Finset.filter_singleton]
    repeat rw [Finset.card_insert_of_notMem]
    all_goals simp_all [parityEdgeVal_mk]

/-- Every `ZMod 2` vertex parity assignment on `K_3` (`⊤ : SimpleGraph (Fin 3)`) induces an even
number of odd edges (`arXiv:2511.00575`, Proposition 2.9). -/
theorem even_parityOddEdgeCount_top_three (c : Fin 3 → ZMod 2) :
    Even (parityOddEdgeCount (⊤ : SimpleGraph (Fin 3)) c) := by
  rw [parityOddEdgeCount_top_three]
  exact triangle_odd_count_even (c 0) (c 1) (c 2)

/-- Every `ZMod 2` vertex parity assignment on the triangle `C_3` (`SimpleGraph.cycleGraph 3`)
induces an even number of odd edges (`arXiv:2511.00575`, Proposition 2.9). -/
theorem even_parityOddEdgeCount_cycleGraph_three (c : Fin 3 → ZMod 2) :
    Even (parityOddEdgeCount (SimpleGraph.cycleGraph 3) c) := by
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact even_parityOddEdgeCount_top_three c

/-- Every injective Perrin labeling on the triangle `C_3` (`SimpleGraph.cycleGraph 3`)
induces an even number of odd edges (`arXiv:2511.00575v1`, Proposition 2.9). -/
theorem even_oddEdgeCount_cycleGraph_three
    (ι : Fin 3 ↪ Fin (Fintype.card (Fin 3) + 1)) :
    Even (oddEdgeCount (SimpleGraph.cycleGraph 3) ι) := by
  rw [oddEdgeCount_eq_parityOddEdgeCount]
  exact even_parityOddEdgeCount_cycleGraph_three (fun v ↦ perrinParity (ι v))

/-- Every injective Perrin labeling of any finite graph `G` induces an even number of odd edges
on every embedded triangle blade `φ : SimpleGraph.cycleGraph 3 ↪g G`
(`arXiv:2511.00575v1`, Proposition 2.9). -/
theorem even_oddEdgeCount_map_cycleGraph_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (φ : SimpleGraph.cycleGraph 3 ↪g G)
    (ι : V ↪ Fin (Fintype.card V + 1)) :
    Even (((SimpleGraph.cycleGraph 3).edgeFinset.filter
      (fun e ↦ inducedEdgeParity ι (Sym2.map φ e) = 1)).card) := by
  classical
  have hcard :
      ((SimpleGraph.cycleGraph 3).edgeFinset.filter
        (fun e ↦ inducedEdgeParity ι (Sym2.map φ e) = 1)).card =
      parityOddEdgeCount (SimpleGraph.cycleGraph 3) (fun u ↦ perrinParity (ι (φ u))) := by
    rw [parityOddEdgeCount_def]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v => simp
  rw [hcard]
  exact even_parityOddEdgeCount_cycleGraph_three (fun u ↦ perrinParity (ι (φ u)))

/-! ### Wheel graphs $W_n$ (Theorem 2.8) -/

private def wheelSpoke (n : ℕ) (i : Fin n) : Sym2 (Option (Fin n)) :=
  s(none, some i)

private def wheelRim (n : ℕ) [NeZero n] (i : Fin n) : Sym2 (Option (Fin n)) :=
  s(some i, some (i + 1))

private lemma wheelSpoke_injective (n : ℕ) : Function.Injective (wheelSpoke n) := by
  intro i j h
  simp only [wheelSpoke, Sym2.eq_iff, Option.some.injEq, reduceCtorEq, false_and, or_false] at h
  exact h.2

private lemma wheelRim_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (wheelRim n) := by
  intro i j h
  simp only [wheelRim, Sym2.eq_iff, Option.some.injEq] at h
  rcases h with ⟨hij, _⟩ | ⟨hi, hj⟩
  · exact hij
  · exfalso
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hval : ((j + 1 + 1 : Fin n)).val = j.val := congrArg Fin.val (hi ▸ hj)
    rw [Fin.val_add, Fin.val_add, h1, Nat.mod_add_mod, Nat.add_assoc] at hval
    norm_num at hval
    have hjlt := j.isLt
    by_cases hlt2 : j.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma wheelSpoke_disjoint_wheelRim (n : ℕ) [NeZero n] :
    Disjoint ((Finset.univ : Finset (Fin n)).image (wheelSpoke n))
      ((Finset.univ : Finset (Fin n)).image (wheelRim n)) := by
  rw [Finset.disjoint_left]
  intro e hs hr
  rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨j, _, h⟩
  simp [wheelSpoke, wheelRim] at h

private lemma edgeFinset_wheelGraph_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (inst : Fintype (wheelGraph n).edgeSet) :
    @SimpleGraph.edgeFinset _ (wheelGraph n) inst =
      (Finset.univ : Finset (Fin n)).image (wheelSpoke n) ∪
        (Finset.univ : Finset (Fin n)).image (wheelRim n) := by
  rw [Subsingleton.elim inst (wheelGraph n).fintypeEdgeSet]
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    rcases x with _ | i <;> rcases y with _ | j
    · simp [wheelSpoke, wheelRim]
    · simp [wheelSpoke, wheelRim]
    · simp [wheelSpoke, wheelRim]
    · simp only [wheelGraph_adj_some_some, SimpleGraph.cycleGraph_adj', wheelSpoke, wheelRim,
        Sym2.eq_iff, reduceCtorEq, Option.some.injEq, false_and, or_false, false_or,
        exists_false]
      have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      constructor
      · rintro (h | h)
        · refine ⟨j, Or.inr ⟨rfl, ?_⟩⟩
          have hsub : i - j = 1 := Fin.ext (h.trans h1.symm)
          rw [sub_eq_iff_eq_add, add_comm] at hsub
          exact hsub.symm
        · refine ⟨i, Or.inl ⟨rfl, ?_⟩⟩
          have hsub : j - i = 1 := Fin.ext (h.trans h1.symm)
          rw [sub_eq_iff_eq_add, add_comm] at hsub
          exact hsub.symm
      · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr (by simpa [add_sub_cancel_left] using h1)
        · exact Or.inl (by simpa [add_sub_cancel_left] using h1)

private lemma graphEdgeCount_wheelGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    graphEdgeCount (wheelGraph n) = 2 * n := by
  classical
  rw [graphEdgeCount_def, edgeFinset_wheelGraph_eq hn _,
    Finset.card_union_of_disjoint (wheelSpoke_disjoint_wheelRim n),
    Finset.card_image_of_injective _ (wheelSpoke_injective n),
    Finset.card_image_of_injective _ (wheelRim_injective hn), Finset.card_univ, Fintype.card_fin]
  omega

private lemma parityOddEdgeCount_wheelGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (c : Option (Fin n) → ZMod 2) :
    parityOddEdgeCount (wheelGraph n) c =
      ((Finset.univ : Finset (Fin n)).filter
        (fun i ↦ parityEdgeVal c (wheelSpoke n i) = 1)).card +
      ((Finset.univ : Finset (Fin n)).filter
        (fun i ↦ parityEdgeVal c (wheelRim n i) = 1)).card := by
  classical
  rw [parityOddEdgeCount_def]
  rw [edgeFinset_wheelGraph_eq hn _, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (wheelSpoke_disjoint_wheelRim n)),
    Finset.filter_image, Finset.card_image_of_injective _ (wheelSpoke_injective n),
    Finset.filter_image, Finset.card_image_of_injective _ (wheelRim_injective hn)]

private def wheelParity (n p₁ p₂ : ℕ) : Option (Fin n) → ZMod 2
  | none => 1
  | some i =>
    if i.val < p₁ then 0
    else if i.val < p₁ + 2 * p₂ then (if (i.val - p₁) % 2 = 0 then 1 else 0)
    else 1

private lemma wheelParity_rim_zero_card {n p₁ p₂ : ℕ} (hbound : p₁ + 2 * p₂ ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i ↦ wheelParity n p₁ p₂ (some i) = 0)).card =
      p₁ + p₂ := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < p₁)
  let B : Finset (Fin n) :=
    (Finset.range p₂).attach.image (fun j ↦ ⟨p₁ + 2 * j.1 + 1, by
      have hj := Finset.mem_range.mp j.2
      omega⟩)
  have hfilter :
      (Finset.univ : Finset (Fin n)).filter (fun i ↦ wheelParity n p₁ p₂ (some i) = 0) =
        A ∪ B := by
    ext i
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro h
      dsimp only [wheelParity] at h
      split_ifs at h with h1 h2 h3
      · exact Or.inl h1
      · exact absurd h one_ne_zero
      · exact Or.inr ⟨(i.val - p₁) / 2, by omega, Fin.ext (by dsimp only; omega)⟩
      · exact absurd h one_ne_zero
    · rintro (h1 | ⟨j, hj, rfl⟩)
      · simp [wheelParity, h1]
      · have hnot : ¬ (p₁ + 2 * j + 1 < p₁) := by omega
        have hlt : p₁ + 2 * j + 1 < p₁ + 2 * p₂ := by omega
        have hmod : (p₁ + 2 * j + 1 - p₁) % 2 ≠ 0 := by omega
        simp [wheelParity, hnot, hlt, hmod]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range] at hiA hiB
    rcases hiB with ⟨j, _, rfl⟩
    dsimp only at hiA
    omega
  have hA : A.card = p₁ := by
    rw [← Finset.card_image_of_injective A Fin.val_injective]
    have himg : A.image Fin.val = Finset.range p₁ := by
      ext k
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [himg, Finset.card_range]
  have hB : B.card = p₂ := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦
      Subtype.ext (by have hval := congrArg Fin.val hab; dsimp at hval; omega)),
      Finset.card_attach, Finset.card_range]
  rw [hfilter, Finset.card_union_of_disjoint hdisj, hA, hB]

private lemma wheelParity_evenVertexCount {n p₁ p₂ : ℕ} (hbound : p₁ + 2 * p₂ ≤ n) :
    parityEvenVertexCount (wheelParity n p₁ p₂) = p₁ + p₂ := by
  classical
  rw [parityEvenVertexCount_def]
  have hmap :
      ((Finset.univ : Finset (Option (Fin n))).filter
          (fun x ↦ wheelParity n p₁ p₂ x = 0)) =
        ((Finset.univ : Finset (Fin n)).filter
          (fun i ↦ wheelParity n p₁ p₂ (some i) = 0)).image some := by
    ext x
    cases x with
    | none =>
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_image, reduceCtorEq, and_false,
        exists_false, iff_false, wheelParity]
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
    | some i => simp
  rw [hmap, Finset.card_image_of_injective _ (Option.some_injective _),
    wheelParity_rim_zero_card hbound]

private lemma wheelParity_oddVertexCount {n p₁ p₂ : ℕ} (hbound : p₁ + 2 * p₂ ≤ n) :
    parityOddVertexCount (wheelParity n p₁ p₂) = n - p₁ - p₂ + 1 := by
  have hsum := parityEvenVertexCount_add_parityOddVertexCount (wheelParity n p₁ p₂)
  rw [wheelParity_evenVertexCount hbound, Fintype.card_option, Fintype.card_fin] at hsum
  omega

private lemma zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨_ | _ | _, hlt⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · dsimp at hlt; omega

private lemma wheelParity_spoke_odd_card {n p₁ p₂ : ℕ} (hbound : p₁ + 2 * p₂ ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i ↦ parityEdgeVal (wheelParity n p₁ p₂) (wheelSpoke n i) = 1)).card = p₁ + p₂ := by
  have heq :
      (Finset.univ : Finset (Fin n)).filter
          (fun i ↦ parityEdgeVal (wheelParity n p₁ p₂) (wheelSpoke n i) = 1) =
        (Finset.univ : Finset (Fin n)).filter (fun i ↦ wheelParity n p₁ p₂ (some i) = 0) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, wheelSpoke, parityEdgeVal_mk]
    rcases zmod_two_cases (wheelParity n p₁ p₂ (some i)) with hz | hz <;> simp [wheelParity]
  rw [heq, wheelParity_rim_zero_card hbound]

private lemma wheelParity_rim_odd_card {n p₁ p₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hp₁ : 1 ≤ p₁)
    (hbound : p₁ + 2 * p₂ ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i ↦ parityEdgeVal (wheelParity n p₁ p₂) (wheelRim n i) = 1)).card =
      2 * p₂ + (if p₁ + 2 * p₂ = n then 0 else 2) := by
  let S := (Finset.univ : Finset (Fin n)).filter
    (fun i ↦ parityEdgeVal (wheelParity n p₁ p₂) (wheelRim n i) = 1)
  have hval_card : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm
  have hadj_iff : ∀ k : ℕ, ∀ hk : k < n,
      parityEdgeVal (wheelParity n p₁ p₂) (wheelRim n ⟨k, hk⟩) = 1 ↔
        (if k + 1 < n then
          (k ∈ Finset.Ico (p₁ - 1) (p₁ + 2 * p₂))
        else
          (p₁ + 2 * p₂ < n)) := by
    intro k hk
    dsimp only [wheelRim]
    rw [parityEdgeVal_mk]
    by_cases hkn : k + 1 < n
    · have hsucc : (⟨k, hk⟩ + (1 : Fin n)).val = k + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hkn]
      simp only [hkn, ↓reduceIte, Finset.mem_Ico, wheelParity, hsucc]
      split_ifs <;> simp_all <;> omega
    · have hk_eq : k = n - 1 := by omega
      have hsucc : (⟨k, hk⟩ + (1 : Fin n)).val = 0 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), hk_eq,
          Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have h0 : 0 < p₁ := by omega
      simp only [hkn, ↓reduceIte, wheelParity, hsucc, h0]
      split_ifs <;> simp_all <;> omega
  by_cases heq : p₁ + 2 * p₂ = n
  · have himg : S.image Fin.val = Finset.Ico (p₁ - 1) (n - 1) := by
      ext k
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hadj_iff i.val i.isLt] at hi
        split_ifs at hi with hkn
        · rw [Finset.mem_Ico] at hi ⊢; exact ⟨hi.1, by omega⟩
        · omega
      · intro hk
        rw [Finset.mem_Ico] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        rw [hadj_iff k (by omega)]
        have hkn : k + 1 < n := by omega
        simp only [hkn, ↓reduceIte, Finset.mem_Ico]
        exact ⟨hk.1, by omega⟩
    rw [hval_card, himg, Nat.card_Ico]
    simp [heq]
    omega
  · have himg : S.image Fin.val = insert (n - 1) (Finset.Ico (p₁ - 1) (p₁ + 2 * p₂)) := by
      ext k
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hadj_iff i.val i.isLt] at hi
        split_ifs at hi with hkn
        · exact Or.inr hi
        · exact Or.inl (by have := i.isLt; omega)
      · rintro (rfl | hk)
        · refine ⟨⟨n - 1, by omega⟩, ?_, rfl⟩
          rw [hadj_iff (n - 1) (by omega)]
          have hnot : ¬ (n - 1 + 1 < n) := by omega
          simp only [hnot, ↓reduceIte]
          omega
        · rw [Finset.mem_Ico] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          rw [hadj_iff k (by omega)]
          have hkn : k + 1 < n := by omega
          simp only [hkn, ↓reduceIte, Finset.mem_Ico]
          exact hk
    have hnotmem : n - 1 ∉ Finset.Ico (p₁ - 1) (p₁ + 2 * p₂) := by
      rw [Finset.mem_Ico]
      omega
    rw [hval_card, himg, Finset.card_insert_of_notMem hnotmem, Nat.card_Ico]
    simp [heq]
    omega

private lemma wheelParity_imbalance {n p₁ p₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hp₁ : 1 ≤ p₁)
    (hbound : p₁ + 2 * p₂ ≤ n) :
    parityEdgeImbalance (wheelGraph n) (wheelParity n p₁ p₂) =
      2 * (n : ℤ) - 2 * ((p₁ + 3 * p₂ + (if p₁ + 2 * p₂ = n then 0 else 2) : ℕ) : ℤ) := by
  rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_wheelGraph hn,
    parityOddEdgeCount_wheelGraph hn, wheelParity_spoke_odd_card hbound,
    wheelParity_rim_odd_card hn hp₁ hbound]
  omega

private lemma wheelParity_cordial {n p₁ p₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hp₁ : 1 ≤ p₁)
    (hbound : p₁ + 2 * p₂ ≤ n)
    (hev : p₁ + p₂ ≤ evenPerrinCount (n + 1))
    (hodd : n - p₁ - p₂ + 1 ≤ oddPerrinCount (n + 1))
    (hoddEdge :
      let m := p₁ + 3 * p₂ + (if p₁ + 2 * p₂ = n then 0 else 2)
      2 * n ≤ 2 * m + 1 ∧ 2 * m ≤ 2 * n + 1) :
    ∃ c : Option (Fin n) → ZMod 2,
      parityEvenVertexCount c ≤ evenPerrinCount (n + 1) ∧
      parityOddVertexCount c ≤ oddPerrinCount (n + 1) ∧
      |parityEdgeImbalance (wheelGraph n) c| ≤ 1 := by
  refine ⟨wheelParity n p₁ p₂, ?_, ?_, ?_⟩
  · rwa [wheelParity_evenVertexCount hbound]
  · rwa [wheelParity_oddVertexCount hbound]
  · rw [wheelParity_imbalance hn hp₁ hbound, abs_le]; dsimp at hoddEdge; omega

/-- Every wheel graph $W_n$ with $n \ge 3$ is Perrin cordial (`arXiv:2511.00575`, Theorem 2.8). -/
theorem isPerrinCordial_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    IsPerrinCordial (SimpleGraph.wheelGraph n) := by
  have : NeZero n := ⟨by omega⟩
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_option, Fintype.card_fin]
  by_cases hn3 : n = 3
  · subst hn3
    refine wheelParity_cordial (n := 3) (p₁ := 3) (p₂ := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  by_cases hn4 : n = 4
  · subst hn4
    refine wheelParity_cordial (n := 4) (p₁ := 4) (p₂ := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hn5 : 5 ≤ n := by omega
  obtain ⟨p, k, hk_lt, hdiv⟩ : ∃ p k, k < 7 ∧ 7 * p + k = n + 1 :=
    ⟨(n + 1) / 7, (n + 1) % 7, Nat.mod_lt (n + 1) (by omega), Nat.div_add_mod (n + 1) 7⟩
  have hev_eq := evenPerrinCount_eq p k hk_lt
  have hodd_eq := oddPerrinCount_eq p k hk_lt
  rw [hdiv] at hev_eq hodd_eq
  have hstep : ∀ p₁ p₂, 1 ≤ p₁ → p₁ + 2 * p₂ ≤ n → p₁ + p₂ ≤ evenPerrinCount (n + 1) →
      n - p₁ - p₂ + 1 ≤ oddPerrinCount (n + 1) →
      p₁ + 3 * p₂ + (if p₁ + 2 * p₂ = n then 0 else 2) = n →
      ∃ c : Option (Fin n) → ZMod 2, parityEvenVertexCount c ≤ evenPerrinCount (n + 1) ∧
        parityOddVertexCount c ≤ oddPerrinCount (n + 1) ∧
        |parityEdgeImbalance (wheelGraph n) c| ≤ 1 :=
    fun p₁ p₂ hp₁ hb he ho hm ↦ wheelParity_cordial hn hp₁ hb he ho (by dsimp; omega)
  interval_cases k
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 3) (2 * p - 2) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 1) (2 * p - 1) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 2) (2 * p - 1) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 3) (2 * p - 1) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 4) (2 * p - 1) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 5) (2 * p - 1) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)
  · norm_num at hdiv hev_eq hodd_eq
    exact hstep (p + 3) (2 * p) (by omega) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega)

/-- Every wheel graph $W_n$ with $n \ge 1$ is Perrin cordial (`arXiv:2511.00575`, Theorem 2.8). -/
theorem isPerrinCordial_wheelGraph_of_pos {n : ℕ} (hn : 1 ≤ n) :
    IsPerrinCordial (SimpleGraph.wheelGraph n) := by
  by_cases hn1 : n = 1
  · subst hn1
    let c : Option (Fin 1) → ZMod 2 | none => 1 | some _ => 0
    rw [isPerrinCordial_iff_exists_parity]
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [show evenPerrinCount (Fintype.card (Option (Fin 1))) = 2 by decide]; decide
    · rw [show oddPerrinCount (Fintype.card (Option (Fin 1))) = 1 by decide]; decide
    · have hedge : ∀ (inst : Fintype (wheelGraph 1).edgeSet),
          @SimpleGraph.edgeFinset _ (wheelGraph 1) inst = {s(none, some 0)} := by
        intro inst; rw [Subsingleton.elim inst (wheelGraph 1).fintypeEdgeSet]
        ext e; induction e using Sym2.ind with | _ x y => fin_cases x <;> fin_cases y <;> decide
      rw [parityEdgeImbalance_def, parityEvenEdgeCount_def, parityOddEdgeCount_def]
      simp only [Finset.card_filter, hedge, Finset.sum_singleton]; decide
  by_cases hn2 : n = 2
  · subst hn2
    let c : Option (Fin 2) → ZMod 2 | none => 1 | some 0 => 0 | some 1 => 0
    rw [isPerrinCordial_iff_exists_parity]
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [show evenPerrinCount (Fintype.card (Option (Fin 2))) = 3 by decide]; decide
    · rw [show oddPerrinCount (Fintype.card (Option (Fin 2))) = 1 by decide]; decide
    · have hedge : ∀ (inst : Fintype (wheelGraph 2).edgeSet),
          @SimpleGraph.edgeFinset _ (wheelGraph 2) inst =
            {s(none, some 0), s(none, some 1), s(some 0, some 1)} := by
        intro inst; rw [Subsingleton.elim inst (wheelGraph 2).fintypeEdgeSet]
        ext e; induction e using Sym2.ind with | _ x y => fin_cases x <;> fin_cases y <;> decide
      have h1 : (s(none, some 0) : Sym2 (Option (Fin 2))) ∉
          ({s(none, some 1), s(some 0, some 1)} : Finset (Sym2 (Option (Fin 2)))) := by decide
      have h2 : (s(none, some 1) : Sym2 (Option (Fin 2))) ∉
          ({s(some 0, some 1)} : Finset (Sym2 (Option (Fin 2)))) := by decide
      rw [parityEdgeImbalance_def, parityEvenEdgeCount_def, parityOddEdgeCount_def]
      simp only [Finset.card_filter, hedge, Finset.sum_insert h1, Finset.sum_insert h2,
        Finset.sum_singleton]; decide
  exact isPerrinCordial_wheelGraph (by omega)

/-- The degenerate wheel graph $W_0$ (`SimpleGraph.wheelGraph 0`, on one vertex with no edges)
is Perrin cordial. -/
theorem isPerrinCordial_wheelGraph_zero : IsPerrinCordial (SimpleGraph.wheelGraph 0) := by
  let c : Option (Fin 0) → ZMod 2 := fun _ ↦ 0
  rw [isPerrinCordial_iff_exists_parity]
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [show evenPerrinCount (Fintype.card (Option (Fin 0))) = 1 by decide]; decide
  · rw [show oddPerrinCount (Fintype.card (Option (Fin 0))) = 1 by decide]; decide
  · have hedge : ∀ (inst : Fintype (wheelGraph 0).edgeSet),
        @SimpleGraph.edgeFinset _ (wheelGraph 0) inst = ∅ := by
      intro inst; rw [Subsingleton.elim inst (wheelGraph 0).fintypeEdgeSet]
      ext e; induction e using Sym2.ind with | _ x y => fin_cases x; fin_cases y; decide
    rw [parityEdgeImbalance_def, parityEvenEdgeCount_def, parityOddEdgeCount_def]
    simp only [Finset.card_filter, hedge, Finset.sum_empty]; decide

/-- Every wheel graph $W_n$ (`SimpleGraph.wheelGraph n`) is Perrin cordial for all
$n \in \mathbb{N}$ (`arXiv:2511.00575v1`, Theorem 2.8). -/
theorem isPerrinCordial_wheelGraph_all (n : ℕ) : IsPerrinCordial (SimpleGraph.wheelGraph n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isPerrinCordial_wheelGraph_zero
  · exact isPerrinCordial_wheelGraph_of_pos hn

/-! ### Friendship graphs $F_n$ (Theorem 2.11) -/

private def bladeEdge (n : ℕ) : Fin n × Fin 3 → Sym2 (Fin 1 ⊕ Σ _ : Fin n, Fin 2)
  | (i, 0) => s(.inl 0, .inr ⟨i, 0⟩)
  | (i, 1) => s(.inl 0, .inr ⟨i, 1⟩)
  | (i, 2) => s(.inr ⟨i, 0⟩, .inr ⟨i, 1⟩)

private lemma bladeEdge_injective (n : ℕ) : Function.Injective (bladeEdge n) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [bladeEdge, Sym2.eq_iff, reduceCtorEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
      zero_ne_one, one_ne_zero, and_true, false_and, or_false, and_false, true_and,
      and_self] at h <;>
    exact Prod.ext h rfl

private lemma bladeEdge_mem_edgeFinset (n : ℕ) (p : Fin n × Fin 3) :
    bladeEdge n p ∈ (friendshipGraph n).edgeFinset := by
  rcases p with ⟨i, b⟩; fin_cases b <;> simp [bladeEdge]

private lemma edgeFinset_friendshipGraph_eq (n : ℕ) :
    (friendshipGraph n).edgeFinset =
      (Finset.univ : Finset (Fin n × Fin 3)).image (bladeEdge n) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
  · rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩; exact bladeEdge_mem_edgeFinset n p
  · rw [Finset.card_image_of_injective _ (bladeEdge_injective n), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      SimpleGraph.card_edgeFinset_friendshipGraph]; omega

private lemma parityOddEdgeCount_friendshipGraph (n : ℕ)
    (c : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → ZMod 2) :
    parityOddEdgeCount (friendshipGraph n) c =
      ∑ i : Fin n,
        ((if c (.inl 0) + c (.inr ⟨i, 0⟩) = 1 then 1 else 0) +
          (if c (.inl 0) + c (.inr ⟨i, 1⟩) = 1 then 1 else 0) +
          (if c (.inr ⟨i, 0⟩) + c (.inr ⟨i, 1⟩) = 1 then 1 else 0)) := by
  classical
  rw [parityOddEdgeCount_def]
  have hedge : ∀ (inst : Fintype (friendshipGraph n).edgeSet),
      @SimpleGraph.edgeFinset _ (friendshipGraph n) inst =
        (Finset.univ : Finset (Fin n × Fin 3)).image (bladeEdge n) := by
    intro inst; rw [Subsingleton.elim inst (friendshipGraph n).fintypeEdgeSet]
    exact edgeFinset_friendshipGraph_eq n
  rw [hedge, Finset.filter_image,
    Finset.card_image_of_injective _ (bladeEdge_injective n), ← Finset.univ_product_univ,
    Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]; simp [bladeEdge, parityEdgeVal_mk, Nat.add_assoc]; rfl

/-- Every `ZMod 2` vertex parity assignment on the friendship graph $F_n$ induces an even number of
odd edges (`arXiv:2511.00575`, Theorem 2.11). -/
theorem even_parityOddEdgeCount_friendshipGraph (n : ℕ)
    (c : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → ZMod 2) :
    Even (parityOddEdgeCount (friendshipGraph n) c) := by
  rw [parityOddEdgeCount_friendshipGraph]
  refine Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) Even.zero fun i _ ↦ ?_
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    triangle_odd_count_even (c (.inl 0)) (c (.inr ⟨i, 0⟩)) (c (.inr ⟨i, 1⟩))

private def friendshipParity (n p₁ p₂ : ℕ) : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → ZMod 2
  | .inl _ => 1
  | .inr ⟨i, b⟩ =>
    if i.val < p₁ then 0
    else if i.val < p₁ + p₂ then (if b = 0 then 0 else 1)
    else 1

private lemma friendshipParity_evenVertexCount {n p₁ p₂ : ℕ} (hp : p₁ + p₂ ≤ n) :
    parityEvenVertexCount (friendshipParity n p₁ p₂) = 2 * p₁ + p₂ := by
  classical
  rw [parityEvenVertexCount_def]
  let A : Finset (Fin 1 ⊕ Σ _ : Fin n, Fin 2) :=
    (Finset.univ : Finset (Σ _ : Fin n, Fin 2)).filter (fun p ↦ p.1.val < p₁) |>.image Sum.inr
  let B : Finset (Fin 1 ⊕ Σ _ : Fin n, Fin 2) :=
    (Finset.univ : Finset (Σ _ : Fin n, Fin 2)).filter
      (fun p ↦ p₁ ≤ p.1.val ∧ p.1.val < p₁ + p₂ ∧ p.2 = 0) |>.image Sum.inr
  have hS : (Finset.univ : Finset (Fin 1 ⊕ Σ _ : Fin n, Fin 2)).filter
      (fun x ↦ friendshipParity n p₁ p₂ x = 0) = A ∪ B := by
    dsimp only [A, B]; ext x
    cases x with
    | inl u =>
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, reduceCtorEq,
        and_false, exists_false, or_self, iff_false, friendshipParity]
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
    | inr p =>
      rcases p with ⟨i, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Sum.inr.injEq, exists_eq_right]
      dsimp only [friendshipParity]; split_ifs <;> simp_all
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; rintro _ hxA hxB
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    rcases hxA with ⟨p, hp1, rfl⟩; rcases hxB with ⟨q, hq, heq⟩
    have hpq : p = q := Sum.inr.inj heq.symm; subst hpq; omega
  have hA : A.card = 2 * p₁ := by
    dsimp only [A]; rw [Finset.card_image_of_injective _ Sum.inr_injective]
    let g : Fin p₁ × Fin 2 → Σ _ : Fin n, Fin 2 := fun j ↦ ⟨⟨j.1.val, by omega⟩, j.2⟩
    have hg : Function.Injective g := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
      rcases Sigma.mk.inj_iff.mp hab with ⟨ha, hb⟩
      have ha' : a₁ = a₂ := Fin.ext (by simpa [g] using congrArg Fin.val ha)
      subst ha'; exact Prod.ext rfl (eq_of_heq hb)
    have himg : (Finset.univ : Finset (Σ _ : Fin n, Fin 2)).filter (fun p ↦ p.1.val < p₁) =
        Finset.univ.image g := by
      ext ⟨i, b⟩
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, b, rfl⟩, fun ⟨a, b', heq⟩ ↦ ?_⟩
      rcases Sigma.mk.inj_iff.mp heq with ⟨ha, _⟩
      have hival : a.val = i.val := congrArg Fin.val ha; omega
    rw [himg, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; omega
  have hB : B.card = p₂ := by
    dsimp only [B]; rw [Finset.card_image_of_injective _ Sum.inr_injective]
    let f : Fin p₂ → Σ _ : Fin n, Fin 2 := fun j ↦ ⟨⟨p₁ + j.1, by omega⟩, 0⟩
    have hf : Function.Injective f := fun a b hab ↦ Fin.ext (by
      have hval := congrArg (fun p : Σ _ : Fin n, Fin 2 ↦ p.1.val) hab
      dsimp [f] at hval; omega)
    have himg : (Finset.univ : Finset (Σ _ : Fin n, Fin 2)).filter
        (fun p ↦ p₁ ≤ p.1.val ∧ p.1.val < p₁ + p₂ ∧ p.2 = 0) = Finset.univ.image f := by
      ext ⟨i, b⟩
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hi1, hi2, h0⟩ ↦ ⟨⟨i.val - p₁, by omega⟩,
          Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq h0.symm)⟩, fun ⟨j, heq⟩ ↦ ?_⟩
      rcases Sigma.mk.inj_iff.mp heq with ⟨hi, hb⟩
      have hb' : (0 : Fin 2) = b := eq_of_heq hb; subst hb'
      have hival : p₁ + j.val = i.val := congrArg Fin.val hi
      exact ⟨by omega, by omega, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  rw [hS, Finset.card_union_of_disjoint hdisj, hA, hB]

private lemma friendshipParity_oddVertexCount {n p₁ p₂ : ℕ} (hp : p₁ + p₂ ≤ n) :
    parityOddVertexCount (friendshipParity n p₁ p₂) = 2 * n - 2 * p₁ - p₂ + 1 := by
  have hsum := parityEvenVertexCount_add_parityOddVertexCount (friendshipParity n p₁ p₂)
  rw [friendshipParity_evenVertexCount hp, SimpleGraph.card_friendshipGraph_verts] at hsum; omega

private lemma friendshipParity_oddEdgeCount {n p₁ p₂ : ℕ} (hp : p₁ + p₂ ≤ n) :
    parityOddEdgeCount (friendshipGraph n) (friendshipParity n p₁ p₂) = 2 * (p₁ + p₂) := by
  rw [parityOddEdgeCount_friendshipGraph]
  have hterm : ∀ i : Fin n,
      ((if friendshipParity n p₁ p₂ (.inl 0) + friendshipParity n p₁ p₂ (.inr ⟨i, 0⟩) = 1
          then 1 else 0) +
        (if friendshipParity n p₁ p₂ (.inl 0) + friendshipParity n p₁ p₂ (.inr ⟨i, 1⟩) = 1
          then 1 else 0) +
        (if friendshipParity n p₁ p₂ (.inr ⟨i, 0⟩) + friendshipParity n p₁ p₂ (.inr ⟨i, 1⟩) = 1
          then 1 else 0)) =
      if i.val < p₁ + p₂ then 2 else 0 := by
    intro i; simp only [friendshipParity]; split_ifs <;> simp_all; omega
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have himg : ((Finset.univ : Finset (Fin n)).filter (fun i ↦ i.val < p₁ + p₂)).image Fin.val =
      Finset.range (p₁ + p₂) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]; omega

private lemma graphEdgeCount_friendshipGraph (n : ℕ) :
    graphEdgeCount (friendshipGraph n) = 3 * n := by
  classical
  rw [graphEdgeCount_def]; convert SimpleGraph.card_edgeFinset_friendshipGraph n

/-- The friendship graph $F_n$ (`SimpleGraph.friendshipGraph n`) is Perrin cordial if and only if
$n \not\equiv 2 \pmod 4$ (`arXiv:2511.00575`, Theorem 2.11). -/
theorem isPerrinCordial_friendshipGraph_iff (n : ℕ) :
    IsPerrinCordial (SimpleGraph.friendshipGraph n) ↔ n % 4 ≠ 2 := by
  rw [isPerrinCordial_iff_exists_parity, SimpleGraph.card_friendshipGraph_verts]
  constructor
  · rintro ⟨c, _, _, himb⟩ hmod
    have heven := even_parityOddEdgeCount_friendshipGraph n c
    rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_friendshipGraph, abs_le] at himb
    rcases heven with ⟨k, hk⟩
    obtain ⟨m, hm⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
    subst hm; rw [hk] at himb; push_cast at himb; omega
  · intro hmod
    obtain ⟨m, r28, hr28, hn_div⟩ : ∃ m r28, r28 < 28 ∧ 28 * m + r28 = n :=
      ⟨n / 28, n % 28, Nat.mod_lt n (by omega), Nat.div_add_mod n 28⟩
    have hev_eq :=
      evenPerrinCount_eq ((2 * n + 1) / 7) ((2 * n + 1) % 7) (Nat.mod_lt _ (by omega))
    rw [Nat.div_add_mod] at hev_eq
    have hsum_eo := evenPerrinCount_add_oddPerrinCount (2 * n + 1)
    let S := (3 * n + 1) / 4
    let E := evenPerrinCount (2 * n + 1)
    let T := min E (2 * S)
    let p₁ := T - S
    let p₂ := 2 * S - T
    have hST : S ≤ T ∧ T ≤ 2 * S ∧ S ≤ n ∧ E - 1 ≤ T ∧ T ≤ E := by
      dsimp [S, T, E] at hev_eq ⊢
      split_ifs at hev_eq <;> interval_cases r28 <;> omega
    have hp : p₁ + p₂ ≤ n := by dsimp [p₁, p₂]; omega
    refine ⟨friendshipParity n p₁ p₂, ?_, ?_, ?_⟩
    · rw [friendshipParity_evenVertexCount hp]; dsimp [p₁, p₂, E] at hST ⊢; omega
    · rw [friendshipParity_oddVertexCount hp]; dsimp [p₁, p₂, E] at hST ⊢; omega
    · rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_friendshipGraph,
        friendshipParity_oddEdgeCount hp, abs_le]
      dsimp [p₁, p₂, S] at hST ⊢; omega

end Papers.arxiv_2511_00575
