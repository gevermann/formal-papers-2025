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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete, Complete Bipartite, and Star Graphs

Formalization of the Perrin cordiality results for complete graphs $K_n$, complete bipartite
graphs $K_{m,n}$, and star graphs $S_n$ from Mitra and Bhoumik (`arXiv:2511.00575v1`, Section 2).

## Main declarations

- `top_edgeImbalance`: exact edge-label imbalance
  $2(\varepsilon_0 - \varepsilon_1) = (2E - |V|)^2 - |V|$ on $K_{|V|}$.
- `isPerrinCordial_top_51`, `isPerrinCordial_top_of_mem`, `not_theorem_2_4_iff`,
  `isPerrinCordial_top_iff`: exact classification of Perrin cordial complete graphs $K_n$ for
  $n \ge 1$ and refutation of the incomplete list in Theorem 2.4 (`main.tex`, Theorem 2.4,
  lines 385–387).
- `completeBipartiteGraph_edgeImbalance`: edge-label imbalance
  $\varepsilon_0 - \varepsilon_1 = (m - 2p_1)(n - 2p_2)$ on $K_{m,n}$ (`main.tex`, Equation (1),
  lines 398–400).
- `isPerrinCordial_completeBipartiteGraph_of_even_right`,
  `isPerrinCordial_completeBipartiteGraph_of_even_left`,
  `isPerrinCordial_completeBipartiteGraph_of_even_of_le`: Perrin cordiality of $K_{m,n}$ when one
  part has even size (`main.tex`, lines 401–402).
- `isPerrinCordial_completeBipartiteGraph_iff_of_odd_right`: sharp iff $m \le 6n + 26$ and
  $m \ne 6n + 22$ for $K_{m,n}$ when $m$ is even and $n$ is odd (`main.tex`, Theorem 2.5,
  lines 404–406).
- `isPerrinCordial_completeBipartiteGraph_iff_of_odd_odd`,
  `isPerrinCordial_completeBipartiteGraph_of_odd_odd`: exact 7-residue upper bound on $m + n$
  for Perrin cordiality of $K_{m,n}$ when both $m$ and $n$ are odd (`main.tex`, Theorem 2.6,
  lines 425–438).
- `not_isPerrinCordial_starGraph_28`, `isPerrinCordial_starGraph_25`,
  `isPerrinCordial_starGraph_of_mem`, `isPerrinCordial_starGraph_on_starGraph_of_mem`,
  `not_isPerrinCordial_on_starGraph_28`, `isPerrinCordial_on_starGraph_25`, `not_corollary_2_7`,
  `isPerrinCordial_starGraph_iff`, `isPerrinCordial_starGraph_on_starGraph_iff`,
  `isPerrinCordial_starGraph_of_mem_repaired`,
  `isPerrinCordial_starGraph_on_starGraph_of_mem_repaired`: exact classification of Perrin cordial
  star graphs $S_n \cong K_{1,n}$ ($n \le 33$ with $n \ne 28$, or $n \in \{37, 39\}$), refutation of
  Corollary 2.7, and repaired Corollary 2.7 for $n \in \{1, \dots, 32\} \setminus \{28\}$
  (`main.tex`, Corollary 2.7, lines 460–462).

## Formalization Notes

- Theorem 2.4 (`main.tex`, lines 385–387, `arXiv:2511.00575v1`) omits $n = 51$, where
  $51 = 7 \cdot 7 + 2$ gives $22$ even and $29$ odd labels with
  $\binom{22}{2} + \binom{29}{2} = 637$ and $22 \cdot 29 = 638$.
- Corollary 2.7 (`main.tex`, lines 460–462, `arXiv:2511.00575v1`) states that $S_n$ is Perrin
  cordial for all $n \in \{1, \dots, 32\} \setminus \{25\}$, overlooking $n = 28 = 6(1) + 22$ from
  Theorem 2.5 ($S_{28} \cong K_{1,28}$ has $\mathrm{evenPerrinCount}(29) = 13 < 14$, forcing
  $|\varepsilon_0 - \varepsilon_1| \ge 2$) while unnecessarily excluding $n = 25$
  ($1 + 25 = 26 \equiv 5 \pmod 7 \le 40$); the exact set of Perrin cordial star graphs for $n \ge 1$
  is $\{1, \dots, 33\} \setminus \{28\} \cup \{37, 39\}$.
- Preceding Equation (1) (`main.tex`, line 396, `arXiv:2511.00575v1`), $\varepsilon_1$ is written
  as $p_1(n - p_2) + p_1(n - p_2)$ instead of $p_1(n - p_2) + (m - p_1)p_2$; Equation (1) itself is
  unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2511_00575

open SimpleGraph

/-! ### Parity-assignment and counting helpers -/

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz : z.val < 2 := ZMod.val_lt z
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [← (ZMod.val_injective 2).eq_iff, ← (ZMod.val_injective 2).eq_iff, h0, h1]; omega

private lemma zmod_two_eq_one_iff_ne_zero (z : ZMod 2) : z = 1 ↔ ¬ z = 0 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> simp

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) :
    a + b = 0 ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod_two_add_eq_one_iff (a b : ZMod 2) :
    a + b = 1 ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

private lemma parityEvenVertexCount_eq_card {V : Type*} [Fintype V] (c : V → ZMod 2) :
    parityEvenVertexCount c = (Finset.univ.filter (fun v ↦ c v = 0)).card := by
  change (Finset.univ.filter (fun v ↦ c v = 0)).card = _; congr 1

private lemma parityOddVertexCount_eq_card {V : Type*} [Fintype V] (c : V → ZMod 2) :
    parityOddVertexCount c = (Finset.univ.filter (fun v ↦ c v = 1)).card := by
  change (Finset.univ.filter (fun v ↦ c v = 1)).card = _; congr 1

private lemma parityEdgeImbalance_eq_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : V → ZMod 2) :
    parityEdgeImbalance G c = (parityEvenEdgeCount G c : ℤ) - (parityOddEdgeCount G c : ℤ) := rfl

private lemma card_prod_add_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ZMod 2) (g : β → ZMod 2) :
    by classical exact (Finset.univ.filter (fun q : α × β ↦ f q.1 + g q.2 = 0)).card =
      (Finset.univ.filter (fun a ↦ f a = 0)).card * (Finset.univ.filter (fun b ↦ g b = 0)).card +
        (Finset.univ.filter (fun a ↦ f a = 1)).card *
          (Finset.univ.filter (fun b ↦ g b = 1)).card := by
  classical
  let A0 := Finset.univ.filter (fun a ↦ f a = 0); let A1 := Finset.univ.filter (fun a ↦ f a = 1)
  let B0 := Finset.univ.filter (fun b ↦ g b = 0); let B1 := Finset.univ.filter (fun b ↦ g b = 1)
  have hsplit :
      Finset.univ.filter (fun q : α × β ↦ f q.1 + g q.2 = 0) = (A0 ×ˢ B0) ∪ (A1 ×ˢ B1) := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_two_add_eq_zero_iff,
      Finset.mem_union, Finset.mem_product, A0, A1, B0, B1]
  have hdisj : Disjoint (A0 ×ˢ B0) (A1 ×ˢ B1) := by
    rw [Finset.disjoint_left]; intro ⟨a, _⟩ h1 h2
    simp only [Finset.mem_product, A0, A1, Finset.mem_filter] at h1 h2
    rw [h1.1.2] at h2; exact one_ne_zero h2.1.2.symm
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

private lemma card_prod_add_eq_one {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ZMod 2) (g : β → ZMod 2) :
    by classical exact (Finset.univ.filter (fun q : α × β ↦ f q.1 + g q.2 = 1)).card =
      (Finset.univ.filter (fun a ↦ f a = 0)).card * (Finset.univ.filter (fun b ↦ g b = 1)).card +
        (Finset.univ.filter (fun a ↦ f a = 1)).card *
          (Finset.univ.filter (fun b ↦ g b = 0)).card := by
  classical
  let A0 := Finset.univ.filter (fun a ↦ f a = 0); let A1 := Finset.univ.filter (fun a ↦ f a = 1)
  let B0 := Finset.univ.filter (fun b ↦ g b = 0); let B1 := Finset.univ.filter (fun b ↦ g b = 1)
  have hsplit :
      Finset.univ.filter (fun q : α × β ↦ f q.1 + g q.2 = 1) = (A0 ×ˢ B1) ∪ (A1 ×ˢ B0) := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_two_add_eq_one_iff,
      Finset.mem_union, Finset.mem_product, A0, A1, B0, B1]
  have hdisj : Disjoint (A0 ×ˢ B1) (A1 ×ˢ B0) := by
    rw [Finset.disjoint_left]; intro ⟨a, _⟩ h1 h2
    simp only [Finset.mem_product, A0, A1, Finset.mem_filter] at h1 h2
    rw [h1.1.2] at h2; exact one_ne_zero h2.1.2.symm
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

private lemma card_fin_lt_eq {n E : ℕ} (hE : E ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < E)).card = E := by
  refine (Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range E)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    exact hi
  · intro _ _ _ _ h; exact Fin.ext h
  · intro x hx; simp only [Finset.mem_range] at hx
    exact ⟨⟨x, Nat.lt_of_lt_of_le hx hE⟩, by simp [hx], rfl⟩

private lemma exists_fin_parity_assignment {n E : ℕ} (hE : E ≤ n) :
    ∃ c : Fin n → ZMod 2, parityEvenVertexCount c = E ∧ parityOddVertexCount c = n - E := by
  let c : Fin n → ZMod 2 := fun i ↦ if i.val < E then 0 else 1
  have hev : parityEvenVertexCount c = E := by
    rw [parityEvenVertexCount_eq_card]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ c i = 0) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < E) := by
      ext i; simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff,
        one_ne_zero, imp_false, not_not]
    rw [hfilt, card_fin_lt_eq hE]
  have hsum := parityEvenVertexCount_add_parityOddVertexCount c
  rw [Fintype.card_fin, hev] at hsum; exact ⟨c, hev, by omega⟩

private def completeBipartiteGraphSwapIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

private lemma evenPerrinCount_le_add_four (p r : ℕ) (hr : r < 7) :
    evenPerrinCount (7 * p + r) ≤ 3 * p + 4 := by
  rw [evenPerrinCount_eq p r hr]; split_ifs <;> omega

private lemma half_le_oddPerrinCount_add (m n : ℕ) :
    n / 2 ≤ oddPerrinCount (m + n) := by
  have h := oddPerrinCount_eq ((m + n) / 7) ((m + n) % 7) (Nat.mod_lt (m + n) (by omega))
  have hdiv : 7 * ((m + n) / 7) + (m + n) % 7 = m + n := Nat.div_add_mod (m + n) 7
  rw [hdiv] at h; split_ifs at h <;> omega

/-! ### Complete graphs $K_n$ -/

private lemma two_mul_card_edgeFinset_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Sym2 V → Prop) :
    by classical exact 2 * (G.edgeFinset.filter P).card =
      (Finset.univ.filter (fun q : V × V ↦ G.Adj q.1 q.2 ∧ P s(q.1, q.2))).card := by
  classical
  let E := G.edgeFinset.filter P
  let S := Finset.univ.filter (fun q : V × V ↦ G.Adj q.1 q.2 ∧ P s(q.1, q.2))
  have hfib : ∀ e ∈ E, (S.filter (fun q : V × V ↦ s(q.1, q.2) = e)).card = 2 := by
    intro e he; simp only [E, Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj he.1
      have hset : S.filter (fun q : V × V ↦ s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨he.1, he.2⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨he.1.symm, by simpa [Sym2.eq_swap] using he.2⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
  have hdisj :
      (E : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ S.filter (fun q : V × V ↦ s(q.1, q.2) = e)) := by
    intro e₁ _ e₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2; simp only [Finset.mem_filter] at hq1 hq2; exact hne (hq1.2.symm.trans hq2.2)
  have hunion : E.biUnion (fun e ↦ S.filter (fun q : V × V ↦ s(q.1, q.2) = e)) = S := by
    ext q; simp only [E, S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_edgeFinset]
    exact ⟨fun ⟨_, _, hq, _⟩ ↦ hq, fun hq ↦ ⟨s(q.1, q.2), hq, hq, rfl⟩⟩
  calc 2 * (G.edgeFinset.filter P).card = ∑ e ∈ E, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ E, (S.filter (fun q : V × V ↦ s(q.1, q.2) = e)).card :=
        (Finset.sum_congr rfl hfib).symm
    _ = (E.biUnion (fun e ↦ S.filter (fun q : V × V ↦ s(q.1, q.2) = e))).card :=
        (Finset.card_biUnion hdisj).symm
    _ = S.card := by rw [hunion]

private lemma two_mul_parityEvenEdgeCount_eq_card_pairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : V → ZMod 2) :
    2 * parityEvenEdgeCount G c =
      by classical exact
        (Finset.univ.filter (fun q : V × V ↦ G.Adj q.1 q.2 ∧ c q.1 + c q.2 = 0)).card := by
  rw [parityEvenEdgeCount_def]
  convert two_mul_card_edgeFinset_filter G (fun e ↦ parityEdgeVal c e = 0)
  exact (parityEdgeVal_mk c _ _).symm

private lemma two_mul_parityOddEdgeCount_eq_card_pairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : V → ZMod 2) :
    2 * parityOddEdgeCount G c =
      by classical exact
        (Finset.univ.filter (fun q : V × V ↦ G.Adj q.1 q.2 ∧ c q.1 + c q.2 = 1)).card := by
  rw [parityOddEdgeCount_def]
  convert two_mul_card_edgeFinset_filter G (fun e ↦ parityEdgeVal c e = 1)
  exact (parityEdgeVal_mk c _ _).symm

/-- Exact edge-label imbalance identity $2(\varepsilon_0 - \varepsilon_1) = (2E - |V|)^2 - |V|$ for
a `ZMod 2` vertex parity assignment on a finite complete graph with `E` even-labeled vertices. -/
theorem top_edgeImbalance {V : Type*} [Fintype V] (c : V → ZMod 2) :
    2 * parityEdgeImbalance (⊤ : SimpleGraph V) c =
      (2 * (parityEvenVertexCount c : ℤ) - (Fintype.card V : ℤ)) ^ 2 - (Fintype.card V : ℤ) := by
  classical
  have hE : (Finset.univ.filter (fun v : V ↦ c v = 0)).card = parityEvenVertexCount c :=
    (parityEvenVertexCount_eq_card c).symm
  have hO : (Finset.univ.filter (fun v : V ↦ c v = 1)).card = parityOddVertexCount c :=
    (parityOddVertexCount_eq_card c).symm
  have hEO := parityEvenVertexCount_add_parityOddVertexCount c
  have hev_pair : 2 * parityEvenEdgeCount (⊤ : SimpleGraph V) c + Fintype.card V =
      parityEvenVertexCount c * parityEvenVertexCount c +
        parityOddVertexCount c * parityOddVertexCount c := by
    have hconv : 2 * parityEvenEdgeCount (⊤ : SimpleGraph V) c =
        (Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ c q.1 + c q.2 = 0)).card := by
      convert two_mul_parityEvenEdgeCount_eq_card_pairs (⊤ : SimpleGraph V) c
    have hdiag : (Finset.univ.filter (fun q : V × V ↦ ¬ q.1 ≠ q.2 ∧ c q.1 + c q.2 = 0)).card =
        Fintype.card V := by
      refine (Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_).trans Finset.card_univ
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (h : u₁ = u₂)
        simp only [Finset.mem_filter, not_not] at h1 h2
        exact Prod.ext h (h1.2.1.symm.trans (h.symm ▸ h2.2.1))
      · intro v _
        have hvv : c v + c v = 0 := by
          rcases zmod_two_eq_zero_or_one (c v) with h | h <;> (rw [h]; decide)
        exact ⟨(v, v), by simp [hvv], rfl⟩
    have htot := card_prod_add_eq_zero c c; rw [hE, hO] at htot
    have hpart : (Finset.univ.filter (fun q : V × V ↦ c q.1 + c q.2 = 0)).card =
        (Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ c q.1 + c q.2 = 0)).card +
          (Finset.univ.filter (fun q : V × V ↦ ¬ q.1 ≠ q.2 ∧ c q.1 + c q.2 = 0)).card := by
      rw [← Finset.card_filter_add_card_filter_not (p := fun q : V × V ↦ q.1 ≠ q.2)]
      congr 1 <;> congr 1 <;> ext q <;> simp [and_comm]
    omega
  have hodd_pair : 2 * parityOddEdgeCount (⊤ : SimpleGraph V) c =
      2 * (parityEvenVertexCount c * parityOddVertexCount c) := by
    have hconv : 2 * parityOddEdgeCount (⊤ : SimpleGraph V) c =
        (Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ c q.1 + c q.2 = 1)).card := by
      convert two_mul_parityOddEdgeCount_eq_card_pairs (⊤ : SimpleGraph V) c
    have hfilt : Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ c q.1 + c q.2 = 1) =
        Finset.univ.filter (fun q : V × V ↦ c q.1 + c q.2 = 1) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hsum rfl
      rcases zmod_two_eq_zero_or_one (c u) with h | h <;>
        (rw [h] at hsum; exact absurd hsum (by decide))
    have htot := card_prod_add_eq_one c c
    rw [hE, hO, mul_comm (parityOddVertexCount c)] at htot; rw [hconv, hfilt, htot, two_mul]
  rw [← sq, ← sq] at hev_pair
  have hev_z : 2 * (parityEvenEdgeCount (⊤ : SimpleGraph V) c : ℤ) + (Fintype.card V : ℤ) =
      (parityEvenVertexCount c : ℤ) ^ 2 + (parityOddVertexCount c : ℤ) ^ 2 := by
    exact_mod_cast hev_pair
  have hodd_z : 2 * (parityOddEdgeCount (⊤ : SimpleGraph V) c : ℤ) =
      2 * ((parityEvenVertexCount c : ℤ) * (parityOddVertexCount c : ℤ)) := by
    exact_mod_cast hodd_pair
  have hEOz : (parityEvenVertexCount c : ℤ) + (parityOddVertexCount c : ℤ) =
      (Fintype.card V : ℤ) := by exact_mod_cast hEO
  rw [parityEdgeImbalance_eq_sub, mul_sub]
  have hOeq : (parityOddVertexCount c : ℤ) =
      (Fintype.card V : ℤ) - (parityEvenVertexCount c : ℤ) := by omega
  rw [hOeq] at hev_z hodd_z
  linarith [show ((Fintype.card V : ℤ) - (parityEvenVertexCount c : ℤ)) ^ 2 +
      (parityEvenVertexCount c : ℤ) ^ 2 -
      2 * ((parityEvenVertexCount c : ℤ) * ((Fintype.card V : ℤ) - (parityEvenVertexCount c : ℤ))) =
      (2 * (parityEvenVertexCount c : ℤ) - (Fintype.card V : ℤ)) ^ 2 by ring]

private lemma isPerrinCordial_top_iff_exists_even (n : ℕ) :
    IsPerrinCordial (⊤ : SimpleGraph (Fin n)) ↔
      ∃ E ≤ n, E ≤ evenPerrinCount n ∧ n - E ≤ oddPerrinCount n ∧
        -2 ≤ (2 * (E : ℤ) - (n : ℤ)) ^ 2 - (n : ℤ) ∧
        (2 * (E : ℤ) - (n : ℤ)) ^ 2 - (n : ℤ) ≤ 2 := by
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_fin]
  constructor
  · rintro ⟨c, h0, h1, himb⟩
    have hsum := parityEvenVertexCount_add_parityOddVertexCount c; rw [Fintype.card_fin] at hsum
    have h2imb := top_edgeImbalance c; rw [Fintype.card_fin] at h2imb
    refine ⟨parityEvenVertexCount c, by omega, h0, by omega, ?_, ?_⟩
    · have : -1 ≤ parityEdgeImbalance (⊤ : SimpleGraph (Fin n)) c := (abs_le.mp himb).1; omega
    · have : parityEdgeImbalance (⊤ : SimpleGraph (Fin n)) c ≤ 1 := (abs_le.mp himb).2; omega
  · rintro ⟨E, hEn, hE0, hE1, hlow, hhigh⟩
    rcases exists_fin_parity_assignment hEn with ⟨c, hev, hodd⟩
    refine ⟨c, by rwa [hev], by rwa [hodd], ?_⟩
    have h2imb := top_edgeImbalance c; rw [Fintype.card_fin, hev] at h2imb
    rw [abs_le]; constructor <;> omega

private def TopCordialClosedForm (n : ℕ) : Prop :=
  let p := n / 7; let r := n % 7
  let ev := 3 * p + (if r ≤ 1 then 1 else if r = 2 then 2 else if r ≤ 4 then 3 else 4)
  let od := 4 * p + (if r = 0 then 0 else if r ≤ 3 then 1 else if r ≤ 5 then 2 else 3)
  ∃ E ∈ Finset.Ico (n / 2 - 6) (n / 2 + 8), E ≤ n ∧ E ≤ ev ∧ n - E ≤ od ∧
    -2 ≤ (2 * (E : ℤ) - (n : ℤ)) ^ 2 - (n : ℤ) ∧ (2 * (E : ℤ) - (n : ℤ)) ^ 2 - (n : ℤ) ≤ 2

private instance decidableTopCordialClosedForm (n : ℕ) : Decidable (TopCordialClosedForm n) :=
  inferInstanceAs (Decidable (∃ E ∈ Finset.Ico (n / 2 - 6) (n / 2 + 8), _))

private lemma isPerrinCordial_top_iff_closedForm {n : ℕ} (hn : n ≤ 146) :
    IsPerrinCordial (⊤ : SimpleGraph (Fin n)) ↔ TopCordialClosedForm n := by
  have hev := evenPerrinCount_eq (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  have hodd := oddPerrinCount_eq (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  have hdiv : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
  rw [hdiv] at hev hodd; rw [isPerrinCordial_top_iff_exists_even, hev, hodd]
  unfold TopCordialClosedForm; simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨E, hEn, h1, h2, h3, h4⟩
    have hsq : (2 * (E : ℤ) - (n : ℤ)) ^ 2 ≤ 148 := by omega
    have hb1 : -12 ≤ 2 * (E : ℤ) - (n : ℤ) := by nlinarith
    have hb2 : 2 * (E : ℤ) - (n : ℤ) ≤ 12 := by nlinarith
    exact ⟨E, ⟨by omega, by omega⟩, hEn, h1, h2, h3, h4⟩
  · rintro ⟨E, _, hEn, h1, h2, h3, h4⟩; exact ⟨E, hEn, h1, h2, h3, h4⟩

private lemma not_isPerrinCordial_top_of_ge {n : ℕ} (hn : 147 ≤ n) :
    ¬ IsPerrinCordial (⊤ : SimpleGraph (Fin n)) := by
  rw [isPerrinCordial_top_iff_exists_even]
  rintro ⟨E, _, hE0, _, _, hhigh⟩
  have hev := evenPerrinCount_le_add_four (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  have hdiv : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
  rw [hdiv] at hev
  have hp : 21 ≤ n / 7 := by omega
  have hdiff : (n / 7 : ℤ) - 8 ≤ (n : ℤ) - 2 * (E : ℤ) := by omega
  have hsq : ((n / 7 : ℤ) - 8) ^ 2 ≤ (2 * (E : ℤ) - (n : ℤ)) ^ 2 := by nlinarith
  have hdom : (n : ℤ) + 2 < ((n / 7 : ℤ) - 8) ^ 2 := by nlinarith
  omega

/-- The complete graph $K_{51}$ is Perrin cordial (using $22$ even and $29$ odd Perrin labels). -/
theorem isPerrinCordial_top_51 : IsPerrinCordial (⊤ : SimpleGraph (Fin 51)) := by
  rw [isPerrinCordial_top_iff_closedForm (by omega)]; decide

/-- Sufficiency half of Theorem 2.4 (`arXiv:2511.00575v1`): every complete graph $K_n$ with
$n \in \{1, 2, 3, 4, 6, 36, 49, 62, 64, 66, 79, 81, 83\}$ is Perrin cordial. -/
theorem isPerrinCordial_top_of_mem {n : ℕ}
    (hn : n ∈ ({1, 2, 3, 4, 6, 36, 49, 62, 64, 66, 79, 81, 83} : Finset ℕ)) :
    IsPerrinCordial (⊤ : SimpleGraph (Fin n)) := by
  rw [isPerrinCordial_top_iff_closedForm (by fin_cases hn <;> omega)]
  fin_cases hn <;> decide

/-- Refutation of the exact classification stated in Theorem 2.4 (`arXiv:2511.00575v1`),
witnessed by $n = 51$ (`isPerrinCordial_top_51`). -/
theorem not_theorem_2_4_iff :
    ¬ (∀ n : ℕ, 1 ≤ n → (IsPerrinCordial (⊤ : SimpleGraph (Fin n)) ↔
      n ∈ ({1, 2, 3, 4, 6, 36, 49, 62, 64, 66, 79, 81, 83} : Finset ℕ))) := fun h ↦
  absurd ((h 51 (by omega)).mp isPerrinCordial_top_51) (by decide)

/-- Standing-hypothesis non-vacuity witness for Theorem 2.4 (`1 ≤ n`). -/
theorem exists_top_pos_witness :
    ∃ n : ℕ, 1 ≤ n ∧ IsPerrinCordial (⊤ : SimpleGraph (Fin n)) :=
  ⟨51, by omega, isPerrinCordial_top_51⟩

/-- For $n \ge 1$, the complete graph $K_n$ is Perrin cordial if and only if
$n \in \{1, 2, 3, 4, 6, 36, 49, 51, 62, 64, 66, 79, 81, 83\}$. -/
theorem isPerrinCordial_top_iff {n : ℕ} (hn : 1 ≤ n) :
    IsPerrinCordial (⊤ : SimpleGraph (Fin n)) ↔
      n ∈ ({1, 2, 3, 4, 6, 36, 49, 51, 62, 64, 66, 79, 81, 83} : Finset ℕ) := by
  by_cases h147 : 147 ≤ n
  · exact ⟨fun h ↦ absurd h (not_isPerrinCordial_top_of_ge h147),
      fun hmem ↦ by fin_cases hmem <;> omega⟩
  · rw [isPerrinCordial_top_iff_closedForm (by omega)]
    by_cases h83 : n ≤ 83
    · have hfin1 : ∀ k ∈ Finset.Icc 1 83, TopCordialClosedForm k ↔
          k ∈ ({1, 2, 3, 4, 6, 36, 49, 51, 62, 64, 66, 79, 81, 83} : Finset ℕ) := by decide
      exact hfin1 n (Finset.mem_Icc.mpr ⟨hn, h83⟩)
    · have hfin2 : ∀ k ∈ Finset.Icc 84 146, TopCordialClosedForm k ↔
          k ∈ ({1, 2, 3, 4, 6, 36, 49, 51, 62, 64, 66, 79, 81, 83} : Finset ℕ) := by decide
      exact hfin2 n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-! ### Complete bipartite graphs $K_{m,n}$ -/

private def bipPairToEdge (V₁ V₂ : Type*) (q : V₁ × V₂) : Sym2 (V₁ ⊕ V₂) :=
  s(.inl q.1, .inr q.2)

private lemma bipPairToEdge_injective (V₁ V₂ : Type*) :
    Function.Injective (bipPairToEdge V₁ V₂) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  simp only [bipPairToEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    and_false, or_false] at h
  exact Prod.ext h.1 h.2

private lemma card_bip_edges_eq_card_pairs {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (P : Sym2 (V₁ ⊕ V₂) → Prop) :
    by classical exact ((completeBipartiteGraph V₁ V₂).edgeFinset.filter P).card =
      (Finset.univ.filter (fun q : V₁ × V₂ ↦ P (bipPairToEdge V₁ V₂ q))).card := by
  classical
  symm
  refine Finset.card_bij (fun q _ ↦ bipPairToEdge V₁ V₂ q) ?_ ?_ ?_
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset] at hq ⊢
    exact ⟨by simp [bipPairToEdge], hq⟩
  · intro _ _ _ _ h; exact bipPairToEdge_injective V₁ V₂ h
  · intro e he; simp only [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      cases a with
      | inl u =>
        cases b with
        | inl _ => simp at he
        | inr v =>
          refine ⟨(u, v), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact he.2
      | inr v =>
        cases b with
        | inl u =>
          refine ⟨(u, v), ?_, by simp [bipPairToEdge, Sym2.eq_swap]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [bipPairToEdge, Sym2.eq_swap] using he.2
        | inr _ => simp at he

private lemma parityEvenEdgeCount_bip_eq_card_pairs {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (c : V₁ ⊕ V₂ → ZMod 2) :
    parityEvenEdgeCount (completeBipartiteGraph V₁ V₂) c =
      by classical exact
        (Finset.univ.filter (fun q : V₁ × V₂ ↦ c (.inl q.1) + c (.inr q.2) = 0)).card := by
  rw [parityEvenEdgeCount_def]
  convert card_bip_edges_eq_card_pairs (fun e ↦ parityEdgeVal c e = 0)
  exact (parityEdgeVal_mk c _ _).symm

private lemma parityOddEdgeCount_bip_eq_card_pairs {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (c : V₁ ⊕ V₂ → ZMod 2) :
    parityOddEdgeCount (completeBipartiteGraph V₁ V₂) c =
      by classical exact
        (Finset.univ.filter (fun q : V₁ × V₂ ↦ c (.inl q.1) + c (.inr q.2) = 1)).card := by
  rw [parityOddEdgeCount_def]
  convert card_bip_edges_eq_card_pairs (fun e ↦ parityEdgeVal c e = 1)
  exact (parityEdgeVal_mk c _ _).symm

private lemma card_sum_filter_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (P : V₁ ⊕ V₂ → Prop) :
    by classical exact (Finset.univ.filter P).card =
      (Finset.univ.filter (fun i : V₁ ↦ P (.inl i))).card +
        (Finset.univ.filter (fun j : V₂ ↦ P (.inr j))).card := by
  classical
  have hcomp : (Finset.univ.filter P).filter (fun x : V₁ ⊕ V₂ ↦ ¬ x.isLeft) =
      (Finset.univ.filter P).filter (fun x : V₁ ⊕ V₂ ↦ x.isRight) := by ext x; cases x <;> simp
  have himg1 : (Finset.univ.filter (fun i : V₁ ↦ P (.inl i))).image Sum.inl =
      (Finset.univ.filter P).filter (fun x : V₁ ⊕ V₂ ↦ x.isLeft) := by ext x; cases x <;> simp
  have himg2 : (Finset.univ.filter (fun j : V₂ ↦ P (.inr j))).image Sum.inr =
      (Finset.univ.filter P).filter (fun x : V₁ ⊕ V₂ ↦ x.isRight) := by ext x; cases x <;> simp
  rw [← Finset.card_filter_add_card_filter_not (p := fun x : V₁ ⊕ V₂ ↦ x.isLeft), hcomp,
    ← himg1, ← himg2, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Edge-label imbalance formula $\varepsilon_0 - \varepsilon_1 = (m - 2p_1)(n - 2p_2)$ on the
complete bipartite graph $K_{m,n}$ when $p_1$ vertices of the first part and $p_2$ vertices of the
second part have parity `0`. -/
theorem completeBipartiteGraph_edgeImbalance {m n p₁ p₂ : ℕ}
    (c : Fin m ⊕ Fin n → ZMod 2)
    (hp₁ : (Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 0)).card = p₁)
    (hp₂ : (Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 0)).card = p₂) :
    parityEdgeImbalance (completeBipartiteGraph (Fin m) (Fin n)) c =
      ((m : ℤ) - 2 * (p₁ : ℤ)) * ((n : ℤ) - 2 * (p₂ : ℤ)) := by
  classical
  have hA1_comp : Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 1) =
      Finset.univ.filter (fun i : Fin m ↦ ¬ c (.inl i) = 0) := by
    ext i; simp only [Finset.mem_filter, zmod_two_eq_one_iff_ne_zero]
  have hB1_comp : Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 1) =
      Finset.univ.filter (fun j : Fin n ↦ ¬ c (.inr j) = 0) := by
    ext j; simp only [Finset.mem_filter, zmod_two_eq_one_iff_ne_zero]
  have hA_sum : p₁ + (Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 1)).card = m := by
    rw [← hp₁, hA1_comp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hB_sum : p₂ + (Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 1)).card = n := by
    rw [← hp₂, hB1_comp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hA1 : (Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 1)).card = m - p₁ := by omega
  have hB1 : (Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 1)).card = n - p₂ := by omega
  have hev_edge : parityEvenEdgeCount (completeBipartiteGraph (Fin m) (Fin n)) c =
      p₁ * p₂ + (m - p₁) * (n - p₂) := by
    rw [parityEvenEdgeCount_bip_eq_card_pairs]
    convert card_prod_add_eq_zero (fun i : Fin m ↦ c (.inl i)) (fun j : Fin n ↦ c (.inr j)) using 1
    rw [hp₁, hp₂, hA1, hB1]
  have hodd_edge : parityOddEdgeCount (completeBipartiteGraph (Fin m) (Fin n)) c =
      p₁ * (n - p₂) + (m - p₁) * p₂ := by
    rw [parityOddEdgeCount_bip_eq_card_pairs]
    convert card_prod_add_eq_one (fun i : Fin m ↦ c (.inl i)) (fun j : Fin n ↦ c (.inr j)) using 1
    rw [hp₁, hp₂, hA1, hB1]
  rw [parityEdgeImbalance_eq_sub, hev_edge, hodd_edge]
  zify [show p₁ ≤ m by omega, show p₂ ≤ n by omega]; ring

private lemma exists_bip_parity_assignment {m n p₁ p₂ : ℕ} (hp₁ : p₁ ≤ m) (hp₂ : p₂ ≤ n) :
    ∃ c : Fin m ⊕ Fin n → ZMod 2,
      (Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 0)).card = p₁ ∧
      (Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 0)).card = p₂ ∧
      parityEvenVertexCount c = p₁ + p₂ ∧ parityOddVertexCount c = (m - p₁) + (n - p₂) := by
  let c : Fin m ⊕ Fin n → ZMod 2 :=
    Sum.elim (fun i ↦ if i.val < p₁ then 0 else 1) (fun j ↦ if j.val < p₂ then 0 else 1)
  have hc1 : (Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 0)).card = p₁ := by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 0) =
        Finset.univ.filter (fun i : Fin m ↦ i.val < p₁) := by
      ext i; simp only [c, Sum.elim_inl, Finset.mem_filter, Finset.mem_univ, true_and,
        ite_eq_left_iff, one_ne_zero, imp_false, not_not]
    rw [hfilt, card_fin_lt_eq hp₁]
  have hc2 : (Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 0)).card = p₂ := by
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 0) =
        Finset.univ.filter (fun j : Fin n ↦ j.val < p₂) := by
      ext j; simp only [c, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and,
        ite_eq_left_iff, one_ne_zero, imp_false, not_not]
    rw [hfilt, card_fin_lt_eq hp₂]
  have hev : parityEvenVertexCount c = p₁ + p₂ := by
    rw [parityEvenVertexCount_eq_card, ← hc1, ← hc2]
    convert card_sum_filter_eq (fun x : Fin m ⊕ Fin n ↦ c x = 0)
  have hsum := parityEvenVertexCount_add_parityOddVertexCount c
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hev] at hsum
  exact ⟨c, hc1, hc2, hev, by omega⟩

private lemma isPerrinCordial_completeBipartiteGraph_iff_exists (m n : ℕ) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) ↔
      ∃ p₁ ≤ m, ∃ p₂ ≤ n, p₁ + p₂ ≤ evenPerrinCount (m + n) ∧
        (m - p₁) + (n - p₂) ≤ oddPerrinCount (m + n) ∧
        |((m : ℤ) - 2 * (p₁ : ℤ)) * ((n : ℤ) - 2 * (p₂ : ℤ))| ≤ 1 := by
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  constructor
  · rintro ⟨c, h0, h1, himb⟩
    let p₁ := (Finset.univ.filter (fun i : Fin m ↦ c (.inl i) = 0)).card
    let p₂ := (Finset.univ.filter (fun j : Fin n ↦ c (.inr j) = 0)).card
    have hp₁m : p₁ ≤ m := by
      simpa [p₁] using Finset.card_filter_le Finset.univ (fun i : Fin m ↦ c (.inl i) = 0)
    have hp₂n : p₂ ≤ n := by
      simpa [p₂] using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ c (.inr j) = 0)
    have hev : parityEvenVertexCount c = p₁ + p₂ := by
      rw [parityEvenVertexCount_eq_card]
      convert card_sum_filter_eq (fun x : Fin m ⊕ Fin n ↦ c x = 0)
    have hsum := parityEvenVertexCount_add_parityOddVertexCount c
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hev] at hsum
    have hprod := completeBipartiteGraph_edgeImbalance c rfl rfl
    rw [hprod] at himb; exact ⟨p₁, hp₁m, p₂, hp₂n, by omega, by omega, himb⟩
  · rintro ⟨p₁, hp₁m, p₂, hp₂n, h0, h1, hprod⟩
    rcases exists_bip_parity_assignment hp₁m hp₂n with ⟨c, hc1, hc2, hev, hodd⟩
    refine ⟨c, by omega, by omega, ?_⟩
    rw [completeBipartiteGraph_edgeImbalance c hc1 hc2]; exact hprod

/-- If $n$ is even and $n / 2 \le \mathrm{evenPerrinCount}(m + n)$ (in particular whenever
$n \le m$), then the complete bipartite graph $K_{m,n}$ is Perrin cordial. -/
theorem isPerrinCordial_completeBipartiteGraph_of_even_right {m n : ℕ} (hn : Even n)
    (hle : n / 2 ≤ evenPerrinCount (m + n)) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) := by
  rw [isPerrinCordial_completeBipartiteGraph_iff_exists]
  rcases hn with ⟨k, rfl⟩
  have hk_eq : (k + k) / 2 = k := by omega
  rw [hk_eq] at hle
  have hodd_bound := half_le_oddPerrinCount_add m (k + k)
  rw [hk_eq] at hodd_bound
  have hsum := evenPerrinCount_add_oddPerrinCount (m + (k + k))
  let p₁ := min m (evenPerrinCount (m + (k + k)) - k)
  refine ⟨p₁, Nat.min_le_left _ _, k, by omega, ?_, ?_, ?_⟩
  · dsimp [p₁]; omega
  · dsimp [p₁]; omega
  · have hzero : (((k + k : ℕ) : ℤ) - 2 * (k : ℤ)) = 0 := by omega
    rw [hzero, mul_zero, abs_zero]; exact zero_le_one

/-- If $m$ is even and $m / 2 \le \mathrm{evenPerrinCount}(m + n)$, then the complete bipartite
graph $K_{m,n}$ is Perrin cordial. -/
theorem isPerrinCordial_completeBipartiteGraph_of_even_left {m n : ℕ} (hm : Even m)
    (hle : m / 2 ≤ evenPerrinCount (m + n)) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) := by
  rw [add_comm] at hle
  exact IsPerrinCordial.of_iso (completeBipartiteGraphSwapIso (Fin n) (Fin m))
    (isPerrinCordial_completeBipartiteGraph_of_even_right hm hle)

private lemma half_le_evenPerrinCount_add_iff_of_even {m n : ℕ} (hn : Even n) :
    n / 2 ≤ evenPerrinCount (m + n) ↔ n ≤ 6 * m + 26 ∧ n ≠ 6 * m + 22 := by
  rcases hn with ⟨k, rfl⟩
  have hk_eq : (k + k) / 2 = k := by omega
  rw [hk_eq]
  have hev := evenPerrinCount_eq ((m + (k + k)) / 7) ((m + (k + k)) % 7)
    (Nat.mod_lt (m + (k + k)) (by omega))
  have hdiv : 7 * ((m + (k + k)) / 7) + (m + (k + k)) % 7 = m + (k + k) :=
    Nat.div_add_mod (m + (k + k)) 7
  rw [hdiv] at hev; rw [hev]
  have hr : (m + (k + k)) % 7 < 7 := Nat.mod_lt _ (by omega)
  interval_cases hmod : (m + (k + k)) % 7 <;>
    simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] <;> omega

/-- If $n$ is even and $n \le m$, then the complete bipartite graph $K_{m,n}$ is Perrin cordial. -/
theorem isPerrinCordial_completeBipartiteGraph_of_even_of_le {m n : ℕ}
    (hn : Even n) (hle : n ≤ m) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) :=
  isPerrinCordial_completeBipartiteGraph_of_even_right hn
    ((half_le_evenPerrinCount_add_iff_of_even hn).mpr (by omega))

private lemma odd_sq_ge_one (a p : ℕ) :
    1 ≤ (((2 * a + 1 : ℕ) : ℤ) - 2 * (p : ℤ)) ^ 2 := by
  have h1 : 1 ≤ ((2 * a + 1 : ℕ) : ℤ) - 2 * (p : ℤ) ∨
      ((2 * a + 1 : ℕ) : ℤ) - 2 * (p : ℤ) ≤ -1 := by omega
  rcases h1 with h | h <;> nlinarith

private lemma odd_sq_ge_nine_of_lt {a p : ℕ} (hlt : p < a) :
    9 ≤ (((2 * a + 1 : ℕ) : ℤ) - 2 * (p : ℤ)) ^ 2 := by
  have h3 : 3 ≤ ((2 * a + 1 : ℕ) : ℤ) - 2 * (p : ℤ) := by omega
  nlinarith

/-- When $m$ is even and $n$ is odd, the complete bipartite graph $K_{m,n}$ is Perrin cordial if
and only if $m \le 6n + 26$ and $m \ne 6n + 22$. -/
theorem isPerrinCordial_completeBipartiteGraph_iff_of_odd_right {m n : ℕ}
    (hm : Even m) (hn : Odd n) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) ↔
      m ≤ 6 * n + 26 ∧ m ≠ 6 * n + 22 := by
  rw [← half_le_evenPerrinCount_add_iff_of_even (m := n) hm, add_comm n m]
  constructor
  · intro hpc
    rw [isPerrinCordial_completeBipartiteGraph_iff_exists] at hpc
    rcases hpc with ⟨p₁, _, p₂, _, h0, _, himb⟩
    rcases hm with ⟨k, rfl⟩; rcases hn with ⟨l, rfl⟩
    have hp1_eq : p₁ = k := by
      by_contra hne1
      have habs := abs_le.mp himb
      have hsq1 : 4 ≤ (((k + k : ℕ) : ℤ) - 2 * (p₁ : ℤ)) ^ 2 := by
        have h2 : 2 ≤ (((k + k : ℕ) : ℤ) - 2 * (p₁ : ℤ)) ∨
            (((k + k : ℕ) : ℤ) - 2 * (p₁ : ℤ)) ≤ -2 := by omega
        rcases h2 with h | h <;> nlinarith
      have hsq2 := odd_sq_ge_one l p₂
      have hprod_sq : ((((k + k : ℕ) : ℤ) - 2 * (p₁ : ℤ)) *
          (((2 * l + 1 : ℕ) : ℤ) - 2 * (p₂ : ℤ))) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    omega
  · exact isPerrinCordial_completeBipartiteGraph_of_even_left hm

private def oddOddBound (s : ℕ) : ℕ :=
  match s % 7 with
  | 0 => 28 | 1 => 22 | 2 => 30 | 3 => 38 | 4 => 32 | 5 => 40 | _ => 34

private lemma odd_odd_bound_iff {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    (m + n - 2) / 2 ≤ evenPerrinCount (m + n) ↔ m + n ≤ oddOddBound (m + n) := by
  rcases hm with ⟨a, rfl⟩; rcases hn with ⟨b, rfl⟩
  have hev := evenPerrinCount_eq ((2 * a + 1 + (2 * b + 1)) / 7)
    ((2 * a + 1 + (2 * b + 1)) % 7) (Nat.mod_lt _ (by omega))
  have hdiv : 7 * ((2 * a + 1 + (2 * b + 1)) / 7) + (2 * a + 1 + (2 * b + 1)) % 7 =
      2 * a + 1 + (2 * b + 1) := Nat.div_add_mod _ 7
  rw [hdiv] at hev; unfold oddOddBound; rw [hev]
  have hr : (2 * a + 1 + (2 * b + 1)) % 7 < 7 := Nat.mod_lt _ (by omega)
  interval_cases hmod : (2 * a + 1 + (2 * b + 1)) % 7 <;>
    simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] <;> omega

/-- When both $m$ and $n$ are odd, the complete bipartite graph $K_{m,n}$ is Perrin cordial if and
only if $m + n$ satisfies the residue-class upper bound modulo $7$. -/
theorem isPerrinCordial_completeBipartiteGraph_iff_of_odd_odd {m n : ℕ}
    (hm : Odd m) (hn : Odd n) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) ↔
      m + n ≤ (match (m + n) % 7 with
        | 0 => 28 | 1 => 22 | 2 => 30 | 3 => 38 | 4 => 32 | 5 => 40 | _ => 34) := by
  change IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) ↔ m + n ≤ oddOddBound (m + n)
  rw [← odd_odd_bound_iff hm hn, isPerrinCordial_completeBipartiteGraph_iff_exists]
  rcases hm with ⟨a, rfl⟩; rcases hn with ⟨b, rfl⟩
  constructor
  · rintro ⟨p₁, _, p₂, _, h0, _, himb⟩
    have habs := abs_le.mp himb
    have hp1 : a ≤ p₁ := by
      by_contra hlt; have := odd_sq_ge_nine_of_lt (Nat.not_le.mp hlt)
      have := odd_sq_ge_one b p₂; nlinarith
    have hp2 : b ≤ p₂ := by
      by_contra hlt; have := odd_sq_ge_one a p₁
      have := odd_sq_ge_nine_of_lt (Nat.not_le.mp hlt); nlinarith
    omega
  · intro hbound
    by_cases hsmall : 2 * a + 1 + (2 * b + 1) < 14
    · have ha : a ≤ 5 := by omega
      have hb : b ≤ 5 := by omega
      interval_cases a <;> interval_cases b <;> decide
    · refine ⟨a, by omega, b, by omega, by omega, ?_, ?_⟩
      · have hodd := oddPerrinCount_eq ((2 * a + 1 + (2 * b + 1)) / 7)
          ((2 * a + 1 + (2 * b + 1)) % 7) (Nat.mod_lt _ (by omega))
        have hdiv : 7 * ((2 * a + 1 + (2 * b + 1)) / 7) + (2 * a + 1 + (2 * b + 1)) % 7 =
            2 * a + 1 + (2 * b + 1) := Nat.div_add_mod _ 7
        rw [hdiv] at hodd; split_ifs at hodd <;> omega
      · have hval : (((2 * a + 1 : ℕ) : ℤ) - 2 * (a : ℤ)) *
            (((2 * b + 1 : ℕ) : ℤ) - 2 * (b : ℤ)) = 1 := by omega
        rw [hval]; norm_num

/-- When both $m$ and $n$ are odd and $m + n$ satisfies the residue-class upper bound modulo $7$,
the complete bipartite graph $K_{m,n}$ is Perrin cordial. -/
theorem isPerrinCordial_completeBipartiteGraph_of_odd_odd {m n : ℕ}
    (hm : Odd m) (hn : Odd n)
    (h : m + n ≤ (match (m + n) % 7 with
      | 0 => 28 | 1 => 22 | 2 => 30 | 3 => 38 | 4 => 32 | 5 => 40 | _ => 34)) :
    IsPerrinCordial (completeBipartiteGraph (Fin m) (Fin n)) :=
  (isPerrinCordial_completeBipartiteGraph_iff_of_odd_odd hm hn).mpr h

/-! ### Star graphs $S_n$ -/

/-- Counterexample at $n = 28$: the star graph $S_{28} \cong K_{1,28}$ is not Perrin cordial,
since $\mathrm{evenPerrinCount}(29) = 13 < 14$ forces $|\varepsilon_0 - \varepsilon_1| \ge 2$. -/
theorem not_isPerrinCordial_starGraph_28 :
    ¬ IsPerrinCordial (completeBipartiteGraph (Fin 1) (Fin 28)) := by
  intro h
  have hswap : IsPerrinCordial (completeBipartiteGraph (Fin 28) (Fin 1)) :=
    IsPerrinCordial.of_iso (completeBipartiteGraphSwapIso (Fin 1) (Fin 28)) h
  rw [isPerrinCordial_completeBipartiteGraph_iff_of_odd_right (by decide) (by decide)] at hswap
  omega

/-- The star graph $S_{25} \cong K_{1,25}$ is Perrin cordial
($1 + 25 = 26 \equiv 5 \pmod 7 \le 40$). -/
theorem isPerrinCordial_starGraph_25 :
    IsPerrinCordial (completeBipartiteGraph (Fin 1) (Fin 25)) := by
  refine isPerrinCordial_completeBipartiteGraph_of_odd_odd ⟨0, rfl⟩ ⟨12, rfl⟩ ?_
  decide

/-- For every $n \in \{1, 2, \dots, 32\} \setminus \{25, 28\}$, the star graph $K_{1,n}$ is Perrin
cordial. -/
theorem isPerrinCordial_starGraph_of_mem {n : ℕ} (hn : n ∈ Finset.Icc 1 32 \ {25, 28}) :
    IsPerrinCordial (completeBipartiteGraph (Fin 1) (Fin n)) := by
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hn
  rcases hn with ⟨⟨h1, h32⟩, h25, h28⟩
  rcases Nat.even_or_odd n with heven | hodd
  · refine isPerrinCordial_completeBipartiteGraph_of_even_right heven
      ((half_le_evenPerrinCount_add_iff_of_even heven).mpr (by omega))
  · refine isPerrinCordial_completeBipartiteGraph_of_odd_odd ⟨0, rfl⟩ hodd ?_
    rcases hodd with ⟨k, rfl⟩; have hk : k ≤ 15 := by omega
    interval_cases k <;> decide

private def optionSumUnitEquiv (n : ℕ) : Option (Fin n) ≃ Unit ⊕ Fin n where
  toFun x := Option.elim x (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ none) some
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def starOptionIsoUnitSum (n : ℕ) :
    SimpleGraph.starGraph (none : Option (Fin n)) ≃g
      SimpleGraph.starGraph (.inl () : Unit ⊕ Fin n) where
  toEquiv := optionSumUnitEquiv n
  map_rel_iff' {a b} := by
    simp only [SimpleGraph.starGraph_adj, (optionSumUnitEquiv n).injective.ne_iff]
    cases a <;> cases b <;> simp [optionSumUnitEquiv]

private def completeBipartiteGraphOneIsoStarGraph (n : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin n) ≃g SimpleGraph.starGraph (none : Option (Fin n)) :=
  (SimpleGraph.starGraph_inl_unitMk ▸
    completeBipartiteGraphCongr (Equiv.ofUnique (Fin 1) Unit) (Equiv.refl (Fin n))).trans
    (starOptionIsoUnitSum n).symm

/-- For every $n \in \{1, 2, \dots, 32\} \setminus \{25, 28\}$, the star graph
`SimpleGraph.starGraph (none : Option (Fin n))` is Perrin cordial. -/
theorem isPerrinCordial_starGraph_on_starGraph_of_mem {n : ℕ}
    (hn : n ∈ Finset.Icc 1 32 \ {25, 28}) :
    IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin n))) :=
  IsPerrinCordial.of_iso (completeBipartiteGraphOneIsoStarGraph n)
    (isPerrinCordial_starGraph_of_mem hn)

/-- Counterexample at $n = 28$ on `SimpleGraph.starGraph`: the star graph
`SimpleGraph.starGraph (none : Option (Fin 28))` is not Perrin cordial. -/
theorem not_isPerrinCordial_on_starGraph_28 :
    ¬ IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin 28))) :=
  fun h ↦ not_isPerrinCordial_starGraph_28
    (IsPerrinCordial.of_iso (completeBipartiteGraphOneIsoStarGraph 28).symm h)

/-- The star graph `SimpleGraph.starGraph (none : Option (Fin 25))` is Perrin cordial. -/
theorem isPerrinCordial_on_starGraph_25 :
    IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin 25))) :=
  IsPerrinCordial.of_iso (completeBipartiteGraphOneIsoStarGraph 25) isPerrinCordial_starGraph_25

/-- Refutation of Corollary 2.7 (`arXiv:2511.00575v1`), witnessed by $n = 28 \in
\{1, \dots, 32\} \setminus \{25\}$ where `SimpleGraph.starGraph (none : Option (Fin 28))` is not
Perrin cordial (`not_isPerrinCordial_on_starGraph_28`). -/
theorem not_corollary_2_7 :
    ¬ (∀ n ∈ Finset.Icc 1 32 \ {25},
      IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin n)))) :=
  fun h ↦ not_isPerrinCordial_on_starGraph_28 (h 28 (by decide))

/-- Standing-hypothesis non-vacuity witness for Corollary 2.7 (`n ∈ Finset.Icc 1 32 \ {25}`). -/
theorem exists_starGraph_nonvacuous :
    ∃ n ∈ Finset.Icc 1 32 \ {25},
      IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin n))) :=
  ⟨1, by decide, isPerrinCordial_starGraph_on_starGraph_of_mem (by decide)⟩

private lemma oddOddBound_le_40 (s : ℕ) : oddOddBound s ≤ 40 := by
  unfold oddOddBound
  have hr : s % 7 < 7 := Nat.mod_lt s (by omega)
  interval_cases s % 7 <;> decide

/-- For $n \ge 1$, the star graph $K_{1,n}$ is Perrin cordial if and only if
$n \le 33$ with $n \ne 28$, or $n \in \{37, 39\}$. -/
theorem isPerrinCordial_starGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsPerrinCordial (completeBipartiteGraph (Fin 1) (Fin n)) ↔
      (n ≤ 33 ∧ n ≠ 28) ∨ n = 37 ∨ n = 39 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hswap : IsPerrinCordial (completeBipartiteGraph (Fin 1) (Fin n)) ↔
        IsPerrinCordial (completeBipartiteGraph (Fin n) (Fin 1)) :=
      ⟨IsPerrinCordial.of_iso (completeBipartiteGraphSwapIso (Fin 1) (Fin n)),
       IsPerrinCordial.of_iso (completeBipartiteGraphSwapIso (Fin n) (Fin 1))⟩
    rw [hswap, isPerrinCordial_completeBipartiteGraph_iff_of_odd_right heven (⟨0, rfl⟩ : Odd 1)]
    rcases heven with ⟨k, rfl⟩; omega
  · rw [isPerrinCordial_completeBipartiteGraph_iff_of_odd_odd (⟨0, rfl⟩ : Odd 1) hodd]
    change 1 + n ≤ oddOddBound (1 + n) ↔ (n ≤ 33 ∧ n ≠ 28) ∨ n = 37 ∨ n = 39
    by_cases h40 : n ≤ 40
    · have hfin : ∀ k ∈ Finset.Icc 1 40, k % 2 = 1 →
          (1 + k ≤ oddOddBound (1 + k) ↔ (k ≤ 33 ∧ k ≠ 28) ∨ k = 37 ∨ k = 39) := by decide
      have hmod : n % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
      exact hfin n (Finset.mem_Icc.mpr ⟨hn, h40⟩) hmod
    · have hb : oddOddBound (1 + n) ≤ 40 := oddOddBound_le_40 (1 + n)
      omega

/-- For $n \ge 1$, the star graph `SimpleGraph.starGraph (none : Option (Fin n))` is Perrin
cordial if and only if $n \le 33$ with $n \ne 28$, or $n \in \{37, 39\}$. -/
theorem isPerrinCordial_starGraph_on_starGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin n))) ↔
      (n ≤ 33 ∧ n ≠ 28) ∨ n = 37 ∨ n = 39 :=
  ⟨fun h ↦ (isPerrinCordial_starGraph_iff hn).mp
      (IsPerrinCordial.of_iso (completeBipartiteGraphOneIsoStarGraph n).symm h),
    fun h ↦ IsPerrinCordial.of_iso (completeBipartiteGraphOneIsoStarGraph n)
      ((isPerrinCordial_starGraph_iff hn).mpr h)⟩

/-- For every $n \in \{1, 2, \dots, 32\} \setminus \{28\}$, the star graph $K_{1,n}$ is Perrin
cordial. -/
theorem isPerrinCordial_starGraph_of_mem_repaired {n : ℕ} (hn : n ∈ Finset.Icc 1 32 \ {28}) :
    IsPerrinCordial (completeBipartiteGraph (Fin 1) (Fin n)) := by
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hn
  exact (isPerrinCordial_starGraph_iff hn.1.1).mpr (Or.inl ⟨by omega, hn.2⟩)

/-- For every $n \in \{1, 2, \dots, 32\} \setminus \{28\}$, the star graph
`SimpleGraph.starGraph (none : Option (Fin n))` is Perrin cordial. -/
theorem isPerrinCordial_starGraph_on_starGraph_of_mem_repaired {n : ℕ}
    (hn : n ∈ Finset.Icc 1 32 \ {28}) :
    IsPerrinCordial (SimpleGraph.starGraph (none : Option (Fin n))) :=
  IsPerrinCordial.of_iso (completeBipartiteGraphOneIsoStarGraph n)
    (isPerrinCordial_starGraph_of_mem_repaired hn)

end Papers.arxiv_2511_00575
