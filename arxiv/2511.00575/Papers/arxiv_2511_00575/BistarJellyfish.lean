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
public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodBalanced.Families

/-!
# Perrin Cordiality of Bistar Graphs and Jellyfish Graphs

Formalization of the Section 2 results of Mitra and Bhoumik (`arXiv:2511.00575v1`) on bistar graphs
$B_{m,n}$ (`SimpleGraph.doubleStar m n` and `SimpleGraph.bistar m n`) and jellyfish graphs
$J_{m_1, m_2}$ (`jellyfishGraph`):

- `graphEdgeCount_doubleStar`, `doubleStar_edgeImbalance`: edge count $m + n + 1$ and exact
  edge-label imbalance on `SimpleGraph.doubleStar m n`.
- `isPerrinCordial_doubleStar_iff`, `isPerrinCordial_doubleStar_of_mem`,
  `doubleStar_odd_apices_iff`, `isPerrinCordial_doubleStar_6_21`,
  `not_isPerrinCordial_doubleStar_1_40`, `not_theorem_2_12_iff`: exact necessary-and-sufficient
  characterization of Perrin cordiality of $B_{m,n}$ ($|n - m| \le 2 E_{m+n+2}$), sufficiency
  direction of Theorem 2.12 (`main.tex`, lines 689–694), exact odd-apices characterization,
  positive witness $B_{6,21}$, non-cordial witness $B_{1,40}$, and explicit Case-2 refutation of
  the unrestricted `only if` direction of Theorem 2.12 under `1 ≤ m` and `1 ≤ n`.
- `bistarIsoDoubleStar`, `isPerrinCordial_bistar_iff`, `isPerrinCordial_bistar_of_mem`,
  `isPerrinCordial_bistar_6_21`, `not_isPerrinCordial_bistar_1_40`: explicit graph isomorphism
  `SimpleGraph.bistar m n ≃g SimpleGraph.doubleStar m n` and transferred bistar characterizations
  and witnesses on `SimpleGraph.bistar m n`.
- `jellyfishGraph`, `jellyfishGraphCommIso`, `graphEdgeCount_jellyfishGraph`: jellyfish graph
  $J_{m_1, m_2}$ (`main.tex`, line 697), left-right symmetry, and edge count $m_1 + m_2 + 5$.
- `isPerrinCordial_jellyfishGraph_iff`, `isPerrinCordial_jellyfishGraph_of_bound`,
  `isPerrinCordial_jellyfishGraph_diag`, `isPerrinCordial_jellyfishGraph_0_50`,
  `not_isPerrinCordial_jellyfishGraph_0_39`, `not_isPerrinCordial_jellyfishGraph_0_49`,
  `not_isPerrinCordial_jellyfishGraph_7_140`, `not_theorem_2_13`: exact necessary-and-sufficient
  characterization of Perrin cordiality of $J_{m_1, m_2}$ ($|m_2 - m_1| \le 2 E_{m_1+m_2+4}$),
  repaired Theorem 2.13 (`main.tex`, lines 733–757) for $m_2 \le 13 m_1 + 38$ and
  $m_1 \le 13 m_2 + 38$, diagonal cases $J_{m,m}$, sharp positive witness $J_{0,50}$, unbalanced
  non-cordial counterexamples $J_{0,39}$, $J_{0,49}$, and positive-pendant counterexample
  $J_{7,140}$
  refuting Theorem 2.13 under `1 ≤ m₁` and `1 ≤ m₂`.

## Formalization Notes

- Theorem 2.12 (`main.tex`, lines 689–694) asserts $B_{m,n}$ is Perrin cordial whenever
  $1 < m + n \le 26$ or $m + n \in \{28, 29, 30, 32, 36\}$, and vice versa. Its proof assumes both
  apices receive odd Perrin numbers; unrestricted apices characterize Perrin cordiality sharply by
  $|n - m| \le 2 E_{m+n+2}$ (`isPerrinCordial_doubleStar_iff`), yielding cordial labelings such as
  $B_{6,21}$ (`isPerrinCordial_doubleStar_6_21`) at $m + n = 27$ (`not_theorem_2_12_iff`) while
  $B_{1,40}$ fails (`not_isPerrinCordial_doubleStar_1_40`), and under odd apices $m + n = 3$ fails
  while $m + n \in \{31, 38\}$ succeed (`doubleStar_odd_apices_iff`).
- Theorem 2.13 (`main.tex`, lines 733–757) asserts all $J_{m_1, m_2}$ are Perrin cordial, setting
  $k_1 = 3(p_1 + p_2) - k_2$ without checking $0 \le k_1 \le m_1$; the exact characterization is
  $|m_2 - m_1| \le 2 E_{m_1+m_2+4}$ (`isPerrinCordial_jellyfishGraph_iff`), so $J_{0,39}$,
  $J_{0,49}$, and the positive-pendant graph $J_{7,140}$ fail
  (`not_isPerrinCordial_jellyfishGraph_0_39`, `not_isPerrinCordial_jellyfishGraph_0_49`,
  `not_isPerrinCordial_jellyfishGraph_7_140`, `not_theorem_2_13`) while $J_{0,50}$ is cordial
  (`isPerrinCordial_jellyfishGraph_0_50`). Also `main.tex` line 751 writes the second scheme's
  imbalance as $13p_2 - p_1 - 4k_2 + 3$ instead of $13p_2 - p_1 - 4k_2 + 1$.
-/

@[expose] public section

namespace Papers.arxiv_2511_00575

open SimpleGraph

/-! ### Common parity and Perrin-count helpers -/

private lemma zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz : z.val < 2 := ZMod.val_lt z
  have h0 : (0 : ZMod 2).val = 0 := rfl; have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [← (ZMod.val_injective 2).eq_iff, ← (ZMod.val_injective 2).eq_iff, h0, h1]; omega

private lemma zmod_two_eval : (0 : ZMod 2) + 0 = 0 ∧ (0 : ZMod 2) + 1 = 1 ∧
    (1 : ZMod 2) + 0 = 1 ∧ (1 : ZMod 2) + 1 = 0 := by decide

private lemma card_fin_lt (n E : ℕ) (hE : E ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < E)).card = E := by
  refine (Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range E)
  · intro i hi; simpa [Finset.mem_range] using hi
  · intro _ _ _ _ h; exact Fin.ext h
  · intro x hx; rw [Finset.mem_range] at hx
    exact ⟨⟨x, Nat.lt_of_lt_of_le hx hE⟩, by simp [hx], rfl⟩

private lemma card_filter_add_star {α : Type*} [Fintype α] (v : ZMod 2) (f : α → ZMod 2) :
    (Finset.univ.filter (fun a ↦ v + f a = 0)).card =
      if v = 0 then (Finset.univ.filter (fun a ↦ f a = 0)).card
      else Fintype.card α - (Finset.univ.filter (fun a ↦ f a = 0)).card := by
  rcases zmod_two_cases v with rfl | rfl
  · simp
  · have hcomp : Finset.univ.filter (fun a ↦ (1 : ZMod 2) + f a = 0) =
        Finset.univ.filter (fun a ↦ ¬ f a = 0) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod_two_cases (f a) with hx | hx <;> simp [hx, zmod_two_eval]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α)) (p := fun a ↦ f a = 0)
    simp only [one_ne_zero, ↓reduceIte]; rw [hcomp]; rw [Finset.card_univ] at hsum; omega

private lemma card_filter_jellyfishStar (m k : ℕ) (hk : k ≤ m) (v : ZMod 2) :
    ((Finset.univ : Finset (Fin m)).filter
      (fun i ↦ v + (if i.val < k then (0 : ZMod 2) else 1) = 0)).card =
      if v = 0 then k else m - k := by
  rw [card_filter_add_star, Fintype.card_fin]
  have heq : (Finset.univ : Finset (Fin m)).filter
      (fun i ↦ (if i.val < k then (0 : ZMod 2) else 1) = 0) =
    (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < k) := by ext i; simp
  rw [heq, card_fin_lt m k hk]

private lemma card_insert_filter_prop {α : Type*} [DecidableEq α] (a : α) (S : Finset α)
    (ha : a ∉ S) (p : α → Prop) [DecidablePred p] :
    ((insert a S).filter p).card = (if p a then 1 else 0) + (S.filter p).card := by
  rw [Finset.filter_insert]; split_ifs with hp
  · rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter _ h))]; omega
  · omega

private lemma evenPerrinCount_mod_seven (n : ℕ) :
    evenPerrinCount n = 3 * (n / 7) +
      (if n % 7 ≤ 1 then 1 else if n % 7 = 2 then 2 else if n % 7 ≤ 4 then 3 else 4) := by
  have h := evenPerrinCount_eq (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  rwa [Nat.div_add_mod n 7] at h

/-! ### Bistar graphs $B_{m,n}$ (Theorem 2.12) -/

private def doubleStarCenterEdge (m n : ℕ) : Sym2 (Option (Fin m) ⊕ Option (Fin n)) :=
  s(.inl none, .inr none)

private def doubleStarLeftEdge (m n : ℕ) (i : Fin m) : Sym2 (Option (Fin m) ⊕ Option (Fin n)) :=
  s(.inl none, .inl (some i))

private def doubleStarRightEdge (m n : ℕ) (j : Fin n) : Sym2 (Option (Fin m) ⊕ Option (Fin n)) :=
  s(.inr none, .inr (some j))

private lemma doubleStarLeftEdge_injective (m n : ℕ) :
    Function.Injective (doubleStarLeftEdge m n) := fun i j h ↦ by
  simp only [doubleStarLeftEdge, Sym2.eq_iff, Sum.inl.injEq, Option.some.injEq,
    reduceCtorEq, false_and, or_false] at h; exact h.2

private lemma doubleStarRightEdge_injective (m n : ℕ) :
    Function.Injective (doubleStarRightEdge m n) := fun i j h ↦ by
  simp only [doubleStarRightEdge, Sym2.eq_iff, Sum.inr.injEq, Option.some.injEq,
    reduceCtorEq, false_and, or_false] at h; exact h.2

private lemma edgeFinset_doubleStar_eq (m n : ℕ) (inst : Fintype (doubleStar m n).edgeSet) :
    @SimpleGraph.edgeFinset _ (doubleStar m n) inst =
      insert (doubleStarCenterEdge m n)
        ((Finset.univ : Finset (Fin m)).image (doubleStarLeftEdge m n) ∪
          (Finset.univ : Finset (Fin n)).image (doubleStarRightEdge m n)) := by
  rw [Subsingleton.elim inst (doubleStar m n).fintypeEdgeSet]
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and]
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
      simp [doubleStarCenterEdge, doubleStarLeftEdge, doubleStarRightEdge]

private lemma doubleStar_edges_disjoint (m n : ℕ) :
    doubleStarCenterEdge m n ∉
      (Finset.univ : Finset (Fin m)).image (doubleStarLeftEdge m n) ∪
        (Finset.univ : Finset (Fin n)).image (doubleStarRightEdge m n) ∧
    Disjoint ((Finset.univ : Finset (Fin m)).image (doubleStarLeftEdge m n))
      ((Finset.univ : Finset (Fin n)).image (doubleStarRightEdge m n)) := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨_, h⟩ ↦ by simp [doubleStarCenterEdge, doubleStarLeftEdge] at h,
      fun ⟨_, h⟩ ↦ by simp [doubleStarCenterEdge, doubleStarRightEdge] at h⟩
  · rw [Finset.disjoint_left]; intro e hl hr
    rcases Finset.mem_image.mp hl with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hr with ⟨_, _, h⟩
    simp [doubleStarLeftEdge, doubleStarRightEdge] at h

/-- The bistar graph $B_{m,n}$ (`SimpleGraph.doubleStar m n`) has `m + n + 1` edges. -/
theorem graphEdgeCount_doubleStar (m n : ℕ) :
    graphEdgeCount (SimpleGraph.doubleStar m n) = m + n + 1 := by
  classical
  obtain ⟨hnotmem, hdisj⟩ := doubleStar_edges_disjoint m n
  rw [graphEdgeCount_def]
  rw [edgeFinset_doubleStar_eq m n _, Finset.card_insert_of_notMem hnotmem,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (doubleStarLeftEdge_injective m n),
    Finset.card_image_of_injective _ (doubleStarRightEdge_injective m n),
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]

/-- Exact edge-label imbalance $\varepsilon_0 - \varepsilon_1$ on `SimpleGraph.doubleStar m n` in
terms of the apex parities `c (.inl none)`, `c (.inr none)` and the counts of even leaves on each
star (`arXiv:2511.00575`, Theorem 2.12). -/
theorem doubleStar_edgeImbalance (m n : ℕ) (c : Option (Fin m) ⊕ Option (Fin n) → ZMod 2) :
    parityEdgeImbalance (SimpleGraph.doubleStar m n) c =
      (if c (.inl none) = 0 then
        2 * (((Finset.univ : Finset (Fin m)).filter (fun i ↦ c (.inl (some i)) = 0)).card : ℤ) - m
      else
        (m : ℤ) -
          2 * (((Finset.univ : Finset (Fin m)).filter (fun i ↦ c (.inl (some i)) = 0)).card : ℤ)) +
      (if c (.inr none) = 0 then
        2 * (((Finset.univ : Finset (Fin n)).filter (fun j ↦ c (.inr (some j)) = 0)).card : ℤ) - n
      else
        (n : ℤ) -
          2 * (((Finset.univ : Finset (Fin n)).filter (fun j ↦ c (.inr (some j)) = 0)).card : ℤ)) +
      (if c (.inl none) = c (.inr none) then 1 else -1) := by
  classical
  obtain ⟨hnotmem, hdisj⟩ := doubleStar_edges_disjoint m n
  have hp1_le : ((Finset.univ : Finset (Fin m)).filter (fun i ↦ c (.inl (some i)) = 0)).card ≤ m :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hp2_le : ((Finset.univ : Finset (Fin n)).filter (fun j ↦ c (.inr (some j)) = 0)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [parityEdgeImbalance_eq_two_mul_sub, graphEdgeCount_doubleStar]
  rw [parityEvenEdgeCount_def]
  rw [edgeFinset_doubleStar_eq m n _, card_insert_filter_prop _ _ hnotmem, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_image, Finset.card_image_of_injective _ (doubleStarLeftEdge_injective m n),
    Finset.filter_image, Finset.card_image_of_injective _ (doubleStarRightEdge_injective m n),
    Finset.filter_congr (q := fun i ↦ c (.inl none) + c (.inl (some i)) = 0)
      (fun i _ ↦ by simp [doubleStarLeftEdge]),
    Finset.filter_congr (q := fun j ↦ c (.inr none) + c (.inr (some j)) = 0)
      (fun j _ ↦ by simp [doubleStarRightEdge]),
    card_filter_add_star, Fintype.card_fin, card_filter_add_star, Fintype.card_fin]
  rcases zmod_two_cases (c (.inl none)) with ha | ha <;>
    rcases zmod_two_cases (c (.inr none)) with hb | hb <;>
    simp only [doubleStarCenterEdge, parityEdgeVal_mk, ha, hb, one_ne_zero, zero_ne_one,
      ↓reduceIte, zmod_two_eval] <;> omega

private def doubleStarParity (m n p₁ p₂ : ℕ) (a b : ZMod 2) :
    Option (Fin m) ⊕ Option (Fin n) → ZMod 2
  | .inl none => a | .inr none => b
  | .inl (some i) => if i.val < p₁ then 0 else 1
  | .inr (some j) => if j.val < p₂ then 0 else 1

private lemma doubleStarParity_evenCount {m n p₁ p₂ : ℕ} (hp1 : p₁ ≤ m) (hp2 : p₂ ≤ n)
    (a b : ZMod 2) :
    parityEvenVertexCount (doubleStarParity m n p₁ p₂ a b) =
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + p₁ + p₂ := by
  rw [parityEvenVertexCount_def]
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [doubleStarParity, card_fin_lt m p₁ hp1, card_fin_lt n p₂ hp2] <;> omega

private lemma doubleStarParity_oddCount {m n p₁ p₂ : ℕ} (hp1 : p₁ ≤ m) (hp2 : p₂ ≤ n)
    (a b : ZMod 2) :
    parityOddVertexCount (doubleStarParity m n p₁ p₂ a b) =
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (m - p₁) + (n - p₂) := by
  have hsum := parityEvenVertexCount_add_parityOddVertexCount (doubleStarParity m n p₁ p₂ a b)
  rw [doubleStarParity_evenCount hp1 hp2 a b, Fintype.card_sum, Fintype.card_option,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hsum
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp at hsum ⊢ <;> omega

private lemma doubleStarParity_imbalance {m n p₁ p₂ : ℕ} (hp1 : p₁ ≤ m) (hp2 : p₂ ≤ n)
    (a b : ZMod 2) :
    parityEdgeImbalance (doubleStar m n) (doubleStarParity m n p₁ p₂ a b) =
      (if a = 0 then 2 * (p₁ : ℤ) - m else (m : ℤ) - 2 * p₁) +
      (if b = 0 then 2 * (p₂ : ℤ) - n else (n : ℤ) - 2 * p₂) +
      (if a = b then 1 else -1) := by
  rw [doubleStar_edgeImbalance,
    Finset.filter_congr (q := fun i : Fin m ↦ i.val < p₁) (fun i _ ↦ by simp [doubleStarParity]),
    Finset.filter_congr (q := fun j : Fin n ↦ j.val < p₂) (fun j _ ↦ by simp [doubleStarParity]),
    card_fin_lt m p₁ hp1, card_fin_lt n p₂ hp2]
  simp only [doubleStarParity]; rfl

/-- Under the odd-apices restriction (`c (.inl none) = 1` and `c (.inr none) = 1`) used in the
proof of Theorem 2.12 (`arXiv:2511.00575v1`, lines 692–694), a valid Perrin cordial vertex parity
assignment on `SimpleGraph.doubleStar m n` (`1 ≤ m`, `1 ≤ n`) exists if and only if
`m + n ∈ {2, 4, ..., 26, 28, 29, 30, 31, 32, 36, 38}`. -/
theorem doubleStar_odd_apices_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∃ c : Option (Fin m) ⊕ Option (Fin n) → ZMod 2,
      c (.inl none) = 1 ∧ c (.inr none) = 1 ∧
      parityEvenVertexCount c ≤ evenPerrinCount (m + n + 2) ∧
      parityOddVertexCount c ≤ oddPerrinCount (m + n + 2) ∧
      |parityEdgeImbalance (SimpleGraph.doubleStar m n) c| ≤ 1) ↔
      ((1 < m + n ∧ m + n ≤ 26 ∧ m + n ≠ 3) ∨
        m + n ∈ ({28, 29, 30, 31, 32, 36, 38} : Finset ℕ)) := by
  constructor
  · rintro ⟨c, ha, hb, hev, hodd, himb⟩
    classical
    set p₁ := ((Finset.univ : Finset (Fin m)).filter (fun i ↦ c (.inl (some i)) = 0)).card
    set p₂ := ((Finset.univ : Finset (Fin n)).filter (fun j ↦ c (.inr (some j)) = 0)).card
    have hp1 : p₁ ≤ m := (Finset.card_filter_le _ _).trans (by simp)
    have hp2 : p₂ ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    have hcard_ev : parityEvenVertexCount c = p₁ + p₂ := by
      rw [parityEvenVertexCount_def]
      rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
      simp [ha, hb, p₁, p₂]
    have hcard_odd : parityOddVertexCount c = (m - p₁) + (n - p₂) + 2 := by
      have hsum := parityEvenVertexCount_add_parityOddVertexCount c
      rw [hcard_ev, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
        Fintype.card_fin, Fintype.card_fin] at hsum; omega
    have himb_eq : parityEdgeImbalance (doubleStar m n) c = (m + n : ℤ) - 2 * (p₁ + p₂) + 1 := by
      rw [doubleStar_edgeImbalance]; simp only [ha, hb, one_ne_zero, ↓reduceIte, p₁, p₂]; omega
    have hper_sum := evenPerrinCount_add_oddPerrinCount (m + n + 2)
    have hper_mod := evenPerrinCount_mod_seven (m + n + 2)
    rw [hcard_ev] at hev; rw [hcard_odd] at hodd; rw [himb_eq, abs_le] at himb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hmod : (m + n + 2) % 7 < 7 := Nat.mod_lt _ (by omega)
    interval_cases hr : (m + n + 2) % 7 <;> simp_all <;> omega
  · intro h
    let E := evenPerrinCount (m + n + 2); let H := (m + n + 1) / 2
    let S := if H < E - 1 then E - 1 else if E < H then E else H
    have hper_sum := evenPerrinCount_add_oddPerrinCount (m + n + 2)
    have hper_mod := evenPerrinCount_mod_seven (m + n + 2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hS : S ≤ m + n ∧ S ≤ E ∧ (m + n - S) + 2 ≤ oddPerrinCount (m + n + 2) ∧
        -1 ≤ (m + n : ℤ) - 2 * S + 1 ∧ (m + n : ℤ) - 2 * S + 1 ≤ 1 := by
      have hmod : (m + n + 2) % 7 < 7 := Nat.mod_lt _ (by omega)
      dsimp only [S, H, E]
      split_ifs <;> interval_cases hr : (m + n + 2) % 7 <;> simp_all <;> omega
    let p₁ := min S m; let p₂ := S - min S m
    have hp1 : p₁ ≤ m := Nat.min_le_right S m
    have hp2 : p₂ ≤ n := by dsimp only [p₁, p₂]; omega
    have hp12 : p₁ + p₂ = S := by dsimp only [p₁, p₂]; omega
    refine ⟨doubleStarParity m n p₁ p₂ 1 1, rfl, rfl,
      by rw [doubleStarParity_evenCount hp1 hp2 1 1]; simp only [one_ne_zero, ↓reduceIte]; omega,
      by rw [doubleStarParity_oddCount hp1 hp2 1 1]; simp only [↓reduceIte]; omega,
      by rw [doubleStarParity_imbalance hp1 hp2 1 1, abs_le]
         simp only [one_ne_zero, ↓reduceIte]; omega⟩

/-- Sufficiency direction of Theorem 2.12 (`arXiv:2511.00575v1`, lines 689–691): for `1 ≤ m` and
`1 ≤ n`, `SimpleGraph.doubleStar m n` is Perrin cordial whenever `1 < m + n ≤ 26` or
`m + n ∈ {28, 29, 30, 32, 36}`. -/
theorem isPerrinCordial_doubleStar_of_mem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (1 < m + n ∧ m + n ≤ 26) ∨ m + n ∈ ({28, 29, 30, 32, 36} : Finset ℕ)) :
    IsPerrinCordial (SimpleGraph.doubleStar m n) := by
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_option,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    show m + 1 + (n + 1) = m + n + 2 by omega]
  by_cases h3 : m + n = 3
  · rcases (by omega : (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨doubleStarParity 1 2 1 1 0 1,
        by rw [doubleStarParity_evenCount (by omega) (by omega)]; decide,
        by rw [doubleStarParity_oddCount (by omega) (by omega)]; decide,
        by rw [doubleStarParity_imbalance (by omega) (by omega)]; decide⟩
    · exact ⟨doubleStarParity 2 1 1 1 1 0,
        by rw [doubleStarParity_evenCount (by omega) (by omega)]; decide,
        by rw [doubleStarParity_oddCount (by omega) (by omega)]; decide,
        by rw [doubleStarParity_imbalance (by omega) (by omega)]; decide⟩
  · obtain ⟨c, _, _, hev, hodd, himb⟩ := (doubleStar_odd_apices_iff hm hn).mpr (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega)
    exact ⟨c, hev, hodd, himb⟩

/-- Counterexample to the unrestricted `only if` direction of Theorem 2.12 (`arXiv:2511.00575`,
lines 689–691) at $m + n = 27$: `SimpleGraph.doubleStar 6 21` is Perrin cordial using opposite
parities on the two apices (`0` and `1`) with `p₁ = 2` and `p₂ = 9`. -/
theorem isPerrinCordial_doubleStar_6_21 : IsPerrinCordial (SimpleGraph.doubleStar 6 21) := by
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_option,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  exact ⟨doubleStarParity 6 21 2 9 0 1,
    by rw [doubleStarParity_evenCount (by omega) (by omega) 0 1]; decide,
    by rw [doubleStarParity_oddCount (by omega) (by omega) 0 1]; decide,
    by rw [doubleStarParity_imbalance (by omega) (by omega) 0 1]; decide⟩

private lemma isPerrinCordial_doubleStar_of_le {m n : ℕ} (hle : m ≤ n)
    (hub : n - m ≤ 2 * evenPerrinCount (m + n + 2)) :
    IsPerrinCordial (SimpleGraph.doubleStar m n) := by
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_option,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    show m + 1 + (n + 1) = m + n + 2 by omega]
  by_cases hsmall : m + n < 2 ∨ (m = 0 ∧ n = 3)
  · rcases hsmall with hlt | ⟨rfl, rfl⟩
    · rcases (by omega : (m = 0 ∧ n = 0) ∨ (m = 0 ∧ n = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨doubleStarParity 0 0 0 0 0 1,
          by rw [doubleStarParity_evenCount (by omega) (by omega)]; decide,
          by rw [doubleStarParity_oddCount (by omega) (by omega)]; decide,
          by rw [doubleStarParity_imbalance (by omega) (by omega)]; decide⟩
      · exact ⟨doubleStarParity 0 1 0 0 0 0,
          by rw [doubleStarParity_evenCount (by omega) (by omega)]; decide,
          by rw [doubleStarParity_oddCount (by omega) (by omega)]; decide,
          by rw [doubleStarParity_imbalance (by omega) (by omega)]; decide⟩
    · exact ⟨doubleStarParity 0 3 0 1 0 0,
        by rw [doubleStarParity_evenCount (by omega) (by omega)]; decide,
        by rw [doubleStarParity_oddCount (by omega) (by omega)]; decide,
        by rw [doubleStarParity_imbalance (by omega) (by omega)]; decide⟩
  · set E := evenPerrinCount (m + n + 2)
    set O := oddPerrinCount (m + n + 2)
    set t := (n - m) / 2
    have hsum : E + O = m + n + 3 := evenPerrinCount_add_oddPerrinCount (m + n + 2)
    have hmod := evenPerrinCount_mod_seven (m + n + 2)
    have hlt7 : (m + n + 2) % 7 < 7 := Nat.mod_lt _ (by omega)
    have hE3 : 3 ≤ E ∧ E ≤ 2 * m + t + 2 := by
      rw [show evenPerrinCount (m + n + 2) = E from rfl] at hmod
      interval_cases hr : (m + n + 2) % 7 <;> simp_all <;> omega
    by_cases hpar : (n - m) % 2 = 0
    · let S : ℕ := if E - 1 ≤ 2 * m + t then E - 1 else E - 2
      let d : ℤ := if ((S : ℤ) + t) % 2 = 0 then -(t : ℤ) else -(t : ℤ) + 1
      obtain ⟨p₁, p₂, hp1, hp2, hp12, hdiff⟩ := exists_split_counts (m₁ := m) (m₂ := n) (S := S)
        (d := d) (by dsimp only [S, d]; split_ifs <;> omega)
        (by dsimp only [S, d]; split_ifs <;> omega) (by dsimp only [S, d]; split_ifs <;> omega)
        (by dsimp only [S, d]; split_ifs <;> omega) (by dsimp only [S, d]; split_ifs <;> omega)
      refine ⟨doubleStarParity m n p₁ p₂ 0 1,
        by rw [doubleStarParity_evenCount hp1 hp2 0 1]; simp only [one_ne_zero, ↓reduceIte]
           dsimp only [S] at hp12; split_ifs at hp12 <;> omega,
        by rw [doubleStarParity_oddCount hp1 hp2 0 1]; simp only [zero_ne_one, ↓reduceIte]
           dsimp only [S] at hp12; split_ifs at hp12 <;> omega,
        by rw [doubleStarParity_imbalance hp1 hp2 0 1, abs_le]
           simp only [zero_ne_one, one_ne_zero, ↓reduceIte]
           dsimp only [S, d] at hdiff; split_ifs at hdiff <;> omega⟩
    · let S : ℕ := if ((E - 1 : ℕ) + t) % 2 = 0 then E - 1 else E - 2
      obtain ⟨p₁, p₂, hp1, hp2, hp12, hdiff⟩ := exists_split_counts (m₁ := m) (m₂ := n) (S := S)
        (d := -(t : ℤ)) (by dsimp only [S]; split_ifs <;> omega)
        (by dsimp only [S]; split_ifs <;> omega) (by dsimp only [S]; split_ifs <;> omega)
        (by dsimp only [S]; split_ifs <;> omega) (by dsimp only [S]; split_ifs <;> omega)
      refine ⟨doubleStarParity m n p₁ p₂ 0 1,
        by rw [doubleStarParity_evenCount hp1 hp2 0 1]; simp only [one_ne_zero, ↓reduceIte]
           dsimp only [S] at hp12; split_ifs at hp12 <;> omega,
        by rw [doubleStarParity_oddCount hp1 hp2 0 1]; simp only [zero_ne_one, ↓reduceIte]
           dsimp only [S] at hp12; split_ifs at hp12 <;> omega,
        by rw [doubleStarParity_imbalance hp1 hp2 0 1, abs_le]
           simp only [zero_ne_one, one_ne_zero, ↓reduceIte]; omega⟩

/-- Exact necessary-and-sufficient characterization of Perrin cordiality for bistar graphs
$B_{m,n}$ (`SimpleGraph.doubleStar m n`), refining Theorem 2.12 (`arXiv:2511.00575v1`,
lines 689–694) without restricting both apices to odd Perrin numbers. -/
theorem isPerrinCordial_doubleStar_iff (m n : ℕ) :
    IsPerrinCordial (SimpleGraph.doubleStar m n) ↔
      |(n : ℤ) - (m : ℤ)| ≤ 2 * (evenPerrinCount (m + n + 2) : ℤ) := by
  constructor
  · intro h
    rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
      show m + 1 + (n + 1) = m + n + 2 by omega] at h
    rcases h with ⟨c, hev, _, himb⟩
    classical
    set p₁ := ((Finset.univ : Finset (Fin m)).filter (fun i ↦ c (.inl (some i)) = 0)).card
    set p₂ := ((Finset.univ : Finset (Fin n)).filter (fun j ↦ c (.inr (some j)) = 0)).card
    have hcard_ev : parityEvenVertexCount c =
        (if c (.inl none) = 0 then 1 else 0) + (if c (.inr none) = 0 then 1 else 0) + p₁ + p₂ := by
      rw [parityEvenVertexCount_def, Finset.card_filter, Fintype.sum_sum_type,
        Fintype.sum_option, Fintype.sum_option]
      simp only [← Finset.card_filter, p₁, p₂]; omega
    rw [hcard_ev] at hev
    rw [doubleStar_edgeImbalance, abs_le] at himb
    rw [abs_le]
    rcases zmod_two_cases (c (.inl none)) with ha | ha <;>
      rcases zmod_two_cases (c (.inr none)) with hb | hb <;>
      simp only [ha, hb, one_ne_zero, zero_ne_one, ↓reduceIte, p₁, p₂] at hev himb <;> omega
  · intro h
    rw [abs_le] at h
    by_cases hle : m ≤ n
    · exact isPerrinCordial_doubleStar_of_le hle (by omega)
    · exact IsPerrinCordial.of_iso (SimpleGraph.doubleStarCommIso n m)
        (isPerrinCordial_doubleStar_of_le (by omega) (by
          rw [show n + m + 2 = m + n + 2 by omega]; omega))

/-- Concrete non-cordial bistar graph witness: `SimpleGraph.doubleStar 1 40` is not Perrin cordial
since $|40 - 1| = 39 > 38 = 2 E_{43}$. -/
theorem not_isPerrinCordial_doubleStar_1_40 : ¬ IsPerrinCordial (SimpleGraph.doubleStar 1 40) := by
  rw [isPerrinCordial_doubleStar_iff]; decide

/-- Graph isomorphism between `PaperLib.SimpleGraph.bistar m n` and
`SimpleGraph.doubleStar m n`. -/
def bistarIsoDoubleStar (m n : ℕ) :
    PaperLib.SimpleGraph.bistar m n ≃g SimpleGraph.doubleStar m n where
  toFun
    | .inl false => .inl none
    | .inl true => .inr none
    | .inr (.inl i) => .inl (some i)
    | .inr (.inr j) => .inr (some j)
  invFun
    | .inl none => .inl false
    | .inr none => .inl true
    | .inl (some i) => .inr (.inl i)
    | .inr (some j) => .inr (.inr j)
  left_inv
    | .inl false => rfl
    | .inl true => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  right_inv
    | .inl none => rfl
    | .inr none => rfl
    | .inl (some _) => rfl
    | .inr (some _) => rfl
  map_rel_iff' {x y} := by
    rcases x with (_ | _) | (i | j) <;> rcases y with (_ | _) | (k | l) <;> simp

@[simp] theorem bistarIsoDoubleStar_apply_inl_false (m n : ℕ) :
    bistarIsoDoubleStar m n (.inl false) = .inl none := rfl
@[simp] theorem bistarIsoDoubleStar_apply_inl_true (m n : ℕ) :
    bistarIsoDoubleStar m n (.inl true) = .inr none := rfl
@[simp] theorem bistarIsoDoubleStar_apply_inr_inl (m n : ℕ) (i : Fin m) :
    bistarIsoDoubleStar m n (.inr (.inl i)) = .inl (some i) := rfl
@[simp] theorem bistarIsoDoubleStar_apply_inr_inr (m n : ℕ) (j : Fin n) :
    bistarIsoDoubleStar m n (.inr (.inr j)) = .inr (some j) := rfl

/-- Exact necessary-and-sufficient characterization of Perrin cordiality on
`SimpleGraph.bistar m n`, transferred from `isPerrinCordial_doubleStar_iff` via
`bistarIsoDoubleStar`. -/
theorem isPerrinCordial_bistar_iff (m n : ℕ) :
    IsPerrinCordial (PaperLib.SimpleGraph.bistar m n) ↔
      |(n : ℤ) - (m : ℤ)| ≤ 2 * (evenPerrinCount (m + n + 2) : ℤ) :=
  ⟨fun h ↦ (isPerrinCordial_doubleStar_iff m n).mp
      (IsPerrinCordial.of_iso (bistarIsoDoubleStar m n) h),
    fun h ↦ IsPerrinCordial.of_iso (bistarIsoDoubleStar m n).symm
      ((isPerrinCordial_doubleStar_iff m n).mpr h)⟩

/-- Sufficiency direction of Theorem 2.12 (`arXiv:2511.00575v1`, lines 689–691) on
`PaperLib.SimpleGraph.bistar m n`. -/
theorem isPerrinCordial_bistar_of_mem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (1 < m + n ∧ m + n ≤ 26) ∨ m + n ∈ ({28, 29, 30, 32, 36} : Finset ℕ)) :
    IsPerrinCordial (PaperLib.SimpleGraph.bistar m n) :=
  IsPerrinCordial.of_iso (bistarIsoDoubleStar m n).symm
    (isPerrinCordial_doubleStar_of_mem hm hn h)

/-- Counterexample to the unrestricted `only if` direction of Theorem 2.12 (`arXiv:2511.00575v1`,
lines 689–691) on `PaperLib.SimpleGraph.bistar 6 21`. -/
theorem isPerrinCordial_bistar_6_21 : IsPerrinCordial (PaperLib.SimpleGraph.bistar 6 21) :=
  IsPerrinCordial.of_iso (bistarIsoDoubleStar 6 21).symm isPerrinCordial_doubleStar_6_21

/-- Concrete non-cordial bistar graph witness on `PaperLib.SimpleGraph.bistar 1 40`. -/
theorem not_isPerrinCordial_bistar_1_40 : ¬ IsPerrinCordial (PaperLib.SimpleGraph.bistar 1 40) :=
  fun h ↦ not_isPerrinCordial_doubleStar_1_40
    (IsPerrinCordial.of_iso (bistarIsoDoubleStar 1 40) h)

/-- Disproof of the literal `only if` characterization in Theorem 2.12 (`arXiv:2511.00575v1`,
lines 689–691) under `1 ≤ m` and `1 ≤ n`, witnessed by `(m, n) = (6, 21)`. -/
theorem not_theorem_2_12_iff :
    ¬ (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (IsPerrinCordial (SimpleGraph.doubleStar m n) ↔
        (1 < m + n ∧ m + n ≤ 26) ∨ m + n ∈ ({28, 29, 30, 32, 36} : Finset ℕ))) := by
  intro h
  have h27 := (h 6 21 (by omega) (by omega)).mp isPerrinCordial_doubleStar_6_21
  simp at h27

/-- Disproof of the literal `only if` characterization in Theorem 2.12 (`arXiv:2511.00575v1`,
lines 689–691) on `SimpleGraph.bistar m n` under `1 ≤ m` and `1 ≤ n`, witnessed by
`(m, n) = (6, 21)`. -/
theorem not_bistar_theorem_2_12_iff :
    ¬ (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (IsPerrinCordial (PaperLib.SimpleGraph.bistar m n) ↔
        (1 < m + n ∧ m + n ≤ 26) ∨ m + n ∈ ({28, 29, 30, 32, 36} : Finset ℕ))) := by
  intro h
  have h27 := (h 6 21 (by omega) (by omega)).mp isPerrinCordial_bistar_6_21
  simp at h27

/-- Standing-hypothesis non-vacuity witness for Theorem 2.12 (`1 ≤ m`, `1 ≤ n`). -/
theorem exists_bistar_nonvacuous :
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ IsPerrinCordial (PaperLib.SimpleGraph.bistar m n) :=
  ⟨6, 21, by omega, by omega, isPerrinCordial_bistar_6_21⟩

/-! ### Jellyfish graphs $J_{m_1, m_2}$ (Theorem 2.13) -/

/-- Core adjacency on the four central vertices `0, 1, 2, 3 : Fin 4` of a jellyfish graph:
the 4-cycle `0 - 2 - 1 - 3 - 0` together with the chord `2 - 3` (all pairs except `{0, 1}`). -/
def jellyfishCoreAdj (a b : Fin 4) : Prop :=
  a ≠ b ∧ ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 0)

instance instDecidableRelJellyfishCoreAdj : DecidableRel jellyfishCoreAdj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _ ∧ _)

/-- The jellyfish graph $J_{m_1, m_2}$ (`arXiv:2511.00575`, Section 2, line 697): four central
vertices `0, 1, 2, 3 : Fin 4` forming the 4-cycle `0 - 2 - 1 - 3 - 0` plus chord `2 - 3`, with
`m₁` pendant vertices attached to `.inl 0` and `m₂` pendant vertices attached to `.inl 1`. -/
def jellyfishGraph (m₁ m₂ : ℕ) : SimpleGraph (Fin 4 ⊕ (Fin m₁ ⊕ Fin m₂)) where
  Adj
    | .inl a, .inl b => jellyfishCoreAdj a b
    | .inl a, .inr (.inl _) => a = 0
    | .inl a, .inr (.inr _) => a = 1
    | .inr (.inl _), .inl b => b = 0
    | .inr (.inr _), .inl b => b = 1
    | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr _)
    | .inr (.inr _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => False
  symm.symm
    | .inl _, .inl _ => fun ⟨hne, h01, h10⟩ ↦
        ⟨hne.symm, fun ⟨h0, h1⟩ ↦ h10 ⟨h1, h0⟩, fun ⟨h1, h0⟩ ↦ h01 ⟨h0, h1⟩⟩
    | .inl _, .inr (.inl _) | .inl _, .inr (.inr _)
    | .inr (.inl _), .inl _ | .inr (.inr _), .inl _ => id
    | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr _)
    | .inr (.inr _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => False.elim
  loopless.irrefl
    | .inl _ => fun ⟨hne, _, _⟩ ↦ hne rfl
    | .inr (.inl _) | .inr (.inr _) => False.elim

@[simp] theorem jellyfishGraph_adj_inl_inl {m₁ m₂ : ℕ} {a b : Fin 4} :
    (jellyfishGraph m₁ m₂).Adj (.inl a) (.inl b) ↔ jellyfishCoreAdj a b := Iff.rfl
@[simp] theorem jellyfishGraph_adj_inl_inr_inl {m₁ m₂ : ℕ} {a : Fin 4} {i : Fin m₁} :
    (jellyfishGraph m₁ m₂).Adj (.inl a) (.inr (.inl i)) ↔ a = 0 := Iff.rfl
@[simp] theorem jellyfishGraph_adj_inl_inr_inr {m₁ m₂ : ℕ} {a : Fin 4} {j : Fin m₂} :
    (jellyfishGraph m₁ m₂).Adj (.inl a) (.inr (.inr j)) ↔ a = 1 := Iff.rfl
@[simp] theorem jellyfishGraph_adj_inr_inl_inl {m₁ m₂ : ℕ} {i : Fin m₁} {b : Fin 4} :
    (jellyfishGraph m₁ m₂).Adj (.inr (.inl i)) (.inl b) ↔ b = 0 := Iff.rfl
@[simp] theorem jellyfishGraph_adj_inr_inr_inl {m₁ m₂ : ℕ} {j : Fin m₂} {b : Fin 4} :
    (jellyfishGraph m₁ m₂).Adj (.inr (.inr j)) (.inl b) ↔ b = 1 := Iff.rfl
@[simp] theorem jellyfishGraph_adj_inr_inr {m₁ m₂ : ℕ} {x y : Fin m₁ ⊕ Fin m₂} :
    (jellyfishGraph m₁ m₂).Adj (.inr x) (.inr y) ↔ False := by
  rcases x with _ | _ <;> rcases y with _ | _ <;> exact Iff.rfl

instance instDecidableRelJellyfishGraphAdj (m₁ m₂ : ℕ) :
    DecidableRel (jellyfishGraph m₁ m₂).Adj
  | .inl a, .inl b => inferInstanceAs <| Decidable (jellyfishCoreAdj a b)
  | .inl a, .inr (.inl _) => inferInstanceAs <| Decidable (a = 0)
  | .inl a, .inr (.inr _) => inferInstanceAs <| Decidable (a = 1)
  | .inr (.inl _), .inl b => inferInstanceAs <| Decidable (b = 0)
  | .inr (.inr _), .inl b => inferInstanceAs <| Decidable (b = 1)
  | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr _)
  | .inr (.inr _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) =>
      inferInstanceAs <| Decidable False

/-- Symmetry isomorphism `jellyfishGraph m₁ m₂ ≃g jellyfishGraph m₂ m₁` swapping `(0, 2)` with
`(1, 3)` and exchanging the two pendant stars. -/
def jellyfishGraphCommIso (m₁ m₂ : ℕ) : jellyfishGraph m₁ m₂ ≃g jellyfishGraph m₂ m₁ where
  toEquiv := Equiv.sumCongr
    ⟨fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2, fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2,
     fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    (Equiv.sumComm (Fin m₁) (Fin m₂))
  map_rel_iff' {x y} := by
    rcases x with a | (i | j) <;> rcases y with b | (i' | j') <;> first
      | (fin_cases a <;> fin_cases b <;> simp [jellyfishCoreAdj])
      | (fin_cases a <;> simp) | (fin_cases b <;> simp) | simp

private def jellyfishCoreFinset (m₁ m₂ : ℕ) : Finset (Sym2 (Fin 4 ⊕ (Fin m₁ ⊕ Fin m₂))) :=
  {s(.inl 0, .inl 2), s(.inl 2, .inl 1), s(.inl 1, .inl 3), s(.inl 3, .inl 0), s(.inl 2, .inl 3)}
private def jellyfishLeftEdge (m₁ m₂ : ℕ) (i : Fin m₁) : Sym2 (Fin 4 ⊕ (Fin m₁ ⊕ Fin m₂)) :=
  s(.inl 0, .inr (.inl i))
private def jellyfishRightEdge (m₁ m₂ : ℕ) (j : Fin m₂) : Sym2 (Fin 4 ⊕ (Fin m₁ ⊕ Fin m₂)) :=
  s(.inl 1, .inr (.inr j))

private lemma jellyfishLeftEdge_injective (m₁ m₂ : ℕ) :
    Function.Injective (jellyfishLeftEdge m₁ m₂) := fun i j h ↦ by
  simp only [jellyfishLeftEdge, Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq,
    reduceCtorEq, false_and, or_false] at h; exact h.2

private lemma jellyfishRightEdge_injective (m₁ m₂ : ℕ) :
    Function.Injective (jellyfishRightEdge m₁ m₂) := fun i j h ↦ by
  simp only [jellyfishRightEdge, Sym2.eq_iff, Sum.inr.injEq,
    reduceCtorEq, false_and, or_false] at h; exact h.2

private lemma jellyfishCoreAdj_iff_sym2 (a b : Fin 4) :
    jellyfishCoreAdj a b ↔
      (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∨
      (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 0 ∨ a = 0 ∧ b = 3) ∨
      (a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) := by fin_cases a <;> fin_cases b <;> decide

private lemma edgeFinset_jellyfishGraph_eq (m₁ m₂ : ℕ)
    (inst : Fintype (jellyfishGraph m₁ m₂).edgeSet) :
    @SimpleGraph.edgeFinset _ (jellyfishGraph m₁ m₂) inst =
      jellyfishCoreFinset m₁ m₂ ∪
        ((Finset.univ : Finset (Fin m₁)).image (jellyfishLeftEdge m₁ m₂) ∪
          (Finset.univ : Finset (Fin m₂)).image (jellyfishRightEdge m₁ m₂)) := by
  rw [Subsingleton.elim inst (jellyfishGraph m₁ m₂).fintypeEdgeSet]
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, jellyfishCoreFinset, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    rcases x with a | (i | j) <;> rcases y with b | (i' | j')
    · simp [jellyfishCoreAdj_iff_sym2, jellyfishLeftEdge, jellyfishRightEdge]
    · simp only [jellyfishGraph_adj_inl_inr_inl, Fin.isValue, jellyfishLeftEdge,
        jellyfishRightEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, and_false, Prod.swap_prod_mk, or_self, or_false, false_or,
        exists_eq_right, exists_false]; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · simp only [jellyfishGraph_adj_inl_inr_inr, Fin.isValue, jellyfishLeftEdge,
        jellyfishRightEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, and_false, Prod.swap_prod_mk, or_self, or_false, false_or,
        exists_eq_right, exists_false]; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · simp only [jellyfishGraph_adj_inr_inl_inl, Fin.isValue, jellyfishLeftEdge,
        jellyfishRightEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, and_false, false_and, Prod.swap_prod_mk, or_self,
        or_false, false_or, exists_eq_right, exists_false]; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · simp [jellyfishLeftEdge, jellyfishRightEdge]
    · simp [jellyfishLeftEdge, jellyfishRightEdge]
    · simp only [jellyfishGraph_adj_inr_inr_inl, Fin.isValue, jellyfishLeftEdge,
        jellyfishRightEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, and_false, false_and, Prod.swap_prod_mk, or_self,
        false_or, exists_eq_right, exists_false]; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · simp [jellyfishLeftEdge, jellyfishRightEdge]
    · simp [jellyfishLeftEdge, jellyfishRightEdge]

private lemma jellyfish_edges_disjoint (m₁ m₂ : ℕ) :
    Disjoint (jellyfishCoreFinset m₁ m₂)
      ((Finset.univ : Finset (Fin m₁)).image (jellyfishLeftEdge m₁ m₂) ∪
        (Finset.univ : Finset (Fin m₂)).image (jellyfishRightEdge m₁ m₂)) ∧
    Disjoint ((Finset.univ : Finset (Fin m₁)).image (jellyfishLeftEdge m₁ m₂))
      ((Finset.univ : Finset (Fin m₂)).image (jellyfishRightEdge m₁ m₂)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro e hc hp
    simp only [jellyfishCoreFinset, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hc hp
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [jellyfishLeftEdge, jellyfishRightEdge] at h
  · rw [Finset.disjoint_left]; intro e hl hr
    rcases Finset.mem_image.mp hl with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hr with ⟨_, _, h⟩
    simp [jellyfishLeftEdge, jellyfishRightEdge] at h

/-- The jellyfish graph $J_{m_1, m_2}$ has `m₁ + m₂ + 5` edges. -/
theorem graphEdgeCount_jellyfishGraph (m₁ m₂ : ℕ) :
    graphEdgeCount (jellyfishGraph m₁ m₂) = m₁ + m₂ + 5 := by
  obtain ⟨hd1, hd2⟩ := jellyfish_edges_disjoint m₁ m₂
  have hcore : (jellyfishCoreFinset m₁ m₂).card = 5 := by
    unfold jellyfishCoreFinset; repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sum.inl.injEq,
      not_or]; decide
  rw [graphEdgeCount_def]
  rw [edgeFinset_jellyfishGraph_eq m₁ m₂ _, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, hcore,
    Finset.card_image_of_injective _ (jellyfishLeftEdge_injective m₁ m₂),
    Finset.card_image_of_injective _ (jellyfishRightEdge_injective m₁ m₂),
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]; omega

private lemma parityEvenEdgeCount_jellyfishGraph (m₁ m₂ : ℕ)
    (c : Fin 4 ⊕ (Fin m₁ ⊕ Fin m₂) → ZMod 2) :
    parityEvenEdgeCount (jellyfishGraph m₁ m₂) c =
      (if c (.inl 0) + c (.inl 2) = 0 then 1 else 0) +
      (if c (.inl 2) + c (.inl 1) = 0 then 1 else 0) +
      (if c (.inl 1) + c (.inl 3) = 0 then 1 else 0) +
      (if c (.inl 3) + c (.inl 0) = 0 then 1 else 0) +
      (if c (.inl 2) + c (.inl 3) = 0 then 1 else 0) +
      ((Finset.univ : Finset (Fin m₁)).filter (fun i ↦ c (.inl 0) + c (.inr (.inl i)) = 0)).card +
      ((Finset.univ : Finset (Fin m₂)).filter
        (fun j ↦ c (.inl 1) + c (.inr (.inr j)) = 0)).card := by
  obtain ⟨hd1, hd2⟩ := jellyfish_edges_disjoint m₁ m₂
  rw [parityEvenEdgeCount_def]
  rw [edgeFinset_jellyfishGraph_eq m₁ m₂ _, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
    Finset.filter_image, Finset.card_image_of_injective _ (jellyfishLeftEdge_injective m₁ m₂),
    Finset.filter_image, Finset.card_image_of_injective _ (jellyfishRightEdge_injective m₁ m₂)]
  unfold jellyfishCoreFinset
  rw [card_insert_filter_prop _ _ (by simp only [Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff, Sum.inl.injEq, not_or]; decide),
    card_insert_filter_prop _ _ (by simp only [Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff, Sum.inl.injEq, not_or]; decide),
    card_insert_filter_prop _ _ (by simp only [Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff, Sum.inl.injEq, not_or]; decide),
    card_insert_filter_prop _ _ (by simp only [Finset.mem_singleton, Sym2.eq_iff,
        Sum.inl.injEq, Fin.ext_iff, not_or]; decide),
    Finset.filter_singleton]
  simp only [jellyfishLeftEdge, jellyfishRightEdge, parityEdgeVal_mk]
  by_cases hc23 : c (.inl 2) + c (.inl 3) = 0 <;> simp [hc23, add_assoc] <;> rfl

private def jellyfishParity (m₁ m₂ k₁ k₂ : ℕ) (v₀ v₁ v₂ v₃ : ZMod 2) :
    Fin 4 ⊕ (Fin m₁ ⊕ Fin m₂) → ZMod 2
  | .inl 0 => v₀ | .inl 1 => v₁ | .inl 2 => v₂ | .inl 3 => v₃
  | .inr (.inl i) => if i.val < k₁ then 0 else 1
  | .inr (.inr j) => if j.val < k₂ then 0 else 1

private lemma jellyfishParity_counts {m₁ m₂ k₁ k₂ : ℕ} (hk1 : k₁ ≤ m₁) (hk2 : k₂ ≤ m₂)
    (v₀ v₁ v₂ v₃ : ZMod 2) :
    parityEvenVertexCount (jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃) =
      (if v₀ = 0 then 1 else 0) + (if v₁ = 0 then 1 else 0) +
      (if v₂ = 0 then 1 else 0) + (if v₃ = 0 then 1 else 0) + k₁ + k₂ ∧
    parityOddVertexCount (jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃) =
      (if v₀ = 1 then 1 else 0) + (if v₁ = 1 then 1 else 0) +
      (if v₂ = 1 then 1 else 0) + (if v₃ = 1 then 1 else 0) + (m₁ - k₁) + (m₂ - k₂) ∧
    parityEdgeImbalance (jellyfishGraph m₁ m₂) (jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃) =
      2 * ((if v₀ + v₂ = 0 then 1 else 0) + (if v₂ + v₁ = 0 then 1 else 0) +
        (if v₁ + v₃ = 0 then 1 else 0) + (if v₃ + v₀ = 0 then 1 else 0) +
        (if v₂ + v₃ = 0 then 1 else 0) : ℤ) - 5 +
      (if v₀ = 0 then 2 * (k₁ : ℤ) - m₁ else (m₁ : ℤ) - 2 * k₁) +
      (if v₁ = 0 then 2 * (k₂ : ℤ) - m₂ else (m₂ : ℤ) - 2 * k₂) := by
  have hev : parityEvenVertexCount (jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃) =
      (if v₀ = 0 then 1 else 0) + (if v₁ = 0 then 1 else 0) +
      (if v₂ = 0 then 1 else 0) + (if v₃ = 0 then 1 else 0) + k₁ + k₂ := by
    rw [parityEvenVertexCount_def]
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_four]
    rcases zmod_two_cases v₀ with rfl | rfl <;> rcases zmod_two_cases v₁ with rfl | rfl <;>
      rcases zmod_two_cases v₂ with rfl | rfl <;> rcases zmod_two_cases v₃ with rfl | rfl <;>
      simp [jellyfishParity, card_fin_lt m₁ k₁ hk1, card_fin_lt m₂ k₂ hk2] <;> omega
  refine ⟨hev, ?_, ?_⟩
  · have hsum := parityEvenVertexCount_add_parityOddVertexCount
      (jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃)
    rw [hev, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hsum
    rcases zmod_two_cases v₀ with rfl | rfl <;> rcases zmod_two_cases v₁ with rfl | rfl <;>
      rcases zmod_two_cases v₂ with rfl | rfl <;> rcases zmod_two_cases v₃ with rfl | rfl <;>
      simp at hsum ⊢ <;> omega
  · have hL : ((Finset.univ : Finset (Fin m₁)).filter
        (fun i ↦ jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃ (.inl 0) +
          jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃ (.inr (.inl i)) = 0)).card =
        if v₀ = 0 then k₁ else m₁ - k₁ := by convert card_filter_jellyfishStar m₁ k₁ hk1 v₀ <;> rfl
    have hR : ((Finset.univ : Finset (Fin m₂)).filter
        (fun j ↦ jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃ (.inl 1) +
          jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃ (.inr (.inr j)) = 0)).card =
        if v₁ = 0 then k₂ else m₂ - k₂ := by convert card_filter_jellyfishStar m₂ k₂ hk2 v₁ <;> rfl
    rw [parityEdgeImbalance_eq_two_mul_sub, graphEdgeCount_jellyfishGraph,
      parityEvenEdgeCount_jellyfishGraph, hL, hR]
    rcases zmod_two_cases v₀ with rfl | rfl <;> rcases zmod_two_cases v₁ with rfl | rfl <;>
      rcases zmod_two_cases v₂ with rfl | rfl <;> rcases zmod_two_cases v₃ with rfl | rfl <;>
      simp [jellyfishParity, zmod_two_eval] <;> omega

private lemma isPerrinCordial_jellyfishGraph_inst {m₁ m₂ k₁ k₂ : ℕ}
    (hk1 : k₁ ≤ m₁) (hk2 : k₂ ≤ m₂) (v₀ v₁ v₂ v₃ : ZMod 2)
    (h1 : (if v₀ = 0 then 1 else 0) + (if v₁ = 0 then 1 else 0) +
      (if v₂ = 0 then 1 else 0) + (if v₃ = 0 then 1 else 0) + k₁ + k₂ ≤
      evenPerrinCount (m₁ + m₂ + 4))
    (h2 : (if v₀ = 1 then 1 else 0) + (if v₁ = 1 then 1 else 0) +
      (if v₂ = 1 then 1 else 0) + (if v₃ = 1 then 1 else 0) + (m₁ - k₁) + (m₂ - k₂) ≤
      oddPerrinCount (m₁ + m₂ + 4))
    (h3 : |2 * ((if v₀ + v₂ = 0 then 1 else 0) + (if v₂ + v₁ = 0 then 1 else 0) +
      (if v₁ + v₃ = 0 then 1 else 0) + (if v₃ + v₀ = 0 then 1 else 0) +
      (if v₂ + v₃ = 0 then 1 else 0) : ℤ) - 5 +
      (if v₀ = 0 then 2 * (k₁ : ℤ) - m₁ else (m₁ : ℤ) - 2 * k₁) +
      (if v₁ = 0 then 2 * (k₂ : ℤ) - m₂ else (m₂ : ℤ) - 2 * k₂)| ≤ 1) :
    IsPerrinCordial (jellyfishGraph m₁ m₂) := by
  obtain ⟨hev, hodd, himb⟩ := jellyfishParity_counts hk1 hk2 v₀ v₁ v₂ v₃
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, show 4 + (m₁ + m₂) = m₁ + m₂ + 4 by omega]
  exact ⟨jellyfishParity m₁ m₂ k₁ k₂ v₀ v₁ v₂ v₃, hev ▸ h1, hodd ▸ h2, himb ▸ h3⟩

private lemma isPerrinCordial_jellyfishGraph_core {m₁ m₂ S : ℕ} {d : ℤ}
    (hlow1 : -(S : ℤ) ≤ d) (hlow2 : (S : ℤ) - 2 * (m₂ : ℤ) ≤ d)
    (hhigh1 : d ≤ (S : ℤ)) (hhigh2 : d ≤ 2 * (m₁ : ℤ) - (S : ℤ))
    (hpar : (d - (S : ℤ)) % 2 = 0) (hEv : S + 1 ≤ evenPerrinCount (m₁ + m₂ + 4))
    (hOdd : (m₁ + m₂) - S + 3 ≤ oddPerrinCount (m₁ + m₂ + 4))
    (hImb1 : -1 ≤ (m₁ : ℤ) - (m₂ : ℤ) - 2 * d + 1)
    (hImb2 : (m₁ : ℤ) - (m₂ : ℤ) - 2 * d + 1 ≤ 1) :
    IsPerrinCordial (jellyfishGraph m₁ m₂) := by
  obtain ⟨k₁, k₂, hk1, hk2, hsum, hdiff⟩ := exists_split_counts hlow1 hlow2 hhigh1 hhigh2 hpar
  refine isPerrinCordial_jellyfishGraph_inst hk1 hk2 1 0 1 1
    (by simp only [one_ne_zero, ↓reduceIte]; omega) (by simp only [zero_ne_one, ↓reduceIte]; omega)
    (by rw [abs_le]; simp only [zmod_two_eval, one_ne_zero, ↓reduceIte]; omega)

private lemma jellyfish_perrin_arith_even {m₁ t E O : ℕ}
    (hm1 : 1 ≤ m₁) (hge5 : 5 ≤ 2 * m₁ + 2 * t)
    (hE : evenPerrinCount (2 * m₁ + 2 * t + 4) = E) (hO : oddPerrinCount (2 * m₁ + 2 * t + 4) = O) :
    3 ≤ E ∧ E + O = 2 * m₁ + 2 * t + 5 ∧ t + 3 ≤ O := by
  have hsum := evenPerrinCount_add_oddPerrinCount (2 * m₁ + 2 * t + 4)
  have hmod := evenPerrinCount_mod_seven (2 * m₁ + 2 * t + 4)
  have hlt : (2 * m₁ + 2 * t + 4) % 7 < 7 := Nat.mod_lt _ (by omega)
  rw [hE, hO] at hsum; rw [hE] at hmod
  interval_cases hr : (2 * m₁ + 2 * t + 4) % 7 <;> simp_all <;> omega

private lemma jellyfish_perrin_arith_odd {m₁ t E O : ℕ} (hm1 : 1 ≤ m₁)
    (hE : evenPerrinCount (2 * m₁ + 2 * t + 5) = E) (hO : oddPerrinCount (2 * m₁ + 2 * t + 5) = O) :
    3 ≤ E ∧ E + O = 2 * m₁ + 2 * t + 6 ∧ t + 4 ≤ O := by
  have hsum := evenPerrinCount_add_oddPerrinCount (2 * m₁ + 2 * t + 5)
  have hmod := evenPerrinCount_mod_seven (2 * m₁ + 2 * t + 5)
  have hlt : (2 * m₁ + 2 * t + 5) % 7 < 7 := Nat.mod_lt _ (by omega)
  rw [hE, hO] at hsum; rw [hE] at hmod
  interval_cases hr : (2 * m₁ + 2 * t + 5) % 7 <;> simp_all <;> omega

private lemma isPerrinCordial_jellyfishGraph_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (hub : m₂ - m₁ ≤ 2 * evenPerrinCount (m₁ + m₂ + 4)) :
    IsPerrinCordial (jellyfishGraph m₁ m₂) := by
  by_cases hm1 : m₁ = 0
  · subst hm1
    by_cases hsmall : m₂ ≤ 10 ∨ m₂ = 13 ∨ m₂ = 15
    · exact isPerrinCordial_jellyfishGraph_inst (k₁ := 0) (k₂ := (m₂ + 1) / 2)
        (by omega) (by omega) 1 0 0 1
        (by rcases hsmall with h | rfl | rfl <;> first | (interval_cases m₂ <;> decide) | decide)
        (by rcases hsmall with h | rfl | rfl <;> first | (interval_cases m₂ <;> decide) | decide)
        (by rcases hsmall with h | rfl | rfl <;> first | (interval_cases m₂ <;> decide) | decide)
    · have hm2_ge : 11 ≤ m₂ ∧ m₂ ≠ 13 ∧ m₂ ≠ 15 := by omega
      let S : ℕ := min (evenPerrinCount (m₂ + 4) - 1) (m₂ / 2)
      have hf : S + 1 ≤ evenPerrinCount (m₂ + 4) ∧ m₂ - S + 3 ≤ oddPerrinCount (m₂ + 4) ∧
          -1 ≤ -(m₂ : ℤ) - 2 * -(S : ℤ) + 1 ∧ -(m₂ : ℤ) - 2 * -(S : ℤ) + 1 ≤ 1 := by
        have hsum := evenPerrinCount_add_oddPerrinCount (m₂ + 4)
        have hmod := evenPerrinCount_mod_seven (m₂ + 4)
        have hlt7 : (m₂ + 4) % 7 < 7 := Nat.mod_lt _ (by omega)
        dsimp only [S]
        interval_cases hr : (m₂ + 4) % 7 <;> simp_all <;> omega
      exact isPerrinCordial_jellyfishGraph_core (S := S) (d := -(S : ℤ))
        (by omega) (by dsimp only [S]; omega) (by omega) (by omega) (by omega)
        (by simpa using hf.1) (by simpa using hf.2.1)
        (by simpa using hf.2.2.1) (by simpa using hf.2.2.2)
  · by_cases hlt5 : m₁ + m₂ < 5
    · have hm1' : m₁ < 5 := by omega
      have hm2' : m₂ < 5 := by omega
      interval_cases m₁ <;> interval_cases m₂ <;> first
        | omega
        | exact isPerrinCordial_jellyfishGraph_inst (k₁ := 1) (k₂ := 1) (by omega) (by omega)
            1 0 1 1 (by decide) (by decide) (by decide)
    · by_cases hpar_m : (m₂ - m₁) % 2 = 0
      · obtain ⟨t, rfl⟩ : ∃ t, m₂ = m₁ + 2 * t := ⟨(m₂ - m₁) / 2, by omega⟩
        obtain ⟨hE3, hEO, htO⟩ :=
          jellyfish_perrin_arith_even (m₁ := m₁) (t := t) (by omega) (by omega) rfl rfl
        set E := evenPerrinCount (2 * m₁ + 2 * t + 4)
        set O := oddPerrinCount (2 * m₁ + 2 * t + 4)
        have htE : t ≤ E := by
          rw [show m₁ + (m₁ + 2 * t) + 4 = 2 * m₁ + 2 * t + 4 by omega] at hub; omega
        let S : ℕ := min (E - 1) (2 * m₁ + t)
        let d : ℤ := if (-(t : ℤ) - (S : ℤ)) % 2 = 0 then -(t : ℤ)
          else if t ≤ S then -(t : ℤ) + 1 else -(S : ℤ)
        refine isPerrinCordial_jellyfishGraph_core (S := S) (d := d)
          ?_ ?_ ?_ ?_ (by dsimp only [d]; split_ifs with h1 h2 <;> omega)
          (by rw [show m₁ + (m₁ + 2 * t) + 4 = 2 * m₁ + 2 * t + 4 by omega]; dsimp only [S]; omega)
          (by rw [show m₁ + (m₁ + 2 * t) + 4 = 2 * m₁ + 2 * t + 4 by omega]; dsimp only [S]; omega)
          ?_ ?_
        all_goals (dsimp only [S, d]; split_ifs <;> omega)
      · obtain ⟨t, rfl⟩ : ∃ t, m₂ = m₁ + 2 * t + 1 := ⟨(m₂ - m₁) / 2, by omega⟩
        obtain ⟨hE3, hEO, htO⟩ := jellyfish_perrin_arith_odd (m₁ := m₁) (t := t) (by omega) rfl rfl
        set E := evenPerrinCount (2 * m₁ + 2 * t + 5)
        set O := oddPerrinCount (2 * m₁ + 2 * t + 5)
        have htE : t + 1 ≤ E := by
          rw [show m₁ + (m₁ + 2 * t + 1) + 4 = 2 * m₁ + 2 * t + 5 by omega] at hub; omega
        let S₀ : ℕ := min (E - 1) (2 * m₁ + t)
        let S : ℕ := if (-(t : ℤ) - (S₀ : ℤ)) % 2 = 0 then S₀ else S₀ - 1
        refine isPerrinCordial_jellyfishGraph_core (S := S) (d := -(t : ℤ))
          ?_ ?_ ?_ ?_ (by dsimp only [S]; split_ifs with h <;> (dsimp only [S₀]; omega))
          (by rw [show m₁ + (m₁ + 2 * t + 1) + 4 = 2 * m₁ + 2 * t + 5 by omega]
              dsimp only [S]; split_ifs <;> (dsimp only [S₀]; omega))
          (by rw [show m₁ + (m₁ + 2 * t + 1) + 4 = 2 * m₁ + 2 * t + 5 by omega]
              dsimp only [S]; split_ifs <;> (dsimp only [S₀]; omega)) ?_ ?_
        all_goals ((try dsimp only [S]); (try split_ifs) <;> ((try dsimp only [S₀]); omega))

/-- Exact necessary-and-sufficient characterization of Perrin cordiality for jellyfish graphs
$J_{m_1, m_2}$ (`jellyfishGraph m₁ m₂`), sharpening Theorem 2.13 (`arXiv:2511.00575v1`,
lines 733–757). -/
theorem isPerrinCordial_jellyfishGraph_iff (m₁ m₂ : ℕ) :
    IsPerrinCordial (jellyfishGraph m₁ m₂) ↔
      |(m₂ : ℤ) - (m₁ : ℤ)| ≤ 2 * (evenPerrinCount (m₁ + m₂ + 4) : ℤ) := by
  constructor
  · intro h
    rw [isPerrinCordial_iff_exists_parity, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      show 4 + (m₁ + m₂) = m₁ + m₂ + 4 by omega] at h
    rcases h with ⟨c, hev, _, himb⟩
    let v₀ := c (.inl 0); let v₁ := c (.inl 1); let v₂ := c (.inl 2); let v₃ := c (.inl 3)
    let k₁ := ((Finset.univ : Finset (Fin m₁)).filter (fun i ↦ c (.inr (.inl i)) = 0)).card
    let k₂ := ((Finset.univ : Finset (Fin m₂)).filter (fun j ↦ c (.inr (.inr j)) = 0)).card
    have hk1 : k₁ ≤ m₁ := (Finset.card_filter_le _ _).trans (by simp)
    have hk2 : k₂ ≤ m₂ := (Finset.card_filter_le _ _).trans (by simp)
    have hev_eq : parityEvenVertexCount c =
        (if v₀ = 0 then 1 else 0) + (if v₁ = 0 then 1 else 0) +
        (if v₂ = 0 then 1 else 0) + (if v₃ = 0 then 1 else 0) + k₁ + k₂ := by
      rw [parityEvenVertexCount_def, Finset.card_filter, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fin.sum_univ_four]
      simp only [Fin.isValue, ← Finset.card_filter, v₀, v₁, v₂, v₃, k₁, k₂]; omega
    have himb_eq : parityEdgeImbalance (jellyfishGraph m₁ m₂) c =
        2 * ((if v₀ + v₂ = 0 then 1 else 0) + (if v₂ + v₁ = 0 then 1 else 0) +
          (if v₁ + v₃ = 0 then 1 else 0) + (if v₃ + v₀ = 0 then 1 else 0) +
          (if v₂ + v₃ = 0 then 1 else 0) : ℤ) - 5 +
        (if v₀ = 0 then 2 * (k₁ : ℤ) - m₁ else (m₁ : ℤ) - 2 * k₁) +
        (if v₁ = 0 then 2 * (k₂ : ℤ) - m₂ else (m₂ : ℤ) - 2 * k₂) := by
      rw [parityEdgeImbalance_eq_two_mul_sub, graphEdgeCount_jellyfishGraph,
        parityEvenEdgeCount_jellyfishGraph, card_filter_add_star, Fintype.card_fin,
        card_filter_add_star, Fintype.card_fin]
      have hL : ∀ (inst : DecidablePred (fun i : Fin m₁ ↦ c (.inr (.inl i)) = 0)),
          (@Finset.filter _ _ inst Finset.univ).card = k₁ := fun _ ↦ by
        dsimp only [k₁]; congr 1; ext x; simp
      have hR : ∀ (inst : DecidablePred (fun j : Fin m₂ ↦ c (.inr (.inr j)) = 0)),
          (@Finset.filter _ _ inst Finset.univ).card = k₂ := fun _ ↦ by
        dsimp only [k₂]; congr 1; ext x; simp
      clear_value k₁ k₂; rw [hL, hR]; dsimp only [v₀, v₁, v₂, v₃]
      rcases zmod_two_cases (c (.inl 0)) with h0 | h0 <;>
        rcases zmod_two_cases (c (.inl 1)) with h1 | h1 <;>
        · simp only [h0, h1, one_ne_zero, ↓reduceIte]; push_cast; omega
    rw [hev_eq] at hev; rw [himb_eq, abs_le] at himb; rw [abs_le]
    rcases zmod_two_cases v₀ with hv₀ | hv₀ <;> rcases zmod_two_cases v₁ with hv₁ | hv₁ <;>
      rcases zmod_two_cases v₂ with hv₂ | hv₂ <;> rcases zmod_two_cases v₃ with hv₃ | hv₃ <;>
      · simp only [hv₀, hv₁, hv₂, hv₃, zmod_two_eval, one_ne_zero, ↓reduceIte] at hev himb
        omega
  · intro h
    rw [abs_le] at h
    by_cases hle : m₁ ≤ m₂
    · exact isPerrinCordial_jellyfishGraph_of_le hle (by omega)
    · exact IsPerrinCordial.of_iso (jellyfishGraphCommIso m₂ m₁)
        (isPerrinCordial_jellyfishGraph_of_le (by omega) (by
          rw [show m₂ + m₁ + 4 = m₁ + m₂ + 4 by omega]; omega))

/-- Repaired Theorem 2.13 (`arXiv:2511.00575v1`, lines 733–735): the jellyfish graph
$J_{m_1, m_2}$ is Perrin cordial whenever $m_2 \le 13 m_1 + 38$ and $m_1 \le 13 m_2 + 38$. -/
theorem isPerrinCordial_jellyfishGraph_of_bound {m₁ m₂ : ℕ}
    (h1 : m₂ ≤ 13 * m₁ + 38) (h2 : m₁ ≤ 13 * m₂ + 38) :
    IsPerrinCordial (jellyfishGraph m₁ m₂) := by
  rw [isPerrinCordial_jellyfishGraph_iff, abs_le]
  have hmod := evenPerrinCount_mod_seven (m₁ + m₂ + 4)
  have hlt7 : (m₁ + m₂ + 4) % 7 < 7 := Nat.mod_lt _ (by omega)
  interval_cases hr : (m₁ + m₂ + 4) % 7 <;> simp_all <;> omega

/-- Every diagonal jellyfish graph $J_{m, m}$ is Perrin cordial (`arXiv:2511.00575v1`,
Theorem 2.13). -/
theorem isPerrinCordial_jellyfishGraph_diag (m : ℕ) :
    IsPerrinCordial (jellyfishGraph m m) :=
  isPerrinCordial_jellyfishGraph_of_bound (by omega) (by omega)

/-- Sharp positive witness beyond the linear sufficient bound $m_2 \le 13 m_1 + 38$:
$J_{0, 50}$ is Perrin cordial since $|50 - 0| = 50 \le 50 = 2 E_{54}$. -/
theorem isPerrinCordial_jellyfishGraph_0_50 : IsPerrinCordial (jellyfishGraph 0 50) := by
  rw [isPerrinCordial_jellyfishGraph_iff]; decide

/-- Counterexample to Theorem 2.13 (`arXiv:2511.00575v1`, lines 733–735): the jellyfish graph
$J_{0, 39}$ (`m₂ = 39 = 13 * 0 + 39`) is not Perrin cordial. -/
theorem not_isPerrinCordial_jellyfishGraph_0_39 : ¬ IsPerrinCordial (jellyfishGraph 0 39) := by
  rw [isPerrinCordial_jellyfishGraph_iff]; decide

/-- Counterexample to Theorem 2.13 (`arXiv:2511.00575v1`, lines 733–735): the jellyfish graph
$J_{0, 49}$ (`m₂ = 49 = 7 * 7`, the first `7p` case violating `m₂ ≤ 13 * m₁ + 38`) is not Perrin
cordial. -/
theorem not_isPerrinCordial_jellyfishGraph_0_49 : ¬ IsPerrinCordial (jellyfishGraph 0 49) := by
  rw [isPerrinCordial_jellyfishGraph_iff]; decide

/-- Positive-pendant counterexample to Theorem 2.13 (`arXiv:2511.00575v1`, lines 733–757):
$J_{7, 140}$ (`m₁ = 7 * 1`, `m₂ = 7 * 20`) is not Perrin cordial since
$|140 - 7| = 133 > 132 = 2 E_{151}$. -/
theorem not_isPerrinCordial_jellyfishGraph_7_140 : ¬ IsPerrinCordial (jellyfishGraph 7 140) := by
  rw [isPerrinCordial_jellyfishGraph_iff]
  have hE : evenPerrinCount (7 + 140 + 4) = 66 := by
    simpa using evenPerrinCount_eq 21 4 (by omega)
  rw [hE]
  decide

/-- Disproof of Theorem 2.13 (`arXiv:2511.00575v1`, lines 733–735) even when restricted to
positive pendant counts `1 ≤ m₁` and `1 ≤ m₂`, witnessed by `(m₁, m₂) = (7, 140)`. -/
theorem not_theorem_2_13 :
    ¬ (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → IsPerrinCordial (jellyfishGraph m₁ m₂)) :=
  fun h ↦ not_isPerrinCordial_jellyfishGraph_7_140 (h 7 140 (by omega) (by omega))

/-- Standing-hypothesis non-vacuity witness for Theorem 2.13 (`1 ≤ m₁`, `1 ≤ m₂`), matching
$J_{7,7}$ in Figure 5 (`main.tex`, lines 698–732). -/
theorem exists_jellyfishGraph_nonvacuous :
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ IsPerrinCordial (jellyfishGraph m₁ m₂) :=
  ⟨7, 7, by omega, by omega, isPerrinCordial_jellyfishGraph_diag 7⟩

end Papers.arxiv_2511_00575
