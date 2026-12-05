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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import PaperLib.Combinatorics.SimpleGraph.CordialLabeling

/-!
# Foundations of Perrin Cordial Labeling

This module formalizes classical cordial labeling, the reindexed Perrin sequence $P_n$, its
7-periodic parity distribution on $\{P_0, P_1, \dots, P_n\}$, and the definition of Perrin cordial
labelings of finite simple graphs from Mitra and Bhoumik (`arXiv:2511.00575v1`,
Definitions 1.1–1.3 and Section 2).

## Main declarations

- `IsCordialLabeling`, `IsCordial`: transparent recalls of classical cordial labeling
  (`SimpleGraph.IsCordialLabeling`, `SimpleGraph.IsCordial`), together with
  `isCordialLabeling_iff_parityCounts`.
- `perrin`: the reindexed Perrin sequence $P_0 = 0, P_1 = 3, P_2 = 0, P_3 = 2$ with
  $P_{n+4} = P_{n+2} + P_{n+1}$, and `perrin_three_ne_one_add_zero`.
- `perrin_parity_add_seven`: period-7 parity recurrence $P_{n+8} \equiv P_{n+1} \pmod 2$.
- `evenPerrinCount`, `oddPerrinCount`: counts of even and odd terms in $(P_0, \dots, P_n)$,
  together with their exact closed forms `evenPerrinCount_eq` and `oddPerrinCount_eq`.
- `IsPerrinCordialLabeling`, `IsPerrinCordial`: Perrin cordiality of a finite `SimpleGraph`,
  together with the explicit witness `exists_nontrivial_perrinCordialLabeling`.
- `isPerrinCordial_iff_exists_parity`: characterization of `IsPerrinCordial G` in terms of
  `ZMod 2`-valued vertex parity assignments.
- `exists_split_counts`: constructive splitting lemma for choosing two bounded natural numbers with
  prescribed sum and difference.

## Source correspondence

- Definition 1.1 (`main.tex`, lines 167–174): `IsCordialLabeling`, `IsCordial`,
  `isCordialLabeling_iff_parityCounts`.
- Definition 1.2 (`main.tex`, lines 184–187): `perrin`, `perrin_three_ne_one_add_zero`.
- Definition 1.3 (`main.tex`, lines 189–192): `IsPerrinCordialLabeling`, `IsPerrinCordial`,
  `exists_nontrivial_perrinCordialLabeling`.
- Section 2 parity count formula (`main.tex`, lines 203–211): `evenPerrinCount_eq`.

## Formalization Notes

- Definition 1.2 (`main.tex`, line 186) states the recurrence $P_n = P_{n-2} + P_{n-3}$ "(for
  $n \ge 2$)" while listing $P_0 = 0, P_1 = 3, P_2 = 0, P_3 = 2, P_4 = 3, P_5 = 2, P_6 = 5$; the
  recurrence applies for $n \ge 4$ after the four initial terms $P_0, P_1, P_2, P_3$
  (`perrin_three_ne_one_add_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2511_00575

open SimpleGraph

/-! ### Reindexed Perrin sequence and parity periodicity -/

/-- The reindexed Perrin sequence $P_0 = 0, P_1 = 3, P_2 = 0, P_3 = 2$, satisfying
$P_{n+4} = P_{n+2} + P_{n+1}$ for all $n \in \mathbb{N}$ (`arXiv:2511.00575`, Definition 1.2). -/
def perrin : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 0
  | 3 => 2
  | n + 4 => perrin (n + 2) + perrin (n + 1)

@[simp] theorem perrin_zero : perrin 0 = 0 := rfl
@[simp] theorem perrin_one : perrin 1 = 3 := rfl
@[simp] theorem perrin_two : perrin 2 = 0 := rfl
@[simp] theorem perrin_three : perrin 3 = 2 := rfl

theorem perrin_add_four (n : ℕ) : perrin (n + 4) = perrin (n + 2) + perrin (n + 1) := rfl

@[simp] theorem perrin_four : perrin 4 = 3 := rfl
@[simp] theorem perrin_five : perrin 5 = 2 := rfl
@[simp] theorem perrin_six : perrin 6 = 5 := rfl
@[simp] theorem perrin_seven : perrin 7 = 5 := rfl

/-- Witness that the recurrence `P_n = P_{n-2} + P_{n-3}` fails at `n = 3`. -/
theorem perrin_three_ne_one_add_zero : perrin 3 ≠ perrin 1 + perrin 0 := by decide

/-- For all `n ≥ 4`, the reindexed Perrin sequence satisfies `P_n = P_{n-2} + P_{n-3}`
(`arXiv:2511.00575v1`, Definition 1.2). -/
theorem perrin_recurrence {n : ℕ} (hn : 4 ≤ n) :
    perrin n = perrin (n - 2) + perrin (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact perrin_add_four k

/-- The parity of `perrin (n + 1)` is periodic with period `7`. -/
theorem perrin_parity_add_seven (n : ℕ) : perrin (n + 8) % 2 = perrin (n + 1) % 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have h1 : perrin (n + 11) = perrin (n + 9) + perrin (n + 8) := perrin_add_four (n + 7)
      have h2 : perrin (n + 4) = perrin (n + 2) + perrin (n + 1) := perrin_add_four n
      have ih1 := ih (n + 1) (by omega)
      have ih2 := ih n (by omega)
      rw [h1, h2, Nat.add_mod, ih1, ih2, ← Nat.add_mod]

/-- Parity of `perrin n` as an element of `ZMod 2`. -/
def perrinParity (n : ℕ) : ZMod 2 := (perrin n : ZMod 2)

theorem perrinParity_eq_zero_iff (n : ℕ) : perrinParity n = 0 ↔ perrin n % 2 = 0 := by
  simp only [perrinParity, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma zmod_two_eq_one_iff_ne_zero (z : ZMod 2) : z = 1 ↔ ¬ z = 0 := by
  have hz : z.val < 2 := ZMod.val_lt z
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [← (ZMod.val_injective 2).eq_iff, ← (ZMod.val_injective 2).eq_iff, h1, h0]
  omega

theorem perrinParity_eq_one_iff (n : ℕ) : perrinParity n = 1 ↔ perrin n % 2 = 1 := by
  rw [zmod_two_eq_one_iff_ne_zero, perrinParity_eq_zero_iff]
  omega

theorem perrinParity_add_seven (n : ℕ) : perrinParity (n + 8) = perrinParity (n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one (perrin (n + 1)) with h | h
  · rw [(perrinParity_eq_zero_iff (n + 1)).mpr h, perrinParity_eq_zero_iff]
    exact (perrin_parity_add_seven n).trans h
  · rw [(perrinParity_eq_one_iff (n + 1)).mpr h, perrinParity_eq_one_iff]
    exact (perrin_parity_add_seven n).trans h

private lemma perrinParity_add_seven_mul (p k : ℕ) (hk : 1 ≤ k) :
    perrinParity (7 * p + k) = perrinParity k := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hstep := perrinParity_add_seven (7 * p + k - 1)
    have heq1 : 7 * p + k - 1 + 8 = 7 * (p + 1) + k := by omega
    have heq2 : 7 * p + k - 1 + 1 = 7 * p + k := by omega
    rw [heq1, heq2] at hstep
    exact hstep.trans ih

private def shiftLeftEmb (m : ℕ) : ℕ ↪ ℕ :=
  ⟨fun x ↦ m + x, fun _ _ h ↦ Nat.add_left_cancel h⟩

@[simp] private lemma shiftLeftEmb_apply (m x : ℕ) : shiftLeftEmb m x = m + x := rfl

private lemma perrinParity_seven_block (p : ℕ) :
    ((Finset.Ico (7 * p + 1) (7 * p + 8)).filter (fun i ↦ perrinParity i = 0)).card = 3 := by
  have hshift :
      (Finset.Ico (7 * p + 1) (7 * p + 8)).filter (fun i ↦ perrinParity i = 0) =
        ((Finset.Ico 1 8).filter (fun i ↦ perrinParity i = 0)).map (shiftLeftEmb (7 * p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, shiftLeftEmb_apply]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hpar⟩
      refine ⟨x - 7 * p, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hper := perrinParity_add_seven_mul p (x - 7 * p) (by omega)
      have heq : 7 * p + (x - 7 * p) = x := by omega
      rw [heq] at hper
      rwa [← hper]
    · rintro ⟨y, ⟨⟨hy1, hy2⟩, hpar⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rwa [perrinParity_add_seven_mul p y hy1]
  rw [hshift, Finset.card_map]
  decide

/-- Number of indices `i ∈ {0, 1, ..., n}` for which `perrin i` is even. -/
def evenPerrinCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i ↦ perrinParity i = 0)).card

/-- Number of indices `i ∈ {0, 1, ..., n}` for which `perrin i` is odd. -/
def oddPerrinCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i ↦ perrinParity i = 1)).card

/-- The even and odd index counts in `{0, 1, ..., n}` sum to `n + 1`. -/
theorem evenPerrinCount_add_oddPerrinCount (n : ℕ) :
    evenPerrinCount n + oddPerrinCount n = n + 1 := by
  have hcomp :
      (Finset.range (n + 1)).filter (fun i ↦ perrinParity i = 1) =
        (Finset.range (n + 1)).filter (fun i ↦ ¬ perrinParity i = 0) := by
    ext i
    simp only [Finset.mem_filter, zmod_two_eq_one_iff_ne_zero]
  unfold evenPerrinCount oddPerrinCount
  rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_range]

private lemma evenPerrinCount_seven_mul (p : ℕ) :
    evenPerrinCount (7 * p) = 3 * p + 1 := by
  induction p with
  | zero => decide
  | succ p ih =>
    have hsplit : Finset.range (7 * (p + 1) + 1) =
        Finset.range (7 * p + 1) ∪ Finset.Ico (7 * p + 1) (7 * p + 8) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (7 * p + 1)) (Finset.Ico (7 * p + 1) (7 * p + 8)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    unfold evenPerrinCount at ih ⊢
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, perrinParity_seven_block]
    omega

/-- Exact count of even Perrin numbers in `(P_0, ..., P_{7p + r})` for `r < 7`
(`arXiv:2511.00575`, Section 2). -/
theorem evenPerrinCount_eq (p r : ℕ) (hr : r < 7) :
    evenPerrinCount (7 * p + r) =
      3 * p + (if r ≤ 1 then 1 else if r = 2 then 2 else if r ≤ 4 then 3 else 4) := by
  have hsplit : Finset.range (7 * p + r + 1) =
      Finset.range (7 * p + 1) ∪ Finset.Ico (7 * p + 1) (7 * p + r + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (7 * p + 1)) (Finset.Ico (7 * p + 1) (7 * p + r + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  have htail :
      ((Finset.Ico (7 * p + 1) (7 * p + r + 1)).filter (fun i ↦ perrinParity i = 0)).card =
        ((Finset.Ico 1 (r + 1)).filter (fun i ↦ perrinParity i = 0)).card := by
    have hshift :
        (Finset.Ico (7 * p + 1) (7 * p + r + 1)).filter (fun i ↦ perrinParity i = 0) =
          ((Finset.Ico 1 (r + 1)).filter (fun i ↦ perrinParity i = 0)).map
            (shiftLeftEmb (7 * p)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, shiftLeftEmb_apply]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hpar⟩
        refine ⟨x - 7 * p, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hper := perrinParity_add_seven_mul p (x - 7 * p) (by omega)
        have heq : 7 * p + (x - 7 * p) = x := by omega
        rw [heq] at hper
        rwa [← hper]
      · rintro ⟨y, ⟨⟨hy1, hy2⟩, hpar⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rwa [perrinParity_add_seven_mul p y hy1]
    rw [hshift, Finset.card_map]
  have hbase := evenPerrinCount_seven_mul p
  unfold evenPerrinCount at hbase ⊢
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    hbase, htail]
  have hc0 : ((Finset.Ico 1 1).filter (fun i ↦ perrinParity i = 0)).card = 0 := by decide
  have hc1 : ((Finset.Ico 1 2).filter (fun i ↦ perrinParity i = 0)).card = 0 := by decide
  have hc2 : ((Finset.Ico 1 3).filter (fun i ↦ perrinParity i = 0)).card = 1 := by decide
  have hc3 : ((Finset.Ico 1 4).filter (fun i ↦ perrinParity i = 0)).card = 2 := by decide
  have hc4 : ((Finset.Ico 1 5).filter (fun i ↦ perrinParity i = 0)).card = 2 := by decide
  have hc5 : ((Finset.Ico 1 6).filter (fun i ↦ perrinParity i = 0)).card = 3 := by decide
  have hc6 : ((Finset.Ico 1 7).filter (fun i ↦ perrinParity i = 0)).card = 3 := by decide
  interval_cases r
  · rw [hc0]; simp
  · rw [hc1]; simp
  · rw [hc2]; simp
  · rw [hc3]; simp
  · rw [hc4]; simp
  · rw [hc5]; simp
  · rw [hc6]; simp

/-- Exact count of odd Perrin numbers in `(P_0, ..., P_{7p + r})` for `r < 7`. -/
theorem oddPerrinCount_eq (p r : ℕ) (hr : r < 7) :
    oddPerrinCount (7 * p + r) =
      4 * p + (if r = 0 then 0 else if r ≤ 3 then 1 else if r ≤ 5 then 2 else 3) := by
  have hsum := evenPerrinCount_add_oddPerrinCount (7 * p + r)
  have heven := evenPerrinCount_eq p r hr
  interval_cases r
  · simp only [Nat.add_zero] at hsum heven ⊢; simp at heven ⊢; omega
  · simp at heven ⊢; omega
  · simp at heven ⊢; omega
  · simp at heven ⊢; omega
  · simp at heven ⊢; omega
  · simp at heven ⊢; omega
  · simp at heven ⊢; omega

theorem one_le_evenPerrinCount (n : ℕ) : 1 ≤ evenPerrinCount n := by
  have h := evenPerrinCount_eq (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  have hdiv : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
  rw [hdiv] at h
  split_ifs at h <;> omega

theorem one_le_oddPerrinCount {n : ℕ} (hn : 1 ≤ n) : 1 ≤ oddPerrinCount n := by
  have h := oddPerrinCount_eq (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  have hdiv : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
  rw [hdiv] at h
  have hmod : n / 7 = 0 → n % 7 ≠ 0 := by omega
  split_ifs at h with h0 <;> omega

/-! ### Perrin cordial labeling of finite simple graphs -/

section GraphLabeling

variable {V : Type*} [Fintype V]

/-- Total number of edges of a finite simple graph `G`. -/
noncomputable def graphEdgeCount (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

theorem graphEdgeCount_def (G : SimpleGraph V) :
    graphEdgeCount G = by classical exact G.edgeFinset.card := rfl

/-- Induced edge parity `(perrin (ι u) + perrin (ι v)) mod 2` for an index assignment `ι`. -/
def inducedEdgeParity (ι : V ↪ Fin (Fintype.card V + 1)) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun u v ↦ perrinParity (ι u) + perrinParity (ι v), fun _ _ ↦ add_comm _ _⟩

@[simp] theorem inducedEdgeParity_mk (ι : V ↪ Fin (Fintype.card V + 1)) (u v : V) :
    inducedEdgeParity ι s(u, v) = perrinParity (ι u) + perrinParity (ι v) := rfl

theorem inducedEdgeParity_eq_natCast (ι : V ↪ Fin (Fintype.card V + 1)) (u v : V) :
    inducedEdgeParity ι s(u, v) = (((perrin (ι u) + perrin (ι v)) % 2 : ℕ) : ZMod 2) := by
  simp only [inducedEdgeParity_mk, perrinParity, ← Nat.cast_add, ZMod.natCast_mod]

/-- Number of edges of `G` with even induced label under `ι`. -/
noncomputable def evenEdgeCount (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e ↦ inducedEdgeParity ι e = 0)).card

/-- Number of edges of `G` with odd induced label under `ι`. -/
noncomputable def oddEdgeCount (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e ↦ inducedEdgeParity ι e = 1)).card

/-- Edge-label imbalance `e_f(0) - e_f(1)` for an index assignment `ι`. -/
noncomputable def edgeImbalance (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) : ℤ :=
  (evenEdgeCount G ι : ℤ) - (oddEdgeCount G ι : ℤ)

theorem evenEdgeCount_def (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) :
    evenEdgeCount G ι =
      by classical exact (G.edgeFinset.filter (fun e ↦ inducedEdgeParity ι e = 0)).card := rfl

theorem oddEdgeCount_def (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) :
    oddEdgeCount G ι =
      by classical exact (G.edgeFinset.filter (fun e ↦ inducedEdgeParity ι e = 1)).card := rfl

theorem edgeImbalance_def (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) :
    edgeImbalance G ι = (evenEdgeCount G ι : ℤ) - (oddEdgeCount G ι : ℤ) := rfl

/-- An injective index assignment `ι : V ↪ Fin (|V| + 1)` into `(P_0, ..., P_{|V|})` is a
*Perrin cordial labeling* of `G` if `|e_f(0) - e_f(1)| ≤ 1` (`arXiv:2511.00575`, Definition 1.3). -/
def IsPerrinCordialLabeling (G : SimpleGraph V) (ι : V ↪ Fin (Fintype.card V + 1)) : Prop :=
  |edgeImbalance G ι| ≤ 1

/-- A finite simple graph `G` is *Perrin cordial* if it admits a Perrin cordial labeling. -/
def IsPerrinCordial (G : SimpleGraph V) : Prop :=
  ∃ ι : V ↪ Fin (Fintype.card V + 1), IsPerrinCordialLabeling G ι

/-- Perrin cordiality is invariant under graph isomorphism. -/
theorem IsPerrinCordial.of_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : IsPerrinCordial G) : IsPerrinCordial H := by
  classical
  rcases hG with ⟨ι, hι⟩
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  let ι' : W ↪ Fin (Fintype.card W + 1) :=
    φ.symm.toEquiv.toEmbedding.trans (ι.trans (Fin.castOrderIso (by omega)).toEmbedding)
  refine ⟨ι', ?_⟩
  have heven : evenEdgeCount H ι' = evenEdgeCount G ι := by
    unfold evenEdgeCount
    refine Finset.card_bij (fun e _ ↦ Sym2.map φ.symm e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
      refine ⟨(φ.symm.map_mem_edgeSet_iff).mpr he.1, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa [ι', inducedEdgeParity] using he.2
    · intro e₁ _ e₂ _ h
      exact (Sym2.map.injective φ.symm.injective) h
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      refine ⟨Sym2.map φ e, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_edgeFinset]
        refine ⟨(φ.map_mem_edgeSet_iff).mpr he.1, ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          simpa [ι', inducedEdgeParity] using he.2
      · induction e using Sym2.ind with
        | _ a b => simp
  have hodd : oddEdgeCount H ι' = oddEdgeCount G ι := by
    unfold oddEdgeCount
    refine Finset.card_bij (fun e _ ↦ Sym2.map φ.symm e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
      refine ⟨(φ.symm.map_mem_edgeSet_iff).mpr he.1, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa [ι', inducedEdgeParity] using he.2
    · intro e₁ _ e₂ _ h
      exact (Sym2.map.injective φ.symm.injective) h
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      refine ⟨Sym2.map φ e, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_edgeFinset]
        refine ⟨(φ.map_mem_edgeSet_iff).mpr he.1, ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          simpa [ι', inducedEdgeParity] using he.2
      · induction e using Sym2.ind with
        | _ a b => simp
  unfold IsPerrinCordialLabeling edgeImbalance at hι ⊢
  rw [heven, hodd]
  exact hι

/-! ### Reduction to `ZMod 2` vertex parity assignments -/

/-- Induced edge parity from a `ZMod 2` vertex parity assignment `c : V → ZMod 2`. -/
def parityEdgeVal (c : V → ZMod 2) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun u v ↦ c u + c v, fun _ _ ↦ add_comm _ _⟩

omit [Fintype V] in
@[simp] theorem parityEdgeVal_mk (c : V → ZMod 2) (u v : V) :
    parityEdgeVal c s(u, v) = c u + c v := rfl

/-- Number of vertices assigned parity `0` (even). -/
noncomputable def parityEvenVertexCount (c : V → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v ↦ c v = 0)).card

theorem parityEvenVertexCount_def (c : V → ZMod 2) :
    parityEvenVertexCount c = by classical exact (Finset.univ.filter (fun v ↦ c v = 0)).card :=
  rfl

/-- Number of vertices assigned parity `1` (odd). -/
noncomputable def parityOddVertexCount (c : V → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v ↦ c v = 1)).card

theorem parityOddVertexCount_def (c : V → ZMod 2) :
    parityOddVertexCount c = by classical exact (Finset.univ.filter (fun v ↦ c v = 1)).card :=
  rfl

theorem parityEvenVertexCount_add_parityOddVertexCount (c : V → ZMod 2) :
    parityEvenVertexCount c + parityOddVertexCount c = Fintype.card V := by
  classical
  have hcomp :
      Finset.univ.filter (fun v : V ↦ c v = 1) =
        Finset.univ.filter (fun v : V ↦ ¬ c v = 0) := by
    ext v
    simp only [Finset.mem_filter, zmod_two_eq_one_iff_ne_zero]
  unfold parityEvenVertexCount parityOddVertexCount
  rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Number of edges of `G` with induced parity `0` under `c`. -/
noncomputable def parityEvenEdgeCount (G : SimpleGraph V) (c : V → ZMod 2) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e ↦ parityEdgeVal c e = 0)).card

theorem parityEvenEdgeCount_def (G : SimpleGraph V) (c : V → ZMod 2) :
    parityEvenEdgeCount G c =
      by classical exact (G.edgeFinset.filter (fun e ↦ parityEdgeVal c e = 0)).card := rfl

/-- Number of edges of `G` with induced parity `1` under `c`. -/
noncomputable def parityOddEdgeCount (G : SimpleGraph V) (c : V → ZMod 2) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e ↦ parityEdgeVal c e = 1)).card

theorem parityOddEdgeCount_def (G : SimpleGraph V) (c : V → ZMod 2) :
    parityOddEdgeCount G c =
      by classical exact (G.edgeFinset.filter (fun e ↦ parityEdgeVal c e = 1)).card := rfl

theorem evenEdgeCount_eq_parityEvenEdgeCount (G : SimpleGraph V)
    (ι : V ↪ Fin (Fintype.card V + 1)) :
    evenEdgeCount G ι = parityEvenEdgeCount G (fun v ↦ perrinParity (ι v)) := by
  rw [evenEdgeCount_def, parityEvenEdgeCount_def]
  congr 1

theorem oddEdgeCount_eq_parityOddEdgeCount (G : SimpleGraph V)
    (ι : V ↪ Fin (Fintype.card V + 1)) :
    oddEdgeCount G ι = parityOddEdgeCount G (fun v ↦ perrinParity (ι v)) := by
  rw [oddEdgeCount_def, parityOddEdgeCount_def]
  congr 1

/-- Edge-label imbalance `ε₀ - ε₁` for a `ZMod 2` vertex parity assignment `c`. -/
noncomputable def parityEdgeImbalance (G : SimpleGraph V) (c : V → ZMod 2) : ℤ :=
  (parityEvenEdgeCount G c : ℤ) - (parityOddEdgeCount G c : ℤ)

theorem parityEdgeImbalance_def (G : SimpleGraph V) (c : V → ZMod 2) :
    parityEdgeImbalance G c = (parityEvenEdgeCount G c : ℤ) - (parityOddEdgeCount G c : ℤ) := rfl

theorem parityEvenEdgeCount_add_parityOddEdgeCount (G : SimpleGraph V) (c : V → ZMod 2) :
    parityEvenEdgeCount G c + parityOddEdgeCount G c = graphEdgeCount G := by
  classical
  have hcomp :
      G.edgeFinset.filter (fun e ↦ parityEdgeVal c e = 1) =
        G.edgeFinset.filter (fun e ↦ ¬ parityEdgeVal c e = 0) := by
    ext e
    simp only [Finset.mem_filter, zmod_two_eq_one_iff_ne_zero]
  unfold parityEvenEdgeCount parityOddEdgeCount graphEdgeCount
  rw [hcomp, Finset.card_filter_add_card_filter_not]

theorem parityEdgeImbalance_eq_two_mul_sub (G : SimpleGraph V) (c : V → ZMod 2) :
    parityEdgeImbalance G c = 2 * (parityEvenEdgeCount G c : ℤ) - (graphEdgeCount G : ℤ) := by
  have hsum := parityEvenEdgeCount_add_parityOddEdgeCount G c
  unfold parityEdgeImbalance
  omega

theorem parityEdgeImbalance_eq_sub_two_mul (G : SimpleGraph V) (c : V → ZMod 2) :
    parityEdgeImbalance G c = (graphEdgeCount G : ℤ) - 2 * (parityOddEdgeCount G c : ℤ) := by
  have hsum := parityEvenEdgeCount_add_parityOddEdgeCount G c
  unfold parityEdgeImbalance
  omega

private lemma exists_embedding_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : Nonempty (α ↪ β) := by
  classical
  obtain ⟨eα⟩ := Fintype.truncEquivFin α
  obtain ⟨eβ⟩ := Fintype.truncEquivFin β
  exact ⟨eα.toEmbedding.trans ((Fin.castLEEmb h).trans eβ.symm.toEmbedding)⟩

/-- A finite simple graph `G` is Perrin cordial if and only if there exists a `ZMod 2` vertex
parity assignment using at most `evenPerrinCount |V|` zeros and at most `oddPerrinCount |V|` ones
with edge imbalance `|ε₀ - ε₁| ≤ 1`. -/
theorem isPerrinCordial_iff_exists_parity (G : SimpleGraph V) :
    IsPerrinCordial G ↔
      ∃ c : V → ZMod 2,
        parityEvenVertexCount c ≤ evenPerrinCount (Fintype.card V) ∧
        parityOddVertexCount c ≤ oddPerrinCount (Fintype.card V) ∧
        |parityEdgeImbalance G c| ≤ 1 := by
  classical
  constructor
  · rintro ⟨ι, hι⟩
    refine ⟨fun v ↦ perrinParity (ι v), ?_, ?_, ?_⟩
    · have hsub :
          (Finset.univ.filter (fun v : V ↦ perrinParity (ι v) = 0)).image (fun v ↦ (ι v).val) ⊆
            (Finset.range (Fintype.card V + 1)).filter (fun i ↦ perrinParity i = 0) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨(ι v).isLt, hv⟩
      calc
        parityEvenVertexCount (fun v ↦ perrinParity (ι v))
          = ((Finset.univ.filter (fun v : V ↦ perrinParity (ι v) = 0)).image
              (fun v ↦ (ι v).val)).card := by
            unfold parityEvenVertexCount
            symm
            exact Finset.card_image_of_injective _ (fun a b h ↦ ι.injective (Fin.ext h))
        _ ≤ evenPerrinCount (Fintype.card V) := Finset.card_le_card hsub
    · have hsub :
          (Finset.univ.filter (fun v : V ↦ perrinParity (ι v) = 1)).image (fun v ↦ (ι v).val) ⊆
            (Finset.range (Fintype.card V + 1)).filter (fun i ↦ perrinParity i = 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨(ι v).isLt, hv⟩
      calc
        parityOddVertexCount (fun v ↦ perrinParity (ι v))
          = ((Finset.univ.filter (fun v : V ↦ perrinParity (ι v) = 1)).image
              (fun v ↦ (ι v).val)).card := by
            unfold parityOddVertexCount
            symm
            exact Finset.card_image_of_injective _ (fun a b h ↦ ι.injective (Fin.ext h))
        _ ≤ oddPerrinCount (Fintype.card V) := Finset.card_le_card hsub
    · have hev : parityEvenEdgeCount G (fun v ↦ perrinParity (ι v)) = evenEdgeCount G ι := by
        unfold parityEvenEdgeCount evenEdgeCount
        congr 1
      have hodd : parityOddEdgeCount G (fun v ↦ perrinParity (ι v)) = oddEdgeCount G ι := by
        unfold parityOddEdgeCount oddEdgeCount
        congr 1
      unfold parityEdgeImbalance
      rw [hev, hodd]
      exact hι
  · rintro ⟨c, h0, h1, himb⟩
    let S0 := Finset.univ.filter (fun v : V ↦ c v = 0)
    let S1 := Finset.univ.filter (fun v : V ↦ c v = 1)
    let T0 := Finset.univ.filter (fun i : Fin (Fintype.card V + 1) ↦ perrinParity i.val = 0)
    let T1 := Finset.univ.filter (fun i : Fin (Fintype.card V + 1) ↦ perrinParity i.val = 1)
    have hT0 : T0.card = evenPerrinCount (Fintype.card V) := by
      unfold T0 evenPerrinCount
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact ⟨i.isLt, hi⟩
      · intro a _ b _ h
        exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
    have hT1 : T1.card = oddPerrinCount (Fintype.card V) := by
      unfold T1 oddPerrinCount
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact ⟨i.isLt, hi⟩
      · intro a _ b _ h
        exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
    have hc0 : Fintype.card S0 ≤ Fintype.card T0 := by
      simp only [Fintype.card_coe, hT0]
      exact h0
    have hc1 : Fintype.card S1 ≤ Fintype.card T1 := by
      simp only [Fintype.card_coe, hT1]
      exact h1
    rcases exists_embedding_of_card_le hc0 with ⟨e0⟩
    rcases exists_embedding_of_card_le hc1 with ⟨e1⟩
    let ι : V ↪ Fin (Fintype.card V + 1) :=
      { toFun := fun v ↦
          if hv : c v = 0 then (e0 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).val
          else (e1 ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (zmod_two_eq_one_iff_ne_zero (c v)).mpr hv⟩⟩).val
        inj' := by
          intro u v huv
          by_cases hu : c u = 0 <;> by_cases hv : c v = 0
          · simp only [hu, hv, ↓reduceDIte] at huv
            have heq := e0.injective (Subtype.ext huv)
            exact congrArg Subtype.val heq
          · simp only [hu, hv, ↓reduceDIte] at huv
            have hp0 := (Finset.mem_filter.mp
              (e0 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩).property).2
            have hp1 := (Finset.mem_filter.mp
              (e1 ⟨v, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (zmod_two_eq_one_iff_ne_zero (c v)).mpr hv⟩⟩).property).2
            rw [huv, hp1] at hp0
            exact absurd hp0 one_ne_zero
          · simp only [hu, hv, ↓reduceDIte] at huv
            have hp1 := (Finset.mem_filter.mp
              (e1 ⟨u, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (zmod_two_eq_one_iff_ne_zero (c u)).mpr hu⟩⟩).property).2
            have hp0 := (Finset.mem_filter.mp
              (e0 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).property).2
            rw [huv, hp0] at hp1
            exact absurd hp1.symm one_ne_zero
          · simp only [hu, hv, ↓reduceDIte] at huv
            have heq := e1.injective (Subtype.ext huv)
            exact congrArg Subtype.val heq }
    have hpar_eq : ∀ v : V, perrinParity (ι v) = c v := by
      intro v
      by_cases hv : c v = 0
      · have hιv : ι v = (e0 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).val := by
          change (if hv : c v = 0 then _ else _) = _
          simp only [hv, ↓reduceDIte]
        rw [hιv]
        exact ((Finset.mem_filter.mp
          (e0 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).property).2).trans hv.symm
      · have hv1 : c v = 1 := (zmod_two_eq_one_iff_ne_zero (c v)).mpr hv
        have hιv : ι v = (e1 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩).val := by
          change (if hv : c v = 0 then _ else _) = _
          simp only [hv, ↓reduceDIte]
        rw [hιv]
        exact ((Finset.mem_filter.mp
          (e1 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩).property).2).trans hv1.symm
    refine ⟨ι, ?_⟩
    have hev : evenEdgeCount G ι = parityEvenEdgeCount G c := by
      unfold evenEdgeCount parityEvenEdgeCount
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ a b => simp [hpar_eq]
    have hodd : oddEdgeCount G ι = parityOddEdgeCount G c := by
      unfold oddEdgeCount parityOddEdgeCount
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ a b => simp [hpar_eq]
    unfold IsPerrinCordialLabeling edgeImbalance
    rw [hev, hodd]
    exact himb

end GraphLabeling

/-! ### Constructive integer splitting helper -/

/-- Given capacities `m₁, m₂`, target sum `S ≤ m₁ + m₂`, and target difference `d : ℤ` with
`d ≡ S [ZMOD 2]` lying in `[max (-S) (S - 2 * m₂), min S (2 * m₁ - S)]`, there exist
`k₁ ≤ m₁` and `k₂ ≤ m₂` with `k₁ + k₂ = S` and `(k₁ : ℤ) - (k₂ : ℤ) = d`. -/
theorem exists_split_counts {m₁ m₂ S : ℕ} {d : ℤ}
    (hlow1 : -(S : ℤ) ≤ d) (hlow2 : (S : ℤ) - 2 * (m₂ : ℤ) ≤ d)
    (hhigh1 : d ≤ (S : ℤ)) (hhigh2 : d ≤ 2 * (m₁ : ℤ) - (S : ℤ))
    (hpar : (d - (S : ℤ)) % 2 = 0) :
    ∃ k₁ k₂ : ℕ, k₁ ≤ m₁ ∧ k₂ ≤ m₂ ∧ k₁ + k₂ = S ∧ (k₁ : ℤ) - (k₂ : ℤ) = d := by
  refine ⟨((S : ℤ) + d).toNat / 2, S - ((S : ℤ) + d).toNat / 2, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### Classical cordial labeling recall and non-vacuity witness -/

/-- Classical cordial labeling (`PaperLib.SimpleGraph.CordialLabeling.IsCordialLabeling`). -/
abbrev IsCordialLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ZMod 2) : Prop :=
  PaperLib.SimpleGraph.CordialLabeling.IsCordialLabeling G f

/-- A finite simple graph `G` is classically cordial
(`PaperLib.SimpleGraph.CordialLabeling.IsCordial`). -/
abbrev IsCordial {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  PaperLib.SimpleGraph.CordialLabeling.IsCordial G

/-- Classical cordial labeling is equivalent to `|v_f(0) - v_f(1)| ≤ 1` and
`|e_f(0) - e_f(1)| ≤ 1` in terms of the `ZMod 2` parity counts. -/
theorem isCordialLabeling_iff_parityCounts {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ZMod 2) :
    IsCordialLabeling G f ↔
      |(parityEvenVertexCount f : ℤ) - (parityOddVertexCount f : ℤ)| ≤ 1 ∧
      |parityEdgeImbalance G f| ≤ 1 := by
  classical
  have hvert : PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f ↔
      |(parityEvenVertexCount f : ℤ) - (parityOddVertexCount f : ℤ)| ≤ 1 := by
    rw [PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_iff_card_filter, abs_le]
    have h0 : (Finset.univ.filter fun v ↦ f v = 0).card = parityEvenVertexCount f := by
      unfold parityEvenVertexCount; congr 1
    have h1 : (Finset.univ.filter fun v ↦ f v = 1).card = parityOddVertexCount f := by
      unfold parityOddVertexCount; congr 1
    refine ⟨fun h ↦ by have := h 0 1; have := h 1 0; rw [h0, h1] at *; omega, fun h a b ↦ ?_⟩
    rcases or_iff_not_imp_left.mpr (zmod_two_eq_one_iff_ne_zero a).mpr with rfl | rfl <;>
      rcases or_iff_not_imp_left.mpr (zmod_two_eq_one_iff_ne_zero b).mpr with rfl | rfl <;>
      try rw [h0, h1]
    all_goals omega
  have hc0 : (PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling G f).edgeCount 0 =
      parityEvenEdgeCount G f := by
    rw [SimpleGraph.EdgeLabeling.edgeCount_eq_card_filter_edgeSet]
    unfold parityEvenEdgeCount
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset] at he ⊢
      exact ⟨e.2, by
        simpa [PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling_def,
          parityEdgeVal] using he⟩
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling_def,
          parityEdgeVal] using he.2⟩, rfl⟩
  have hc1 : (PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling G f).edgeCount 1 =
      parityOddEdgeCount G f := by
    rw [SimpleGraph.EdgeLabeling.edgeCount_eq_card_filter_edgeSet]
    unfold parityOddEdgeCount
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset] at he ⊢
      exact ⟨e.2, by
        simpa [PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling_def,
          parityEdgeVal] using he⟩
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling_def,
          parityEdgeVal] using he.2⟩, rfl⟩
  have hedge : (∀ a b : ZMod 2,
      (PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling G f).edgeCount a ≤
        (PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling G f).edgeCount b + 1) ↔
      |parityEdgeImbalance G f| ≤ 1 := by
    rw [parityEdgeImbalance_def, abs_le]
    refine ⟨fun h ↦ by have := h 0 1; have := h 1 0; rw [hc0, hc1] at *; omega, fun h a b ↦ ?_⟩
    rcases or_iff_not_imp_left.mpr (zmod_two_eq_one_iff_ne_zero a).mpr with rfl | rfl <;>
      rcases or_iff_not_imp_left.mpr (zmod_two_eq_one_iff_ne_zero b).mpr with rfl | rfl <;>
      try rw [hc0, hc1]
    all_goals omega
  rw [IsCordialLabeling, PaperLib.SimpleGraph.CordialLabeling.isCordialLabeling_def,
    PaperLib.SimpleGraph.CordialLabeling.isKCordialLabeling_def,
    PaperLib.SimpleGraph.CordialLabeling.isACordialLabeling_iff_edgeCount, hvert, hedge]

/-- Explicit non-degenerate witness of a classical cordial labeling on `P_3`
(`arXiv:2511.00575v1`, Definition 1.1). -/
theorem exists_nontrivial_cordialLabeling :
    ∃ f : Fin 3 → ZMod 2, IsCordialLabeling (SimpleGraph.pathGraph 3) f := by
  classical
  let f : Fin 3 → ZMod 2 := fun i ↦ if i.val < 2 then 0 else 1
  refine ⟨f, (isCordialLabeling_iff_parityCounts (SimpleGraph.pathGraph 3) f).mpr ⟨?_, ?_⟩⟩
  · have hv0 : parityEvenVertexCount f = 2 := by
      unfold parityEvenVertexCount
      convert congrArg Finset.card (show (Finset.univ.filter fun v : Fin 3 ↦ f v = 0) = {0, 1} by
        ext v; fin_cases v <;> simp [f])
      decide
    have hv1 : parityOddVertexCount f = 1 := by
      unfold parityOddVertexCount
      convert congrArg Finset.card (show (Finset.univ.filter fun v : Fin 3 ↦ f v = 1) = {2} by
        ext v; fin_cases v <;> simp [f])
      decide
    rw [hv0, hv1]; decide
  · have he0 : parityEvenEdgeCount (SimpleGraph.pathGraph 3) f = 1 := by
      unfold parityEvenEdgeCount
      convert congrArg Finset.card (show ((SimpleGraph.pathGraph 3).edgeFinset.filter
          fun e ↦ parityEdgeVal f e = 0) = {s(0, 1)} by
        ext e; induction e using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj])
      decide
    have he1 : parityOddEdgeCount (SimpleGraph.pathGraph 3) f = 1 := by
      unfold parityOddEdgeCount
      convert congrArg Finset.card (show ((SimpleGraph.pathGraph 3).edgeFinset.filter
          fun e ↦ parityEdgeVal f e = 1) = {s(1, 2)} by
        ext e; induction e using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj])
      decide
    rw [parityEdgeImbalance_def, he0, he1]; decide

/-- Explicit non-degenerate witness of a Perrin cordial labeling on the complete graph `K_3`. -/
theorem exists_nontrivial_perrinCordialLabeling :
    ∃ (ι : Fin 3 ↪ Fin (Fintype.card (Fin 3) + 1)),
      IsPerrinCordialLabeling (⊤ : SimpleGraph (Fin 3)) ι := by
  classical
  let ι : Fin 3 ↪ Fin (Fintype.card (Fin 3) + 1) := Fin.castLEEmb (by simp)
  have h3 : (3 : ZMod 2) = 1 := by decide
  refine ⟨ι, ?_⟩
  have hev : evenEdgeCount (⊤ : SimpleGraph (Fin 3)) ι = 1 := by
    unfold evenEdgeCount
    convert congrArg Finset.card (show ((⊤ : SimpleGraph (Fin 3)).edgeFinset.filter
        (fun e ↦ inducedEdgeParity ι e = 0)) = {s(0, 2)} by
      ext e; induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [ι, inducedEdgeParity, perrinParity, h3])
    decide
  have hodd : oddEdgeCount (⊤ : SimpleGraph (Fin 3)) ι = 2 := by
    unfold oddEdgeCount
    convert congrArg Finset.card (show ((⊤ : SimpleGraph (Fin 3)).edgeFinset.filter
        (fun e ↦ inducedEdgeParity ι e = 1)) = {s(0, 1), s(1, 2)} by
      ext e; induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [ι, inducedEdgeParity, perrinParity, h3])
    decide
  unfold IsPerrinCordialLabeling edgeImbalance; rw [hev, hodd]; decide

end Papers.arxiv_2511_00575
