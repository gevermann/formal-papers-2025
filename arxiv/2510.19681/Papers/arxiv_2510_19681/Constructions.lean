module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Graph Extremal Constructions for Cherry Counting

Canonical general-graph extremal constructions $C(n, m)$ (quasi-clique), $S(n, m)$ (quasi-star),
$G_1(n, m, \ell, k)$, and $G_2(n, m, \ell, k)$ on `Fin n`, together with the complement edge-count
and first Zagreb index identities, formalized under standard Lean axioms.

## Main declarations

* **Triangular decomposition and quasi-clique $C(n, m)$**: `quasiCliqueK`, `quasiCliqueL`,
  `one_le_quasiCliqueK`, `choose_two_quasiCliqueK_le`, `quasiCliqueK_choose_two_add_quasiCliqueL`,
  `quasiCliqueL_lt_quasiCliqueK`, `le_quasiCliqueK_iff`, `quasiCliqueK_unique`, `quasiClique`.
* **Complement identities and quasi-star $S(n, m)$**: `card_edgeFinset_compl`,
  `firstZagrebIndex_compl`, `quasiStar`.
* **Constrained extremal constructions $G_1$ and $G_2$**: `extremalGraphG1`, `extremalGraphG2A`,
  `extremalGraphG2B`, `extremalGraphG2A_mul_add_choose_two_add_extremalGraphG2B`,
  `extremalGraphG2B_lt`, `le_extremalGraphG2A_iff`, `extremalGraphG2`.

## Source correspondence

Corresponds to Section 1.1 (`Star_main_revision.tex`,
lines 141--150 and 221--236): definitions of $C(n, m)$, $S(n, m)$, $G_1(n, m, \ell, k)$, and
$G_2(n, m, \ell, k)$ (`arXiv:2510.19681`).

## Formalization Notes

None in the definitions and identities formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1

private lemma two_mul_choose_two_eq_mul_pred (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ, mul_add, ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

/-- The unique integer $k \ge 1$ such that $m = \binom{k}{2} + \ell$ with $0 \le \ell < k$. -/
def quasiCliqueK : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    let k := quasiCliqueK m
    if m - k.choose 2 + 1 < k then k else k + 1

/-- The remainder $\ell = m - \binom{k}{2} \in [0, k - 1]$ with $k = \mathrm{quasiCliqueK}(m)$. -/
def quasiCliqueL (m : ℕ) : ℕ := m - (quasiCliqueK m).choose 2

/-- Definitional unfolding of `quasiCliqueL`. -/
theorem quasiCliqueL_def (m : ℕ) : quasiCliqueL m = m - (quasiCliqueK m).choose 2 := by rfl

@[simp]
theorem quasiCliqueK_zero : quasiCliqueK 0 = 1 := by rfl

@[simp]
theorem quasiCliqueL_zero : quasiCliqueL 0 = 0 := by rfl

private lemma quasiCliqueK_spec (m : ℕ) :
    1 ≤ quasiCliqueK m ∧ (quasiCliqueK m).choose 2 ≤ m ∧
      m - (quasiCliqueK m).choose 2 < quasiCliqueK m := by
  induction m with
  | zero => unfold quasiCliqueK; simp
  | succ m ih =>
    rcases ih with ⟨hk1, _, _⟩
    dsimp only [quasiCliqueK]; split_ifs with hstep
    · exact ⟨hk1, by omega, by omega⟩
    · have hsucc : (quasiCliqueK m + 1).choose 2 = m + 1 := by rw [choose_two_succ]; omega
      exact ⟨by omega, hsucc.le, by omega⟩

/-- For every `m : ℕ`, `1 ≤ quasiCliqueK m`. -/
theorem one_le_quasiCliqueK (m : ℕ) : 1 ≤ quasiCliqueK m := (quasiCliqueK_spec m).1

/-- For every `m : ℕ`, `(quasiCliqueK m).choose 2 ≤ m`. -/
theorem choose_two_quasiCliqueK_le (m : ℕ) : (quasiCliqueK m).choose 2 ≤ m :=
  (quasiCliqueK_spec m).2.1

/-- Decomposition identity $m = \binom{k}{2} + \ell$ for `quasiCliqueK` and `quasiCliqueL`. -/
theorem quasiCliqueK_choose_two_add_quasiCliqueL (m : ℕ) :
    (quasiCliqueK m).choose 2 + quasiCliqueL m = m := by
  have := choose_two_quasiCliqueK_le m; rw [quasiCliqueL_def]; omega

/-- Remainder bound `quasiCliqueL m < quasiCliqueK m`. -/
theorem quasiCliqueL_lt_quasiCliqueK (m : ℕ) : quasiCliqueL m < quasiCliqueK m :=
  (quasiCliqueK_spec m).2.2

/-- Galois characterization of `quasiCliqueK`: `c ≤ quasiCliqueK m ↔ c.choose 2 ≤ m`. -/
theorem le_quasiCliqueK_iff {c m : ℕ} : c ≤ quasiCliqueK m ↔ c.choose 2 ≤ m := by
  refine ⟨fun h ↦ (Nat.choose_le_choose 2 h).trans (choose_two_quasiCliqueK_le m), fun h ↦ ?_⟩
  by_contra hgt
  have h1 : (quasiCliqueK m + 1).choose 2 ≤ c.choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [choose_two_succ] at h1
  have := quasiCliqueK_choose_two_add_quasiCliqueL m
  have := quasiCliqueL_lt_quasiCliqueK m
  omega

/-- Uniqueness of $m = \binom{k}{2} + \ell$ with $1 \le k$ and $\ell < k$. -/
theorem quasiCliqueK_unique {m k l : ℕ} (_hk : 1 ≤ k) (hm : m = k.choose 2 + l) (hl : l < k) :
    k = quasiCliqueK m ∧ l = quasiCliqueL m := by
  have hkle : k ≤ quasiCliqueK m := le_quasiCliqueK_iff.mpr (by omega)
  have hkge : quasiCliqueK m ≤ k := by
    by_contra hlt
    have hc : (k + 1).choose 2 ≤ (quasiCliqueK m).choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [choose_two_succ] at hc; have := choose_two_quasiCliqueK_le m; omega
  rcases le_antisymm hkle hkge with rfl
  exact ⟨rfl, by rw [quasiCliqueL_def]; omega⟩

/-- The quasi-clique $C(n, m)$ on `Fin n`, forming a clique on `[0, k)` together with edges from
`k` to `[0, l)`, where `k = quasiCliqueK m` and `l = quasiCliqueL m`. -/
def quasiClique (n m : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦
    (u.1 < quasiCliqueK m ∧ v.1 < quasiCliqueK m) ∨
      (u.1 < quasiCliqueL m ∧ v.1 = quasiCliqueK m)

/-- Definitional unfolding of `quasiClique`. -/
theorem quasiClique_def (n m : ℕ) :
    quasiClique n m =
      SimpleGraph.fromRel fun u v ↦
        (u.1 < quasiCliqueK m ∧ v.1 < quasiCliqueK m) ∨
          (u.1 < quasiCliqueL m ∧ v.1 = quasiCliqueK m) := by rfl

@[simp, grind =]
theorem quasiClique_adj {n m : ℕ} {u v : Fin n} :
    (quasiClique n m).Adj u v ↔
      u ≠ v ∧ ((u.1 < quasiCliqueK m ∧ v.1 < quasiCliqueK m) ∨
        (u.1 < quasiCliqueL m ∧ v.1 = quasiCliqueK m) ∨
        (v.1 < quasiCliqueL m ∧ u.1 = quasiCliqueK m)) := by
  unfold quasiClique; simp only [SimpleGraph.fromRel_adj]; tauto

instance instDecidableRelQuasiCliqueAdj (n m : ℕ) : DecidableRel (quasiClique n m).Adj :=
  fun _ _ ↦ decidable_of_iff _ quasiClique_adj.symm

@[simp]
theorem quasiClique_zero_edges (n : ℕ) : quasiClique n 0 = ⊥ := by
  ext u v
  simp only [quasiClique_adj, quasiCliqueK_zero, quasiCliqueL_zero, SimpleGraph.bot_adj,
    iff_false, not_and]
  intro hne h; exact hne (Fin.ext (by omega))

/-- Edge count of the complement graph `Gᶜ` on a finite vertex type `V`:
`#Gᶜ.edgeFinset = (Fintype.card V).choose 2 - #G.edgeFinset`. -/
theorem card_edgeFinset_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #Gᶜ.edgeFinset = (Fintype.card V).choose 2 - #G.edgeFinset := by
  have hsum : 2 * #Gᶜ.edgeFinset + 2 * #G.edgeFinset = 2 * (Fintype.card V).choose 2 := by
    rw [← Gᶜ.sum_degrees_eq_twice_card_edges, ← G.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_distrib]
    have hv : ∀ v : V, Gᶜ.degree v + G.degree v = Fintype.card V - 1 := fun v ↦ by
      rw [G.degree_compl v]; have := G.degree_lt_card_verts v; omega
    simp_rw [hv, Finset.sum_const, Finset.card_univ, smul_eq_mul, two_mul_choose_two_eq_mul_pred]
  omega

/-- General complement identity for the first Zagreb index (`1 ≤ Fintype.card V`):
$Z_1(G^{\mathrm{c}}) = Z_1(G) + n(n - 1)^2 - 4(n - 1)|E(G)|$. -/
theorem firstZagrebIndex_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) :
    Gᶜ.firstZagrebIndex =
      G.firstZagrebIndex + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 -
        4 * ((Fintype.card V : ℝ) - 1) * (#G.edgeFinset : ℝ) := by
  rw [Gᶜ.firstZagrebIndex_eq_sum_degree_sq, G.firstZagrebIndex_eq_sum_degree_sq]
  have hsq : ∀ v : V, (Gᶜ.degree v : ℝ) ^ 2 =
      (G.degree v : ℝ) ^ 2 + ((Fintype.card V : ℝ) - 1) ^ 2 -
        2 * ((Fintype.card V : ℝ) - 1) * (G.degree v : ℝ) := fun v ↦ by
    have hlt := G.degree_lt_card_verts v
    have hdeg : (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree v : ℝ) := by
      rw [G.degree_compl v, Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
    rw [hdeg]; ring
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]; ring

/-- The quasi-star $S(n, m)$ on `Fin n`, defined as `(quasiClique n (n.choose 2 - m))ᶜ`. -/
def quasiStar (n m : ℕ) : SimpleGraph (Fin n) := (quasiClique n (n.choose 2 - m))ᶜ

/-- Definitional unfolding of `quasiStar`. -/
theorem quasiStar_def (n m : ℕ) : quasiStar n m = (quasiClique n (n.choose 2 - m))ᶜ := by rfl

@[simp, grind =]
theorem quasiStar_adj {n m : ℕ} {u v : Fin n} :
    (quasiStar n m).Adj u v ↔ u ≠ v ∧ ¬ (quasiClique n (n.choose 2 - m)).Adj u v := by
  exact SimpleGraph.compl_adj _ u v

instance instDecidableRelQuasiStarAdj (n m : ℕ) : DecidableRel (quasiStar n m).Adj :=
  fun _ _ ↦ decidable_of_iff _ quasiStar_adj.symm

/-- Extremal construction $G_1(n, m, \ell, k)$ on `Fin n`: a clique on `[0, a)`, a complete
bipartite graph between `[0, k)` and `[n - l, n)`, and edges from `a` to `[0, b)`. -/
def extremalGraphG1 (n m l k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦
    (u.1 < quasiCliqueK (m - k * l) ∧ v.1 < quasiCliqueK (m - k * l)) ∨
      (u.1 < k ∧ n - l ≤ v.1) ∨
      (u.1 = quasiCliqueK (m - k * l) ∧ v.1 < quasiCliqueL (m - k * l))

/-- Definitional unfolding of `extremalGraphG1`. -/
theorem extremalGraphG1_def (n m l k : ℕ) :
    extremalGraphG1 n m l k =
      SimpleGraph.fromRel fun u v ↦
        (u.1 < quasiCliqueK (m - k * l) ∧ v.1 < quasiCliqueK (m - k * l)) ∨
          (u.1 < k ∧ n - l ≤ v.1) ∨
          (u.1 = quasiCliqueK (m - k * l) ∧ v.1 < quasiCliqueL (m - k * l)) := by rfl

@[simp, grind =]
theorem extremalGraphG1_adj {n m l k : ℕ} {u v : Fin n} :
    (extremalGraphG1 n m l k).Adj u v ↔
      u ≠ v ∧ ((u.1 < quasiCliqueK (m - k * l) ∧ v.1 < quasiCliqueK (m - k * l)) ∨
        (u.1 < k ∧ n - l ≤ v.1) ∨ (v.1 < k ∧ n - l ≤ u.1) ∨
        (u.1 = quasiCliqueK (m - k * l) ∧ v.1 < quasiCliqueL (m - k * l)) ∨
        (v.1 = quasiCliqueK (m - k * l) ∧ u.1 < quasiCliqueL (m - k * l))) := by
  unfold extremalGraphG1; simp only [SimpleGraph.fromRel_adj]; tauto

instance instDecidableRelExtremalGraphG1Adj (n m l k : ℕ) :
    DecidableRel (extremalGraphG1 n m l k).Adj :=
  fun _ _ ↦ decidable_of_iff _ extremalGraphG1_adj.symm

/-- Parameter $a$ for $G_2(n, m, \ell, k)$: largest natural number with
$a \ell + \binom{a}{2} \le m$. -/
def extremalGraphG2A (m l : ℕ) : ℕ :=
  ((Finset.range (m + 2)).filter fun a ↦ a * l + a.choose 2 ≤ m).max' ⟨0, by simp⟩

/-- Remainder $b = m - \bigl(a \ell + \binom{a}{2}\bigr)$ for $G_2(n, m, \ell, k)$. -/
def extremalGraphG2B (m l : ℕ) : ℕ :=
  m - (extremalGraphG2A m l * l + (extremalGraphG2A m l).choose 2)

/-- Definitional unfolding of `extremalGraphG2A`. -/
theorem extremalGraphG2A_def (m l : ℕ) :
    extremalGraphG2A m l =
      ((Finset.range (m + 2)).filter fun a ↦ a * l + a.choose 2 ≤ m).max' ⟨0, by simp⟩ := by rfl

/-- Definitional unfolding of `extremalGraphG2B`. -/
theorem extremalGraphG2B_def (m l : ℕ) :
    extremalGraphG2B m l =
      m - (extremalGraphG2A m l * l + (extremalGraphG2A m l).choose 2) := by rfl

/-- For `a = extremalGraphG2A m l`, $a \ell + \binom{a}{2} \le m$. -/
theorem extremalGraphG2A_mul_add_choose_two_le (m l : ℕ) :
    extremalGraphG2A m l * l + (extremalGraphG2A m l).choose 2 ≤ m :=
  (Finset.mem_filter.mp (Finset.max'_mem
    ((Finset.range (m + 2)).filter fun a ↦ a * l + a.choose 2 ≤ m) ⟨0, by simp⟩)).2

/-- Galois characterization: `c ≤ extremalGraphG2A m l ↔ c * l + c.choose 2 ≤ m`. -/
theorem le_extremalGraphG2A_iff {c m l : ℕ} :
    c ≤ extremalGraphG2A m l ↔ c * l + c.choose 2 ≤ m := by
  refine ⟨fun h ↦ (Nat.add_le_add (Nat.mul_le_mul_right l h) (Nat.choose_le_choose 2 h)).trans
    (extremalGraphG2A_mul_add_choose_two_le m l), fun h ↦ ?_⟩
  have hlt : c < m + 2 := by
    by_contra hge; have hc : (m + 2).choose 2 ≤ c.choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [show m + 2 = (m + 1) + 1 from rfl, choose_two_succ] at hc; omega
  exact Finset.le_max' _ c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h⟩)

/-- Decomposition identity $m = a \ell + \binom{a}{2} + b$ for `extremalGraphG2A` and `B`. -/
theorem extremalGraphG2A_mul_add_choose_two_add_extremalGraphG2B (m l : ℕ) :
    extremalGraphG2A m l * l + (extremalGraphG2A m l).choose 2 + extremalGraphG2B m l = m := by
  have := extremalGraphG2A_mul_add_choose_two_le m l; rw [extremalGraphG2B_def]; omega

/-- Remainder bound `extremalGraphG2B m l < extremalGraphG2A m l + l`. -/
theorem extremalGraphG2B_lt (m l : ℕ) :
    extremalGraphG2B m l < extremalGraphG2A m l + l := by
  have hle := extremalGraphG2A_mul_add_choose_two_le m l
  have hnot : ¬ extremalGraphG2A m l + 1 ≤ extremalGraphG2A m l := by omega
  rw [le_extremalGraphG2A_iff, choose_two_succ, add_one_mul] at hnot
  rw [extremalGraphG2B_def]; omega

/-- Extremal construction $G_2(n, m, \ell, k)$ on `Fin n`: a clique on `[0, a)`, complete bipartite
between `[0, a)` and `[a, a + l)`, and edges from `a + l` to `[0, b)`. -/
def extremalGraphG2 (n m l _k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦
    (u.1 < extremalGraphG2A m l ∧ v.1 < extremalGraphG2A m l + l) ∨
      (u.1 = extremalGraphG2A m l + l ∧ v.1 < extremalGraphG2B m l)

/-- Definitional unfolding of `extremalGraphG2`. -/
theorem extremalGraphG2_def (n m l k : ℕ) :
    extremalGraphG2 n m l k =
      SimpleGraph.fromRel fun u v ↦
        (u.1 < extremalGraphG2A m l ∧ v.1 < extremalGraphG2A m l + l) ∨
          (u.1 = extremalGraphG2A m l + l ∧ v.1 < extremalGraphG2B m l) := by rfl

@[simp, grind =]
theorem extremalGraphG2_adj {n m l k : ℕ} {u v : Fin n} :
    (extremalGraphG2 n m l k).Adj u v ↔
      u ≠ v ∧ ((u.1 < extremalGraphG2A m l ∧ v.1 < extremalGraphG2A m l) ∨
        (u.1 < extremalGraphG2A m l ∧ extremalGraphG2A m l ≤ v.1 ∧
          v.1 < extremalGraphG2A m l + l) ∨
        (v.1 < extremalGraphG2A m l ∧ extremalGraphG2A m l ≤ u.1 ∧
          u.1 < extremalGraphG2A m l + l) ∨
        (u.1 = extremalGraphG2A m l + l ∧ v.1 < extremalGraphG2B m l) ∨
        (v.1 = extremalGraphG2A m l + l ∧ u.1 < extremalGraphG2B m l)) := by
  unfold extremalGraphG2; simp only [SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ by omega

instance instDecidableRelExtremalGraphG2Adj (n m l k : ℕ) :
    DecidableRel (extremalGraphG2 n m l k).Adj :=
  fun _ _ ↦ decidable_of_iff _ extremalGraphG2_adj.symm

end Papers.arxiv_2510_19681
