module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Shibsankar Das, Akbar
   Ali, Jayjit Barman, Amjad E. Hamza, "On the Hyperbolic Sombor Index and Its Counterpart",
   arXiv:2510.24809, https://arxiv.org/abs/2510.24809v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.HyperbolicSombor
public import PaperLib.Combinatorics.TopologicalIndex.BondIncidentDegree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.TopologicalIndex.Parametric
import Mathlib.Tactic.Positivity

/-!
# Section 2 of *On the Hyperbolic Sombor Index and Its Counterpart* (`arXiv:2510.24809`)

Formalization (under standard Lean axioms) of all Section 2 results for the hyperbolic Sombor
index $HSO(G) = \sum_{uv \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{\min(d_u, d_v)}$:

1. **Proposition 2.1 (`prop_2_1_i`, `prop_2_1_ii`, `prop_2_1_iii`, `prop_2_1`)**: bounds via
   edge count, Sombor index, and first Zagreb index with regularity and degree-endpoint rigidity.
2. **Path Remark (`hso_pathGraph_two`, `hso_pathGraph_two_ne_formula`,
   `hso_pathGraph_of_three_le`)**: $P_2$ failure of Barman–Das (2026) Lemma 1 and formula for
   $n \ge 3$.
3. **Edge Insertion (`prop_2_2`, `prop_2_3`, with non-vacuity witnesses)**: sufficient conditions
   for $HSO(G + uv) < HSO(G)$ and $HSO(G + uv) > HSO(G)$.
4. **Linear BID & Extremal Connected Graphs (`lemma_2_1_ge`, `lemma_2_1_le`, `prop_2_4`,
   `theorem_2_1`, `lemma_2_2`, `prop_2_5`)**: Ali et al. linear bound, path/cycle lower bound in
   $(n, m)$, Deng et al. star bound, and $C_n \le G \le S_n$ extremal characterization.
5. **Tree Bounds (`tree_hyperbolicSombor_bounds`, `tree_hyperbolicSombor_bounds_witness`)**:
   extremal bounds $P_n$ and $S_n$ for trees of order $n \ge 4$.

## Source correspondence

Corresponds to Section 2 (lines 79–346) of `Arxiv.tex`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_24809

open SimpleGraph

/-! ### 1. Proposition 2.1 and Path Remark -/

section Prop21

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma adj_degree_pos {u v : V} (h : G.Adj u v) : 0 < G.degree u ∧ 0 < G.degree v :=
  ⟨(G.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩,
   (G.degree_pos_iff_exists_adj v).mpr ⟨u, h.symm⟩⟩

private lemma min_degree_adj_pos {u v : V} (h : G.Adj u v) :
    (0 : ℝ) < min (G.degree u : ℝ) (G.degree v : ℝ) :=
  let ⟨hu, hv⟩ := adj_degree_pos h; lt_min (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)

/-- **Proposition 2.1(i)** (`arXiv:2510.24809`, Prop. 2.1(i)): for a connected finite simple
graph `G`, `√2 * |E(G)| ≤ HSO(G)`, with equality iff `G` is regular. (The paper's hypothesis
`2 ≤ |V|` is omitted since a `1`-vertex connected graph has `0` edges and is `0`-regular.) -/
theorem prop_2_1_i (hconn : G.Connected) :
    Real.sqrt 2 * (#G.edgeFinset : ℝ) ≤ G.hyperbolicSomborIndex ∧
      (G.hyperbolicSomborIndex = Real.sqrt 2 * (#G.edgeFinset : ℝ) ↔ G.IsRegular) := by
  rw [mul_comm (Real.sqrt 2)]
  exact ⟨G.card_edgeFinset_mul_sqrt_two_le_hyperbolicSomborIndex,
    hconn.hyperbolicSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff⟩

/-- **Proposition 2.1(ii)** (`arXiv:2510.24809`, Prop. 2.1(ii)): for a connected finite simple
graph `G` of order at least `2`, `SO(G) / Δ(G) ≤ HSO(G) ≤ SO(G) / δ(G)`, with left equality iff
`G` is regular and right equality iff every edge has an endpoint of degree `δ(G)`. -/
theorem prop_2_1_ii (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.somborIndex / (G.maxDegree : ℝ) ≤ G.hyperbolicSomborIndex ∧
      G.hyperbolicSomborIndex ≤ G.somborIndex / (G.minDegree : ℝ)) ∧
      (G.hyperbolicSomborIndex = G.somborIndex / (G.maxDegree : ℝ) ↔ G.IsRegular) ∧
      (G.hyperbolicSomborIndex = G.somborIndex / (G.minDegree : ℝ) ↔
        ∀ u v, G.Adj u v → G.degree u = G.minDegree ∨ G.degree v = G.minDegree) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) :=
    Nat.cast_pos.mpr hconn.preconnected.minDegree_pos_of_nontrivial
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    hδ_pos.trans_le (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  rw [hyperbolicSomborIndex_def, somborIndex_def, edgeDegreeSum_def, edgeDegreeSum_def,
    edgeWeightSum_def, edgeWeightSum_def, Finset.sum_div, Finset.sum_div]
  let fS : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 +
    (G.degree v : ℝ) ^ 2), fun _ _ ↦ by dsimp only; rw [add_comm]⟩
  let fH : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ hyperbolicSomborWeight (G.degree u : ℝ)
    (G.degree v : ℝ), fun _ _ ↦ hyperbolicSomborWeight_comm _ _⟩
  have hle_left : ∀ e ∈ G.edgeFinset, fS e / (G.maxDegree : ℝ) ≤ fH e := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
      simp only [fS, fH, Sym2.lift_mk, hyperbolicSomborWeight_def]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (min_degree_adj_pos (G.mem_edgeFinset.mp he))
        ((min_le_left _ _).trans (Nat.cast_le.mpr (G.degree_le_maxDegree u)))
  have hle_right : ∀ e ∈ G.edgeFinset, fH e ≤ fS e / (G.minDegree : ℝ) := fun e _ ↦ by
    induction e using Sym2.ind with | _ u v =>
      simp only [fS, fH, Sym2.lift_mk, hyperbolicSomborWeight_def]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hδ_pos
        (le_min (Nat.cast_le.mpr (G.minDegree_le_degree u))
          (Nat.cast_le.mpr (G.minDegree_le_degree v)))
  refine ⟨⟨Finset.sum_le_sum hle_left, Finset.sum_le_sum hle_right⟩, ?_, ?_⟩
  · rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle_left]
    refine ⟨fun h ↦ ⟨G.maxDegree, fun v ↦ ?_⟩, fun ⟨_, hd⟩ e _ ↦ ?_⟩
    · obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (hconn.one_le_degree_of_nontrivial v)
      have heq := h s(v, w) (G.mem_edgeFinset.mpr hvw)
      simp only [fS, fH, Sym2.lift_mk, hyperbolicSomborWeight_def] at heq
      have hsq : (0 : ℝ) < Real.sqrt ((G.degree v : ℝ) ^ 2 + (G.degree w : ℝ) ^ 2) :=
        Real.sqrt_pos.mpr (by have := (adj_degree_pos hvw).1; positivity)
      have hmin : min (G.degree v : ℝ) (G.degree w : ℝ) = (G.maxDegree : ℝ) := by
        rwa [div_eq_div_iff hΔ_pos.ne' (min_degree_adj_pos hvw).ne',
          mul_right_inj' hsq.ne'] at heq
      exact le_antisymm (G.degree_le_maxDegree v) (Nat.cast_le.mp (hmin ▸ min_le_left _ _))
    · induction e using Sym2.ind with | _ u v =>
        simp only [fS, fH, Sym2.lift_mk, hyperbolicSomborWeight_def]
        rw [hd.maxDegree_eq, hd u, hd v, min_self]
  · rw [Finset.sum_eq_sum_iff_of_le hle_right]
    refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
    · have heq := h s(u, v) (G.mem_edgeFinset.mpr huv)
      simp only [fS, fH, Sym2.lift_mk, hyperbolicSomborWeight_def] at heq
      have hsq : (0 : ℝ) < Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) :=
        Real.sqrt_pos.mpr (by have := (adj_degree_pos huv).1; positivity)
      have hmin : min (G.degree u : ℝ) (G.degree v : ℝ) = (G.minDegree : ℝ) := by
        rwa [div_eq_div_iff (min_degree_adj_pos huv).ne' hδ_pos.ne',
          mul_right_inj' hsq.ne', eq_comm] at heq
      have hnat : min (G.degree u) (G.degree v) = G.minDegree := by exact_mod_cast hmin
      rcases min_choice (G.degree u) (G.degree v) with hm | hm
      exacts [Or.inl (hm.symm.trans hnat), Or.inr (hm.symm.trans hnat)]
    · induction e using Sym2.ind with | _ u v =>
        simp only [fS, fH, Sym2.lift_mk, hyperbolicSomborWeight_def]
        rcases h u v (G.mem_edgeFinset.mp he) with hu | hv
        · rw [hu, min_eq_left (Nat.cast_le.mpr (G.minDegree_le_degree v))]
        · rw [hv, min_eq_right (Nat.cast_le.mpr (G.minDegree_le_degree u))]

/-- **Proposition 2.1(iii)** (`arXiv:2510.24809`, Prop. 2.1(iii)): for a connected finite simple
graph `G` of order at least `2`, `M₁(G) / (√2 * Δ(G)) ≤ HSO(G)`, with equality iff `G` is
regular. -/
theorem prop_2_1_iii (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤ G.hyperbolicSomborIndex ∧
      (G.hyperbolicSomborIndex = G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ↔
        G.IsRegular) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    (Nat.cast_pos.mpr hconn.preconnected.minDegree_pos_of_nontrivial).trans_le
      (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hchain : G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤
      G.somborIndex / (G.maxDegree : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hsqrt2_pos hΔ_pos) hΔ_pos]
    calc G.firstZagrebIndex * (G.maxDegree : ℝ)
        ≤ Real.sqrt 2 * G.somborIndex * (G.maxDegree : ℝ) :=
          mul_le_mul_of_nonneg_right G.firstZagrebIndex_le_sqrt_two_mul_somborIndex hΔ_pos.le
      _ = G.somborIndex * (Real.sqrt 2 * (G.maxDegree : ℝ)) := by ring
  have h2 := prop_2_1_ii hconn hn
  refine ⟨hchain.trans h2.1.1, ⟨fun heq ↦ h2.2.1.mp (le_antisymm (heq ▸ hchain) h2.1.1),
    fun ⟨d, hd⟩ ↦ ?_⟩⟩
  have hd_pos : (d : ℝ) ≠ 0 := by rw [← hd.maxDegree_eq]; exact hΔ_pos.ne'
  rw [hd.hyperbolicSomborIndex_eq, hd.firstZagrebIndex_eq, hd.maxDegree_eq]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsqrt2_pos.ne', hd_pos]; nlinarith

/-- **Proposition 2.1** (`arXiv:2510.24809`, Prop. 2.1): combined statement of parts (i), (ii),
and (iii) for connected finite simple graphs of order at least `2`. -/
theorem prop_2_1 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Real.sqrt 2 * (#G.edgeFinset : ℝ) ≤ G.hyperbolicSomborIndex ∧
      (G.hyperbolicSomborIndex = Real.sqrt 2 * (#G.edgeFinset : ℝ) ↔ G.IsRegular)) ∧
      ((G.somborIndex / (G.maxDegree : ℝ) ≤ G.hyperbolicSomborIndex ∧
        G.hyperbolicSomborIndex ≤ G.somborIndex / (G.minDegree : ℝ)) ∧
        (G.hyperbolicSomborIndex = G.somborIndex / (G.maxDegree : ℝ) ↔ G.IsRegular) ∧
        (G.hyperbolicSomborIndex = G.somborIndex / (G.minDegree : ℝ) ↔
          ∀ u v, G.Adj u v → G.degree u = G.minDegree ∨ G.degree v = G.minDegree)) ∧
      (G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤ G.hyperbolicSomborIndex ∧
        (G.hyperbolicSomborIndex = G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ↔
          G.IsRegular)) :=
  ⟨prop_2_1_i hconn, prop_2_1_ii hconn hn, prop_2_1_iii hconn hn⟩

/-- **Path remark (`n = 2`)** (`arXiv:2510.24809`, line 169): $HSO(P_2) = \sqrt{2}$. -/
theorem hso_pathGraph_two : (pathGraph 2).hyperbolicSomborIndex = Real.sqrt 2 :=
  hyperbolicSomborIndex_pathGraph_two

/-- **Path remark (`n = 2` counterexample)** (`arXiv:2510.24809`, line 169): the formula
$2\sqrt{5} + (n - 3)\sqrt{2}$ from Lemma 1 of Barman–Das (2026) fails for $P_2$. -/
theorem hso_pathGraph_two_ne_formula :
    (pathGraph 2).hyperbolicSomborIndex ≠ 2 * Real.sqrt 5 + ((2 : ℝ) - 3) * Real.sqrt 2 := by
  rw [hyperbolicSomborIndex_pathGraph_two]; intro h
  have hsq := congrArg (· ^ 2) (by linarith : Real.sqrt 2 = Real.sqrt 5)
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- **Path remark (`n ≥ 3`)** (`arXiv:2510.24809`, line 169): for $n \ge 3$,
$HSO(P_n) = 2\sqrt{5} + (n - 3)\sqrt{2}$. -/
theorem hso_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).hyperbolicSomborIndex = 2 * Real.sqrt 5 + ((n : ℝ) - 3) * Real.sqrt 2 :=
  hyperbolicSomborIndex_pathGraph hn

end Prop21

/-! ### 2. Propositions 2.2 and 2.3 (Single-Edge Insertion) -/

section EdgeInsertion

private lemma mul_sqrt_add_sq_le {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    x * (Real.sqrt (c ^ 2 + y ^ 2) / c) ≤ y * (Real.sqrt (c ^ 2 + x ^ 2) / c) := by
  have hy : 0 ≤ y := hx.le.trans hxy
  rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_) hc.le
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  nlinarith [sq_nonneg c]

private lemma hyperbolicSomborWeight_step_ge {δ y : ℕ} (hδ : 1 ≤ δ) (hy : δ + 1 ≤ y) :
    hyperbolicSomborWeight (δ : ℝ) ((δ + 1 : ℕ) : ℝ) -
        hyperbolicSomborWeight ((δ + 1 : ℕ) : ℝ) ((δ + 1 : ℕ) : ℝ) ≤
      hyperbolicSomborWeight (δ : ℝ) (y : ℝ) -
        hyperbolicSomborWeight ((δ + 1 : ℕ) : ℝ) (y : ℝ) := by
  have hd : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hdx : (δ : ℝ) < ((δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self δ
  have hxy : ((δ + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hx : (0 : ℝ) < ((δ + 1 : ℕ) : ℝ) := hd.trans hdx
  rw [hyperbolicSomborWeight_def, hyperbolicSomborWeight_def, hyperbolicSomborWeight_def,
    hyperbolicSomborWeight_def, min_eq_left hdx.le, min_self, min_eq_left (hdx.le.trans hxy),
    min_eq_left hxy]
  set d : ℝ := (δ : ℝ); set x : ℝ := ((δ + 1 : ℕ) : ℝ); set yr : ℝ := (y : ℝ)
  set a₀ := Real.sqrt (d ^ 2 + x ^ 2) / d; set b₀ := Real.sqrt (x ^ 2 + x ^ 2) / x
  set a₁ := Real.sqrt (d ^ 2 + yr ^ 2) / d; set b₁ := Real.sqrt (x ^ 2 + yr ^ 2) / x
  have hS : ∀ z : ℝ, 0 < Real.sqrt (d ^ 2 + z ^ 2) / d + Real.sqrt (x ^ 2 + z ^ 2) / x :=
    fun _ ↦ add_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) hd)
      (div_pos (Real.sqrt_pos.mpr (by positivity)) hx)
  have hdiff : ∀ z : ℝ,
      (Real.sqrt (d ^ 2 + z ^ 2) / d - Real.sqrt (x ^ 2 + z ^ 2) / x) *
        (Real.sqrt (d ^ 2 + z ^ 2) / d + Real.sqrt (x ^ 2 + z ^ 2) / x) =
        z ^ 2 * (1 / d ^ 2 - 1 / x ^ 2) := fun z ↦ by
    calc _ = (Real.sqrt (d ^ 2 + z ^ 2) / d) ^ 2 - (Real.sqrt (x ^ 2 + z ^ 2) / x) ^ 2 := by ring
      _ = (d ^ 2 + z ^ 2) / d ^ 2 - (x ^ 2 + z ^ 2) / x ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = z ^ 2 * (1 / d ^ 2 - 1 / x ^ 2) := by field_simp [hd.ne', hx.ne']; ring
  have hdiff₀ : (a₀ - b₀) * (a₀ + b₀) = x ^ 2 * (1 / d ^ 2 - 1 / x ^ 2) := hdiff x
  have hdiff₁ : (a₁ - b₁) * (a₁ + b₁) = yr ^ 2 * (1 / d ^ 2 - 1 / x ^ 2) := hdiff yr
  have hS_cross : x ^ 2 * (a₁ + b₁) ≤ yr ^ 2 * (a₀ + b₀) := by
    calc x ^ 2 * (a₁ + b₁) = x * (x * a₁ + x * b₁) := by ring
      _ ≤ x * (yr * a₀ + yr * b₀) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_sqrt_add_sq_le hd hx hxy) (mul_sqrt_add_sq_le hx hx hxy)) hx.le
      _ ≤ yr * (yr * a₀ + yr * b₀) := mul_le_mul_of_nonneg_right hxy (by positivity)
      _ = yr ^ 2 * (a₀ + b₀) := by ring
  have hinv : 0 < 1 / d ^ 2 - 1 / x ^ 2 := by
    rw [sub_pos, one_div_lt_one_div (sq_pos_of_pos hx) (sq_pos_of_pos hd)]
    exact pow_lt_pow_left₀ hdx hd.le (by norm_num)
  have hprod : (a₀ - b₀) * ((a₀ + b₀) * (a₁ + b₁)) ≤ (a₁ - b₁) * ((a₀ + b₀) * (a₁ + b₁)) := by
    calc (a₀ - b₀) * ((a₀ + b₀) * (a₁ + b₁))
        = (a₀ - b₀) * (a₀ + b₀) * (a₁ + b₁) := by ring
      _ = x ^ 2 * (a₁ + b₁) * (1 / d ^ 2 - 1 / x ^ 2) := by rw [hdiff₀]; ring
      _ ≤ yr ^ 2 * (a₀ + b₀) * (1 / d ^ 2 - 1 / x ^ 2) :=
          mul_le_mul_of_nonneg_right hS_cross hinv.le
      _ = (a₁ - b₁) * ((a₀ + b₀) * (a₁ + b₁)) := by rw [mul_right_comm, ← hdiff₁]; ring
  exact le_of_mul_le_mul_right hprod (mul_pos (hS x) (hS yr))

private lemma hyperbolicSomborWeight_diag_pos {δ : ℕ} (hδ : 1 ≤ δ) :
    0 < 2 * (δ : ℝ) * hyperbolicSomborWeight (δ : ℝ) ((δ + 1 : ℕ) : ℝ) -
      (2 * (δ : ℝ) + 1) * hyperbolicSomborWeight ((δ + 1 : ℕ) : ℝ) ((δ + 1 : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hdx : (δ : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ δ
  rw [hyperbolicSomborWeight_self (hd.trans_le hdx), hyperbolicSomborWeight_def, min_eq_left hdx]
  have hmul : 2 * (δ : ℝ) * (Real.sqrt ((δ : ℝ) ^ 2 + ((δ + 1 : ℕ) : ℝ) ^ 2) / (δ : ℝ)) =
      2 * Real.sqrt ((δ : ℝ) ^ 2 + ((δ + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hd.ne']
  rw [hmul, sub_pos]; push_cast
  have hsq_lt : ((2 * (δ : ℝ) + 1) * Real.sqrt 2) ^ 2 <
      (2 * Real.sqrt ((δ : ℝ) ^ 2 + ((δ : ℝ) + 1) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; linarith
  nlinarith [Real.sqrt_nonneg ((δ : ℝ) ^ 2 + ((δ : ℝ) + 1) ^ 2), Real.sqrt_nonneg 2, hd]

/-- **Proposition 2.2** (`arXiv:2510.24809`, Prop. 2.2): if `1 ≤ G.minDegree` and `u ≠ v` are
non-adjacent vertices of degree `G.minDegree` whose neighbors all have degree strictly larger
than `G.minDegree`, then `HSO(G + uv) < HSO(G)`. -/
theorem prop_2_2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hδ : 1 ≤ G.minDegree) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hdu : G.degree u = G.minDegree)
    (hNu : ∀ u' ∈ G.neighborFinset u, G.minDegree < G.degree u')
    (hdv : G.degree v = G.minDegree)
    (hNv : ∀ v' ∈ G.neighborFinset v, G.minDegree < G.degree v') :
    (G ⊔ SimpleGraph.edge u v).hyperbolicSomborIndex < G.hyperbolicSomborIndex := by
  rw [← sub_pos, hyperbolicSomborIndex_def, hyperbolicSomborIndex_def,
    G.edgeDegreeSum_sup_edge_sub hne hnadj]
  set c : ℝ := hyperbolicSomborWeight (G.minDegree : ℝ) ((G.minDegree + 1 : ℕ) : ℝ) -
    hyperbolicSomborWeight ((G.minDegree + 1 : ℕ) : ℝ) ((G.minDegree + 1 : ℕ) : ℝ)
  have hsum_nb : ∀ w : V, G.degree w = G.minDegree →
      (∀ w' ∈ G.neighborFinset w, G.minDegree < G.degree w') →
      (G.minDegree : ℝ) * c ≤ ∑ w' ∈ G.neighborFinset w,
        (hyperbolicSomborWeight (G.degree w : ℝ) (G.degree w' : ℝ) -
          hyperbolicSomborWeight ((G.degree w + 1 : ℕ) : ℝ) (G.degree w' : ℝ)) := by
    intro w hdw hNw
    have hcard : (#(G.neighborFinset w) : ℝ) * c = (G.minDegree : ℝ) * c := by
      rw [G.card_neighborFinset_eq_degree, hdw]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w' hw' ↦ hdw ▸ hyperbolicSomborWeight_step_ge hδ (hNw w' hw')
  have hsum_u := hsum_nb u hdu hNu; have hsum_v := hsum_nb v hdv hNv
  have hpos := hyperbolicSomborWeight_diag_pos hδ
  have hcomb : 2 * (G.minDegree : ℝ) *
      hyperbolicSomborWeight (G.minDegree : ℝ) ((G.minDegree + 1 : ℕ) : ℝ) -
      (2 * (G.minDegree : ℝ) + 1) *
        hyperbolicSomborWeight ((G.minDegree + 1 : ℕ) : ℝ) ((G.minDegree + 1 : ℕ) : ℝ) =
      (G.minDegree : ℝ) * c + (G.minDegree : ℝ) * c -
        hyperbolicSomborWeight ((G.minDegree + 1 : ℕ) : ℝ) ((G.minDegree + 1 : ℕ) : ℝ) := by
    dsimp only [c]; ring
  rw [hdu] at hsum_u ⊢; rw [hdv] at hsum_v ⊢
  push_cast at hsum_u hsum_v hpos hcomb ⊢; linarith

/-- Non-vacuity witness for Proposition 2.2: adding edge `{0, 4}` to `pathGraph 5` yields
`C₅` and strictly decreases the hyperbolic Sombor index. -/
theorem prop_2_2_nonvacuity :
    1 ≤ (pathGraph 5).minDegree ∧ (0 : Fin 5) ≠ 4 ∧ ¬ (pathGraph 5).Adj 0 4 ∧
      (pathGraph 5).degree 0 = (pathGraph 5).minDegree ∧
      (∀ u' ∈ (pathGraph 5).neighborFinset 0, (pathGraph 5).minDegree < (pathGraph 5).degree u') ∧
      (pathGraph 5).degree 4 = (pathGraph 5).minDegree ∧
      (∀ v' ∈ (pathGraph 5).neighborFinset 4, (pathGraph 5).minDegree < (pathGraph 5).degree v') ∧
      (pathGraph 5 ⊔ SimpleGraph.edge (0 : Fin 5) 4).hyperbolicSomborIndex <
        (pathGraph 5).hyperbolicSomborIndex :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   prop_2_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma hyperbolicSomborWeight_sub_succ_le_zero {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    hyperbolicSomborWeight (b : ℝ) (a : ℝ) -
      hyperbolicSomborWeight ((b + 1 : ℕ) : ℝ) (a : ℝ) ≤ 0 := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hab1 : (a : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast hab.trans (Nat.le_succ b)
  rw [hyperbolicSomborWeight_def, hyperbolicSomborWeight_def,
    min_eq_right (Nat.cast_le.mpr hab : (a : ℝ) ≤ (b : ℝ)), min_eq_right hab1, sub_nonpos]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) ha0.le
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) b]

/-- **Proposition 2.3** (`arXiv:2510.24809`, Prop. 2.3): if `u ≠ v` are non-adjacent vertices
whose degrees are at least those of all their respective neighbors, then `HSO(G) < HSO(G + uv)`.
(The paper's hypothesis `1 ≤ G.minDegree` is unused and omitted: adjacent pairs already have
degree `≥ 1`, and isolated vertices contribute empty sums.) -/
theorem prop_2_3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hNu : ∀ u' ∈ G.neighborFinset u, G.degree u' ≤ G.degree u)
    (hNv : ∀ v' ∈ G.neighborFinset v, G.degree v' ≤ G.degree v) :
    G.hyperbolicSomborIndex < (G ⊔ SimpleGraph.edge u v).hyperbolicSomborIndex := by
  rw [← sub_neg, hyperbolicSomborIndex_def, hyperbolicSomborIndex_def,
    G.edgeDegreeSum_sup_edge_sub hne hnadj]
  have hsum_nb : ∀ w : V, (∀ w' ∈ G.neighborFinset w, G.degree w' ≤ G.degree w) →
      ∑ w' ∈ G.neighborFinset w,
        (hyperbolicSomborWeight (G.degree w : ℝ) (G.degree w' : ℝ) -
          hyperbolicSomborWeight ((G.degree w + 1 : ℕ) : ℝ) (G.degree w' : ℝ)) ≤ 0 :=
    fun w hNw ↦ Finset.sum_nonpos fun w' hw' ↦ by
      have hadj : G.Adj w w' := (G.mem_neighborFinset w w').mp hw'
      push_cast
      exact_mod_cast hyperbolicSomborWeight_sub_succ_le_zero (adj_degree_pos hadj).2 (hNw w' hw')
  have hsum_u := hsum_nb u hNu; have hsum_v := hsum_nb v hNv
  have huv_pos : 0 < hyperbolicSomborWeight ((G.degree u : ℝ) + 1) ((G.degree v : ℝ) + 1) :=
    hyperbolicSomborWeight_pos (by positivity) (by positivity)
  push_cast at hsum_u hsum_v ⊢; linarith

/-- Non-vacuity witness for Proposition 2.3: adding edge `{1, 3}` to `pathGraph 5` strictly
increases the hyperbolic Sombor index. -/
theorem prop_2_3_nonvacuity :
    1 ≤ (pathGraph 5).minDegree ∧ (1 : Fin 5) ≠ 3 ∧ ¬ (pathGraph 5).Adj 1 3 ∧
      (∀ u' ∈ (pathGraph 5).neighborFinset 1, (pathGraph 5).degree u' ≤ (pathGraph 5).degree 1) ∧
      (∀ v' ∈ (pathGraph 5).neighborFinset 3, (pathGraph 5).degree v' ≤ (pathGraph 5).degree 3) ∧
      (pathGraph 5).hyperbolicSomborIndex <
        (pathGraph 5 ⊔ SimpleGraph.edge (1 : Fin 5) 3).hyperbolicSomborIndex :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   prop_2_3 (by decide) (by decide) (by decide) (by decide)⟩

end EdgeInsertion

/-! ### 3. Lemma 2.1 and Proposition 2.4 (Ali et al. Path/Cycle Bound) -/

section AliPathCycle

/-- **Lemma 2.1 (lower bound)** (`arXiv:2510.24809`, Lemma 2.1; Ali et al. 2025): for a
connected graph of order `n ≥ 4` and symmetric weight `w`, positivity of `bidLinearPhi w` on
`1 ≤ i ≤ j ≤ n - 1` outside `{(1, 1), (1, 2), (2, 2)}` yields the linear lower bound with
equality iff `G` is `Pₙ` or `Cₙ`. (Unused nonnegativity/off-diagonal positivity hypotheses on
`w` are omitted.) -/
theorem lemma_2_1_ge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hpos : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → 0 < bidLinearPhi w i j) :
    2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
        (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ≤ G.edgeDegreeSum w hw ∧
      (G.edgeDegreeSum w hw =
          2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
            (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
          Nonempty (G ≃g cycleGraph (Fintype.card V))) :=
  ⟨hconn.edgeDegreeSum_ge_of_bidLinearPhi_pos (by omega) w hw hpos,
   hconn.edgeDegreeSum_eq_of_bidLinearPhi_pos_iff (by omega) w hw hpos⟩

/-- **Lemma 2.1 (upper bound)** (`arXiv:2510.24809`, Lemma 2.1; Ali et al. 2025): when
`bidLinearPhi w < 0` on `1 ≤ i ≤ j ≤ n - 1` outside `{(1, 1), (1, 2), (2, 2)}`, the linear
inequality is reversed with equality iff `G` is `Pₙ` or `Cₙ`. -/
theorem lemma_2_1_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hneg : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → bidLinearPhi w i j < 0) :
    G.edgeDegreeSum w hw ≤
        2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
          (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ∧
      (G.edgeDegreeSum w hw =
          2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
            (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
          Nonempty (G ≃g cycleGraph (Fintype.card V))) :=
  ⟨hconn.edgeDegreeSum_le_of_bidLinearPhi_neg (by omega) w hw hneg,
   hconn.edgeDegreeSum_eq_of_bidLinearPhi_neg_iff (by omega) w hw hneg⟩

private lemma hso_bidLinearPhi_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (h11 : (i, j) ≠ (1, 1)) (h12 : (i, j) ≠ (1, 2)) (h22 : (i, j) ≠ (2, 2)) :
    0 < bidLinearPhi (fun x y ↦ hyperbolicSomborWeight (x : ℝ) (y : ℝ)) i j := by
  have hj3 : 3 ≤ j := by
    by_contra! hj2
    have hcases : i = 1 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 2 := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hj_ge3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
  have hw12 : hyperbolicSomborWeight (1 : ℝ) 2 = Real.sqrt 5 := by
    rw [hyperbolicSomborWeight_def, min_eq_left (by norm_num)]
    norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]
  have hw22 : hyperbolicSomborWeight (2 : ℝ) 2 = Real.sqrt 2 :=
    hyperbolicSomborWeight_self (by norm_num)
  rw [bidLinearPhi_def, Nat.cast_one, Nat.cast_ofNat, hw12, hw22,
    hyperbolicSomborWeight_def, min_eq_left hij_r]
  set r : ℝ := (i : ℝ); set s : ℝ := (j : ℝ)
  have hs2_lo : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs5_lo : (2.236 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2.237 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_gt : s < Real.sqrt (r ^ 2 + s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hi_pos])
  -- At s = 8 the slope in r is positive, so split at j ≤ 7 vs 8 ≤ j.
  have hF_pos : 0 < (2 * Real.sqrt 5 - 3 * Real.sqrt 2) * r * s -
      2 * (Real.sqrt 5 - Real.sqrt 2) * (r + s) + s ^ 2 := by
    rcases le_or_gt j 7 with hj7 | hj8
    · have : s ≤ 7 := by dsimp only [s]; exact_mod_cast hj7
      nlinarith [show (2 * Real.sqrt 5 - 3 * Real.sqrt 2) * s -
        2 * (Real.sqrt 5 - Real.sqrt 2) < 0 by nlinarith]
    · have : (8 : ℝ) ≤ s := by dsimp only [s]; exact_mod_cast hj8
      nlinarith [show 0 < (2 * Real.sqrt 5 - 3 * Real.sqrt 2) * s -
        2 * (Real.sqrt 5 - Real.sqrt 2) by nlinarith]
  have hrs_num : 0 < (2 * Real.sqrt 5 - 3 * Real.sqrt 2) * r * s -
      2 * (Real.sqrt 5 - Real.sqrt 2) * (r + s) + s * Real.sqrt (r ^ 2 + s ^ 2) := by nlinarith
  have heq : Real.sqrt (r ^ 2 + s ^ 2) / r +
      2 * Real.sqrt 5 * (r * s - r - s) / (r * s) +
      Real.sqrt 2 * (2 * r + 2 * s - 3 * (r * s)) / (r * s) =
      ((2 * Real.sqrt 5 - 3 * Real.sqrt 2) * r * s -
        2 * (Real.sqrt 5 - Real.sqrt 2) * (r + s) + s * Real.sqrt (r ^ 2 + s ^ 2)) / (r * s) := by
    field_simp [hi_pos.ne', hj_pos.ne']; ring
  rw [heq]; exact div_pos hrs_num (mul_pos hi_pos hj_pos)

/-- **Proposition 2.4** (`arXiv:2510.24809`, Prop. 2.4): for a connected finite simple graph
`G` of order `n ≥ 4` and size `m`,
`2(√5 - √2)n + (3√2 - 2√5)m ≤ HSO(G)`, with equality iff `G ≃g Pₙ` or `G ≃g Cₙ`. -/
theorem prop_2_4 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    2 * (Real.sqrt 5 - Real.sqrt 2) * (Fintype.card V : ℝ) +
        (3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (#G.edgeFinset : ℝ) ≤ G.hyperbolicSomborIndex ∧
      (G.hyperbolicSomborIndex =
          2 * (Real.sqrt 5 - Real.sqrt 2) * (Fintype.card V : ℝ) +
            (3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (#G.edgeFinset : ℝ) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
          Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  have hw12 : hyperbolicSomborWeight ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = Real.sqrt 5 := by
    rw [Nat.cast_one, Nat.cast_ofNat, hyperbolicSomborWeight_def, min_eq_left (by norm_num)]
    norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]
  have hw22 : hyperbolicSomborWeight ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = Real.sqrt 2 := by
    rw [Nat.cast_ofNat, hyperbolicSomborWeight_self (by norm_num)]
  have hlem := lemma_2_1_ge hconn hn (fun x y ↦ hyperbolicSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ hyperbolicSomborWeight_comm _ _)
    fun i j hi hij _ h11 h12 h22 ↦ hso_bidLinearPhi_pos hi hij h11 h12 h22
  rwa [← hyperbolicSomborIndex_def, hw12, hw22] at hlem

end AliPathCycle

/-! ### 4. Theorem 2.1, Lemma 2.2, Proposition 2.5, and Tree Remark -/

section ExtremalConnectedAndTrees

/-- **Theorem 2.1** (`arXiv:2510.24809`, Thm. 2.1; Deng et al. 2015): on a graph `G` of order
`n ≥ 3` without isolated vertices, if `w(i, j) < ((n - 1) / n)(1 / i + 1 / j) w(1, n - 1)` for
every `1 ≤ i ≤ j ≤ n - 1` with `(i, j) ≠ (1, n - 1)`, then `edgeDegreeSum w ≤ (n - 1)w(1, n - 1)`,
with equality iff `G ≃g Sₙ`. (Unused nonnegativity/off-diagonal positivity on `w` are omitted.)
-/
theorem theorem_2_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hdeg : ∀ v, 1 ≤ G.degree v)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hdeng : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 → ¬ (i = 1 ∧ j = Fintype.card V - 1) →
      w i j < ((Fintype.card V - 1 : ℝ) / (Fintype.card V : ℝ)) *
        ((1 : ℝ) / i + (1 : ℝ) / j) * w 1 (Fintype.card V - 1)) :
    G.edgeDegreeSum w hw ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * w 1 (Fintype.card V - 1) ∧
      (G.edgeDegreeSum w hw = ((Fintype.card V - 1 : ℕ) : ℝ) * w 1 (Fintype.card V - 1) ↔
        Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) :=
  ⟨edgeDegreeSum_le_star_of_deng_condition hn hdeg w hw hdeng,
   edgeDegreeSum_eq_star_of_deng_condition_iff hn hdeg w hw hdeng⟩

private lemma deng_ratio_sqrt_le {k y m : ℝ} (hk : 0 < k) (hy : 0 < y) (hym : y ≤ m) :
    (m + k) * y * Real.sqrt (y ^ 2 + k ^ 2) ≤ (y + k) * m * Real.sqrt (m ^ 2 + k ^ 2) := by
  have hm : 0 ≤ m := hy.le.trans hym
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hdiff : (y + k) ^ 2 * m ^ 2 * (m ^ 2 + k ^ 2) -
      (m + k) ^ 2 * y ^ 2 * (y ^ 2 + k ^ 2) =
      (m - y) * (k ^ 2 * ((m + y) * (m ^ 2 + y ^ 2 + k ^ 2)) +
        2 * k * m * y * (m ^ 2 + m * y + y ^ 2 + k ^ 2) + m ^ 2 * y ^ 2 * (m + y)) := by ring
  rw [← sub_nonneg, hdiff]
  exact mul_nonneg (sub_nonneg.mpr hym) (by positivity)

/-- **Lemma 2.2** (`arXiv:2510.24809`, Lemma 2.2): the hyperbolic Sombor weight satisfies Deng
et al.'s star condition for all `1 ≤ i ≤ j ≤ n - 1` with `(i, j) ≠ (1, n - 1)` when `n ≥ 3`. -/
theorem lemma_2_2 {n i j : ℕ} (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n - 1)
    (hne : ¬ (i = 1 ∧ j = n - 1)) :
    hyperbolicSomborWeight (i : ℝ) (j : ℝ) <
      ((n - 1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
        hyperbolicSomborWeight 1 ((n - 1 : ℕ) : ℝ) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hyperbolicSomborWeight_def, hyperbolicSomborWeight_def,
    min_eq_left (Nat.cast_le.mpr hij), min_eq_left hn1_ge1, div_one, one_pow, hcast]
  set x : ℝ := (i : ℝ); set y : ℝ := (j : ℝ); set N : ℝ := (n : ℝ); set M : ℝ := N - 1
  have hN3 : (3 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hM : (2 : ℝ) ≤ M := by dsimp only [M]; linarith
  have hmain : y * N * Real.sqrt (x ^ 2 + y ^ 2) < (x + y) * M * Real.sqrt (1 + M ^ 2) := by
    rcases eq_or_lt_of_le hi with rfl | hi2
    · have hj_le2 : j ≤ n - 2 := by omega
      set K : ℝ := ((n - 2 : ℕ) : ℝ)
      have hK_pos : 0 < K := by dsimp only [K]; exact Nat.cast_pos.mpr (by omega)
      have hyK : y ≤ K := by dsimp only [y, K]; exact_mod_cast hj_le2
      have hKM : K + 1 = M := by dsimp only [K, M, N]; rw [Nat.cast_sub (by omega)]; ring
      have h1 := deng_ratio_sqrt_le zero_lt_one hj_pos hyK
      rw [one_pow, hKM, add_comm (y ^ 2), add_comm y 1] at h1
      have hM_gt : N * K < M ^ 2 := by
        have hKN : K = M - 1 := by linarith
        rw [hKN, show N = M + 1 by dsimp only [M]; ring]; ring_nf; linarith
      have h2 : N * K * Real.sqrt (K ^ 2 + 1) < M ^ 2 * Real.sqrt (1 + M ^ 2) :=
        mul_lt_mul'' hM_gt (Real.sqrt_lt_sqrt (by positivity) (by rw [← hKM]; nlinarith))
          (by positivity) (by positivity)
      dsimp only [x]; rw [Nat.cast_one, one_pow]; nlinarith [h1, h2, hn_pos]
    · have hi2_r : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hi2
      have hxy_r : x ≤ y := Nat.cast_le.mpr hij
      have hyM : y ≤ M := by
        dsimp only [y, M, N]; rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]; exact_mod_cast hjn
      have h1 : (y + 2) * Real.sqrt (x ^ 2 + y ^ 2) ≤ (x + y) * Real.sqrt (y ^ 2 + 4) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hid : (x + y) ^ 2 * (y ^ 2 + 4) - (y + 2) ^ 2 * (x ^ 2 + y ^ 2) =
            2 * y * (x - 2) * (y ^ 2 - 2 * x) := by ring
        rw [← sub_nonneg, hid]
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hi2_r)) (by nlinarith)
      have h2 : (M + 2) * y * Real.sqrt (y ^ 2 + 4) ≤ (y + 2) * M * Real.sqrt (M ^ 2 + 4) := by
        simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using deng_ratio_sqrt_le zero_lt_two hj_pos hyM
      have h12 : (M + 2) * y * Real.sqrt (x ^ 2 + y ^ 2) ≤
          (x + y) * M * Real.sqrt (M ^ 2 + 4) := by
        refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < y + 2)
        have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (M + 2) * y)
        have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x + y)
        ring_nf at h1' h2' ⊢; linarith
      have h3 : N * Real.sqrt (M ^ 2 + 4) < (M + 2) * Real.sqrt (1 + M ^ 2) := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hid : (M + 2) ^ 2 * (1 + M ^ 2) - N ^ 2 * (M ^ 2 + 4) =
            2 * (N ^ 2 * (N - 3) + N + 1) := by dsimp only [M]; ring
        rw [← sub_pos, hid]; nlinarith
      refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ M + 2)
      have h12' := mul_le_mul_of_nonneg_left h12 hn_pos.le
      have h3' := mul_lt_mul_of_pos_left h3 (by positivity : 0 < (x + y) * M)
      ring_nf at h12' h3' ⊢; linarith
  have heq : (M / N) * (1 / x + 1 / y) * Real.sqrt (1 + M ^ 2) =
      ((x + y) * M * Real.sqrt (1 + M ^ 2)) / (N * x * y) := by
    field_simp [hn_pos.ne', hi_pos.ne', hj_pos.ne']; ring
  rw [heq, lt_div_iff₀ (by positivity)]
  calc Real.sqrt (x ^ 2 + y ^ 2) / x * (N * x * y) = y * N * Real.sqrt (x ^ 2 + y ^ 2) := by
        field_simp [hi_pos.ne']
    _ < (x + y) * M * Real.sqrt (1 + M ^ 2) := hmain

private lemma hso_cycleGraph_lt_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).hyperbolicSomborIndex < (pathGraph n).hyperbolicSomborIndex := by
  rw [hyperbolicSomborIndex_cycleGraph hn, hyperbolicSomborIndex_pathGraph hn]
  have h25 : 3 * Real.sqrt 2 < 2 * Real.sqrt 5 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  linarith

private lemma card_edgeFinset_eq_of_iso_cycleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (ec : G ≃g cycleGraph (Fintype.card V)) : #G.edgeFinset = Fintype.card V := by
  have hce := ec.edgeDegreeSum_eq (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [edgeDegreeSum_const, card_edgeFinset_cycleGraph hn, mul_one] at hce
  exact_mod_cast hce

private lemma iso_cycleGraph_of_isRegularOfDegree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hd : G.IsRegularOfDegree 2) : Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two (fun v ↦ (hd v).le) with
    ⟨⟨ep⟩⟩ | ⟨_, ec⟩
  · exfalso
    have hT := ep.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg_sum : ∑ v : V, G.degree v = 2 * Fintype.card V := by
      rw [Finset.sum_congr rfl fun v _ ↦ hd v]; simp [mul_comm]
    have := hT.card_edgeFinset; omega
  · exact ec

/-- **Proposition 2.5** (`arXiv:2510.24809`, Prop. 2.5): among connected finite simple graphs
`G` of order `n ≥ 3`, `HSO(Cₙ) ≤ HSO(G) ≤ HSO(Sₙ)`, with left equality iff `G ≃g Cₙ` and right
equality iff `G ≃g Sₙ`. -/
theorem prop_2_5 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ((cycleGraph (Fintype.card V)).hyperbolicSomborIndex ≤ G.hyperbolicSomborIndex ∧
      G.hyperbolicSomborIndex ≤
        (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))).hyperbolicSomborIndex) ∧
      (G.hyperbolicSomborIndex = (cycleGraph (Fintype.card V)).hyperbolicSomborIndex ↔
        Nonempty (G ≃g cycleGraph (Fintype.card V))) ∧
      (G.hyperbolicSomborIndex =
          (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))).hyperbolicSomborIndex ↔
        Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ v, 1 ≤ G.degree v := fun v ↦ hconn.one_le_degree_of_nontrivial v
  have hstar_val : (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))).hyperbolicSomborIndex =
      ((Fintype.card V - 1 : ℕ) : ℝ) *
        hyperbolicSomborWeight 1 ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [hyperbolicSomborIndex_starGraph, Fintype.card_fin, hyperbolicSomborWeight_def,
      min_eq_left (Nat.one_le_cast.mpr (by omega)), div_one, one_pow, add_comm (1 : ℝ)]
  have hthm := theorem_2_1 hn hdeg (fun x y ↦ hyperbolicSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ hyperbolicSomborWeight_comm _ _)
    fun i j hi hij hjn hne ↦ by simpa only [Nat.cast_one] using lemma_2_2 hn hi hij hjn hne
  simp only [Nat.cast_one] at hthm
  rw [← hyperbolicSomborIndex_def, ← hstar_val] at hthm
  have hm_ge : Fintype.card V - 1 ≤ #G.edgeFinset := hconn.card_sub_one_le_card_edgeFinset
  have hC_lt_P := hso_cycleGraph_lt_pathGraph hn
  have hleft : (cycleGraph (Fintype.card V)).hyperbolicSomborIndex ≤ G.hyperbolicSomborIndex ∧
      (G.hyperbolicSomborIndex = (cycleGraph (Fintype.card V)).hyperbolicSomborIndex ↔
        Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
    rcases eq_or_lt_of_le hm_ge with hm_eq | hm_gt
    · have hstrict : (cycleGraph (Fintype.card V)).hyperbolicSomborIndex <
          G.hyperbolicSomborIndex := by
        rcases eq_or_lt_of_le hn with hn3 | hn4
        · have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
            have := G.degree_lt_card_verts v; omega
          rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with
            ⟨⟨ep⟩⟩ | ⟨_, ⟨ec⟩⟩
          · rw [ep.hyperbolicSomborIndex_eq]; exact hC_lt_P
          · exfalso; have := card_edgeFinset_eq_of_iso_cycleGraph hn ec; omega
        · have h24 := (prop_2_4 hconn hn4).1
          have hm_r : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
            rw [← hm_eq, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
          rw [hm_r] at h24
          have hP_le : (pathGraph (Fintype.card V)).hyperbolicSomborIndex ≤
              G.hyperbolicSomborIndex := by
            rw [hyperbolicSomborIndex_pathGraph (by omega)]; linarith
          exact hC_lt_P.trans_le hP_le
      refine ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun ⟨ec⟩ ↦ ?_⟩⟩
      exfalso; have := card_edgeFinset_eq_of_iso_cycleGraph hn ec; omega
    · have hm_ge_n : Fintype.card V ≤ #G.edgeFinset := by omega
      have h1 := prop_2_1_i hconn
      have hC_le_m : (cycleGraph (Fintype.card V)).hyperbolicSomborIndex ≤
          Real.sqrt 2 * (#G.edgeFinset : ℝ) := by
        rw [hyperbolicSomborIndex_cycleGraph hn, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_ge_n) (Real.sqrt_nonneg _)
      refine ⟨hC_le_m.trans h1.1, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.hyperbolicSomborIndex_eq⟩⟩
      have hm_eq_r : Real.sqrt 2 * (#G.edgeFinset : ℝ) =
          (cycleGraph (Fintype.card V)).hyperbolicSomborIndex := le_antisymm (heq ▸ h1.1) hC_le_m
      have hm_eq_n : #G.edgeFinset = Fintype.card V := by
        rw [hyperbolicSomborIndex_cycleGraph hn, mul_comm] at hm_eq_r
        exact Nat.cast_inj.mp
          (mul_right_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' hm_eq_r)
      obtain ⟨d, hd⟩ := h1.2.mp (heq.trans hm_eq_r.symm)
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hdeg_sum : ∑ v : V, G.degree v = d * Fintype.card V := by
        rw [Finset.sum_congr rfl fun v _ ↦ hd v]; simp [mul_comm]
      have hd2 : d = 2 := Nat.mul_left_cancel (by omega : 0 < Fintype.card V) (by linarith)
      exact iso_cycleGraph_of_isRegularOfDegree_two hconn hn (hd2 ▸ hd)
  exact ⟨⟨hleft.1, hthm.1⟩, hleft.2, hthm.2⟩

/-- **Tree extremal bounds** (`arXiv:2510.24809`, lines 342–343; Barman–Das 2026, Thm. 5):
for any tree `G` of order `n ≥ 4`,
`2√5 + (n - 3)√2 ≤ HSO(G) ≤ (n - 1)√((n - 1)^2 + 1)`, with left equality iff `G ≃g Pₙ` and
right equality iff `G ≃g Sₙ`. -/
theorem tree_hyperbolicSombor_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hn : 4 ≤ Fintype.card V) :
    (2 * Real.sqrt 5 + ((Fintype.card V : ℝ) - 3) * Real.sqrt 2 ≤ G.hyperbolicSomborIndex ∧
      G.hyperbolicSomborIndex ≤ ((Fintype.card V - 1 : ℕ) : ℝ) *
        Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 + 1)) ∧
      (G.hyperbolicSomborIndex =
          2 * Real.sqrt 5 + ((Fintype.card V : ℝ) - 3) * Real.sqrt 2 ↔
        Nonempty (G ≃g pathGraph (Fintype.card V))) ∧
      (G.hyperbolicSomborIndex = ((Fintype.card V - 1 : ℕ) : ℝ) *
          Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 + 1) ↔
        Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) := by
  have hnot_cyc : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V)) := fun ⟨e⟩ ↦
    not_isAcyclic_cycleGraph (by omega) (e.isTree_iff.mp hT).isAcyclic
  have h24 := prop_2_4 hT.connected hn
  have h25 := prop_2_5 hT.connected (by omega)
  have hm_r : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have : (#G.edgeFinset : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hT.card_edgeFinset
    linarith
  have hlin : 2 * (Real.sqrt 5 - Real.sqrt 2) * (Fintype.card V : ℝ) +
      (3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (#G.edgeFinset : ℝ) =
      2 * Real.sqrt 5 + ((Fintype.card V : ℝ) - 3) * Real.sqrt 2 := by rw [hm_r]; ring
  rw [hlin] at h24
  have hstar_val : (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))).hyperbolicSomborIndex =
      ((Fintype.card V - 1 : ℕ) : ℝ) * Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 + 1) := by
    rw [hyperbolicSomborIndex_starGraph, Fintype.card_fin]
  rw [hstar_val] at h25
  refine ⟨⟨h24.1, h25.1.2⟩, ⟨fun heq ↦ (h24.2.mp heq).resolve_right hnot_cyc,
    fun hp ↦ h24.2.mpr (Or.inl hp)⟩, h25.2.2⟩

/-- Non-vacuity witness for `tree_hyperbolicSombor_bounds`: on `Fin 4`, `pathGraph 4` and
`starGraph (0 : Fin 4)` are trees attaining the lower and upper bounds respectively. -/
theorem tree_hyperbolicSombor_bounds_witness :
    (pathGraph 4).IsTree ∧ 4 ≤ Fintype.card (Fin 4) ∧
      (pathGraph 4).hyperbolicSomborIndex =
        2 * Real.sqrt 5 + ((Fintype.card (Fin 4) : ℝ) - 3) * Real.sqrt 2 ∧
      (starGraph (0 : Fin 4)).IsTree ∧
      (starGraph (0 : Fin 4)).hyperbolicSomborIndex =
        ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) *
          Real.sqrt (((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) ^ 2 + 1) := by
  have hTp : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hTs : (starGraph (0 : Fin 4)).IsTree := isTree_starGraph 0
  have hn : 4 ≤ Fintype.card (Fin 4) := by decide
  exact ⟨hTp, hn, (tree_hyperbolicSombor_bounds hTp hn).2.1.mpr ⟨Iso.refl⟩, hTs,
    (tree_hyperbolicSombor_bounds hTs hn).2.2.mpr ⟨Iso.refl⟩⟩

end ExtremalConnectedAndTrees

end Papers.arxiv_2510_24809
