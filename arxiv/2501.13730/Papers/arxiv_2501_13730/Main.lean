/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2501_13730.BoxPermutation
public import Papers.arxiv_2501_13730.CombinatorialEmbedding
public import Papers.arxiv_2501_13730.LowerBound
public import Papers.arxiv_2501_13730.UpperBound

/-!
# Main Theorems of Hypercube Minor-Universality (`arXiv:2501.13730`)

This module assembles the headline theorems of Itai Benjamini, Or Kalifa, and Elad Tzalik,
*Hypercube minor-universality* (`main.tex`), in the exact
`SimpleGraph.IsMinorUniversal` formulation from Section 1, together with joint intended-domain
non-vacuity witnesses showing that all main-theorem hypotheses are jointly satisfied on concrete
non-degenerate finite graphs and products:

1. **Theorem A (`SimpleGraph.hypercube_minor_universality`)**:
   - Lower bound: there exists an absolute constant $c > 0$ such that for all $d \ge 1$, the
     $d$-dimensional hypercube $Q_d$ (`SimpleGraph.hypercubeGraph d`) is
     $c \cdot 2^d / d$-minor-universal.
   - Upper bound: there exists an absolute constant $C > 0$ such that for all $d \ge 1$, the
     $d$-dimensional hypercube $Q_d$ is not $C \cdot 2^d / \sqrt{d}$-minor-universal.
2. **Theorem B (`SimpleGraph.product_graph_minor_universality`)**:
   - Part 1 (lower bound): for any $k \in \mathbb{N}$ and $n \ge 1$, any connected $4$-vertex graph
     $H_4$, any connected $k$-vertex graph $H_k$, and any family $G_1, \dots, G_n$ of connected
     graphs each on at most $k$ vertices, the Cartesian box product
     $H_4 \mathbin{\square} C_{6n - 2} \mathbin{\square} H_k \mathbin{\square} \square_i G_i$ is
     $\frac{1}{16} \prod_{i=1}^n |V(G_i)|$-minor-universal.
   - Part 2 (upper bound, repaired with $k \ge 2$): for every $k \ge 2$, there exists a constant
     $C = C(k) > 0$ such that for every $n \ge 1$ and every family $G_1, \dots, G_n$ of finite
     graphs each on at most $k$ vertices, $\square_{i=1}^n G_i$ is not
     $C \cdot k^n / \sqrt{n}$-minor-universal.
3. **Dedicated upper-bound formulations in `IsMinorUniversal` form**:
   `SimpleGraph.exists_const_not_isMinorUniversal_hypercubeGraph` and
   `SimpleGraph.exists_const_not_isMinorUniversal_piBoxProd`.
4. **Counterexample to unguarded Theorem B(2) at $k = 1$**:
   `SimpleGraph.not_exists_const_not_isMinorUniversal_piBoxProd_one` disproves the missing
   $k \ge 2$ restriction in Section 1 of the source.
5. **Joint intended-domain witnesses**: concrete non-degenerate witnesses on $Q_{20}$ and
   products of complete graphs verifying non-vacuity of the main theorems.

## Main declarations

* `SimpleGraph.exists_const_not_isMinorUniversal_hypercubeGraph`
* `SimpleGraph.exists_const_not_isMinorUniversal_piBoxProd`
* `SimpleGraph.hypercube_minor_universality`
* `SimpleGraph.product_graph_minor_universality`
* `SimpleGraph.not_exists_const_not_isMinorUniversal_piBoxProd_one`
* `SimpleGraph.hypercube_minor_universality_witness`
* `SimpleGraph.product_graph_minor_universality_witness`

## Source correspondence

Corresponds to `main.tex`:

* `\label{thm: minors in hypercube}` (Theorem A, Section 1) —
  `SimpleGraph.hypercube_minor_universality`.
* `\label{thm: product graph minor-universality}` (Theorem B, Section 1) —
  `SimpleGraph.product_graph_minor_universality` (with `k = 1` counterexample to the unguarded
  item 2 in `SimpleGraph.not_exists_const_not_isMinorUniversal_piBoxProd_one`).
* `\label{thm: upper bound}` (Section 5) —
  `SimpleGraph.exists_const_not_isMinorUniversal_hypercubeGraph`.
* Generalized upper bound (Section 5.1) —
  `SimpleGraph.exists_const_not_isMinorUniversal_piBoxProd`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13730

open _root_.SimpleGraph

namespace SimpleGraph

section UpperBoundIsMinorUniversal

/-- Upper bound on hypercube minor-universality: there exists an absolute constant `C > 0` such
that for every `d ≥ 1`, the `d`-dimensional hypercube `SimpleGraph.hypercubeGraph d` is not
`C * 2 ^ d / Real.sqrt d`-minor-universal. -/
theorem exists_const_not_isMinorUniversal_hypercubeGraph :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ¬ IsMinorUniversal (hypercubeGraph d) (C * (2 : ℝ) ^ d / Real.sqrt d) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_not_isMinor_hypercubeGraph
  refine ⟨C, hC_pos, fun d hd huniv ↦ ?_⟩
  obtain ⟨m, H, hnoiso, hedges, hnotminor⟩ := hC d hd
  exact hnotminor (huniv m H hnoiso hedges)

/-- Upper bound on product-graph minor-universality: for every `k ≥ 2`, there exists a constant
`C > 0` such that for every `n ≥ 1` and every sequence `G : ∀ i : Fin n, SimpleGraph (V i)` of
finite graphs each having at most `k` vertices, the Cartesian box product `SimpleGraph.piBoxProd G`
is not `C * k ^ n / Real.sqrt n`-minor-universal. -/
theorem exists_const_not_isMinorUniversal_piBoxProd.{u} {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (V : Fin n → Type u) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)),
        (∀ i, Fintype.card (V i) ≤ k) →
        ¬ IsMinorUniversal (piBoxProd G) (C * (k : ℝ) ^ n / Real.sqrt n) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_not_isMinor_piBoxProd.{u} hk
  refine ⟨C, hC_pos, fun n hn V _ G hcard huniv ↦ ?_⟩
  obtain ⟨m, H, hnoiso, hedges, hnotminor⟩ := hC n hn V G hcard
  exact hnotminor (huniv m H hnoiso hedges)

end UpperBoundIsMinorUniversal

section MainTheorems

/-- **Hypercube minor-universality**:
1. There exists an absolute constant `c > 0` such that for all `d ≥ 1`, the `d`-dimensional
   hypercube `SimpleGraph.hypercubeGraph d` is `c * (2 ^ d / d)`-minor-universal.
2. There exists an absolute constant `C > 0` such that for all `d ≥ 1`, `SimpleGraph.hypercubeGraph
   d` is not `C * 2 ^ d / Real.sqrt d`-minor-universal. -/
theorem hypercube_minor_universality :
    (∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
      IsMinorUniversal (hypercubeGraph d) (c * ((2 : ℝ) ^ d / (d : ℝ)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ¬ IsMinorUniversal (hypercubeGraph d) (C * (2 : ℝ) ^ d / Real.sqrt d)) :=
  ⟨exists_const_isMinorUniversal_hypercubeGraph,
    exists_const_not_isMinorUniversal_hypercubeGraph⟩

/-- **Product graph minor-universality**:
1. For every `k : ℕ` and `n ≥ 1`, every connected `4`-vertex graph `H₄`, every connected
   `k`-vertex graph `Hₖ`, and every family `G : ∀ i : Fin n, SimpleGraph (V i)` of connected
   finite graphs each on at most `k` vertices, the Cartesian box product
   `H₄ □ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G))` is
   `(1 / 16) * ∏ i, |V i|`-minor-universal.
2. For every `k ≥ 2`, there exists a constant `C > 0` (depending only on `k`) such that for every
   `n ≥ 1` and every family `G : ∀ i : Fin n, SimpleGraph (V i)` of finite graphs each on at most
   `k` vertices, `SimpleGraph.piBoxProd G` is not `C * k ^ n / Real.sqrt n`-minor-universal. -/
theorem product_graph_minor_universality.{u} :
    (∀ (k n : ℕ), 1 ≤ n → ∀ {W₄ Wₖ : Type u} [Fintype W₄] [Fintype Wₖ]
      {H₄ : SimpleGraph W₄} {Hₖ : SimpleGraph Wₖ},
      H₄.Connected → Fintype.card W₄ = 4 →
      Hₖ.Connected → Fintype.card Wₖ = k →
      ∀ {V : Fin n → Type u} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)),
        (∀ i, (G i).Connected) → (∀ i, Fintype.card (V i) ≤ k) →
        IsMinorUniversal (H₄ □ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G)))
          ((1 / 16 : ℝ) * ∏ i : Fin n, (Fintype.card (V i) : ℝ))) ∧
    (∀ (k : ℕ), 2 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
        ∀ (V : Fin n → Type u) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)),
          (∀ i, Fintype.card (V i) ≤ k) →
          ¬ IsMinorUniversal (piBoxProd G) (C * (k : ℝ) ^ n / Real.sqrt n)) :=
  ⟨fun _ _ hn _ _ _ _ _ _ hH4 hcardH4 hHk hcardHk _ _ _ hG hcardG ↦
      isMinorUniversal_product_lower_bound hn hH4 hcardH4 hHk hcardHk hG hcardG,
    fun _ hk ↦ exists_const_not_isMinorUniversal_piBoxProd.{u} hk⟩

end MainTheorems

section ErratumCounterexample

/-- Counterexample at `k = 1` to the unguarded product-graph minor-universality upper bound:
the single-vertex graph `⊥ : SimpleGraph (Fin 1)` is connected and satisfies `|Fin 1| ≤ 1`, yet for
every `C : ℝ` there exists `n ≥ 1` with `C * 1 ^ n / Real.sqrt n < 1`, at which threshold every
graph is minor-universal (since any finite graph without isolated vertices and `< 1` edges has
`0` edges and hence `0` vertices). -/
theorem not_exists_const_not_isMinorUniversal_piBoxProd_one :
    ((⊥ : SimpleGraph (Fin 1)).Connected ∧ Fintype.card (Fin 1) ≤ 1) ∧
      ¬ ∃ C : ℝ, ∀ (n : ℕ), 1 ≤ n →
        ¬ IsMinorUniversal (piBoxProd (fun _ : Fin n ↦ (⊥ : SimpleGraph (Fin 1))))
            (C * (1 : ℝ) ^ n / Real.sqrt n) := by
  refine ⟨⟨⟨Preconnected.of_subsingleton⟩, by simp⟩, ?_⟩
  rintro ⟨C, hC⟩
  let m : ℕ := Nat.ceil (max C 0) + 1
  let n : ℕ := m ^ 2
  have hn : 1 ≤ n := one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
  refine hC n hn ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsqrt : Real.sqrt n = (m : ℝ) := by
    have hn_eq : (n : ℝ) = (m : ℝ) ^ 2 := by
      push_cast [n]
      rfl
    rw [hn_eq, Real.sqrt_sq (Nat.cast_nonneg m)]
  have hCm : C < (m : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil (max C 0)
    have h3 : (m : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by
      push_cast [m]
      rfl
    linarith
  have hlt : C * (1 : ℝ) ^ n / Real.sqrt n < 1 := by
    rw [one_pow, mul_one, hsqrt, div_lt_one hm_pos]
    exact hCm
  rw [isMinorUniversal_iff]
  intro r H hiso hedge
  have hzero : H.edgeSet.ncard = 0 := by
    by_contra hne
    have hge : (1 : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
    linarith
  have hr0 : r = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := hiso ⟨0, Nat.pos_of_ne_zero hne⟩
    have hpos : 0 < H.edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(⟨0, Nat.pos_of_ne_zero hne⟩, w), hw⟩
    omega
  subst hr0
  exact _root_.SimpleGraph.IsMinor.of_injective_of_adj (f := Fin.elim0)
    (fun u ↦ u.elim0) (fun {u} ↦ u.elim0)

end ErratumCounterexample

section NonVacuityWitnesses

/-- Concrete intended-domain witness for `SimpleGraph.hypercube_minor_universality`: on $Q_{20}$,
there exist positive constants $c, C$ witnessing simultaneous minor-universality at scale
$c \cdot 2^{20} / 20$ and non-universality at scale $C \cdot 2^{20} / \sqrt{20}$. -/
theorem hypercube_minor_universality_witness :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      IsMinorUniversal (hypercubeGraph 20) (c * ((2 : ℝ) ^ 20 / (20 : ℝ))) ∧
      ¬ IsMinorUniversal (hypercubeGraph 20) (C * (2 : ℝ) ^ 20 / Real.sqrt 20) := by
  obtain ⟨⟨c, hc, hlo⟩, ⟨C, hC, hhi⟩⟩ := hypercube_minor_universality
  exact ⟨c, C, hc, hC, hlo 20 (by decide), hhi 20 (by decide)⟩

/-- Concrete intended-domain witness for `SimpleGraph.product_graph_minor_universality`: with
$k = 3$, $n = 4$, $H_4 = K_4$, $H_3 = K_3$, and $G_i = K_3$ (each connected on $3$ vertices), the
product $K_4 \mathbin{\square} C_{22} \mathbin{\square} K_3 \mathbin{\square} \square_{i=1}^4 K_3$
is $\frac{81}{16}$-minor-universal (hence admits every isolated-vertex-free graph on at most $5$
edges as a minor), while $\square_{i=1}^4 K_3$ fails to be $C \cdot 3^4 / 2$-minor-universal for
some constant $C > 0$. -/
theorem product_graph_minor_universality_witness :
    IsMinorUniversal ((⊤ : SimpleGraph (Fin 4)) □
      (cycleGraph 22 □ ((⊤ : SimpleGraph (Fin 3)) □
        piBoxProd (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 3)))))) (81 / 16 : ℝ) ∧
    ∃ C : ℝ, 0 < C ∧
      ¬ IsMinorUniversal (piBoxProd (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 3))))
          (C * (3 : ℝ) ^ 4 / Real.sqrt 4) := by
  obtain ⟨hlo, hhi⟩ := product_graph_minor_universality.{0}
  refine ⟨?_, ?_⟩
  · have h := hlo 3 4 (by decide : 1 ≤ 4) (H₄ := (⊤ : SimpleGraph (Fin 4)))
      (Hₖ := (⊤ : SimpleGraph (Fin 3)))
      connected_top (Fintype.card_fin 4) connected_top (Fintype.card_fin 3)
      (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 3))) (fun _ ↦ connected_top)
      (fun _ ↦ by simp)
    have hval : (1 / 16 : ℝ) * ∏ _i : Fin 4, (Fintype.card (Fin 3) : ℝ) = (81 / 16 : ℝ) := by
      norm_num
    rw [hval] at h
    exact h
  · obtain ⟨C, hC, hC_spec⟩ := hhi 3 (by decide)
    exact ⟨C, hC, hC_spec 4 (by decide) (fun _ ↦ Fin 3) (fun _ ↦ ⊤) (fun _ ↦ by simp)⟩

end NonVacuityWitnesses

end SimpleGraph

end Papers.arxiv_2501_13730
