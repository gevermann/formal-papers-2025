module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Mathlib.Algebra.Order.Field.Rat

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Preliminaries and General Upper Bound for $d$-Distance $p$-Packing Domination

Formalization of Section 2 ("Preliminaries and a general bound") of Bujtás, Iršič Chenoweth,
Klavžar, and Zhang, *"On $d$-distance $p$-packing domination number in strong products"*
(`arXiv:2510.02749`).

## Main declarations

- `Papers.arxiv_2510_02749.proposition_2_1`: monotonicity of $\gamma_d^p(G)$ in $(d, p)$
  ($d' \le d$ and $p \le p'$ implies $\gamma_d^p(G) \le \gamma_{d'}^{p'}(G)$).
- `Papers.arxiv_2510_02749.observation_2_2_i`,
  `Papers.arxiv_2510_02749.observation_2_2_ii`,
  `Papers.arxiv_2510_02749.observation_2_2_iii`,
  `Papers.arxiv_2510_02749.observation_2_2_path_eq_one`,
  `Papers.arxiv_2510_02749.observation_2_2_path_eq_top`: radius and finiteness thresholds for
  $\gamma_d^p(G)$ and immediate path-graph consequences.
- `Papers.arxiv_2510_02749.proposition_2_3`: exact value $\gamma_d^p(P_n) =
  \lceil n / (2d + 1) \rceil$ for $p \le 2d$.
- `Papers.arxiv_2510_02749.theorem_2_4`, `Papers.arxiv_2510_02749.theorem_2_4_nat`: exact
  piecewise evaluation of $\gamma_d^p(C_n)$ for $n \ge 3$, $p \le 2d$, and $n \ge 2d + 2$.
- `Papers.arxiv_2510_02749.theorem_2_5`: submultiplicativity of $\gamma_d^p$ on strong
  products, $\gamma_d^p(G \boxtimes H) \le \gamma_d^p(G)\gamma_d^p(H)$.

## Source correspondence

- `\label{prop:lower-bound-k-domination}` (Proposition 2.1): `proposition_2_1`.
- `\label{obs:infinity}` (Observation 2.2(i)–(iii)): `observation_2_2_i`, `observation_2_2_ii`,
  `observation_2_2_iii`.
- `\label{prop:path}` (Proposition 2.3): `proposition_2_3`.
- `\label{thm:cycles}` (Theorem 2.4): `theorem_2_4`, `theorem_2_4_nat`.
- `\label{thm:upper-for-strong}` (Theorem 2.5): `theorem_2_5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02749

open SimpleGraph

/-- Parameter monotonicity for the $d$-distance $p$-packing domination number: if $d' \le d$ and
$p \le p'$, then $\gamma_d^p(G) \le \gamma_{d'}^{p'}(G)$. -/
theorem proposition_2_1 {V : Type*} (G : SimpleGraph V) {d' d p p' : ℕ}
    (hd : d' ≤ d) (hp : p ≤ p') :
    G.packingDomNum d p ≤ G.packingDomNum d' p' :=
  G.packingDomNum_anti_mono hd hp

/-- If $\mathrm{rad}(G) \le d$, then $\gamma_d^p(G) = 1$ for every $p \ge 0$. -/
theorem observation_2_2_i {V : Type*} (G : SimpleGraph V) {d : ℕ} (p : ℕ)
    (hr : G.radius ≤ d) :
    G.packingDomNum d p = 1 :=
  G.packingDomNum_eq_one_of_radius_le p hr

/-- If $G$ is connected with $\mathrm{rad}(G) > d$ and $p \ge 2d + 1$, then
$\gamma_d^p(G) = \infty$. -/
theorem observation_2_2_ii {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {d p : ℕ}
    (hr : (d : ℕ∞) < G.radius) (hp : 2 * d + 1 ≤ p) :
    G.packingDomNum d p = ⊤ :=
  packingDomNum_eq_top_of_radius_gt hG hr hp

/-- On any finite graph $G$, if $p \le d$, then $\gamma_d^p(G) < \infty$. -/
theorem observation_2_2_iii {V : Type*} [Finite V] (G : SimpleGraph V) {d p : ℕ}
    (hp : p ≤ d) :
    G.packingDomNum d p < ⊤ :=
  G.packingDomNum_lt_top_of_le hp

/-- On any path graph $P_n$ with $1 \le n \le 2d + 1$, $\gamma_d^p(P_n) = 1$ for every
$p \ge 0$. -/
theorem observation_2_2_path_eq_one {n d p : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2 * d + 1) :
    (pathGraph n).packingDomNum d p = 1 :=
  observation_2_2_i (pathGraph n) p (by
    rw [radius_pathGraph hn1, Nat.cast_le]
    omega)

/-- On any path graph $P_n$ with $p \ge 2d + 1$ and $n \ge 2d + 2$,
$\gamma_d^p(P_n) = \infty$. -/
theorem observation_2_2_path_eq_top {n d p : ℕ} (hn : 2 * d + 2 ≤ n) (hp : 2 * d + 1 ≤ p) :
    (pathGraph n).packingDomNum d p = ⊤ :=
  observation_2_2_ii (connected_pathGraph.mpr (by omega)) (by
    rw [radius_pathGraph (by omega), Nat.cast_lt]
    omega) hp

/-- Exact evaluation of $\gamma_d^p(P_n)$ for $p \le 2d$:
$\gamma_d^p(P_n) = \lceil n / (2d + 1) \rceil$. -/
theorem proposition_2_3 (n d p : ℕ) (hp : p ≤ 2 * d) :
    (pathGraph n).packingDomNum d p = (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) :=
  packingDomNum_pathGraph n d p hp

/-- Cleared-denominator natural-number form of the exact evaluation of $\gamma_d^p(C_n)$ for
$n \ge 3$, $p \le 2d$, and $n \ge 2d + 2$. -/
theorem theorem_2_4_nat (n d p : ℕ) (hn : 3 ≤ n) (hp : p ≤ 2 * d) (hn2 : 2 * d + 2 ≤ n) :
    (cycleGraph n).packingDomNum d p =
      if ((n + 2 * d) / (2 * d + 1)) * (p + 1) ≤ n then
        (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞)
      else ⊤ :=
  packingDomNum_cycleGraph n d p hn hp hn2

/-- Exact piecewise formula for $\gamma_d^p(C_n)$ when $n \ge 3$, $p \le 2d$, and $n \ge 2d + 2$:
equals $\lceil n / (2d + 1) \rceil$ if $\lceil n / (2d + 1) \rceil \le n / (p + 1)$, and
$\infty$ otherwise. -/
theorem theorem_2_4 (n d p : ℕ) (hn : 3 ≤ n) (hp : p ≤ 2 * d) (hn2 : 2 * d + 2 ≤ n) :
    (cycleGraph n).packingDomNum d p =
      if (((n + 2 * d) / (2 * d + 1) : ℕ) : ℚ) ≤ (n : ℚ) / (p + 1) then
        (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞)
      else ⊤ := by
  rw [theorem_2_4_nat n d p hn hp hn2]
  have hiff :
      (((n + 2 * d) / (2 * d + 1) : ℕ) : ℚ) ≤ (n : ℚ) / (p + 1) ↔
        ((n + 2 * d) / (2 * d + 1)) * (p + 1) ≤ n := by
    have hp1 : (0 : ℚ) < (p : ℚ) + 1 := by positivity
    rw [le_div_iff₀ hp1]
    exact_mod_cast Iff.rfl
  simp only [hiff]

/-- General strong-product upper bound:
$\gamma_d^p(G \boxtimes H) \le \gamma_d^p(G)\gamma_d^p(H)$. -/
theorem theorem_2_5 {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (d p : ℕ) :
    (G ⊠ H).packingDomNum d p ≤ G.packingDomNum d p * H.packingDomNum d p :=
  packingDomNum_strongProd_le G H d p

end Papers.arxiv_2510_02749

end
