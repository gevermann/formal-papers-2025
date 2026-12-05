module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Apolonskaya, Oleg R. Musin, "Minimal
   simplicial spherical mappings with a given degree", arXiv:2511.10870,
   https://arxiv.org/abs/2511.10870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10870.CircleConstructions
public import Papers.arxiv_2511_10870.DimensionMoves
public import Papers.arxiv_2511_10870.SimplicialDegree
public import Papers.arxiv_2511_10870.SurfaceConstructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Exact Formulas and Minimal Vertex Bounds

This module bridges the combinatorial chain-degree constructions on `Fin m` with the topological
minimal vertex function `lambda (n : ℕ) (d : ℤ)` and proves the exact low-dimensional formulas,
dimension-changing recurrences, and main theorems under standard Lean axioms for Ksenia
Apolonskaya and Oleg R. Musin, *Minimal simplicial spherical mappings with a given degree*
(`arXiv:2511.10870`):

- Bridge lemmas transferring combinatorial chain degree on `Fin m` to `AdmitsDegreeColoring`,
  `AchievableVertexCounts`, and `lambda` (`admitsDegreeColoring_of_chainDegree`,
  `lambda_le_of_chainDegree`, `exists_chainDegree_of_admitsDegreeColoring`).
- Low-dimensional exact formulas:
  $\lambda(1, d) = 3|d|$ for $d \neq 0$ (`lambda_one_dim`, `lambda_one_dim_pos`,
  `lambda_one_dim_nat`), Madahar–Sarkaria $\lambda(2, d) = 2|d| + 2$ for $|d| \ge 3$
  (`lambda_two_dim`, `lambda_two_dim_nat`), and $\lambda(3, 4) = 10$ (`lambda_three_four`).
- Unconditional nonemptiness (`achievableVertexCounts_nonempty`), Basak–Gupta–Trivedi upper bounds
  $\lambda(n, d) \le d + n + 3$ (`lambda_le_add_add_three`, `lambda_le_add_add_three_nat`,
  `lambda_le_natAbs_add_add_three`), and dimension-changing inequalities:
  - Lemma 1: $\lambda(n + 1, d) \le \lambda(n, d) + 1$ (`lambda_succ_le`),
  - Lemma 2: $\lambda(n, d) \le 2n + 3 \implies \lambda(n - 1, d) + 1 \le \lambda(n, d)$
    (`lambda_pred_add_one_le`, `achievableVertexCounts_pred_nonempty_of_lambda_le`),
  - Lemma 3: $\lambda(d - 1, d) + n - d + 1 \le \lambda(n, d)$ for $1 \le d$ and $d - 1 \le n$
    (`lambda_sub_one_add_le`, `lambda_sub_one_add_le_nat`).
- Main theorems and concrete values:
  - Theorem 1: $\lambda(n, d) \le \frac{n + 2}{n} d + (2n + 2)$ for $d \ge 0$
    (`lambda_le_linear_bound`, `lambda_le_linear_bound_nat`) and symmetric $|d|$ bound for all
    $d \in \mathbb{Z}$ (`lambda_le_linear_bound_abs`),
  - Theorem 2: $\lambda(n, d) = n + \lambda(d - 1, d) - d + 1$ for $1 \le d$ and $n \ge d - 1$
    (`lambda_eq_add_lambda_sub_one`, `lambda_eq_add_lambda_sub_one_of_le`,
    `lambda_eq_add_lambda_sub_one_nat`),
  - Theorem 3: $\lambda(n, d) = n + d + 3$ for $n \ge d - 1$ and $d \in \{2, 3, 4\}$
    (`lambda_eq_add_add_three`, `lambda_eq_add_add_three_nat`, `lambda_deg_two`,
    `lambda_deg_three`, `lambda_deg_four`),
  - Negative-degree sharpness counterexamples in dimension $n = 3$
    (`not_lambda_le_linear_bound_neg`, `not_lambda_le_add_add_three_neg`) and concrete values
    (`lambda_one_two`, `lambda_two_three`, `lambda_four_four`).

## Main declarations

- `Papers.arxiv_2511_10870.admitsDegreeColoring_of_chainDegree`,
  `Papers.arxiv_2511_10870.lambda_le_of_chainDegree`,
  `Papers.arxiv_2511_10870.exists_chainDegree_of_admitsDegreeColoring`,
  `Papers.arxiv_2511_10870.achievableVertexCounts_nonempty`.
- `Papers.arxiv_2511_10870.lambda_one_dim`,
  `Papers.arxiv_2511_10870.lambda_one_dim_pos`,
  `Papers.arxiv_2511_10870.lambda_one_dim_nat`,
  `Papers.arxiv_2511_10870.lambda_two_dim`,
  `Papers.arxiv_2511_10870.lambda_two_dim_nat`,
  `Papers.arxiv_2511_10870.lambda_le_add_add_three`,
  `Papers.arxiv_2511_10870.lambda_le_add_add_three_nat`,
  `Papers.arxiv_2511_10870.lambda_le_natAbs_add_add_three`.
- `Papers.arxiv_2511_10870.lambda_succ_le`,
  `Papers.arxiv_2511_10870.lambda_pred_add_one_le`,
  `Papers.arxiv_2511_10870.lambda_sub_one_add_le`,
  `Papers.arxiv_2511_10870.lambda_three_four`.
- `Papers.arxiv_2511_10870.lambda_le_linear_bound`,
  `Papers.arxiv_2511_10870.lambda_le_linear_bound_abs`,
  `Papers.arxiv_2511_10870.not_lambda_le_linear_bound_neg`,
  `Papers.arxiv_2511_10870.lambda_eq_add_lambda_sub_one`,
  `Papers.arxiv_2511_10870.lambda_eq_add_lambda_sub_one_of_le`,
  `Papers.arxiv_2511_10870.lambda_eq_add_add_three`,
  `Papers.arxiv_2511_10870.lambda_deg_two`,
  `Papers.arxiv_2511_10870.lambda_deg_three`,
  `Papers.arxiv_2511_10870.lambda_deg_four`.

## Source correspondence

- Section 1 (`Lambda_nd4.tex`, lines 114–122): `lambda_one_dim`, `lambda_one_dim_pos`,
  `lambda_two_dim`, `lambda_le_add_add_three`, `lambda_le_add_add_three_nat`.
- Section 1, Theorems 1–3 (`Lambda_nd4.tex`, lines 127–151): `lambda_le_linear_bound`,
  `lambda_le_linear_bound_abs`, `lambda_eq_add_lambda_sub_one_of_le`,
  `lambda_eq_add_lambda_sub_one`, `lambda_eq_add_add_three`.
- Section 2.1, Lemmas 1–4 (`Lambda_nd4.tex`, lines 171–221): `lambda_succ_le`,
  `lambda_pred_add_one_le`, `lambda_sub_one_add_le`, `lambda_three_four`.
- Sections 2.2–2.4 (`Lambda_nd4.tex`, lines 227–323): proofs of `lambda_le_linear_bound`,
  `lambda_eq_add_lambda_sub_one`, `lambda_eq_add_add_three`, `lambda_deg_two`, `lambda_deg_three`,
  `lambda_deg_four`, `lambda_one_two`, `lambda_two_three`, `lambda_four_four`.

See `README.md#formalization-notes` for the sign-convention clarification when $d < 0$ in
Theorem 1 (`not_lambda_le_linear_bound_neg`) and the introductory bound on line 120
(`not_lambda_le_add_add_three_neg`).
-/

public section

namespace Papers.arxiv_2511_10870

open TauCeti

/-! ### 1. Bridge between combinatorial chain degree and `lambda` -/

private theorem isSphereTriangulation_of_fin {m n : ℕ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) :
    IsSphereTriangulation n K := by
  rw [isSphereTriangulation_iff]
  convert hK

private theorem isCombinatorialSphere_of_isSphereTriangulation_fin {m n : ℕ}
    {K : AbstractSimplicialComplex (Fin m)} (hK : IsSphereTriangulation n K) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n := by
  rw [isSphereTriangulation_iff] at hK
  convert hK

private theorem stellarColoringMap_eq_coloringSimplicialMap {m n : ℕ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    (hK' : IsSphereTriangulation n K) (L : Fin m → Fin (n + 2)) :
    stellarColoringMap hK L = coloringSimplicialMap hK' L :=
  DFunLike.ext _ _ fun v ↦ by rw [stellarColoringMap_apply, coloringSimplicialMap_apply]

/-- Any combinatorial $n$-sphere (`1 ≤ n`) on `Fin m` admitting a fundamental $n$-chain `c` and a
vertex coloring `L` pushing `c` forward to `d • standardSuccSimplexBoundaryFundamentalChain n`
satisfies `AdmitsDegreeColoring n d K`. -/
theorem admitsDegreeColoring_of_chainDegree {m n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c)
    (L : Fin m → Fin (n + 2))
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) :
    AdmitsDegreeColoring n d K := by
  have hK' : IsSphereTriangulation n K := isSphereTriangulation_of_fin hK
  rw [stellarColoringMap_eq_coloringSimplicialMap hK hK' L] at hdeg
  obtain ⟨e, L', hL'deg⟩ :=
    (exists_inducedSphereMap_sphereDegree_eq_iff hn hK' d).mpr ⟨c, L, hc, hdeg⟩
  exact admitsDegreeColoring_iff.mpr ⟨hK', e, L', hL'deg⟩

/-- Any combinatorial $n$-sphere (`1 ≤ n`) on `Fin m` realizing chain degree `d` witnesses
`m ∈ AchievableVertexCounts n d` and `lambda n d ≤ m`. -/
theorem lambda_le_of_chainDegree {m n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c)
    (L : Fin m → Fin (n + 2))
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) :
    m ∈ AchievableVertexCounts n d ∧ lambda n d ≤ m := by
  have hadm := admitsDegreeColoring_of_chainDegree hn hK hc L hdeg
  exact ⟨mem_achievableVertexCounts_iff_fin.mpr ⟨K, hadm⟩,
    by simpa [Nat.card_fin] using lambda_le_of_admitsDegreeColoring hadm⟩

/-- Every degree-`d` colored combinatorial $n$-sphere (`1 ≤ n`) on `Fin m` admits a fundamental
$n$-chain `c` and coloring `L` pushing `c` forward to
`d • standardSuccSimplexBoundaryFundamentalChain n`. -/
theorem exists_chainDegree_of_admitsDegreeColoring {m n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)} (hadm : AdmitsDegreeColoring n d K) :
    ∃ (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c : OrderedSimplicialChain K ℤ n) (L : Fin m → Fin (n + 2)),
      K.IsFundamentalChain n c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
        d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  obtain ⟨hK', c, L, hc, hdeg⟩ := (admitsDegreeColoring_iff_exists_isFundamentalChain hn).mp hadm
  have hK := isCombinatorialSphere_of_isSphereTriangulation_fin hK'
  exact ⟨hK, c, L, hc, by
    rw [stellarColoringMap_eq_coloringSimplicialMap hK hK' L]; exact hdeg⟩

private theorem exists_fin_chainDegree_of_mem {n k : ℕ} (hn : 1 ≤ n) {d : ℤ}
    (hk : k ∈ AchievableVertexCounts n d) :
    ∃ (K : AbstractSimplicialComplex (Fin k))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c : OrderedSimplicialChain K ℤ n) (L : Fin k → Fin (n + 2)),
      K.IsFundamentalChain n c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
        d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  obtain ⟨K, hAdm⟩ := mem_achievableVertexCounts_iff_fin.mp hk
  obtain ⟨hK, c, L, hc, hdeg⟩ := exists_chainDegree_of_admitsDegreeColoring hn hAdm
  exact ⟨K, hK, c, L, hc, hdeg⟩

/-! ### 2. Low-dimensional exact formulas (`n = 1` and `n = 2`) -/

/-- For every nonzero integer `d ≠ 0`, the minimal vertex number of a degree-`d` colored
triangulation of $S^1$ is $\lambda(1, d) = 3 |d|$. -/
theorem lambda_one_dim {d : ℤ} (hd : d ≠ 0) : lambda 1 d = 3 * d.natAbs := by
  obtain ⟨K, hK, c, L, hc, hdeg⟩ := exists_combinatorialSphere_one_dim_int_chainDegree hd
  obtain ⟨hmem, hle⟩ := lambda_le_of_chainDegree (by omega : 1 ≤ 1) hK hc L hdeg
  refine le_antisymm hle ?_
  rw [le_lambda_iff ⟨_, hmem⟩]
  intro k hk
  obtain ⟨Kk, hKk, ck, Lk, hck, hdegk⟩ := exists_fin_chainDegree_of_mem (by omega : 1 ≤ 1) hk
  exact three_mul_natAbs_le_of_one_dim_chainDegree hKk hck hdegk

/-- For every positive integer `0 < d`, $\lambda(1, d) = 3 d$. -/
theorem lambda_one_dim_pos {d : ℤ} (hd : 0 < d) : (lambda 1 d : ℤ) = 3 * d := by
  rw [lambda_one_dim (by omega)]
  push_cast
  rw [abs_of_pos hd]

/-- For every natural number `1 ≤ d`, $\lambda(1, d) = 3 d$. -/
theorem lambda_one_dim_nat {d : ℕ} (hd : 1 ≤ d) : lambda 1 (d : ℤ) = 3 * d := by
  rw [lambda_one_dim (Int.ofNat_ne_zero.mpr (by omega)), Int.natAbs_natCast]

/-- **Madahar–Sarkaria $2$-sphere formula**: for every integer `d` with `3 ≤ d.natAbs`, the minimal
vertex number of a degree-`d` colored triangulation of $S^2$ is $\lambda(2, d) = 2 |d| + 2$. -/
theorem lambda_two_dim {d : ℤ} (hd : 3 ≤ d.natAbs) : lambda 2 d = 2 * d.natAbs + 2 := by
  obtain ⟨K, hK, c, L, hc, hdeg⟩ := exists_combinatorialSphere_two_dim_int_chainDegree hd
  obtain ⟨hmem, hle⟩ := lambda_le_of_chainDegree (by omega : 1 ≤ 2) hK hc L hdeg
  refine le_antisymm hle ?_
  rw [le_lambda_iff ⟨_, hmem⟩]
  intro k hk
  obtain ⟨Kk, hKk, ck, Lk, hck, hdegk⟩ := exists_fin_chainDegree_of_mem (by omega : 1 ≤ 2) hk
  exact two_mul_natAbs_add_two_le_of_two_dim_chainDegree hKk hck hdegk

/-- Natural-number specialization of `lambda_two_dim`: for `3 ≤ d`, $\lambda(2, d) = 2 d + 2$. -/
theorem lambda_two_dim_nat {d : ℕ} (hd : 3 ≤ d) : lambda 2 (d : ℤ) = 2 * d + 2 := by
  rw [lambda_two_dim (by simpa using hd), Int.natAbs_natCast]

/-! ### 3. Achievability, linear upper bounds, and one-point suspension -/

/-- For `1 ≤ n` and `l ≤ n + 1`, `AchievableVertexCounts n l` is nonempty and
$\lambda(n, l) \le l + n + 3$. -/
theorem lambda_le_add_add_three_of_le_succ {n l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n + 1) :
    (AchievableVertexCounts n (l : ℤ)).Nonempty ∧ lambda n (l : ℤ) ≤ l + n + 3 := by
  obtain ⟨K, hK, c, L, hc, hdeg, -⟩ := exists_combinatorialSphere_step_one hn hl
  obtain ⟨hmem, hle⟩ := lambda_le_of_chainDegree hn hK hc L hdeg
  exact ⟨⟨_, hmem⟩, by omega⟩

/-- **Basak–Gupta–Trivedi upper bound (`ℕ` form)**: for `1 ≤ n` and `d ≤ n`,
$\lambda(n, d) \le d + n + 3$. -/
theorem lambda_le_add_add_three_nat {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    lambda n (d : ℤ) ≤ d + n + 3 :=
  (lambda_le_add_add_three_of_le_succ hn (by omega)).2

/-- **Basak–Gupta–Trivedi upper bound (`ℤ` form)**: for `1 ≤ n` and every integer `d` satisfying
`0 ≤ d` and `d ≤ n`, $\lambda(n, d) \le d + n + 3$. -/
theorem lambda_le_add_add_three {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd₀ : 0 ≤ d) (hd : d ≤ n) :
    (lambda n d : ℤ) ≤ d + n + 3 := by
  lift d to ℕ using hd₀
  exact_mod_cast lambda_le_add_add_three_nat hn (by exact_mod_cast hd)

/-- Symmetric absolute-degree upper bound: for `1 ≤ n` and every integer `d` with `d.natAbs ≤ n`,
$\lambda(n, d) \le |d| + n + 3$. -/
theorem lambda_le_natAbs_add_add_three {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd : d.natAbs ≤ n) :
    lambda n d ≤ d.natAbs + n + 3 := by
  have hlam : lambda n d = lambda n (d.natAbs : ℤ) := by
    rcases Int.natAbs_eq d with heq | heq
    · conv_lhs => rw [heq]
    · conv_lhs => rw [heq]
      exact lambda_neg n _
  rw [hlam]
  exact lambda_le_add_add_three_nat hn hd

private theorem exists_linear_bound_construction {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∃ (M : ℕ), M ≤ n + 3 + d % n + d / n * (n + 2) ∧
      ∃ (K : AbstractSimplicialComplex (Fin M))
        (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
        (c : OrderedSimplicialChain K ℤ n) (L : Fin M → Fin (n + 2)),
        K.IsFundamentalChain n c ∧
        OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
          (d : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  have hlt : d % n < n := Nat.mod_lt d (by omega)
  have hle : d % n ≤ n + 1 := by omega
  by_cases hmod : d % n = 0
  · by_cases hdiv : d / n = 0
    · have hd0 : d = 0 := by have := Nat.div_add_mod d n; rw [hdiv, hmod] at this; omega
      subst hd0
      obtain ⟨K, hK, c, L, hc, hdeg, -⟩ :=
        exists_combinatorialSphere_step_one hn (by omega : 0 ≤ n + 1)
      exact ⟨n + 3 + 0, by simp, K, hK, c, L, hc, hdeg⟩
    · have hk1 : 1 ≤ d / n := Nat.one_le_iff_ne_zero.mpr hdiv
      obtain ⟨k, hk⟩ : ∃ k, d / n = k + 1 := Nat.exists_eq_add_of_le' hk1
      obtain ⟨K₀, hK₀, c₀, L₀, hc₀, hdeg₀, hu₀⟩ :=
        exists_combinatorialSphere_step_one hn (le_refl n |>.trans (by omega : n ≤ n + 1))
      obtain ⟨u₀, hu₀_pos⟩ := hu₀ hn
      obtain ⟨K', hK', c', L', -, hc', hdeg', -⟩ :=
        exists_combinatorialSphere_step_two_iter hn (n : ℤ) hK₀ hc₀ hdeg₀ hu₀_pos k
      have hM : (n + 3 + n) + k * (n + 2) ≤ n + 3 + d % n + d / n * (n + 2) := by
        rw [hmod, hk]; nlinarith
      have hD : (n : ℤ) + (k : ℤ) * (n : ℤ) = (d : ℤ) := by
        have hdm := Nat.div_add_mod d n
        rw [hmod, hk] at hdm
        have hnat : n + k * n = d := by nlinarith
        exact_mod_cast hnat
      exact ⟨(n + 3 + n) + k * (n + 2), hM, K', hK', c', L', hc', hD ▸ hdeg'⟩
  · have hm1 : 1 ≤ d % n := Nat.one_le_iff_ne_zero.mpr hmod
    obtain ⟨K₀, hK₀, c₀, L₀, hc₀, hdeg₀, hu₀⟩ := exists_combinatorialSphere_step_one hn hle
    obtain ⟨u₀, hu₀_pos⟩ := hu₀ hm1
    obtain ⟨K', hK', c', L', -, hc', hdeg', -⟩ :=
      exists_combinatorialSphere_step_two_iter hn ((d % n : ℕ) : ℤ) hK₀ hc₀ hdeg₀ hu₀_pos (d / n)
    have hD : ((d % n : ℕ) : ℤ) + ((d / n : ℕ) : ℤ) * (n : ℤ) = (d : ℤ) := by
      have hdm := Nat.div_add_mod d n
      have hnat : d % n + d / n * n = d := by linarith
      exact_mod_cast hnat
    exact ⟨(n + 3 + d % n) + d / n * (n + 2), by omega, K', hK', c', L', hc', hD ▸ hdeg'⟩

/-- For every positive sphere dimension `1 ≤ n` and every integer `d : ℤ`, there exists a
triangulation of $S^n$ admitting a coloring of degree `d`, so `AchievableVertexCounts n d` is
nonempty. -/
theorem achievableVertexCounts_nonempty {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    (AchievableVertexCounts n d).Nonempty := by
  suffices hnat : ∀ k : ℕ, (AchievableVertexCounts n (k : ℤ)).Nonempty by
    rcases Int.natAbs_eq d with hd | hd
    · exact hd ▸ hnat d.natAbs
    · have : d = -((d.natAbs : ℕ) : ℤ) := by omega
      rw [this, achievableVertexCounts_neg]; exact hnat d.natAbs
  intro k
  obtain ⟨_, _, K, hK, c, L, hc, hdeg⟩ := exists_linear_bound_construction hn k
  exact ⟨_, (lambda_le_of_chainDegree hn hK hc L hdeg).1⟩

/-- **One-point suspension inequality**: for every `1 ≤ n` and every integer `d : ℤ`,
$\lambda(n + 1, d) \le \lambda(n, d) + 1$. -/
theorem lambda_succ_le {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    lambda (n + 1) d ≤ lambda n d + 1 := by
  have hne := achievableVertexCounts_nonempty hn d
  obtain ⟨K, hK, c, L, hc, hdeg⟩ :=
    exists_fin_chainDegree_of_mem hn (achievableVertexCounts_mem_lambda hne)
  obtain ⟨K', hK', c', L', hc', hdeg'⟩ :=
    exists_combinatorialSphere_succ_dim_chainDegree hn K hK c L hc hdeg
  exact (lambda_le_of_chainDegree (by omega : 1 ≤ n + 1) hK' hc' L' hdeg').2

/-- **Linear upper bound (`ℕ` form)**: for every `1 ≤ n` and every `d : ℕ`,
$\lambda(n, d) \le \frac{n + 2}{n} d + (2n + 2)$. -/
theorem lambda_le_linear_bound_nat {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (lambda n (d : ℤ) : ℝ) ≤ ((n + 2 : ℝ) / (n : ℝ)) * (d : ℝ) + (2 * n + 2 : ℝ) := by
  obtain ⟨M, hM, K, hK, c, L, hc, hdeg⟩ := exists_linear_bound_construction hn d
  have hle : lambda n (d : ℤ) ≤ M := (lambda_le_of_chainDegree hn hK hc L hdeg).2
  have hnat_bound : lambda n (d : ℤ) ≤ (d / n) * (n + 2) + (2 * n + 2) := by
    have hlt : d % n < n := Nat.mod_lt d (by omega); omega
  have hreal_bound : (lambda n (d : ℤ) : ℝ) ≤
      ((d / n : ℕ) : ℝ) * (n + 2 : ℝ) + (2 * n + 2 : ℝ) := by
    exact_mod_cast hnat_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : ((d / n : ℕ) : ℝ) * (n : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d n
  have hdiv' : ((d / n : ℕ) : ℝ) ≤ (d : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hdiv
  have hmul := mul_le_mul_of_nonneg_right hdiv' (by positivity : (0 : ℝ) ≤ n + 2)
  have hring : (d : ℝ) / (n : ℝ) * (n + 2 : ℝ) = ((n + 2 : ℝ) / (n : ℝ)) * (d : ℝ) := by ring
  linarith

/-- **Linear upper bound (`ℤ` form)**: for every `1 ≤ n` and every nonnegative integer `0 ≤ d`,
$\lambda(n, d) \le \frac{n + 2}{n} d + (2n + 2)$. -/
theorem lambda_le_linear_bound {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd : 0 ≤ d) :
    (lambda n d : ℝ) ≤ ((n + 2 : ℝ) / (n : ℝ)) * (d : ℝ) + (2 * n + 2 : ℝ) := by
  lift d to ℕ using hd
  simpa using lambda_le_linear_bound_nat hn d

/-- **Symmetric linear upper bound**: for every `1 ≤ n` and every integer `d : ℤ`,
$\lambda(n, d) \le \frac{n + 2}{n} |d| + (2n + 2)$. -/
theorem lambda_le_linear_bound_abs {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    (lambda n d : ℝ) ≤ ((n + 2 : ℝ) / (n : ℝ)) * |(d : ℝ)| + (2 * n + 2 : ℝ) := by
  have habs : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by
    rcases Int.natAbs_eq d with hd | hd
    · conv_rhs => rw [hd]
      simp
    · conv_rhs => rw [hd]
      simp
  have hlam : lambda n d = lambda n (d.natAbs : ℤ) := by
    rcases Int.natAbs_eq d with hd | hd
    · conv_lhs => rw [hd]
    · conv_lhs => rw [hd]
      exact lambda_neg n _
  rw [hlam, ← habs]
  exact lambda_le_linear_bound_nat hn d.natAbs

/-! ### 4. Dimension reduction, exact formulas for degrees `2, 3, 4`, and sharpness -/

private theorem lambda_succ_ge_of_le_two_mul_add_three {p : ℕ} (hp : 1 ≤ p) {d : ℤ}
    (hle : lambda (p + 1) d ≤ 2 * (p + 1) + 3) :
    lambda p d + 1 ≤ lambda (p + 1) d := by
  have hne : (AchievableVertexCounts (p + 1) d).Nonempty :=
    achievableVertexCounts_nonempty (by omega) d
  obtain ⟨K, hK, c, L, hc, hdeg⟩ :=
    exists_fin_chainDegree_of_mem (by omega : 1 ≤ p + 1) (achievableVertexCounts_mem_lambda hne)
  let m := lambda (p + 1) d
  change K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (p + 1) at hK
  have hfib : ∃ i₀ : Fin (p + 3),
      (Finset.univ.filter fun v : Fin m ↦ L v = i₀).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ i : Fin (p + 3), 2 ≤ (Finset.univ.filter fun v : Fin m ↦ L v = i).card :=
      fun i ↦ hall i
    have hsum : (∑ i : Fin (p + 3),
        (Finset.univ.filter fun v : Fin m ↦ L v = i).card) = m := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦
        hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2))]
      have huniv : (Finset.univ.biUnion fun i : Fin (p + 3) ↦
          Finset.univ.filter fun v : Fin m ↦ L v = i) = Finset.univ := by
        ext v; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hsum2 : 2 * (p + 3) ≤ ∑ i : Fin (p + 3),
        (Finset.univ.filter fun v : Fin m ↦ L v = i).card := by
      calc 2 * (p + 3) = ∑ _i : Fin (p + 3), 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hge2 i
    omega
  obtain ⟨i₀, hi₀⟩ := hfib
  have hcard1 : (Finset.univ.filter fun v : Fin m ↦ L v = i₀).card = 1 ∨
      (Finset.univ.filter fun v : Fin m ↦ L v = i₀).card = 0 := by omega
  rcases hcard1 with hc1 | hc0
  · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
    have huniq : ∀ v : Fin m, L v = i₀ ↔ v = x := fun v ↦ by
      have hv_mem :
          v ∈ Finset.univ.filter (fun w : Fin m ↦ L w = i₀) ↔ v ∈ ({x} : Finset _) :=
        hx_eq ▸ Iff.rfl
      simpa using hv_mem
    obtain ⟨m', hm', K', hK', c', L', hc', hdeg'⟩ :=
      exists_combinatorialSphere_pred_dim_of_unique_preimage hp K hK c L hc hdeg huniq
    have hle' := (lambda_le_of_chainDegree hp hK' hc' L' hdeg').2
    omega
  · have hno : ∀ v : Fin m, L v ≠ i₀ := fun v hv ↦ by
      have hmem : v ∈ Finset.univ.filter (fun w : Fin m ↦ L w = i₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [Finset.card_eq_zero.mp hc0] at hmem; simp at hmem
    have hd0 : d = 0 := by
      by_contra hdnz
      obtain ⟨v, hv⟩ := surjective_of_chainDegree_ne_zero hdnz hK hc hdeg i₀
      exact hno v hv
    subst hd0
    have hlam_p : lambda p 0 = p + 2 := lambda_zero p
    have hlam_p1 : lambda (p + 1) 0 = p + 3 := lambda_zero (p + 1)
    omega

/-- Whenever `1 ≤ n` and `lambda n d ≤ 2 * n + 3`, `AchievableVertexCounts (n - 1) d` is nonempty
(including at `n = 1`, where `lambda 1 d ≤ 5` forces `d ∈ {-1, 0, 1}`). -/
theorem achievableVertexCounts_pred_nonempty_of_lambda_le {n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    (hle : lambda n d ≤ 2 * n + 3) :
    (AchievableVertexCounts (n - 1) d).Nonempty := by
  by_cases hn2 : 2 ≤ n
  · exact achievableVertexCounts_nonempty (by omega) d
  · have hn1 : n = 1 := by omega
    subst hn1
    have hnonempty_of_lambda_pos : ∀ a : ℤ, lambda 0 a ≠ 0 →
        (AchievableVertexCounts 0 a).Nonempty := fun a ha ↦ by
      refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ha ?_
      rw [lambda_def, hemp, Nat.sInf_empty]
    by_cases hd0 : d = 0
    · subst hd0; exact hnonempty_of_lambda_pos 0 (by simp)
    · have h1 := lambda_one_dim hd0
      have hle1 : d.natAbs ≤ 1 := by omega
      have hda : d = 1 ∨ d = -1 := by omega
      rcases hda with rfl | rfl
      · exact hnonempty_of_lambda_pos 1 (by simp)
      · exact hnonempty_of_lambda_pos (-1) (by simp)

/-- **Unique-preimage vertex lower bound**: for every `1 ≤ n` and every integer `d : ℤ`, if
$\lambda(n, d) \le 2n + 3$, then $\lambda(n - 1, d) + 1 \le \lambda(n, d)$. -/
theorem lambda_pred_add_one_le {n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    (hle : lambda n d ≤ 2 * n + 3) :
    lambda (n - 1) d + 1 ≤ lambda n d := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    simpa using lambda_succ_ge_of_le_two_mul_add_three (by omega : 1 ≤ p) hle
  · have hn1 : n = 1 := by omega
    subst hn1
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have h1 := lambda_one_dim hd0
      have hda : d = 1 ∨ d = -1 := by omega
      rcases hda with rfl | rfl <;> simp

/-- **Inductive dimension lower bound (`ℕ` form)**: for `1 ≤ d` and `d - 1 ≤ n`,
`lambda (d - 1) d + (n + 1 - d) ≤ lambda n d`. -/
theorem lambda_sub_one_add_le_nat {n d : ℕ} (hd : 1 ≤ d) (hn : d - 1 ≤ n) :
    lambda (d - 1) (d : ℤ) + (n + 1 - d) ≤ lambda n (d : ℤ) := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [show (1 - 1 : ℕ) = 0 by rfl, Nat.cast_one, lambda_one, lambda_one]
    omega
  · have hd2 : 2 ≤ d := by omega
    have hgen : ∀ k : ℕ, lambda (d - 1) (d : ℤ) + k ≤ lambda ((d - 1) + k) (d : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_d : d ≤ (d - 1) + k + 1 := by omega
        have hbasak : lambda ((d - 1) + k + 1) (d : ℤ) ≤ d + ((d - 1) + k + 1) + 3 :=
          lambda_le_add_add_three_nat (by omega : 1 ≤ (d - 1) + k + 1) hk_d
        have h2n3 : lambda ((d - 1) + k + 1) (d : ℤ) ≤ 2 * ((d - 1) + k + 1) + 3 := by omega
        have hlem2 := lambda_pred_add_one_le (n := (d - 1) + k + 1) (by omega) h2n3
        simp only [Nat.add_sub_cancel] at hlem2
        rw [show (d - 1) + (k + 1) = (d - 1) + k + 1 by omega]
        omega
    have hsub : n = (d - 1) + (n - (d - 1)) := by omega
    have h1 := hgen (n - (d - 1))
    have h2 : n + 1 - d = n - (d - 1) := by omega
    rw [← hsub] at h1; rwa [h2]

/-- **Inductive dimension lower bound (`ℤ` form)**: for `1 ≤ d` and `d - 1 ≤ n`,
$\lambda(d - 1, d) + n - d + 1 \le \lambda(n, d)$. -/
theorem lambda_sub_one_add_le {n d : ℕ} (hd : 1 ≤ d) (hn : d - 1 ≤ n) :
    (lambda (d - 1) (d : ℤ) : ℤ) + (n : ℤ) - (d : ℤ) + 1 ≤ (lambda n (d : ℤ) : ℤ) := by
  have h := lambda_sub_one_add_le_nat hd hn
  omega

/-- **Exact dimension reduction (`ℕ` form)**: for `1 ≤ d` and `d - 1 ≤ n`,
`lambda n d = n + lambda (d - 1) d - d + 1`. -/
theorem lambda_eq_add_lambda_sub_one_nat {n d : ℕ} (hd : 1 ≤ d) (hn : d - 1 ≤ n) :
    lambda n (d : ℤ) = n + lambda (d - 1) (d : ℤ) - d + 1 := by
  by_cases hd1 : d = 1
  · subst hd1; simp
  · have hd2 : 2 ≤ d := by omega
    have hupper : ∀ k : ℕ, lambda ((d - 1) + k) (d : ℤ) ≤ lambda (d - 1) (d : ℤ) + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := lambda_succ_le (n := (d - 1) + k) (by omega) (d : ℤ)
        rw [show (d - 1) + (k + 1) = (d - 1) + k + 1 by omega]
        omega
    have hsub : n = (d - 1) + (n - (d - 1)) := by omega
    have hu := hupper (n - (d - 1))
    rw [← hsub] at hu
    have hl := lambda_sub_one_add_le_nat hd hn
    have hge : d ≤ lambda (d - 1) (d : ℤ) := by
      have h2 :=
        add_two_le_lambda (achievableVertexCounts_nonempty (n := d - 1) (by omega) (d : ℤ))
      omega
    omega

/-- **Exact dimension reduction (`ℤ` form)**: for `1 ≤ d` and `d - 1 ≤ n`,
$\lambda(n, d) = n + \lambda(d - 1, d) - d + 1$. -/
theorem lambda_eq_add_lambda_sub_one {n d : ℕ} (hd : 1 ≤ d) (hn : d - 1 ≤ n) :
    (lambda n (d : ℤ) : ℤ) = (n : ℤ) + (lambda (d - 1) (d : ℤ) : ℤ) - (d : ℤ) + 1 := by
  have h := lambda_eq_add_lambda_sub_one_nat hd hn
  have hge : d ≤ lambda (d - 1) (d : ℤ) := by
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have h2 :=
        add_two_le_lambda (achievableVertexCounts_nonempty (n := d - 1) (by omega) (d : ℤ))
      omega
  omega

/-- **Exact dimension reduction for `d ≤ n`**: for `1 ≤ d` and `d ≤ n`,
$\lambda(n, d) = n + \lambda(d - 1, d) - d + 1$. -/
theorem lambda_eq_add_lambda_sub_one_of_le {n d : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) :
    (lambda n (d : ℤ) : ℤ) = (n : ℤ) + (lambda (d - 1) (d : ℤ) : ℤ) - (d : ℤ) + 1 :=
  lambda_eq_add_lambda_sub_one hd (by omega)

/-- The minimal number of vertices of a triangulation of $S^3$ admitting a simplicial map to
$\partial \Delta^4$ of degree $4$ is $\lambda(3, 4) = 10$. -/
theorem lambda_three_four : lambda 3 (4 : ℤ) = 10 := by
  have hupper : lambda 3 (4 : ℤ) ≤ 10 := by
    obtain ⟨K, hK, c, L, hc, hdeg⟩ := exists_combinatorialSphere_kleetope (n := 3) (by omega)
    exact (lambda_le_of_chainDegree (by omega : 1 ≤ 3) hK hc L hdeg).2
  have hne : (AchievableVertexCounts 3 (4 : ℤ)).Nonempty :=
    achievableVertexCounts_nonempty (by omega) 4
  have hlower : 10 ≤ lambda 3 (4 : ℤ) := by
    rw [le_lambda_iff hne]
    intro m hm
    obtain ⟨K, hK, c, L, hc, hdeg⟩ := exists_fin_chainDegree_of_mem (by omega : 1 ≤ 3) hm
    by_contra hm10
    have hm_le : m ≤ 9 := by omega
    have hfib : ∃ i₀ : Fin 5, (Finset.univ.filter fun v : Fin m ↦ L v = i₀).card ≤ 1 := by
      by_contra hall
      push Not at hall
      have hsum : (∑ i : Fin 5, (Finset.univ.filter fun v : Fin m ↦ L v = i).card) = m := by
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦
          hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2))]
        have huniv : (Finset.univ.biUnion fun i : Fin 5 ↦
            Finset.univ.filter fun v : Fin m ↦ L v = i) = Finset.univ := by
          ext v; simp
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hsum2 : 10 ≤ ∑ i : Fin 5, (Finset.univ.filter fun v : Fin m ↦ L v = i).card := by
        calc 10 = ∑ _i : Fin 5, 2 := by decide
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hall i
      omega
    obtain ⟨i₀, hi₀⟩ := hfib
    have hcard1 : (Finset.univ.filter fun v : Fin m ↦ L v = i₀).card = 1 ∨
        (Finset.univ.filter fun v : Fin m ↦ L v = i₀).card = 0 := by omega
    rcases hcard1 with hc1 | hc0
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
      have huniq : ∀ v : Fin m, L v = i₀ ↔ v = x := fun v ↦ by
        have hv_mem : v ∈ Finset.univ.filter (fun w : Fin m ↦ L w = i₀) ↔ v ∈ ({x} : Finset _) :=
          hx_eq ▸ Iff.rfl
        simpa using hv_mem
      obtain ⟨m', hm', K', hK', c', L', hc', hdeg'⟩ :=
        exists_combinatorialSphere_pred_dim_of_unique_preimage (p := 2) (by omega)
          K hK c L hc hdeg huniq
      have hle' := (lambda_le_of_chainDegree (by omega : 1 ≤ 2) hK' hc' L' hdeg').2
      have h24 : lambda 2 (4 : ℤ) = 10 := by
        simpa using lambda_two_dim_nat (d := 4) (by omega)
      rw [h24] at hle'
      omega
    · obtain ⟨v, hv⟩ := surjective_of_chainDegree_ne_zero (by decide) hK hc hdeg i₀
      have hmem : v ∈ Finset.univ.filter (fun w : Fin m ↦ L w = i₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [Finset.card_eq_zero.mp hc0] at hmem; simp at hmem
  exact le_antisymm hupper hlower

/-- **Exact minimal vertex count for degrees `2, 3, 4` (`ℕ` form)**: for `d ∈ {2, 3, 4}` and
`d - 1 ≤ n`, $\lambda(n, d) = n + d + 3$. -/
theorem lambda_eq_add_add_three_nat {n d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4) (hn : d - 1 ≤ n) :
    lambda n (d : ℤ) = n + d + 3 := by
  rcases hd with rfl | rfl | rfl
  · rw [lambda_eq_add_lambda_sub_one_nat (by omega) hn]
    have h12 : lambda 1 ((2 : ℕ) : ℤ) = 6 := lambda_one_dim_nat (d := 2) (by omega)
    rw [show (2 - 1 : ℕ) = 1 by rfl, h12]; omega
  · rw [lambda_eq_add_lambda_sub_one_nat (by omega) hn]
    have h23 : lambda 2 ((3 : ℕ) : ℤ) = 8 := lambda_two_dim_nat (d := 3) (by omega)
    rw [show (3 - 1 : ℕ) = 2 by rfl, h23]; omega
  · rw [lambda_eq_add_lambda_sub_one_nat (by omega) hn]
    have h34 : lambda 3 ((4 : ℕ) : ℤ) = 10 := by simpa using lambda_three_four
    rw [show (4 - 1 : ℕ) = 3 by rfl, h34]; omega

/-- **Exact minimal vertex count for degrees `2, 3, 4` (`ℤ` form)**: for every `n : ℕ` and integer
`d ∈ {2, 3, 4}` with `d - 1 ≤ n`, $\lambda(n, d) = n + d + 3$. -/
theorem lambda_eq_add_add_three {n : ℕ} {d : ℤ} (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hn : d - 1 ≤ (n : ℤ)) :
    (lambda n d : ℤ) = (n : ℤ) + d + 3 := by
  rcases hd with rfl | rfl | rfl
  · have h := lambda_eq_add_add_three_nat (n := n) (d := 2) (Or.inl rfl) (by omega)
    exact_mod_cast h
  · have h := lambda_eq_add_add_three_nat (n := n) (d := 3) (Or.inr (Or.inl rfl)) (by omega)
    exact_mod_cast h
  · have h := lambda_eq_add_add_three_nat (n := n) (d := 4) (Or.inr (Or.inr rfl)) (by omega)
    exact_mod_cast h

/-- Exact degree-$2$ formula: for every `1 ≤ n`, $\lambda(n, 2) = n + 5$. -/
theorem lambda_deg_two {n : ℕ} (hn : 1 ≤ n) : lambda n (2 : ℤ) = n + 5 := by
  simpa using lambda_eq_add_add_three_nat (n := n) (d := 2) (Or.inl rfl) hn

/-- Exact degree-$3$ formula: for every `2 ≤ n`, $\lambda(n, 3) = n + 6$. -/
theorem lambda_deg_three {n : ℕ} (hn : 2 ≤ n) : lambda n (3 : ℤ) = n + 6 := by
  simpa using lambda_eq_add_add_three_nat (n := n) (d := 3) (Or.inr (Or.inl rfl)) hn

/-- Exact degree-$4$ formula: for every `3 ≤ n`, $\lambda(n, 4) = n + 7$. -/
theorem lambda_deg_four {n : ℕ} (hn : 3 ≤ n) : lambda n (4 : ℤ) = n + 7 := by
  simpa using lambda_eq_add_add_three_nat (n := n) (d := 4) (Or.inr (Or.inr rfl)) hn

/-- **Negative-degree counterexample for the linear upper bound**: in dimension $n = 3$ at degree
$d = -4$, $\lambda(3, -4) = 10 > \frac{3 + 2}{3} (-4) + (2 \cdot 3 + 2) = \frac{4}{3}$, showing
that `0 ≤ d` (or `|d|`) is required in `lambda_le_linear_bound`. -/
theorem not_lambda_le_linear_bound_neg :
    ¬ ((lambda 3 (-4 : ℤ) : ℝ) ≤ ((3 + 2 : ℝ) / (3 : ℝ)) * (-4 : ℝ) + (2 * 3 + 2 : ℝ)) := by
  rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, lambda_neg, lambda_three_four]
  norm_num

/-- **Negative-degree counterexample for `d + n + 3`**: in dimension $n = 3$ at degree
$d = -4 \le 3$, $\lambda(3, -4) = 10 > -4 + 3 + 3 = 2$, showing that `0 ≤ d` (or `|d|`) is
required in `lambda_le_add_add_three`. -/
theorem not_lambda_le_add_add_three_neg :
    ¬ ((lambda 3 (-4 : ℤ) : ℤ) ≤ (-4 : ℤ) + 3 + 3) := by
  rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, lambda_neg, lambda_three_four]
  decide

/-! ### 5. Concrete intended-domain evaluations -/

/-- Exact value $\lambda(1, 2) = 6$. -/
theorem lambda_one_two : lambda 1 (2 : ℤ) = 6 := by
  simpa using lambda_deg_two (by omega : 1 ≤ 1)

/-- Exact value $\lambda(2, 3) = 8$. -/
theorem lambda_two_three : lambda 2 (3 : ℤ) = 8 := by
  simpa using lambda_deg_three (by omega : 2 ≤ 2)

/-- Exact value $\lambda(4, 4) = 11$. -/
theorem lambda_four_four : lambda 4 (4 : ℤ) = 11 := by
  simpa using lambda_deg_four (by omega : 3 ≤ 4)

end Papers.arxiv_2511_10870
