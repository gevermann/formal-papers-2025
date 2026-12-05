module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import Papers.arxiv_2504_07973.Counts

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Repaired Statements for arXiv:2504.07973

This module provides compiling Lean 4 counterexamples on genuine intended-domain carriers
($\mathbb{F}_{29}$, $\mathbb{F}_5$, and general fields $K$ with $\mathrm{char}(K) \neq 2$)
and sharp repaired statements for the four mathematical discrepancies in the compiled source
`submission-with-bbl.tex` of Daniel A. N. Vargas, *"Dynamical
structure of AGM over finite fields with order congruent to $5 \bmod 8$"* (arXiv:2504.07973),
verified under standard Lean axioms:

1. **Intermediate product formula in Lemma `\ref{advanceability extension}` (line 403)**:
   For a step $(a_0, b_0) \mapsto (a_1, b_1)$, the proof writes
   $AB = -\left(\frac{a_0 - b_0}{4}\right)^4 b_0^4$ where
   $A = \left(\frac{a_1 + b_1}{2}\right)^2 a_1 b_1$ and
   $B = \left(\frac{a_1 - b_1}{2}\right)^2 a_1 (-b_1)$. Over $\mathbb{F}_{29}$
   ($29 \equiv 5 \pmod 8$), for $(a_0, b_0) = (13, 28) \in S_{\mathbb{F}_{29}}^{\mathrm{adv}_2}$
   with child $(a_1, b_1) = (6, 25)$, we have $AB = 13 \neq 4 = -\left(\frac{13 - 28}{4}\right)^4
   \cdot 28^4$ (`AGM.erratum_advanceability_extension_product_counterexample`). The repaired
   identity over any field $K$ with $2 \neq 0$ replaces $b_0^4$ with $a_1^2 b_1^2$
   (`AGM.advanceability_extension_product_repaired`).
2. **Ratio-graph advanceability indexing and infinite union (Section 3, line 438)**:
   Line 438 defines $T_K^{\mathrm{adv}_n} = \{k_1 : (k_1, k_2) \in G_K \cap
   (T_K^{\mathrm{adv}_{n-1}} \times T_K)\}$ (swapping $k_1$ and $k_2$ so $k_1$ rather than $k_2$
   is required to lie in $T_K^{\mathrm{adv}_{n-1}}$) and
   $T_K^{\mathrm{adv}_\infty} = \bigcup_{n \in \mathbb{N}} T_K^{\mathrm{adv}_n}$ (union instead of
   intersection). Over $\mathbb{F}_{29}$, the ratio $k_1 = 25/6$ of $(6, 25) \in
   S_{\mathbb{F}_{29}}^{\mathrm{adv}_1} \setminus S_{\mathbb{F}_{29}}^{\mathrm{adv}_2}$ refutes
   both formulas (`AGM.erratum_kAdvSet_indexing_and_union_counterexample`).
3. **Excluded affine points on $y^2 = 2x(x^2 + 1)$ in Theorem `\ref{Legendre elliptic curve counts}`
   (line 497)**:
   Line 497 lists the seven affine solutions on $y^2 = 2x(x^2 + 1)$ with $x^2 \in \{0, 1, -1\}$ as
   $(0, 0), (1, 0), (-1, 0), (i, 1 - i), (i, -1 + i), (-i, 1 + i), (-i, -1 - i)$. Over
   $\mathbb{F}_5$ ($5 \equiv 5 \pmod 8$, $i = 2$), neither $(1, 0)$ nor $(i, 1 - i)$ satisfies
   $y^2 = 2x(1 + x^2)$ (`AGM.erratum_twoMulCurve_excluded_points_counterexample`). Over any field
   $K$ with $2 \neq 0$ and $i^2 = -1$, the seven solutions are precisely $(0, 0), (1, \pm 2),
   (-1, \pm 2i), (\pm i, 0)$ (`AGM.erratum_twoMulCurve_excluded_points_repaired`).
4. **Parents vs. children in Lemma `\ref{backtrackability extension}` (line 575)**:
   Line 575 states that if $(a_n, b_n) \in S_{\mathbb{F}_q}^{\mathrm{back}_2}$, then *"exactly one
   of its children can be backtracked at least twice"*, whereas the proof (lines 579–583) proves
   this for its parents. Over $\mathbb{F}_{29}$, $(1, 11) \in S_{\mathbb{F}_{29}}^{\mathrm{back}_2}$
   via $(13, 28) \mapsto (6, 25) \mapsto (1, 11)$, yet $(1, 11)$ has zero children in
   $F_{\mathbb{F}_{29}}$ (`AGM.erratum_backtrackability_extension_children_counterexample`).

## Main declarations

- `AGM.erratum_advanceability_extension_product_counterexample`
- `AGM.advanceability_extension_product_repaired`
- `AGM.erratum_kAdvSet_indexing_and_union_counterexample`
- `AGM.erratum_twoMulCurve_excluded_points_counterexample`
- `AGM.erratum_twoMulCurve_excluded_points_repaired`
- `AGM.erratum_backtrackability_extension_children_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

namespace AGM

/-! ### Discrepancy 1: Intermediate Product Formula in Lemma `\ref{advanceability extension}` -/

section DiscrepancyOne

private lemma zmod29_intCast_eq (a b : ℤ) (h : a ≡ b [ZMOD 29]) :
    (a : ZMod 29) = (b : ZMod 29) :=
  (ZMod.intCast_eq_intCast_iff a b 29).mpr h

/-- Counterexample over `𝔽₂₉` (`29 ≡ 5 (mod 8)`) to the intermediate formula
`AB = -((a₀ - b₀)/4)^4 * b₀^4` in the proof of Lemma `\ref{advanceability extension}`:
for `(a₀, b₀) = (13, 28) ∈ S_{𝔽₂₉}^{\mathrm{adv}_2}` and its child `(a₁, b₁) = (6, 25)`,
`AB = 13` in `𝔽₂₉` whereas `-((13 - 28)/4)^4 * 28^4 = 4 ≠ 13`. -/
theorem erratum_advanceability_extension_product_counterexample :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∃ (u v : nodeSet (ZMod 29)),
      u.1 = (13, 28) ∧ u ∈ advSet (ZMod 29) 2 ∧
      v.1 = (6, 25) ∧ (graph (ZMod 29)).Adj u v ∧
      (((6 + 25) / 2) ^ 2 * (6 * 25)) * (((6 - 25) / 2) ^ 2 * (6 * (-25))) ≠
        -(((13 - 28) / 4) ^ 4 * (28 : ZMod 29) ^ 4) := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h2 : (2 : ZMod 29) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 29).not.mpr (by decide)
  have h4 : (4 : ZMod 29) ≠ 0 := (ZMod.natCast_eq_zero_iff 4 29).not.mpr (by decide)
  obtain ⟨u, hu_eq, hu_adv2⟩ := f29_thirteen_twentyEight_mem_advTwo
  obtain ⟨v, hv_eq, _, _⟩ := f29_six_twentyFive_mem_advOne_sdiff_advTwo
  refine ⟨u, v, hu_eq, hu_adv2, hv_eq, ?_, ?_⟩
  · rw [graph_adj, step_iff, hu_eq, hv_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · exact_mod_cast zmod29_intCast_eq (2 * 6) (13 + 28) (by decide)
    · exact_mod_cast zmod29_intCast_eq ((25 : ℤ) ^ (2 : ℕ)) (13 * 28) (by decide)
  · have hd1 : ((6 + 25 : ZMod 29) / 2) = 1 := by
      apply mul_left_cancel₀ h2
      rw [mul_div_cancel₀ _ h2]
      exact_mod_cast zmod29_intCast_eq (6 + 25) (2 * 1) (by decide)
    have hd2 : ((6 - 25 : ZMod 29) / 2) = 5 := by
      apply mul_left_cancel₀ h2
      rw [mul_div_cancel₀ _ h2]
      exact_mod_cast zmod29_intCast_eq (6 - 25) (2 * 5) (by decide)
    have hd3 : ((13 - 28 : ZMod 29) / 4) = 18 := by
      apply mul_left_cancel₀ h4
      rw [mul_div_cancel₀ _ h4]
      exact_mod_cast zmod29_intCast_eq (13 - 28) (4 * 18) (by decide)
    rw [hd1, hd2, hd3]
    intro h
    exact absurd ((ZMod.intCast_eq_intCast_iff _ _ 29).mp (by exact_mod_cast h)) (by decide)

/-- Repaired intermediate product identity for Lemma `\ref{advanceability extension}`: over any
field `K` with `2 ≠ 0`, whenever `(a₀, b₀) ↦ (a₁, b₁)` under `Step K`,
`A * B = -((a₀ - b₀)/4)^4 * (a₁^2 * b₁^2)` where `A = ((a₁ + b₁)/2)^2 * a₁ * b₁` and
`B = ((a₁ - b₁)/2)^2 * a₁ * (-b₁)`. -/
theorem advanceability_extension_product_repaired {K : Type*} [Field K] [NeZero (2 : K)]
    {a₀ b₀ a₁ b₁ : K} (hstep : Step K (a₀, b₀) (a₁, b₁)) :
    (((a₁ + b₁) / 2) ^ 2 * (a₁ * b₁)) * (((a₁ - b₁) / 2) ^ 2 * (a₁ * (-b₁))) =
      -(((a₀ - b₀) / 4) ^ 4 * (a₁ ^ 2 * b₁ ^ 2)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have h256 : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2 ^ 8 by norm_num]
    exact pow_ne_zero 8 h2
  rw [step_iff] at hstep
  have h4diff : 4 * (a₁ ^ 2 - b₁ ^ 2) = (a₀ - b₀) ^ 2 := by
    linear_combination (2 * a₁ + a₀ + b₀) * hstep.1 - 4 * hstep.2
  apply mul_left_cancel₀ h256
  have hmul2p : 2 * ((a₁ + b₁) / 2) = a₁ + b₁ := mul_div_cancel₀ _ h2
  have hmul2m : 2 * ((a₁ - b₁) / 2) = a₁ - b₁ := mul_div_cancel₀ _ h2
  have hmul4 : 4 * ((a₀ - b₀) / 4) = a₀ - b₀ := mul_div_cancel₀ _ h4
  have hlhs :
      256 * ((((a₁ + b₁) / 2) ^ 2 * (a₁ * b₁)) * (((a₁ - b₁) / 2) ^ 2 * (a₁ * (-b₁)))) =
        -((4 * (a₁ ^ 2 - b₁ ^ 2)) ^ 2 * (a₁ ^ 2 * b₁ ^ 2)) := by
    calc
      256 * ((((a₁ + b₁) / 2) ^ 2 * (a₁ * b₁)) * (((a₁ - b₁) / 2) ^ 2 * (a₁ * (-b₁))))
        = -(16 * (2 * ((a₁ + b₁) / 2)) ^ 2 * (2 * ((a₁ - b₁) / 2)) ^ 2 *
            (a₁ ^ 2 * b₁ ^ 2)) := by ring
      _ = -(16 * (a₁ + b₁) ^ 2 * (a₁ - b₁) ^ 2 * (a₁ ^ 2 * b₁ ^ 2)) := by rw [hmul2p, hmul2m]
      _ = -((4 * (a₁ ^ 2 - b₁ ^ 2)) ^ 2 * (a₁ ^ 2 * b₁ ^ 2)) := by ring
  have hrhs :
      256 * (-(((a₀ - b₀) / 4) ^ 4 * (a₁ ^ 2 * b₁ ^ 2))) =
        -((a₀ - b₀) ^ 4 * (a₁ ^ 2 * b₁ ^ 2)) := by
    calc
      256 * (-(((a₀ - b₀) / 4) ^ 4 * (a₁ ^ 2 * b₁ ^ 2)))
        = -((4 * ((a₀ - b₀) / 4)) ^ 4 * (a₁ ^ 2 * b₁ ^ 2)) := by ring
      _ = -((a₀ - b₀) ^ 4 * (a₁ ^ 2 * b₁ ^ 2)) := by rw [hmul4]
  rw [hlhs, hrhs, h4diff]
  ring

end DiscrepancyOne

/-! ### Discrepancy 2: Ratio-Graph Advanceability Indexing and Infinite Union -/

section DiscrepancyTwo

/-- Counterexample over `𝔽₂₉` to the Section 3 ratio-set definitions
`T_K^{\mathrm{adv}_n} = {k₁ : (k₁, k₂) ∈ G_K ∩ (T_K^{\mathrm{adv}_{n-1}} × T_K)}` and
`T_K^{\mathrm{adv}_\infty} = ⋃_{n ∈ ℕ} T_K^{\mathrm{adv}_n}`:
the ratio `k₁ = 25 / 6` of `(6, 25) ∈ S_{𝔽₂₉}^{\mathrm{adv}_1} \ S_{𝔽₂₉}^{\mathrm{adv}_2}`
lies in `T_{𝔽₂₉}^{\mathrm{adv}_1}` and has an outgoing edge in `G_{𝔽₂₉}`, yet does not
lie in `T_{𝔽₂₉}^{\mathrm{adv}_2}` or `T_{𝔽₂₉}^{\mathrm{adv}_\infty}`. -/
theorem erratum_kAdvSet_indexing_and_union_counterexample :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    {k₁ : kSet (ZMod 29) | ∃ k₂ : kSet (ZMod 29),
        (kGraph (ZMod 29)).Adj k₁ k₂ ∧ k₁ ∈ kAdvSet (ZMod 29) 1} ≠ kAdvSet (ZMod 29) 2 ∧
      (⋃ n : ℕ, kAdvSet (ZMod 29) n) ≠ kAdvInfSet (ZMod 29) := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have _ : NeZero (2 : ZMod 29) := ⟨(ZMod.natCast_eq_zero_iff 2 29).not.mpr (by decide)⟩
  obtain ⟨u, _, hu1, hu2⟩ := f29_six_twentyFive_mem_advOne_sdiff_advTwo
  let k₁ : kSet (ZMod 29) := ratioOfNode u
  have hk1 : k₁ ∈ kAdvSet (ZMod 29) 1 := (mem_advSet_iff_ratioOfNode_mem_kAdvSet 1 u).mp hu1
  have hk2 : k₁ ∉ kAdvSet (ZMod 29) 2 := fun h ↦
    hu2 ((mem_advSet_iff_ratioOfNode_mem_kAdvSet 2 u).mpr h)
  obtain ⟨k₂, _, hadj⟩ := (mem_kAdvSet_succ_iff 0 k₁).mp hk1
  refine ⟨fun hset ↦ hk2 (hset ▸ ⟨k₂, hadj, hk1⟩), fun hunion ↦ ?_⟩
  have hmem : k₁ ∈ kAdvInfSet (ZMod 29) := hunion ▸ Set.mem_iUnion.mpr ⟨0, trivial⟩
  exact hk2 ((mem_kAdvInfSet_iff k₁).mp hmem 2)

end DiscrepancyTwo

/-! ### Discrepancy 3: Excluded Affine Points on $y^2 = 2x(1 + x^2)$ -/

section DiscrepancyThree

/-- Counterexample over `𝔽₅` (`5 ≡ 5 (mod 8)`, where `i = 2` satisfies `i^2 = -1`) to the list
of excluded affine points on `y^2 = 2x(x^2 + 1)` in the proof of Theorem
`\ref{Legendre elliptic curve counts}`: neither `(1, 0)` nor `(i, 1 - i) = (2, -1)` lies on
`y^2 = 2x(1 + x^2)`. -/
theorem erratum_twoMulCurve_excluded_points_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let i : ZMod 5 := 2
    i ^ 2 = (-1 : ZMod 5) ∧
      ((0 : ZMod 5) ^ 2 ≠ 2 * (1 : ZMod 5) * (1 + (1 : ZMod 5) ^ 2)) ∧
      ((1 - i) ^ 2 ≠ 2 * i * (1 + i ^ 2)) := by
  decide

/-- Repaired classification of the `7` affine points on `y^2 = 2x(1 + x^2)` with
`x^2 ∈ {0, 1, -1}` over any field `K` with `i^2 = -1`: they are precisely
`(0, 0)`, `(1, 2)`, `(1, -2)`, `(-1, 2i)`, `(-1, -2i)`, `(i, 0)`, and `(-i, 0)`. -/
theorem erratum_twoMulCurve_excluded_points_repaired {K : Type*} [Field K]
    {i : K} (hi2 : i ^ 2 = -1) (p : K × K) :
    (p.2 ^ 2 = 2 * p.1 * (1 + p.1 ^ 2) ∧ (p.1 ^ 2 = 0 ∨ p.1 ^ 2 = 1 ∨ p.1 ^ 2 = -1)) ↔
      p = (0, 0) ∨ p = (1, 2) ∨ p = (1, -2) ∨
        p = (-1, 2 * i) ∨ p = (-1, -(2 * i)) ∨ p = (i, 0) ∨ p = (-i, 0) := by
  rcases p with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hxy, hx0 | hx1 | hxm1⟩
    · have hx : x = 0 := sq_eq_zero_iff.mp hx0
      rw [hx] at hxy
      have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using hxy)
      exact .inl ⟨hx, hy⟩
    · rcases sq_eq_one_iff.mp hx1 with hx | hx
      · rw [hx] at hxy
        have hy2 : y ^ 2 = 2 ^ 2 := by linear_combination hxy
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
        · exact .inr (.inl ⟨hx, hy⟩)
        · exact .inr (.inr (.inl ⟨hx, hy⟩))
      · rw [hx] at hxy
        have hy2 : y ^ 2 = (2 * i) ^ 2 := by linear_combination hxy - 4 * hi2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
        · exact .inr (.inr (.inr (.inl ⟨hx, hy⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨hx, hy⟩))))
    · have hxsq : x ^ 2 = i ^ 2 := hxm1.trans hi2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hx | hx
      · rw [hx] at hxy
        have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination hxy + (2 * i) * hi2)
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hx, hy⟩)))))
      · rw [hx] at hxy
        have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination hxy - (2 * i) * hi2)
        exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hx, hy⟩)))))
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [hx, hy]; exact ⟨by ring, .inl (by ring)⟩
    · rw [hx, hy]; exact ⟨by ring, .inr (.inl (by ring))⟩
    · rw [hx, hy]; exact ⟨by ring, .inr (.inl (by ring))⟩
    · rw [hx, hy]; exact ⟨by linear_combination 4 * hi2, .inr (.inl (by ring))⟩
    · rw [hx, hy]; exact ⟨by linear_combination 4 * hi2, .inr (.inl (by ring))⟩
    · rw [hx, hy]; exact ⟨by linear_combination -(2 * i) * hi2, .inr (.inr hi2)⟩
    · rw [hx, hy]
      exact ⟨by linear_combination (2 * i) * hi2, .inr (.inr (by linear_combination hi2))⟩

end DiscrepancyThree

/-! ### Discrepancy 4: Parents vs. Children in Lemma `\ref{backtrackability extension}` -/

section DiscrepancyFour

/-- Counterexample over `𝔽₂₉` (`29 ≡ 5 (mod 8)`) to the literal statement of Lemma
`\ref{backtrackability extension}` (*"If `(a_n, b_n) ∈ S_{𝔽_q}^{\mathrm{back}_2}`, then exactly
one of its children can be backtracked at least twice"*): the node `u = (1, 11)` lies in
`S_{𝔽₂₉}^{\mathrm{back}_2}` via `(13, 28) ↦ (6, 25) ↦ (1, 11)`, yet `u` has zero children in
`F_{𝔽₂₉}` (`11` is not a square in `𝔽₂₉`). -/
theorem erratum_backtrackability_extension_children_counterexample :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∃ u : nodeSet (ZMod 29),
      u.1 = (1, 11) ∧ u ∈ backSet (ZMod 29) 2 ∧
      ¬ ∃ v : nodeSet (ZMod 29), (graph (ZMod 29)).Adj u v := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨w₀, hw₀_eq, _⟩ := f29_thirteen_twentyEight_mem_advTwo
  obtain ⟨w₁, hw₁_eq, _, _⟩ := f29_six_twentyFive_mem_advOne_sdiff_advTwo
  obtain ⟨u, hu_eq, hu_nadv⟩ := f29_one_eleven_notMem_advOne
  have hadj01 : (graph (ZMod 29)).Adj w₀ w₁ := by
    rw [graph_adj, step_iff, hw₀_eq, hw₁_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · exact_mod_cast zmod29_intCast_eq (2 * 6) (13 + 28) (by decide)
    · exact_mod_cast zmod29_intCast_eq ((25 : ℤ) ^ (2 : ℕ)) (13 * 28) (by decide)
  have hadj1u : (graph (ZMod 29)).Adj w₁ u := by
    rw [graph_adj, step_iff, hw₁_eq, hu_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · exact_mod_cast zmod29_intCast_eq (2 * 1) (6 + 25) (by decide)
    · exact_mod_cast zmod29_intCast_eq ((11 : ℤ) ^ (2 : ℕ)) (6 * 25) (by decide)
  have hw₁_back1 : w₁ ∈ backSet (ZMod 29) 1 :=
    (mem_backSet_succ_iff 0 w₁).mpr ⟨w₀, trivial, hadj01⟩
  have hu_back2 : u ∈ backSet (ZMod 29) 2 :=
    (mem_backSet_succ_iff 1 u).mpr ⟨w₁, hw₁_back1, hadj1u⟩
  refine ⟨u, hu_eq, hu_back2, fun ⟨v, huv⟩ ↦ ?_⟩
  exact hu_nadv ((mem_advSet_succ_iff 0 u).mpr ⟨v, trivial, huv⟩)

end DiscrepancyFour

end AGM

end Papers.arxiv_2504_07973

end
