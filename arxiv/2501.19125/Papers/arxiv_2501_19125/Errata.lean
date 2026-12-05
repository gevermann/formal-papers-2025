module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "Upper Bounds on the Minimum Distance of Structured
   LDPC Codes", arXiv:2501.19125, https://arxiv.org/abs/2501.19125. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, and Gilles Zémor,
"Upper Bounds on the Minimum Distance of Structured LDPC Codes", arXiv:2501.19125 (v1),
https://arxiv.org/abs/2501.19125. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_19125/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2501_19125.Basic
public import Papers.arxiv_2501_19125.CodewordBound
public import Papers.arxiv_2501_19125.Pairings

/-!
# Source Discrepancies and Counterexamples for `arXiv:2501.19125v1`

This module exhibits explicit finite counterexamples on genuine $(n, m, r)$-structured LDPC
matrices and weight-shell tuples showing why the literal formulations of `\label{lem:B_v,t}` and
`\label{lem:M_k}` in `arXiv:2501.19125v1` require the minor refinements formalized in
`Pairings.lean` and `CodewordBound.lean`.

## Main declarations

* `unitTuple3`: the weight-$1$ tuple $(1, 0, 0) \in V_1$ on `Fin 3`.
* `erratum_lem_B_v_t_strict_half_counterexample`: for $m = 3, c = 1, t = 2$ and
  $\tilde{\mathbf{v}} = (1, 0, 0) \in V_1$, the strict-half-width ball `pairingStrictBall 3 2 v`
  has cardinality $1 < 2 = 2^1 / 1!$.
* `erratum_lem_B_v_t_t_gt_m_counterexample`: for $m = 3, c = 1, t = 4$ (violating $t \le m$), even
  the non-strict ball `pairingBall 3 4 v` has cardinality $\le |V_1| = 3 < 4 = 4^1 / 1!$.
* `allOnes3x1` and `erratum_lem_M_k_k_zero_counterexample`: on the genuine $(4, 3, 3)$-structured
  LDPC matrix $\mathbf{M} = \mathbf{1}_{3 \times 1}$, $t = 1 > 0 = 2k$ ($k = 0$) gives
  $|M_0| = 1 = \frac{4 - 3}{(0 + 1)!} 1^0$, falsifying the strict inequality in `\label{lem:M_k}`.
* `allOnes3x2` and `erratum_lem_M_k_subset_collision_counterexample`: on the genuine
  $(5, 3, 3)$-structured LDPC matrix $\mathbf{M} = \mathbf{1}_{3 \times 2}$, $t = 3 > 2 = 2k$
  ($k = 1$) gives $|M_1| = 1$, whereas $\frac{5 - 3}{(1 + 1)!} 3^1 = 3 > 1$.

## Source correspondence

* `main.tex` (`arXiv:2501.19125v1`):
  * `\label{lem:B_v,t}` (`main.tex:137-142`): `erratum_lem_B_v_t_strict_half_counterexample`,
    `erratum_lem_B_v_t_t_gt_m_counterexample`.
  * `\label{lem:M_k}` (`main.tex:146-152`): `erratum_lem_M_k_k_zero_counterexample`,
    `erratum_lem_M_k_subset_collision_counterexample`.
-/

@[expose] public section

open Finset Function Matrix Set
open TauCeti (LinearCode)

namespace Papers.arxiv_2501_19125

/-! ### Counterexamples for `\label{lem:B_v,t}` -/

/-- The weight-$1$ tuple $(1, 0, 0)$ in `Fin 3 → ℕ`. -/
def unitTuple3 : Fin 3 → ℕ :=
  Pi.single 0 1

private lemma unitTuple3_mem_weightSet : unitTuple3 ∈ weightSet 3 1 := by
  rw [mem_weightSet_iff, tupleWeight_def]
  decide

/-- Counterexample to `\label{lem:B_v,t}` under the literal strict-width definition
(`width < t / 2`): for $m = 3, c = 1, t = 2$ and $\tilde{\mathbf{v}} = (1, 0, 0) \in V_1$,
every pairing of width $< 2 / 2 = 1$ has width $0$, so $|B_{\tilde{\mathbf{v}}, 2}| = 1 < 2$. -/
theorem erratum_lem_B_v_t_strict_half_counterexample :
    unitTuple3 ∈ weightSet 3 1 ∧
      (pairingStrictBall 3 2 unitTuple3).card < 2 ^ 1 / Nat.factorial 1 := by
  refine ⟨unitTuple3_mem_weightSet, ?_⟩
  have hsub : pairingStrictBall 3 2 unitTuple3 ⊆ {unitTuple3} := by
    intro u hu
    rw [mem_pairingStrictBall] at hu
    obtain ⟨_, P, hP, hPw⟩ := hu
    rw [Finset.mem_singleton]
    have hmap : P.map Prod.fst = P.map Prod.snd := by
      have hlen : P.card = 1 := by
        rw [hP.card_eq]
        decide
      obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp hlen
      subst hp
      have hp_lt := hPw p (Multiset.mem_singleton_self p)
      have hdist0 : circDist p.1 p.2 = 0 := by omega
      have hp_eq : p.1 = p.2 := circDist_eq_zero_iff.mp hdist0
      simp [hp_eq]
    apply toMultiset_injective
    rw [← hP.1, ← hP.2, hmap]
  have hcard_le : (pairingStrictBall 3 2 unitTuple3).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  simp only [Nat.factorial_one, pow_one, Nat.div_one]
  omega

/-- Counterexample to `\label{lem:B_v,t}` when $t > m$: for $m = 3, c = 1, t = 4$ and
$\tilde{\mathbf{v}} = (1, 0, 0) \in V_1$, even the non-strict ball `pairingBall 3 4 unitTuple3`
is contained in $V_1$ of size $3 < 4 = 4^1 / 1!$. -/
theorem erratum_lem_B_v_t_t_gt_m_counterexample :
    unitTuple3 ∈ weightSet 3 1 ∧
      (pairingBall 3 4 unitTuple3).card < 4 ^ 1 / Nat.factorial 1 := by
  refine ⟨unitTuple3_mem_weightSet, ?_⟩
  have hwt : tupleWeight unitTuple3 = 1 := mem_weightSet_iff.mp unitTuple3_mem_weightSet
  have hsub : pairingBall 3 4 unitTuple3 ⊆ weightSet 3 1 := by
    simpa [hwt] using pairingBall_subset_weightSet 3 4 unitTuple3
  have hcard_le : (pairingBall 3 4 unitTuple3).card ≤ (weightSet 3 1).card :=
    Finset.card_le_card hsub
  rw [lem_V_c_card] at hcard_le
  exact lt_of_le_of_lt hcard_le (by decide)

/-! ### Counterexamples for `\label{lem:M_k}` on genuine structured LDPC matrices -/

/-- The $3 \times 1$ all-ones binary matrix, giving a $(4, 3, 3)$-structured LDPC code. -/
def allOnes3x1 : Matrix (Fin 3) (Fin 1) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- `allOnes3x1` satisfies all standing assumptions `IsStructuredLDPCMatrix allOnes3x1 3`. -/
theorem isStructuredLDPCMatrix_allOnes3x1 :
    IsStructuredLDPCMatrix allOnes3x1 3 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i h0
    have h1 := congrFun h0 0
    simp [allOnes3x1] at h1
  · intro j
    fin_cases j
    decide

/-- Counterexample to strict inequality in `\label{lem:M_k}` at $k = 0, t = 1$: on the genuine
$(4, 3, 3)$-structured LDPC matrix `allOnes3x1`, $t = 1 > 0 = 2k$, while $|M_0| = 1$ equals
$\frac{4 - 3}{(0 + 1)!} 1^0 = 1$ rather than strictly exceeding it. -/
theorem erratum_lem_M_k_k_zero_counterexample :
    IsStructuredLDPCMatrix allOnes3x1 3 ∧
      2 * 0 < 1 ∧
      ¬ ((4 - 3) * 1 ^ 0 < Nat.factorial (0 + 1) * (paperMk allOnes3x1 1 0).card) := by
  refine ⟨isStructuredLDPCMatrix_allOnes3x1, by omega, ?_⟩
  have hsub : paperMk allOnes3x1 1 0 ⊆ {colIntSum allOnes3x1 Finset.univ} := by
    intro v hv
    rw [mem_paperMk] at hv
    obtain ⟨S, hcard, _, rfl⟩ := hv
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
    simp [hS_univ]
  have hcard : (paperMk allOnes3x1 1 0).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  rw [show Nat.factorial (0 + 1) = 1 from rfl]
  omega

/-- The $3 \times 2$ all-ones binary matrix, giving a $(5, 3, 3)$-structured LDPC code. -/
def allOnes3x2 : Matrix (Fin 3) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- `allOnes3x2` satisfies all standing assumptions `IsStructuredLDPCMatrix allOnes3x2 3`. -/
theorem isStructuredLDPCMatrix_allOnes3x2 :
    IsStructuredLDPCMatrix allOnes3x2 3 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i h0
    have h1 := congrFun h0 0
    simp [allOnes3x2] at h1
  · intro j
    fin_cases j <;> decide

/-- Counterexample to `\label{lem:M_k}` at $k = 1, t = 3$: on the genuine $(5, 3, 3)$-structured
LDPC matrix `allOnes3x2`, $t = 3 > 2 = 2k$, yet there is only $\binom{2}{2} = 1$ subset of $2$
columns so $|M_1| \le 1$, whereas $\frac{5 - 3}{(1 + 1)!} 3^1 = 3 > 1$. -/
theorem erratum_lem_M_k_subset_collision_counterexample :
    IsStructuredLDPCMatrix allOnes3x2 3 ∧
      2 * 1 < 3 ∧
      Nat.factorial (1 + 1) * (paperMk allOnes3x2 3 1).card < (5 - 3) * 3 ^ 1 := by
  refine ⟨isStructuredLDPCMatrix_allOnes3x2, by omega, ?_⟩
  have hsub : paperMk allOnes3x2 3 1 ⊆ {colIntSum allOnes3x2 Finset.univ} := by
    intro v hv
    rw [mem_paperMk] at hv
    obtain ⟨S, hcard, _, rfl⟩ := hv
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
    simp [hS_univ]
  have hcard : (paperMk allOnes3x2 3 1).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  rw [show Nat.factorial (1 + 1) = 2 from rfl]
  omega

end Papers.arxiv_2501_19125
