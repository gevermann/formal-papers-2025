module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Pocze, "The Information Content and Entropy of Finite Patterns from a Combinatorial
Perspective", arXiv:2501.10824 (v1), https://arxiv.org/abs/2501.10824. Original paper
copyright (c) 2025 Zsolt Pocze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_10824.MarkovInformation

/-!
# General Properties of Pattern Information Content

Formalization of Section 5.1 (Theorems 2 and 3) of Zsolt Pocze, *"The Information Content and
Entropy of Finite Patterns from a Combinatorial Perspective"* (`arXiv:2501.10824v1`):

- **Equal-length information comparison chain (Section 5.1, Theorem 2, Eq. 6)**:
  length invariance of `constInfo` and `randomInfo`, the unconditional combinatorial outer chain
  $I_{\mathrm{const}}(B) \le I_{\mathrm{mark}}(A) \le I_{\mathrm{rand}}(C)$ for $|A| = |B| = |C|$,
  universal decision-interpreter comparison $I(A) \le^+ K(A)$ up to machine constants, exact
  normalization agreement $I_K(a_0^n) = I_{\mathrm{const}}(a_0^n)$ on constant patterns,
  reference-symbol invariance $|I_K^{a_0}(A) - I_K^{a_1}(A)| \le c$ and lower comparison
  $I_{\mathrm{const}}(A) - c \le I_K(A)$, and counterexamples witnessing that both unnormalized
  universal decision complexity and normalized Kolmogorov information $I_K(A)$ can exceed
  $I_{\mathrm{mark}}(A)$ and $I_{\mathrm{rand}}(A)$ on finite binary patterns.
- **The five general properties of information (Section 5.1, Theorem 3)**:
  1. **Normalization**: $\log_2(n + 1) \le I(A) \le \log_2 \sum_{i=0}^n k^i$ (`minInfo`, `maxInfo`)
     for `constInfo`, `markovInfo`, and `randomInfo`.
  2. **Subadditivity**: $I(AB) \le I(A) + I(B)$ for `prefixPatternComplexity` (up to an additive
     constant), for `markovInfo` whenever $c(AB) \le \min(c(A), c(B))$ or $A$ and $B$ share the
     same empirical distribution, together with a binary counterexample witnessing failure of
     subadditivity for `markovInfo` across heterogeneous empirical distributions.
  3. **Reversibility**: exact reversal invariance $|I(A) - I(A^R)| = 0$ for `constInfo`,
     `randomInfo`, `minInfo`, `maxInfo`, and `markovInfo`, and uniform boundedness
     $|K(A) - K(A^R)| \le c$ and $|I_K(A) - I_K(A^R)| \le c$ for prefix-free and normalized
     Kolmogorov pattern information.
  4. **Monotonicity**: unconditional subpattern monotonicity $I(A) \le I(B)$ under sublists,
     prefixes, infixes, and suffixes for `constInfo`, `randomInfo`, `shannonPatternInfo`, and
     `markovInfo` (via strict single-symbol monotonicity $I_{\mathrm{mark}}(A) <
     I_{\mathrm{mark}}(a :: A)$), together with arbitrarily large counterexamples witnessing failure
     of infix monotonicity for `prefixPatternComplexity`.
  5. **Redundancy**: $r$-fold pattern repetition $A^r$ (`iteratedPattern r A`), the exact
     `constInfo` decomposition
     $I_{\mathrm{const}}(A^r) = I_{\mathrm{const}}(A) + \log_2 r + \log_2((nr+1)/((n+1)r))$, the
     uniform redundancy bound $|I_{\mathrm{const}}(A^r) - (I_{\mathrm{const}}(A) + \log_2 r)| < 1$
     for $r \ge 1$ and $A \ne []$, empirical-frequency invariance and iterate subadditivity of
     `markovInfo`, prefix-free Kolmogorov redundancy
     $K(A^r) \le K(A) + 2\lfloor\log_2 r\rfloor + c$, and linear divergence
     $I(A^r) - (I(A) + \log_2 r) \to +\infty$ for `randomInfo` ($|X| > 1$) and `markovInfo`
     (non-constant $A$).

## Main declarations

- **Equal-length comparison & Kolmogorov machine constants**:
  `constInfo_eq_of_length_eq`, `randomInfo_eq_of_length_eq`,
  `constInfo_le_markovInfo_of_length_eq`, `markovInfo_le_randomInfo_of_length_eq`,
  `constInfo_le_markovInfo_and_markovInfo_le_randomInfo`,
  `decisionInfo_le_prefixPatternComplexity_add`, `prefixPatternComplexity_le_decisionInfo_add`,
  `normalizedKolmogorovInfo_replicate_eq_constInfo`,
  `exists_abs_normalizedKolmogorovInfo_sub_ref_le`,
  `exists_constInfo_sub_le_normalizedKolmogorovInfo`,
  `exists_length_eq_and_le_plainPatternComplexity_bool`,
  `exists_universalInterpreter_decisionInfo_gt_randomInfo`,
  `exists_universalInterpreter_decisionInfo_gt_markovInfo`,
  `exists_normalizedKolmogorovInfo_gt_randomInfo`,
  `exists_normalizedKolmogorovInfo_gt_markovInfo`.
- **Property 1 — Normalization**:
  `constInfo_le_randomInfo`, `constInfo_le_constInfo_and_le_randomInfo`,
  `constInfo_le_randomInfo_and_le_randomInfo`, `constInfo_le_markovInfo_and_le_randomInfo`,
  `minInfo_le_markovInfo_and_le_maxInfo`.
- **Property 2 — Subadditivity**:
  `encodePattern_append`, `prefixPatternComplexity_append_le`,
  `markovInfo_append_le_of_markovBase_le`, `relFreq_append_eq_of_relFreq_eq`,
  `markovBase_eq_of_relFreq_eq`, `markovBase_append_eq_of_relFreq_eq`,
  `markovInfo_append_le_of_relFreq_eq`, `exists_markovInfo_append_gt_add`.
- **Property 3 — Reversibility**:
  `constInfo_reverse`, `randomInfo_reverse`, `minInfo_reverse`, `maxInfo_reverse`,
  `abs_constInfo_sub_reverse`, `abs_randomInfo_sub_reverse`, `abs_markovInfo_sub_reverse`,
  `prefixPatternComplexity_reverse_le`, `exists_abs_prefixPatternComplexity_sub_reverse_le`,
  `exists_abs_normalizedKolmogorovInfo_sub_reverse_le`.
- **Property 4 — Monotonicity**:
  `constInfo_le_of_sublist`, `constInfo_le_of_isPrefix`, `constInfo_le_of_isInfix`,
  `constInfo_le_of_isSuffix`, `randomInfo_le_of_sublist`, `randomInfo_le_of_isPrefix`,
  `randomInfo_le_of_isInfix`, `randomInfo_le_of_isSuffix`, `shannonPatternInfo_le_cons`,
  `shannonPatternInfo_le_of_sublist`, `markovInfo_le_of_length_le_of_markovBase_le`,
  `markovInfo_lt_cons`, `markovInfo_le_of_sublist`, `markovInfo_le_of_isPrefix`,
  `markovInfo_le_of_isInfix`, `markovInfo_le_of_isSuffix`,
  `exists_isInfix_prefixPatternComplexity_gt_add`.
- **Property 5 — Redundancy**:
  `iteratedPattern`, `iteratedPattern_def`, `iteratedPattern_zero`, `iteratedPattern_one`,
  `iteratedPattern_succ`, `iteratedPattern_nil`, `iteratedPattern_add`, `length_iteratedPattern`,
  `isPrefix_iteratedPattern`, `constInfo_iteratedPattern_eq`,
  `abs_constInfo_iteratedPattern_sub_lt_one`, `count_iteratedPattern`, `relFreq_iteratedPattern`,
  `markovBase_iteratedPattern`, `markovInfo_le_iteratedPattern`,
  `markovInfo_iteratedPattern_mono`, `markovInfo_iteratedPattern_add_le`,
  `tendsto_randomInfo_iteratedPattern_sub_atTop`, `exists_not_bounded_randomInfo_iteratedPattern`,
  `tendsto_markovInfo_iteratedPattern_sub_atTop`, `exists_not_bounded_markovInfo_iteratedPattern`,
  `prefixPatternComplexity_iteratedPattern_le`.

## Source correspondence

- **Section 5.1, Theorem 2 (Eq. 6)**: `constInfo_eq_of_length_eq`, `randomInfo_eq_of_length_eq`,
  `constInfo_le_markovInfo_of_length_eq`, `markovInfo_le_randomInfo_of_length_eq`,
  `constInfo_le_markovInfo_and_markovInfo_le_randomInfo`,
  `decisionInfo_le_prefixPatternComplexity_add`, `prefixPatternComplexity_le_decisionInfo_add`,
  `normalizedKolmogorovInfo_replicate_eq_constInfo`,
  `exists_abs_normalizedKolmogorovInfo_sub_ref_le`,
  `exists_constInfo_sub_le_normalizedKolmogorovInfo`,
  `exists_length_eq_and_le_plainPatternComplexity_bool`,
  `exists_universalInterpreter_decisionInfo_gt_randomInfo`,
  `exists_universalInterpreter_decisionInfo_gt_markovInfo`,
  `exists_normalizedKolmogorovInfo_gt_randomInfo`,
  `exists_normalizedKolmogorovInfo_gt_markovInfo`.
- **Section 5.1, Theorem 3 (Properties 1–5)**:
  - *(1) Normalization*: `constInfo_le_randomInfo`, `constInfo_le_markovInfo_and_le_randomInfo`,
    `minInfo_le_markovInfo_and_le_maxInfo`.
  - *(2) Subadditivity*: `prefixPatternComplexity_append_le`,
    `markovInfo_append_le_of_markovBase_le`, `markovInfo_append_le_of_relFreq_eq`,
    `exists_markovInfo_append_gt_add`.
  - *(3) Reversibility*: `constInfo_reverse`, `randomInfo_reverse`, `abs_markovInfo_sub_reverse`,
    `exists_abs_prefixPatternComplexity_sub_reverse_le`,
    `exists_abs_normalizedKolmogorovInfo_sub_reverse_le`.
  - *(4) Monotonicity*: `constInfo_le_of_sublist`, `constInfo_le_of_isInfix`,
    `randomInfo_le_of_sublist`, `randomInfo_le_of_isInfix`, `shannonPatternInfo_le_cons`,
    `shannonPatternInfo_le_of_sublist`, `markovInfo_le_of_length_le_of_markovBase_le`,
    `markovInfo_lt_cons`, `markovInfo_le_of_sublist`, `markovInfo_le_of_isPrefix`,
    `markovInfo_le_of_isInfix`, `markovInfo_le_of_isSuffix`,
    `exists_isInfix_prefixPatternComplexity_gt_add`.
  - *(5) Redundancy*: `iteratedPattern`, `constInfo_iteratedPattern_eq`,
    `abs_constInfo_iteratedPattern_sub_lt_one`, `relFreq_iteratedPattern`,
    `markovBase_iteratedPattern`, `markovInfo_iteratedPattern_add_le`,
    `tendsto_randomInfo_iteratedPattern_sub_atTop`, `exists_not_bounded_randomInfo_iteratedPattern`,
    `tendsto_markovInfo_iteratedPattern_sub_atTop`, `exists_not_bounded_markovInfo_iteratedPattern`,
    `prefixPatternComplexity_iteratedPattern_le`.

## Formalization notes

- **Section 5.1, Theorem 2 (Eq. 6, $I(A) \le I_K(A) \le I_{\mathrm{mark}}(A)$)**:
  In `arXiv:2501.10824v1` Section 5.1, Eq. (6) writes the pointwise inequality chain
  $I_{\mathrm{const}}(B) \le I(A) \le I_K(A) \le I_{\mathrm{mark}}(A) \le I_{\mathrm{rand}}(C)$
  before Section 5.2 introduces additive-constant normalization for Kolmogorov complexity. While
  the outer combinatorial bounds $I_{\mathrm{const}}(B) \le I_{\mathrm{mark}}(A) \le
  I_{\mathrm{rand}}(C)$ hold identically for all equal-length patterns
  (`constInfo_le_markovInfo_and_markovInfo_le_randomInfo`), universal decision length compares to
  prefix-free Kolmogorov complexity up to an additive machine constant
  (`decisionInfo_le_prefixPatternComplexity_add`, `prefixPatternComplexity_le_decisionInfo_add`),
  and $I_K$ satisfies $I_{\mathrm{const}}(A) - c \le I_K(A)$
  (`exists_constInfo_sub_le_normalizedKolmogorovInfo`) and reference-symbol invariance up to an
  additive constant (`exists_abs_normalizedKolmogorovInfo_sub_ref_le`), both an unnormalized
  universal interpreter (`exists_universalInterpreter_decisionInfo_gt_randomInfo`,
  `exists_universalInterpreter_decisionInfo_gt_markovInfo`) and normalized Kolmogorov information
  $I_K(A)$ (`exists_normalizedKolmogorovInfo_gt_randomInfo`,
  `exists_normalizedKolmogorovInfo_gt_markovInfo`, on incompressible binary patterns of length
  $2^m$) can exceed $I_{\mathrm{mark}}(A)$ and $I_{\mathrm{rand}}(A)$.
- **Section 5.1, Theorem 3(2) (Subadditivity of $I_{\mathrm{mark}}(AB) \le I_{\mathrm{mark}}(A) +
  I_{\mathrm{mark}}(B)$)**:
  The proof of subadditivity for $I_{\mathrm{mark}}$ in Section 5.1 assumes a common exponential
  base $C$ across $A$, $B$, and $AB$. When $c(AB) \le \min(c(A), c(B))$ — in particular when $A$
  and $B$ share the same empirical relative-frequency distribution — subadditivity holds
  (`markovInfo_append_le_of_markovBase_le`, `markovInfo_append_le_of_relFreq_eq`). For arbitrary
  patterns $A, B \in X^*$ with different empirical distributions, however, $I_{\mathrm{mark}}$ is
  not subadditive: on $A = [\mathrm{false}, \mathrm{false}]$ and
  $B = [\mathrm{true}, \mathrm{true}]$, $I_{\mathrm{mark}}(A) + I_{\mathrm{mark}}(B) =
  2 \log_2 3 = \log_2 9 < \log_2 31 = I_{\mathrm{mark}}(AB)$
  (`exists_markovInfo_append_gt_add`).
- **Section 5.1, Theorem 3(4) (Monotonicity of Kolmogorov complexity)**:
  While `constInfo`, `randomInfo`, `shannonPatternInfo`, and `markovInfo` are unconditionally
  monotone under subpatterns (`markovInfo_lt_cons`, `markovInfo_le_of_sublist`,
  `markovInfo_le_of_isInfix`), prefix-free Kolmogorov complexity violates subpattern monotonicity
  by arbitrarily large additive gaps (`exists_isInfix_prefixPatternComplexity_gt_add`): an
  incompressible binary string of length $m$ occurs as an infix of the concatenation of all binary
  strings of length $m$, whose complexity is $O(\log m)$.
- **Section 5.1, Theorem 3(5) (Redundancy $|I(A^r) - (I(A) + \log_2 r)| \le c$)**:
  The paper states the uniform redundancy bound $|I(A^r) - (I(A) + \log_2 r)| \le c$ across its
  information measures. It holds uniformly with $c = 1$ for `constInfo`
  (`abs_constInfo_iteratedPattern_sub_lt_one`) and in the prefix-free Kolmogorov upper form
  $K(A^r) \le K(A) + 2 \lfloor \log_2 r \rfloor + c$ (`prefixPatternComplexity_iteratedPattern_le`).
  However, for `randomInfo` ($|X| > 1$, $A \ne []$) and `markovInfo` (non-constant $A \ne []$),
  $I(A^r)$ grows linearly in $r$ while $I(A) + \log_2 r$ grows only logarithmically, so
  $I(A^r) - (I(A) + \log_2 r) \to +\infty$ (`tendsto_randomInfo_iteratedPattern_sub_atTop`,
  `exists_not_bounded_randomInfo_iteratedPattern`, `tendsto_markovInfo_iteratedPattern_sub_atTop`,
  `exists_not_bounded_markovInfo_iteratedPattern`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter Topology

namespace Papers.arxiv_2501_10824

open Computability InformationTheory

/-- Fixed-width pattern encoding `encodePattern α` is a monoid homomorphism with
respect to list concatenation. -/
@[simp, grind =] theorem encodePattern_append (α : Type*) [Fintype α] (A B : List α) :
    encodePattern α (A ++ B) = encodePattern α A ++ encodePattern α B := by
  simp [encodePattern_def]

section EqualLengthComparisonAndKolmogorov

/-- `constInfo` depends only on pattern length. -/
theorem constInfo_eq_of_length_eq {α β : Type*} {A : List α} {B : List β}
    (h : A.length = B.length) : constInfo A = constInfo B := by
  rw [constInfo_def, constInfo_def, h]

/-- `randomInfo` depends only on pattern length and the ambient alphabet `α`. -/
theorem randomInfo_eq_of_length_eq (α : Type*) [Fintype α] {A B : List α}
    (h : A.length = B.length) : randomInfo α A = randomInfo α B := by
  rw [randomInfo_def, randomInfo_def, h]

/-- Equal-length lower comparison: if `A` and `B` have the same length, then
`constInfo B ≤ markovInfo α A`. -/
theorem constInfo_le_markovInfo_of_length_eq (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (hAB : A.length = B.length) : constInfo B ≤ markovInfo α A := by
  rw [← constInfo_eq_of_length_eq hAB]
  exact constInfo_le_markovInfo α A

/-- Equal-length upper comparison: if `A` and `C` have the same length, then
`markovInfo α A ≤ randomInfo α C`. -/
theorem markovInfo_le_randomInfo_of_length_eq (α : Type*) [Fintype α] [DecidableEq α]
    {A C : List α} (hAC : A.length = C.length) : markovInfo α A ≤ randomInfo α C := by
  rw [← randomInfo_eq_of_length_eq α hAC]
  exact markovInfo_le_randomInfo α A

/-- Combinatorial outer comparison chain for equal-length patterns (`|A| = |B| = |C|`):
`constInfo B ≤ markovInfo α A ∧ markovInfo α A ≤ randomInfo α C`. -/
theorem constInfo_le_markovInfo_and_markovInfo_le_randomInfo (α : Type*) [Fintype α]
    [DecidableEq α] {A B C : List α} (hAB : A.length = B.length) (hAC : A.length = C.length) :
    constInfo B ≤ markovInfo α A ∧ markovInfo α A ≤ randomInfo α C :=
  ⟨constInfo_le_markovInfo_of_length_eq α hAB, markovInfo_le_randomInfo_of_length_eq α hAC⟩

/-- Every universal pattern interpreter `D` over a finite alphabet `α` bounds `decisionInfo D A`
above by `prefixPatternComplexity α A` up to a uniform additive machine constant. -/
theorem decisionInfo_le_prefixPatternComplexity_add (α : Type*) [Fintype α]
    {D : PatternInterpreter α} (hD : IsUniversalInterpreter α D) :
    ∃ c : ℕ, ∀ A : List α, decisionInfo D A ≤ prefixPatternComplexity α A + c := by
  have hU := isUniversalInterpreter_univPatternInterpreter α
  have hU_iff := (isUniversalInterpreter_iff α).mp hU
  obtain ⟨c, hc⟩ := hD.decisionInfo_le_of_isPrefixFree hU_iff.1 hU_iff.2.1
  refine ⟨c, fun A ↦ ?_⟩
  obtain ⟨p, hlen, hp⟩ := exists_prog_decisionInfo (hU.exists_prog A)
  have hle := hc p A hp
  rw [hlen, decisionInfo_univPatternInterpreter] at hle
  exact hle

/-- For any computable prefix-free pattern interpreter `D` over a finite alphabet `α`,
`prefixPatternComplexity α A` is bounded above by `decisionInfo D A` up to a uniform additive
machine constant on all patterns `A` in the range of `D`. -/
theorem prefixPatternComplexity_le_decisionInfo_add (α : Type*) [Fintype α]
    {D : PatternInterpreter α} (hcomp : IsComputableInterpreter α D)
    (hpf : IsPrefixFreeInterpreter D) :
    ∃ c : ℕ, ∀ A : List α, (∃ p, A ∈ D.decode p) →
      prefixPatternComplexity α A ≤ decisionInfo D A + c := by
  obtain ⟨c, hc⟩ :=
    (isUniversalInterpreter_univPatternInterpreter α).decisionInfo_le_of_isPrefixFree hcomp hpf
  refine ⟨c, fun A hex ↦ ?_⟩
  obtain ⟨p, hlen, hp⟩ := exists_prog_decisionInfo hex
  have hle := hc p A hp
  rw [hlen, decisionInfo_univPatternInterpreter] at hle
  exact hle

/-- On the reference constant pattern `List.replicate n a₀`, `normalizedKolmogorovInfo α a₀`
coincides identically with `constInfo`. -/
theorem normalizedKolmogorovInfo_replicate_eq_constInfo (α : Type*) [Fintype α] (a₀ : α) (n : ℕ) :
    normalizedKolmogorovInfo α a₀ (List.replicate n a₀) = constInfo (List.replicate n a₀) := by
  rw [normalizedKolmogorovInfo_replicate, constInfo_def, List.length_replicate]

private lemma prefixPatternComplexity_map_const_le (α : Type*) [Fintype α] (a : α) :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α (A.map fun _ ↦ a) ≤ prefixPatternComplexity α A + c := by
  refine prefixPatternComplexity_map_le_of_fin (f := fun A : List α ↦ A.map fun _ ↦ a) ?_
  have heq : (fun xs : List (Fin (Fintype.card α)) ↦
      ((xs.map (Fintype.equivFin α).symm).map fun _ ↦ a).map (Fintype.equivFin α)) =
      fun xs ↦ xs.map fun _ ↦ Fintype.equivFin α a := by
    ext xs : 1
    simp [List.map_map, Function.comp_def]
  rw [heq]
  exact (Primrec.list_map Primrec.id
    ((Primrec.const (Fintype.equivFin α a)).comp Primrec.fst).to₂).to_comp

/-- Reference-symbol invariance of `normalizedKolmogorovInfo` up to a uniform additive constant:
changing the reference constant symbol from `a₀` to `a₁` perturbs `normalizedKolmogorovInfo` by at
most a uniform constant `c ≥ 0`. -/
theorem exists_abs_normalizedKolmogorovInfo_sub_ref_le (α : Type*) [Fintype α] (a₀ a₁ : α) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : List α,
      |normalizedKolmogorovInfo α a₀ A - normalizedKolmogorovInfo α a₁ A| ≤ c := by
  obtain ⟨c₁, hc₁⟩ := prefixPatternComplexity_map_const_le α a₁
  obtain ⟨c₀, hc₀⟩ := prefixPatternComplexity_map_const_le α a₀
  refine ⟨((c₀ + c₁ : ℕ) : ℝ), Nat.cast_nonneg _, fun A ↦ ?_⟩
  have hsub : normalizedKolmogorovInfo α a₀ A - normalizedKolmogorovInfo α a₁ A =
      (prefixPatternComplexity α (List.replicate A.length a₁) : ℝ) -
        (prefixPatternComplexity α (List.replicate A.length a₀) : ℝ) := by
    rw [normalizedKolmogorovInfo_def, normalizedKolmogorovInfo_def]
    ring
  rw [hsub, abs_sub_le_iff]
  have h1 : prefixPatternComplexity α (List.replicate A.length a₁) ≤
      prefixPatternComplexity α (List.replicate A.length a₀) + c₁ := by
    simpa [List.map_replicate] using hc₁ (List.replicate A.length a₀)
  have h0 : prefixPatternComplexity α (List.replicate A.length a₀) ≤
      prefixPatternComplexity α (List.replicate A.length a₁) + c₀ := by
    simpa [List.map_replicate] using hc₀ (List.replicate A.length a₁)
  have h1' : (prefixPatternComplexity α (List.replicate A.length a₁) : ℝ) ≤
      (prefixPatternComplexity α (List.replicate A.length a₀) : ℝ) + (c₁ : ℝ) := by
    exact_mod_cast h1
  have h0' : (prefixPatternComplexity α (List.replicate A.length a₀) : ℝ) ≤
      (prefixPatternComplexity α (List.replicate A.length a₁) : ℝ) + (c₀ : ℝ) := by
    exact_mod_cast h0
  push_cast
  have hc0_nonneg : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg c₀
  have hc1_nonneg : (0 : ℝ) ≤ (c₁ : ℝ) := Nat.cast_nonneg c₁
  exact ⟨by linarith, by linarith⟩

/-- Lower comparison between `constInfo` and `normalizedKolmogorovInfo` up to a uniform additive
machine constant: there exists `c ≥ 0` such that `constInfo A - c ≤ normalizedKolmogorovInfo α a₀ A`
for every pattern `A : List α`. -/
theorem exists_constInfo_sub_le_normalizedKolmogorovInfo (α : Type*) [Fintype α] (a₀ : α) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : List α,
      constInfo A - c ≤ normalizedKolmogorovInfo α a₀ A := by
  obtain ⟨c, hc⟩ := prefixPatternComplexity_map_const_le α a₀
  refine ⟨(c : ℝ), Nat.cast_nonneg c, fun A ↦ ?_⟩
  have hrep : A.map (fun _ ↦ a₀) = List.replicate A.length a₀ := by
    rw [List.map_const']
  have hle : prefixPatternComplexity α (List.replicate A.length a₀) ≤
      prefixPatternComplexity α A + c := by
    rw [← hrep]
    exact hc A
  have hle' : (prefixPatternComplexity α (List.replicate A.length a₀) : ℝ) ≤
      (prefixPatternComplexity α A : ℝ) + (c : ℝ) := by exact_mod_cast hle
  rw [normalizedKolmogorovInfo_def, constInfo_def]
  linarith

/-- For every length `n : ℕ`, there exists a binary pattern `A : List Bool` of length `n` that is
incompressible with respect to `plainPatternComplexity Bool`
(`n ≤ plainPatternComplexity Bool A`). -/
theorem exists_length_eq_and_le_plainPatternComplexity_bool (n : ℕ) :
    ∃ A : List Bool, A.length = n ∧ n ≤ plainPatternComplexity Bool A := by
  obtain ⟨bs, hlen, hcomp⟩ := exists_length_eq_and_le_plainComplexity n
  obtain ⟨A, hA⟩ := surjective_encodePattern_bool bs
  refine ⟨A, ?_, ?_⟩
  · have henc := length_encodePattern Bool A
    rw [hA, symbolBitWidth_bool, mul_one] at henc
    exact henc.symm.trans hlen
  · rw [plainPatternComplexity_def, hA]
    exact hcomp

/-- Counterexample witnessing that without machine-constant normalization, a universal pattern
interpreter `D` over `Bool` can have `randomInfo Bool [false] < decisionInfo D [false]`. -/
theorem exists_universalInterpreter_decisionInfo_gt_randomInfo :
    ∃ D : PatternInterpreter Bool,
      IsUniversalInterpreter Bool D ∧
        randomInfo Bool [false] < (decisionInfo D [false] : ℝ) := by
  let stripPrefix : List Bool → Option (List Bool) :=
    fun p ↦ if p.take 2 = [true, true] then some (p.drop 2) else none
  have hprim_strip : Primrec stripPrefix :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.list_take.comp (Primrec.const 2) Primrec.id)
        (Primrec.const [true, true]))
      (Primrec.option_some.comp (Primrec.list_drop.comp (Primrec.const 2) Primrec.id))
      (Primrec.const none)
  let D : PatternInterpreter Bool :=
    ⟨fun p ↦ (Part.ofOption (stripPrefix p)).bind fun q ↦
      (univPatternInterpreter Bool).decode q⟩
  have hD_mem : ∀ {p A : List Bool},
      A ∈ D.decode p ↔
        p.take 2 = [true, true] ∧ A ∈ (univPatternInterpreter Bool).decode (p.drop 2) := by
    intro p A
    dsimp only [D]
    rw [Part.mem_bind_iff]
    simp only [Part.mem_ofOption, Option.mem_def, stripPrefix]
    by_cases ht : p.take 2 = [true, true] <;> simp [ht]
  have hU := isUniversalInterpreter_univPatternInterpreter Bool
  have hU_iff := (isUniversalInterpreter_iff Bool).mp hU
  have hD_comp : IsComputableInterpreter Bool D := by
    rw [isComputableInterpreter_iff]
    have hmap : (fun p : List Bool ↦ (D.decode p).map (encodePattern Bool)) =
        fun p : List Bool ↦
          (Part.ofOption (stripPrefix p)).bind fun q ↦
            ((univPatternInterpreter Bool).decode q).map (encodePattern Bool) := by
      ext p w
      rw [Part.mem_map_iff, Part.mem_bind_iff]
      simp only [Part.mem_ofOption, Part.mem_map_iff, Option.mem_def, hD_mem, stripPrefix]
      by_cases ht : p.take 2 = [true, true] <;> simp [ht]
    rw [hmap]
    exact Partrec.bind hprim_strip.to_comp.ofOption
      (((isComputableInterpreter_iff Bool).mp hU_iff.1).comp Computable.snd)
  have hD_pf : IsPrefixFreeInterpreter D := by
    rw [isPrefixFreeInterpreter_iff]
    intro p₁ hp₁ p₂ hp₂ hpref
    rcases Part.dom_iff_mem.mp hp₁ with ⟨A₁, hA₁⟩
    rcases Part.dom_iff_mem.mp hp₂ with ⟨A₂, hA₂⟩
    rcases hD_mem.mp hA₁ with ⟨ht₁, hmem₁⟩
    rcases hD_mem.mp hA₂ with ⟨ht₂, hmem₂⟩
    have hp₁_eq : p₁ = [true, true] ++ p₁.drop 2 := by
      rw [← ht₁, List.take_append_drop]
    have hp₂_eq : p₂ = [true, true] ++ p₂.drop 2 := by
      rw [← ht₂, List.take_append_drop]
    rw [hp₁_eq, hp₂_eq, List.prefix_append_right_inj] at hpref
    have hdom₁ : ((univPatternInterpreter Bool).decode (p₁.drop 2)).Dom :=
      Part.dom_iff_mem.mpr ⟨A₁, hmem₁⟩
    have hdom₂ : ((univPatternInterpreter Bool).decode (p₂.drop 2)).Dom :=
      Part.dom_iff_mem.mpr ⟨A₂, hmem₂⟩
    have hq_eq : p₁.drop 2 = p₂.drop 2 :=
      (isPrefixFreeInterpreter_iff.mp hU_iff.2.1) (p₁.drop 2) hdom₁ (p₂.drop 2) hdom₂ hpref
    rw [hp₁_eq, hp₂_eq, hq_eq]
  have hD_univ : IsUniversalInterpreter Bool D := by
    rw [isUniversalInterpreter_iff]
    refine ⟨hD_comp, hD_pf, fun D' hD'_comp hD'_pf ↦ ?_⟩
    obtain ⟨π, hπ⟩ := hU_iff.2.2 D' hD'_comp hD'_pf
    refine ⟨[true, true] ++ π, fun p ↦ ?_⟩
    ext A
    rw [hD_mem]
    have ht : (([true, true] ++ π) ++ p).take 2 = [true, true] := by simp
    have hd : (([true, true] ++ π) ++ p).drop 2 = π ++ p := by simp
    rw [ht, hd, hπ p]
    simp
  refine ⟨D, hD_univ, ?_⟩
  obtain ⟨p, hlen, hp⟩ := exists_prog_decisionInfo (hD_univ.exists_prog [false])
  have hp_len : 2 ≤ decisionInfo D [false] := by
    rw [← hlen]
    rcases hD_mem.mp hp with ⟨ht, _⟩
    have htake_len : (p.take 2).length = 2 := by rw [ht]; rfl
    rw [List.length_take] at htake_len
    omega
  have hrand : randomInfo Bool [false] = Real.logb 2 3 := by
    rw [randomInfo_def]
    norm_num [Finset.sum_range_succ]
  have h34 : Real.logb 2 3 < Real.logb 2 4 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h2_le : (2 : ℝ) ≤ (decisionInfo D [false] : ℝ) := by exact_mod_cast hp_len
  linarith

/-- Counterexample witnessing that without machine-constant normalization, a universal pattern
interpreter `D` over `Bool` can have `markovInfo Bool [false] < decisionInfo D [false]`. -/
theorem exists_universalInterpreter_decisionInfo_gt_markovInfo :
    ∃ D : PatternInterpreter Bool,
      IsUniversalInterpreter Bool D ∧
        markovInfo Bool [false] < (decisionInfo D [false] : ℝ) := by
  obtain ⟨D, hD, hgt⟩ := exists_universalInterpreter_decisionInfo_gt_randomInfo
  exact ⟨D, hD, (markovInfo_le_randomInfo Bool [false]).trans_lt hgt⟩

private lemma three_mul_add_twentyone_lt_two_pow (k : ℕ) : 3 * k + 21 < 2 ^ (k + 10) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 10) = 2 ^ (k + 10) + 2 ^ (k + 10) := by
      rw [show k + 1 + 10 = (k + 10) + 1 by omega, pow_succ, mul_two]
    omega

private lemma encodePattern_replicate (α : Type*) [Fintype α] (n : ℕ) (a : α) :
    encodePattern α (List.replicate n a) = (List.replicate n (encodePattern α [a])).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, show a :: List.replicate n a = [a] ++ List.replicate n a from rfl,
      encodePattern_append, ih, List.replicate_succ, List.flatten_cons]

/-- Counterexample witnessing that even after additive-constant normalization, normalized
Kolmogorov information `normalizedKolmogorovInfo Bool false` can strictly exceed `randomInfo Bool`
on an incompressible binary pattern of length `2 ^ m`. -/
theorem exists_normalizedKolmogorovInfo_gt_randomInfo :
    ∃ A : List Bool, randomInfo Bool A < normalizedKolmogorovInfo Bool false A := by
  let b0 : List Bool := encodePattern Bool [false]
  let g : List Bool → List Bool := fun s ↦ ((List.range (2 ^ s.length)).map fun _ ↦ b0).flatten
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hg_prim : Primrec g :=
    Primrec.list_flatten.comp
      (Primrec.list_map
        (Primrec.list_range.comp (hpow.comp (Primrec.const 2) Primrec.list_length))
        ((Primrec.const b0).comp Primrec.fst).to₂)
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hg_prim.to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  set c : ℕ := c₁ + c₂
  set m : ℕ := 2 ^ (c + 10)
  have hrep_le : prefixPatternComplexity Bool (List.replicate (2 ^ m) false) ≤
      2 * Nat.log2 m + c := by
    have hgm : g (natAsString m) = encodePattern Bool (List.replicate (2 ^ m) false) := by
      dsimp only [g, b0]
      rw [length_natAsString, List.map_const', List.length_range, encodePattern_replicate]
    rw [prefixPatternComplexity_def, ← hgm]
    have h1 := hc₁ (natAsString m)
    rw [← prefixComplexityNat_def] at h1
    have h2 := hc₂ m
    omega
  obtain ⟨bs, hbs_len, hbs_comp⟩ := exists_length_eq_and_le_prefixComplexity (2 ^ m)
  obtain ⟨A, hA_enc⟩ := surjective_encodePattern_bool bs
  have hA_len : A.length = 2 ^ m := by
    have henc := length_encodePattern Bool A
    rw [hA_enc, symbolBitWidth_bool, mul_one] at henc
    exact henc.symm.trans hbs_len
  have hA_comp : 2 ^ m ≤ prefixPatternComplexity Bool A := by
    rw [prefixPatternComplexity_def, hA_enc]
    exact hbs_comp
  refine ⟨A, ?_⟩
  have hrand_lt : randomInfo Bool A < (2 ^ m : ℝ) + 1 := by
    have hlt := randomInfo_lt_mul_logb_card_add Bool (by decide) A
    rw [hA_len, Fintype.card_bool] at hlt
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hratio : Real.logb 2 ((2 : ℝ) / ((2 : ℝ) - 1)) = 1 := by
      norm_num [hlog2]
    push_cast at hlt
    rw [hlog2, mul_one, hratio] at hlt
    exact hlt
  have hconst_gt : (m : ℝ) < Real.logb 2 ((A.length : ℝ) + 1) := by
    rw [hA_len]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlt : Real.logb 2 ((2 : ℝ) ^ m) < Real.logb 2 (((2 ^ m : ℕ) : ℝ) + 1) :=
      Real.logb_lt_logb (by norm_num) hpow_pos (by push_cast; linarith)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlt
    exact hlt
  have hnat_ineq : 2 * Nat.log2 m + c + 1 < m := by
    dsimp only [m]
    rw [Nat.log2_two_pow]
    have h := three_mul_add_twentyone_lt_two_pow c
    omega
  have hcomp_real : ((2 ^ m : ℕ) : ℝ) ≤ (prefixPatternComplexity Bool A : ℝ) := by
    exact_mod_cast hA_comp
  have hrep_real : (prefixPatternComplexity Bool (List.replicate A.length false) : ℝ) ≤
      ((2 * Nat.log2 m + c : ℕ) : ℝ) := by
    rw [hA_len]
    exact_mod_cast hrep_le
  have hnat_real : ((2 * Nat.log2 m + c : ℕ) : ℝ) + 1 < (m : ℝ) := by
    exact_mod_cast hnat_ineq
  rw [normalizedKolmogorovInfo_def]
  push_cast at hcomp_real
  linarith

/-- Counterexample witnessing that normalized Kolmogorov information
`normalizedKolmogorovInfo Bool false` can strictly exceed `markovInfo Bool`. -/
theorem exists_normalizedKolmogorovInfo_gt_markovInfo :
    ∃ A : List Bool, markovInfo Bool A < normalizedKolmogorovInfo Bool false A := by
  obtain ⟨A, hA⟩ := exists_normalizedKolmogorovInfo_gt_randomInfo
  exact ⟨A, (markovInfo_le_randomInfo Bool A).trans_lt hA⟩

end EqualLengthComparisonAndKolmogorov

section Property1Normalization

/-- Normalization bound between `constInfo` and `randomInfo` over any nonempty finite alphabet
`α`: `constInfo A ≤ randomInfo α A`. -/
theorem constInfo_le_randomInfo (α : Type*) [Fintype α] [Nonempty α] (A : List α) :
    constInfo A ≤ randomInfo α A := by
  rw [← minInfo_def, ← maxInfo_def]
  exact minInfo_le_maxInfo A

/-- Normalization property for `constInfo` over a nonempty finite alphabet `α`:
`constInfo A ≤ constInfo A ∧ constInfo A ≤ randomInfo α A`. -/
theorem constInfo_le_constInfo_and_le_randomInfo (α : Type*) [Fintype α] [Nonempty α]
    (A : List α) : constInfo A ≤ constInfo A ∧ constInfo A ≤ randomInfo α A :=
  ⟨le_rfl, constInfo_le_randomInfo α A⟩

/-- Normalization property for `randomInfo` over a nonempty finite alphabet `α`:
`constInfo A ≤ randomInfo α A ∧ randomInfo α A ≤ randomInfo α A`. -/
theorem constInfo_le_randomInfo_and_le_randomInfo (α : Type*) [Fintype α] [Nonempty α]
    (A : List α) : constInfo A ≤ randomInfo α A ∧ randomInfo α A ≤ randomInfo α A :=
  ⟨constInfo_le_randomInfo α A, le_rfl⟩

/-- Normalization property for `markovInfo`:
`constInfo A ≤ markovInfo α A ∧ markovInfo α A ≤ randomInfo α A`. -/
theorem constInfo_le_markovInfo_and_le_randomInfo (α : Type*) [Fintype α] [DecidableEq α]
    (A : List α) : constInfo A ≤ markovInfo α A ∧ markovInfo α A ≤ randomInfo α A :=
  ⟨constInfo_le_markovInfo α A, markovInfo_le_randomInfo α A⟩

/-- Normalization property for `markovInfo` stated in terms of `minInfo` and `maxInfo`:
`minInfo A ≤ markovInfo α A ∧ markovInfo α A ≤ maxInfo α A`. -/
theorem minInfo_le_markovInfo_and_le_maxInfo (α : Type*) [Fintype α] [DecidableEq α]
    (A : List α) : minInfo A ≤ markovInfo α A ∧ markovInfo α A ≤ maxInfo α A := by
  rw [minInfo_def, maxInfo_def]
  exact constInfo_le_markovInfo_and_le_randomInfo α A

end Property1Normalization

section Property2Subadditivity

/-- Subadditivity of prefix-free pattern Kolmogorov complexity under pattern concatenation up to a
uniform additive machine constant: there exists `c : ℕ` such that
`prefixPatternComplexity α (A ++ B) ≤ prefixPatternComplexity α A + prefixPatternComplexity α B + c`
for all `A B : List α`. -/
theorem prefixPatternComplexity_append_le (α : Type*) [Fintype α] :
    ∃ c : ℕ, ∀ A B : List α,
      prefixPatternComplexity α (A ++ B) ≤
        prefixPatternComplexity α A + prefixPatternComplexity α B + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_append_le
  refine ⟨c, fun A B ↦ ?_⟩
  rw [prefixPatternComplexity_def, prefixPatternComplexity_def, prefixPatternComplexity_def,
    encodePattern_append]
  exact hc (encodePattern α A) (encodePattern α B)

private lemma sum_range_add_le_mul_sum_range_real (c : ℝ) (hc : 0 ≤ c) (n m : ℕ) :
    ∑ i ∈ Finset.range (n + m + 1), c ^ i ≤
      (∑ i ∈ Finset.range (n + 1), c ^ i) * (∑ j ∈ Finset.range (m + 1), c ^ j) := by
  induction m with
  | zero => simp
  | succ m' ihm =>
    have hsplit : ∑ i ∈ Finset.range (n + (m' + 1) + 1), c ^ i =
        (∑ i ∈ Finset.range (n + m' + 1), c ^ i) + c ^ (n + m' + 1) := by
      rw [show n + (m' + 1) + 1 = (n + m' + 1) + 1 by omega, Finset.sum_range_succ]
    have hcn : c ^ n ≤ ∑ i ∈ Finset.range (n + 1), c ^ i :=
      Finset.single_le_sum (f := fun i : ℕ ↦ c ^ i) (fun _ _ ↦ pow_nonneg hc _)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hc_pow : c ^ (n + m' + 1) ≤ (∑ i ∈ Finset.range (n + 1), c ^ i) * c ^ (m' + 1) := by
      rw [show n + m' + 1 = n + (m' + 1) by omega, pow_add]
      exact mul_le_mul_of_nonneg_right hcn (pow_nonneg hc _)
    rw [hsplit, Finset.sum_range_succ (fun j ↦ c ^ j) (m' + 1), mul_add]
    exact add_le_add ihm hc_pow

private lemma one_le_sum_pow_of_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), c ^ i := by
  simpa using Finset.single_le_sum (f := fun i : ℕ ↦ c ^ i) (fun _ _ ↦ pow_nonneg hc _)
    (Finset.mem_range.mpr (Nat.succ_pos n))

/-- Subadditivity of `markovInfo` under pattern concatenation whenever the combined exponential
base satisfies `markovBase α (A ++ B) ≤ markovBase α A` and
`markovBase α (A ++ B) ≤ markovBase α B`. -/
theorem markovInfo_append_le_of_markovBase_le (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (hA : markovBase α (A ++ B) ≤ markovBase α A)
    (hB : markovBase α (A ++ B) ≤ markovBase α B) :
    markovInfo α (A ++ B) ≤ markovInfo α A + markovInfo α B := by
  rw [markovInfo_eq_logb_sum_markovBase_pow, markovInfo_eq_logb_sum_markovBase_pow,
    markovInfo_eq_logb_sum_markovBase_pow, List.length_append]
  have hcAB : 0 ≤ markovBase α (A ++ B) := (markovBase_pos α (A ++ B)).le
  have hcA : 0 ≤ markovBase α A := (markovBase_pos α A).le
  have hcB : 0 ≤ markovBase α B := (markovBase_pos α B).le
  have hSA_pos : 0 < ∑ i ∈ Finset.range (A.length + 1), (markovBase α A) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_pow_of_nonneg hcA A.length)
  have hSB_pos : 0 < ∑ j ∈ Finset.range (B.length + 1), (markovBase α B) ^ j :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_pow_of_nonneg hcB B.length)
  have hSAB_pos : 0 < ∑ i ∈ Finset.range (A.length + B.length + 1), (markovBase α (A ++ B)) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_pow_of_nonneg hcAB (A.length + B.length))
  rw [← Real.logb_mul hSA_pos.ne' hSB_pos.ne']
  refine Real.logb_le_logb_of_le (by norm_num) hSAB_pos ?_
  calc
    ∑ i ∈ Finset.range (A.length + B.length + 1), (markovBase α (A ++ B)) ^ i
        ≤ (∑ i ∈ Finset.range (A.length + 1), (markovBase α (A ++ B)) ^ i) *
            (∑ j ∈ Finset.range (B.length + 1), (markovBase α (A ++ B)) ^ j) :=
      sum_range_add_le_mul_sum_range_real (markovBase α (A ++ B)) hcAB A.length B.length
    _ ≤ (∑ i ∈ Finset.range (A.length + 1), (markovBase α A) ^ i) *
          (∑ j ∈ Finset.range (B.length + 1), (markovBase α B) ^ j) :=
      mul_le_mul (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hcAB hA i)
        (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hcAB hB j)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hcAB _) hSA_pos.le

/-- If two nonempty patterns `A` and `B` have identical relative frequencies for every symbol, then
`A ++ B` has the same relative frequencies as `A`. -/
theorem relFreq_append_eq_of_relFreq_eq {α : Type*} [DecidableEq α] {A B : List α}
    (hA : A ≠ []) (hB : B ≠ []) (hfreq : ∀ x : α, relFreq A x = relFreq B x) (x : α) :
    relFreq (A ++ B) x = relFreq A x := by
  have hA_len : (A.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hA).ne'
  have hB_len : (B.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hB).ne'
  have hAB_len : (A.length : ℝ) + (B.length : ℝ) ≠ 0 :=
    (add_pos (Nat.cast_pos.mpr (List.length_pos_iff.mpr hA))
      (Nat.cast_pos.mpr (List.length_pos_iff.mpr hB))).ne'
  have hAx : (A.count x : ℝ) = relFreq A x * (A.length : ℝ) := by
    rw [relFreq_def, div_mul_cancel₀ _ hA_len]
  have hBx : (B.count x : ℝ) = relFreq A x * (B.length : ℝ) := by
    rw [hfreq x, relFreq_def, div_mul_cancel₀ _ hB_len]
  rw [relFreq_def, List.count_append, List.length_append, Nat.cast_add, Nat.cast_add,
    hAx, hBx, ← mul_add, mul_div_cancel_right₀ _ hAB_len]

/-- Two patterns with identical relative-frequency distributions have equal `markovBase`. -/
theorem markovBase_eq_of_relFreq_eq (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (hfreq : ∀ x : α, relFreq A x = relFreq B x) :
    markovBase α A = markovBase α B := by
  simp only [markovBase_def, hfreq]

/-- If two nonempty patterns `A` and `B` have identical relative-frequency distributions, then
`markovBase α (A ++ B) = markovBase α A`. -/
theorem markovBase_append_eq_of_relFreq_eq (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (hA : A ≠ []) (hB : B ≠ [])
    (hfreq : ∀ x : α, relFreq A x = relFreq B x) :
    markovBase α (A ++ B) = markovBase α A := by
  simp only [markovBase_def, relFreq_append_eq_of_relFreq_eq hA hB hfreq]

/-- Subadditivity of `markovInfo` under concatenation of patterns sharing the same empirical
relative-frequency distribution: `markovInfo α (A ++ B) ≤ markovInfo α A + markovInfo α B`. -/
theorem markovInfo_append_le_of_relFreq_eq (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (hfreq : ∀ x : α, relFreq A x = relFreq B x) :
    markovInfo α (A ++ B) ≤ markovInfo α A + markovInfo α B := by
  by_cases hA : A = []
  · subst hA; simp
  · by_cases hB : B = []
    · subst hB; simp
    · have hbaseA : markovBase α (A ++ B) = markovBase α A :=
        markovBase_append_eq_of_relFreq_eq α hA hB hfreq
      have hbaseB : markovBase α (A ++ B) = markovBase α B :=
        hbaseA.trans (markovBase_eq_of_relFreq_eq α hfreq)
      exact markovInfo_append_le_of_markovBase_le α hbaseA.le hbaseB.le

/-- Counterexample witnessing that for patterns `A, B` with different empirical distributions,
`markovInfo` can violate subadditivity: on `A = [false, false]` and `B = [true, true]`,
`markovInfo Bool A + markovInfo Bool B = Real.logb 2 9 < Real.logb 2 31 = markovInfo Bool (A ++ B)`.
-/
theorem exists_markovInfo_append_gt_add :
    ∃ A B : List Bool,
      markovInfo Bool A + markovInfo Bool B < markovInfo Bool (A ++ B) := by
  refine ⟨[false, false], [true, true], ?_⟩
  have hrepF : ([false, false] : List Bool) = List.replicate 2 false := rfl
  have hrepT : ([true, true] : List Bool) = List.replicate 2 true := rfl
  have hA : markovInfo Bool [false, false] = Real.logb 2 3 := by
    rw [hrepF,
      markovInfo_eq_constInfo_of_isConstantPattern Bool (isConstantPattern_replicate 2 false),
      constInfo_def]
    norm_num
  have hB : markovInfo Bool [true, true] = Real.logb 2 3 := by
    rw [hrepT,
      markovInfo_eq_constInfo_of_isConstantPattern Bool (isConstantPattern_replicate 2 true),
      constInfo_def]
    norm_num
  have hunif : ∀ x : Bool,
      relFreq ([false, false] ++ [true, true]) x = (Fintype.card Bool : ℝ)⁻¹ := by
    intro x
    cases x <;> norm_num [relFreq_def]
  have hAB : markovInfo Bool ([false, false] ++ [true, true]) = Real.logb 2 31 := by
    rw [markovInfo_eq_randomInfo_of_uniform Bool hunif, randomInfo_def]
    norm_num [Finset.sum_range_succ]
  rw [hA, hB, hAB, ← Real.logb_mul (by norm_num) (by norm_num)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end Property2Subadditivity

section Property3Reversibility

/-- Constant-pattern information is invariant under pattern reversal. -/
@[simp, grind =] theorem constInfo_reverse {α : Type*} (A : List α) :
    constInfo A.reverse = constInfo A := by
  simp [constInfo_def]

/-- Random-pattern information is invariant under pattern reversal. -/
@[simp, grind =] theorem randomInfo_reverse (α : Type*) [Fintype α] (A : List α) :
    randomInfo α A.reverse = randomInfo α A := by
  simp [randomInfo_def]

/-- Minimum pattern information is invariant under pattern reversal. -/
@[simp, grind =] theorem minInfo_reverse {α : Type*} (A : List α) :
    minInfo A.reverse = minInfo A := by
  simp [minInfo_def]

/-- Maximum pattern information is invariant under pattern reversal. -/
@[simp, grind =] theorem maxInfo_reverse (α : Type*) [Fintype α] (A : List α) :
    maxInfo α A.reverse = maxInfo α A := by
  simp [maxInfo_def]

/-- Exact reversibility (`c = 0`) for `constInfo`: `|constInfo A - constInfo A.reverse| = 0`. -/
theorem abs_constInfo_sub_reverse {α : Type*} (A : List α) :
    |constInfo A - constInfo A.reverse| = 0 := by
  simp

/-- Exact reversibility (`c = 0`) for `randomInfo`:
`|randomInfo α A - randomInfo α A.reverse| = 0`. -/
theorem abs_randomInfo_sub_reverse (α : Type*) [Fintype α] (A : List α) :
    |randomInfo α A - randomInfo α A.reverse| = 0 := by
  simp

/-- Exact reversibility (`c = 0`) for `markovInfo`:
`|markovInfo α A - markovInfo α A.reverse| = 0`. -/
theorem abs_markovInfo_sub_reverse (α : Type*) [Fintype α] [DecidableEq α] (A : List α) :
    |markovInfo α A - markovInfo α A.reverse| = 0 := by
  simp

/-- Pattern reversal increases `prefixPatternComplexity α` by at most a uniform additive machine
constant `c : ℕ`. -/
theorem prefixPatternComplexity_reverse_le (α : Type*) [Fintype α] :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α A.reverse ≤ prefixPatternComplexity α A + c := by
  refine prefixPatternComplexity_map_le_of_fin (f := List.reverse) ?_
  have heq : (fun xs : List (Fin (Fintype.card α)) ↦
      (xs.map (Fintype.equivFin α).symm).reverse.map (Fintype.equivFin α)) =
      List.reverse := by
    ext xs : 1
    simp [← List.map_reverse]
  rw [heq]
  exact Primrec.list_reverse.to_comp

/-- Reversibility property for prefix-free Kolmogorov pattern complexity: there exists a uniform
nonnegative constant `c : ℝ` such that
`|(prefixPatternComplexity α A : ℝ) - (prefixPatternComplexity α A.reverse : ℝ)| ≤ c`
for every pattern `A : List α`. -/
theorem exists_abs_prefixPatternComplexity_sub_reverse_le (α : Type*) [Fintype α] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : List α,
      |(prefixPatternComplexity α A : ℝ) - (prefixPatternComplexity α A.reverse : ℝ)| ≤ c := by
  obtain ⟨c, hc⟩ := prefixPatternComplexity_reverse_le α
  refine ⟨(c : ℝ), Nat.cast_nonneg c, fun A ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have h1 : prefixPatternComplexity α A ≤ prefixPatternComplexity α A.reverse + c := by
      simpa using hc A.reverse
    have h1' : (prefixPatternComplexity α A : ℝ) ≤
        (prefixPatternComplexity α A.reverse : ℝ) + (c : ℝ) := by exact_mod_cast h1
    linarith
  · have h2 : prefixPatternComplexity α A.reverse ≤ prefixPatternComplexity α A + c := hc A
    have h2' : (prefixPatternComplexity α A.reverse : ℝ) ≤
        (prefixPatternComplexity α A : ℝ) + (c : ℝ) := by exact_mod_cast h2
    linarith

/-- Reversibility property for normalized Kolmogorov pattern information
`normalizedKolmogorovInfo α a₀`: there exists a uniform nonnegative constant `c : ℝ` such that
`|normalizedKolmogorovInfo α a₀ A - normalizedKolmogorovInfo α a₀ A.reverse| ≤ c`
for every pattern `A : List α`. -/
theorem exists_abs_normalizedKolmogorovInfo_sub_reverse_le (α : Type*) [Fintype α] (a₀ : α) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : List α,
      |normalizedKolmogorovInfo α a₀ A - normalizedKolmogorovInfo α a₀ A.reverse| ≤ c := by
  obtain ⟨c, hc0, hc⟩ := exists_abs_prefixPatternComplexity_sub_reverse_le α
  refine ⟨c, hc0, fun A ↦ ?_⟩
  have hsub : normalizedKolmogorovInfo α a₀ A - normalizedKolmogorovInfo α a₀ A.reverse =
      (prefixPatternComplexity α A : ℝ) - (prefixPatternComplexity α A.reverse : ℝ) := by
    rw [normalizedKolmogorovInfo_def, normalizedKolmogorovInfo_def, List.length_reverse]
    ring
  rw [hsub]
  exact hc A

end Property3Reversibility

section Property4Monotonicity

/-- Monotonicity of `constInfo` under sublists (`A.Sublist B`). -/
theorem constInfo_le_of_sublist {α : Type*} {A B : List α} (h : A.Sublist B) :
    constInfo A ≤ constInfo B :=
  constInfo_mono_length h.length_le

/-- Monotonicity of `constInfo` under prefixes (`A <+: B`). -/
theorem constInfo_le_of_isPrefix {α : Type*} {A B : List α} (h : A <+: B) :
    constInfo A ≤ constInfo B :=
  constInfo_le_of_sublist h.sublist

/-- Monotonicity of `constInfo` under contiguous subpatterns / infixes (`A <:+: B`). -/
theorem constInfo_le_of_isInfix {α : Type*} {A B : List α} (h : A <:+: B) :
    constInfo A ≤ constInfo B :=
  constInfo_le_of_sublist h.sublist

/-- Monotonicity of `constInfo` under suffixes (`A <:+ B`). -/
theorem constInfo_le_of_isSuffix {α : Type*} {A B : List α} (h : A <:+ B) :
    constInfo A ≤ constInfo B :=
  constInfo_le_of_sublist h.sublist

/-- Monotonicity of `randomInfo` under sublists (`A.Sublist B`). -/
theorem randomInfo_le_of_sublist (α : Type*) [Fintype α] {A B : List α} (h : A.Sublist B) :
    randomInfo α A ≤ randomInfo α B :=
  randomInfo_mono_length α h.length_le

/-- Monotonicity of `randomInfo` under prefixes (`A <+: B`). -/
theorem randomInfo_le_of_isPrefix (α : Type*) [Fintype α] {A B : List α} (h : A <+: B) :
    randomInfo α A ≤ randomInfo α B :=
  randomInfo_le_of_sublist α h.sublist

/-- Monotonicity of `randomInfo` under contiguous subpatterns / infixes (`A <:+: B`). -/
theorem randomInfo_le_of_isInfix (α : Type*) [Fintype α] {A B : List α} (h : A <:+: B) :
    randomInfo α A ≤ randomInfo α B :=
  randomInfo_le_of_sublist α h.sublist

/-- Monotonicity of `randomInfo` under suffixes (`A <:+ B`). -/
theorem randomInfo_le_of_isSuffix (α : Type*) [Fintype α] {A B : List α} (h : A <:+ B) :
    randomInfo α A ≤ randomInfo α B :=
  randomInfo_le_of_sublist α h.sublist

private lemma sum_count_eq_length_local {α : Type*} [Fintype α] [DecidableEq α] (A : List α) :
    ∑ x : α, A.count x = A.length := by
  induction A with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons, ih, beq_iff_eq]
    have h1 : (∑ x : α, if a = x then 1 else 0) = 1 := by simp
    omega

private lemma shannonPatternInfo_eq_mul_log_sub_sum (α : Type*) [Fintype α] [DecidableEq α]
    (A : List α) :
    shannonPatternInfo α A =
      ((A.length : ℝ) * Real.log (A.length : ℝ) -
        ∑ x : α, (A.count x : ℝ) * Real.log (A.count x : ℝ)) / Real.log 2 := by
  by_cases hA : A = []
  · subst hA
    simp
  · rw [shannonPatternInfo_eq_sum]
    have hlen_pos : (0 : ℝ) < (A.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hA)
    have hsum_count : (∑ x : α, (A.count x : ℝ)) = (A.length : ℝ) := by
      exact_mod_cast sum_count_eq_length_local A
    have hterm : ∀ x : α, -(A.count x : ℝ) * Real.logb 2 (relFreq A x) =
        ((A.count x : ℝ) * Real.log (A.length : ℝ) -
          (A.count x : ℝ) * Real.log (A.count x : ℝ)) / Real.log 2 := fun x ↦ by
      by_cases hcx : A.count x = 0
      · simp [hcx]
      · have hcx_pos : (0 : ℝ) < (A.count x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcx)
        rw [relFreq_def, Real.logb, Real.log_div hcx_pos.ne' hlen_pos.ne']
        ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_count]

private lemma mul_log_succ_sub_mono {k n : ℕ} (hkn : k ≤ n) :
    ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · exact le_rfl
  · set h : ℝ → ℝ := fun t ↦ t * Real.log t
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h := Real.convexOn_mul_log
    have hd_pos : (0 : ℝ) < ((n : ℝ) + 1) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    set d : ℝ := ((n : ℝ) + 1) - (k : ℝ)
    set w₁ : ℝ := ((n : ℝ) - (k : ℝ)) / d
    set w₂ : ℝ := 1 / d
    have hw₁_nonneg : 0 ≤ w₁ := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      exact div_nonneg (by linarith) hd_pos.le
    have hw₂_nonneg : 0 ≤ w₂ := div_nonneg zero_le_one hd_pos.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      rw [← add_div, show (n : ℝ) - (k : ℝ) + 1 = d by dsimp only [d]; ring, div_self hd_pos.ne']
    have hw_sum' : w₂ + w₁ = 1 := by linarith
    have hk_mem : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg k
    have hn1_mem : (n : ℝ) + 1 ∈ Set.Ici (0 : ℝ) :=
      show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hcomb1 : w₁ * (k : ℝ) + w₂ * ((n : ℝ) + 1) = (k : ℝ) + 1 := by
      dsimp only [w₁, w₂]
      field_simp [hd_ne]
      dsimp only [d]
      ring
    have hcomb2 : w₂ * (k : ℝ) + w₁ * ((n : ℝ) + 1) = (n : ℝ) := by
      dsimp only [w₁, w₂]
      field_simp [hd_ne]
      dsimp only [d]
      ring
    have h1 : h ((k : ℝ) + 1) ≤ w₁ * h (k : ℝ) + w₂ * h ((n : ℝ) + 1) := by
      simpa [hcomb1, smul_eq_mul] using
        hconv.2 hk_mem hn1_mem hw₁_nonneg hw₂_nonneg hw_sum
    have h2 : h (n : ℝ) ≤ w₂ * h (k : ℝ) + w₁ * h ((n : ℝ) + 1) := by
      simpa [hcomb2, smul_eq_mul] using
        hconv.2 hk_mem hn1_mem hw₂_nonneg hw₁_nonneg hw_sum'
    have hadd : h ((k : ℝ) + 1) + h (n : ℝ) ≤ h (k : ℝ) + h ((n : ℝ) + 1) := by
      have : h ((k : ℝ) + 1) + h (n : ℝ) ≤
          (w₁ + w₂) * h (k : ℝ) + (w₂ + w₁) * h ((n : ℝ) + 1) := by linarith
      rwa [hw_sum, hw_sum', one_mul, one_mul] at this
    dsimp only [h] at hadd
    push_cast
    linarith

/-- Prepending any symbol `a : α` never decreases `shannonPatternInfo α`. -/
theorem shannonPatternInfo_le_cons (α : Type*) [Fintype α] [DecidableEq α]
    (a : α) (A : List α) : shannonPatternInfo α A ≤ shannonPatternInfo α (a :: A) := by
  rw [shannonPatternInfo_eq_mul_log_sub_sum, shannonPatternInfo_eq_mul_log_sub_sum]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  have hsum_diff :
      (∑ x : α, ((a :: A).count x : ℝ) * Real.log ((a :: A).count x : ℝ)) -
        (∑ x : α, (A.count x : ℝ) * Real.log (A.count x : ℝ)) =
      ((A.count a + 1 : ℕ) : ℝ) * Real.log ((A.count a + 1 : ℕ) : ℝ) -
        (A.count a : ℝ) * Real.log (A.count a : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single a (fun x _ hxa ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ a) h)).trans ?_
    · rw [List.count_cons_of_ne (Ne.symm hxa), sub_self]
    · rw [List.count_cons_self]
  have hmono := mul_log_succ_sub_mono (List.count_le_length (a := a) (l := A))
  rw [List.length_cons]
  linarith

private lemma exists_perm_append_of_sublist {α : Type*} {A B : List α} (h : A.Sublist B) :
    ∃ C : List α, (C ++ A).Perm B := by
  induction h with
  | slnil => exact ⟨[], List.Perm.refl _⟩
  | cons a _ ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨a :: C, hC.cons a⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨C, hC⟩
    exact ⟨C, List.perm_middle.trans (hC.cons a)⟩

/-- Unconditional monotonicity of `shannonPatternInfo` under sublists (`A.Sublist B`). -/
theorem shannonPatternInfo_le_of_sublist (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (h : A.Sublist B) : shannonPatternInfo α A ≤ shannonPatternInfo α B := by
  obtain ⟨C, hperm⟩ := exists_perm_append_of_sublist h
  rw [← shannonPatternInfo_perm α hperm]
  clear hperm
  induction C with
  | nil => exact le_rfl
  | cons c cs ih => exact ih.trans (shannonPatternInfo_le_cons α c (cs ++ A))

/-- Monotonicity of `markovInfo` when both pattern length and `markovBase` are nondecreasing
(`A.length ≤ B.length` and `markovBase α A ≤ markovBase α B`). -/
theorem markovInfo_le_of_length_le_of_markovBase_le (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (hlen : A.length ≤ B.length) (hbase : markovBase α A ≤ markovBase α B) :
    markovInfo α A ≤ markovInfo α B := by
  rw [markovInfo_eq_logb_sum_markovBase_pow, markovInfo_eq_logb_sum_markovBase_pow]
  have hcA : 0 ≤ markovBase α A := (markovBase_pos α A).le
  have hcB : 0 ≤ markovBase α B := (markovBase_pos α B).le
  have hSA_pos : 0 < ∑ i ∈ Finset.range (A.length + 1), (markovBase α A) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_pow_of_nonneg hcA A.length)
  refine Real.logb_le_logb_of_le (by norm_num) hSA_pos ?_
  calc
    ∑ i ∈ Finset.range (A.length + 1), (markovBase α A) ^ i
        ≤ ∑ i ∈ Finset.range (A.length + 1), (markovBase α B) ^ i :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hcA hbase i
    _ ≤ ∑ i ∈ Finset.range (B.length + 1), (markovBase α B) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hlen))
        fun _ _ _ ↦ pow_nonneg hcB _

/-- Strict single-symbol monotonicity of `markovInfo`: prepending any symbol `a : α` strictly
increases `markovInfo α`. -/
theorem markovInfo_lt_cons (α : Type*) [Fintype α] [DecidableEq α] (a : α) (A : List α) :
    markovInfo α A < markovInfo α (a :: A) := by
  by_cases hA : A = []
  · subst hA
    rw [markovInfo_nil,
      markovInfo_eq_constInfo_of_isConstantPattern α (isConstantPattern_singleton a),
      constInfo_singleton]
    exact zero_lt_one
  · have hB : a :: A ≠ [] := List.cons_ne_nil a A
    set yA : ℝ := pmfEntropyBase 2 (empiricalPMF A hA)
    set yB : ℝ := pmfEntropyBase 2 (empiricalPMF (a :: A) hB)
    have hyA_nonneg : 0 ≤ yA := pmfEntropyBase_nonneg 2 _
    have hsh : (A.length : ℝ) * yA ≤ ((A.length : ℝ) + 1) * yB := by
      have h := shannonPatternInfo_le_cons α a A
      rw [shannonPatternInfo_eq_mul_pmfEntropyBase α hA,
        shannonPatternInfo_eq_mul_pmfEntropyBase α hB, List.length_cons, Nat.cast_add,
        Nat.cast_one] at h
      exact h
    have hn1_pos : (0 : ℝ) < (A.length : ℝ) + 1 := by positivity
    have hterm_le : ∀ i ∈ Finset.range (A.length + 1),
        (2 : ℝ) ^ ((i : ℝ) * yA) ≤ (2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ)) * yB) := fun i hi ↦ by
      have hi_le : (i : ℝ) ≤ (A.length : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hmul : (i : ℝ) * ((A.length : ℝ) + 1) ≤ ((i : ℝ) + 1) * (A.length : ℝ) := by nlinarith
      have hexp_mul : (i : ℝ) * yA * ((A.length : ℝ) + 1) ≤
          ((i : ℝ) + 1) * yB * ((A.length : ℝ) + 1) := by
        calc
          (i : ℝ) * yA * ((A.length : ℝ) + 1)
              = ((i : ℝ) * ((A.length : ℝ) + 1)) * yA := by ring
          _ ≤ (((i : ℝ) + 1) * (A.length : ℝ)) * yA :=
            mul_le_mul_of_nonneg_right hmul hyA_nonneg
          _ = ((i : ℝ) + 1) * ((A.length : ℝ) * yA) := by ring
          _ ≤ ((i : ℝ) + 1) * (((A.length : ℝ) + 1) * yB) :=
            mul_le_mul_of_nonneg_left hsh (by positivity)
          _ = ((i : ℝ) + 1) * yB * ((A.length : ℝ) + 1) := by ring
      have hexp : (i : ℝ) * yA ≤ ((i + 1 : ℕ) : ℝ) * yB := by
        push_cast
        exact le_of_mul_le_mul_right hexp_mul hn1_pos
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hSA_pos : 0 < ∑ i ∈ Finset.range (A.length + 1), (2 : ℝ) ^ ((i : ℝ) * yA) :=
      Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (by norm_num) _)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos A.length)⟩
    have hsum_lt :
        ∑ i ∈ Finset.range (A.length + 1), (2 : ℝ) ^ ((i : ℝ) * yA) <
          ∑ j ∈ Finset.range ((a :: A).length + 1), (2 : ℝ) ^ ((j : ℝ) * yB) := by
      rw [List.length_cons,
        Finset.sum_range_succ' (fun j ↦ (2 : ℝ) ^ ((j : ℝ) * yB)) (A.length + 1)]
      have hsum_le :
          ∑ i ∈ Finset.range (A.length + 1), (2 : ℝ) ^ ((i : ℝ) * yA) ≤
            ∑ i ∈ Finset.range (A.length + 1), (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * yB) :=
        Finset.sum_le_sum hterm_le
      have h0 : (2 : ℝ) ^ (((0 : ℕ) : ℝ) * yB) = 1 := by simp
      linarith
    rw [markovInfo_eq_logb_sum_two_rpow α hA, markovInfo_eq_logb_sum_two_rpow α hB]
    exact Real.logb_lt_logb (by norm_num) hSA_pos hsum_lt

/-- Unconditional monotonicity of `markovInfo` under sublists (`A.Sublist B`). -/
theorem markovInfo_le_of_sublist (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (h : A.Sublist B) : markovInfo α A ≤ markovInfo α B := by
  obtain ⟨C, hperm⟩ := exists_perm_append_of_sublist h
  rw [← markovInfo_perm α hperm]
  clear hperm
  induction C with
  | nil => exact le_rfl
  | cons c cs ih => exact ih.trans (markovInfo_lt_cons α c (cs ++ A)).le

/-- Unconditional monotonicity of `markovInfo` under prefixes (`A <+: B`). -/
theorem markovInfo_le_of_isPrefix (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (h : A <+: B) : markovInfo α A ≤ markovInfo α B :=
  markovInfo_le_of_sublist α h.sublist

/-- Unconditional monotonicity of `markovInfo` under contiguous subpatterns / infixes
(`A <:+: B`). -/
theorem markovInfo_le_of_isInfix (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (h : A <:+: B) : markovInfo α A ≤ markovInfo α B :=
  markovInfo_le_of_sublist α h.sublist

/-- Unconditional monotonicity of `markovInfo` under suffixes (`A <:+ B`). -/
theorem markovInfo_le_of_isSuffix (α : Type*) [Fintype α] [DecidableEq α]
    {A B : List α} (h : A <:+ B) : markovInfo α A ≤ markovInfo α B :=
  markovInfo_le_of_sublist α h.sublist

/-- Failure of infix monotonicity for prefix-free pattern Kolmogorov complexity: for every additive
margin `c : ℕ`, there exist binary patterns `A <:+: B` with
`prefixPatternComplexity Bool B + c < prefixPatternComplexity Bool A`. -/
theorem exists_isInfix_prefixPatternComplexity_gt_add (c : ℕ) :
    ∃ A B : List Bool, A <:+: B ∧
      prefixPatternComplexity Bool B + c < prefixPatternComplexity Bool A := by
  let g : List Bool → List Bool := fun s ↦ (wordsOfLength s.length).flatten
  have hg_prim : Primrec g :=
    Primrec.list_flatten.comp (primrec_wordsOfLength.comp Primrec.list_length)
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hg_prim.to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  set k : ℕ := c₁ + c₂ + c
  set m : ℕ := 2 ^ (k + 10)
  have hB_comp : prefixComplexity (wordsOfLength m).flatten ≤ 2 * Nat.log2 m + c₁ + c₂ := by
    have hgm : g (natAsString m) = (wordsOfLength m).flatten := by
      dsimp only [g]
      rw [length_natAsString]
    rw [← hgm]
    have h1 := hc₁ (natAsString m)
    rw [← prefixComplexityNat_def] at h1
    have h2 := hc₂ m
    omega
  obtain ⟨x, hx_len, hx_comp⟩ := exists_length_eq_and_le_prefixComplexity m
  have hx_mem : x ∈ wordsOfLength m := mem_wordsOfLength.mpr hx_len
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hx_mem
  obtain ⟨P, hP⟩ := surjective_encodePattern_bool l₁.flatten
  obtain ⟨A, hA⟩ := surjective_encodePattern_bool x
  obtain ⟨Q, hQ⟩ := surjective_encodePattern_bool l₂.flatten
  refine ⟨A, P ++ A ++ Q, ⟨P, Q, rfl⟩, ?_⟩
  have hB_enc : encodePattern Bool (P ++ A ++ Q) = (wordsOfLength m).flatten := by
    rw [encodePattern_append, encodePattern_append, hP, hA, hQ, hl, List.flatten_append,
      List.flatten_cons, List.append_assoc]
  rw [prefixPatternComplexity_def, prefixPatternComplexity_def, hB_enc, hA]
  have hm_ineq : 2 * Nat.log2 m + k < m := by
    dsimp only [m]
    rw [Nat.log2_two_pow]
    have h := three_mul_add_twentyone_lt_two_pow k
    omega
  omega

end Property4Monotonicity

section Property5Redundancy

/-- The `r`-fold repetition $A^r = AA\cdots A$ of a finite pattern `A : List α`. -/
def iteratedPattern {α : Type*} (r : ℕ) (A : List α) : List α :=
  (List.replicate r A).flatten

lemma iteratedPattern_def {α : Type*} (r : ℕ) (A : List α) :
    iteratedPattern r A = (List.replicate r A).flatten := rfl

@[simp, grind =] theorem iteratedPattern_zero {α : Type*} (A : List α) :
    iteratedPattern 0 A = [] := rfl

theorem iteratedPattern_one {α : Type*} (A : List α) :
    iteratedPattern 1 A = A := by
  simp [iteratedPattern_def]

@[simp, grind =] theorem iteratedPattern_succ {α : Type*} (r : ℕ) (A : List α) :
    iteratedPattern (r + 1) A = A ++ iteratedPattern r A := by
  rw [iteratedPattern_def, List.replicate_succ, List.flatten_cons, ← iteratedPattern_def]

@[simp, grind =] theorem iteratedPattern_nil {α : Type*} (r : ℕ) :
    iteratedPattern r ([] : List α) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => simp [ih]

/-- Addition of repetition counts concatenates iterated patterns:
`iteratedPattern (r + s) A = iteratedPattern r A ++ iteratedPattern s A`. -/
theorem iteratedPattern_add {α : Type*} (r s : ℕ) (A : List α) :
    iteratedPattern (r + s) A = iteratedPattern r A ++ iteratedPattern s A := by
  rw [iteratedPattern_def, List.replicate_add, List.flatten_append,
    ← iteratedPattern_def, ← iteratedPattern_def]

/-- The length of `iteratedPattern r A` is `r * A.length`. -/
@[simp, grind =] theorem length_iteratedPattern {α : Type*} (r : ℕ) (A : List α) :
    (iteratedPattern r A).length = r * A.length := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih, Nat.add_mul, add_comm]

/-- Whenever `r ≤ s`, `iteratedPattern r A` is a prefix of `iteratedPattern s A`. -/
theorem isPrefix_iteratedPattern {α : Type*} {r s : ℕ} (hrs : r ≤ s) (A : List α) :
    iteratedPattern r A <+: iteratedPattern s A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [iteratedPattern_add]
  exact List.prefix_append _ _

/-- Exact logarithmic decomposition of `constInfo (iteratedPattern r A)` for `0 < r`:
`I_const (A^r) = I_const A + log₂ r + log₂ ((r * |A| + 1) / ((|A| + 1) * r))`. -/
theorem constInfo_iteratedPattern_eq {α : Type*} {r : ℕ} (hr : 0 < r) (A : List α) :
    constInfo (iteratedPattern r A) =
      constInfo A + Real.logb 2 (r : ℝ) +
        Real.logb 2 (((r * A.length + 1 : ℕ) : ℝ) / (((A.length + 1 : ℕ) : ℝ) * (r : ℝ))) := by
  rw [constInfo_def, constInfo_def, length_iteratedPattern]
  push_cast
  have hA1 : (0 : ℝ) < (A.length : ℝ) + 1 := by positivity
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrA1 : (0 : ℝ) < (r : ℝ) * (A.length : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < ((A.length : ℝ) + 1) * (r : ℝ) := mul_pos hA1 hr'
  rw [← Real.logb_mul hA1.ne' hr'.ne',
    ← Real.logb_mul hden.ne' (div_pos hrA1 hden).ne',
    mul_div_cancel₀ _ hden.ne']

/-- Uniform redundancy bound for `constInfo`: for every `0 < r` and nonempty pattern `A ≠ []`,
`|constInfo (iteratedPattern r A) - (constInfo A + Real.logb 2 r)| < 1`. -/
theorem abs_constInfo_iteratedPattern_sub_lt_one {α : Type*} {r : ℕ} (hr : 0 < r)
    {A : List α} (hA : A ≠ []) :
    |constInfo (iteratedPattern r A) - (constInfo A + Real.logb 2 (r : ℝ))| < 1 := by
  have hsub : constInfo (iteratedPattern r A) - (constInfo A + Real.logb 2 (r : ℝ)) =
      Real.logb 2 (((r : ℝ) * (A.length : ℝ) + 1) / (((A.length : ℝ) + 1) * (r : ℝ))) := by
    rw [constInfo_iteratedPattern_eq hr A]
    push_cast
    ring
  rw [hsub]
  have hn_ge1 : (1 : ℝ) ≤ (A.length : ℝ) :=
    Nat.one_le_cast.mpr (List.length_pos_iff.mpr hA)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  set num : ℝ := (r : ℝ) * (A.length : ℝ) + 1
  set den : ℝ := ((A.length : ℝ) + 1) * (r : ℝ)
  have hnum_pos : 0 < num := by dsimp only [num]; positivity
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hrat_pos : 0 < num / den := div_pos hnum_pos hden_pos
  have hle_one : num / den ≤ 1 := by
    rw [div_le_one hden_pos]
    dsimp only [num, den]
    nlinarith
  have hgt_half : (2 : ℝ)⁻¹ < num / den := by
    have h1 : (2 : ℝ)⁻¹ = 1 / 2 := (one_div (2 : ℝ)).symm
    rw [h1, div_lt_div_iff₀ (by norm_num) hden_pos]
    dsimp only [num, den]
    nlinarith
  have hlog_le : Real.logb 2 (num / den) ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num) hrat_pos hle_one
  have hlog_gt : -1 < Real.logb 2 (num / den) := by
    have h1 : Real.logb 2 (2 : ℝ)⁻¹ = -1 := by
      rw [Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    rw [← h1]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) hgt_half
  exact abs_lt.mpr ⟨hlog_gt, by linarith⟩

/-- Symbol occurrence count scales linearly under `iteratedPattern`:
`(iteratedPattern r A).count x = r * A.count x`. -/
@[simp, grind =] theorem count_iteratedPattern {α : Type*} [DecidableEq α]
    (r : ℕ) (A : List α) (x : α) :
    (iteratedPattern r A).count x = r * A.count x := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih, Nat.add_mul, add_comm]

/-- For every `0 < r`, `iteratedPattern r A` preserves all empirical relative frequencies of `A`. -/
@[simp, grind =] theorem relFreq_iteratedPattern {α : Type*} [DecidableEq α] {r : ℕ}
    (hr : 0 < r) (A : List α) (x : α) :
    relFreq (iteratedPattern r A) x = relFreq A x := by
  rw [relFreq_def, relFreq_def, count_iteratedPattern, length_iteratedPattern,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hr.ne')]

/-- For every `0 < r`, `iteratedPattern r A` preserves `markovBase α A`. -/
@[simp, grind =] theorem markovBase_iteratedPattern (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 0 < r) (A : List α) :
    markovBase α (iteratedPattern r A) = markovBase α A := by
  simp [markovBase_def, relFreq_iteratedPattern hr]

/-- Repeating a pattern `r ≥ 1` times never decreases `markovInfo α`. -/
theorem markovInfo_le_iteratedPattern (α : Type*) [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 0 < r) (A : List α) :
    markovInfo α A ≤ markovInfo α (iteratedPattern r A) := by
  refine markovInfo_le_of_length_le_of_markovBase_le α ?_
    (markovBase_iteratedPattern α hr A).symm.le
  rw [length_iteratedPattern]
  exact Nat.le_mul_of_pos_left A.length hr

/-- `markovInfo α (iteratedPattern r A)` is monotone in the repetition count `r : ℕ`. -/
theorem markovInfo_iteratedPattern_mono (α : Type*) [Fintype α] [DecidableEq α] {r s : ℕ}
    (hrs : r ≤ s) (A : List α) :
    markovInfo α (iteratedPattern r A) ≤ markovInfo α (iteratedPattern s A) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
  · simp [markovInfo_nonneg]
  · have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hrs
    refine markovInfo_le_of_length_le_of_markovBase_le α ?_ ?_
    · rw [length_iteratedPattern, length_iteratedPattern]
      exact Nat.mul_le_mul_right A.length hrs
    · rw [markovBase_iteratedPattern α hr_pos, markovBase_iteratedPattern α hs_pos]

/-- Subadditivity of `markovInfo` across pattern iterates:
`markovInfo α (iteratedPattern (r + s) A) ≤
  markovInfo α (iteratedPattern r A) + markovInfo α (iteratedPattern s A)`. -/
theorem markovInfo_iteratedPattern_add_le (α : Type*) [Fintype α] [DecidableEq α]
    (r s : ℕ) (A : List α) :
    markovInfo α (iteratedPattern (r + s) A) ≤
      markovInfo α (iteratedPattern r A) + markovInfo α (iteratedPattern s A) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
  · simp
  · rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · simp
    · rw [iteratedPattern_add]
      refine markovInfo_append_le_of_relFreq_eq α fun x ↦ ?_
      rw [relFreq_iteratedPattern hr_pos, relFreq_iteratedPattern hs_pos]

private lemma tendsto_linear_sub_logb_sub_atTop {L : ℝ} (hL : 0 < L) (C : ℝ) :
    Tendsto (fun r : ℕ ↦ L * (r : ℝ) - Real.logb 2 (r : ℝ) - C) atTop atTop := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x / Real.log 2) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).div_const (Real.log 2)
  have hcoeff : Tendsto (fun x : ℝ ↦ L - Real.log x / x / Real.log 2) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).sub hlog_div
  have hmul : Tendsto (fun x : ℝ ↦ x * (L - Real.log x / x / Real.log 2)) atTop atTop :=
    tendsto_id.atTop_mul_pos hL hcoeff
  have hreal : Tendsto (fun x : ℝ ↦ L * x - Real.logb 2 x - C) atTop atTop := by
    refine (hmul.atTop_add (tendsto_const_nhds (x := -C))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.logb]
    field_simp [hx.ne']
    ring
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- For any alphabet `α` with `1 < Fintype.card α` and nonempty pattern `A ≠ []`,
`randomInfo α (iteratedPattern r A) - (randomInfo α A + Real.logb 2 r)` diverges to `+∞` as
`r → ∞`. -/
theorem tendsto_randomInfo_iteratedPattern_sub_atTop (α : Type*) [Fintype α]
    (hcard : 1 < Fintype.card α) {A : List α} (hA : A ≠ []) :
    Tendsto
      (fun r : ℕ ↦ randomInfo α (iteratedPattern r A) - (randomInfo α A + Real.logb 2 (r : ℝ)))
      atTop atTop := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set L : ℝ := (A.length : ℝ) * Real.logb 2 (Fintype.card α)
  have hL : 0 < L := by
    refine mul_pos (Nat.cast_pos.mpr (List.length_pos_iff.mpr hA)) ?_
    exact Real.logb_pos (by norm_num) (Nat.one_lt_cast.mpr hcard)
  refine tendsto_atTop_mono (fun r ↦ ?_) (tendsto_linear_sub_logb_sub_atTop hL (randomInfo α A))
  have hle := mul_logb_card_le_randomInfo α (iteratedPattern r A)
  rw [length_iteratedPattern, Nat.cast_mul] at hle
  dsimp only [L]
  linarith

/-- For any alphabet `α` with `1 < Fintype.card α`, nonempty pattern `A ≠ []`, and threshold `c`,
there exists `0 < r` with `c ≤ |randomInfo α (iteratedPattern r A) - (randomInfo α A + log₂ r)|`.
-/
theorem exists_not_bounded_randomInfo_iteratedPattern (α : Type*) [Fintype α]
    (hcard : 1 < Fintype.card α) {A : List α} (hA : A ≠ []) (c : ℝ) :
    ∃ r : ℕ, 0 < r ∧
      c ≤ |randomInfo α (iteratedPattern r A) - (randomInfo α A + Real.logb 2 (r : ℝ))| := by
  have hev := (eventually_gt_atTop 0).and
    ((tendsto_randomInfo_iteratedPattern_sub_atTop α hcard hA).eventually (eventually_ge_atTop c))
  obtain ⟨r, hr, hc⟩ := hev.exists
  exact ⟨r, hr, hc.trans (le_abs_self _)⟩

/-- For any nonempty non-constant pattern `A`,
`markovInfo α (iteratedPattern r A) - (markovInfo α A + Real.logb 2 r)` diverges to `+∞` as
`r → ∞`. -/
theorem tendsto_markovInfo_iteratedPattern_sub_atTop (α : Type*) [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) (hnc : ¬ IsConstantPattern A) :
    Tendsto
      (fun r : ℕ ↦ markovInfo α (iteratedPattern r A) - (markovInfo α A + Real.logb 2 (r : ℝ)))
      atTop atTop := by
  obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil A hA
  have : Nonempty α := ⟨a⟩
  have hH_pos : 0 < pmfEntropyBase 2 (empiricalPMF A hA) := by
    refine lt_of_le_of_ne (pmfEntropyBase_nonneg 2 _) ?_
    intro h0
    have hbase : markovBase α A = 1 := by
      rw [markovBase_eq_two_rpow_pmfEntropyBase α hA, ← h0, Real.rpow_zero]
    have heq : markovInfo α A = constInfo A := by
      rw [markovInfo_eq_logb_sum_markovBase_pow, hbase, constInfo_def]
      simp
    exact hnc ((markovInfo_eq_constInfo_iff α A).mp heq)
  set L : ℝ := (A.length : ℝ) * pmfEntropyBase 2 (empiricalPMF A hA)
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr (List.length_pos_iff.mpr hA)) hH_pos
  refine tendsto_atTop_mono' atTop ?_ (tendsto_linear_sub_logb_sub_atTop hL (markovInfo α A))
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrA : iteratedPattern r A ≠ [] := by
    rw [← List.length_pos_iff, length_iteratedPattern]
    exact Nat.mul_pos hr (List.length_pos_iff.mpr hA)
  have hpmf : empiricalPMF (iteratedPattern r A) hrA = empiricalPMF A hA := by
    ext x
    simp [relFreq_iteratedPattern hr]
  have hle := mul_pmfEntropyBase_le_markovInfo α hrA
  rw [length_iteratedPattern, Nat.cast_mul, hpmf] at hle
  dsimp only [L]
  linarith

/-- For any nonempty non-constant pattern `A` and threshold `c`, there exists `0 < r` with
`c ≤ |markovInfo α (iteratedPattern r A) - (markovInfo α A + Real.logb 2 r)|`. -/
theorem exists_not_bounded_markovInfo_iteratedPattern (α : Type*) [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) (hnc : ¬ IsConstantPattern A) (c : ℝ) :
    ∃ r : ℕ, 0 < r ∧
      c ≤ |markovInfo α (iteratedPattern r A) - (markovInfo α A + Real.logb 2 (r : ℝ))| := by
  have hev := (eventually_gt_atTop 0).and
    ((tendsto_markovInfo_iteratedPattern_sub_atTop α hA hnc).eventually (eventually_ge_atTop c))
  obtain ⟨r, hr, hc⟩ := hev.exists
  exact ⟨r, hr, hc.trans (le_abs_self _)⟩

private lemma encodePattern_iteratedPattern (α : Type*) [Fintype α] (r : ℕ) (A : List α) :
    encodePattern α (iteratedPattern r A) = (List.replicate r (encodePattern α A)).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedPattern_succ, encodePattern_append, List.replicate_succ, List.flatten_cons, ih]

/-- Prefix-free pattern Kolmogorov complexity redundancy bound under `r`-fold repetition:
there exists a uniform constant `c : ℕ` such that
`prefixPatternComplexity α (iteratedPattern r A) ≤
  prefixPatternComplexity α A + 2 * Nat.log2 r + c` for all `r : ℕ` and `A : List α`. -/
theorem prefixPatternComplexity_iteratedPattern_le (α : Type*) [Fintype α] :
    ∃ c : ℕ, ∀ (r : ℕ) (A : List α),
      prefixPatternComplexity α (iteratedPattern r A) ≤
        prefixPatternComplexity α A + 2 * Nat.log2 r + c := by
  let f : List Bool × List Bool → List Bool := fun p ↦ (p.2.map fun _ ↦ p.1).flatten
  have hf_prim : Primrec f :=
    Primrec.list_flatten.comp (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.fst).to₂)
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map₂_le hf_prim
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  refine ⟨c₁ + c₂, fun r A ↦ ?_⟩
  have hfeq : f (encodePattern α A, natAsString r) = encodePattern α (iteratedPattern r A) := by
    dsimp only [f]
    rw [List.map_const', length_natAsString, encodePattern_iteratedPattern]
  rw [prefixPatternComplexity_def, prefixPatternComplexity_def, ← hfeq]
  have h1 := hc₁ (encodePattern α A) (natAsString r)
  rw [← prefixComplexityNat_def] at h1
  have h2 := hc₂ r
  omega

end Property5Redundancy

end Papers.arxiv_2501_10824

end
