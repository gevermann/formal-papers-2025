module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01296.Defs
public import Papers.arxiv_2501_01296.TreeGraph
public import Papers.arxiv_2501_01296.WeightedShift
import Mathlib.Analysis.PSeries

/-!
# The Rootless Quasi-Brownian Directed Tree and Quadratic Weight Systems

This module constructs the rootless quasi-Brownian directed tree $\mathcal{T}_{qb}$ of valency $2$
on $\mathbb{N} \times \mathbb{Z}$, computes its children, iterated descendants, generations, and
annuli, and carries out the boundedness, norm, $3$-expansion, and $\alpha$-series calculations for
the family of weighted shifts $S_{\boldsymbol{\lambda}}$ associated with positive quadratic
polynomials $p_m(x) = 1 + a_m x + b_m x^2$, proved under standard Lean axioms.

## Main declarations

* `qbTree`: the rootless quasi-Brownian directed tree $\mathcal{T}_{qb}$ on `ℕ × ℤ`, with
  `qbTree_par_zero`, `qbTree_par_succ`, `qbTree_parIter`, `qbTree_edges`, `qbTree_chi_zero`,
  `qbTree_chi_succ`, `qbTree_chiIter_zero`, `qbTree_chiIter_succ`, `qbTree_generation_zero`,
  `qbTree_annulus_zero`, and `qbTree_annulus_sign_counterexample`.
* `qbPoly`, `qbWeights`, `qbWeights_pos`, `qbWeights_bounded`, `qbShift`, and
  `isWeightedShift_qbShift`: the quadratic polynomials, positive weight system, boundedness
  criterion, and bounded weighted shift operator.
* `qbShift_norm_zero_sq`, `qbShift_norm_pow_succ_sq`, `qbShift_isNormIncreasing`,
  `qbShift_isLeftInvertible`, `qbShift_norm_pow_zero_succ_sq`, `qbShift_norm_pow_zero_two_sq`,
  `qbShift_norm_pow_zero_three_sq`, `qbShift_delta3_zero`, `qbShift_delta3_succ`, and
  `qbShift_isMExpansion_three`: exact basis-vector norm formulas and $3$-expansiveness.
* `qbWeights_alpha_eq_top`, `qbWeights_cauchyDual_alpha_lt_top`,
  `qbWeights_cauchyDual_alpha_zero_lt_top`, `qbWeights_cauchyDual_alpha_zero_terms`, and
  `qbWeights_cauchyDual_alpha_zero_ne_displayed`: divergence of $\alpha_{\boldsymbol{\lambda}}$,
  convergence of $\alpha_{\boldsymbol{\lambda}'}$ at `(0, 1)` and `(0, 0)`, and disproof of the
  shifted display formula at `(0, 0)`.

## Source correspondence

Corresponds to the tree construction, weight system, norm identities, $\alpha$-series estimates,
and $3$-expansion calculations in Section 5 (equations `(5.7)`–`(5.13)`, Proposition 5.1, and
Example 5.2) of Sameer Chavan and Shailesh Trivedi, *Wold-type decomposition for left-invertible
weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.

## Formalization Notes

* In Section 5, the prose writes $A((0, m), n) = \{(n, m - n)\}$ whereas the parent function gives
  $A((0, m), n) = \{(n, m + n)\}$ (witnessed by `qbTree_annulus_sign_counterexample`).
* In the proof of Proposition 5.1, the displayed series for $\alpha_{\boldsymbol{\lambda}'}((0, 0))$
  omits the $n = 0$ term and uses the shifted formula for $\alpha_{\boldsymbol{\lambda}'}((0, 1))$
  (disproved in `qbWeights_cauchyDual_alpha_zero_ne_displayed`, with exact $n = 1, 2$ summands in
  `qbWeights_cauchyDual_alpha_zero_terms`); both $\alpha_{\boldsymbol{\lambda}'}((0, 1))$ and
  $\alpha_{\boldsymbol{\lambda}'}((0, 0))$ converge (proved in `qbWeights_cauchyDual_alpha_lt_top`
  and `qbWeights_cauchyDual_alpha_zero_lt_top`).
-/

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2501_01296

/-! ### Private `tsum` helpers -/

private theorem tsum_singleton_subtype {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x : α} (f : ({x} : Set α) → β) :
    (∑' u : ({x} : Set α), f u) = f ⟨x, rfl⟩ := by
  rw [tsum_eq_single (⟨x, rfl⟩ : ({x} : Set α))]
  intro u hu
  exact absurd (Subtype.ext (Set.mem_singleton_iff.mp u.2)) hu

private theorem summable_singleton_subtype {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x : α} (f : ({x} : Set α) → β) :
    Summable f :=
  (hasSum_single (⟨x, rfl⟩ : ({x} : Set α)) fun u hu ↦
    absurd (Subtype.ext (Set.mem_singleton_iff.mp u.2)) hu).summable

private def pairEquivBool {α : Type*} {x y : α} (hxy : x ≠ y) :
    Bool ≃ ({x, y} : Set α) where
  toFun b := if b then ⟨x, Or.inl rfl⟩ else ⟨y, Or.inr rfl⟩
  invFun u := by
    classical
    exact if u.1 = x then true else false
  left_inv b := by
    cases b with
    | true => simp
    | false => simp [hxy.symm]
  right_inv u := by
    rcases u with ⟨v, hv⟩
    rcases hv with rfl | rfl
    · simp
    · simp [hxy.symm]

private theorem summable_pair_subtype {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x y : α} (hxy : x ≠ y) (f : ({x, y} : Set α) → β) :
    Summable f :=
  (pairEquivBool hxy).summable_iff.mp (hasSum_fintype _).summable

private theorem tsum_pair_subtype {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x y : α} (hxy : x ≠ y) (f : ({x, y} : Set α) → β) :
    (∑' u : ({x, y} : Set α), f u) = f ⟨x, Or.inl rfl⟩ + f ⟨y, Or.inr rfl⟩ := by
  rw [← (pairEquivBool hxy).tsum_eq, tsum_fintype, Fintype.sum_bool]
  simp [pairEquivBool]

/-! ### The rootless quasi-Brownian directed tree $\mathcal{T}_{qb}$ -/

private def qbPar : ℕ × ℤ → ℕ × ℤ
  | (0, m) => (0, m + 1)
  | (n + 1, m) => (n, m)

private theorem qbPar_iterate (k n : ℕ) (m : ℤ) :
    qbPar^[k] (n, m) = if k ≤ n then (n - k, m) else (0, m + ((k - n : ℕ) : ℤ)) := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      change qbPar^[k] (0, m + 1) = _
      rw [ih 0 (m + 1)]
      split_ifs <;> exact Prod.ext (by omega) (by omega)
    | succ n =>
      change qbPar^[k] (n, m) = _
      rw [ih n m]
      split_ifs with h1 h2
      · exact Prod.ext (by omega) rfl
      · omega
      · omega
      · exact Prod.ext rfl (by omega)

/-- The rootless quasi-Brownian directed tree $\mathcal{T}_{qb}$ of valency $2$ on
$\mathbb{N} \times \mathbb{Z}$, with parent function $\mathrm{par}(0, m) = (0, m + 1)$ and
$\mathrm{par}(n + 1, m) = (n, m)$. -/
def qbTree : RootlessDirectedTree (ℕ × ℤ) where
  par := qbPar
  nonempty := ⟨(0, 0)⟩
  acyclic v k hk := by
    rcases v with ⟨n, m⟩
    rw [qbPar_iterate]
    intro h
    split_ifs at h with hkn
    · have h1 := congrArg Prod.fst h
      dsimp at h1
      omega
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      omega
  connected u v := by
    rcases u with ⟨n₁, m₁⟩
    rcases v with ⟨n₂, m₂⟩
    let M : ℤ := max m₁ m₂
    refine ⟨n₁ + (M - m₁).toNat, n₂ + (M - m₂).toNat, ?_⟩
    rw [qbPar_iterate, qbPar_iterate]
    have h1 : m₁ ≤ M := le_max_left m₁ m₂
    have h2 : m₂ ≤ M := le_max_right m₁ m₂
    split_ifs <;> exact Prod.ext (by omega) (by omega)
  leafless v := ⟨(v.1 + 1, v.2), rfl⟩

@[simp]
theorem qbTree_par_zero (m : ℤ) : qbTree.par (0, m) = (0, m + 1) := by
  rfl

@[simp]
theorem qbTree_par_succ (n : ℕ) (m : ℤ) : qbTree.par (n + 1, m) = (n, m) := by
  rfl

/-- Closed formula for the $k$-th iterated parent in `qbTree`. -/
theorem qbTree_parIter (k n : ℕ) (m : ℤ) :
    qbTree.parIter k (n, m) = if k ≤ n then (n - k, m) else (0, m + ((k - n : ℕ) : ℤ)) := by
  rw [RootlessDirectedTree.parIter_def]
  exact qbPar_iterate k n m

/-- Explicit description of the directed edge set of $\mathcal{T}_{qb}$. -/
theorem qbTree_edges :
    qbTree.edges =
      (⋃ m : ℤ, {((0, m), (1, m)), ((0, m), (0, m - 1))}) ∪
        {e : (ℕ × ℤ) × (ℕ × ℤ) | ∃ (n : ℕ) (m : ℤ), 1 ≤ n ∧ e = ((n, m), (n + 1, m))} := by
  ext ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
  simp only [RootlessDirectedTree.mem_edges_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
  cases v₁ with
  | zero =>
    simp only [qbTree_par_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      left
      exact ⟨v₂ + 1, Or.inr ⟨⟨rfl, rfl⟩, trivial, by omega⟩⟩
    · rintro (⟨m, ⟨⟨rfl, rfl⟩, h, _⟩ | ⟨⟨rfl, rfl⟩, _, rfl⟩⟩ | ⟨n, m, hn, _, h, _⟩)
      · omega
      · exact ⟨rfl, by omega⟩
      · omega
  | succ k =>
    simp only [qbTree_par_succ, Prod.mk.injEq]
    cases k with
    | zero =>
      constructor
      · rintro ⟨rfl, rfl⟩
        left
        exact ⟨v₂, Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
      · rintro (⟨m, ⟨⟨rfl, rfl⟩, _, rfl⟩ | ⟨⟨rfl, rfl⟩, h, _⟩⟩ | ⟨n, m, hn, _, h, _⟩)
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
    | succ k =>
      constructor
      · rintro ⟨rfl, rfl⟩
        right
        exact ⟨k + 1, v₂, by omega, ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro (⟨m, ⟨⟨rfl, rfl⟩, h, _⟩ | ⟨⟨rfl, rfl⟩, h, _⟩⟩ | ⟨n, m, _, ⟨rfl, rfl⟩, h1, rfl⟩)
        · omega
        · omega
        · exact ⟨by omega, rfl⟩

@[simp]
theorem qbTree_chi_zero (m : ℤ) :
    qbTree.chi (0, m) = {(0, m - 1), (1, m)} := by
  ext ⟨k, l⟩
  simp only [RootlessDirectedTree.mem_chi_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  cases k with
  | zero =>
    simp only [qbTree_par_zero, Prod.mk.injEq, true_and, zero_ne_one, false_and, or_false]
    omega
  | succ k =>
    simp only [qbTree_par_succ, Prod.mk.injEq, Nat.succ_ne_zero, false_and, false_or]
    omega

@[simp]
theorem qbTree_chi_succ (n : ℕ) (m : ℤ) :
    qbTree.chi (n + 1, m) = {(n + 2, m)} := by
  ext ⟨k, l⟩
  simp only [RootlessDirectedTree.mem_chi_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  cases k with
  | zero =>
    simp only [qbTree_par_zero, Prod.mk.injEq]
    omega
  | succ k =>
    simp only [qbTree_par_succ, Prod.mk.injEq]
    omega

/-- The $n$-th generation descendants of `(0, m)` in $\mathcal{T}_{qb}$. -/
theorem qbTree_chiIter_zero (n : ℕ) (m : ℤ) :
    qbTree.chiIter n (0, m) = {p : ℕ × ℤ | p.1 ≤ n ∧ p.2 = m - (n : ℤ) + (p.1 : ℤ)} := by
  ext ⟨j, l⟩
  simp only [RootlessDirectedTree.mem_chiIter_iff, qbTree_parIter, Set.mem_ofPred_eq]
  split_ifs
  · simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq, true_and]; omega

/-- The $n$-th generation descendants of `(l + 1, m)` in $\mathcal{T}_{qb}$. -/
theorem qbTree_chiIter_succ (n l : ℕ) (m : ℤ) :
    qbTree.chiIter n (l + 1, m) = {(l + 1 + n, m)} := by
  ext ⟨j, r⟩
  simp only [RootlessDirectedTree.mem_chiIter_iff, qbTree_parIter, Set.mem_singleton_iff,
    Prod.mk.injEq]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- The generation of `(0, m)` in $\mathcal{T}_{qb}$ consists of all `(j, m + j)` with `j : ℕ`. -/
theorem qbTree_generation_zero (m : ℤ) :
    qbTree.generation (0, m) = {p : ℕ × ℤ | p.2 = m + (p.1 : ℤ)} := by
  ext ⟨j, l⟩
  simp only [RootlessDirectedTree.mem_generation_iff, RootlessDirectedTree.sameGen_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    rw [qbTree_parIter, qbTree_parIter] at hk
    split_ifs at hk <;> simp only [Prod.mk.injEq] at hk <;> omega
  · intro hl
    refine ⟨j, ?_⟩
    rw [qbTree_parIter, qbTree_parIter]
    split_ifs <;> first | omega | exact Prod.ext (by omega) (by omega)

/-- The $n$-th generation annulus around `(0, m)` in $\mathcal{T}_{qb}$ is the singleton
`{(n, m + n)}`. -/
theorem qbTree_annulus_zero (m : ℤ) (n : ℕ) :
    qbTree.annulus (0, m) n = {(n, m + (n : ℤ))} := by
  cases n with
  | zero => simp [RootlessDirectedTree.annulus_zero]
  | succ n =>
    have hpar : ∀ k : ℕ, qbTree.parIter k (0, m) = (0, m + (k : ℤ)) := by
      intro k
      rw [qbTree_parIter]
      split_ifs with hk
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
      · simp
    rw [RootlessDirectedTree.annulus_succ, hpar (n + 1), hpar n,
      qbTree_chiIter_zero, qbTree_chiIter_zero]
    ext ⟨j, l⟩
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    omega

/-- Counterexample showing that $A((0, 0), 1)$ in $\mathcal{T}_{qb}$ is `{(1, 1)}` rather than
`{(1, -1)}`, witnessing the sign typo in the Section 5 prose description of $A(v_m, n)$. -/
theorem qbTree_annulus_sign_counterexample :
    (1, (-1 : ℤ)) ∉ qbTree.annulus (0, 0) 1 ∧ (1, (1 : ℤ)) ∈ qbTree.annulus (0, 0) 1 := by
  rw [qbTree_annulus_zero]
  simp

/-! ### Quadratic polynomials and the weight system on $\mathcal{T}_{qb}$ -/

/-- The quadratic polynomial $p_m(x) = 1 + a_m x + b_m x^2$ associated with `a b : ℤ → ℝ`. -/
def qbPoly (a b : ℤ → ℝ) (m : ℤ) (x : ℝ) : ℝ :=
  1 + a m * x + b m * x ^ 2

/-- Definitional equation for `qbPoly`. -/
theorem qbPoly_def (a b : ℤ → ℝ) (m : ℤ) (x : ℝ) :
    qbPoly a b m x = 1 + a m * x + b m * x ^ 2 := by
  rfl

@[simp]
theorem qbPoly_zero (a b : ℤ → ℝ) (m : ℤ) :
    qbPoly a b m 0 = 1 := by
  simp [qbPoly_def]

/-- For positive coefficients `a m, b m > 0` and `x ≥ 0`, we have $p_m(x) \ge 1$. -/
theorem one_le_qbPoly {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m) (m : ℤ)
    {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ qbPoly a b m x := by
  rw [qbPoly_def]
  have h1 : 0 ≤ a m * x := mul_nonneg (ha m).le hx
  have h2 : 0 ≤ b m * x ^ 2 := mul_nonneg (hb m).le (sq_nonneg x)
  linarith

/-- For positive coefficients `a m, b m > 0` and `x ≥ 0`, we have $p_m(x) > 0$. -/
theorem qbPoly_pos {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m) (m : ℤ)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < qbPoly a b m x :=
  lt_of_lt_of_le zero_lt_one (one_le_qbPoly ha hb m hx)

/-- The weight system $\boldsymbol{\lambda}$ on $\mathcal{T}_{qb}$ associated with the quadratic
polynomials $p_m(x) = 1 + a_m x + b_m x^2$. -/
def qbWeights (a b : ℤ → ℝ) : ℕ × ℤ → ℝ
  | (0, m) => if 1 ≤ m then Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) else 1
  | (1, m) => if 1 ≤ m then 1 / Real.sqrt (m : ℝ) else 1
  | (n + 2, m) => Real.sqrt (qbPoly a b m ((n + 1 : ℕ) : ℝ) / qbPoly a b m (n : ℝ))

@[simp]
theorem qbWeights_zero (a b : ℤ → ℝ) (m : ℤ) :
    qbWeights a b (0, m) = if 1 ≤ m then Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) else 1 := by
  rfl

@[simp]
theorem qbWeights_one (a b : ℤ → ℝ) (m : ℤ) :
    qbWeights a b (1, m) = if 1 ≤ m then 1 / Real.sqrt (m : ℝ) else 1 := by
  rfl

@[simp]
theorem qbWeights_succ_succ (a b : ℤ → ℝ) (n : ℕ) (m : ℤ) :
    qbWeights a b (n + 2, m) =
      Real.sqrt (qbPoly a b m ((n + 1 : ℕ) : ℝ) / qbPoly a b m (n : ℝ)) := by
  rfl

private theorem qbWeights_zero_sq (a b : ℤ → ℝ) (m : ℤ) :
    (qbWeights a b (0, m)) ^ 2 = if 1 ≤ m then (m : ℝ) / ((m : ℝ) + 1) else 1 := by
  rw [qbWeights_zero]
  split_ifs with hm
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  · norm_num

private theorem qbWeights_one_sq (a b : ℤ → ℝ) (m : ℤ) :
    (qbWeights a b (1, m)) ^ 2 = if 1 ≤ m then 1 / (m : ℝ) else 1 := by
  rw [qbWeights_one]
  split_ifs with hm
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  · norm_num

private theorem qbWeights_succ_succ_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (n : ℕ) (m : ℤ) :
    (qbWeights a b (n + 2, m)) ^ 2 = qbPoly a b m ((n + 1 : ℕ) : ℝ) / qbPoly a b m (n : ℝ) := by
  rw [qbWeights_succ_succ]
  exact Real.sq_sqrt (div_nonneg (qbPoly_pos ha hb m (Nat.cast_nonneg _)).le
    (qbPoly_pos ha hb m (Nat.cast_nonneg _)).le)

/-- Every weight in `qbWeights a b` is strictly positive when `a m > 0` and `b m > 0`. -/
theorem qbWeights_pos {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m) (v : ℕ × ℤ) :
    0 < qbWeights a b v := by
  rcases v with ⟨n, m⟩
  match n with
  | 0 =>
    rw [qbWeights_zero]
    split_ifs with hm
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
    · exact zero_lt_one
  | 1 =>
    rw [qbWeights_one]
    split_ifs with hm
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
    · exact zero_lt_one
  | n + 2 =>
    rw [qbWeights_succ_succ]
    exact Real.sqrt_pos.mpr (div_pos (qbPoly_pos ha hb m (Nat.cast_nonneg _))
      (qbPoly_pos ha hb m (Nat.cast_nonneg _)))

private theorem qbWeights_chi_zero_sum (a b : ℤ → ℝ) (m : ℤ) :
    (∑' v : qbTree.chi (0, m), (qbWeights a b v.1) ^ 2) = if 2 ≤ m then 1 else 2 := by
  have hne : ((0, m - 1) : ℕ × ℤ) ≠ (1, m) := by simp
  rw [qbTree_chi_zero, tsum_pair_subtype hne, qbWeights_zero_sq, qbWeights_one_sq]
  by_cases hm2 : 2 ≤ m
  · have hm1 : 1 ≤ m - 1 := by omega
    have hm0 : 1 ≤ m := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    simp only [hm2, hm1, hm0, ↓reduceIte, Int.cast_sub, Int.cast_one]
    field_simp [hm_ne]
    ring
  · by_cases hm1 : 1 ≤ m
    · have hmeq : m = 1 := by omega
      subst hmeq
      norm_num
    · have hm1' : ¬ 1 ≤ m - 1 := by omega
      simp only [hm2, hm1, hm1', ↓reduceIte]
      norm_num

/-- Uniform child-sum bound for `qbWeights a b`, showing that it defines a bounded weighted shift
on $\mathcal{T}_{qb}$. -/
theorem qbWeights_bounded {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℕ × ℤ,
      Summable (fun v : qbTree.chi u ↦ (qbWeights a b v.1) ^ 2) ∧
        (∑' v : qbTree.chi u, (qbWeights a b v.1) ^ 2) ≤ C := by
  rcases hsup_a with ⟨Ma, hMa⟩
  rcases hsup_b with ⟨Mb, hMb⟩
  have ha_le : ∀ m : ℤ, a m ≤ Ma := fun m ↦ hMa ⟨m, rfl⟩
  have hb_le : ∀ m : ℤ, b m ≤ Mb := fun m ↦ hMb ⟨m, rfl⟩
  refine ⟨max 4 (1 + Ma + Mb), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  rintro ⟨n, m⟩
  match n with
  | 0 =>
    have hne : ((0, m - 1) : ℕ × ℤ) ≠ (1, m) := by simp
    refine ⟨by rw [qbTree_chi_zero]; exact summable_pair_subtype hne _, ?_⟩
    rw [qbWeights_chi_zero_sum]
    split_ifs <;> linarith [le_max_left (4 : ℝ) (1 + Ma + Mb)]
  | 1 =>
    refine ⟨by rw [qbTree_chi_succ]; exact summable_singleton_subtype _, ?_⟩
    rw [qbTree_chi_succ, tsum_singleton_subtype, qbWeights_succ_succ_sq ha hb 0 m,
      Nat.cast_zero, qbPoly_zero, div_one, qbPoly_def]
    have h1 : 1 + a m * ((0 + 1 : ℕ) : ℝ) + b m * ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 + a m + b m := by
      push_cast; ring
    rw [h1]
    linarith [ha_le m, hb_le m, le_max_right (4 : ℝ) (1 + Ma + Mb)]
  | n + 2 =>
    refine ⟨by rw [qbTree_chi_succ]; exact summable_singleton_subtype _, ?_⟩
    rw [qbTree_chi_succ, tsum_singleton_subtype, qbWeights_succ_succ_sq ha hb (n + 1) m]
    have hden_pos : 0 < qbPoly a b m ((n + 1 : ℕ) : ℝ) :=
      qbPoly_pos ha hb m (Nat.cast_nonneg _)
    have hnum_le : qbPoly a b m ((n + 2 : ℕ) : ℝ) ≤ 4 * qbPoly a b m ((n + 1 : ℕ) : ℝ) := by
      rw [qbPoly_def, qbPoly_def]
      have hx : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : a m * (((n + 1 : ℕ) : ℝ) + 1) ≤ 4 * (a m * ((n + 1 : ℕ) : ℝ)) := by
        nlinarith [ha m]
      have h2 : b m * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (b m * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        have hsq : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [hb m, mul_le_mul_of_nonneg_left hsq (hb m).le]
      linarith
    exact le_trans ((div_le_iff₀ hden_pos).mpr hnum_le) (le_max_left _ _)

/-- The bounded weighted shift $S_{\boldsymbol{\lambda}}$ on $\mathcal{T}_{qb}$ with weights
`qbWeights a b`. -/
def qbShift (a b : ℤ → ℝ) (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    L2 (ℕ × ℤ) →L[ℂ] L2 (ℕ × ℤ) :=
  let h := qbWeights_bounded ha hb hsup_a hsup_b
  mkWeightedShift qbTree (qbWeights a b) (qbWeights_pos ha hb) h.choose_spec.1 h.choose_spec.2

/-- `qbShift` is the bounded weighted shift on `qbTree` with weights `qbWeights a b`. -/
theorem isWeightedShift_qbShift {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    IsWeightedShift qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b) :=
  isWeightedShift_mkWeightedShift qbTree (qbWeights a b) (qbWeights_pos ha hb) _ _

/-! ### Basis-vector norm formulas, norm-increasingness, and $3$-expansiveness -/

/-- Exact formula for $\|S_{\boldsymbol{\lambda}} e_{(0, m)}\|^2$ (equation `(5.8)`). -/
theorem qbShift_norm_zero_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (m : ℤ) :
    ‖qbShift a b ha hb hsup_a hsup_b (basisVec (0, m))‖ ^ 2 = if 2 ≤ m then 1 else 2 := by
  rw [(isWeightedShift_qbShift ha hb hsup_a hsup_b).norm_basisVec_sq]
  exact qbWeights_chi_zero_sum a b m

private theorem qbWeights_weightProd_succ_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (k n : ℕ) (m : ℤ) :
    (weightProd qbTree (qbWeights a b) k (n + 1 + k, m)) ^ 2 =
      qbPoly a b m ((n + k : ℕ) : ℝ) / qbPoly a b m (n : ℝ) := by
  induction k with
  | zero =>
    simp [div_self (ne_of_gt (qbPoly_pos ha hb m (Nat.cast_nonneg n)))]
  | succ k ih =>
    have heq : n + 1 + (k + 1) = (n + k) + 2 := by omega
    have hpar : qbTree.par (n + k + 2, m) = (n + 1 + k, m) := by
      have : n + k + 2 = (n + 1 + k) + 1 := by omega
      rw [this, qbTree_par_succ]
    rw [heq, weightProd_succ, hpar, mul_pow, qbWeights_succ_succ_sq ha hb (n + k) m, ih]
    have hne : qbPoly a b m ((n + k : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (qbPoly_pos ha hb m (Nat.cast_nonneg _))
    have hadd : n + (k + 1) = n + k + 1 := by omega
    rw [hadd]
    field_simp [hne]

/-- Exact formula for $\|S_{\boldsymbol{\lambda}}^k e_{(n + 1, m)}\|^2$ (equation `(5.9)`). -/
theorem qbShift_norm_pow_succ_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (k n : ℕ) (m : ℤ) :
    ‖((qbShift a b ha hb hsup_a hsup_b) ^ k) (basisVec (n + 1, m))‖ ^ 2 =
      qbPoly a b m ((n + k : ℕ) : ℝ) / qbPoly a b m (n : ℝ) := by
  rw [(isWeightedShift_qbShift ha hb hsup_a hsup_b).norm_pow_basisVec_sq,
    qbTree_chiIter_succ, tsum_singleton_subtype]
  exact qbWeights_weightProd_succ_sq ha hb k n m

/-- The weighted shift `qbShift` is norm-increasing. -/
theorem qbShift_isNormIncreasing {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    IsNormIncreasing (qbShift a b ha hb hsup_a hsup_b) := by
  rw [(isWeightedShift_qbShift ha hb hsup_a hsup_b).isNormIncreasing_iff]
  rintro ⟨n, m⟩
  have hsq : (1 : ℝ) ≤ ‖qbShift a b ha hb hsup_a hsup_b (basisVec (n, m))‖ ^ 2 := by
    cases n with
    | zero =>
      rw [qbShift_norm_zero_sq]
      split_ifs <;> norm_num
    | succ n =>
      have h1 := qbShift_norm_pow_succ_sq ha hb hsup_a hsup_b 1 n m
      rw [pow_one] at h1
      rw [h1]
      have hden_pos : 0 < qbPoly a b m (n : ℝ) := qbPoly_pos ha hb m (Nat.cast_nonneg n)
      refine (one_le_div hden_pos).mpr ?_
      rw [qbPoly_def, qbPoly_def]
      have ha_pos : 0 < a m := ha m
      have hb_pos : 0 < b m := hb m
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith
  nlinarith [norm_nonneg (qbShift a b ha hb hsup_a hsup_b (basisVec (n, m)))]

/-- The weighted shift `qbShift` is left-invertible. -/
theorem qbShift_isLeftInvertible {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    (qbShift a b ha hb hsup_a hsup_b).IsLeftInvertible := by
  rw [(isWeightedShift_qbShift ha hb hsup_a hsup_b).isLeftInvertible_iff]
  refine ⟨1, zero_lt_one, ?_⟩
  exact (isWeightedShift_qbShift ha hb hsup_a hsup_b).isNormIncreasing_iff.mp
    (qbShift_isNormIncreasing ha hb hsup_a hsup_b)

private def chiIterZeroEquivFin (n : ℕ) (m : ℤ) : Fin (n + 1) ≃ qbTree.chiIter n (0, m) where
  toFun i := ⟨(i.1, m - (n : ℤ) + (i.1 : ℤ)), by rw [qbTree_chiIter_zero]; exact ⟨by omega, rfl⟩⟩
  invFun p := ⟨p.1.1, by
    rcases p with ⟨v, hp⟩
    rw [qbTree_chiIter_zero] at hp
    exact Nat.lt_succ_of_le hp.1⟩
  left_inv i := by ext; rfl
  right_inv p := by
    rcases p with ⟨v, hp⟩
    rw [qbTree_chiIter_zero] at hp
    apply Subtype.ext
    exact Prod.ext rfl hp.2.symm

/-- Recurrence for $\|S_{\boldsymbol{\lambda}}^{j + 1} e_{(0, m)}\|^2$ along the spine
`{(0, m) : m ∈ ℤ}`. -/
theorem qbShift_norm_pow_zero_succ_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (j : ℕ) (m : ℤ) :
    ‖((qbShift a b ha hb hsup_a hsup_b) ^ (j + 1)) (basisVec (0, m))‖ ^ 2 =
      (qbWeights a b (0, m - 1)) ^ 2 *
        ‖((qbShift a b ha hb hsup_a hsup_b) ^ j) (basisVec (0, m - 1))‖ ^ 2 +
      (qbWeights a b (1, m)) ^ 2 * qbPoly a b m (j : ℝ) := by
  have hS := isWeightedShift_qbShift ha hb hsup_a hsup_b
  rw [hS.norm_pow_basisVec_sq (j + 1) (0, m), hS.norm_pow_basisVec_sq j (0, m - 1)]
  rw [← (chiIterZeroEquivFin (j + 1) m).tsum_eq, ← (chiIterZeroEquivFin j (m - 1)).tsum_eq,
    tsum_fintype, tsum_fintype, Fin.sum_univ_castSucc, Finset.mul_sum]
  have htail :
      ∑ i : Fin (j + 1),
        (weightProd qbTree (qbWeights a b) (j + 1)
          ((chiIterZeroEquivFin (j + 1) m i.castSucc).1)) ^ 2 =
      ∑ i : Fin (j + 1),
        (qbWeights a b (0, m - 1)) ^ 2 *
          (weightProd qbTree (qbWeights a b) j ((chiIterZeroEquivFin j (m - 1) i).1)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (chiIterZeroEquivFin (j + 1) m i.castSucc).1 = (chiIterZeroEquivFin j (m - 1) i).1 :=
      Prod.ext rfl (by dsimp [chiIterZeroEquivFin]; omega)
    have hpar : qbTree.parIter j (chiIterZeroEquivFin j (m - 1) i).1 = (0, m - 1) :=
      (RootlessDirectedTree.mem_chiIter_iff qbTree).mp (chiIterZeroEquivFin j (m - 1) i).2
    rw [hv, weightProd_succ', hpar, mul_pow, mul_comm]
  have hlast :
      (weightProd qbTree (qbWeights a b) (j + 1)
        ((chiIterZeroEquivFin (j + 1) m (Fin.last (j + 1))).1)) ^ 2 =
      (qbWeights a b (1, m)) ^ 2 * qbPoly a b m (j : ℝ) := by
    have hv : (chiIterZeroEquivFin (j + 1) m (Fin.last (j + 1))).1 = (j + 1, m) :=
      Prod.ext rfl (by dsimp [chiIterZeroEquivFin]; omega)
    rw [hv, weightProd_succ', qbTree_parIter]
    have hle : j ≤ j + 1 := Nat.le_succ j
    have hsub : j + 1 - j = 1 := by omega
    simp only [hle, ↓reduceIte, hsub, mul_pow]
    have hwp := qbWeights_weightProd_succ_sq ha hb j 0 m
    simp only [zero_add, Nat.cast_zero, qbPoly_zero, div_one] at hwp
    rw [add_comm 1 j] at hwp
    rw [hwp, mul_comm]
  rw [htail, hlast]

/-- Exact formula for $\|S_{\boldsymbol{\lambda}}^2 e_{(0, m)}\|^2$ (equation `(5.12)`). -/
theorem qbShift_norm_pow_zero_two_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (m : ℤ) :
    ‖((qbShift a b ha hb hsup_a hsup_b) ^ 2) (basisVec (0, m))‖ ^ 2 =
      if 3 ≤ m then ((m : ℝ) - 1 + qbPoly a b m 1) / (m : ℝ)
      else if m = 2 then (2 + qbPoly a b 2 1) / 2
      else 2 + qbPoly a b m 1 := by
  have hrec := qbShift_norm_pow_zero_succ_sq ha hb hsup_a hsup_b 1 m
  rw [pow_one, qbShift_norm_zero_sq, qbWeights_zero_sq, qbWeights_one_sq] at hrec
  rw [hrec]
  simp only [Nat.cast_one]
  by_cases hm3 : 3 ≤ m
  · have hm1 : 1 ≤ m - 1 := by omega
    have hm0 : 1 ≤ m := by omega
    have hm2 : 2 ≤ m - 1 := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    simp only [hm3, hm1, hm0, hm2, ↓reduceIte, Int.cast_sub, Int.cast_one]
    field_simp [hm_ne]
    ring
  · by_cases hm2 : m = 2
    · subst hm2; norm_num; ring
    · have hnot2 : ¬ 2 ≤ m - 1 := by omega
      have hnot1 : ¬ 1 ≤ m - 1 := by omega
      by_cases hm_eq1 : m = 1
      · subst hm_eq1; norm_num
      · have hnotm : ¬ 1 ≤ m := by omega
        simp only [hm3, hm2, hnot2, hnot1, hnotm, ↓reduceIte]
        ring

/-- Exact formula for $\|S_{\boldsymbol{\lambda}}^3 e_{(0, m)}\|^2$ (equation `(5.13)`). -/
theorem qbShift_norm_pow_zero_three_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (m : ℤ) :
    ‖((qbShift a b ha hb hsup_a hsup_b) ^ 3) (basisVec (0, m))‖ ^ 2 =
      if 4 ≤ m then ((m : ℝ) - 2 + qbPoly a b (m - 1) 1 + qbPoly a b m 2) / (m : ℝ)
      else if m = 3 then (2 + qbPoly a b 2 1 + qbPoly a b 3 2) / 3
      else if m = 2 then (2 + qbPoly a b 1 1 + qbPoly a b 2 2) / 2
      else 2 + qbPoly a b (m - 1) 1 + qbPoly a b m 2 := by
  have hrec := qbShift_norm_pow_zero_succ_sq ha hb hsup_a hsup_b 2 m
  rw [qbShift_norm_pow_zero_two_sq, qbWeights_zero_sq, qbWeights_one_sq] at hrec
  rw [hrec]
  simp only [Nat.cast_ofNat]
  by_cases hm4 : 4 ≤ m
  · have hm1 : 1 ≤ m - 1 := by omega
    have hm0 : 1 ≤ m := by omega
    have hm3 : 3 ≤ m - 1 := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    simp only [hm4, hm1, hm0, hm3, ↓reduceIte, Int.cast_sub, Int.cast_one]
    field_simp [hm_ne, hm1_ne]
    ring
  · by_cases hm3 : m = 3
    · subst hm3; norm_num; ring
    · by_cases hm2 : m = 2
      · subst hm2; norm_num; ring
      · have hnot3 : ¬ 3 ≤ m - 1 := by omega
        have hnot2 : ¬ m - 1 = 2 := by omega
        have hnot1 : ¬ 1 ≤ m - 1 := by omega
        by_cases hm1 : m = 1
        · subst hm1; norm_num
        · have hnotm : ¬ 1 ≤ m := by omega
          simp only [hm4, hm3, hm2, hnot3, hnot2, hnot1, hnotm, ↓reduceIte]
          ring

/-- Exact formula for the third-order difference expression
$1 - 3\|S e_{(0, m)}\|^2 + 3\|S^2 e_{(0, m)}\|^2 - \|S^3 e_{(0, m)}\|^2$. -/
theorem qbShift_delta3_zero {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (m : ℤ) :
    1 - 3 * ‖qbShift a b ha hb hsup_a hsup_b (basisVec (0, m))‖ ^ 2 +
        3 * ‖((qbShift a b ha hb hsup_a hsup_b) ^ 2) (basisVec (0, m))‖ ^ 2 -
        ‖((qbShift a b ha hb hsup_a hsup_b) ^ 3) (basisVec (0, m))‖ ^ 2 =
      if 4 ≤ m then (a m - a (m - 1) - b m - b (m - 1)) / (m : ℝ)
      else if m = 3 then (a 3 - a 2 - b 3 - b 2 - 1) / 3
      else if m = 2 then (a 2 - a 1 + 1 - b 2 - b 1) / 2
      else a m - a (m - 1) - b m - b (m - 1) := by
  rw [qbShift_norm_zero_sq, qbShift_norm_pow_zero_two_sq, qbShift_norm_pow_zero_three_sq]
  by_cases hm4 : 4 ≤ m
  · have hm3 : 3 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    simp only [hm4, hm3, hm2, ↓reduceIte, qbPoly_def]
    field_simp [hm_ne]
    ring
  · by_cases hm3 : m = 3
    · subst hm3; norm_num [qbPoly_def]; ring
    · by_cases hm2 : m = 2
      · subst hm2; norm_num [qbPoly_def]; ring
      · have hnot3 : ¬ 3 ≤ m := by omega
        have hnot2 : ¬ 2 ≤ m := by omega
        simp only [hm4, hm3, hm2, hnot3, hnot2, ↓reduceIte, qbPoly_def]
        ring

/-- For every `n ≥ 1` and `m : ℤ`, the third-order difference expression vanishes at
`e_{(n, m)}` since $k \mapsto \|S^k e_{(n, m)}\|^2$ is quadratic. -/
theorem qbShift_delta3_succ {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (n : ℕ) (m : ℤ) :
    1 - 3 * ‖qbShift a b ha hb hsup_a hsup_b (basisVec (n + 1, m))‖ ^ 2 +
        3 * ‖((qbShift a b ha hb hsup_a hsup_b) ^ 2) (basisVec (n + 1, m))‖ ^ 2 -
        ‖((qbShift a b ha hb hsup_a hsup_b) ^ 3) (basisVec (n + 1, m))‖ ^ 2 = 0 := by
  have h1 := qbShift_norm_pow_succ_sq ha hb hsup_a hsup_b 1 n m
  rw [pow_one] at h1
  rw [h1, qbShift_norm_pow_succ_sq ha hb hsup_a hsup_b 2 n m,
    qbShift_norm_pow_succ_sq ha hb hsup_a hsup_b 3 n m]
  have hne : qbPoly a b m (n : ℝ) ≠ 0 := ne_of_gt (qbPoly_pos ha hb m (Nat.cast_nonneg n))
  field_simp [hne]
  simp only [qbPoly_def]
  push_cast
  ring

/-- Under the coefficient inequality
$a_m - a_{m-1} + \delta_2(m) \le b_m + b_{m-1} + \delta_3(m)$, the weighted shift `qbShift` is a
$3$-expansion. -/
theorem qbShift_isMExpansion_three {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hcond : ∀ m : ℤ,
      a m - a (m - 1) + (if m = 2 then (1 : ℝ) else 0) ≤
        b m + b (m - 1) + (if m = 3 then (1 : ℝ) else 0)) :
    IsMExpansion 3 (qbShift a b ha hb hsup_a hsup_b) := by
  rw [(isWeightedShift_qbShift ha hb hsup_a hsup_b).isMExpansion_iff_basisVec 3]
  intro u
  have hexp :
      (∑ k ∈ Finset.range 4,
        (-1 : ℝ) ^ k * (Nat.choose 3 k : ℝ) *
          ‖((qbShift a b ha hb hsup_a hsup_b) ^ k) (basisVec u)‖ ^ 2) =
      1 - 3 * ‖qbShift a b ha hb hsup_a hsup_b (basisVec u)‖ ^ 2 +
        3 * ‖((qbShift a b ha hb hsup_a hsup_b) ^ 2) (basisVec u)‖ ^ 2 -
        ‖((qbShift a b ha hb hsup_a hsup_b) ^ 3) (basisVec u)‖ ^ 2 := by
    simp [Finset.sum_range_succ, pow_zero, pow_one, ContinuousLinearMap.one_def, norm_basisVec]
    ring
  rw [hexp]
  rcases u with ⟨n, m⟩
  cases n with
  | succ n => rw [qbShift_delta3_succ]
  | zero =>
    rw [qbShift_delta3_zero]
    have hm := hcond m
    by_cases hm4 : 4 ≤ m
    · have hne2 : m ≠ 2 := by omega
      have hne3 : m ≠ 3 := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        linarith
      simp only [hm4, hne2, hne3, ↓reduceIte] at hm ⊢
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le
    · by_cases hm3 : m = 3
      · subst hm3
        norm_num at hm ⊢
        linarith
      · by_cases hm2 : m = 2
        · subst hm2
          norm_num at hm ⊢
          linarith
        · simp only [hm4, hm3, hm2, ↓reduceIte] at hm ⊢
          linarith

/-! ### Divergence of $\alpha_{\boldsymbol{\lambda}}$ and convergence of
$\alpha_{\boldsymbol{\lambda}'}$ -/

private theorem qbWeights_zero_le_one (a b : ℤ → ℝ) (m : ℤ) :
    qbWeights a b (0, m) ≤ 1 := by
  rw [qbWeights_zero]
  split_ifs with hm
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · exact le_rfl

private theorem qbWeights_weightProd_zero_le_one {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m) (n : ℕ) (m : ℤ) :
    weightProd qbTree (qbWeights a b) n (0, m) ≤ 1 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [weightProd_succ, qbTree_par_zero]
    calc qbWeights a b (0, m) * weightProd qbTree (qbWeights a b) n (0, m + 1)
        ≤ 1 * 1 := mul_le_mul (qbWeights_zero_le_one a b m) (ih (m + 1))
          (weightProd_pos (qbWeights_pos ha hb) n (0, m + 1)).le zero_le_one
      _ = 1 := one_mul 1

private theorem qbWeights_weightProd_diag_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m) (k : ℕ) (l : ℤ) :
    (weightProd qbTree (qbWeights a b) (k + 1) (k + 1, l)) ^ 2 =
      qbPoly a b l (k : ℝ) * (qbWeights a b (1, l)) ^ 2 := by
  rw [weightProd_succ', qbTree_parIter]
  have hle : k ≤ k + 1 := Nat.le_succ k
  have hsub : k + 1 - k = 1 := by omega
  simp only [hle, ↓reduceIte, hsub, mul_pow]
  have hwp := qbWeights_weightProd_succ_sq ha hb k 0 l
  simp only [zero_add, Nat.cast_zero, qbPoly_zero, div_one] at hwp
  rw [add_comm 1 k] at hwp
  rw [hwp]

/-- For every `m : ℤ`, $\alpha_{\boldsymbol{\lambda}}((0, m)) = \infty$. -/
theorem qbWeights_alpha_eq_top {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m) (m : ℤ) :
    alpha qbTree (qbWeights a b) (0, m) = ⊤ := by
  let N : ℕ := (-m).toNat + 1
  let M : ℕ := (m + (N : ℤ)).toNat
  have hMN : (M : ℤ) = m + (N : ℤ) := Int.toNat_of_nonneg (by omega)
  have hM_pos : 1 ≤ M := by omega
  let term : ℕ → ℝ≥0∞ := fun n ↦
    ∑' u : qbTree.annulus (0, m) n,
      ENNReal.ofReal
        ((weightProd qbTree (qbWeights a b) n u.1 /
          weightProd qbTree (qbWeights a b) n (0, m)) ^ 2)
  have hterm_ge : ∀ k : ℕ, ENNReal.ofReal (1 / ((M + k : ℕ) : ℝ)) ≤ term (N + k) := by
    intro k
    dsimp only [term]
    rw [qbTree_annulus_zero, tsum_singleton_subtype]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨r, hr⟩ : ∃ r : ℕ, N + k = r + 1 := ⟨N + k - 1, by omega⟩
    have hl : m + ((N + k : ℕ) : ℤ) = ((M + k : ℕ) : ℤ) := by omega
    have hden_pos : 0 < weightProd qbTree (qbWeights a b) (N + k) (0, m) :=
      weightProd_pos (qbWeights_pos ha hb) (N + k) (0, m)
    have hden_le : weightProd qbTree (qbWeights a b) (N + k) (0, m) ≤ 1 :=
      qbWeights_weightProd_zero_le_one ha hb (N + k) m
    have hden_sq_le : (weightProd qbTree (qbWeights a b) (N + k) (0, m)) ^ 2 ≤ 1 := by nlinarith
    have hnum_ge : 1 / ((M + k : ℕ) : ℝ) ≤
        (weightProd qbTree (qbWeights a b) (N + k) (N + k, m + ((N + k : ℕ) : ℤ))) ^ 2 := by
      rw [hl, hr, qbWeights_weightProd_diag_sq ha hb r ((M + k : ℕ) : ℤ), qbWeights_one_sq]
      have hge1 : (1 : ℤ) ≤ ((M + k : ℕ) : ℤ) := by omega
      simp only [hge1, ↓reduceIte, Int.cast_natCast]
      have hp_ge : 1 ≤ qbPoly a b ((M + k : ℕ) : ℤ) (r : ℝ) :=
        one_le_qbPoly ha hb _ (Nat.cast_nonneg r)
      have hpos_inv : 0 ≤ 1 / ((M + k : ℕ) : ℝ) := by positivity
      calc 1 / ((M + k : ℕ) : ℝ)
          = 1 * (1 / ((M + k : ℕ) : ℝ)) := (one_mul _).symm
        _ ≤ qbPoly a b ((M + k : ℕ) : ℤ) (r : ℝ) * (1 / ((M + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_ge hpos_inv
    rw [div_pow]
    calc 1 / ((M + k : ℕ) : ℝ)
        ≤ (weightProd qbTree (qbWeights a b) (N + k) (N + k, m + ((N + k : ℕ) : ℤ))) ^ 2 :=
          hnum_ge
      _ = (weightProd qbTree (qbWeights a b) (N + k) (N + k, m + ((N + k : ℕ) : ℤ))) ^ 2 / 1 :=
          (div_one _).symm
      _ ≤ (weightProd qbTree (qbWeights a b) (N + k) (N + k, m + ((N + k : ℕ) : ℤ))) ^ 2 /
            (weightProd qbTree (qbWeights a b) (N + k) (0, m)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_pos) hden_sq_le
  have hharm : (∑' k : ℕ, ENNReal.ofReal (1 / ((M + k : ℕ) : ℝ))) = ⊤ := by
    by_contra hne
    have hsum : Summable (fun k : ℕ ↦ 1 / ((M + k : ℕ) : ℝ)) :=
      (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (by positivity)
    have hsum' : Summable (fun k : ℕ ↦ ((k + M : ℕ) : ℝ)⁻¹) :=
      hsum.congr fun k ↦ by rw [one_div, Nat.add_comm]
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff M (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).mp hsum')
  have hinj : Function.Injective (fun k : ℕ ↦ N + k) := fun _ _ h ↦ Nat.add_left_cancel h
  have hle_alpha : (∑' k : ℕ, ENNReal.ofReal (1 / ((M + k : ℕ) : ℝ))) ≤
      alpha qbTree (qbWeights a b) (0, m) := by
    rw [alpha_def]
    calc (∑' k : ℕ, ENNReal.ofReal (1 / ((M + k : ℕ) : ℝ)))
        ≤ ∑' k : ℕ, term (N + k) := tsum_le_tsum (Pi.le_def.mpr hterm_ge)
      _ ≤ ∑' n : ℕ, term n := tsum_comp_le_tsum_of_injective hinj term
  rw [hharm] at hle_alpha
  exact top_unique hle_alpha

private theorem qbCauchyDualWeights_zero_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (m : ℤ) :
    (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b) (0, m)) ^ 2 =
      if 1 ≤ m then (m : ℝ) / ((m : ℝ) + 1) else 1 / 4 := by
  rw [cauchyDualWeights_def, qbTree_par_zero, qbShift_norm_zero_sq, div_pow, qbWeights_zero_sq]
  by_cases hm : 1 ≤ m
  · have hm2 : 2 ≤ m + 1 := by omega
    simp only [hm, hm2, ↓reduceIte, one_pow, div_one]
  · have hm2 : ¬ 2 ≤ m + 1 := by omega
    simp only [hm, hm2, ↓reduceIte]
    norm_num

private theorem qbCauchyDualWeights_one_sq {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (m : ℤ) :
    (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b) (1, m)) ^ 2 =
      if 2 ≤ m then 1 / (m : ℝ) else 1 / 4 := by
  rw [cauchyDualWeights_def, qbTree_par_succ, qbShift_norm_zero_sq, div_pow, qbWeights_one_sq]
  by_cases hm2 : 2 ≤ m
  · have hm1 : 1 ≤ m := by omega
    simp only [hm2, hm1, ↓reduceIte, one_pow, div_one]
  · by_cases hm1 : 1 ≤ m
    · have hmeq : m = 1 := by omega
      subst hmeq; norm_num
    · simp only [hm2, hm1, ↓reduceIte]
      norm_num

private theorem qbCauchyDualWeights_succ_succ_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (n : ℕ) (m : ℤ) :
    (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b) (n + 2, m)) ^ 2 =
      qbPoly a b m (n : ℝ) / qbPoly a b m ((n + 1 : ℕ) : ℝ) := by
  rw [cauchyDualWeights_def, qbTree_par_succ]
  have h1 := qbShift_norm_pow_succ_sq ha hb hsup_a hsup_b 1 n m
  rw [pow_one] at h1
  rw [h1, div_pow, qbWeights_succ_succ_sq ha hb n m]
  have hnum_ne : qbPoly a b m ((n + 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (qbPoly_pos ha hb m (Nat.cast_nonneg _))
  have hden_ne : qbPoly a b m (n : ℝ) ≠ 0 :=
    ne_of_gt (qbPoly_pos ha hb m (Nat.cast_nonneg _))
  field_simp [hnum_ne, hden_ne]

private theorem qbCauchyDual_weightProd_branch_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (k : ℕ) (l : ℤ) :
    (weightProd qbTree
      (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
      k (k + 1, l)) ^ 2 = 1 / qbPoly a b l (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [weightProd_succ, qbTree_par_succ, mul_pow,
      qbCauchyDualWeights_succ_succ_sq ha hb hsup_a hsup_b k l, ih]
    have hne : qbPoly a b l (k : ℝ) ≠ 0 := ne_of_gt (qbPoly_pos ha hb l (Nat.cast_nonneg k))
    field_simp [hne]

private theorem qbCauchyDual_weightProd_spine_one_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (n : ℕ) :
    (weightProd qbTree
      (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
      n (0, 1)) ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : qbTree.parIter n (0, 1) = (0, (n + 1 : ℤ)) := by
      rw [qbTree_parIter]
      split_ifs with h
      · have hn0 : n = 0 := by omega
        subst hn0; simp
      · exact Prod.ext rfl (by omega)
    rw [weightProd_succ', h0, mul_pow, ih,
      qbCauchyDualWeights_zero_sq ha hb hsup_a hsup_b (n + 1 : ℤ)]
    have hge1 : (1 : ℤ) ≤ (n + 1 : ℤ) := by omega
    simp only [hge1, ↓reduceIte]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]

private theorem qbCauchyDual_ratio_one_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (k : ℕ) :
    (weightProd qbTree
        (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
        (k + 1) (k + 1, 1 + ((k + 1 : ℕ) : ℤ)) /
      weightProd qbTree
        (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
        (k + 1) (0, 1)) ^ 2 = 1 / qbPoly a b ((k + 2 : ℕ) : ℤ) (k : ℝ) := by
  have hl : (1 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by omega
  rw [hl, div_pow, weightProd_succ', qbTree_parIter]
  have hle : k ≤ k + 1 := Nat.le_succ k
  have hsub : k + 1 - k = 1 := by omega
  simp only [hle, ↓reduceIte, hsub, mul_pow]
  rw [qbCauchyDual_weightProd_branch_sq ha hb hsup_a hsup_b k ((k + 2 : ℕ) : ℤ),
    qbCauchyDualWeights_one_sq ha hb hsup_a hsup_b ((k + 2 : ℕ) : ℤ),
    qbCauchyDual_weightProd_spine_one_sq ha hb hsup_a hsup_b (k + 1)]
  have hge2 : (2 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by omega
  simp only [hge2, ↓reduceIte, Int.cast_natCast]
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hadd : k + 1 + 1 = k + 2 := by omega
  rw [hadd]
  field_simp [hne]

private theorem summable_inv_one_add_c_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ 1 / (1 + c * (k : ℝ) ^ 2)) := by
  have hp : Summable (fun k : ℕ ↦ c⁻¹ * ((k : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left c⁻¹
  have h0 : Summable (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      simp [hk]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hp.add h0)
  cases k with
  | zero => simp
  | succ k =>
    have hpos : 0 < c * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    calc 1 / (1 + c * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ 1 / (c * ((k + 1 : ℕ) : ℝ) ^ 2) := one_div_le_one_div_of_le hpos (by linarith)
      _ = c⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [one_div, mul_inv]

/-- Convergence of $\alpha_{\boldsymbol{\lambda}'}((0, 1))$ for the Cauchy dual weights
$\boldsymbol{\lambda}'$ when $\inf_{m \in \mathbb{Z}} b_m > 0$. -/
theorem qbWeights_cauchyDual_alpha_lt_top {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hinf_b : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ, c ≤ b m) :
    alpha qbTree
      (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
      (0, 1) < ⊤ := by
  rcases hinf_b with ⟨c, hc, hcb⟩
  let lam' := cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b)
  let term : ℕ → ℝ≥0∞ := fun n ↦
    ∑' u : qbTree.annulus (0, 1) n,
      ENNReal.ofReal ((weightProd qbTree lam' n u.1 / weightProd qbTree lam' n (0, 1)) ^ 2)
  rw [alpha_def]
  change (∑' n : ℕ, term n) < ⊤
  have hsplit : (∑' n : ℕ, term n) = term 0 + ∑' k : ℕ, term (k + 1) := by
    have h := (Summable.sum_add_tsum_nat_add' (f := term) (k := 1) CompleteLattice.summable).symm
    simpa [Finset.sum_range_one] using h
  rw [hsplit]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · dsimp only [term]
    rw [RootlessDirectedTree.annulus_zero, tsum_singleton_subtype]
    simp
  · have hbound : (∑' k : ℕ, term (k + 1)) ≤
        ∑' k : ℕ, ENNReal.ofReal (1 / (1 + c * (k : ℝ) ^ 2)) := by
      refine tsum_le_tsum (Pi.le_def.mpr fun k ↦ ?_)
      dsimp only [term]
      rw [qbTree_annulus_zero, tsum_singleton_subtype]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [qbCauchyDual_ratio_one_sq ha hb hsup_a hsup_b k]
      have hden_pos : 0 < 1 + c * (k : ℝ) ^ 2 := by positivity
      refine one_div_le_one_div_of_le hden_pos ?_
      rw [qbPoly_def]
      have ha_nn : 0 ≤ a ((k + 2 : ℕ) : ℤ) * (k : ℝ) :=
        mul_nonneg (ha _).le (Nat.cast_nonneg k)
      have hb_le : c * (k : ℝ) ^ 2 ≤ b ((k + 2 : ℕ) : ℤ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hcb _) (sq_nonneg _)
      linarith
    have hsum_lt : (∑' k : ℕ, ENNReal.ofReal (1 / (1 + c * (k : ℝ) ^ 2))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_inv_one_add_c_sq hc)]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hbound hsum_lt

private theorem qbCauchyDual_ratio_zero_one_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    (weightProd qbTree
        (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
        1 (1, 1) /
      weightProd qbTree
        (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
        1 (0, 0)) ^ 2 = 1 := by
  simp only [weightProd_one, div_pow,
    qbCauchyDualWeights_one_sq ha hb hsup_a hsup_b 1,
    qbCauchyDualWeights_zero_sq ha hb hsup_a hsup_b 0]
  norm_num

private theorem qbCauchyDual_ratio_zero_succ_succ_sq {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) (k : ℕ) :
    (weightProd qbTree
        (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
        (k + 2) (k + 2, ((k + 2 : ℕ) : ℤ)) /
      weightProd qbTree
        (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
        (k + 2) (0, 0)) ^ 2 = 4 / qbPoly a b ((k + 2 : ℕ) : ℤ) ((k + 1 : ℕ) : ℝ) := by
  rw [div_pow]
  have hnum : (weightProd qbTree
      (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
      (k + 2) (k + 2, ((k + 2 : ℕ) : ℤ))) ^ 2 =
      (1 / qbPoly a b ((k + 2 : ℕ) : ℤ) ((k + 1 : ℕ) : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ)) := by
    rw [weightProd_succ', qbTree_parIter]
    have hle : k + 1 ≤ k + 2 := Nat.le_succ _
    have hsub : k + 2 - (k + 1) = 1 := by omega
    simp only [hle, ↓reduceIte, hsub, mul_pow]
    rw [qbCauchyDual_weightProd_branch_sq ha hb hsup_a hsup_b (k + 1) ((k + 2 : ℕ) : ℤ),
      qbCauchyDualWeights_one_sq ha hb hsup_a hsup_b ((k + 2 : ℕ) : ℤ)]
    have hge2 : (2 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by omega
    simp only [hge2, ↓reduceIte, Int.cast_natCast]
  have hden : (weightProd qbTree
      (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
      (k + 2) (0, 0)) ^ 2 = (1 / 4) * (1 / ((k + 2 : ℕ) : ℝ)) := by
    rw [weightProd_succ, qbTree_par_zero, zero_add, mul_pow,
      qbCauchyDualWeights_zero_sq ha hb hsup_a hsup_b 0,
      qbCauchyDual_weightProd_spine_one_sq ha hb hsup_a hsup_b (k + 1)]
    have hadd : k + 1 + 1 = k + 2 := by omega
    rw [hadd]
    norm_num
  rw [hnum, hden]
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp_ne : qbPoly a b ((k + 2 : ℕ) : ℤ) ((k + 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (qbPoly_pos ha hb _ (Nat.cast_nonneg _))
  field_simp [hne, hp_ne]

/-- Exact values of the `n = 1` and `n = 2` summands in $\alpha_{\boldsymbol{\lambda}'}((0, 0))$,
showing that they equal `1` and `4 / p_2(1)` rather than `1 / p_2(0)` and `1 / p_3(1)`. -/
theorem qbWeights_cauchyDual_alpha_zero_terms {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    (∑' u : qbTree.annulus (0, 0) 1,
      ENNReal.ofReal
        ((weightProd qbTree
            (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
            1 u.1 /
          weightProd qbTree
            (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
            1 (0, 0)) ^ 2)) = 1 ∧
    (∑' u : qbTree.annulus (0, 0) 2,
      ENNReal.ofReal
        ((weightProd qbTree
            (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
            2 u.1 /
          weightProd qbTree
            (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
            2 (0, 0)) ^ 2)) = ENNReal.ofReal (4 / qbPoly a b 2 1) := by
  constructor
  · rw [qbTree_annulus_zero, tsum_singleton_subtype]
    simp only [zero_add, Nat.cast_one]
    rw [qbCauchyDual_ratio_zero_one_sq ha hb hsup_a hsup_b]
    simp
  · rw [qbTree_annulus_zero, tsum_singleton_subtype]
    simp only [zero_add]
    simpa using congrArg ENNReal.ofReal
      (qbCauchyDual_ratio_zero_succ_succ_sq ha hb hsup_a hsup_b 0)

/-- Convergence of $\alpha_{\boldsymbol{\lambda}'}((0, 0))$ for the Cauchy dual weights
$\boldsymbol{\lambda}'$ when $\inf_{m \in \mathbb{Z}} b_m > 0$. -/
theorem qbWeights_cauchyDual_alpha_zero_lt_top {a b : ℤ → ℝ}
    (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hinf_b : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ, c ≤ b m) :
    alpha qbTree
      (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
      (0, 0) < ⊤ := by
  rcases hinf_b with ⟨c, hc, hcb⟩
  let lam' := cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b)
  let term : ℕ → ℝ≥0∞ := fun n ↦
    ∑' u : qbTree.annulus (0, 0) n,
      ENNReal.ofReal ((weightProd qbTree lam' n u.1 / weightProd qbTree lam' n (0, 0)) ^ 2)
  rw [alpha_def]
  change (∑' n : ℕ, term n) < ⊤
  have hsplit : (∑' n : ℕ, term n) = (term 0 + term 1) + ∑' k : ℕ, term (k + 2) := by
    have h := (Summable.sum_add_tsum_nat_add' (f := term) (k := 2) CompleteLattice.summable).symm
    simpa [Finset.sum_range_succ] using h
  rw [hsplit]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp only [term]
    rw [RootlessDirectedTree.annulus_zero, tsum_singleton_subtype]
    simp
  · have h1 := (qbWeights_cauchyDual_alpha_zero_terms ha hb hsup_a hsup_b).1
    change term 1 = 1 at h1
    rw [h1]
    exact ENNReal.one_lt_top
  · have hbound : (∑' k : ℕ, term (k + 2)) ≤
        ∑' k : ℕ, ENNReal.ofReal (4 * (1 / (1 + c * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
      refine tsum_le_tsum (Pi.le_def.mpr fun k ↦ ?_)
      dsimp only [term]
      rw [qbTree_annulus_zero, tsum_singleton_subtype]
      simp only [zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [qbCauchyDual_ratio_zero_succ_succ_sq ha hb hsup_a hsup_b k, mul_one_div]
      have hden_pos : 0 < 1 + c * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      refine div_le_div_of_nonneg_left (by norm_num) hden_pos ?_
      rw [qbPoly_def]
      have ha_nn : 0 ≤ a ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℝ) :=
        mul_nonneg (ha _).le (Nat.cast_nonneg _)
      have hb_le : c * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ b ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hcb _) (sq_nonneg _)
      linarith
    have hsum : Summable (fun k : ℕ ↦ 4 * (1 / (1 + c * ((k + 1 : ℕ) : ℝ) ^ 2))) :=
      ((summable_inv_one_add_c_sq hc).comp_injective Nat.succ_injective).mul_left 4
    have hsum_lt :
        (∑' k : ℕ, ENNReal.ofReal (4 * (1 / (1 + c * ((k + 1 : ℕ) : ℝ) ^ 2)))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hbound hsum_lt

/-- Explicit counterexample to the literal displayed identity
$\alpha_{\boldsymbol{\lambda}'}((0, 0)) = \sum_{n = 1}^\infty 1 / p_{n + 1}(n - 1)$
in the proof of Proposition 5.1 (`Wold-rootless.tex:1092-1094`): at $a_m = b_m = 1$,
$\alpha_{\boldsymbol{\lambda}'}((0, 0)) \ge 1 + 1 + 4/3 = 10/3$ whereas
$\sum_{k = 0}^\infty 1 / p_{k + 2}(k) \le 1 + \sum_{k = 1}^\infty 1 / (k(k + 1)) = 2$. -/
theorem qbWeights_cauchyDual_alpha_zero_ne_displayed :
    let ha : ∀ _ : ℤ, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
    let hbdd : BddAbove (Set.range (fun _ : ℤ ↦ (1 : ℝ))) :=
      ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    let lam' := cauchyDualWeights qbTree (qbWeights (fun _ ↦ 1) (fun _ ↦ 1))
      (qbShift (fun _ ↦ 1) (fun _ ↦ 1) ha ha hbdd hbdd)
    alpha qbTree lam' (0, 0) ≠
      ∑' k : ℕ, ENNReal.ofReal (1 / qbPoly (fun _ ↦ 1) (fun _ ↦ 1) ((k + 2 : ℕ) : ℤ) (k : ℝ)) := by
  intro ha hbdd lam' heq
  let term : ℕ → ℝ≥0∞ := fun n ↦
    ∑' u : qbTree.annulus (0, 0) n,
      ENNReal.ofReal ((weightProd qbTree lam' n u.1 / weightProd qbTree lam' n (0, 0)) ^ 2)
  have hge : ENNReal.ofReal (10 / 3) ≤ alpha qbTree lam' (0, 0) := by
    rw [alpha_def]
    change ENNReal.ofReal (10 / 3) ≤ ∑' n : ℕ, term n
    have hsum3 : term 0 + term 1 + term 2 ≤ ∑' n : ℕ, term n := by
      have h := (Summable.sum_add_tsum_nat_add' (f := term) (k := 3) CompleteLattice.summable).symm
      rw [h]
      have hs : ∑ i ∈ Finset.range 3, term i = term 0 + term 1 + term 2 := by
        simp [Finset.sum_range_succ]
      rw [hs]
      exact le_self_add
    have ht0 : term 0 = 1 := by
      dsimp only [term]
      rw [RootlessDirectedTree.annulus_zero, tsum_singleton_subtype]
      simp
    have ht12 := qbWeights_cauchyDual_alpha_zero_terms ha ha hbdd hbdd
    have ht1 : term 1 = 1 := ht12.1
    have ht2 : term 2 = ENNReal.ofReal (4 / 3) := by
      have h2 : term 2 = ENNReal.ofReal (4 / qbPoly (fun _ ↦ 1) (fun _ ↦ 1) 2 1) := ht12.2
      rw [h2, qbPoly_def]
      norm_num
    rw [ht0, ht1, ht2] at hsum3
    have heq10 : ENNReal.ofReal (10 / 3) = (1 : ℝ≥0∞) + 1 + ENNReal.ofReal (4 / 3) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [heq10]
    exact hsum3
  have hle :
      (∑' k : ℕ, ENNReal.ofReal (1 / qbPoly (fun _ ↦ 1) (fun _ ↦ 1) ((k + 2 : ℕ) : ℤ) (k : ℝ))) ≤
        ENNReal.ofReal 2 := by
    let g : ℕ → ℝ := fun k ↦ 1 / qbPoly (fun _ ↦ 1) (fun _ ↦ 1) ((k + 2 : ℕ) : ℤ) (k : ℝ)
    let f : ℕ → ℝ := fun k ↦
      if k = 0 then 1 else 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)
    have hf_hasSum : HasSum f 2 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), f k = 2 - 1 / ((n + 1 : ℕ) : ℝ) := by
          intro n
          induction n with
          | zero => simp [f]; norm_num
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [f, Nat.succ_ne_zero, ↓reduceIte]
            ring
        have htend : Filter.Tendsto (fun n : ℕ ↦ 2 - 1 / ((n + 1 : ℕ) : ℝ))
            Filter.atTop (nhds 2) := by
          simpa using tendsto_const_nhds.sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have htend' : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k)
            Filter.atTop (nhds 2) := htend.congr fun n ↦ (hpart n).symm
        exact (Filter.tendsto_add_atTop_iff_nat 1).mp htend'
      · intro k
        cases k with
        | zero => simp [f]
        | succ k =>
          simp only [f, Nat.succ_ne_zero, ↓reduceIte]
          have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
          linarith [one_div_le_one_div_of_le h1 h2]
    have hgf : ∀ k : ℕ, g k ≤ f k := by
      intro k
      cases k with
      | zero => simp [g, f, qbPoly_def]
      | succ k =>
        simp only [g, f, Nat.succ_ne_zero, ↓reduceIte, qbPoly_def, one_mul]
        have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
            1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hpos1.ne', hpos2.ne']
          push_cast
          ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
        push_cast
        nlinarith
    have hg_sum : Summable g :=
      Summable.of_nonneg_of_le (fun k ↦ by dsimp [g]; rw [qbPoly_def]; positivity) hgf
        hf_hasSum.summable
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [g]; rw [qbPoly_def]; positivity) hg_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑' k : ℕ, g k ≤ ∑' k : ℕ, f k := hg_sum.tsum_le_tsum hgf hf_hasSum.summable
      _ = 2 := hf_hasSum.tsum_eq
  rw [heq] at hge
  have hcontra : ENNReal.ofReal (10 / 3) ≤ ENNReal.ofReal 2 := le_trans hge hle
  have hreal : (10 / 3 : ℝ) ≤ 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hcontra
  norm_num at hreal

end Papers.arxiv_2501_01296
