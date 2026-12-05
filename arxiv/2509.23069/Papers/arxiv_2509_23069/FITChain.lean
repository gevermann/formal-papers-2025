module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

/-!
# Fruit-Inosculated-Tree Markov Chains

This module formalizes fruit-inosculated-tree (FIT) discrete-time Markov chains, including strict
and weak parameter tuples, the finite tree-and-fruit state space, the transition matrix with
upward drift $\eta = 1 - \varepsilon$, stochasticity, irreducibility, aperiodicity, primitivity,
unique stationary probability distributions, canonical Markov kernels, path laws, and fruit
entrance and return times.

## Main declarations

* `IsFITParams`, `isFITParams_iff_sup'`, `IsWeakFITParams`, `IsFITParams.isWeakFITParams`:
  strict ($\ell_{i+1} \le \ell_0$) and weak ($\ell_{i+1} \le \ell_0 + 1$) FIT parameter predicates
  for tuples $(k, \ell, \rho)$.
* `isFITParams_erratumCounterexample`, `isFITParams_canonicalWitness`: concrete strict FIT parameter
  witnesses with $\ell_1 = 1$ and $2 \le \ell_1$, respectively.
* `FITState`, `fitStateEquivSum`, `card_fitState`, `sum_fitState`:
  FIT state space (`trunk`, `branch`, `fruit`), decomposition equivalence, explicit cardinality
  $(\ell_0 + 1) + \sum_{i=0}^{k-1} (\ell_{i+1} - 1) + 1$, and summation formula.
* `fitMatrix`, `pow_fitMatrix_trunk_zero_fruit_eq_zero`, `pow_one_sub_le_pow_fitMatrix_trunk`,
  `one_sub_mul_le_pow_fitMatrix_trunk`:
  FIT transition matrix $P$, root-to-fruit reachability bound $P^t(x_0, z) = 0$ for
  $t \le \ell_0$, and trunk-climbing probability bounds $(1 - \varepsilon)^j \le P^j(x_0, x_j)$
  and $1 - j\varepsilon \le P^j(x_0, x_j)$.
* `isStochasticMatrix_fitMatrix`, `isIrreducible_fitMatrix`, `isAperiodic_fitMatrix`,
  `isPrimitive_fitMatrix`:
  row-stochasticity, irreducibility, aperiodicity, and primitivity of `fitMatrix`.
* `fitRowStochastic`, `fitKernel`, `fitKernel_apply_singleton`, `fitKernel_pow_apply_singleton`,
  `isIrreducible_fitKernel`, `isAperiodic_fitKernel`:
  canonical Markov transition kernel of the FIT chain, singleton transition bridges,
  irreducibility, and aperiodicity.
* `existsUnique_isStationaryMeasure_fitMatrix`, `fitStationary`, `isProbDist_fitStationary`,
  `isStationaryMeasure_fitStationary`, `eq_fitStationary_of_isStationaryMeasure`,
  `invariant_fitStationary`, `fitStationary_pos`:
  existence, uniqueness, kernel invariance, and strict positivity of the stationary probability
  distribution $\pi_\varepsilon$.
* `fitLaw`, `fitHitFruit`, `fitReturnFruit`, `fitLaw_eval_eq_pow`, `fitLaw_real_eval_eq_pow`,
  `fitLaw_real_trunk_zero_fruit_eq_zero`, `one_sub_mul_le_fitLaw_trunk`:
  Dirac-started path law $\mathbb{P}_x$, fruit entrance time $T_z$, positive return time $T_z^+$,
  and time-$t$ marginal bridges.

## Source correspondence

`main.tex`:
* Parameter set $\mathcal{P}$ (`main.tex:399-401`): `IsFITParams`, `isFITParams_iff_sup'`,
  `IsWeakFITParams`, `IsFITParams.isWeakFITParams`, `isFITParams_erratumCounterexample`,
  `isFITParams_canonicalWitness`.
* `\label{def: FITstates}`: `FITState`, `fitStateEquivSum`, `card_fitState`, `sum_fitState`.
* `\label{def: FIT Markov chains}`: `fitMatrix`, `pow_fitMatrix_trunk_zero_fruit_eq_zero`,
  `pow_one_sub_le_pow_fitMatrix_trunk`, `one_sub_mul_le_pow_fitMatrix_trunk`,
  `isStochasticMatrix_fitMatrix`, `isIrreducible_fitMatrix`, `isAperiodic_fitMatrix`,
  `isPrimitive_fitMatrix`, `fitRowStochastic`, `fitKernel`, `fitKernel_apply_singleton`,
  `fitKernel_pow_apply_singleton`, `isIrreducible_fitKernel`, `isAperiodic_fitKernel`,
  `existsUnique_isStationaryMeasure_fitMatrix`, `fitStationary`, `fitStationary_pos`, `fitLaw`,
  `fitHitFruit`, `fitReturnFruit`, `fitLaw_eval_eq_pow`, `fitLaw_real_eval_eq_pow`,
  `fitLaw_real_trunk_zero_fruit_eq_zero`, `one_sub_mul_le_fitLaw_trunk`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal Topology

/-! ### 1. FIT parameter tuples -/

section Parameters

/-- Strict FIT parameter predicate $\mathcal{P}$: $k \ge 2$, positive lengths $\ell_i \ge 1$ with
$\ell_{i+1} \le \ell_0$ and $\ell_1 < \dots < \ell_k$, and strictly positive weights $\rho_i > 0$
summing to $1$. -/
def IsFITParams (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) : Prop :=
  2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ (∀ i : Fin k, ℓ i.succ ≤ ℓ 0) ∧
    StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1

lemma isFITParams_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) :
    IsFITParams k ℓ ρ = (2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ (∀ i : Fin k, ℓ i.succ ≤ ℓ 0) ∧
      StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1) := rfl

@[simp, grind =]
lemma isFITParams_iff {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} :
    IsFITParams k ℓ ρ ↔ 2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ (∀ i : Fin k, ℓ i.succ ≤ ℓ 0) ∧
      StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1 := Iff.rfl

/-- Equivalence of `IsFITParams` with the supremum formulation
$\ell_0 = \max_{0 \le i \le k} \ell_i$. -/
theorem isFITParams_iff_sup' {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} :
    IsFITParams k ℓ ρ ↔
      2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ ℓ 0 = univ.sup' univ_nonempty ℓ ∧
        StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1 := by
  rw [isFITParams_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun h ↦ le_antisymm (le_sup' ℓ (mem_univ 0)) ?_,
    fun h i ↦ h ▸ le_sup' ℓ (mem_univ i.succ)⟩
  exact sup'_le _ _ fun i _ ↦ Fin.cases le_rfl h i

/-- Weak FIT parameter predicate relaxing $\ell_{i+1} \le \ell_0$ to
$\ell_{i+1} \le \ell_0 + 1$. -/
def IsWeakFITParams (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) : Prop :=
  2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ (∀ i : Fin k, ℓ i.succ ≤ ℓ 0 + 1) ∧
    StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1

lemma isWeakFITParams_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) :
    IsWeakFITParams k ℓ ρ = (2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ (∀ i : Fin k, ℓ i.succ ≤ ℓ 0 + 1) ∧
      StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1) := rfl

@[simp, grind =]
lemma isWeakFITParams_iff {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} :
    IsWeakFITParams k ℓ ρ ↔ 2 ≤ k ∧ (∀ i, 1 ≤ ℓ i) ∧ (∀ i : Fin k, ℓ i.succ ≤ ℓ 0 + 1) ∧
      StrictMono (fun i : Fin k ↦ ℓ i.succ) ∧ (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1 := Iff.rfl

/-- Every strict FIT parameter tuple satisfies `IsWeakFITParams`. -/
theorem IsFITParams.isWeakFITParams {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    (h : IsFITParams k ℓ ρ) : IsWeakFITParams k ℓ ρ :=
  ⟨h.1, h.2.1, fun i ↦ (h.2.2.1 i).trans (Nat.le_succ _), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

namespace IsWeakFITParams

section Accessors
variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}

lemma two_le_k (h : IsWeakFITParams k ℓ ρ) : 2 ≤ k := h.1
lemma k_pos (h : IsWeakFITParams k ℓ ρ) : 0 < k := by have := h.two_le_k; omega
lemma one_le_ell (h : IsWeakFITParams k ℓ ρ) (i : Fin (k + 1)) : 1 ≤ ℓ i := h.2.1 i
lemma ell_pos (h : IsWeakFITParams k ℓ ρ) (i : Fin (k + 1)) : 0 < ℓ i := h.one_le_ell i
lemma ell_succ_le (h : IsWeakFITParams k ℓ ρ) (i : Fin k) : ℓ i.succ ≤ ℓ 0 + 1 := h.2.2.1 i
lemma strictMono_ell_succ (h : IsWeakFITParams k ℓ ρ) : StrictMono (fun i : Fin k ↦ ℓ i.succ) :=
  h.2.2.2.1
lemma injective_ell_succ (h : IsWeakFITParams k ℓ ρ) :
    Function.Injective (fun i : Fin k ↦ ℓ i.succ) :=
  h.strictMono_ell_succ.injective
lemma rho_pos (h : IsWeakFITParams k ℓ ρ) (i : Fin k) : 0 < ρ i := h.2.2.2.2.1 i
lemma rho_nonneg (h : IsWeakFITParams k ℓ ρ) (i : Fin k) : 0 ≤ ρ i := (h.rho_pos i).le
lemma sum_rho (h : IsWeakFITParams k ℓ ρ) : ∑ i, ρ i = 1 := h.2.2.2.2.2
lemma isProbDist_rho (h : IsWeakFITParams k ℓ ρ) : IsProbDist ρ :=
  isProbDist_iff.mpr ⟨h.rho_nonneg, h.sum_rho⟩

/-- Every branch of nonzero index $i > 0$ has length $\ell_{i+1} \ge 2$. -/
lemma two_le_ell_succ_of_pos (h : IsWeakFITParams k ℓ ρ) {i : Fin k} (hi : 0 < (i : ℕ)) :
    2 ≤ ℓ i.succ := by
  have h0 : (⟨0, h.k_pos⟩ : Fin k) < i := hi
  have hlt : ℓ (⟨0, h.k_pos⟩ : Fin k).succ < ℓ i.succ := h.strictMono_ell_succ h0
  have h1 := h.one_le_ell (⟨0, h.k_pos⟩ : Fin k).succ
  omega

/-- If $\ell_{i+1} = 1$, then $i$ must be the first branch index $0$. -/
lemma val_eq_zero_of_ell_succ_eq_one (h : IsWeakFITParams k ℓ ρ) {i : Fin k} (hi : ℓ i.succ = 1) :
    (i : ℕ) = 0 := by
  by_contra hne
  have h2 := h.two_le_ell_succ_of_pos (Nat.pos_of_ne_zero hne)
  omega

/-- Under `2 ≤ ℓ 1`, every branch $i$ has length $\ell_{i+1} \ge 2$. -/
lemma two_le_ell_succ_of_two_le_ell_one (h : IsWeakFITParams k ℓ ρ) (h1 : 2 ≤ ℓ 1) (i : Fin k) :
    2 ≤ ℓ i.succ := by
  have hk : 1 < k + 1 := by have := h.two_le_k; omega
  have h0_eq : (⟨0, h.k_pos⟩ : Fin k).succ = (1 : Fin (k + 1)) := by
    ext; simp [Nat.mod_eq_of_lt hk]
  rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hipos
  · have hi : i = ⟨0, h.k_pos⟩ := Fin.ext hi0.symm
    rwa [hi, h0_eq]
  · exact h.two_le_ell_succ_of_pos hipos

end Accessors

end IsWeakFITParams

/-- Concrete strict FIT parameter tuple $(2, (100, 1, 100), (1/2, 1/2)) \in \mathcal{P}$ with
short first branch $\ell_1 = 1$. -/
theorem isFITParams_erratumCounterexample :
    IsFITParams 2 ![100, 1, 100] ![1 / 2, 1 / 2] := by
  rw [isFITParams_iff]
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

/-- Canonical strict FIT parameter tuple $(2, (3, 2, 3), (1/2, 1/2)) \in \mathcal{P}$ satisfying
both `IsFITParams` and $2 \le \ell_1$. -/
theorem isFITParams_canonicalWitness :
    IsFITParams 2 ![3, 2, 3] ![1 / 2, 1 / 2] := by
  rw [isFITParams_iff]
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

end Parameters

/-! ### 2. FIT state space and transition matrix -/

section StateAndMatrix

/-- Fruit-inosculated-tree state space with trunk states $x_0, \dots, x_{\ell_0}$, branch states
$y_{\ell_0 + 1 + r}^{i+1}$ for $0 \le r < \ell_{i+1} - 1$, and unique fruit state $z$. -/
inductive FITState (k : ℕ) (ℓ : Fin (k + 1) → ℕ) : Type
  /-- Trunk state $x_j$ at distance $0 \le j \le \ell_0$ from the root $x_0$. -/
  | trunk (j : Fin (ℓ 0 + 1))
  /-- Branch state $y_{\ell_0 + 1 + r}^{i+1}$ on branch $i$ ($0 \le r < \ell_{i+1} - 1$). -/
  | branch (i : Fin k) (r : Fin (ℓ i.succ - 1))
  /-- Unique fruit state $z$ where all branches merge. -/
  | fruit
  deriving DecidableEq

/-- Canonical decomposition equivalence for `FITState k ℓ`. -/
def fitStateEquivSum (k : ℕ) (ℓ : Fin (k + 1) → ℕ) :
    FITState k ℓ ≃ Fin (ℓ 0 + 1) ⊕ (Σ i : Fin k, Fin (ℓ i.succ - 1)) ⊕ Unit where
  toFun
    | .trunk j => .inl j
    | .branch i r => .inr (.inl ⟨i, r⟩)
    | .fruit => .inr (.inr ())
  invFun
    | .inl j => .trunk j
    | .inr (.inl ⟨i, r⟩) => .branch i r
    | .inr (.inr ()) => .fruit
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | (⟨i, r⟩ | ⟨⟩) <;> rfl

@[simp, grind =] lemma fitStateEquivSum_trunk (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (j : Fin (ℓ 0 + 1)) :
    fitStateEquivSum k ℓ (.trunk j) = .inl j := rfl
@[simp, grind =] lemma fitStateEquivSum_branch (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (i : Fin k)
    (r : Fin (ℓ i.succ - 1)) : fitStateEquivSum k ℓ (.branch i r) = .inr (.inl ⟨i, r⟩) := rfl
@[simp, grind =] lemma fitStateEquivSum_fruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) :
    fitStateEquivSum k ℓ .fruit = .inr (.inr ()) := rfl
@[simp, grind =] lemma fitStateEquivSum_symm_inl (k : ℕ) (ℓ : Fin (k + 1) → ℕ)
    (j : Fin (ℓ 0 + 1)) : (fitStateEquivSum k ℓ).symm (.inl j) = .trunk j := rfl
@[simp, grind =] lemma fitStateEquivSum_symm_inr_inl (k : ℕ) (ℓ : Fin (k + 1) → ℕ)
    (p : Σ i : Fin k, Fin (ℓ i.succ - 1)) :
    (fitStateEquivSum k ℓ).symm (.inr (.inl p)) = .branch p.1 p.2 := rfl
@[simp, grind =] lemma fitStateEquivSum_symm_inr_inr (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (u : Unit) :
    (fitStateEquivSum k ℓ).symm (.inr (.inr u)) = .fruit := rfl

/-- Finite enumeration of `FITState k ℓ` via `fitStateEquivSum`. -/
instance instFintypeFITState (k : ℕ) (ℓ : Fin (k + 1) → ℕ) : Fintype (FITState k ℓ) :=
  Fintype.ofEquiv _ (fitStateEquivSum k ℓ).symm

/-- Nonemptiness of `FITState k ℓ` witnessed by `FITState.fruit`. -/
instance instNonemptyFITState (k : ℕ) (ℓ : Fin (k + 1) → ℕ) : Nonempty (FITState k ℓ) :=
  ⟨.fruit⟩

/-- Discrete measurable space structure on `FITState k ℓ`. -/
instance instMeasurableSpaceFITState (k : ℕ) (ℓ : Fin (k + 1) → ℕ) :
    MeasurableSpace (FITState k ℓ) := ⊤

/-- Every subset of `FITState k ℓ` is measurable. -/
instance instDiscreteMeasurableSpaceFITState (k : ℕ) (ℓ : Fin (k + 1) → ℕ) :
    DiscreteMeasurableSpace (FITState k ℓ) := ⟨fun _ ↦ trivial⟩

/-- Explicit cardinality of `FITState k ℓ`: $(\ell_0 + 1)$ trunk states,
$\sum_{i=0}^{k-1} (\ell_{i+1} - 1)$ branch states, and $1$ fruit state. -/
@[simp, grind =]
theorem card_fitState (k : ℕ) (ℓ : Fin (k + 1) → ℕ) :
    Fintype.card (FITState k ℓ) = (ℓ 0 + 1) + (∑ i : Fin k, (ℓ i.succ - 1)) + 1 := by
  rw [Fintype.card_congr (fitStateEquivSum k ℓ)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, add_assoc]

/-- Decomposition of a finite sum over `FITState k ℓ` into trunk, branch, and fruit terms. -/
theorem sum_fitState {M : Type*} [AddCommMonoid M] {k : ℕ} {ℓ : Fin (k + 1) → ℕ}
    (f : FITState k ℓ → M) :
    ∑ x : FITState k ℓ, f x =
      (∑ j : Fin (ℓ 0 + 1), f (.trunk j)) +
        (∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1), f (.branch i r)) + f .fruit := by
  rw [← (fitStateEquivSum k ℓ).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, add_assoc]
  rfl

/-- Transition matrix of the fruit-inosculated-tree Markov chain with parameters
$(k, \ell, \rho, \varepsilon)$ and upward drift $\eta = 1 - \varepsilon$. -/
noncomputable def fitMatrix (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    Matrix (FITState k ℓ) (FITState k ℓ) ℝ
  | .trunk j₁, .trunk j₂ =>
      if (j₁ : ℕ) = 0 ∧ (j₂ : ℕ) = 0 then ε
      else if (j₂ : ℕ) = (j₁ : ℕ) + 1 then 1 - ε
      else if (j₁ : ℕ) = (j₂ : ℕ) + 1 then ε
      else 0
  | .trunk j, .branch i r =>
      if (j : ℕ) = ℓ 0 ∧ (r : ℕ) = 0 then (1 - ε) * ρ i else 0
  | .trunk j, .fruit =>
      if (j : ℕ) = ℓ 0 then ∑ i : Fin k, (if ℓ i.succ = 1 then (1 - ε) * ρ i else 0) else 0
  | .branch _ r, .trunk j =>
      if (r : ℕ) = 0 ∧ (j : ℕ) = ℓ 0 then ε else 0
  | .branch i₁ r₁, .branch i₂ r₂ =>
      if i₁ = i₂ then
        if (r₂ : ℕ) = (r₁ : ℕ) + 1 then 1 - ε
        else if (r₁ : ℕ) = (r₂ : ℕ) + 1 then ε
        else 0
      else 0
  | .branch i r, .fruit =>
      if (r : ℕ) + 1 = ℓ i.succ - 1 then 1 - ε else 0
  | .fruit, .trunk j =>
      if (j : ℕ) = ℓ 0 then ∑ i : Fin k, (if ℓ i.succ = 1 then ε * ρ i else 0) else 0
  | .fruit, .branch i r =>
      if (r : ℕ) + 1 = ℓ i.succ - 1 then ε * ρ i else 0
  | .fruit, .fruit => 1 - ε

lemma fitMatrix_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitMatrix k ℓ ρ ε = fun x y ↦ fitMatrix k ℓ ρ ε x y := rfl

@[simp, grind =]
lemma fitMatrix_trunk_trunk (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (j₁ j₂ : Fin (ℓ 0 + 1)) :
    fitMatrix k ℓ ρ ε (.trunk j₁) (.trunk j₂) =
      if (j₁ : ℕ) = 0 ∧ (j₂ : ℕ) = 0 then ε
      else if (j₂ : ℕ) = (j₁ : ℕ) + 1 then 1 - ε
      else if (j₁ : ℕ) = (j₂ : ℕ) + 1 then ε
      else 0 := rfl

@[simp, grind =]
lemma fitMatrix_trunk_branch (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (j : Fin (ℓ 0 + 1)) (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    fitMatrix k ℓ ρ ε (.trunk j) (.branch i r) =
      if (j : ℕ) = ℓ 0 ∧ (r : ℕ) = 0 then (1 - ε) * ρ i else 0 := rfl

@[simp, grind =]
lemma fitMatrix_trunk_fruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (j : Fin (ℓ 0 + 1)) :
    fitMatrix k ℓ ρ ε (.trunk j) .fruit =
      if (j : ℕ) = ℓ 0 then ∑ i : Fin k, (if ℓ i.succ = 1 then (1 - ε) * ρ i else 0) else 0 := rfl

@[simp, grind =]
lemma fitMatrix_branch_trunk (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (i : Fin k) (r : Fin (ℓ i.succ - 1)) (j : Fin (ℓ 0 + 1)) :
    fitMatrix k ℓ ρ ε (.branch i r) (.trunk j) =
      if (r : ℕ) = 0 ∧ (j : ℕ) = ℓ 0 then ε else 0 := rfl

@[simp, grind =]
lemma fitMatrix_branch_branch (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (i₁ : Fin k) (r₁ : Fin (ℓ i₁.succ - 1)) (i₂ : Fin k) (r₂ : Fin (ℓ i₂.succ - 1)) :
    fitMatrix k ℓ ρ ε (.branch i₁ r₁) (.branch i₂ r₂) =
      if i₁ = i₂ then
        if (r₂ : ℕ) = (r₁ : ℕ) + 1 then 1 - ε
        else if (r₁ : ℕ) = (r₂ : ℕ) + 1 then ε
        else 0
      else 0 := rfl

@[simp, grind =]
lemma fitMatrix_branch_fruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    fitMatrix k ℓ ρ ε (.branch i r) .fruit =
      if (r : ℕ) + 1 = ℓ i.succ - 1 then 1 - ε else 0 := rfl

@[simp, grind =]
lemma fitMatrix_fruit_trunk (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (j : Fin (ℓ 0 + 1)) :
    fitMatrix k ℓ ρ ε .fruit (.trunk j) =
      if (j : ℕ) = ℓ 0 then ∑ i : Fin k, (if ℓ i.succ = 1 then ε * ρ i else 0) else 0 := rfl

@[simp, grind =]
lemma fitMatrix_fruit_branch (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    fitMatrix k ℓ ρ ε .fruit (.branch i r) =
      if (r : ℕ) + 1 = ℓ i.succ - 1 then ε * ρ i else 0 := rfl

@[simp, grind =]
lemma fitMatrix_fruit_fruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitMatrix k ℓ ρ ε .fruit .fruit = 1 - ε := rfl

lemma fitMatrix_trunk_zero_zero (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitMatrix k ℓ ρ ε (.trunk 0) (.trunk 0) = ε := by simp

lemma fitMatrix_trunk_castSucc_succ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (j : Fin (ℓ 0)) :
    fitMatrix k ℓ ρ ε (.trunk j.castSucc) (.trunk j.succ) = 1 - ε := by
  simp [Fin.val_castSucc]

lemma fitMatrix_trunk_succ_castSucc (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (j : Fin (ℓ 0)) :
    fitMatrix k ℓ ρ ε (.trunk j.succ) (.trunk j.castSucc) = ε := by
  simp only [fitMatrix_trunk_trunk, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, false_and,
    ↓reduceIte]
  rw [ite_eq_right (by omega)]

lemma fitMatrix_trunk_last_fruit_of_ell_one_eq_one {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (h1 : ℓ 1 = 1) (ε : ℝ) :
    fitMatrix k ℓ ρ ε (.trunk (Fin.last (ℓ 0))) .fruit = (1 - ε) * ρ ⟨0, hP.k_pos⟩ := by
  have hk : 1 < k + 1 := by have := hP.two_le_k; omega
  have h0_eq : (⟨0, hP.k_pos⟩ : Fin k).succ = (1 : Fin (k + 1)) := by
    ext; simp [Nat.mod_eq_of_lt hk]
  rw [fitMatrix_trunk_fruit, Fin.val_last, ite_eq_left rfl, sum_eq_single ⟨0, hP.k_pos⟩]
  · rw [h0_eq, h1, ite_eq_left rfl]
  · intro i _ hne
    exact ite_eq_right fun hi ↦ hne (Fin.ext (hP.val_eq_zero_of_ell_succ_eq_one hi))
  · exact fun h ↦ absurd (mem_univ _) h

lemma fitMatrix_trunk_fruit_of_two_le_ell_one {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (h1 : 2 ≤ ℓ 1) (ε : ℝ) (j : Fin (ℓ 0 + 1)) :
    fitMatrix k ℓ ρ ε (.trunk j) .fruit = 0 := by
  rw [fitMatrix_trunk_fruit]
  split_ifs with hj
  · refine sum_eq_zero fun i _ ↦ ite_eq_right ?_
    have := hP.two_le_ell_succ_of_two_le_ell_one h1 i
    omega
  · rfl

lemma fitMatrix_fruit_trunk_last_of_ell_one_eq_one {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (h1 : ℓ 1 = 1) (ε : ℝ) :
    fitMatrix k ℓ ρ ε .fruit (.trunk (Fin.last (ℓ 0))) = ε * ρ ⟨0, hP.k_pos⟩ := by
  have hk : 1 < k + 1 := by have := hP.two_le_k; omega
  have h0_eq : (⟨0, hP.k_pos⟩ : Fin k).succ = (1 : Fin (k + 1)) := by
    ext; simp [Nat.mod_eq_of_lt hk]
  rw [fitMatrix_fruit_trunk, Fin.val_last, ite_eq_left rfl, sum_eq_single ⟨0, hP.k_pos⟩]
  · rw [h0_eq, h1, ite_eq_left rfl]
  · intro i _ hne
    exact ite_eq_right fun hi ↦ hne (Fin.ext (hP.val_eq_zero_of_ell_succ_eq_one hi))
  · exact fun h ↦ absurd (mem_univ _) h

lemma fitMatrix_fruit_trunk_of_two_le_ell_one {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (h1 : 2 ≤ ℓ 1) (ε : ℝ) (j : Fin (ℓ 0 + 1)) :
    fitMatrix k ℓ ρ ε .fruit (.trunk j) = 0 := by
  rw [fitMatrix_fruit_trunk]
  split_ifs with hj
  · refine sum_eq_zero fun i _ ↦ ite_eq_right ?_
    have := hP.two_le_ell_succ_of_two_le_ell_one h1 i
    omega
  · rfl

private lemma pow_fitMatrix_trunk_zero_eq_zero_aux {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} : ∀ {t : ℕ}, t ≤ ℓ 0 → ∀ y : FITState k ℓ,
      (∀ j : Fin (ℓ 0 + 1), y = .trunk j → t < (j : ℕ)) →
        (fitMatrix k ℓ ρ ε ^ t) (.trunk 0) y = 0
  | 0, _, y, hy => by
      rw [pow_zero, Matrix.one_apply, ite_eq_right]
      rintro rfl
      exact Nat.not_lt_zero _ (hy 0 rfl)
  | t + 1, ht, y, hy => by
      rw [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun x _ ↦ ?_
      cases x with
      | fruit =>
          rw [pow_fitMatrix_trunk_zero_eq_zero_aux (by omega) .fruit (by simp), zero_mul]
      | branch i r =>
          rw [pow_fitMatrix_trunk_zero_eq_zero_aux (by omega) (.branch i r) (by simp), zero_mul]
      | trunk j =>
          by_cases hjt : (j : ℕ) ≤ t
          · have hjlt : (j : ℕ) ≠ ℓ 0 := by omega
            have hxy : fitMatrix k ℓ ρ ε (.trunk j) y = 0 := by
              cases y with
              | fruit => simp [hjlt]
              | branch i r => simp [hjlt]
              | trunk j' =>
                  have hlt := hy j' rfl
                  rw [fitMatrix_trunk_trunk, ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega)]
            rw [hxy, mul_zero]
          · rw [pow_fitMatrix_trunk_zero_eq_zero_aux (by omega) (.trunk j)
              (fun j' hj' ↦ by cases hj'; omega), zero_mul]

/-- Deterministic reachability bound: starting at the root $x_0$, the fruit $z$ cannot be reached
in $t \le \ell_0$ steps. -/
theorem pow_fitMatrix_trunk_zero_fruit_eq_zero {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} {t : ℕ} (ht : t ≤ ℓ 0) :
    (fitMatrix k ℓ ρ ε ^ t) (.trunk 0) .fruit = 0 :=
  pow_fitMatrix_trunk_zero_eq_zero_aux ht .fruit (by simp)

lemma fitMatrix_nonneg {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : FITState k ℓ) :
    0 ≤ fitMatrix k ℓ ρ ε x y := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  cases x with
  | trunk j =>
      cases y with
      | trunk j' => simp only [fitMatrix_trunk_trunk]; repeat' split_ifs <;> linarith
      | branch i r =>
          simp only [fitMatrix_trunk_branch]
          split_ifs <;> [exact mul_nonneg h1ε (hρ i); linarith]
      | fruit =>
          simp only [fitMatrix_trunk_fruit]
          split_ifs
          · exact sum_nonneg fun i _ ↦ by split_ifs <;> [exact mul_nonneg h1ε (hρ i); linarith]
          · linarith
  | branch i r =>
      cases y with
      | trunk j => simp only [fitMatrix_branch_trunk]; split_ifs <;> linarith
      | branch i' r' => simp only [fitMatrix_branch_branch]; repeat' split_ifs <;> linarith
      | fruit => simp only [fitMatrix_branch_fruit]; split_ifs <;> linarith
  | fruit =>
      cases y with
      | trunk j =>
          simp only [fitMatrix_fruit_trunk]
          split_ifs
          · exact sum_nonneg fun i _ ↦ by split_ifs <;> [exact mul_nonneg hε0 (hρ i); linarith]
          · linarith
      | branch i r =>
          simp only [fitMatrix_fruit_branch]
          split_ifs <;> [exact mul_nonneg hε0 (hρ i); linarith]
      | fruit => simp [h1ε]

private lemma pow_one_sub_le_pow_fitMatrix_trunk_aux {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ (m : ℕ) (hm : m < ℓ 0 + 1),
      (1 - ε) ^ m ≤ (fitMatrix k ℓ ρ ε ^ m) (.trunk 0) (.trunk ⟨m, hm⟩)
  | 0, hm => by
      have h0 : (⟨0, hm⟩ : Fin (ℓ 0 + 1)) = 0 := rfl
      rw [h0, pow_zero, pow_zero, Matrix.one_apply_eq]
  | m + 1, hm => by
      have hnn := fitMatrix_nonneg (k := k) (ℓ := ℓ) hρ hε0 hε1
      have ih := pow_one_sub_le_pow_fitMatrix_trunk_aux (k := k) (ℓ := ℓ) (ρ := ρ) (ε := ε)
        hρ hε0 hε1 m (by omega)
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      refine le_trans (mul_le_mul_of_nonneg_right ih (by linarith)) ?_
      have hentry : fitMatrix k ℓ ρ ε (.trunk ⟨m, by omega⟩) (.trunk ⟨m + 1, hm⟩) = 1 - ε := by
        rw [fitMatrix_trunk_trunk, ite_eq_right (by simp), ite_eq_left rfl]
      rw [← hentry]
      exact single_le_sum (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn m _ x) (hnn x _))
        (mem_univ (FITState.trunk ⟨m, by omega⟩))

/-- Non-asymptotic trunk-climbing bound: $(1 - \varepsilon)^j \le P^j(x_0, x_j)$ for every
$0 \le j \le \ell_0$. -/
theorem pow_one_sub_le_pow_fitMatrix_trunk {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (j : Fin (ℓ 0 + 1)) :
    (1 - ε) ^ (j : ℕ) ≤ (fitMatrix k ℓ ρ ε ^ (j : ℕ)) (.trunk 0) (.trunk j) :=
  pow_one_sub_le_pow_fitMatrix_trunk_aux hP.rho_nonneg hε.1 hε.2 j.1 j.2

/-- Linearized trunk-climbing bound: $1 - j\varepsilon \le P^j(x_0, x_j)$ for every
$0 \le j \le \ell_0$. -/
theorem one_sub_mul_le_pow_fitMatrix_trunk {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j : Fin (ℓ 0 + 1)) :
    1 - (j : ℝ) * ε ≤ (fitMatrix k ℓ ρ ε ^ (j : ℕ)) (.trunk 0) (.trunk j) := by
  have hbern : 1 - (j : ℝ) * ε ≤ (1 - ε) ^ (j : ℕ) := by
    have h := one_add_mul_le_pow (by linarith [hε.1, hε.2] : (-2 : ℝ) ≤ -ε) (j : ℕ)
    rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
  exact hbern.trans (pow_one_sub_le_pow_fitMatrix_trunk hP ⟨hε.1.le, by linarith [hε.2]⟩ j)

end StateAndMatrix

/-! ### 3. Stochasticity, primitivity, stationary distribution, and Markov kernel -/

section StochasticAndKernel

private lemma row_sum_fitMatrix_trunk {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (j : Fin (ℓ 0 + 1)) :
    ∑ y : FITState k ℓ, fitMatrix k ℓ ρ ε (.trunk j) y = 1 := by
  have hℓ0 : 1 ≤ ℓ 0 := hP.one_le_ell 0
  rw [sum_fitState]
  rcases eq_or_lt_of_le (Nat.zero_le (j : ℕ)) with hj0 | hjpos
  · have hj_ne : (j : ℕ) ≠ ℓ 0 := by omega
    have hbr : (∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1),
        fitMatrix k ℓ ρ ε (.trunk j) (.branch i r)) = 0 :=
      sum_eq_zero fun i _ ↦ sum_eq_zero fun r _ ↦ by simp [hj_ne]
    have hfr : fitMatrix k ℓ ρ ε (.trunk j) .fruit = 0 := by simp [hj_ne]
    rw [hbr, hfr, add_zero, add_zero]
    have h0 : j = 0 := Fin.ext hj0.symm
    subst h0
    let j1 : Fin (ℓ 0 + 1) := ⟨1, by omega⟩
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (ℓ 0 + 1))),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨by simp [j1, Fin.ext_iff], mem_univ j1⟩)]
    have hrest : ∑ j₂ ∈ (univ.erase 0).erase j1,
        fitMatrix k ℓ ρ ε (.trunk 0) (.trunk j₂) = 0 := by
      refine sum_eq_zero fun j₂ hj₂ ↦ ?_
      have hne1 : (j₂ : ℕ) ≠ 1 := fun h ↦ (mem_erase.mp hj₂).1 (Fin.ext h)
      have hne0 : (j₂ : ℕ) ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hj₂).2).1 (Fin.ext h)
      rw [fitMatrix_trunk_trunk, Fin.val_zero, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hrest, add_zero]
    simp only [fitMatrix_trunk_trunk, Fin.val_zero, j1]
    norm_num
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
    · have hj_ne : (j : ℕ) ≠ ℓ 0 := hjlt.ne
      have hbr : (∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1),
          fitMatrix k ℓ ρ ε (.trunk j) (.branch i r)) = 0 :=
        sum_eq_zero fun i _ ↦ sum_eq_zero fun r _ ↦ by simp [hj_ne]
      have hfr : fitMatrix k ℓ ρ ε (.trunk j) .fruit = 0 := by simp [hj_ne]
      rw [hbr, hfr, add_zero, add_zero]
      let jm : Fin (ℓ 0 + 1) := ⟨(j : ℕ) - 1, by omega⟩
      let jp : Fin (ℓ 0 + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hjm_val : (jm : ℕ) = (j : ℕ) - 1 := rfl
      have hjp_val : (jp : ℕ) = (j : ℕ) + 1 := rfl
      have hne_mp : jp ≠ jm := fun h ↦ by have := congrArg Fin.val h; omega
      rw [← add_sum_erase _ _ (mem_univ jm),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hne_mp, mem_univ jp⟩)]
      have hrest : ∑ j₂ ∈ (univ.erase jm).erase jp,
          fitMatrix k ℓ ρ ε (.trunk j) (.trunk j₂) = 0 := by
        refine sum_eq_zero fun j₂ hj₂ ↦ ?_
        have hnep : (j₂ : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ (mem_erase.mp hj₂).1 (Fin.ext h)
        have hnem : (j₂ : ℕ) ≠ (j : ℕ) - 1 :=
          fun h ↦ (mem_erase.mp (mem_erase.mp hj₂).2).1 (Fin.ext h)
        rw [fitMatrix_trunk_trunk, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hrest, add_zero]
      have hjm : fitMatrix k ℓ ρ ε (.trunk j) (.trunk jm) = ε := by
        rw [fitMatrix_trunk_trunk, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
      have hjp : fitMatrix k ℓ ρ ε (.trunk j) (.trunk jp) = 1 - ε := by
        rw [fitMatrix_trunk_trunk, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hjm, hjp]; ring
    · let jm : Fin (ℓ 0 + 1) := ⟨ℓ 0 - 1, by omega⟩
      have hjm_val : (jm : ℕ) = ℓ 0 - 1 := rfl
      have htr : ∑ j₂ : Fin (ℓ 0 + 1), fitMatrix k ℓ ρ ε (.trunk j) (.trunk j₂) = ε := by
        rw [sum_eq_single jm]
        · rw [fitMatrix_trunk_trunk, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        · intro j₂ _ hne
          have hne' : (j₂ : ℕ) ≠ ℓ 0 - 1 := fun h ↦ hne (Fin.ext h)
          rw [fitMatrix_trunk_trunk, ite_eq_right (by omega),
            ite_eq_right (by have := j₂.2; omega), ite_eq_right (by omega)]
        · exact fun h ↦ absurd (mem_univ jm) h
      have hbr_fr : (∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1),
          fitMatrix k ℓ ρ ε (.trunk j) (.branch i r)) +
          fitMatrix k ℓ ρ ε (.trunk j) .fruit = 1 - ε := by
        rw [fitMatrix_trunk_fruit, ite_eq_left hjeq, ← sum_add_distrib]
        have hterm (i : Fin k) : (∑ r : Fin (ℓ i.succ - 1),
            fitMatrix k ℓ ρ ε (.trunk j) (.branch i r)) +
            (if ℓ i.succ = 1 then (1 - ε) * ρ i else 0) = (1 - ε) * ρ i := by
          have h1i := hP.one_le_ell i.succ
          rcases eq_or_lt_of_le h1i with hi1 | hi2
          · have hemp : IsEmpty (Fin (ℓ i.succ - 1)) := by rw [← hi1]; exact Fin.isEmpty
            rw [Fintype.sum_empty, zero_add, ite_eq_left hi1.symm]
          · rw [ite_eq_right (by omega), add_zero, sum_eq_single ⟨0, by omega⟩]
            · simp [hjeq]
            · intro r _ hr
              have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
              simp [hr0]
            · exact fun h ↦ absurd (mem_univ _) h
        simp_rw [hterm]
        rw [← mul_sum, hP.sum_rho, mul_one]
      rw [htr, add_assoc, hbr_fr]; ring

private lemma row_sum_fitMatrix_branch {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    ∑ y : FITState k ℓ, fitMatrix k ℓ ρ ε (.branch i r) y = 1 := by
  rw [sum_fitState]
  have hr_lt : (r : ℕ) < ℓ i.succ - 1 := r.2
  have hdown : (∑ j : Fin (ℓ 0 + 1), fitMatrix k ℓ ρ ε (.branch i r) (.trunk j)) +
      ∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
        (if i = i₂ ∧ (r : ℕ) = (r₂ : ℕ) + 1 then ε else 0) = ε := by
    rcases eq_or_lt_of_le (Nat.zero_le (r : ℕ)) with hr0 | hrpos
    · have h2 : (∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
          (if i = i₂ ∧ (r : ℕ) = (r₂ : ℕ) + 1 then ε else 0)) = 0 :=
        sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
      rw [h2, add_zero, sum_eq_single (Fin.last (ℓ 0))]
      · simp [← hr0]
      · intro j _ hj
        have hj' : (j : ℕ) ≠ ℓ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj']
      · exact fun h ↦ absurd (mem_univ _) h
    · have h1 : (∑ j : Fin (ℓ 0 + 1), fitMatrix k ℓ ρ ε (.branch i r) (.trunk j)) = 0 :=
        sum_eq_zero fun j _ ↦ by simp [hrpos.ne']
      rw [h1, zero_add, sum_eq_single i]
      · rw [sum_eq_single ⟨(r : ℕ) - 1, by omega⟩]
        · exact ite_eq_left ⟨rfl, by simp; omega⟩
        · intro r₂ _ hr₂
          exact ite_eq_right fun ⟨_, h⟩ ↦ hr₂ (Fin.ext (by simp; omega))
        · exact fun h ↦ absurd (mem_univ _) h
      · intro i₂ _ hi₂
        exact sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hi₂ h.1.symm
      · exact fun h ↦ absurd (mem_univ i) h
  have hup : (∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
      (if i = i₂ ∧ (r₂ : ℕ) = (r : ℕ) + 1 then 1 - ε else 0)) +
      fitMatrix k ℓ ρ ε (.branch i r) .fruit = 1 - ε := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hrlt | hreq
    · have hfr : fitMatrix k ℓ ρ ε (.branch i r) .fruit = 0 := by simp [hrlt.ne]
      rw [hfr, add_zero, sum_eq_single i]
      · rw [sum_eq_single ⟨(r : ℕ) + 1, hrlt⟩]
        · simp
        · intro r₂ _ hr₂
          exact ite_eq_right fun ⟨_, h⟩ ↦ hr₂ (Fin.ext h)
        · exact fun h ↦ absurd (mem_univ _) h
      · intro i₂ _ hi₂
        exact sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hi₂ h.1.symm
      · exact fun h ↦ absurd (mem_univ i) h
    · have hbr : (∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
          (if i = i₂ ∧ (r₂ : ℕ) = (r : ℕ) + 1 then 1 - ε else 0)) = 0 :=
        sum_eq_zero fun i₂ _ ↦ sum_eq_zero fun r₂ _ ↦
          ite_eq_right fun ⟨hieq, h⟩ ↦ by subst hieq; have := r₂.2; omega
      rw [hbr, zero_add, fitMatrix_branch_fruit, ite_eq_left hreq]
  have hsplit : (∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
      fitMatrix k ℓ ρ ε (.branch i r) (.branch i₂ r₂)) =
      (∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
        (if i = i₂ ∧ (r : ℕ) = (r₂ : ℕ) + 1 then ε else 0)) +
      (∑ i₂ : Fin k, ∑ r₂ : Fin (ℓ i₂.succ - 1),
        (if i = i₂ ∧ (r₂ : ℕ) = (r : ℕ) + 1 then 1 - ε else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i₂ _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r₂ _ ↦ ?_
    simp only [fitMatrix_branch_branch]
    by_cases hi : i = i₂
    · subst hi
      simp only [true_and, ↓reduceIte]
      by_cases h1 : (r₂ : ℕ) = (r : ℕ) + 1
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega)]; ring
      · rw [ite_eq_right h1, ite_eq_right h1]; ring
    · simp [hi]
  rw [hsplit]
  linarith

private lemma row_sum_fitMatrix_fruit {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) :
    ∑ y : FITState k ℓ, fitMatrix k ℓ ρ ε .fruit y = 1 := by
  rw [sum_fitState]
  have htr : ∑ j : Fin (ℓ 0 + 1), fitMatrix k ℓ ρ ε .fruit (.trunk j) =
      ∑ i : Fin k, (if ℓ i.succ = 1 then ε * ρ i else 0) := by
    rw [sum_eq_single (Fin.last (ℓ 0))]
    · simp
    · intro j _ hj
      have hj' : (j : ℕ) ≠ ℓ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj']
    · exact fun h ↦ absurd (mem_univ _) h
  have hbr_tr : (∑ j : Fin (ℓ 0 + 1), fitMatrix k ℓ ρ ε .fruit (.trunk j)) +
      (∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1),
        fitMatrix k ℓ ρ ε .fruit (.branch i r)) = ε := by
    rw [htr, ← sum_add_distrib]
    have hterm (i : Fin k) : (if ℓ i.succ = 1 then ε * ρ i else 0) +
        (∑ r : Fin (ℓ i.succ - 1), fitMatrix k ℓ ρ ε .fruit (.branch i r)) = ε * ρ i := by
      have h1i := hP.one_le_ell i.succ
      rcases eq_or_lt_of_le h1i with hi1 | hi2
      · have hemp : IsEmpty (Fin (ℓ i.succ - 1)) := by rw [← hi1]; exact Fin.isEmpty
        rw [Fintype.sum_empty, add_zero, ite_eq_left hi1.symm]
      · have h2i : 2 ≤ ℓ i.succ := hi2
        rw [ite_eq_right (by omega), zero_add, sum_eq_single ⟨ℓ i.succ - 2, by omega⟩]
        · rw [fitMatrix_fruit_branch, ite_eq_left (by simp; omega)]
        · intro r _ hr
          exact (fitMatrix_fruit_branch k ℓ ρ ε i r).trans
            (ite_eq_right fun h ↦ hr (Fin.ext (by simp; omega)))
        · exact fun h ↦ absurd (mem_univ _) h
    simp_rw [hterm]
    rw [← mul_sum, hP.sum_rho, mul_one]
  rw [hbr_tr, fitMatrix_fruit_fruit]
  ring

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is row-stochastic. -/
theorem isStochasticMatrix_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsStochasticMatrix (fitMatrix k ℓ ρ ε) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fitMatrix_nonneg hP.rho_nonneg hε.1.le (by linarith [hε.2]), fun x ↦ ?_⟩
  cases x with
  | trunk j => exact row_sum_fitMatrix_trunk hP j
  | branch i r => exact row_sum_fitMatrix_branch i r
  | fruit => exact row_sum_fitMatrix_fruit hP

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is row-stochastic. -/
theorem IsFITParams.isStochasticMatrix_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsStochasticMatrix (fitMatrix k ℓ ρ ε) :=
  Papers.arxiv_2509_23069.isStochasticMatrix_fitMatrix hP.isWeakFITParams hε

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is irreducible. -/
theorem isIrreducible_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitMatrix k ℓ ρ ε).IsIrreducible := by
  have hStoch := isStochasticMatrix_fitMatrix hP hε
  have hnn := hStoch.nonneg
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hbr_to_fruit (i : Fin k) :
      ∀ d : ℕ, ∀ r : Fin (ℓ i.succ - 1), ℓ i.succ - 1 - (r : ℕ) = d →
        Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.branch i r) .fruit := by
    intro d
    induction d with
    | zero => intro r hr; have := r.2; omega
    | succ d ih =>
        intro r hr
        rcases eq_or_ne d 0 with rfl | hd
        · refine Matrix.hasAccess_of_pos ?_
          rw [fitMatrix_branch_fruit, ite_eq_left (by omega)]
          exact h1ε
        · have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε)
              (.branch i r) (.branch i ⟨(r : ℕ) + 1, by have := r.2; omega⟩) :=
            Matrix.hasAccess_of_pos (by simp [h1ε])
          exact hstep.trans hnn (ih ⟨(r : ℕ) + 1, by have := r.2; omega⟩ (by simp; omega))
  let i₁ : Fin k := ⟨1, hP.two_le_k⟩
  have hi₁_len : 2 ≤ ℓ i₁.succ := hP.two_le_ell_succ_of_pos (by simp [i₁])
  have hlast_to_fruit :
      Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.trunk (Fin.last (ℓ 0))) .fruit := by
    have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε)
        (.trunk (Fin.last (ℓ 0))) (.branch i₁ ⟨0, by omega⟩) :=
      Matrix.hasAccess_of_pos (by simp [mul_pos h1ε (hP.rho_pos i₁)])
    exact hstep.trans hnn (hbr_to_fruit i₁ (ℓ i₁.succ - 1) ⟨0, by omega⟩ (by simp))
  have htr_to_fruit :
      ∀ d : ℕ, ∀ j : Fin (ℓ 0 + 1), ℓ 0 - (j : ℕ) = d →
        Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.trunk j) .fruit := by
    intro d
    induction d with
    | zero =>
        intro j hj
        have hjeq : j = Fin.last (ℓ 0) := Fin.ext (by simp [Fin.val_last]; have := j.2; omega)
        rwa [hjeq]
    | succ d ih =>
        intro j hj
        have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε)
            (.trunk j) (.trunk ⟨(j : ℕ) + 1, by omega⟩) := by
          refine Matrix.hasAccess_of_pos ?_
          rw [fitMatrix_trunk_trunk, ite_eq_right (by simp), ite_eq_left rfl]
          exact h1ε
        exact hstep.trans hnn (ih ⟨(j : ℕ) + 1, by omega⟩ (by simp; omega))
  have hto_fruit (x : FITState k ℓ) : Matrix.HasAccess (fitMatrix k ℓ ρ ε) x .fruit := by
    cases x with
    | trunk j => exact htr_to_fruit (ℓ 0 - j) j rfl
    | branch i r => exact hbr_to_fruit i (ℓ i.succ - 1 - r) r rfl
    | fruit => exact Matrix.hasAccess_of_pos (by simpa using h1ε)
  have hbr_down (i : Fin k) :
      ∀ m : ℕ, ∀ r : Fin (ℓ i.succ - 1), (r : ℕ) = m →
        Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.branch i r) (.trunk (Fin.last (ℓ 0))) := by
    intro m
    induction m with
    | zero =>
        intro r hr
        exact Matrix.hasAccess_of_pos (by simp [hr, hε.1])
    | succ m ih =>
        intro r hr
        have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε)
            (.branch i r) (.branch i ⟨m, by have := r.2; omega⟩) := by
          refine Matrix.hasAccess_of_pos ?_
          rw [fitMatrix_branch_branch, ite_eq_left rfl, ite_eq_right (by simp [hr]; omega),
            ite_eq_left (by simp [hr])]
          exact hε.1
        exact hstep.trans hnn (ih ⟨m, by have := r.2; omega⟩ rfl)
  have hfruit_to_last :
      Matrix.HasAccess (fitMatrix k ℓ ρ ε) .fruit (.trunk (Fin.last (ℓ 0))) := by
    let rmax : Fin (ℓ i₁.succ - 1) := ⟨ℓ i₁.succ - 2, by omega⟩
    have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε) .fruit (.branch i₁ rmax) := by
      refine Matrix.hasAccess_of_pos ?_
      rw [fitMatrix_fruit_branch, ite_eq_left (by simp [rmax]; omega)]
      exact mul_pos hε.1 (hP.rho_pos i₁)
    exact hstep.trans hnn (hbr_down i₁ rmax rmax rfl)
  have hfruit_to_tr :
      ∀ d : ℕ, ∀ j : Fin (ℓ 0 + 1), ℓ 0 - (j : ℕ) = d →
        Matrix.HasAccess (fitMatrix k ℓ ρ ε) .fruit (.trunk j) := by
    intro d
    induction d with
    | zero =>
        intro j hj
        have hjeq : j = Fin.last (ℓ 0) := Fin.ext (by simp [Fin.val_last]; have := j.2; omega)
        rwa [hjeq]
    | succ d ih =>
        intro j hj
        let jp : Fin (ℓ 0 + 1) := ⟨(j : ℕ) + 1, by omega⟩
        have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.trunk jp) (.trunk j) := by
          refine Matrix.hasAccess_of_pos ?_
          rw [fitMatrix_trunk_trunk, ite_eq_right (by simp [jp]),
            ite_eq_right (by simp [jp]; omega), ite_eq_left (by simp [jp])]
          exact hε.1
        exact (ih jp (by simp [jp]; omega)).trans hnn hstep
  have hlast_to_br (i : Fin k) :
      ∀ m : ℕ, ∀ r : Fin (ℓ i.succ - 1), (r : ℕ) = m →
        Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.trunk (Fin.last (ℓ 0))) (.branch i r) := by
    intro m
    induction m with
    | zero =>
        intro r hr
        exact Matrix.hasAccess_of_pos (by simp [hr, mul_pos h1ε (hP.rho_pos i)])
    | succ m ih =>
        intro r hr
        let rm : Fin (ℓ i.succ - 1) := ⟨m, by have := r.2; omega⟩
        have hstep : Matrix.HasAccess (fitMatrix k ℓ ρ ε) (.branch i rm) (.branch i r) := by
          refine Matrix.hasAccess_of_pos ?_
          rw [fitMatrix_branch_branch, ite_eq_left rfl, ite_eq_left (by simp [rm, hr])]
          exact h1ε
        exact (ih rm rfl).trans hnn hstep
  have hfrom_fruit (y : FITState k ℓ) : Matrix.HasAccess (fitMatrix k ℓ ρ ε) .fruit y := by
    cases y with
    | trunk j => exact hfruit_to_tr (ℓ 0 - j) j rfl
    | branch i r => exact hfruit_to_last.trans hnn (hlast_to_br i r r rfl)
    | fruit => exact Matrix.hasAccess_of_pos (by simpa using h1ε)
  exact fun x y ↦ (hto_fruit x).trans hnn (hfrom_fruit y)

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is irreducible. -/
theorem IsFITParams.isIrreducible_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitMatrix k ℓ ρ ε).IsIrreducible :=
  Papers.arxiv_2509_23069.isIrreducible_fitMatrix hP.isWeakFITParams hε

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is aperiodic. -/
theorem isAperiodic_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitMatrix k ℓ ρ ε).IsAperiodic := by
  have hIrr := isIrreducible_fitMatrix hP hε
  rw [Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr,
    Matrix.matrixPeriod_eq_statePeriod hIrr .fruit]
  have hdvd : Matrix.statePeriod (fitMatrix k ℓ ρ ε) .fruit ∣ 1 :=
    Matrix.statePeriod_dvd_of_pow_pos le_rfl (by simp; linarith [hε.2])
  exact Nat.dvd_one.mp hdvd

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is aperiodic. -/
theorem IsFITParams.isAperiodic_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitMatrix k ℓ ρ ε).IsAperiodic :=
  Papers.arxiv_2509_23069.isAperiodic_fitMatrix hP.isWeakFITParams hε

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is primitive. -/
theorem isPrimitive_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitMatrix k ℓ ρ ε).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_fitMatrix hP hε, isAperiodic_fitMatrix hP hε⟩

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` is primitive. -/
theorem IsFITParams.isPrimitive_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitMatrix k ℓ ρ ε).IsPrimitive :=
  Papers.arxiv_2509_23069.isPrimitive_fitMatrix hP.isWeakFITParams hε

/-- Bundled `Matrix.rowStochastic ℝ≥0` element associated with `fitMatrix` when row-stochastic. -/
noncomputable def fitRowStochastic {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε)) :
    Matrix.rowStochastic ℝ≥0 (FITState k ℓ) :=
  ⟨Matrix.of fun x y ↦ Real.toNNReal (fitMatrix k ℓ ρ ε x y), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun x ↦ ?_⟩
    apply NNReal.coe_injective
    simp only [Matrix.of_apply, NNReal.coe_sum, NNReal.coe_one,
      Real.coe_toNNReal _ (hS.nonneg x _)]
    exact hS.row_sum x⟩

@[simp, grind =]
lemma fitRowStochastic_val_apply {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε)) (x y : FITState k ℓ) :
    ((fitRowStochastic hS).val x y : ℝ) = fitMatrix k ℓ ρ ε x y := by
  simp [fitRowStochastic, Real.coe_toNNReal _ (hS.nonneg x y)]

private lemma fitRowStochastic_val_pow_apply {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε)) (t : ℕ) (x y : FITState k ℓ) :
    (((fitRowStochastic hS).val ^ t) x y : ℝ) = (fitMatrix k ℓ ρ ε ^ t) x y := by
  induction t generalizing x y with
  | zero =>
      by_cases hxy : x = y <;> simp [hxy]
  | succ t ih =>
      simp only [pow_succ, Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul, ih,
        fitRowStochastic_val_apply]

private lemma fitRowStochastic_pow_val {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε)) (t : ℕ) :
    (fitRowStochastic hS ^ t).val = (fitRowStochastic hS).val ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]

/-- Canonical Markov transition kernel of the FIT Markov chain on `FITState k ℓ`, constructed via
`Matrix.rowStochastic.toKernel` whenever `fitMatrix` is row-stochastic. -/
noncomputable def fitKernel (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    Kernel (FITState k ℓ) (FITState k ℓ) := by
  classical
  exact if hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε) then
    Matrix.rowStochastic.toKernel (fitRowStochastic hS)
  else
    Kernel.const (FITState k ℓ) (Measure.dirac .fruit)

lemma fitKernel_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitKernel k ℓ ρ ε = by
      classical
      exact if hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε) then
        Matrix.rowStochastic.toKernel (fitRowStochastic hS)
      else
        Kernel.const (FITState k ℓ) (Measure.dirac .fruit) := rfl

/-- `fitKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelFitKernel (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    IsMarkovKernel (fitKernel k ℓ ρ ε) := by
  classical
  rw [fitKernel_def]
  split_ifs with hS <;> infer_instance

/-- Whenever `fitMatrix` is row-stochastic, `fitKernel` equals `Matrix.rowStochastic.toKernel`. -/
theorem fitKernel_eq_toKernel {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hS : IsStochasticMatrix (fitMatrix k ℓ ρ ε)) :
    fitKernel k ℓ ρ ε = Matrix.rowStochastic.toKernel (fitRowStochastic hS) := by
  classical
  rw [fitKernel_def, dite_eq_left hS]

/-- Singleton transition mass of the $t$-step power `(fitKernel k ℓ ρ ε) ^ t` in terms of
`fitMatrix k ℓ ρ ε ^ t`. -/
theorem fitKernel_pow_apply_singleton {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (t : ℕ)
    (x y : FITState k ℓ) :
    ((fitKernel k ℓ ρ ε) ^ t) x {y} = ENNReal.ofReal ((fitMatrix k ℓ ρ ε ^ t) x y) := by
  have hS := isStochasticMatrix_fitMatrix hP hε
  rw [fitKernel_eq_toKernel hS, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ← fitRowStochastic_val_pow_apply hS t x y,
    ← fitRowStochastic_pow_val hS t, ENNReal.ofReal_coe_nnreal]

/-- One-step singleton transition mass of `fitKernel` in terms of `fitMatrix`. -/
theorem fitKernel_apply_singleton {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x y : FITState k ℓ) :
    fitKernel k ℓ ρ ε x {y} = ENNReal.ofReal (fitMatrix k ℓ ρ ε x y) := by
  simpa using fitKernel_pow_apply_singleton hP hε 1 x y

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitKernel` is irreducible with
respect to counting measure. -/
theorem isIrreducible_fitKernel {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Kernel.IsIrreducible Measure.count (fitKernel k ℓ ρ ε) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  rw [Kernel.reaches_def]
  obtain ⟨m, _, hm⟩ := (isIrreducible_fitMatrix hP hε).hasAccess x y
  exact ⟨m, by rw [fitKernel_pow_apply_singleton hP hε m x y, ENNReal.ofReal_pos]; exact hm⟩

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitKernel` is aperiodic. -/
theorem isAperiodic_fitKernel {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitKernel k ℓ ρ ε).IsAperiodic := by
  have hS := isStochasticMatrix_fitMatrix hP hε
  rw [fitKernel_eq_toKernel hS, ← Matrix.isAperiodic_iff_isAperiodic_toKernel,
    Matrix.isAperiodic_iff]
  intro x
  obtain ⟨N, hN⟩ := (isAperiodic_fitMatrix hP hε) x
  refine ⟨N, fun m hm ↦ ?_⟩
  exact NNReal.coe_pos.mp ((fitRowStochastic_val_pow_apply hS m x x).symm ▸ hN m hm)

private lemma invariant_toMeasure_iff_isStationaryMeasure {k : ℕ} {ℓ : Fin (k + 1) → ℕ}
    {ρ : Fin k → ℝ} {ε : ℝ} (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {π : FITState k ℓ → ℝ} (hπ : IsProbDist π) :
    (fitKernel k ℓ ρ ε).Invariant hπ.toPMF.toMeasure ↔
      IsStationaryMeasure (fitMatrix k ℓ ρ ε) π := by
  have hS := isStochasticMatrix_fitMatrix hP hε
  rw [fitKernel_eq_toKernel hS, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul,
    isStationaryMeasure_iff]
  have hcoord (x : FITState k ℓ) : ((hπ.toPMF x).toNNReal : ℝ) = π x := by
    change (hπ.toPMF x).toReal = π x
    rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x)]
  constructor
  · intro h
    ext y
    have hy := congrArg (fun v : FITState k ℓ → ℝ≥0 ↦ (v y : ℝ)) h
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, hcoord,
      fitRowStochastic_val_apply hS] at hy
    exact hy
  · intro h
    ext y
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, hcoord,
      fitRowStochastic_val_apply hS]
    exact congrFun h y

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitMatrix` admits a unique stationary
probability distribution. -/
theorem existsUnique_isStationaryMeasure_fitMatrix {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃! π : FITState k ℓ → ℝ, IsProbDist π ∧ IsStationaryMeasure (fitMatrix k ℓ ρ ε) π := by
  have hIrrK := isIrreducible_fitKernel hP hε
  obtain ⟨μ, ⟨hμ_prob, hμ_inv⟩, hμ_uniq⟩ :=
    Kernel.existsUnique_invariant_probabilityMeasure (fitKernel k ℓ ρ ε)
  let π₀ : FITState k ℓ → ℝ := fun x ↦ μ.real {x}
  have hπ₀_prob : IsProbDist π₀ := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    have hsum : ∑ x : FITState k ℓ, μ {x} = 1 := by
      rw [sum_measure_singleton, coe_univ, measure_univ]
    have hne : ∀ x ∈ (univ : Finset (FITState k ℓ)), μ {x} ≠ ∞ :=
      fun x _ ↦ measure_ne_top μ {x}
    simpa [π₀, Measure.real] using (ENNReal.toReal_sum hne).symm.trans (by rw [hsum]; simp)
  have hμ_eq : hπ₀_prob.toPMF.toMeasure = μ := by
    refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply]
    exact ENNReal.ofReal_toReal (measure_ne_top μ {x})
  have hπ₀_stat : IsStationaryMeasure (fitMatrix k ℓ ρ ε) π₀ :=
    (invariant_toMeasure_iff_isStationaryMeasure hP hε hπ₀_prob).mp (hμ_eq ▸ hμ_inv)
  refine ⟨π₀, ⟨hπ₀_prob, hπ₀_stat⟩, fun π' ⟨hπ'_prob, hπ'_stat⟩ ↦ ?_⟩
  have hinv' := (invariant_toMeasure_iff_isStationaryMeasure hP hε hπ'_prob).mpr hπ'_stat
  have heqM := hμ_uniq hπ'_prob.toPMF.toMeasure ⟨inferInstance, hinv'⟩
  ext x
  have hx := congrArg (fun ν : Measure (FITState k ℓ) ↦ ν.real {x}) heqM
  simpa [π₀, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ'_prob.nonneg x)] using hx

/-- Stationary probability vector $\pi_\varepsilon$ of `fitMatrix` (falling back to the Dirac
vector at `.fruit` outside the domain where a stationary probability distribution exists). -/
noncomputable def fitStationary (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    FITState k ℓ → ℝ := by
  classical
  exact if h : ∃ π : FITState k ℓ → ℝ,
      IsProbDist π ∧ IsStationaryMeasure (fitMatrix k ℓ ρ ε) π then
    Classical.choose h
  else
    Pi.single .fruit 1

lemma fitStationary_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitStationary k ℓ ρ ε = by
      classical
      exact if h : ∃ π : FITState k ℓ → ℝ,
          IsProbDist π ∧ IsStationaryMeasure (fitMatrix k ℓ ρ ε) π then
        Classical.choose h
      else
        Pi.single .fruit 1 := rfl

/-- `fitStationary` is unconditionally a probability distribution on `FITState k ℓ`. -/
theorem isProbDist_fitStationary (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    IsProbDist (fitStationary k ℓ ρ ε) := by
  classical
  rw [fitStationary_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact isProbDist_pi_single FITState.fruit

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitStationary` is stationary for
`fitMatrix`. -/
theorem isStationaryMeasure_fitStationary {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsStationaryMeasure (fitMatrix k ℓ ρ ε) (fitStationary k ℓ ρ ε) := by
  classical
  have hex : ∃ π, IsProbDist π ∧ IsStationaryMeasure (fitMatrix k ℓ ρ ε) π :=
    (existsUnique_isStationaryMeasure_fitMatrix hP hε).exists
  rw [fitStationary_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, `fitStationary` is stationary for
`fitMatrix`. -/
theorem IsFITParams.isStationaryMeasure_fitStationary {k : ℕ} {ℓ : Fin (k + 1) → ℕ}
    {ρ : Fin k → ℝ} {ε : ℝ} (hP : IsFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsStationaryMeasure (fitMatrix k ℓ ρ ε) (fitStationary k ℓ ρ ε) :=
  Papers.arxiv_2509_23069.isStationaryMeasure_fitStationary hP.isWeakFITParams hε

/-- Uniqueness characterization of `fitStationary` among stationary probability vectors. -/
theorem eq_fitStationary_of_isStationaryMeasure {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {π : FITState k ℓ → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (fitMatrix k ℓ ρ ε) π) :
    π = fitStationary k ℓ ρ ε :=
  (existsUnique_isStationaryMeasure_fitMatrix hP hε).unique ⟨hπ_prob, hπ_stat⟩
    ⟨isProbDist_fitStationary k ℓ ρ ε, isStationaryMeasure_fitStationary hP hε⟩

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, the measure induced by `fitStationary`
is invariant for `fitKernel`. -/
theorem invariant_fitStationary {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitKernel k ℓ ρ ε).Invariant (isProbDist_fitStationary k ℓ ρ ε).toPMF.toMeasure :=
  (invariant_toMeasure_iff_isStationaryMeasure hP hε (isProbDist_fitStationary k ℓ ρ ε)).mpr
    (isStationaryMeasure_fitStationary hP hε)

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, the measure induced by `fitStationary` is
invariant for `fitKernel`. -/
theorem IsFITParams.invariant_fitStationary {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fitKernel k ℓ ρ ε).Invariant (isProbDist_fitStationary k ℓ ρ ε).toPMF.toMeasure :=
  Papers.arxiv_2509_23069.invariant_fitStationary hP.isWeakFITParams hε

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, every state has strictly positive
stationary mass. -/
theorem fitStationary_pos {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : FITState k ℓ) :
    0 < fitStationary k ℓ ρ ε x := by
  have hIrrK := isIrreducible_fitKernel hP hε
  have hpos := (invariant_fitStationary hP hε).apply_singleton_pos_of_isIrreducible x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply,
    ENNReal.ofReal_pos] at hpos
  exact hpos

/-- Path law $\mathbb{P}_x$ of the FIT Markov chain started at state $x$. -/
noncomputable def fitLaw (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) : Measure (ℕ → FITState k ℓ) :=
  markovChainLaw (Measure.dirac x) (fitKernel k ℓ ρ ε)

lemma fitLaw_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) (x : FITState k ℓ) :
    fitLaw k ℓ ρ ε x = markovChainLaw (Measure.dirac x) (fitKernel k ℓ ρ ε) := rfl

/-- `fitLaw` is unconditionally a probability measure on path space. -/
instance instIsProbabilityMeasureFitLaw (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) : IsProbabilityMeasure (fitLaw k ℓ ρ ε x) := by
  rw [fitLaw_def]; infer_instance

/-- First entrance time $T_z = \min\{t \ge 0 \mid X_t = z\}$ of the fruit state. -/
noncomputable def fitHitFruit {k : ℕ} {ℓ : Fin (k + 1) → ℕ} :
    (ℕ → FITState k ℓ) → WithTop ℕ :=
  hittingAfter (fun n ω ↦ ω n) {.fruit} 0

lemma fitHitFruit_def {k : ℕ} {ℓ : Fin (k + 1) → ℕ} :
    fitHitFruit (k := k) (ℓ := ℓ) = hittingAfter (fun n ω ↦ ω n) {.fruit} 0 := rfl

/-- First positive return time $T_z^+ = \min\{t \ge 1 \mid X_t = z\}$ of the fruit state. -/
noncomputable def fitReturnFruit {k : ℕ} {ℓ : Fin (k + 1) → ℕ} :
    (ℕ → FITState k ℓ) → WithTop ℕ :=
  hittingAfter (fun n ω ↦ ω n) {.fruit} 1

lemma fitReturnFruit_def {k : ℕ} {ℓ : Fin (k + 1) → ℕ} :
    fitReturnFruit (k := k) (ℓ := ℓ) = hittingAfter (fun n ω ↦ ω n) {.fruit} 1 := rfl

/-- Extended-real time-$t$ marginal bridge:
$\mathbb{P}_x(X_t = y) = \mathrm{ofReal}(P^t(x, y))$. -/
theorem fitLaw_eval_eq_pow {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (x y : FITState k ℓ) (t : ℕ) :
    fitLaw k ℓ ρ ε x {ω | ω t = y} = ENNReal.ofReal ((fitMatrix k ℓ ρ ε ^ t) x y) := by
  rw [fitLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind ((fitKernel k ℓ ρ ε) ^ t).measurable,
    fitKernel_pow_apply_singleton hP hε t x y]

/-- Time-$t$ marginal bridge: $\mathbb{P}_x(X_t = y) = P^t(x, y)$. -/
theorem fitLaw_real_eval_eq_pow {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (x y : FITState k ℓ) (t : ℕ) :
    (fitLaw k ℓ ρ ε x).real {ω | ω t = y} = (fitMatrix k ℓ ρ ε ^ t) x y := by
  rw [Measure.real, fitLaw_eval_eq_pow hP hε x y t,
    ENNReal.toReal_ofReal (((isStochasticMatrix_fitMatrix hP hε).pow t).nonneg x y)]

/-- Path-law reachability bound: $\mathbb{P}_{x_0}(X_t = z) = 0$ for all $t \le \ell_0$. -/
theorem fitLaw_real_trunk_zero_fruit_eq_zero {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε : ℝ} (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {t : ℕ}
    (ht : t ≤ ℓ 0) :
    (fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω t = .fruit} = 0 := by
  rw [fitLaw_real_eval_eq_pow hP hε, pow_fitMatrix_trunk_zero_fruit_eq_zero ht]

/-- Path-law trunk-climbing bound: $1 - j\varepsilon \le \mathbb{P}_{x_0}(X_j = x_j)$ for all
$0 \le j \le \ell_0$. -/
theorem one_sub_mul_le_fitLaw_trunk {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j : Fin (ℓ 0 + 1)) :
    1 - (j : ℝ) * ε ≤ (fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω j = .trunk j} := by
  rw [fitLaw_real_eval_eq_pow hP hε]
  exact one_sub_mul_le_pow_fitMatrix_trunk hP hε j

end StochasticAndKernel

end Papers.arxiv_2509_23069
