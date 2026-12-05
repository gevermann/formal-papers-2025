module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Lovász, "Choquet extension of
   non-monotone submodular setfunctions", arXiv:2504.18873, https://arxiv.org/abs/2504.18873.
   Original paper copyright (c) 2025 László Lovász, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2504_18873.MonoChoquet

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Setfunctions of Bounded Variation and General Choquet Extension

This module extends the Choquet integral from monotone setfunctions to real-valued setfunctions
of bounded variation on a set-algebra `(J, ℬ)`.

A setfunction `φ : Set J → ℝ` has bounded variation on `ℬ` (`HasBoundedVariationOn ℬ φ`) if its
variation `chainVariation φ X` along finite monotone chains `∅ = X₀ ⊆ X₁ ⊆ ⋯ ⊆ Xₙ = Set.univ`
in `ℬ` is uniformly bounded. Its supremum is `totalVariation ℬ φ`. Every setfunction of bounded
variation is bounded (`HasBoundedVariationOn.bdd`), and monotone setfunctions, antitone
setfunctions, and nonnegative charges all have bounded variation.

Via the positive and negative chain variation parts `posVarPart ℬ φ` and `negVarPart ℬ φ`, a
setfunction on a set-algebra `ℬ` has bounded variation if and only if it can be written on `ℬ` as
the difference of two monotone increasing setfunctions
(`hasBoundedVariationOn_iff_exists_monotone_sub`).
When `φ ∅ = 0`, the canonical decomposition `posVarPart ℬ φ - negVarPart ℬ φ = φ` defines the
general Choquet extension `choquetExt hℬ φ f = monoChoquet hℬ (posVarPart ℬ φ) f -
monoChoquet hℬ (negVarPart ℬ φ) f`, which is independent of the monotone decomposition
(`choquetExt_eq_monoChoquet_sub`), linear in `φ`, positively homogeneous, equivariant under
additive constants, satisfies negation duality with `dualSetFn φ`, and is Lipschitz continuous on
`Bd hℬ`.

## Main declarations

- `Papers.arxiv_2504_18873.IsChainOn`, `Papers.arxiv_2504_18873.chainVariation`,
  `Papers.arxiv_2504_18873.posPartSum`, `Papers.arxiv_2504_18873.negPartSum`: finite monotone
  chains in `ℬ`, total variation sums, and positive/negative increment sums.
- `Papers.arxiv_2504_18873.HasBoundedVariationOn`, `Papers.arxiv_2504_18873.totalVariation`:
  bounded variation on a set-algebra and total variation functional, with closure under linear
  combinations, duality, monotonicity, antitonicity, and nonnegative modular charges.
- `Papers.arxiv_2504_18873.posVarPart`, `Papers.arxiv_2504_18873.negVarPart`,
  `Papers.arxiv_2504_18873.hasBoundedVariationOn_iff_exists_monotone_sub`: canonical Jordan
  decomposition on a set-algebra.
- `Papers.arxiv_2504_18873.choquetExt`: general Choquet extension for setfunctions of bounded
  variation, with integral formulas, linearity in `φ`, positive homogeneity, translation and
  negation-duality identities, and Lipschitz continuity on `Bd hℬ`.

## Source correspondence

Corresponds to `arXiv:2504.18873` (submitted 2025-04-26), `main.tex` Section 2 ("Choquet
integrals", paragraphs "Bounded variation" and "Simple properties"):
- `SSEC:BD-VAR`: `IsChainOn`, `chainVariation`, `posPartSum`, `negPartSum`,
  `HasBoundedVariationOn`, `totalVariation`, `HasBoundedVariationOn.bdd`,
  `HasBoundedVariationOn.of_isMonotoneOn`, `HasBoundedVariationOn.of_antitone`,
  `HasBoundedVariationOn.of_nonneg_modular`.
- `LEM:BD-VAR`, `EQ:ALPHA-BETA-DEF`: `posVarPart`, `negVarPart`, `isMonotoneOn_posVarPart`,
  `isMonotoneOn_negVarPart`, `posVarPart_sub_negVarPart`,
  `hasBoundedVariationOn_iff_exists_monotone_sub`.
- `EQ:WH-DEF2`: `choquetExt`, `choquetExt_eq_monoChoquet_sub`, `choquetExt_eq_intervalIntegral`,
  `choquetExt_eq_intervalIntegral_measurable`, `choquetExt_eq_integral_Ioi_measurable`.
- `LEM:HAT-LIN`: `choquetExt_add_fn`, `choquetExt_smul_fn`, `choquetExt_neg_fn`.
- `LEM:HAT-CONT`: `choquetExt_smul_fun_nonneg`, `choquetExt_smul_fun_pos`,
  `choquetExt_add_const`, `choquetExt_const`, `choquetExt_neg`,
  `abs_choquetExt_sub_le_totalVariation`, `abs_choquetExt_sub_le`, `continuous_choquetExt`.

## Formalization Notes

In `main.tex` (`LEM:HAT-LIN`), the statement refers to "bounded setfunctions on `ℬ`" whereas the
Choquet extension (`EQ:WH-DEF2`) and its proof require bounded variation and normalization at `∅`.
Accordingly, `choquetExt_add_fn`, `choquetExt_smul_fn`, and `choquetExt_neg_fn` are stated under
`HasBoundedVariationOn` and `φ ∅ = 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Pointwise

namespace Papers.arxiv_2504_18873

section ChainsAndVariation

/-- A finite monotone chain `∅ = X 0 ⊆ X 1 ⊆ ⋯ ⊆ X (Fin.last n) = S` of sets in `ℬ`. -/
def IsChainOn {J : Type*} (ℬ : Set (Set J)) (S : Set J) {n : ℕ}
    (X : Fin (n + 1) → Set J) : Prop :=
  (∀ i, X i ∈ ℬ) ∧ X 0 = ∅ ∧ X (Fin.last n) = S ∧ Monotone X

/-- Definitional characterization of `IsChainOn`. -/
theorem isChainOn_def {J : Type*} {ℬ : Set (Set J)} {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} :
    IsChainOn ℬ S X ↔ (∀ i, X i ∈ ℬ) ∧ X 0 = ∅ ∧ X (Fin.last n) = S ∧ Monotone X :=
  Iff.rfl

/-- Every element of a chain `IsChainOn ℬ S X` lies in `ℬ`. -/
theorem IsChainOn.mem {J : Type*} {ℬ : Set (Set J)} {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) (i : Fin (n + 1)) : X i ∈ ℬ :=
  hX.1 i

/-- A chain `IsChainOn ℬ S X` starts at `∅`. -/
theorem IsChainOn.zero {J : Type*} {ℬ : Set (Set J)} {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) : X 0 = ∅ :=
  hX.2.1

/-- A chain `IsChainOn ℬ S X` ends at `S`. -/
theorem IsChainOn.last {J : Type*} {ℬ : Set (Set J)} {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) : X (Fin.last n) = S :=
  hX.2.2.1

/-- A chain `IsChainOn ℬ S X` is monotone increasing. -/
theorem IsChainOn.mono {J : Type*} {ℬ : Set (Set J)} {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) : Monotone X :=
  hX.2.2.2

/-- Every element of a chain ending at `S` is a subset of `S`. -/
theorem IsChainOn.subset {J : Type*} {ℬ : Set (Set J)} {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) (i : Fin (n + 1)) : X i ⊆ S :=
  hX.last ▸ hX.mono (Fin.le_last i)

/-- The two-term chain `∅ ⊆ S` is in `IsChainOn ℬ S` whenever `∅ ∈ ℬ` and `S ∈ ℬ`. -/
theorem isChainOn_two {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {S : Set J}
    (hS : S ∈ ℬ) :
    IsChainOn ℬ S (fun i : Fin 2 ↦ if i = 0 then ∅ else S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hℬ.empty_mem
    · simpa using hS
  · simp
  · simp [Fin.last]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- The variation `∑ i : Fin n, |φ (X i.succ) - φ (X i.castSucc)|` of `φ` along a chain
`X : Fin (n + 1) → Set J`. -/
def chainVariation {J : Type*} (φ : Set J → ℝ) {n : ℕ} (X : Fin (n + 1) → Set J) : ℝ :=
  ∑ i : Fin n, |φ (X i.succ) - φ (X i.castSucc)|

/-- The sum of positive increments `∑ i : Fin n, max 0 (φ (X i.succ) - φ (X i.castSucc))` of
`φ` along a chain `X : Fin (n + 1) → Set J`. -/
def posPartSum {J : Type*} (φ : Set J → ℝ) {n : ℕ} (X : Fin (n + 1) → Set J) : ℝ :=
  ∑ i : Fin n, Max.max 0 (φ (X i.succ) - φ (X i.castSucc))

/-- The sum of negative increments `∑ i : Fin n, max 0 (-(φ (X i.succ) - φ (X i.castSucc)))`
of `φ` along a chain `X : Fin (n + 1) → Set J`. -/
def negPartSum {J : Type*} (φ : Set J → ℝ) {n : ℕ} (X : Fin (n + 1) → Set J) : ℝ :=
  ∑ i : Fin n, Max.max 0 (-(φ (X i.succ) - φ (X i.castSucc)))

private theorem sum_fin_sub_eq {α : Type*} [AddCommGroup α] :
    ∀ (n : ℕ) (g : Fin (n + 1) → α),
      (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_eq n (fun i : Fin (n + 1) ↦ g i.castSucc)
    have h1 : (∑ i : Fin n, (g (Fin.castSucc i).succ - g (Fin.castSucc i).castSucc)) =
        ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.succ_castSucc]
    rw [h1, ih, Fin.succ_last, Fin.castSucc_zero]
    abel

/-- The difference between positive and negative increment sums telescopes to
`φ (X (Fin.last n)) - φ (X 0)`. -/
theorem posPartSum_sub_negPartSum {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    posPartSum φ X - negPartSum φ X = φ (X (Fin.last n)) - φ (X 0) := by
  dsimp [posPartSum, negPartSum]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      Max.max 0 (φ (X i.succ) - φ (X i.castSucc)) -
        Max.max 0 (-(φ (X i.succ) - φ (X i.castSucc))) =
      φ (X i.succ) - φ (X i.castSucc) := fun i ↦ by
    rcases le_total 0 (φ (X i.succ) - φ (X i.castSucc)) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h)]
      ring
  simp_rw [hterm]
  exact sum_fin_sub_eq n (fun i ↦ φ (X i))

/-- Along a chain `IsChainOn ℬ S X`, `posPartSum φ X - negPartSum φ X = φ S - φ ∅`. -/
theorem IsChainOn.posPartSum_sub_negPartSum {J : Type*} {ℬ : Set (Set J)} {S : Set J}
    {n : ℕ} {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) (φ : Set J → ℝ) :
    posPartSum φ X - negPartSum φ X = φ S - φ ∅ := by
  rw [Papers.arxiv_2504_18873.posPartSum_sub_negPartSum, hX.last, hX.zero]

/-- The sum of positive and negative increment sums equals `chainVariation`. -/
theorem posPartSum_add_negPartSum {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    posPartSum φ X + negPartSum φ X = chainVariation φ X := by
  dsimp [posPartSum, negPartSum, chainVariation]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (φ (X i.succ) - φ (X i.castSucc)) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h), abs_of_nonneg h, add_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), abs_of_nonpos h, zero_add]

/-- Every positive increment sum is nonnegative. -/
theorem posPartSum_nonneg {J : Type*} (φ : Set J → ℝ) {n : ℕ} (X : Fin (n + 1) → Set J) :
    0 ≤ posPartSum φ X :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

/-- Every negative increment sum is nonnegative. -/
theorem negPartSum_nonneg {J : Type*} (φ : Set J → ℝ) {n : ℕ} (X : Fin (n + 1) → Set J) :
    0 ≤ negPartSum φ X :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

/-- Every chain variation is nonnegative. -/
theorem chainVariation_nonneg {J : Type*} (φ : Set J → ℝ) {n : ℕ} (X : Fin (n + 1) → Set J) :
    0 ≤ chainVariation φ X :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Appending `T ∈ ℬ` with `S ⊆ T` extends a chain `IsChainOn ℬ S X` to `IsChainOn ℬ T`. -/
theorem IsChainOn.extend {J : Type*} {ℬ : Set (Set J)} {S T : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) (hT : T ∈ ℬ) (hST : S ⊆ T) :
    IsChainOn ℬ T (Fin.snoc X T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hT
    | cast j => simpa using hX.mem j
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hX.zero]
  · simp [Fin.snoc_last]
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact Subset.rfl
      | cast i' =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hX.subset i').trans hST
    | cast j' =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j'))
      | cast i' =>
        simp only [Fin.snoc_castSucc]
        exact hX.mono (Fin.castSucc_le_castSucc_iff.1 hij)

private theorem chainVariation_snoc {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) (T : Set J) :
    chainVariation φ (Fin.snoc X T) =
      chainVariation φ X + |φ T - φ (X (Fin.last n))| := by
  dsimp [chainVariation]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

private theorem posPartSum_snoc {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) (T : Set J) :
    posPartSum φ (Fin.snoc X T) =
      posPartSum φ X + Max.max 0 (φ T - φ (X (Fin.last n))) := by
  dsimp [posPartSum]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

private theorem negPartSum_snoc {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) (T : Set J) :
    negPartSum φ (Fin.snoc X T) =
      negPartSum φ X + Max.max 0 (-(φ T - φ (X (Fin.last n)))) := by
  dsimp [negPartSum]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

/-- Extending a chain ending at `S` to `Set.univ` produces a chain on `Set.univ` whose
variation and positive/negative increment sums add the final step from `S` to `Set.univ`. -/
theorem IsChainOn.extend_univ {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {S : Set J} {n : ℕ} {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X)
    (φ : Set J → ℝ) :
    ∃ Y : Fin (n + 2) → Set J, IsChainOn ℬ Set.univ Y ∧
      chainVariation φ Y = chainVariation φ X + |φ Set.univ - φ S| ∧
      posPartSum φ Y = posPartSum φ X + Max.max 0 (φ Set.univ - φ S) ∧
      negPartSum φ Y = negPartSum φ X + Max.max 0 (-(φ Set.univ - φ S)) :=
  ⟨Fin.snoc X Set.univ, hX.extend hℬ.univ_mem (Set.subset_univ S),
    by rw [chainVariation_snoc, hX.last],
    by rw [posPartSum_snoc, hX.last],
    by rw [negPartSum_snoc, hX.last]⟩

/-- Shifting a setfunction by an additive constant leaves `chainVariation` unchanged. -/
theorem IsChainOn.sub_shift {J : Type*} (φ : Set J → ℝ) (c : ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    chainVariation (fun S ↦ φ S - c) X = chainVariation φ X := by
  dsimp [chainVariation]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

private theorem chainVariation_neg {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    chainVariation (-φ) X = chainVariation φ X := by
  dsimp [chainVariation]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show -φ (X i.succ) - -φ (X i.castSucc) = -(φ (X i.succ) - φ (X i.castSucc)) by ring,
    abs_neg]

private theorem chainVariation_smul {J : Type*} (c : ℝ) (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    chainVariation (c • φ) X = |c| * chainVariation φ X := by
  dsimp [chainVariation]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change |c * φ (X i.succ) - c * φ (X i.castSucc)| = |c| * |φ (X i.succ) - φ (X i.castSucc)|
  rw [← mul_sub, abs_mul]

private theorem chainVariation_add_le {J : Type*} (φ ψ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    chainVariation (φ + ψ) X ≤ chainVariation φ X + chainVariation ψ X := by
  dsimp [chainVariation]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change |(φ (X i.succ) + ψ (X i.succ)) - (φ (X i.castSucc) + ψ (X i.castSucc))| ≤
    |φ (X i.succ) - φ (X i.castSucc)| + |ψ (X i.succ) - ψ (X i.castSucc)|
  rw [show φ (X i.succ) + ψ (X i.succ) - (φ (X i.castSucc) + ψ (X i.castSucc)) =
      (φ (X i.succ) - φ (X i.castSucc)) + (ψ (X i.succ) - ψ (X i.castSucc)) by ring]
  exact abs_add_le _ _

/-- A setfunction `φ : Set J → ℝ` has bounded variation on `ℬ` if `chainVariation φ X` is
uniformly bounded over all finite monotone chains `∅ = X 0 ⊆ ⋯ ⊆ X (Fin.last n) = Set.univ`
in `ℬ`. -/
def HasBoundedVariationOn {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  ∃ K : ℝ, ∀ (n : ℕ) (X : Fin (n + 1) → Set J), IsChainOn ℬ Set.univ X → chainVariation φ X ≤ K

/-- Definitional characterization of `HasBoundedVariationOn`. -/
theorem hasBoundedVariationOn_def {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    HasBoundedVariationOn ℬ φ ↔
      ∃ K : ℝ, ∀ (n : ℕ) (X : Fin (n + 1) → Set J),
        IsChainOn ℬ Set.univ X → chainVariation φ X ≤ K :=
  Iff.rfl

/-- Characterization of `HasBoundedVariationOn`. -/
@[simp, grind =]
theorem hasBoundedVariationOn_iff {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    HasBoundedVariationOn ℬ φ ↔
      ∃ K : ℝ, ∀ (n : ℕ) (X : Fin (n + 1) → Set J),
        IsChainOn ℬ Set.univ X → chainVariation φ X ≤ K :=
  Iff.rfl

/-- Congruence of `HasBoundedVariationOn` for setfunctions agreeing on `ℬ`. -/
theorem HasBoundedVariationOn.congr {J : Type*} {ℬ : Set (Set J)} {φ ψ : Set J → ℝ}
    (hφ : HasBoundedVariationOn ℬ φ) (heq : ∀ S ∈ ℬ, φ S = ψ S) :
    HasBoundedVariationOn ℬ ψ := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨K, fun n X hX ↦ ?_⟩
  have hcv : chainVariation ψ X = chainVariation φ X := by
    dsimp [chainVariation]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heq _ (hX.mem i.succ), heq _ (hX.mem i.castSucc)]
  exact hcv ▸ hK n X hX

/-- Every setfunction of bounded variation on a set-algebra `ℬ` is uniformly bounded on `ℬ`. -/
theorem HasBoundedVariationOn.bdd {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) :
    ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨K + |φ ∅|, fun S hS ↦ ?_⟩
  let X : Fin 2 → Set J := fun i ↦ if i = 0 then ∅ else S
  have hX : IsChainOn ℬ S X := isChainOn_two hℬ hS
  obtain ⟨Y, hY, hcv, _, _⟩ := hX.extend_univ hℬ φ
  have hle : chainVariation φ Y ≤ K := hK 2 Y hY
  have hXval : chainVariation φ X = |φ S - φ ∅| := by
    dsimp [chainVariation, X]
    simp
  rw [hcv, hXval] at hle
  have hdiff : |φ S - φ ∅| ≤ K := by
    linarith [abs_nonneg (φ Set.univ - φ S)]
  calc |φ S| = |(φ S - φ ∅) + φ ∅| := by ring_nf
    _ ≤ |φ S - φ ∅| + |φ ∅| := abs_add_le _ _
    _ ≤ K + |φ ∅| := add_le_add hdiff le_rfl

/-- The sum of two setfunctions of bounded variation on `ℬ` has bounded variation on `ℬ`. -/
theorem HasBoundedVariationOn.add {J : Type*} {ℬ : Set (Set J)} {φ ψ : Set J → ℝ}
    (hφ : HasBoundedVariationOn ℬ φ) (hψ : HasBoundedVariationOn ℬ ψ) :
    HasBoundedVariationOn ℬ (φ + ψ) := by
  obtain ⟨K₁, hK₁⟩ := hφ
  obtain ⟨K₂, hK₂⟩ := hψ
  exact ⟨K₁ + K₂, fun n X hX ↦
    (chainVariation_add_le φ ψ X).trans (add_le_add (hK₁ n X hX) (hK₂ n X hX))⟩

/-- The negation of a setfunction of bounded variation on `ℬ` has bounded variation on `ℬ`. -/
theorem HasBoundedVariationOn.neg {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hφ : HasBoundedVariationOn ℬ φ) : HasBoundedVariationOn ℬ (-φ) := by
  obtain ⟨K, hK⟩ := hφ
  exact ⟨K, fun n X hX ↦ (chainVariation_neg φ X).symm ▸ hK n X hX⟩

/-- A scalar multiple of a setfunction of bounded variation on `ℬ` has bounded variation on `ℬ`.
-/
theorem HasBoundedVariationOn.smul {J : Type*} {ℬ : Set (Set J)} (c : ℝ) {φ : Set J → ℝ}
    (hφ : HasBoundedVariationOn ℬ φ) : HasBoundedVariationOn ℬ (c • φ) := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨|c| * K, fun n X hX ↦ ?_⟩
  rw [chainVariation_smul]
  exact mul_le_mul_of_nonneg_left (hK n X hX) (abs_nonneg c)

/-- Shifting a setfunction of bounded variation on `ℬ` by a constant preserves bounded
variation. -/
theorem HasBoundedVariationOn.sub_shift {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hφ : HasBoundedVariationOn ℬ φ) (c : ℝ) :
    HasBoundedVariationOn ℬ (fun S ↦ φ S - c) := by
  obtain ⟨K, hK⟩ := hφ
  exact ⟨K, fun n X hX ↦ (IsChainOn.sub_shift φ c X).symm ▸ hK n X hX⟩

private theorem isChainOn_revCompl {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {n : ℕ} {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ Set.univ X) :
    IsChainOn ℬ Set.univ (fun i ↦ Set.univ \ X (Fin.rev i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change Set.univ \ X (Fin.rev i) ∈ ℬ
    rw [← Set.compl_eq_univ_sdiff]
    exact hℬ.compl_mem (hX.mem (Fin.rev i))
  · simp [hX.last]
  · simp [hX.zero]
  · intro i j hij
    exact Set.sdiff_subset_sdiff_right (hX.mono (Fin.rev_le_rev.2 hij))

private theorem chainVariation_dualSetFn {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    chainVariation (dualSetFn φ) X =
      chainVariation φ (fun i ↦ Set.univ \ X (Fin.rev i)) := by
  dsimp [chainVariation]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
  have h1 : Fin.rev (i.castSucc) = (Fin.rev i).succ := by
    ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  have h2 : Fin.rev (i.succ) = (Fin.rev i).castSucc := by
    ext
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [h1, h2]
  simp only [Fin.revPerm_apply, dualSetFn_apply]
  congr 1
  ring

/-- The dual setfunction `dualSetFn φ` of a setfunction of bounded variation on a set-algebra `ℬ`
has bounded variation on `ℬ`. -/
theorem HasBoundedVariationOn.dualSetFn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) :
    HasBoundedVariationOn ℬ (Papers.arxiv_2504_18873.dualSetFn φ) := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨K, fun n X hX ↦ ?_⟩
  rw [chainVariation_dualSetFn]
  exact hK n _ (isChainOn_revCompl hℬ hX)

/-- Every monotone increasing setfunction on `ℬ` has bounded variation on `ℬ`. -/
theorem HasBoundedVariationOn.of_isMonotoneOn {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hφ : IsMonotoneOn ℬ φ) : HasBoundedVariationOn ℬ φ := by
  refine ⟨φ Set.univ - φ ∅, fun n X hX ↦ ?_⟩
  have hcv : chainVariation φ X = φ Set.univ - φ ∅ := by
    dsimp [chainVariation]
    have hterm : ∀ i : Fin n,
        |φ (X i.succ) - φ (X i.castSucc)| = φ (X i.succ) - φ (X i.castSucc) := fun i ↦
      abs_of_nonneg (sub_nonneg.2 (hφ (hX.mem _) (hX.mem _) (hX.mono i.castSucc_le_succ)))
    simp_rw [hterm]
    rw [sum_fin_sub_eq n (fun i ↦ φ (X i)), hX.last, hX.zero]
  exact hcv.le

/-- Every antitone setfunction on `ℬ` has bounded variation on `ℬ`. -/
theorem HasBoundedVariationOn.of_antitone {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hφ : ∀ ⦃X Y : Set J⦄, X ∈ ℬ → Y ∈ ℬ → X ⊆ Y → φ Y ≤ φ X) :
    HasBoundedVariationOn ℬ φ := by
  have hneg : IsMonotoneOn ℬ (-φ) := fun _ _ hX hY hXY ↦ neg_le_neg (hφ hX hY hXY)
  simpa using (HasBoundedVariationOn.of_isMonotoneOn hneg).neg

/-- Every nonnegative finitely additive setfunction (charge) on a set-algebra `ℬ` has bounded
variation on `ℬ`. -/
theorem HasBoundedVariationOn.of_nonneg_modular {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hnn : ∀ S ∈ ℬ, 0 ≤ φ S)
    (hadd : ∀ S ∈ ℬ, ∀ T ∈ ℬ, Disjoint S T → φ (S ∪ T) = φ S + φ T) :
    HasBoundedVariationOn ℬ φ := by
  refine .of_isMonotoneOn fun S T hS hT hST ↦ ?_
  have hdiff : T \ S ∈ ℬ := hℬ.sdiff_mem hT hS
  have heq : S ∪ (T \ S) = T := Set.union_sdiff_cancel hST
  have hmod : φ (S ∪ (T \ S)) = φ S + φ (T \ S) := hadd S hS (T \ S) hdiff disjoint_sdiff_self_right
  linarith [hnn (T \ S) hdiff, heq ▸ hmod]

/-- The total variation `totalVariation ℬ φ` of `φ` on `ℬ`, defined as the supremum of
`chainVariation φ X` over all chains `IsChainOn ℬ Set.univ X`. -/
noncomputable def totalVariation {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
    IsChainOn ℬ Set.univ X ∧ v = chainVariation φ X}

/-- Definitional characterization of `totalVariation`. -/
theorem totalVariation_def {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) :
    totalVariation ℬ φ =
      sSup {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
        IsChainOn ℬ Set.univ X ∧ v = chainVariation φ X} :=
  rfl

/-- Total variation is always nonnegative. -/
theorem totalVariation_nonneg {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) :
    0 ≤ totalVariation ℬ φ := by
  refine Real.sSup_nonneg ?_
  rintro v ⟨n, X, _, rfl⟩
  exact chainVariation_nonneg φ X

/-- Every chain variation on `Set.univ` is bounded above by `totalVariation ℬ φ` when `φ` has
bounded variation on `ℬ`. -/
theorem chainVariation_le_totalVariation {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hφ : HasBoundedVariationOn ℬ φ) {n : ℕ} {X : Fin (n + 1) → Set J}
    (hX : IsChainOn ℬ Set.univ X) :
    chainVariation φ X ≤ totalVariation ℬ φ := by
  obtain ⟨K, hK⟩ := hφ
  refine le_csSup ⟨K, ?_⟩ ⟨n, X, hX, rfl⟩
  rintro v ⟨m, Y, hY, rfl⟩
  exact hK m Y hY

/-- On a set-algebra `ℬ`, if every chain variation on `Set.univ` is at most `K`, then
`totalVariation ℬ φ ≤ K`. -/
theorem totalVariation_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ}
    {K : ℝ} (h : ∀ (n : ℕ) (X : Fin (n + 1) → Set J),
      IsChainOn ℬ Set.univ X → chainVariation φ X ≤ K) :
    totalVariation ℬ φ ≤ K := by
  refine csSup_le ?_ ?_
  · refine ⟨_, 1, fun i : Fin 2 ↦ if i = 0 then ∅ else Set.univ,
      isChainOn_two hℬ hℬ.univ_mem, rfl⟩
  · rintro v ⟨n, X, hX, rfl⟩
    exact h n X hX

/-- Every chain variation along a chain ending at any `S ∈ ℬ` is at most `totalVariation ℬ φ`
when `φ` has bounded variation on a set-algebra `ℬ`. -/
theorem chainVariation_le_totalVariation_of_mem {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) {S : Set J}
    {n : ℕ} {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) :
    chainVariation φ X ≤ totalVariation ℬ φ := by
  obtain ⟨Y, hY, hcv, _, _⟩ := hX.extend_univ hℬ φ
  have hle : chainVariation φ Y ≤ totalVariation ℬ φ := chainVariation_le_totalVariation hφ hY
  linarith [abs_nonneg (φ Set.univ - φ S)]

/-- Every positive increment sum along a chain in `ℬ` is at most `totalVariation ℬ φ` when `φ`
has bounded variation on a set-algebra `ℬ`. -/
theorem posPartSum_le_totalVariation {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) :
    posPartSum φ X ≤ totalVariation ℬ φ := by
  have h1 : posPartSum φ X + negPartSum φ X = chainVariation φ X :=
    posPartSum_add_negPartSum φ X
  have h2 : chainVariation φ X ≤ totalVariation ℬ φ :=
    chainVariation_le_totalVariation_of_mem hℬ hφ hX
  linarith [negPartSum_nonneg φ X]

/-- Every negative increment sum along a chain in `ℬ` is at most `totalVariation ℬ φ` when `φ`
has bounded variation on a set-algebra `ℬ`. -/
theorem negPartSum_le_totalVariation {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) {S : Set J} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ S X) :
    negPartSum φ X ≤ totalVariation ℬ φ := by
  have h1 : posPartSum φ X + negPartSum φ X = chainVariation φ X :=
    posPartSum_add_negPartSum φ X
  have h2 : chainVariation φ X ≤ totalVariation ℬ φ :=
    chainVariation_le_totalVariation_of_mem hℬ hφ hX
  linarith [posPartSum_nonneg φ X]

end ChainsAndVariation

section CanonicalDecomposition

/-- The positive variation part `posVarPart ℬ φ S` of `φ` at `S`, defined as the supremum of
positive increment sums over chains from `∅` to `S` in `ℬ`. -/
noncomputable def posVarPart {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (S : Set J) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J), IsChainOn ℬ S X ∧ v = posPartSum φ X}

/-- The negative variation part `negVarPart ℬ φ S` of `φ` at `S`, defined as the supremum of
negative increment sums over chains from `∅` to `S` in `ℬ`. -/
noncomputable def negVarPart {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (S : Set J) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J), IsChainOn ℬ S X ∧ v = negPartSum φ X}

/-- Definitional characterization of `posVarPart`. -/
theorem posVarPart_def {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (S : Set J) :
    posVarPart ℬ φ S =
      sSup {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J), IsChainOn ℬ S X ∧ v = posPartSum φ X} :=
  rfl

/-- Definitional characterization of `negVarPart`. -/
theorem negVarPart_def {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (S : Set J) :
    negVarPart ℬ φ S =
      sSup {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J), IsChainOn ℬ S X ∧ v = negPartSum φ X} :=
  rfl

/-- Every positive variation part is nonnegative. -/
theorem posVarPart_nonneg {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (S : Set J) :
    0 ≤ posVarPart ℬ φ S := by
  refine Real.sSup_nonneg ?_
  rintro v ⟨n, X, _, rfl⟩
  exact posPartSum_nonneg φ X

/-- Every negative variation part is nonnegative. -/
theorem negVarPart_nonneg {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (S : Set J) :
    0 ≤ negVarPart ℬ φ S := by
  refine Real.sSup_nonneg ?_
  rintro v ⟨n, X, _, rfl⟩
  exact negPartSum_nonneg φ X

private theorem isChainOn_empty_const {J : Type*} {ℬ : Set (Set J)} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ ∅ X) (i : Fin (n + 1)) : X i = ∅ :=
  Set.eq_empty_of_subset (hX.subset i) rfl

/-- The positive variation part vanishes at `∅`. -/
@[simp] theorem posVarPart_empty {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    posVarPart ℬ φ ∅ = 0 := by
  refine le_antisymm ?_ (posVarPart_nonneg ℬ φ ∅)
  refine Real.sSup_le ?_ le_rfl
  rintro v ⟨n, X, hX, rfl⟩
  dsimp [posPartSum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [isChainOn_empty_const hX i.succ, isChainOn_empty_const hX i.castSucc, sub_self, max_self]

/-- The negative variation part vanishes at `∅`. -/
@[simp] theorem negVarPart_empty {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    negVarPart ℬ φ ∅ = 0 := by
  refine le_antisymm ?_ (negVarPart_nonneg ℬ φ ∅)
  refine Real.sSup_le ?_ le_rfl
  rintro v ⟨n, X, hX, rfl⟩
  dsimp [negPartSum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [isChainOn_empty_const hX i.succ, isChainOn_empty_const hX i.castSucc, sub_self, neg_zero,
    max_self]

/-- Every positive variation part is bounded above by `totalVariation ℬ φ`. -/
theorem posVarPart_le_totalVariation {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (S : Set J) :
    posVarPart ℬ φ S ≤ totalVariation ℬ φ := by
  refine Real.sSup_le ?_ (totalVariation_nonneg ℬ φ)
  rintro v ⟨n, X, hX, rfl⟩
  exact posPartSum_le_totalVariation hℬ hφ hX

/-- Every negative variation part is bounded above by `totalVariation ℬ φ`. -/
theorem negVarPart_le_totalVariation {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (S : Set J) :
    negVarPart ℬ φ S ≤ totalVariation ℬ φ := by
  refine Real.sSup_le ?_ (totalVariation_nonneg ℬ φ)
  rintro v ⟨n, X, hX, rfl⟩
  exact negPartSum_le_totalVariation hℬ hφ hX

private theorem bddAbove_posPartSum {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (S : Set J) :
    BddAbove {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
      IsChainOn ℬ S X ∧ v = posPartSum φ X} :=
  ⟨totalVariation ℬ φ, by rintro _ ⟨_, _, hX, rfl⟩; exact posPartSum_le_totalVariation hℬ hφ hX⟩

private theorem bddAbove_negPartSum {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (S : Set J) :
    BddAbove {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
      IsChainOn ℬ S X ∧ v = negPartSum φ X} :=
  ⟨totalVariation ℬ φ, by rintro _ ⟨_, _, hX, rfl⟩; exact negPartSum_le_totalVariation hℬ hφ hX⟩

/-- `posVarPart ℬ φ` is monotone increasing on `ℬ` when `φ` has bounded variation on `ℬ`. -/
theorem isMonotoneOn_posVarPart {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) :
    IsMonotoneOn ℬ (posVarPart ℬ φ) := by
  intro S T _ hT hST
  refine Real.sSup_le ?_ (posVarPart_nonneg ℬ φ T)
  rintro v ⟨n, X, hX, rfl⟩
  have hY : IsChainOn ℬ T (Fin.snoc X T) := hX.extend hT hST
  have hle : posPartSum φ X ≤ posPartSum φ (Fin.snoc X T) := by
    rw [posPartSum_snoc]
    linarith [le_max_left (0 : ℝ) (φ T - φ (X (Fin.last n)))]
  exact hle.trans (le_csSup (bddAbove_posPartSum hℬ hφ T) ⟨n + 1, Fin.snoc X T, hY, rfl⟩)

/-- `negVarPart ℬ φ` is monotone increasing on `ℬ` when `φ` has bounded variation on `ℬ`. -/
theorem isMonotoneOn_negVarPart {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) :
    IsMonotoneOn ℬ (negVarPart ℬ φ) := by
  intro S T _ hT hST
  refine Real.sSup_le ?_ (negVarPart_nonneg ℬ φ T)
  rintro v ⟨n, X, hX, rfl⟩
  have hY : IsChainOn ℬ T (Fin.snoc X T) := hX.extend hT hST
  have hle : negPartSum φ X ≤ negPartSum φ (Fin.snoc X T) := by
    rw [negPartSum_snoc]
    linarith [le_max_left (0 : ℝ) (-(φ T - φ (X (Fin.last n))))]
  exact hle.trans (le_csSup (bddAbove_negPartSum hℬ hφ T) ⟨n + 1, Fin.snoc X T, hY, rfl⟩)

/-- For any `S ∈ ℬ`, `posVarPart ℬ φ S - negVarPart ℬ φ S = φ S - φ ∅` when `φ` has bounded
variation on a set-algebra `ℬ`. -/
theorem posVarPart_sub_negVarPart_general {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) {S : Set J} (hS : S ∈ ℬ) :
    posVarPart ℬ φ S - negVarPart ℬ φ S = φ S - φ ∅ := by
  have hne_pos : {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
      IsChainOn ℬ S X ∧ v = posPartSum φ X}.Nonempty :=
    ⟨_, 1, _, isChainOn_two hℬ hS, rfl⟩
  have hne_neg : {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
      IsChainOn ℬ S X ∧ v = negPartSum φ X}.Nonempty :=
    ⟨_, 1, _, isChainOn_two hℬ hS, rfl⟩
  have h1 : posVarPart ℬ φ S ≤ negVarPart ℬ φ S + (φ S - φ ∅) := by
    refine csSup_le hne_pos ?_
    rintro v ⟨n, X, hX, rfl⟩
    have htele := hX.posPartSum_sub_negPartSum φ
    have hle : negPartSum φ X ≤ negVarPart ℬ φ S :=
      le_csSup (bddAbove_negPartSum hℬ hφ S) ⟨n, X, hX, rfl⟩
    linarith
  have h2 : negVarPart ℬ φ S ≤ posVarPart ℬ φ S - (φ S - φ ∅) := by
    refine csSup_le hne_neg ?_
    rintro v ⟨n, X, hX, rfl⟩
    have htele := hX.posPartSum_sub_negPartSum φ
    have hle : posPartSum φ X ≤ posVarPart ℬ φ S :=
      le_csSup (bddAbove_posPartSum hℬ hφ S) ⟨n, X, hX, rfl⟩
    linarith
  linarith

/-- For any `S ∈ ℬ`, `posVarPart ℬ φ S - negVarPart ℬ φ S = φ S` when `φ` has bounded variation
on a set-algebra `ℬ` and `φ ∅ = 0`. -/
theorem posVarPart_sub_negVarPart {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0)
    {S : Set J} (hS : S ∈ ℬ) :
    posVarPart ℬ φ S - negVarPart ℬ φ S = φ S := by
  rw [posVarPart_sub_negVarPart_general hℬ hφ hS, hφ0, sub_zero]

/-- On `Set.univ`, the positive and negative variation parts sum to `totalVariation ℬ φ`. -/
theorem posVarPart_univ_add_negVarPart_univ {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) :
    posVarPart ℬ φ Set.univ + negVarPart ℬ φ Set.univ = totalVariation ℬ φ := by
  have hge : totalVariation ℬ φ ≤ posVarPart ℬ φ Set.univ + negVarPart ℬ φ Set.univ := by
    refine totalVariation_le hℬ fun n X hX ↦ ?_
    rw [← posPartSum_add_negPartSum φ X]
    exact add_le_add
      (le_csSup (bddAbove_posPartSum hℬ hφ Set.univ) ⟨n, X, hX, rfl⟩)
      (le_csSup (bddAbove_negPartSum hℬ hφ Set.univ) ⟨n, X, hX, rfl⟩)
  have hne_pos : {v : ℝ | ∃ (n : ℕ) (X : Fin (n + 1) → Set J),
      IsChainOn ℬ Set.univ X ∧ v = posPartSum φ X}.Nonempty :=
    ⟨_, 1, _, isChainOn_two hℬ hℬ.univ_mem, rfl⟩
  have h2pos : posVarPart ℬ φ Set.univ ≤
      (totalVariation ℬ φ + (φ Set.univ - φ ∅)) / 2 := by
    refine csSup_le hne_pos ?_
    rintro v ⟨n, X, hX, rfl⟩
    have htele := hX.posPartSum_sub_negPartSum φ
    have hsum : posPartSum φ X + negPartSum φ X ≤ totalVariation ℬ φ := by
      rw [posPartSum_add_negPartSum]
      exact chainVariation_le_totalVariation hφ hX
    linarith
  have hsub := posVarPart_sub_negVarPart_general hℬ hφ hℬ.univ_mem
  linarith

/-- A setfunction on a set-algebra `(J, ℬ)` has bounded variation if and only if it agrees on
`ℬ` with the difference of two monotone increasing setfunctions on `ℬ`. -/
theorem hasBoundedVariationOn_iff_exists_monotone_sub {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    HasBoundedVariationOn ℬ φ ↔
      ∃ μ ν : Set J → ℝ, IsMonotoneOn ℬ μ ∧ IsMonotoneOn ℬ ν ∧ ∀ S ∈ ℬ, φ S = μ S - ν S := by
  constructor
  · intro hφ
    refine ⟨fun S ↦ posVarPart ℬ φ S + φ ∅, negVarPart ℬ φ, ?_,
      isMonotoneOn_negVarPart hℬ hφ, fun S hS ↦ ?_⟩
    · intro S T hS hT hST
      exact add_le_add (isMonotoneOn_posVarPart hℬ hφ hS hT hST) le_rfl
    · have hsub := posVarPart_sub_negVarPart_general hℬ hφ hS
      linarith
  · rintro ⟨μ, ν, hμ, hν, hsub⟩
    have hbv : HasBoundedVariationOn ℬ (μ - ν) :=
      (HasBoundedVariationOn.of_isMonotoneOn hμ).add
        (HasBoundedVariationOn.of_isMonotoneOn hν).neg
    exact hbv.congr fun S hS ↦ (hsub S hS).symm

end CanonicalDecomposition

section GeneralChoquet

/-- The Choquet extension of a setfunction `φ` of bounded variation on a set-algebra `ℬ`,
defined via its canonical decomposition `choquetExt hℬ φ f = monoChoquet hℬ (posVarPart ℬ φ) f -
monoChoquet hℬ (negVarPart ℬ φ) f`. -/
noncomputable def choquetExt {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (f : Bd hℬ) : ℝ :=
  monoChoquet hℬ (posVarPart ℬ φ) f - monoChoquet hℬ (negVarPart ℬ φ) f

/-- Definitional characterization of `choquetExt`. -/
theorem choquetExt_def {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ)
    (f : Bd hℬ) :
    choquetExt hℬ φ f =
      monoChoquet hℬ (posVarPart ℬ φ) f - monoChoquet hℬ (negVarPart ℬ φ) f :=
  rfl

private theorem monoChoquet_congr {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ₁ φ₂ : Set J → ℝ} (hφ₁ : IsMonotoneOn ℬ φ₁) (hφ₂ : IsMonotoneOn ℬ φ₂)
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) (heq : ∀ S ∈ ℬ, φ₁ S = φ₂ S) (f : Bd hℬ) :
    monoChoquet hℬ φ₁ f = monoChoquet hℬ φ₂ f := by
  rw [monoChoquet_eq_intervalIntegral hℬ hφ₁ hφ₁0 f le_rfl,
    monoChoquet_eq_intervalIntegral hℬ hφ₂ hφ₂0 f le_rfl,
    heq Set.univ hℬ.univ_mem]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact le_antisymm
    (upperInf_mono_fn hℬ hφ₁ (fun S hS ↦ (heq S hS).le) _)
    (upperInf_mono_fn hℬ hφ₂ (fun S hS ↦ (heq S hS).symm.le) _)

private theorem monoChoquet_zero_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (f : Bd hℬ) : monoChoquet hℬ (0 : Set J → ℝ) f = 0 := by
  have h0 : IsMonotoneOn ℬ (0 : Set J → ℝ) := fun _ _ _ _ _ ↦ le_rfl
  have hsmul : (0 : ℝ) • (0 : Set J → ℝ) = 0 := zero_smul ℝ (0 : Set J → ℝ)
  have h := monoChoquet_smul_fn hℬ le_rfl h0 rfl f
  rw [hsmul, zero_mul] at h
  exact h

/-- `choquetExt` is independent of the monotone decomposition: if `φ` agrees on `ℬ` with
`μ₁ - ν₁` where `μ₁, ν₁` are monotone increasing on `ℬ` and vanish at `∅`, then
`choquetExt hℬ φ f = monoChoquet hℬ μ₁ f - monoChoquet hℬ ν₁ f`. -/
theorem choquetExt_eq_monoChoquet_sub {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ μ₁ ν₁ : Set J → ℝ} (hμ₁ : IsMonotoneOn ℬ μ₁) (hν₁ : IsMonotoneOn ℬ ν₁)
    (hμ₁0 : μ₁ ∅ = 0) (hν₁0 : ν₁ ∅ = 0) (hsub : ∀ S ∈ ℬ, φ S = μ₁ S - ν₁ S)
    (f : Bd hℬ) :
    choquetExt hℬ φ f = monoChoquet hℬ μ₁ f - monoChoquet hℬ ν₁ f := by
  have hφ : HasBoundedVariationOn ℬ φ :=
    (hasBoundedVariationOn_iff_exists_monotone_sub hℬ φ).2 ⟨μ₁, ν₁, hμ₁, hν₁, hsub⟩
  have hφ0 : φ ∅ = 0 := by
    rw [hsub ∅ hℬ.empty_mem, hμ₁0, hν₁0, sub_zero]
  have hμ : IsMonotoneOn ℬ (posVarPart ℬ φ) := isMonotoneOn_posVarPart hℬ hφ
  have hν : IsMonotoneOn ℬ (negVarPart ℬ φ) := isMonotoneOn_negVarPart hℬ hφ
  have heq_add : ∀ S ∈ ℬ, (posVarPart ℬ φ + ν₁) S = (negVarPart ℬ φ + μ₁) S := by
    intro S hS
    simp only [Pi.add_apply]
    have hs1 := posVarPart_sub_negVarPart hℬ hφ hφ0 hS
    have hs2 := hsub S hS
    linarith
  have hcongr := monoChoquet_congr hℬ (hμ.add hν₁) (hν.add hμ₁)
    (by simp [posVarPart_empty, hν₁0]) (by simp [negVarPart_empty, hμ₁0]) heq_add f
  rw [monoChoquet_add_fn hℬ hμ hν₁ posVarPart_empty hν₁0 f,
    monoChoquet_add_fn hℬ hν hμ₁ negVarPart_empty hμ₁0 f] at hcongr
  rw [choquetExt_def]
  linarith

/-- For a monotone increasing setfunction `φ` on `ℬ` with `φ ∅ = 0`, `choquetExt` coincides
with `monoChoquet`. -/
theorem choquetExt_eq_monoChoquet {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    choquetExt hℬ φ f = monoChoquet hℬ φ f := by
  have h0 : IsMonotoneOn ℬ (0 : Set J → ℝ) := fun _ _ _ _ _ ↦ le_rfl
  rw [choquetExt_eq_monoChoquet_sub hℬ hφ h0 hφ0 rfl (fun S _ ↦ by simp) f,
    monoChoquet_zero_fn hℬ f, sub_zero]

/-- `choquetExt` vanishes at `0`. -/
@[simp] theorem choquetExt_zero {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) : choquetExt hℬ φ 0 = 0 := by
  rw [choquetExt_def, monoChoquet_zero, monoChoquet_zero, sub_self]

/-- `choquetExt` extends `φ` from `ℬ` via indicator functions `Bd.indicator hℬ S hS`. -/
theorem choquetExt_indicator {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0)
    {S : Set J} (hS : S ∈ ℬ) :
    choquetExt hℬ φ (Bd.indicator hℬ S hS) = φ S := by
  rw [choquetExt_def,
    monoChoquet_indicator hℬ (isMonotoneOn_posVarPart hℬ hφ) posVarPart_empty hS,
    monoChoquet_indicator hℬ (isMonotoneOn_negVarPart hℬ hφ) negVarPart_empty hS,
    posVarPart_sub_negVarPart hℬ hφ hφ0 hS]

/-- Interval integral formula for `choquetExt` in terms of `upperInf` of the canonical variation
parts, for any `c ≥ ‖f‖`. -/
theorem choquetExt_eq_intervalIntegral {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {c : ℝ} (hc : ‖f‖ ≤ c) :
    choquetExt hℬ φ f =
      (∫ t in (-c)..c, upperInf ℬ (posVarPart ℬ φ) {x | t ≤ f x} -
        upperInf ℬ (negVarPart ℬ φ) {x | t ≤ f x}) - c * φ Set.univ := by
  have hμ := isMonotoneOn_posVarPart hℬ hφ
  have hν := isMonotoneOn_negVarPart hℬ hφ
  rw [choquetExt_def,
    monoChoquet_eq_intervalIntegral hℬ hμ posVarPart_empty f hc,
    monoChoquet_eq_intervalIntegral hℬ hν negVarPart_empty f hc]
  have hint_sub :
      (∫ t in (-c)..c, upperInf ℬ (posVarPart ℬ φ) {x | t ≤ f x}) -
        (∫ t in (-c)..c, upperInf ℬ (negVarPart ℬ φ) {x | t ≤ f x}) =
      ∫ t in (-c)..c, upperInf ℬ (posVarPart ℬ φ) {x | t ≤ f x} -
        upperInf ℬ (negVarPart ℬ φ) {x | t ≤ f x} :=
    (intervalIntegral.integral_sub
      (upperInf_superlevel_intervalIntegrable hℬ hμ f (-c) c)
      (upperInf_superlevel_intervalIntegrable hℬ hν f (-c) c)).symm
  have huniv := posVarPart_sub_negVarPart hℬ hφ hφ0 hℬ.univ_mem
  rw [← hint_sub, ← huniv]
  ring

/-- On a measurable space with `ℬ = {S | MeasurableSet S}`, `choquetExt` equals the classical
signed Choquet integral `∫_{-c}^c φ({f ≥ t}) dt - c φ(J)` for any `c ≥ ‖f‖`. -/
theorem choquetExt_eq_intervalIntegral_measurable {J : Type*} [MeasurableSpace J]
    {hℬ : IsSetAlgebra {S : Set J | MeasurableSet S}} {φ : Set J → ℝ}
    (hφ : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {c : ℝ} (hc : ‖f‖ ≤ c) :
    choquetExt hℬ φ f = (∫ t in (-c)..c, φ {x | t ≤ f x}) - c * φ Set.univ := by
  have hμ := isMonotoneOn_posVarPart hℬ hφ
  have hν := isMonotoneOn_negVarPart hℬ hφ
  have hm : Measurable (f : J → ℝ) := (isSetAlgebraMeasurable_measurableSet_iff f).1 f.measurable
  have hpre : ∀ t : ℝ, MeasurableSet {x : J | t ≤ f x} := fun t ↦ measurableSet_Ici.preimage hm
  have hanti_μ : Antitone fun t : ℝ ↦ posVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x} :=
    fun _ _ hst ↦ hμ (hpre _) (hpre _) fun _ hx ↦ hst.trans hx
  have hanti_ν : Antitone fun t : ℝ ↦ negVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x} :=
    fun _ _ hst ↦ hν (hpre _) (hpre _) fun _ hx ↦ hst.trans hx
  rw [choquetExt_def,
    monoChoquet_eq_intervalIntegral_measurable hμ posVarPart_empty f hc,
    monoChoquet_eq_intervalIntegral_measurable hν negVarPart_empty f hc]
  have hint_sub :
      (∫ t in (-c)..c, posVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x}) -
        (∫ t in (-c)..c, negVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x}) =
      ∫ t in (-c)..c, φ {x | t ≤ f x} := by
    rw [← intervalIntegral.integral_sub hanti_μ.intervalIntegrable hanti_ν.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact posVarPart_sub_negVarPart hℬ hφ hφ0 (hpre t)
  have huniv := posVarPart_sub_negVarPart hℬ hφ hφ0 hℬ.univ_mem
  rw [← hint_sub, ← huniv]
  ring

/-- On a measurable space with `ℬ = {S | MeasurableSet S}` and a nonnegative function
`f ∈ bdNonneg hℬ`, `choquetExt` equals the improper integral `∫₀^∞ φ({f ≥ t}) dt`. -/
theorem choquetExt_eq_integral_Ioi_measurable {J : Type*} [MeasurableSpace J]
    {hℬ : IsSetAlgebra {S : Set J | MeasurableSet S}} {φ : Set J → ℝ}
    (hφ : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    {f : Bd hℬ} (hf : f ∈ bdNonneg hℬ) :
    choquetExt hℬ φ f = ∫ t in Set.Ioi (0 : ℝ), φ {x | t ≤ f x} := by
  have hμ := isMonotoneOn_posVarPart hℬ hφ
  have hν := isMonotoneOn_negVarPart hℬ hφ
  have hm : Measurable (f : J → ℝ) := (isSetAlgebraMeasurable_measurableSet_iff f).1 f.measurable
  have hpre : ∀ t : ℝ, MeasurableSet {x : J | t ≤ f x} := fun t ↦ measurableSet_Ici.preimage hm
  have hanti_μ : Antitone fun t : ℝ ↦ posVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x} :=
    fun _ _ hst ↦ hμ (hpre _) (hpre _) fun _ hx ↦ hst.trans hx
  have hanti_ν : Antitone fun t : ℝ ↦ negVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x} :=
    fun _ _ hst ↦ hν (hpre _) (hpre _) fun _ hx ↦ hst.trans hx
  let g : ℝ → ℝ := fun t ↦ φ {x | t ≤ f x}
  have hg_eq : g = (fun t ↦ posVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x}) -
      (fun t ↦ negVarPart {S : Set J | MeasurableSet S} φ {x | t ≤ f x}) := by
    ext t
    exact (posVarPart_sub_negVarPart hℬ hφ hφ0 (hpre t)).symm
  have hg_int : ∀ a b, IntervalIntegrable g volume a b := fun a b ↦ by
    rw [hg_eq]
    exact hanti_μ.intervalIntegrable.sub hanti_ν.intervalIntegrable
  rw [choquetExt_eq_intervalIntegral_measurable hφ hφ0 f le_rfl]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-‖f‖) 0) (hg_int 0 ‖f‖)]
  have hneg : (∫ t in (-‖f‖)..0, g t) = ‖f‖ * φ Set.univ := by
    have hcongr : Set.EqOn g (fun _ ↦ φ Set.univ) [[-‖f‖, 0]] := by
      intro t ht
      have ht0 : t ≤ 0 := ((Set.uIcc_of_le (neg_nonpos.2 (norm_nonneg f))).symm ▸ ht).2
      have huniv : {x : J | t ≤ f x} = Set.univ :=
        Set.eq_univ_iff_forall.2 fun x ↦ ht0.trans ((mem_bdNonneg hℬ f).1 hf x)
      simp only [g, huniv]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_neg_eq_add, zero_add]
  have hint1 : IntegrableOn g (Set.Ioc 0 ‖f‖) volume := (hg_int 0 ‖f‖).1
  have htail_zero : Set.EqOn g (0 : ℝ → ℝ) (Set.Ioi ‖f‖) := fun t ht ↦ by
    have hempty : {x : J | t ≤ f x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
      have hle := (abs_le.1 (f.abs_apply_le_norm x)).2
      exact (lt_of_le_of_lt hle ht).not_ge hx
    simp only [g, hempty, hφ0, Pi.zero_apply]
  have hint2 : IntegrableOn g (Set.Ioi ‖f‖) volume :=
    integrableOn_zero.congr_fun htail_zero.symm measurableSet_Ioi
  have htail : (∫ t in Set.Ioi ‖f‖, g t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ htail_zero ht
  have hunion := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2
  rw [Set.Ioc_union_Ioi_eq_Ioi (norm_nonneg f)] at hunion
  rw [hneg, add_sub_cancel_left, intervalIntegral.integral_of_le (norm_nonneg f)]
  change (∫ t in Set.Ioc 0 ‖f‖, g t) = ∫ t in Set.Ioi 0, g t
  linarith

end GeneralChoquet

section LinearityAndContinuity

/-- Additivity of `choquetExt` in the bounded-variation setfunction `φ`. -/
theorem choquetExt_add_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hψ : HasBoundedVariationOn ℬ ψ)
    (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0) (f : Bd hℬ) :
    choquetExt hℬ (φ + ψ) f = choquetExt hℬ φ f + choquetExt hℬ ψ f := by
  let μ₁ : Set J → ℝ := posVarPart ℬ φ + posVarPart ℬ ψ
  let ν₁ : Set J → ℝ := negVarPart ℬ φ + negVarPart ℬ ψ
  have hμ₁ : IsMonotoneOn ℬ μ₁ :=
    (isMonotoneOn_posVarPart hℬ hφ).add (isMonotoneOn_posVarPart hℬ hψ)
  have hν₁ : IsMonotoneOn ℬ ν₁ :=
    (isMonotoneOn_negVarPart hℬ hφ).add (isMonotoneOn_negVarPart hℬ hψ)
  have hμ₁0 : μ₁ ∅ = 0 := by simp [μ₁, posVarPart_empty]
  have hν₁0 : ν₁ ∅ = 0 := by simp [ν₁, negVarPart_empty]
  have hsub : ∀ S ∈ ℬ, (φ + ψ) S = μ₁ S - ν₁ S := fun S hS ↦ by
    simp only [Pi.add_apply, μ₁, ν₁]
    rw [← posVarPart_sub_negVarPart hℬ hφ hφ0 hS, ← posVarPart_sub_negVarPart hℬ hψ hψ0 hS]
    ring
  rw [choquetExt_eq_monoChoquet_sub hℬ hμ₁ hν₁ hμ₁0 hν₁0 hsub f,
    monoChoquet_add_fn hℬ (isMonotoneOn_posVarPart hℬ hφ) (isMonotoneOn_posVarPart hℬ hψ)
      posVarPart_empty posVarPart_empty f,
    monoChoquet_add_fn hℬ (isMonotoneOn_negVarPart hℬ hφ) (isMonotoneOn_negVarPart hℬ hψ)
      negVarPart_empty negVarPart_empty f]
  simp only [choquetExt_def]
  ring

/-- Homogeneity of `choquetExt` under arbitrary real scalar multiplication of `φ`. -/
theorem choquetExt_smul_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0)
    (c : ℝ) (f : Bd hℬ) :
    choquetExt hℬ (c • φ) f = c * choquetExt hℬ φ f := by
  have hμ := isMonotoneOn_posVarPart hℬ hφ
  have hν := isMonotoneOn_negVarPart hℬ hφ
  rcases le_total 0 c with hc | hc
  · let μ₁ : Set J → ℝ := c • posVarPart ℬ φ
    let ν₁ : Set J → ℝ := c • negVarPart ℬ φ
    have hμ₁ : IsMonotoneOn ℬ μ₁ := hμ.smul_nonneg hc
    have hν₁ : IsMonotoneOn ℬ ν₁ := hν.smul_nonneg hc
    have hμ₁0 : μ₁ ∅ = 0 := by simp [μ₁, posVarPart_empty]
    have hν₁0 : ν₁ ∅ = 0 := by simp [ν₁, negVarPart_empty]
    have hsub : ∀ S ∈ ℬ, (c • φ) S = μ₁ S - ν₁ S := fun S hS ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, μ₁, ν₁]
      rw [← posVarPart_sub_negVarPart hℬ hφ hφ0 hS]
      ring
    rw [choquetExt_eq_monoChoquet_sub hℬ hμ₁ hν₁ hμ₁0 hν₁0 hsub f,
      monoChoquet_smul_fn hℬ hc hμ posVarPart_empty f,
      monoChoquet_smul_fn hℬ hc hν negVarPart_empty f,
      choquetExt_def]
    ring
  · have hc' : 0 ≤ -c := neg_nonneg.2 hc
    let μ₁ : Set J → ℝ := (-c) • negVarPart ℬ φ
    let ν₁ : Set J → ℝ := (-c) • posVarPart ℬ φ
    have hμ₁ : IsMonotoneOn ℬ μ₁ := hν.smul_nonneg hc'
    have hν₁ : IsMonotoneOn ℬ ν₁ := hμ.smul_nonneg hc'
    have hμ₁0 : μ₁ ∅ = 0 := by simp [μ₁, negVarPart_empty]
    have hν₁0 : ν₁ ∅ = 0 := by simp [ν₁, posVarPart_empty]
    have hsub : ∀ S ∈ ℬ, (c • φ) S = μ₁ S - ν₁ S := fun S hS ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, μ₁, ν₁]
      rw [← posVarPart_sub_negVarPart hℬ hφ hφ0 hS]
      ring
    rw [choquetExt_eq_monoChoquet_sub hℬ hμ₁ hν₁ hμ₁0 hν₁0 hsub f,
      monoChoquet_smul_fn hℬ hc' hν negVarPart_empty f,
      monoChoquet_smul_fn hℬ hc' hμ posVarPart_empty f,
      choquetExt_def]
    ring

/-- Negation of `φ` negates `choquetExt hℬ φ`. -/
theorem choquetExt_neg_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    choquetExt hℬ (-φ) f = -choquetExt hℬ φ f := by
  have heq : (-φ : Set J → ℝ) = (-1 : ℝ) • φ := by ext S; simp
  rw [heq, choquetExt_smul_fn hℬ hφ hφ0 (-1) f]
  ring

/-- Positive homogeneity of `choquetExt hℬ φ` in the integrand `f : Bd hℬ` for `0 ≤ c`. -/
theorem choquetExt_smul_fun_nonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) {c : ℝ} (hc : 0 ≤ c) (f : Bd hℬ) :
    choquetExt hℬ φ (c • f) = c * choquetExt hℬ φ f := by
  rw [choquetExt_def,
    monoChoquet_smul_fun_nonneg hℬ (isMonotoneOn_posVarPart hℬ hφ) posVarPart_empty hc f,
    monoChoquet_smul_fun_nonneg hℬ (isMonotoneOn_negVarPart hℬ hφ) negVarPart_empty hc f,
    choquetExt_def]
  ring

/-- Positive homogeneity of `choquetExt hℬ φ` in the integrand `f : Bd hℬ` for `0 < c`. -/
theorem choquetExt_smul_fun_pos {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) {c : ℝ} (hc : 0 < c) (f : Bd hℬ) :
    choquetExt hℬ φ (c • f) = c * choquetExt hℬ φ f :=
  choquetExt_smul_fun_nonneg hℬ hφ hc.le f

/-- Translation of `f` by a constant `a` shifts `choquetExt hℬ φ` by `a * φ Set.univ`. -/
theorem choquetExt_add_const {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) (a : ℝ) :
    choquetExt hℬ φ (f + Bd.const hℬ a) = choquetExt hℬ φ f + a * φ Set.univ := by
  rw [choquetExt_def,
    monoChoquet_add_const hℬ (isMonotoneOn_posVarPart hℬ hφ) posVarPart_empty f a,
    monoChoquet_add_const hℬ (isMonotoneOn_negVarPart hℬ hφ) negVarPart_empty f a,
    choquetExt_def]
  have huniv := posVarPart_sub_negVarPart hℬ hφ hφ0 hℬ.univ_mem
  rw [← huniv]
  ring

/-- `choquetExt` evaluates a constant function `a` to `a * φ Set.univ`. -/
theorem choquetExt_const {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0) (a : ℝ) :
    choquetExt hℬ φ (Bd.const hℬ a) = a * φ Set.univ := by
  have heq : Bd.const hℬ a = 0 + Bd.const hℬ a := by ext x; simp
  rw [heq, choquetExt_add_const hℬ hφ hφ0 0 a, choquetExt_zero, zero_add]

/-- Negation duality identity `choquetExt hℬ φ (-f) = -choquetExt hℬ (dualSetFn φ) f`. -/
theorem choquetExt_neg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    choquetExt hℬ φ (-f) = -choquetExt hℬ (dualSetFn φ) f := by
  have hμ := isMonotoneOn_posVarPart hℬ hφ
  have hν := isMonotoneOn_negVarPart hℬ hφ
  let μ₁ : Set J → ℝ := dualSetFn (posVarPart ℬ φ)
  let ν₁ : Set J → ℝ := dualSetFn (negVarPart ℬ φ)
  have hμ₁ : IsMonotoneOn ℬ μ₁ := hμ.dualSetFn hℬ
  have hν₁ : IsMonotoneOn ℬ ν₁ := hν.dualSetFn hℬ
  have hsub : ∀ S ∈ ℬ, dualSetFn φ S = μ₁ S - ν₁ S := fun S hS ↦ by
    have hSc : Set.univ \ S ∈ ℬ := Set.compl_eq_univ_sdiff S ▸ hℬ.compl_mem hS
    simp only [dualSetFn_apply, μ₁, ν₁]
    have h1 := posVarPart_sub_negVarPart hℬ hφ hφ0 hℬ.univ_mem
    have h2 := posVarPart_sub_negVarPart hℬ hφ hφ0 hSc
    linarith
  have hdual := choquetExt_eq_monoChoquet_sub hℬ hμ₁ hν₁
    (dualSetFn_empty _) (dualSetFn_empty _) hsub f
  rw [choquetExt_def, monoChoquet_neg hℬ hμ posVarPart_empty f,
    monoChoquet_neg hℬ hν negVarPart_empty f, hdual]
  ring

/-- `choquetExt hℬ φ` is `totalVariation ℬ φ`-Lipschitz on `Bd hℬ`. -/
theorem abs_choquetExt_sub_le_totalVariation {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (f g : Bd hℬ) :
    |choquetExt hℬ φ f - choquetExt hℬ φ g| ≤ totalVariation ℬ φ * ‖f - g‖ := by
  have hμ := isMonotoneOn_posVarPart hℬ hφ
  have hν := isMonotoneOn_negVarPart hℬ hφ
  have h1 := abs_monoChoquet_sub_le hℬ hμ posVarPart_empty f g
  have h2 := abs_monoChoquet_sub_le hℬ hν negVarPart_empty f g
  have hsplit : choquetExt hℬ φ f - choquetExt hℬ φ g =
      (monoChoquet hℬ (posVarPart ℬ φ) f - monoChoquet hℬ (posVarPart ℬ φ) g) -
        (monoChoquet hℬ (negVarPart ℬ φ) f - monoChoquet hℬ (negVarPart ℬ φ) g) := by
    simp only [choquetExt_def]
    ring
  have huniv := posVarPart_univ_add_negVarPart_univ hℬ hφ
  calc |choquetExt hℬ φ f - choquetExt hℬ φ g|
      ≤ |monoChoquet hℬ (posVarPart ℬ φ) f - monoChoquet hℬ (posVarPart ℬ φ) g| +
          |monoChoquet hℬ (negVarPart ℬ φ) f - monoChoquet hℬ (negVarPart ℬ φ) g| := by
        rw [hsplit]
        exact abs_sub _ _
    _ ≤ posVarPart ℬ φ Set.univ * ‖f - g‖ + negVarPart ℬ φ Set.univ * ‖f - g‖ :=
        add_le_add h1 h2
    _ = (posVarPart ℬ φ Set.univ + negVarPart ℬ φ Set.univ) * ‖f - g‖ := by ring
    _ = totalVariation ℬ φ * ‖f - g‖ := by rw [huniv]

/-- `choquetExt hℬ φ` satisfies the `2 * totalVariation ℬ φ` Lipschitz bound on `Bd hℬ`. -/
theorem abs_choquetExt_sub_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) (f g : Bd hℬ) :
    |choquetExt hℬ φ f - choquetExt hℬ φ g| ≤ 2 * totalVariation ℬ φ * ‖f - g‖ := by
  have htv : 0 ≤ totalVariation ℬ φ := totalVariation_nonneg ℬ φ
  have hnorm : 0 ≤ ‖f - g‖ := norm_nonneg (f - g)
  calc |choquetExt hℬ φ f - choquetExt hℬ φ g|
      ≤ totalVariation ℬ φ * ‖f - g‖ := abs_choquetExt_sub_le_totalVariation hℬ hφ f g
    _ ≤ 2 * totalVariation ℬ φ * ‖f - g‖ := by nlinarith

/-- `choquetExt hℬ φ` is continuous on `Bd hℬ` whenever `φ` has bounded variation on `ℬ`. -/
theorem continuous_choquetExt {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : HasBoundedVariationOn ℬ φ) :
    Continuous (choquetExt hℬ φ) := by
  refine Metric.continuous_iff.2 fun f ε hε ↦ ?_
  let K : ℝ := totalVariation ℬ φ + 1
  have hK : 0 < K := by linarith [totalVariation_nonneg ℬ φ]
  refine ⟨ε / K, div_pos hε hK, fun g hfg ↦ ?_⟩
  rw [dist_eq_norm] at hfg
  rw [Real.dist_eq]
  calc |choquetExt hℬ φ g - choquetExt hℬ φ f|
      ≤ totalVariation ℬ φ * ‖g - f‖ := abs_choquetExt_sub_le_totalVariation hℬ hφ g f
    _ ≤ K * ‖g - f‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hfg hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

end LinearityAndContinuity

end Papers.arxiv_2504_18873
