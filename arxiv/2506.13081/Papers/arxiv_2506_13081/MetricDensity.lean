module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamolidin K. Abdurakhmanov, "The
   Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces", arXiv:2506.13081
   (v1), https://arxiv.org/abs/2506.13081v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13081.RankBounds
import Mathlib.Algebra.Field.TransferInstance

/-!
# Section 4: Metrically Dense Subsets, Uniform Column Distribution, and Linear Subspaces

This module formalizes Section 4 and Section 5 of
Jamolidin K. Abdurakhmanov, *The Combinatorial Rank of Subsets: Metric Density in Finite Hamming
Spaces*, `arXiv:2506.13081v1`:

- **Definition 4.1 (`\label{def:dense}`, Metrically Dense)**: `IsMetricallyDense A` holds when
  `rank A ≤ rank B` for every subset $B \subseteq E_q^n$ isometric to $A$.
- **Definition 4.2 (`\label{def:uniform}`, Uniform Column Distribution)**:
  `HasUniformColumnDist A` holds when $q \mid |A|$ and each symbol $b \in E_q$ appears $|A| / q$
  times in each non-constant column of $M_A$.
- **Theorem 4.3 (`\label{thm:uniform}`, Uniform Distribution Implies Dense)**: any subset $A$
  with uniform column distribution and $q \mid |A|$ satisfies
  $2 q D_A = R(A)(q - 1)|A|^2$ (`distanceSum_eq_of_hasUniformColumnDist`), the real-valued rank
  formula $R(A) = \frac{2 q D_A}{(q - 1) |A|^2}$ (`rank_eq_of_hasUniformColumnDist`), and is
  metrically dense (`isMetricallyDense_of_hasUniformColumnDist`).
- **Theorem 4.4 (`\label{thm:linear}`, Linear Subspaces are Dense)**: when $q$ is a prime power,
  every linear subspace $L \subseteq E_q^n$ with $|L| > 1$ has uniform column distribution and is
  metrically dense (`linearSubspace_hasUniformColumnDist`, `linearSubspace_isMetricallyDense`,
  `fin_field_linearSubspace_isMetricallyDense`, `linearSubspace_equiv_isMetricallyDense`,
  `isPrimePow_linearSubspace_isMetricallyDense`).
- **Remark 4.5 (Non-linear metrically dense subsets)**: constructs the explicit $6$-element
  weight-$2$ subset `nonLinearUniformSet : Finset (Fin 4 → Fin 2)` and proves that it has uniform
  column distribution (`nonLinearUniformSet_hasUniformColumnDist`), is metrically dense
  (`nonLinearUniformSet_isMetricallyDense`), and is not a linear subspace under any field
  structure on `Fin 2` (`nonLinearUniformSet_not_linear`).
- **Question 4.6 (`UniformColumnDistributionQuestion`)**: formalizes Section 4's open question
  asking whether every metrically dense subset $A \subseteq E_q^n$ with $q \mid |A|$ has uniform
  column distribution, and resolves it negatively (`not_uniformColumnDistributionQuestion`) via the
  explicit $4$-element subset `counterexampleUniformQuestionSet = {(0,0,0), (1,0,0), (0,1,0),
  (1,1,1)} ⊆ Fin 3 → Fin 2`.

## Source correspondence

* `main.tex` (`arXiv:2506.13081v1`, Section 4 `\label{sec:dense}`):
  - `\label{def:dense}`: `IsMetricallyDense`, `isMetricallyDense_def`, `isMetricallyDense_iff`.
  - `\label{def:uniform}`: `HasUniformColumnDist`, `hasUniformColumnDist_def`,
    `hasUniformColumnDist_iff`.
  - `\label{thm:uniform}`: `distanceSum_eq_of_hasUniformColumnDist`,
    `rank_eq_of_hasUniformColumnDist`, `isMetricallyDense_of_hasUniformColumnDist`.
  - `\label{thm:linear}`: `linearSubspace_hasUniformColumnDist`,
    `linearSubspace_isMetricallyDense`, `fin_field_linearSubspace_isMetricallyDense`,
    `linearSubspace_equiv_isMetricallyDense`, `isPrimePow_linearSubspace_isMetricallyDense`.
  - Remark 4.5: `nonLinearUniformSet`, `nonLinearUniformSet_def`,
    `nonLinearUniformSet_hasUniformColumnDist`, `nonLinearUniformSet_isMetricallyDense`,
    `nonLinearUniformSet_not_linear`.
  - Question 4.6: `UniformColumnDistributionQuestion`, `uniformColumnDistributionQuestion_def`,
    `uniformColumnDistributionQuestion_iff`, `counterexampleUniformQuestionSet`,
    `counterexampleUniformQuestionSet_def`, `counterexampleUniformQuestionSet_isMetricallyDense`,
    `counterexampleUniformQuestionSet_not_uniform`, `not_uniformColumnDistributionQuestion`.

## Formalization Notes

See `README.md#formalization-notes` for the unordered- vs. ordered-pair distance sum $D_A$
in Theorem 4.3.
-/

public section

namespace Papers.arxiv_2506_13081

open Finset Function

/-- A subset $A \subseteq E_q^n$ is *metrically dense* if $R(A) \le R(B)$ for every subset
$B \subseteq E_q^n$ isometric to $A$. -/
def IsMetricallyDense {n q : ℕ} (A : Finset (Fin n → Fin q)) : Prop :=
  TauCeti.IsMetricallyDense A

/-- Definitional expansion of `Papers.arxiv_2506_13081.IsMetricallyDense`. -/
theorem isMetricallyDense_def {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    IsMetricallyDense A = TauCeti.IsMetricallyDense A := (rfl)

/-- Characterization of `Papers.arxiv_2506_13081.IsMetricallyDense`. -/
@[simp, grind =]
theorem isMetricallyDense_iff {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    IsMetricallyDense A ↔ ∀ B : Finset (Fin n → Fin q), IsIsometric A B → rank A ≤ rank B := by
  rw [isMetricallyDense_def, TauCeti.isMetricallyDense_iff]
  simp only [isIsometric_def, rank_def]

/-- A subset $A \subseteq E_q^n$ has *uniform column distribution* if $q$ divides $|A|$ and, for
each non-constant column of $M_A$, each value $b \in E_q$ appears $|A| / q$ times. -/
def HasUniformColumnDist {n q : ℕ} (A : Finset (Fin n → Fin q)) : Prop :=
  TauCeti.HasUniformColDist A

/-- Definitional expansion of `Papers.arxiv_2506_13081.HasUniformColumnDist`. -/
theorem hasUniformColumnDist_def {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    HasUniformColumnDist A = TauCeti.HasUniformColDist A := (rfl)

/-- Characterization of `Papers.arxiv_2506_13081.HasUniformColumnDist`. -/
@[simp, grind =]
theorem hasUniformColumnDist_iff {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    HasUniformColumnDist A ↔
      (q ∣ A.card) ∧
        ∀ i : Fin n, TauCeti.NonConstantCol A i →
          ∀ b : Fin q, TauCeti.coordSymbolCount A i b = A.card / q := by
  rw [hasUniformColumnDist_def, TauCeti.hasUniformColDist_iff]
  simp

/-- Exact distance sum identity for subsets with uniform column distribution:
$2 q D_A = R(A)(q - 1)|A|^2$. -/
theorem distanceSum_eq_of_hasUniformColumnDist {n q : ℕ} (A : Finset (Fin n → Fin q))
    (huni : HasUniformColumnDist A) :
    2 * q * distanceSum A = rank A * ((q - 1) * A.card ^ 2) := by
  rw [hasUniformColumnDist_def] at huni
  rw [rank_def, distanceSum_def]
  simpa using TauCeti.two_mul_card_mul_pairwiseHammingDistSum_eq_of_hasUniformColDist huni

/-- Real-valued exact rank formula for subsets with uniform column distribution
($q \ge 2$, $|A| \ge 1$): $R(A) = \frac{2 q D_A}{(q - 1) |A|^2}$. -/
theorem rank_eq_of_hasUniformColumnDist {n q : ℕ} (A : Finset (Fin n → Fin q))
    (hq : 2 ≤ q) (hA : 1 ≤ A.card) (huni : HasUniformColumnDist A) :
    (rank A : ℝ) = (2 * (q : ℝ) * (distanceSum A : ℝ)) / (((q : ℝ) - 1) * (A.card : ℝ) ^ 2) := by
  have hnat := distanceSum_eq_of_hasUniformColumnDist A huni
  have hcast :
      2 * (q : ℝ) * (distanceSum A : ℝ) = (rank A : ℝ) * (((q : ℝ) - 1) * (A.card : ℝ) ^ 2) := by
    have h1 : 1 ≤ q := by omega
    have h := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub h1] at h
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  have hden : ((q : ℝ) - 1) * (A.card : ℝ) ^ 2 ≠ 0 := ne_of_gt (mul_pos hqpos (pow_pos hApos 2))
  rw [eq_div_iff hden]
  exact hcast.symm

/-- Every subset $A \subseteq E_q^n$ with uniform column distribution and $q \mid |A|$ is
metrically dense. -/
theorem isMetricallyDense_of_hasUniformColumnDist {n q : ℕ} (A : Finset (Fin n → Fin q))
    (huni : HasUniformColumnDist A) (hdvd : q ∣ A.card) : IsMetricallyDense A := by
  rw [isMetricallyDense_def]
  rw [hasUniformColumnDist_def, TauCeti.hasUniformColDist_iff] at huni
  exact TauCeti.isMetricallyDense_of_hasUniformColDist
    ((TauCeti.hasUniformColDist_iff A).mpr ⟨by simpa using hdvd, huni.2⟩)

/-- Every linear subspace $L$ of $F^n$ over a finite field $F$ with $|L| > 1$ has uniform column
distribution. -/
theorem linearSubspace_hasUniformColumnDist {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (L : Submodule F (Fin n → F))
    (hL : 1 < (L : Set (Fin n → F)).toFinite.toFinset.card) :
    TauCeti.HasUniformColDist (L : Set (Fin n → F)).toFinite.toFinset :=
  TauCeti.LinearCode.hasUniformColDist_of_one_lt_card L hL

/-- Every linear subspace $L$ of $F^n$ over a finite field $F$ with $|L| > 1$ is metrically
dense. -/
theorem linearSubspace_isMetricallyDense {n : ℕ} {F : Type*} [Field F] [Finite F]
    [DecidableEq F] (L : Submodule F (Fin n → F))
    (hL : 1 < (L : Set (Fin n → F)).toFinite.toFinset.card) :
    TauCeti.IsMetricallyDense (L : Set (Fin n → F)).toFinite.toFinset :=
  TauCeti.LinearCode.isMetricallyDense_of_one_lt_card L hL

/-- When $E_q = \mathrm{Fin}\, q$ carries a finite field structure, every linear subspace
$L \le (\mathrm{Fin}\, n \to \mathrm{Fin}\, q)$ with $|L| > 1$ is metrically dense. -/
theorem fin_field_linearSubspace_isMetricallyDense {n q : ℕ} (inst : Field (Fin q))
    (L : Submodule (Fin q) (Fin n → Fin q))
    (hL : 1 < (L : Set (Fin n → Fin q)).toFinite.toFinset.card) :
    IsMetricallyDense (L : Set (Fin n → Fin q)).toFinite.toFinset := by
  rw [isMetricallyDense_def]
  exact TauCeti.LinearCode.isMetricallyDense_of_one_lt_card L hL

/-- For any finite field $F$ of cardinality $q$ and any bijection $e : E_q \simeq F$, every
$F$-linear subspace $L \le F^n$ with $|L| > 1$ transfers to a metrically dense subset of
$E_q^n$. -/
theorem linearSubspace_equiv_isMetricallyDense {n q : ℕ} {F : Type*} [Field F] [Finite F]
    (e : Fin q ≃ F) (L : Submodule F (Fin n → F))
    (hL : 1 < (L : Set (Fin n → F)).toFinite.toFinset.card) :
    IsMetricallyDense ((L : Set (Fin n → F)).toFinite.toFinset.map
      ⟨fun x i ↦ e.symm (x i), fun x y h ↦ by
        ext i
        exact e.symm.injective (congrFun h i)⟩) := by
  classical
  rw [isMetricallyDense_def]
  have hdense := TauCeti.LinearCode.isMetricallyDense_of_one_lt_card L hL
  exact (TauCeti.isMetricallyDense_map_equiv (Equiv.refl (Fin n)) e.symm
    (L : Set (Fin n → F)).toFinite.toFinset).mpr hdense

/-- For any prime power $q$, $E_q = \mathrm{Fin}\, q$ admits a finite field structure under
which every linear subspace $L \subseteq E_q^n$ with $|L| > 1$ is metrically dense. -/
theorem isPrimePow_linearSubspace_isMetricallyDense {n q : ℕ} (hq : IsPrimePow q) :
    ∃ (_ : Field (Fin q)),
      ∀ L : Submodule (Fin q) (Fin n → Fin q),
        1 < (L : Set (Fin n → Fin q)).toFinite.toFinset.card →
          IsMetricallyDense (L : Set (Fin n → Fin q)).toFinite.toFinset := by
  obtain ⟨F, instField, instFintype, hcard⟩ := TauCeti.exists_field_card_eq_of_isPrimePow hq
  have he : Nonempty (Fin q ≃ F) := by
    rw [← Fintype.card_eq]
    simpa using hcard.symm
  obtain ⟨e⟩ := he
  let inst : Field (Fin q) := e.field
  exact ⟨inst, fun L hL ↦ fin_field_linearSubspace_isMetricallyDense inst L hL⟩

/-- Explicit $6$-element subset of all weight-$2$ vectors in $E_2^4$. -/
def nonLinearUniformSet : Finset (Fin 4 → Fin 2) :=
  {![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]}

/-- Definitional expansion of `nonLinearUniformSet`. -/
theorem nonLinearUniformSet_def :
    nonLinearUniformSet =
      {![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
        ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]} := (rfl)

/-- `nonLinearUniformSet` has cardinality $6$ and uniform column distribution. -/
theorem nonLinearUniformSet_hasUniformColumnDist :
    nonLinearUniformSet.card = 6 ∧ HasUniformColumnDist nonLinearUniformSet := by
  constructor
  · decide
  · rw [hasUniformColumnDist_def, TauCeti.hasUniformColDist_iff_filter_card]
    decide

/-- `nonLinearUniformSet` is metrically dense. -/
theorem nonLinearUniformSet_isMetricallyDense : IsMetricallyDense nonLinearUniformSet :=
  isMetricallyDense_of_hasUniformColumnDist nonLinearUniformSet
    nonLinearUniformSet_hasUniformColumnDist.2 (by decide)

/-- `nonLinearUniformSet` is not a linear subspace of $E_2^4$ under any field structure on $E_2$
(or any $2$-element field). -/
theorem nonLinearUniformSet_not_linear {F : Type*} [Field F] (e : Fin 2 ≃ F)
    (L : Submodule F (Fin 4 → F)) :
    (L : Set (Fin 4 → F)) ≠
      ((nonLinearUniformSet.map ⟨fun x i ↦ e (x i), fun x y h ↦ by
        funext i
        exact e.injective (congrFun h i)⟩ : Finset (Fin 4 → F)) : Set (Fin 4 → F)) := by
  intro hEq
  have h0 : (0 : Fin 4 → F) ∈ (L : Set (Fin 4 → F)) := L.zero_mem
  rw [hEq, Finset.mem_coe, Finset.mem_map] at h0
  obtain ⟨x, hx, hx0⟩ := h0
  have hxeq : x = fun _ ↦ e.symm 0 := by
    funext i
    have hxi : e (x i) = 0 := congrFun hx0 i
    exact (e.symm_apply_eq.mpr hxi.symm).symm
  have hmem : (fun _ : Fin 4 ↦ e.symm 0) ∈ nonLinearUniformSet := hxeq ▸ hx
  have hnot : ∀ y ∈ nonLinearUniformSet, ¬ (∀ i : Fin 4, y i = y 0) := by decide
  exact hnot _ hmem fun i ↦ rfl

/-- Universal question asking whether every metrically dense subset $A \subseteq E_q^n$ with
$q \mid |A|$ ($n, q \ge 2$) has uniform column distribution. -/
def UniformColumnDistributionQuestion : Prop :=
  ∀ (n q : ℕ) (A : Finset (Fin n → Fin q)),
    2 ≤ n → 2 ≤ q → q ∣ A.card → IsMetricallyDense A → HasUniformColumnDist A

/-- Definitional expansion of `UniformColumnDistributionQuestion`. -/
theorem uniformColumnDistributionQuestion_def :
    UniformColumnDistributionQuestion =
      (∀ (n q : ℕ) (A : Finset (Fin n → Fin q)),
        2 ≤ n → 2 ≤ q → q ∣ A.card → IsMetricallyDense A → HasUniformColumnDist A) := (rfl)

/-- Characterization of `UniformColumnDistributionQuestion`. -/
@[simp]
theorem uniformColumnDistributionQuestion_iff :
    UniformColumnDistributionQuestion ↔
      ∀ (n q : ℕ) (A : Finset (Fin n → Fin q)),
        2 ≤ n → 2 ≤ q → q ∣ A.card → IsMetricallyDense A → HasUniformColumnDist A := by rfl

/-- Explicit $4$-element subset $A = \{(0,0,0), (1,0,0), (0,1,0), (1,1,1)\} \subseteq E_2^3$. -/
def counterexampleUniformQuestionSet : Finset (Fin 3 → Fin 2) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 1]}

/-- Definitional expansion of `counterexampleUniformQuestionSet`. -/
theorem counterexampleUniformQuestionSet_def :
    counterexampleUniformQuestionSet = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 1]} := (rfl)

/-- `counterexampleUniformQuestionSet` is metrically dense: it has rank $3$ and pairwise
distance sum $D_A = 11$, so every isometric subset $B \subseteq E_2^3$ satisfies
$44 = 2 \cdot 2 \cdot 11 \le R(B) \cdot 16$, forcing $R(B) \ge 3 = R(A)$. -/
theorem counterexampleUniformQuestionSet_isMetricallyDense :
    IsMetricallyDense counterexampleUniformQuestionSet := by
  rw [isMetricallyDense_iff]
  intro B hAB
  have hcardA : counterexampleUniformQuestionSet.card = 4 := by decide
  have hrankA : rank counterexampleUniformQuestionSet = 3 := by
    rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
    decide
  have hdistA : distanceSum counterexampleUniformQuestionSet = 11 := by
    rw [distanceSum_def]
    have h2 : TauCeti.pairwiseHammingDistSum counterexampleUniformQuestionSet = 11 := by
      have hord : 2 * TauCeti.pairwiseHammingDistSum counterexampleUniformQuestionSet = 22 := by
        rw [TauCeti.two_mul_pairwiseHammingDistSum]
        decide
      omega
    exact h2
  have hcardB : B.card = 4 := hAB.card_eq.symm.trans hcardA
  have hdistB : distanceSum B = 11 := hAB.distanceSum_eq.symm.trans hdistA
  have hbound : 2 * 2 * distanceSum B ≤ rank B * ((2 - 1) * B.card ^ 2) :=
    two_mul_q_mul_distanceSum_le B
  rw [hcardB, hdistB] at hbound
  omega

/-- `counterexampleUniformQuestionSet` does not have uniform column distribution (its third
coordinate takes value `0` three times and value `1` once). -/
theorem counterexampleUniformQuestionSet_not_uniform :
    ¬ HasUniformColumnDist counterexampleUniformQuestionSet := by
  rw [hasUniformColumnDist_def, TauCeti.hasUniformColDist_iff_filter_card]
  decide

/-- Negative resolution of `UniformColumnDistributionQuestion`: there exists a metrically dense
subset of $E_2^3$ of cardinality $4$ (divisible by $q = 2$) without uniform column distribution. -/
theorem not_uniformColumnDistributionQuestion : ¬ UniformColumnDistributionQuestion := by
  intro hQ
  have huni := hQ 3 2 counterexampleUniformQuestionSet (by omega) (by omega) (by decide)
    counterexampleUniformQuestionSet_isMetricallyDense
  exact counterexampleUniformQuestionSet_not_uniform huni

/-- Negative witness: `exampleIsoB` is not metrically dense because it is isometric to
`exampleIsoA` (`rank exampleIsoA = 3 < 4 = rank exampleIsoB`). -/
theorem exampleIsoB_not_isMetricallyDense : ¬ IsMetricallyDense exampleIsoB := by
  rw [isMetricallyDense_iff]
  intro hB
  have hle := hB exampleIsoA (isIsometric_symm isIsometric_exampleIsoA_exampleIsoB)
  rw [rank_exampleIsoA, rank_exampleIsoB] at hle
  omega

/-- Non-vacuity witness: the $2$-dimensional even-weight linear subspace of $\mathbb{F}_2^4$ has
cardinality $4 > 1$, uniform column distribution, and metric density. -/
theorem nonvacuity_evenWeightSubspace_dense :
    ∃ L : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      1 < (L : Set (Fin 4 → ZMod 2)).toFinite.toFinset.card ∧
        IsMetricallyDense (L : Set (Fin 4 → ZMod 2)).toFinite.toFinset := by
  let L : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    Submodule.span (ZMod 2) {![0, 0, 1, 1], ![0, 1, 0, 1]}
  have hmem : ![0, 0, 1, 1] ∈ L := Submodule.subset_span (by simp)
  have h0 : (0 : Fin 4 → ZMod 2) ∈ L := L.zero_mem
  have hne : (![0, 0, 1, 1] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hcard : 1 < (L : Set (Fin 4 → ZMod 2)).toFinite.toFinset.card :=
    Finset.one_lt_card.mpr ⟨![0, 0, 1, 1], (Set.Finite.mem_toFinset _).mpr hmem, 0,
      (Set.Finite.mem_toFinset _).mpr h0, hne⟩
  exact ⟨L, hcard, fin_field_linearSubspace_isMetricallyDense (ZMod.instField 2) L hcard⟩

end Papers.arxiv_2506_13081

end
