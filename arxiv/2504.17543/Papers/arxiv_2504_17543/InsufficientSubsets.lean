module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon,
   Jérôme Malick, "Knapsack with compactness: a semidefinite approach", arXiv:2504.17543,
   https://arxiv.org/abs/2504.17543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Order.Minimal
public import Papers.arxiv_2504_17543.SemidefiniteRelaxation
public import Papers.arxiv_2504_17543.ValidInequalities

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Insufficient Subsets, `(MISC)` Cuts, and Facet Structure

Formalization under standard Lean axioms of insufficient subsets, maximal insufficient subsets,
minimal knapsack covers, `(MISC)` / `(MISC)_SDP` valid inequalities, cut tightening, and the
polyhedral facet characterization from Section 3.2 of Villuendas, Besançon, and Malick,
"Knapsack with compactness: a semidefinite approach" (`arXiv:2504.17543`).

## Main declarations

- **Insufficient subsets and minimal covers**: `IsInsufficientSubset`,
  `IsMaximalInsufficientSubset`, `isMaximalInsufficientSubset_iff_maximal`, `IsKnapsackCover`,
  `IsMinimalKnapsackCover`, `isMinimalKnapsackCover_iff_minimal`, `isKnapsackCover_compl_iff`, and
  `isMinimalKnapsackCover_compl_iff`.
- **`(MISC)` and `(MISC)_SDP` cuts**: `IsMISCValid`, `IsMISCSDPValid`,
  `isMISCSDPValid_iff_isMISCValid_diag`, `isMISCValid_of_isMinKnapsackFeasible`,
  `isMISCValid_of_isMKPCFeasible`, `isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible`,
  `isMISCSDPValid_vecMulVec_of_isMKPCFeasible`, lifted feasibility and validity theorems for
  `(mKPC)_SDP`, `(mKPC)^+_SDP`, `(PmKPC)`, and `(PmKPC)^+`, `isMISCValid_mono`,
  `isMISCSDPValid_mono`, and `strict_cut_tightening_witness`.
- **Polyhedral facet theory**: `minKnapsackFeasibleSet`, `fixedOnesSlice`,
  `restrictedKnapsackPolytope`, `restrictedKnapsackPolytope_eq_convexHull_inter`, `miscActiveFace`,
  `isFace_miscActiveFace`, `affineDim_restrictedKnapsackPolytope`, `affineDim_miscActiveFace`,
  `isFacet_miscActiveFace`, `two_le_card_compl_of_le_sum_sub`, `counterexample_prop3_nonmaximal`,
  `counterexample_prop3_card_compl_one`, and `isFacet_miscActiveFace_fin3_witness`.

## Source correspondence

Corresponds to Section 3.2 (`\subsection{Maximal insufficient subset cuts}`, through
Proposition 3) of
`Knapsack_with_compactness,_a_semidefinite_approach.tex`:

- Insufficient subsets and Definition 1 (`Maximal insufficient subset`): `IsInsufficientSubset`,
  `IsMaximalInsufficientSubset`, `isMaximalInsufficientSubset_iff_maximal`.
- Complement bijection $S \mapsto [\![n]\!] \setminus S$ to classical knapsack covers and minimal
  covers: `IsKnapsackCover`, `IsMinimalKnapsackCover`, `isKnapsackCover_compl_iff`,
  `isMinimalKnapsackCover_compl_iff`.
- `(MISC)` and `(MISC)_SDP` cuts, validity for `(mKP)`, `(mKPC)`,
  `(mKPC)_SDP`, `(mKPC)^+_SDP`, `(PmKPC)`, and `(PmKPC)^+`, and cut tightening: `IsMISCValid`,
  `IsMISCSDPValid`, `isMISCValid_of_isMinKnapsackFeasible`, `isMISCValid_of_isMKPCFeasible`,
  `isMISCValid_mono`, and SDP validity theorems.
- Proposition 3 (adapted from Proposition 7.1 of Conforti–Cornuéjols–Zambelli, 2014):
  `restrictedKnapsackPolytope`, `miscActiveFace`, `isFacet_miscActiveFace`, together with the
  sharp counterexamples `counterexample_prop3_nonmaximal` and
  `counterexample_prop3_card_compl_one`.

## Formalization Notes

- **Section 3.2, Proposition 3**: The stated proposition assumes only that $S$ is an insufficient
  subset for $(\mathrm{mKP})$. Two hypotheses are needed for $\sum_{i \in [\![n]\!] \setminus S}
  x_i \ge 1$ to define a facet of
  $\mathrm{conv}(\mathcal{K}) \cap \{x \in \mathbb{R}^n \mid \forall i \in S,\; x_i = 1\}$:
  1. *Maximality of $S$*: on `Fin 3` with $w = (1, 1, 1)$ and $q = 2$, $S = \emptyset$ is a
     non-maximal insufficient subset with $|S^c| = 3$; the restricted polytope has full affine
     dimension $3$ while the active face is empty (`counterexample_prop3_nonmaximal`), so the
     inequality does not define a facet.
  2. *Nontrivial complement $|S^c| \ge 2$*: on `Fin 2` with $w = (2, 2)$ and $q = 3$, $S = \{0\}$ is
     a maximal insufficient subset with $|S^c| = 1$; every feasible point satisfies $x_1 = 1$, so
     both the restricted polytope and the active face equal $\{(1, 1)\}$ of affine dimension $0$
     (`counterexample_prop3_card_compl_one`). Under the complementary max-knapsack capacity
     condition $w_j \le \sum_{i=1}^n w_i - q$, the bound $2 \le |S^c|$ holds automatically
     (`two_le_card_compl_of_le_sum_sub`).
  With nonnegative weights $w \ge 0$, `IsMaximalInsufficientSubset w q S`, and `2 ≤ Sᶜ.card`, the
  facet property holds unconditionally (`isFacet_miscActiveFace`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17543

open PaperLib

/-! ### Insufficient subsets, maximal insufficient subsets, and minimal covers -/

section InsufficientAndCovers

variable {n : ℕ}

/-- A subset `S : Finset (Fin n)` is an insufficient subset for `(w, q)` if the sum of weights in
`S` is strictly less than the threshold `q`. -/
def IsInsufficientSubset (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) : Prop :=
  ∑ i ∈ S, w i < q

/-- Definitional equality for `IsInsufficientSubset`. -/
lemma isInsufficientSubset_def (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsInsufficientSubset w q S = (∑ i ∈ S, w i < q) := rfl

/-- Characterization of `IsInsufficientSubset`. -/
@[simp, grind =]
lemma isInsufficientSubset_iff (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsInsufficientSubset w q S ↔ ∑ i ∈ S, w i < q := Iff.rfl

/-- The empty subset is insufficient if and only if `0 < q`. -/
theorem isInsufficientSubset_empty_iff (w : Fin n → ℝ) (q : ℝ) :
    IsInsufficientSubset w q ∅ ↔ 0 < q := by
  simp

/-- The full ground set `Finset.univ` is insufficient if and only if `∑ i, w i < q`. -/
theorem isInsufficientSubset_univ_iff (w : Fin n → ℝ) (q : ℝ) :
    IsInsufficientSubset w q Finset.univ ↔ ∑ i, w i < q := by
  simp

/-- Under nonnegative weights, insufficiency is downward closed under subset inclusion. -/
theorem IsInsufficientSubset.subset {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) (hS₂ : IsInsufficientSubset w q S₂) :
    IsInsufficientSubset w q S₁ := by
  rw [isInsufficientSubset_iff] at hS₂ ⊢
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i).trans_lt hS₂

/-- A subset `S : Finset (Fin n)` is a maximal insufficient subset for `(w, q)` if `S` is
insufficient and adding any single element `j ∉ S` brings the total weight to at least `q`. -/
def IsMaximalInsufficientSubset (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) : Prop :=
  IsInsufficientSubset w q S ∧ ∀ j : Fin n, j ∉ S → q ≤ w j + ∑ i ∈ S, w i

/-- Definitional equality for `IsMaximalInsufficientSubset`. -/
lemma isMaximalInsufficientSubset_def (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsMaximalInsufficientSubset w q S =
      (IsInsufficientSubset w q S ∧ ∀ j : Fin n, j ∉ S → q ≤ w j + ∑ i ∈ S, w i) := rfl

/-- Characterization of `IsMaximalInsufficientSubset`. -/
@[simp, grind =]
lemma isMaximalInsufficientSubset_iff (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsMaximalInsufficientSubset w q S ↔
      IsInsufficientSubset w q S ∧ ∀ j : Fin n, j ∉ S → q ≤ w j + ∑ i ∈ S, w i := Iff.rfl

/-- Every maximal insufficient subset is insufficient. -/
theorem IsMaximalInsufficientSubset.isInsufficientSubset {w : Fin n → ℝ} {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) :
    IsInsufficientSubset w q S :=
  hmax.1

/-- Adding any outside element to a maximal insufficient subset reaches or exceeds `q`. -/
theorem IsMaximalInsufficientSubset.le_add_of_notMem {w : Fin n → ℝ} {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) {j : Fin n} (hj : j ∉ S) :
    q ≤ w j + ∑ i ∈ S, w i :=
  hmax.2 j hj

/-- Under nonnegative weights, `IsMaximalInsufficientSubset w q S` coincides with inclusion
maximality `Maximal (IsInsufficientSubset w q) S`. -/
theorem isMaximalInsufficientSubset_iff_maximal {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (q : ℝ)
    (S : Finset (Fin n)) :
    IsMaximalInsufficientSubset w q S ↔ Maximal (IsInsufficientSubset w q) S := by
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT hST ↦ ?_⟩
    by_contra hnot
    obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnot
    have hle : w j + ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i := by
      rw [← Finset.sum_insert hjS]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hjT, hST⟩)
        fun i _ _ ↦ hw i
    have hq := hmax j hjS
    rw [isInsufficientSubset_iff] at hT
    linarith
  · intro hM
    refine ⟨hM.prop, fun j hjS ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hIns : IsInsufficientSubset w q (insert j S) := by
      rw [isInsufficientSubset_iff, Finset.sum_insert hjS]
      exact hlt
    have hsub : insert j S ⊆ S := hM.2 hIns (Finset.subset_insert j S)
    exact hjS (hsub (Finset.mem_insert_self j S))

/-- Every insufficient subset is contained in a maximal insufficient subset. -/
theorem exists_superset_isMaximalInsufficientSubset (w : Fin n → ℝ) (q : ℝ)
    {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ IsMaximalInsufficientSubset w q T := by
  classical
  let cands : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun T ↦ S ⊆ T ∧ IsInsufficientSubset w q T)
  have hne : cands.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.rfl, hS⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image cands Finset.card hne
  have hTprop := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, hTprop.1, hTprop.2, fun j hjT ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hj_ins : IsInsufficientSubset w q (insert j T) := by
    rw [isInsufficientSubset_iff, Finset.sum_insert hjT]
    exact hlt
  have hj_mem : insert j T ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hTprop.1.trans (Finset.subset_insert j T), hj_ins⟩
  have hcard_le := hTmax (insert j T) hj_mem
  rw [Finset.card_insert_of_notMem hjT] at hcard_le
  omega

/-- Whenever `0 < q`, at least one maximal insufficient subset exists. -/
theorem exists_isMaximalInsufficientSubset_of_pos (w : Fin n → ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ S : Finset (Fin n), IsMaximalInsufficientSubset w q S := by
  obtain ⟨S, _, hmax⟩ := exists_superset_isMaximalInsufficientSubset w q
    ((isInsufficientSubset_empty_iff w q).mpr hq)
  exact ⟨S, hmax⟩

/-- A subset `C : Finset (Fin n)` is a knapsack cover for capacity `B` if its weight sum strictly
exceeds `B`. -/
def IsKnapsackCover (w : Fin n → ℝ) (B : ℝ) (C : Finset (Fin n)) : Prop :=
  B < ∑ i ∈ C, w i

/-- Definitional equality for `IsKnapsackCover`. -/
lemma isKnapsackCover_def (w : Fin n → ℝ) (B : ℝ) (C : Finset (Fin n)) :
    IsKnapsackCover w B C = (B < ∑ i ∈ C, w i) := rfl

/-- Characterization of `IsKnapsackCover`. -/
@[simp, grind =]
lemma isKnapsackCover_iff (w : Fin n → ℝ) (B : ℝ) (C : Finset (Fin n)) :
    IsKnapsackCover w B C ↔ B < ∑ i ∈ C, w i := Iff.rfl

/-- Under nonnegative weights, knapsack covers are upward closed under subset inclusion. -/
theorem IsKnapsackCover.superset {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {B : ℝ}
    {C₁ C₂ : Finset (Fin n)} (hsub : C₁ ⊆ C₂) (hC₁ : IsKnapsackCover w B C₁) :
    IsKnapsackCover w B C₂ := by
  rw [isKnapsackCover_iff] at hC₁ ⊢
  exact hC₁.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i)

/-- A subset `C : Finset (Fin n)` is a minimal knapsack cover for capacity `B` if `C` is a cover
and removing any element `j ∈ C` drops the weight sum to at most `B`. -/
def IsMinimalKnapsackCover (w : Fin n → ℝ) (B : ℝ) (C : Finset (Fin n)) : Prop :=
  IsKnapsackCover w B C ∧ ∀ j ∈ C, (∑ i ∈ C, w i) - w j ≤ B

/-- Definitional equality for `IsMinimalKnapsackCover`. -/
lemma isMinimalKnapsackCover_def (w : Fin n → ℝ) (B : ℝ) (C : Finset (Fin n)) :
    IsMinimalKnapsackCover w B C =
      (IsKnapsackCover w B C ∧ ∀ j ∈ C, (∑ i ∈ C, w i) - w j ≤ B) := rfl

/-- Characterization of `IsMinimalKnapsackCover`. -/
@[simp, grind =]
lemma isMinimalKnapsackCover_iff (w : Fin n → ℝ) (B : ℝ) (C : Finset (Fin n)) :
    IsMinimalKnapsackCover w B C ↔
      IsKnapsackCover w B C ∧ ∀ j ∈ C, (∑ i ∈ C, w i) - w j ≤ B := Iff.rfl

/-- Under nonnegative weights, `IsMinimalKnapsackCover w B C` coincides with inclusion minimality
`Minimal (IsKnapsackCover w B) C`. -/
theorem isMinimalKnapsackCover_iff_minimal {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (B : ℝ)
    (C : Finset (Fin n)) :
    IsMinimalKnapsackCover w B C ↔ Minimal (IsKnapsackCover w B) C := by
  constructor
  · rintro ⟨hC, hmin⟩
    refine ⟨hC, fun C' hC' hsub ↦ ?_⟩
    by_contra hnot
    obtain ⟨j, hjC, hjC'⟩ := Finset.not_subset.mp hnot
    have hsub_erase : C' ⊆ C.erase j := Finset.subset_erase.mpr ⟨hsub, hjC'⟩
    have hle : ∑ i ∈ C', w i ≤ ∑ i ∈ C.erase j, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun i _ _ ↦ hw i
    have herase : ∑ i ∈ C.erase j, w i = (∑ i ∈ C, w i) - w j := by
      have hadd := Finset.add_sum_erase C w hjC
      linarith
    have hjB := hmin j hjC
    rw [isKnapsackCover_iff] at hC'
    linarith
  · intro hM
    refine ⟨hM.prop, fun j hjC ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have herase : ∑ i ∈ C.erase j, w i = (∑ i ∈ C, w i) - w j := by
      have hadd := Finset.add_sum_erase C w hjC
      linarith
    have hCov : IsKnapsackCover w B (C.erase j) := by
      rw [isKnapsackCover_iff, herase]
      exact hlt
    have hsub : C ⊆ C.erase j := hM.le_of_le hCov (Finset.erase_subset j C)
    exact (Finset.notMem_erase j C) (hsub hjC)

/-- Complement weight sum identity: `∑ i ∈ Sᶜ, w i = (∑ i, w i) - ∑ i ∈ S, w i`. -/
theorem sum_compl_eq_sum_sub (w : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ Sᶜ, w i = (∑ i, w i) - ∑ i ∈ S, w i := by
  have hadd : ∑ i ∈ S, w i + ∑ i ∈ Sᶜ, w i = ∑ i, w i := Finset.sum_add_sum_compl S w
  linarith

/-- Complement bijection between insufficient subsets for `(w, q)` and knapsack covers for the
complementary capacity `(∑ i, w i) - q`. -/
theorem isKnapsackCover_compl_iff (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsKnapsackCover w ((∑ i, w i) - q) Sᶜ ↔ IsInsufficientSubset w q S := by
  rw [isKnapsackCover_iff, isInsufficientSubset_iff, sum_compl_eq_sum_sub]
  constructor <;> intro h <;> linarith

/-- Dual complement bijection sending a cover `C` to the insufficient subset `Cᶜ`. -/
theorem isInsufficientSubset_compl_iff (w : Fin n → ℝ) (q : ℝ) (C : Finset (Fin n)) :
    IsInsufficientSubset w q Cᶜ ↔ IsKnapsackCover w ((∑ i, w i) - q) C := by
  simpa only [compl_compl] using (isKnapsackCover_compl_iff w q Cᶜ).symm

/-- Complement bijection between maximal insufficient subsets for `(w, q)` and minimal knapsack
covers for the complementary capacity `(∑ i, w i) - q`. -/
theorem isMinimalKnapsackCover_compl_iff (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsMinimalKnapsackCover w ((∑ i, w i) - q) Sᶜ ↔ IsMaximalInsufficientSubset w q S := by
  rw [isMinimalKnapsackCover_iff, isMaximalInsufficientSubset_iff, isKnapsackCover_compl_iff]
  refine and_congr_right fun _ ↦ ?_
  have hin : ∀ j : Fin n,
      (j ∈ Sᶜ → (∑ i ∈ Sᶜ, w i) - w j ≤ (∑ i, w i) - q) ↔
        (j ∉ S → q ≤ w j + ∑ i ∈ S, w i) := fun j ↦ by
    rw [Finset.mem_compl, sum_compl_eq_sum_sub]
    refine forall_congr' fun _ ↦ ?_
    constructor <;> intro h <;> linarith
  exact forall_congr' hin

/-- Dual complement bijection sending a minimal cover `C` to the maximal insufficient subset `Cᶜ`.
-/
theorem isMaximalInsufficientSubset_compl_iff (w : Fin n → ℝ) (q : ℝ) (C : Finset (Fin n)) :
    IsMaximalInsufficientSubset w q Cᶜ ↔ IsMinimalKnapsackCover w ((∑ i, w i) - q) C := by
  simpa only [compl_compl] using (isMinimalKnapsackCover_compl_iff w q Cᶜ).symm

end InsufficientAndCovers

/-! ### `(MISC)` and `(MISC)_SDP` valid inequalities and cut tightening -/

section MISCCuts

variable {n : ℕ}

/-- Maximal insufficient subset cut `(MISC)` associated to `S`: `1 ≤ ∑ i ∈ Sᶜ, x i`. -/
def IsMISCValid (S : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  (1 : ℝ) ≤ ∑ i ∈ Sᶜ, x i

/-- Definitional equality for `IsMISCValid`. -/
lemma isMISCValid_def (S : Finset (Fin n)) (x : Fin n → ℝ) :
    IsMISCValid S x = ((1 : ℝ) ≤ ∑ i ∈ Sᶜ, x i) := rfl

/-- Characterization of `IsMISCValid`. -/
@[simp, grind =]
lemma isMISCValid_iff (S : Finset (Fin n)) (x : Fin n → ℝ) :
    IsMISCValid S x ↔ (1 : ℝ) ≤ ∑ i ∈ Sᶜ, x i := Iff.rfl

/-- Semidefinite maximal insufficient subset cut `(MISC)_SDP` associated to `S`:
`1 ≤ ∑ i ∈ Sᶜ, X i i`. -/
def IsMISCSDPValid (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (1 : ℝ) ≤ ∑ i ∈ Sᶜ, X i i

/-- Definitional equality for `IsMISCSDPValid`. -/
lemma isMISCSDPValid_def (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMISCSDPValid S X = ((1 : ℝ) ≤ ∑ i ∈ Sᶜ, X i i) := rfl

/-- Characterization of `IsMISCSDPValid`. -/
@[simp, grind =]
lemma isMISCSDPValid_iff (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMISCSDPValid S X ↔ (1 : ℝ) ≤ ∑ i ∈ Sᶜ, X i i := Iff.rfl

/-- `(MISC)_SDP` on `X` is equivalent to `(MISC)` on the diagonal vector `Matrix.diag X`. -/
theorem isMISCSDPValid_iff_isMISCValid_diag (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMISCSDPValid S X ↔ IsMISCValid S (Matrix.diag X) := by
  simp [isMISCSDPValid_iff, isMISCValid_iff, Matrix.diag_apply]

/-- For a binary vector `x`, `(MISC)_SDP` on `Matrix.vecMulVec x x` is equivalent to `(MISC)`
on `x`. -/
theorem isMISCSDPValid_vecMulVec_iff (S : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    IsMISCSDPValid S (Matrix.vecMulVec x x) ↔ IsMISCValid S x := by
  rw [isMISCSDPValid_iff_isMISCValid_diag, diag_vecMulVec_of_isBinaryVec hx]

/-- Under complementary indexing `C = Sᶜ`, `(MISC)` is `1 ≤ ∑ i ∈ C, x i`. -/
theorem isMISCValid_compl_iff (C : Finset (Fin n)) (x : Fin n → ℝ) :
    IsMISCValid Cᶜ x ↔ (1 : ℝ) ≤ ∑ i ∈ C, x i := by
  simp [isMISCValid_iff]

/-- Under complementation `z = complementVec x`, `(MISC)` for `S` corresponds to the classical
knapsack cover inequality `∑ i ∈ Sᶜ, z i ≤ Sᶜ.card - 1`. -/
theorem isMISCValid_iff_sum_compl_complementVec_le (S : Finset (Fin n)) (x : Fin n → ℝ) :
    IsMISCValid S x ↔ ∑ i ∈ Sᶜ, complementVec x i ≤ (Sᶜ.card : ℝ) - 1 := by
  have hsum : ∑ i ∈ Sᶜ, complementVec x i = (Sᶜ.card : ℝ) - ∑ i ∈ Sᶜ, x i := by
    simp only [complementVec_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [isMISCValid_iff, hsum]
  constructor <;> intro h <;> linarith

/-- Under nonnegative weights, the `(MISC)` inequality associated to any insufficient subset `S`
is valid for every feasible binary solution of `(mKP)`. -/
theorem isMISCValid_of_isMinKnapsackFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : IsMinKnapsackFeasible w q x) : IsMISCValid S x := by
  rw [isMinKnapsackFeasible_iff] at hx
  rcases hx with ⟨hxbin, hknap⟩
  rw [isInsufficientSubset_iff] at hS
  rw [isMISCValid_iff]
  by_contra hlt
  push Not at hlt
  have hzero : ∀ i ∈ Sᶜ, x i = 0 := by
    intro i hi
    rcases (UnitCommitment.isBinaryVec_iff x).mp hxbin i with h0 | h1
    · exact h0
    · have hle : x i ≤ ∑ j ∈ Sᶜ, x j :=
        Finset.single_le_sum (fun j _ ↦ hxbin.nonneg j) hi
      linarith
  have hcompl_zero : ∑ i ∈ Sᶜ, w i * x i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]
  have hS_le : ∑ i ∈ S, w i * x i ≤ ∑ i ∈ S, w i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (hxbin.le_one i)
  have hdot : w ⬝ᵥ x = ∑ i ∈ S, w i * x i + ∑ i ∈ Sᶜ, w i * x i := by
    simpa [dotProduct] using (Finset.sum_add_sum_compl S fun i ↦ w i * x i).symm
  linarith

/-- Under nonnegative weights, the `(MISC)` inequality associated to a maximal insufficient subset
is valid for every feasible binary solution of `(mKP)`. -/
theorem isMISCValid_of_isMaximalInsufficientSubset {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : IsMinKnapsackFeasible w q x) : IsMISCValid S x :=
  isMISCValid_of_isMinKnapsackFeasible hw hmax.1 hx

/-- Every `(mKPC)` feasible vector is feasible for `(mKP)`. -/
theorem IsMKPCFeasible.isMinKnapsackFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} {x : Fin n → ℝ}
    (hx : IsMKPCFeasible w q Δ x) : IsMinKnapsackFeasible w q x := by
  rw [isMKPCFeasible_iff] at hx
  rw [isMinKnapsackFeasible_iff]
  exact ⟨hx.1, hx.2.1⟩

/-- Under nonnegative weights, `(MISC)` is valid for every `(mKPC)` feasible binary solution. -/
theorem isMISCValid_of_isMKPCFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ}
    {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : IsMKPCFeasible w q Δ x) : IsMISCValid S x :=
  isMISCValid_of_isMinKnapsackFeasible hw hS hx.isMinKnapsackFeasible

/-- Under nonnegative weights, `(MISC)_SDP` holds for the outer product `Matrix.vecMulVec x x` of
every `(mKP)` feasible binary solution. -/
theorem isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : IsMinKnapsackFeasible w q x) : IsMISCSDPValid S (Matrix.vecMulVec x x) := by
  rw [isMISCSDPValid_vecMulVec_iff S hx.1]
  exact isMISCValid_of_isMinKnapsackFeasible hw hS hx

/-- Under nonnegative weights, `(MISC)_SDP` holds for the outer product `Matrix.vecMulVec x x` of
every `(mKPC)` feasible binary solution. -/
theorem isMISCSDPValid_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : IsMKPCFeasible w q Δ x) : IsMISCSDPValid S (Matrix.vecMulVec x x) :=
  isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible hw hS hx.isMinKnapsackFeasible

/-- Every `(mKPC)` feasible binary solution lifts via `Matrix.vecMulVec x x` to a feasible point
of `(mKPC)_SDP` satisfying `(MISC)_SDP`. -/
theorem isNaiveSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsNaiveSDPFeasible w q Δ (Matrix.vecMulVec x x) ∧
      IsMISCSDPValid S (Matrix.vecMulVec x x) :=
  ⟨isNaiveSDPFeasible_vecMulVec_of_isMKPCFeasible hx,
    isMISCSDPValid_vecMulVec_of_isMKPCFeasible hw hS hx⟩

/-- Every `(mKPC)` feasible binary solution lifts via `Matrix.vecMulVec x x` to a feasible point
of `(mKPC)^+_SDP` satisfying `(MISC)_SDP`. -/
theorem isStrengthenedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsStrengthenedSDPFeasible w q Δ (Matrix.vecMulVec x x) ∧
      IsMISCSDPValid S (Matrix.vecMulVec x x) :=
  ⟨isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx,
    isMISCSDPValid_vecMulVec_of_isMKPCFeasible hw hS hx⟩

/-- Every `(mKP)` feasible binary solution lifts via `Matrix.vecMulVec x x` to a feasible point of
`(PmKPC)` satisfying `(MISC)_SDP`. -/
theorem isPenalizedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset (Fin n)}
    (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ} (hx : IsMinKnapsackFeasible w q x) :
    IsPenalizedSDPFeasible w q (Matrix.vecMulVec x x) ∧
      IsMISCSDPValid S (Matrix.vecMulVec x x) := by
  rw [isPenalizedSDPFeasible_iff, diag_vecMulVec_of_isBinaryVec hx.1]
  exact ⟨⟨hx.2, posSemidef_sdpLiftMatrix_vecMulVec_of_isBinaryVec hx.1⟩,
    isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible hw hS hx⟩

/-- Every `(mKPC)` feasible binary solution lifts via `Matrix.vecMulVec x x` to a feasible point
of `(PmKPC)` satisfying `(MISC)_SDP`. -/
theorem isPenalizedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsPenalizedSDPFeasible w q (Matrix.vecMulVec x x) ∧
      IsMISCSDPValid S (Matrix.vecMulVec x x) :=
  isPenalizedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible hw hS
    hx.isMinKnapsackFeasible

/-- Every `(mKP)` feasible binary solution lifts via `Matrix.vecMulVec x x` to a feasible point of
`(PmKPC)^+` satisfying `(MISC)_SDP`. -/
theorem isStrengthenedPenalizedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset (Fin n)}
    (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ} (hx : IsMinKnapsackFeasible w q x) :
    IsStrengthenedPenalizedSDPFeasible w q (Matrix.vecMulVec x x) ∧
      IsMISCSDPValid S (Matrix.vecMulVec x x) :=
  ⟨isStrengthenedPenalizedSDPFeasible_vecMulVec_of_isMinKnapsackFeasible hx,
    isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible hw hS hx⟩

/-- Every `(mKPC)` feasible binary solution lifts via `Matrix.vecMulVec x x` to a feasible point
of `(PmKPC)^+` satisfying `(MISC)_SDP`. -/
theorem isStrengthenedPenalizedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMKPCFeasible
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)}
    (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsStrengthenedPenalizedSDPFeasible w q (Matrix.vecMulVec x x) ∧
      IsMISCSDPValid S (Matrix.vecMulVec x x) :=
  isStrengthenedPenalizedSDPFeasible_and_isMISCSDPValid_vecMulVec_of_isMinKnapsackFeasible hw hS
    hx.isMinKnapsackFeasible

/-- Any feasible matrix of the rank-`≤ 1` binary SDP reformulation satisfies `(MISC)_SDP`. -/
theorem isMISCSDPValid_of_isRankLeOneBinarySDPFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsRankLeOneBinarySDPFeasible w q Δ X) :
    IsMISCSDPValid S X := by
  obtain ⟨hmkpc, _⟩ := isMKPCFeasible_diag_of_isRankLeOneBinarySDPFeasible hX
  rw [isMISCSDPValid_iff_isMISCValid_diag]
  exact isMISCValid_of_isMKPCFeasible hw hS hmkpc

/-- Any feasible matrix of the repaired conic rank-1 SDP reformulation satisfies `(MISC)_SDP`. -/
theorem isMISCSDPValid_of_isConicRankOneSDPFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsConicRankOneSDPFeasible w q Δ X) :
    IsMISCSDPValid S X := by
  obtain ⟨hmkpc, _⟩ := isMKPCFeasible_diag_of_isConicRankOneSDPFeasible hX
  rw [isMISCSDPValid_iff_isMISCValid_diag]
  exact isMISCValid_of_isMKPCFeasible hw hS hmkpc

/-- Any `(mKPC)_SDP` feasible matrix with binary diagonal satisfies `(MISC)_SDP`. -/
theorem isMISCSDPValid_of_isNaiveSDPFeasible_of_isBinaryVec_diag {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X)
    (hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X)) : IsMISCSDPValid S X := by
  rw [isNaiveSDPFeasible_iff] at hX
  rw [isMISCSDPValid_iff_isMISCValid_diag]
  exact isMISCValid_of_isMinKnapsackFeasible hw hS ⟨hdiag, hX.1⟩

/-- Any `(mKPC)^+_SDP` feasible matrix with binary diagonal satisfies `(MISC)_SDP`. -/
theorem isMISCSDPValid_of_isStrengthenedSDPFeasible_of_isBinaryVec_diag {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {Δ : ℕ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsStrengthenedSDPFeasible w q Δ X)
    (hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X)) : IsMISCSDPValid S X := by
  rw [isStrengthenedSDPFeasible_iff] at hX
  rw [isMISCSDPValid_iff_isMISCValid_diag]
  exact isMISCValid_of_isMinKnapsackFeasible hw hS ⟨hdiag, hX.1⟩

/-- Any `(PmKPC)` feasible matrix with binary diagonal satisfies `(MISC)_SDP`. -/
theorem isMISCSDPValid_of_isPenalizedSDPFeasible_of_isBinaryVec_diag {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsPenalizedSDPFeasible w q X)
    (hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X)) : IsMISCSDPValid S X := by
  rw [isPenalizedSDPFeasible_iff] at hX
  rw [isMISCSDPValid_iff_isMISCValid_diag]
  exact isMISCValid_of_isMinKnapsackFeasible hw hS ⟨hdiag, hX.1⟩

/-- Any `(PmKPC)^+` feasible matrix with binary diagonal satisfies `(MISC)_SDP`. -/
theorem isMISCSDPValid_of_isStrengthenedPenalizedSDPFeasible_of_isBinaryVec_diag {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsStrengthenedPenalizedSDPFeasible w q X)
    (hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X)) : IsMISCSDPValid S X := by
  rw [isStrengthenedPenalizedSDPFeasible_iff] at hX
  rw [isMISCSDPValid_iff_isMISCValid_diag]
  exact isMISCValid_of_isMinKnapsackFeasible hw hS ⟨hdiag, hX.1⟩

/-- Cut tightening for `(MISC)`: enlarging `S₁ ⊆ S₂` produces a stronger or equal inequality on
entrywise nonnegative vectors `x`. -/
theorem isMISCValid_mono {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hvalid : IsMISCValid S₂ x) : IsMISCValid S₁ x := by
  rw [isMISCValid_iff] at hvalid ⊢
  have hc : S₂ᶜ ⊆ S₁ᶜ := Finset.compl_subset_compl.mpr hsub
  exact hvalid.trans (Finset.sum_le_sum_of_subset_of_nonneg hc fun i _ _ ↦ hx i)

/-- Cut tightening for `(MISC)_SDP`: enlarging `S₁ ⊆ S₂` produces a stronger or equal inequality on
matrices with nonnegative diagonal entries. -/
theorem isMISCSDPValid_mono {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : ∀ i, 0 ≤ X i i) (hvalid : IsMISCSDPValid S₂ X) :
    IsMISCSDPValid S₁ X := by
  rw [isMISCSDPValid_iff_isMISCValid_diag] at hvalid ⊢
  exact isMISCValid_mono hsub hX hvalid

/-- Cut tightening for `(MISC)_SDP` on positive semidefinite matrices. -/
theorem isMISCSDPValid_mono_of_posSemidef {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (hvalid : IsMISCSDPValid S₂ X) :
    IsMISCSDPValid S₁ X :=
  isMISCSDPValid_mono hsub (fun _ ↦ hX.diag_nonneg) hvalid

/-- Every insufficient subset `S₁` admits a maximal insufficient superset `S₂ ⊇ S₁` whose `(MISC)`
cut dominates that of `S₁` on all nonnegative vectors. -/
theorem exists_isMaximalInsufficientSubset_tighter (w : Fin n → ℝ) (q : ℝ) {S₁ : Finset (Fin n)}
    (hS₁ : IsInsufficientSubset w q S₁) :
    ∃ S₂ : Finset (Fin n), S₁ ⊆ S₂ ∧ IsMaximalInsufficientSubset w q S₂ ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → IsMISCValid S₂ x → IsMISCValid S₁ x := by
  obtain ⟨S₂, hsub, hmax⟩ := exists_superset_isMaximalInsufficientSubset w q hS₁
  exact ⟨S₂, hsub, hmax, fun _ hx hvalid ↦ isMISCValid_mono hsub hx hvalid⟩

/-- Strict cut-tightening witness: on `Fin 2` with `w = ![2, 2]` and `q = 3`, the fractional LP
point `x = ![3 / 4, 3 / 4]` satisfies `IsMISCValid ∅ x`, while extending `∅` to the maximal
insufficient subset `{0}` cuts off `x` (`¬ IsMISCValid {0} x`). -/
theorem strict_cut_tightening_witness :
    let w : Fin 2 → ℝ := ![2, 2]
    let x : Fin 2 → ℝ := ![3 / 4, 3 / 4]
    let S₁ : Finset (Fin 2) := ∅
    let S₂ : Finset (Fin 2) := {0}
    UnitCommitment.IsUnitBoxVec x ∧ 3 ≤ w ⬝ᵥ x ∧ S₁ ⊂ S₂ ∧
      IsInsufficientSubset w 3 S₁ ∧ IsMaximalInsufficientSubset w 3 S₂ ∧
      IsMISCValid S₁ x ∧ ¬ IsMISCValid S₂ x := by
  let w : Fin 2 → ℝ := ![2, 2]
  let x : Fin 2 → ℝ := ![3 / 4, 3 / 4]
  let S₁ : Finset (Fin 2) := ∅
  let S₂ : Finset (Fin 2) := {0}
  have hbox : UnitCommitment.IsUnitBoxVec x := fun i ↦ by
    fin_cases i <;> simp [x] <;> norm_num
  have hknap : 3 ≤ w ⬝ᵥ x := by
    simp [w, x, dotProduct, Fin.sum_univ_two]
    norm_num
  have hssub : S₁ ⊂ S₂ := by decide
  have hS₁ : IsInsufficientSubset w 3 S₁ := by
    rw [isInsufficientSubset_iff]
    norm_num [S₁]
  have hS₂ : IsMaximalInsufficientSubset w 3 S₂ := by
    rw [isMaximalInsufficientSubset_iff, isInsufficientSubset_iff]
    refine ⟨by simp [S₂, w]; norm_num, fun j hj ↦ ?_⟩
    fin_cases j
    · exact False.elim (hj (Finset.mem_singleton_self 0))
    · simp [S₂, w]; norm_num
  have hvalid₁ : IsMISCValid S₁ x := by
    rw [isMISCValid_iff, show S₁ᶜ = {0, 1} from by decide,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [x]
  have hnot₂ : ¬ IsMISCValid S₂ x := by
    rw [isMISCValid_iff, show S₂ᶜ = {1} from by decide]
    norm_num [x]
  exact ⟨hbox, hknap, hssub, hS₁, hS₂, hvalid₁, hnot₂⟩

end MISCCuts

/-! ### Polyhedral geometry of `(mKP)` and facet-defining property -/

section PolyhedralFacet

variable {n : ℕ}

/-- Feasible binary set $\mathcal{K}$ of the classical min-knapsack problem `(mKP)`. -/
def minKnapsackFeasibleSet (w : Fin n → ℝ) (q : ℝ) : Set (Fin n → ℝ) :=
  {x | IsMinKnapsackFeasible w q x}

/-- Definitional equality for `minKnapsackFeasibleSet`. -/
lemma minKnapsackFeasibleSet_def (w : Fin n → ℝ) (q : ℝ) :
    minKnapsackFeasibleSet w q = {x | IsMinKnapsackFeasible w q x} := rfl

/-- Membership characterization for `minKnapsackFeasibleSet`. -/
@[simp, grind =]
lemma mem_minKnapsackFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    x ∈ minKnapsackFeasibleSet w q ↔ IsMinKnapsackFeasible w q x := Iff.rfl

/-- The `(mKP)` feasible binary set `minKnapsackFeasibleSet w q` is finite. -/
theorem finite_minKnapsackFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    (minKnapsackFeasibleSet w q).Finite :=
  UnitCommitment.finite_isBinaryVec.subset fun _ hx ↦ hx.1

/-- Affine subspace slice `{x : Fin n → ℝ | ∀ i ∈ S, x i = 1}` fixing all coordinates in `S` to
`1`. -/
def fixedOnesSlice (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i ∈ S, x i = 1}

/-- Definitional equality for `fixedOnesSlice`. -/
lemma fixedOnesSlice_def (S : Finset (Fin n)) :
    fixedOnesSlice S = {x | ∀ i ∈ S, x i = 1} := rfl

/-- Membership characterization for `fixedOnesSlice`. -/
@[simp, grind =]
lemma mem_fixedOnesSlice_iff (S : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ fixedOnesSlice S ↔ ∀ i ∈ S, x i = 1 := Iff.rfl

/-- `fixedOnesSlice S` is convex. -/
theorem convex_fixedOnesSlice (S : Finset (Fin n)) : Convex ℝ (fixedOnesSlice S) := by
  intro x hx y hy a b _ _ hab i hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i hi, hy i hi]
  linarith

/-- `fixedOnesSlice S` is closed in `Fin n → ℝ`. -/
theorem isClosed_fixedOnesSlice (S : Finset (Fin n)) : IsClosed (fixedOnesSlice S) := by
  have hEq : fixedOnesSlice S = ⋂ i ∈ S, {x : Fin n → ℝ | x i = 1} := by
    ext x
    simp [fixedOnesSlice]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const

/-- Restricted min-knapsack polytope
$\mathrm{conv}(\mathcal{K}) \cap \{x \in \mathbb{R}^n \mid \forall i \in S,\; x_i = 1\}$. -/
def restrictedKnapsackPolytope (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (minKnapsackFeasibleSet w q) ∩ fixedOnesSlice S

/-- Definitional equality for `restrictedKnapsackPolytope`. -/
lemma restrictedKnapsackPolytope_def (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    restrictedKnapsackPolytope w q S =
      convexHull ℝ (minKnapsackFeasibleSet w q) ∩ fixedOnesSlice S := rfl

/-- Membership characterization for `restrictedKnapsackPolytope`. -/
@[simp, grind =]
lemma mem_restrictedKnapsackPolytope_iff (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ restrictedKnapsackPolytope w q S ↔
      x ∈ convexHull ℝ (minKnapsackFeasibleSet w q) ∧ x ∈ fixedOnesSlice S := Iff.rfl

/-- `restrictedKnapsackPolytope w q S` is convex. -/
theorem convex_restrictedKnapsackPolytope (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    Convex ℝ (restrictedKnapsackPolytope w q S) :=
  (convex_convexHull ℝ (minKnapsackFeasibleSet w q)).inter (convex_fixedOnesSlice S)

/-- Because `fixedOnesSlice S` is cut out by the maximal face inequality `∑ i ∈ S, x i = |S|` on
`[0, 1]^n`, `convexHull ℝ (minKnapsackFeasibleSet w q) ∩ fixedOnesSlice S` equals the convex hull
of the binary points in the slice `minKnapsackFeasibleSet w q ∩ fixedOnesSlice S`. -/
theorem restrictedKnapsackPolytope_eq_convexHull_inter (w : Fin n → ℝ) (q : ℝ)
    (S : Finset (Fin n)) :
    restrictedKnapsackPolytope w q S =
      convexHull ℝ (minKnapsackFeasibleSet w q ∩ fixedOnesSlice S) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases hx with ⟨hxconv, hxslice⟩
    have hfin := finite_minKnapsackFeasibleSet w q
    rw [← hfin.coe_toFinset] at hxconv
    obtain ⟨c, hc_nn, hc_sum, rfl⟩ := Finset.mem_convexHull'.mp hxconv
    let K' := hfin.toFinset.filter (fun y ↦ c y ≠ 0)
    have hsum_K' : ∑ y ∈ K', c y = 1 := by
      have hsub : K' ⊆ hfin.toFinset := Finset.filter_subset _ _
      rw [Finset.sum_subset hsub (fun y hy_fin hyK' ↦ by
        by_contra hne
        exact hyK' (Finset.mem_filter.mpr ⟨hy_fin, hne⟩)), hc_sum]
    have hvec_K' : ∑ y ∈ K', c y • y = ∑ y ∈ hfin.toFinset, c y • y :=
      Finset.sum_subset (Finset.filter_subset _ _) fun y hy_fin hyK' ↦ by
        have hcy : c y = 0 := by
          by_contra hne
          exact hyK' (Finset.mem_filter.mpr ⟨hy_fin, hne⟩)
        rw [hcy, zero_smul]
    have hS_sum : ∑ y ∈ hfin.toFinset, c y * ((S.card : ℝ) - ∑ i ∈ S, y i) = 0 := by
      have hx_S : ∑ i ∈ S, (∑ y ∈ hfin.toFinset, c y • y) i = (S.card : ℝ) := by
        calc
          ∑ i ∈ S, (∑ y ∈ hfin.toFinset, c y • y) i = ∑ _i ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ hxslice i hi
          _ = (S.card : ℝ) := by simp
      have hswap : ∑ y ∈ hfin.toFinset, c y * (∑ i ∈ S, y i) = (S.card : ℝ) := by
        calc
          ∑ y ∈ hfin.toFinset, c y * (∑ i ∈ S, y i)
              = ∑ y ∈ hfin.toFinset, ∑ i ∈ S, (c y • y) i := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                simp [Finset.mul_sum]
          _ = ∑ i ∈ S, ∑ y ∈ hfin.toFinset, (c y • y) i := Finset.sum_comm
          _ = ∑ i ∈ S, (∑ y ∈ hfin.toFinset, c y • y) i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp
          _ = (S.card : ℝ) := hx_S
      calc
        ∑ y ∈ hfin.toFinset, c y * ((S.card : ℝ) - ∑ i ∈ S, y i)
            = (∑ y ∈ hfin.toFinset, c y) * (S.card : ℝ) -
                ∑ y ∈ hfin.toFinset, c y * (∑ i ∈ S, y i) := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (S.card : ℝ) - (S.card : ℝ) := by rw [hc_sum, hswap, one_mul]
        _ = 0 := sub_self _
    have hterm_nn : ∀ y ∈ hfin.toFinset, 0 ≤ c y * ((S.card : ℝ) - ∑ i ∈ S, y i) := by
      intro y hy
      have hyK : y ∈ minKnapsackFeasibleSet w q := hfin.mem_toFinset.mp hy
      have hy_le : ∑ i ∈ S, y i ≤ (S.card : ℝ) := by
        calc
          ∑ i ∈ S, y i ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hyK.1.le_one i
          _ = (S.card : ℝ) := by simp
      exact mul_nonneg (hc_nn y hy) (sub_nonneg.mpr hy_le)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hS_sum
    rw [← hvec_K']
    refine (convex_convexHull ℝ (minKnapsackFeasibleSet w q ∩ fixedOnesSlice S)).sum_mem
      (fun y hy ↦ hc_nn y (Finset.mem_filter.mp hy).1) hsum_K' fun y hy ↦ ?_
    have hyfin : y ∈ hfin.toFinset := (Finset.mem_filter.mp hy).1
    have hyne : c y ≠ 0 := (Finset.mem_filter.mp hy).2
    have hyK : y ∈ minKnapsackFeasibleSet w q := hfin.mem_toFinset.mp hyfin
    have hprod0 := hterm_zero y hyfin
    have hsum_eq : ∑ i ∈ S, (1 - y i) = 0 := by
      have hsub0 : (S.card : ℝ) - ∑ i ∈ S, y i = 0 := (mul_eq_zero.mp hprod0).resolve_left hyne
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hy_slice : y ∈ fixedOnesSlice S := by
      intro i hi
      have h1sub : 1 - y i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hyK.1.le_one j)).mp
          hsum_eq i hi
      linarith
    exact subset_convexHull ℝ (minKnapsackFeasibleSet w q ∩ fixedOnesSlice S) ⟨hyK, hy_slice⟩
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_min (fun _ hx ↦ hx.2) (convex_fixedOnesSlice S))

/-- `restrictedKnapsackPolytope w q S` is a convex polytope. -/
theorem isPolytope_restrictedKnapsackPolytope (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    Convex.IsPolytope (restrictedKnapsackPolytope w q S) := by
  classical
  have hfin : (minKnapsackFeasibleSet w q ∩ fixedOnesSlice S).Finite :=
    (finite_minKnapsackFeasibleSet w q).subset Set.inter_subset_left
  refine ⟨hfin.toFinset, ?_⟩
  rw [restrictedKnapsackPolytope_eq_convexHull_inter, hfin.coe_toFinset]

/-- `restrictedKnapsackPolytope w q S` is compact in `Fin n → ℝ`. -/
theorem isCompact_restrictedKnapsackPolytope (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    IsCompact (restrictedKnapsackPolytope w q S) :=
  (isPolytope_restrictedKnapsackPolytope w q S).isCompact

/-- Active face of the `(MISC)` inequality on the restricted knapsack polytope:
`(restrictedKnapsackPolytope w q S) ∩ {x | ∑ i ∈ Sᶜ, x i = 1}`. -/
def miscActiveFace (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  restrictedKnapsackPolytope w q S ∩ {x | ∑ i ∈ Sᶜ, x i = 1}

/-- Definitional equality for `miscActiveFace`. -/
lemma miscActiveFace_def (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    miscActiveFace w q S = restrictedKnapsackPolytope w q S ∩ {x | ∑ i ∈ Sᶜ, x i = 1} := rfl

/-- Membership characterization for `miscActiveFace`. -/
@[simp, grind =]
lemma mem_miscActiveFace_iff (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ miscActiveFace w q S ↔
      x ∈ restrictedKnapsackPolytope w q S ∧ ∑ i ∈ Sᶜ, x i = 1 := Iff.rfl

/-- `miscActiveFace w q S` is convex. -/
theorem convex_miscActiveFace (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    Convex ℝ (miscActiveFace w q S) := by
  refine (convex_restrictedKnapsackPolytope w q S).inter ?_
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hx hy ⊢
  rw [hx, hy]
  linarith

/-- Under nonnegative weights, every point in `convexHull ℝ (minKnapsackFeasibleSet w q)`
satisfies the `(MISC)` inequality for every insufficient subset `S`. -/
theorem isMISCValid_of_mem_convexHull_minKnapsackFeasibleSet {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (minKnapsackFeasibleSet w q)) : IsMISCValid S x := by
  have hconv : Convex ℝ {y : Fin n → ℝ | IsMISCValid S y} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, isMISCValid_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hu hv ⊢
    nlinarith
  exact convexHull_min (fun y hy ↦ isMISCValid_of_isMinKnapsackFeasible hw hS hy) hconv hx

/-- Under nonnegative weights, every point in `restrictedKnapsackPolytope w q S` satisfies the
`(MISC)` inequality for every insufficient subset `S`. -/
theorem isMISCValid_of_mem_restrictedKnapsackPolytope {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S) {x : Fin n → ℝ}
    (hx : x ∈ restrictedKnapsackPolytope w q S) : IsMISCValid S x :=
  isMISCValid_of_mem_convexHull_minKnapsackFeasibleSet hw hS hx.1

private def negComplSumCLM (S : Finset (Fin n)) : StrongDual ℝ (Fin n → ℝ) where
  toFun x := - ∑ i ∈ Sᶜ, x i
  map_add' x y := by simp [Finset.sum_add_distrib]; ring
  map_smul' c x := by simp [Finset.mul_sum]
  cont := (continuous_finsetSum Sᶜ fun i _ ↦ continuous_apply i).neg

@[simp]
private lemma negComplSumCLM_apply (S : Finset (Fin n)) (x : Fin n → ℝ) :
    negComplSumCLM S x = - ∑ i ∈ Sᶜ, x i := rfl

/-- Under nonnegative weights, for every insufficient subset `S`, `miscActiveFace w q S` is an
exposed face (`Convex.IsFace`) of `restrictedKnapsackPolytope w q S`. -/
theorem isFace_miscActiveFace {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset (Fin n)}
    (hS : IsInsufficientSubset w q S) :
    Convex.IsFace (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) := by
  rw [Convex.isFace_iff]
  rintro ⟨x₀, hx₀P, hx₀sum⟩
  change ∑ i ∈ Sᶜ, x₀ i = 1 at hx₀sum
  refine ⟨negComplSumCLM S, ?_⟩
  ext x
  simp only [mem_miscActiveFace_iff, Set.mem_ofPred_eq, negComplSumCLM_apply]
  refine and_congr_right fun hxP ↦ ⟨fun hsum y hyP ↦ ?_, fun hmax ↦ ?_⟩
  · have hy_ge := isMISCValid_of_mem_restrictedKnapsackPolytope hw hS hyP
    rw [isMISCValid_iff] at hy_ge
    linarith
  · have hx_ge := isMISCValid_of_mem_restrictedKnapsackPolytope hw hS hxP
    rw [isMISCValid_iff] at hx_ge
    have hle := hmax x₀ hx₀P
    linarith

private def fixedZeroSubspace (S : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {d | ∀ i ∈ S, d i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c a ha i hi := by simp [ha i hi]

@[simp]
private lemma mem_fixedZeroSubspace_iff (S : Finset (Fin n)) (d : Fin n → ℝ) :
    d ∈ fixedZeroSubspace S ↔ ∀ i ∈ S, d i = 0 := Iff.rfl

private def fixedZeroSubspaceEquiv (S : Finset (Fin n)) :
    fixedZeroSubspace S ≃ₗ[ℝ] (↥(Sᶜ : Finset (Fin n)) → ℝ) where
  toFun d i := d.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun i ↦ if hi : i ∈ Sᶜ then g ⟨i, hi⟩ else 0, fun i hi ↦ by
    dsimp only
    split_ifs with h
    · exact False.elim ((Finset.mem_compl.mp h) hi)
    · rfl⟩
  left_inv d := by
    ext i
    by_cases hi : i ∈ Sᶜ
    · simp [hi]
    · have hiS : i ∈ S := by
        simpa using hi
      simp [hi, d.2 i hiS]
  right_inv g := by
    ext i
    simp [i.2]

private lemma finrank_fixedZeroSubspace (S : Finset (Fin n)) :
    Module.finrank ℝ (fixedZeroSubspace S) = Sᶜ.card := by
  rw [(fixedZeroSubspaceEquiv S).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

private def faceSubspace (S : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {d | (∀ i ∈ S, d i = 0) ∧ ∑ i ∈ Sᶜ, d i = 0}
  add_mem' ha hb := ⟨fun i hi ↦ by simp [ha.1 i hi, hb.1 i hi],
    by simp [Finset.sum_add_distrib, ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  smul_mem' c a ha := ⟨fun i hi ↦ by simp [ha.1 i hi],
    by simp [← Finset.mul_sum, ha.2]⟩

@[simp]
private lemma mem_faceSubspace_iff (S : Finset (Fin n)) (d : Fin n → ℝ) :
    d ∈ faceSubspace S ↔ (∀ i ∈ S, d i = 0) ∧ ∑ i ∈ Sᶜ, d i = 0 := Iff.rfl

private lemma finrank_faceSubspace {S : Finset (Fin n)} (hne : Sᶜ.Nonempty) :
    Module.finrank ℝ (faceSubspace S) = Sᶜ.card - 1 := by
  let L : Module.Dual ℝ (fixedZeroSubspace S) :=
    { toFun := fun d ↦ ∑ i ∈ Sᶜ, d.1 i
      map_add' := fun d₁ d₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by simp [Finset.mul_sum] }
  obtain ⟨j₀, hj₀⟩ := hne
  have hj₀S : j₀ ∉ S := Finset.mem_compl.mp hj₀
  have hL_ne : L ≠ 0 := by
    intro h0
    let p : fixedZeroSubspace S := ⟨Pi.single j₀ (1 : ℝ), fun i hi ↦ by
      have hne_ij : i ≠ j₀ := fun h ↦ hj₀S (h ▸ hi)
      simp [Pi.single_eq_of_ne hne_ij]⟩
    have hp := LinearMap.congr_fun h0 p
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, p] at hp
    have hsum : ∑ i ∈ Sᶜ, (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) i = 1 := by
      rw [Finset.sum_eq_single j₀ (fun i _ hij ↦ Pi.single_eq_of_ne hij _)
        (fun hj ↦ False.elim (hj hj₀))]
      simp
    linarith
  have hmap : (LinearMap.ker L).map (fixedZeroSubspace S).subtype = faceSubspace S := by
    ext d
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      mem_faceSubspace_iff, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨d', hd'⟩, hL0, rfl⟩
      exact ⟨hd', hL0⟩
    · rintro ⟨hdS, hdsum⟩
      exact ⟨⟨d, hdS⟩, hdsum, rfl⟩
  have hadd := Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
  rw [finrank_fixedZeroSubspace] at hadd
  rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

/-- Under nonnegative weights, maximal insufficiency of `S`, and nonemptiness of `Sᶜ`, the
all-ones vector `1` belongs to `restrictedKnapsackPolytope w q S`. -/
theorem one_mem_restrictedKnapsackPolytope {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) (hne : Sᶜ.Nonempty) :
    (1 : Fin n → ℝ) ∈ restrictedKnapsackPolytope w q S := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hj₀S : j₀ ∉ S := Finset.mem_compl.mp hj₀
  have hknap : q ≤ w ⬝ᵥ (1 : Fin n → ℝ) := by
    have hsub : insert j₀ S ⊆ Finset.univ := Finset.subset_univ _
    have hle : w j₀ + ∑ i ∈ S, w i ≤ w ⬝ᵥ (1 : Fin n → ℝ) := by
      rw [← Finset.sum_insert hj₀S]
      simpa [dotProduct] using Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i
    exact (hmax.2 j₀ hj₀S).trans hle
  have hmem : (1 : Fin n → ℝ) ∈ minKnapsackFeasibleSet w q :=
    ⟨UnitCommitment.isBinaryVec_one, hknap⟩
  exact ⟨subset_convexHull ℝ _ hmem, fun _ _ ↦ rfl⟩

/-- Under nonnegative weights, maximal insufficiency of `S`, and `2 ≤ Sᶜ.card`, for every
`j ∈ Sᶜ` the binary vector `1 - Pi.single j 1` belongs to `restrictedKnapsackPolytope w q S`. -/
theorem one_sub_single_mem_restrictedKnapsackPolytope {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) (hcard : 2 ≤ Sᶜ.card)
    {j : Fin n} (hj : j ∈ Sᶜ) :
    (1 : Fin n → ℝ) - Pi.single j 1 ∈ restrictedKnapsackPolytope w q S := by
  have hjS : j ∉ S := Finset.mem_compl.mp hj
  have herase_ne : (Sᶜ.erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
    omega
  obtain ⟨j', hj'⟩ := herase_ne
  have hj'_ne : j' ≠ j := (Finset.mem_erase.mp hj').1
  have hj'S : j' ∉ S := Finset.mem_compl.mp (Finset.mem_of_mem_erase hj')
  let u : Fin n → ℝ := (1 : Fin n → ℝ) - Pi.single j 1
  have hu_bin : UnitCommitment.IsBinaryVec u := by
    intro i
    by_cases hij : i = j
    · left; simp [u, hij]
    · right; simp [u, Pi.single_eq_of_ne hij]
  have hu_slice : u ∈ fixedOnesSlice S := fun i hi ↦ by
    have hij : i ≠ j := fun h ↦ hjS (h ▸ hi)
    simp [u, Pi.single_eq_of_ne hij]
  have hu_knap : q ≤ w ⬝ᵥ u := by
    have hins : ∀ i ∈ insert j' S, w i * u i = w i := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [u, Pi.single_eq_of_ne hj'_ne]
      · simp [hu_slice i hiS]
    have hsub_le : ∑ i ∈ insert j' S, w i * u i ≤ w ⬝ᵥ u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ mul_nonneg (hw i) (hu_bin.nonneg i)
    have hsum_ins : ∑ i ∈ insert j' S, w i * u i = w j' + ∑ i ∈ S, w i := by
      rw [Finset.sum_congr rfl hins, Finset.sum_insert hj'S]
    exact (hmax.2 j' hj'S).trans (hsum_ins ▸ hsub_le)
  exact ⟨subset_convexHull ℝ _ ⟨hu_bin, hu_knap⟩, hu_slice⟩

private def miscVertex (S : Finset (Fin n)) (j : Fin n) : Fin n → ℝ :=
  fun i ↦ if i ∈ S ∨ i = j then 1 else 0

private lemma miscVertex_mem_miscActiveFace {w : Fin n → ℝ} {q : ℝ} {S : Finset (Fin n)}
    (hmax : IsMaximalInsufficientSubset w q S) {j : Fin n} (hj : j ∈ Sᶜ) :
    miscVertex S j ∈ miscActiveFace w q S := by
  have hjS : j ∉ S := Finset.mem_compl.mp hj
  have hv_bin : UnitCommitment.IsBinaryVec (miscVertex S j) := fun i ↦ by
    simp only [miscVertex]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hv_knap : q ≤ w ⬝ᵥ miscVertex S j := by
    have hdot : w ⬝ᵥ miscVertex S j = w j + ∑ i ∈ S, w i := by
      have hfilter : ∑ i : Fin n, w i * miscVertex S j i = ∑ i ∈ insert j S, w i := by
        have hite : ∀ i : Fin n, w i * miscVertex S j i =
            if i ∈ insert j S then w i else 0 := fun i ↦ by
          simp only [miscVertex, Finset.mem_insert, or_comm]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun i _ ↦ hite i, ← Finset.sum_filter]
        congr 1
        ext i
        simp
      change ∑ i : Fin n, w i * miscVertex S j i = _
      rw [hfilter, Finset.sum_insert hjS]
    rw [hdot]
    exact hmax.2 j hjS
  have hv_slice : miscVertex S j ∈ fixedOnesSlice S := fun i hi ↦ by
    simp [miscVertex, hi]
  have hv_sum : ∑ i ∈ Sᶜ, miscVertex S j i = 1 := by
    have hcongr : ∀ i ∈ Sᶜ, miscVertex S j i = if i = j then (1 : ℝ) else 0 := fun i hi ↦ by
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      simp [miscVertex, hiS]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp [hj]
  exact ⟨⟨subset_convexHull ℝ _ ⟨hv_bin, hv_knap⟩, hv_slice⟩, hv_sum⟩

private lemma miscVertex_sub_miscVertex {S : Finset (Fin n)} {j j₀ : Fin n}
    (hjS : j ∉ S) (hj₀S : j₀ ∉ S) :
    miscVertex S j - miscVertex S j₀ = Pi.single j (1 : ℝ) - Pi.single j₀ (1 : ℝ) := by
  ext i
  by_cases hiS : i ∈ S
  · have hij : i ≠ j := fun h ↦ hjS (h ▸ hiS)
    have hij₀ : i ≠ j₀ := fun h ↦ hj₀S (h ▸ hiS)
    simp [miscVertex, hiS, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij₀]
  · rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne i j₀ with rfl | hij₀
    · simp [miscVertex, hiS]
    · simp [miscVertex, hiS, hij₀]
    · simp [miscVertex, hiS, hij]
    · simp [miscVertex, hiS, hij, hij₀]

/-- Exact affine dimension of `restrictedKnapsackPolytope w q S` under `w ≥ 0`, maximal
insufficiency of `S`, and `2 ≤ Sᶜ.card`: `Convex.affineDim (restrictedKnapsackPolytope w q S) =
Sᶜ.card`. -/
theorem affineDim_restrictedKnapsackPolytope {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) (hcard : 2 ≤ Sᶜ.card) :
    Convex.affineDim (restrictedKnapsackPolytope w q S) = Sᶜ.card := by
  have hne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hspan : vectorSpan ℝ (restrictedKnapsackPolytope w q S) = fixedZeroSubspace S := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro d ⟨x, hx, y, hy, rfl⟩
      intro i hi
      simp [hx.2 i hi, hy.2 i hi]
    · intro d hd
      have h1P := one_mem_restrictedKnapsackPolytope hw hmax hne
      have hsingle : ∀ j ∈ Sᶜ, (Pi.single j (1 : ℝ) : Fin n → ℝ) ∈
          vectorSpan ℝ (restrictedKnapsackPolytope w q S) := fun j hj ↦ by
        have huP := one_sub_single_mem_restrictedKnapsackPolytope hw hmax hcard hj
        have hsub : (1 : Fin n → ℝ) - ((1 : Fin n → ℝ) - Pi.single j 1) = Pi.single j 1 := by
          abel
        simpa [hsub] using vsub_mem_vectorSpan ℝ h1P huP
      have hd_eq : d = ∑ j ∈ Sᶜ, d j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
        ext i
        rw [Finset.sum_apply]
        have hterm : ∀ j ∈ Sᶜ, (d j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) i =
            if j = i then d i else 0 := fun j _ ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hi
        · rfl
        · exact hd i (Finset.notMem_compl.mp hi)
      rw [hd_eq]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (d j) (hsingle j hj)
  rw [Convex.affineDim_def, hspan, finrank_fixedZeroSubspace]

/-- Exact affine dimension of `miscActiveFace w q S` under maximal insufficiency of `S` and
`Sᶜ.Nonempty`: `Convex.affineDim (miscActiveFace w q S) = Sᶜ.card - 1`. -/
theorem affineDim_miscActiveFace {w : Fin n → ℝ} {q : ℝ}
    {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) (hne : Sᶜ.Nonempty) :
    Convex.affineDim (miscActiveFace w q S) = Sᶜ.card - 1 := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hj₀S : j₀ ∉ S := Finset.mem_compl.mp hj₀
  have hspan : vectorSpan ℝ (miscActiveFace w q S) = faceSubspace S := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro d ⟨x, hx, y, hy, rfl⟩
      have hxsum : ∑ i ∈ Sᶜ, x i = 1 := hx.2
      have hysum : ∑ i ∈ Sᶜ, y i = 1 := hy.2
      refine ⟨fun i hi ↦ by simp [hx.1.2 i hi, hy.1.2 i hi], ?_⟩
      simp [vsub_eq_sub, Finset.sum_sub_distrib, hxsum, hysum]
    · intro d hd
      have hdiff : ∀ j ∈ Sᶜ,
          ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single j₀ (1 : ℝ)) ∈
            vectorSpan ℝ (miscActiveFace w q S) := fun j hj ↦ by
        rw [← miscVertex_sub_miscVertex (Finset.mem_compl.mp hj) hj₀S]
        exact vsub_mem_vectorSpan ℝ (miscVertex_mem_miscActiveFace hmax hj)
          (miscVertex_mem_miscActiveFace hmax hj₀)
      have hd_eq : d =
          ∑ j ∈ Sᶜ, d j • ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single j₀ (1 : ℝ)) := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib]
        have hsum_zero : ∑ j ∈ Sᶜ, d j * (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) i = 0 := by
          rw [← Finset.sum_mul, hd.2, zero_mul]
        have hterm : ∀ j ∈ Sᶜ, d j * (Pi.single j (1 : ℝ) : Fin n → ℝ) i =
            if j = i then d i else 0 := fun j _ ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hsum_zero, sub_zero, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hi
        · rfl
        · exact hd.1 i (Finset.notMem_compl.mp hi)
      rw [hd_eq]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (d j) (hdiff j hj)
  rw [Convex.affineDim_def, hspan, finrank_faceSubspace ⟨j₀, hj₀⟩]

/-- **Sharp facet-defining theorem for `(MISC)`**: under nonnegative weights `hw : ∀ i, 0 ≤ w i`,
maximal insufficiency `hmax : IsMaximalInsufficientSubset w q S`, and nontrivial complement
`hcard : 2 ≤ Sᶜ.card`, the `(MISC)` active face `miscActiveFace w q S` is a facet of
`restrictedKnapsackPolytope w q S`. -/
theorem isFacet_miscActiveFace {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset (Fin n)}
    (hmax : IsMaximalInsufficientSubset w q S) (hcard : 2 ≤ Sᶜ.card) :
    Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) := by
  have hne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hne
  have hface : Convex.IsFace (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) :=
    isFace_miscActiveFace hw hmax.1
  have hFne : (miscActiveFace w q S).Nonempty :=
    ⟨miscVertex S j₀, miscVertex_mem_miscActiveFace hmax hj₀⟩
  have hdimP : Convex.affineDim (restrictedKnapsackPolytope w q S) = Sᶜ.card :=
    affineDim_restrictedKnapsackPolytope hw hmax hcard
  have hdimF : Convex.affineDim (miscActiveFace w q S) = Sᶜ.card - 1 :=
    affineDim_miscActiveFace hmax ⟨j₀, hj₀⟩
  have hdim_eq : Convex.affineDim (miscActiveFace w q S) + 1 =
      Convex.affineDim (restrictedKnapsackPolytope w q S) := by
    rw [hdimF, hdimP]
    omega
  have hne_FP : miscActiveFace w q S ≠ restrictedKnapsackPolytope w q S := fun heq ↦ by
    have h := congrArg Convex.affineDim heq
    rw [hdimF, hdimP] at h
    omega
  exact (Convex.isFacet_iff).mpr ⟨hface, hFne, hne_FP, hdim_eq⟩

/-- Under nonnegative weights, maximal insufficiency of `S`, and `Sᶜ.Nonempty`,
`restrictedKnapsackPolytope w q S` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_restrictedKnapsackPolytope {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S) (hne : Sᶜ.Nonempty) :
    Convex.IsCompactPolyhedron (restrictedKnapsackPolytope w q S) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨1, one_mem_restrictedKnapsackPolytope hw hmax hne⟩,
      isPolytope_restrictedKnapsackPolytope w q S⟩

/-- Classical max-knapsack capacity bridge: when `0 < n`, `w ≥ 0`, every single item fits in the
complementary capacity (`w j ≤ (∑ i, w i) - q`), and `S` is insufficient, `2 ≤ Sᶜ.card` holds
automatically. -/
theorem two_le_card_compl_of_le_sum_sub (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    {S : Finset (Fin n)} (hS : IsInsufficientSubset w q S)
    (hcap : ∀ j : Fin n, w j ≤ (∑ i, w i) - q) : 2 ≤ Sᶜ.card := by
  by_contra hlt
  have hle : Sᶜ.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hc0 | hc1
  · have hSc_empty : Sᶜ = ∅ := Finset.card_eq_zero.mp hc0
    have hS_univ : S = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      have hmem : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      rw [hSc_empty] at hmem
      simp at hmem
    have j₀ : Fin n := ⟨0, hn⟩
    have hj₀ : w j₀ ≤ (∑ i, w i) - q := hcap j₀
    have hwj₀ : 0 ≤ w j₀ := hw j₀
    rw [isInsufficientSubset_iff, hS_univ] at hS
    linarith
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc1
    have hS_eq : S = (Finset.univ : Finset (Fin n)).erase j₀ := by
      ext i
      have hi : i ∈ Sᶜ ↔ i = j₀ := by rw [hj₀, Finset.mem_singleton]
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      exact not_iff_not.mp (by simpa [not_not] using hi)
    have hsum_erase : w j₀ + ∑ i ∈ S, w i = ∑ i, w i := by
      rw [hS_eq]
      exact Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)
    have hj₀_cap := hcap j₀
    rw [isInsufficientSubset_iff] at hS
    linarith

/-- Classical-capacity variant of the `(MISC)` facet theorem: under `0 < n`, nonnegative weights
`hw`, single-item complementary feasibility `w j ≤ (∑ i, w i) - q`, and
`IsMaximalInsufficientSubset w q S`, `miscActiveFace w q S` is a facet of
`restrictedKnapsackPolytope w q S`. -/
theorem isFacet_miscActiveFace_of_le_sum_sub (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} {S : Finset (Fin n)} (hmax : IsMaximalInsufficientSubset w q S)
    (hcap : ∀ j : Fin n, w j ≤ (∑ i, w i) - q) :
    Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) :=
  isFacet_miscActiveFace hw hmax (two_le_card_compl_of_le_sum_sub hn hw hmax.1 hcap)

/-! ### Sharpness counterexamples and concrete facet witness -/

/-- **Counterexample showing maximality of `S` cannot be omitted in the `(MISC)` facet theorem**:
on `Fin 3` with strictly positive weights `w = ![1, 1, 1]` and threshold `q = 2`, the subset
`S = ∅` is insufficient and satisfies `2 ≤ Sᶜ.card`, yet `S` is not maximal. The restricted
polytope has full affine dimension `3`, while `miscActiveFace w q ∅ = ∅`, so `(MISC)` is not
facet-defining. -/
theorem counterexample_prop3_nonmaximal :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let q : ℝ := 2
    let S : Finset (Fin 3) := ∅
    (∀ i, 0 < w i) ∧ (0 < q ∧ q < ∑ i, w i) ∧
      IsInsufficientSubset w q S ∧ 2 ≤ Sᶜ.card ∧ ¬ IsMaximalInsufficientSubset w q S ∧
      Convex.affineDim (restrictedKnapsackPolytope w q S) = 3 ∧
      miscActiveFace w q S = ∅ ∧
      ¬ Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  let q : ℝ := 2
  let S : Finset (Fin 3) := ∅
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hq_bounds : 0 < q ∧ q < ∑ i, w i := by
    simp [q, w, Fin.sum_univ_three]
    norm_num
  have hS_ins : IsInsufficientSubset w q S := by
    rw [isInsufficientSubset_iff]
    norm_num [S, q]
  have hcard : 2 ≤ Sᶜ.card := by decide
  have hnot_max : ¬ IsMaximalInsufficientSubset w q S := fun h ↦ by
    have hle := h.2 0 (by simp [S])
    norm_num [w, S, q] at hle
  have hdim3 : Convex.affineDim (restrictedKnapsackPolytope w q S) = 3 := by
    let x₀ : Fin 3 → ℝ := ![1, 1, 1]
    let x₁ : Fin 3 → ℝ := ![0, 1, 1]
    let x₂ : Fin 3 → ℝ := ![1, 0, 1]
    let x₃ : Fin 3 → ℝ := ![1, 1, 0]
    have hx_mem : ∀ x : Fin 3 → ℝ,
        UnitCommitment.IsBinaryVec x → q ≤ w ⬝ᵥ x → x ∈ restrictedKnapsackPolytope w q S :=
      fun x hxbin hknap ↦ ⟨subset_convexHull ℝ _ ⟨hxbin, hknap⟩, fun i hi ↦ by simp [S] at hi⟩
    have hx₀ : x₀ ∈ restrictedKnapsackPolytope w q S := hx_mem x₀
      (fun i ↦ by fin_cases i <;> simp [x₀])
      (by simp [w, x₀, q, dotProduct, Fin.sum_univ_three]; norm_num)
    have hx₁ : x₁ ∈ restrictedKnapsackPolytope w q S := hx_mem x₁
      (fun i ↦ by fin_cases i <;> simp [x₁])
      (by simp [w, x₁, q, dotProduct, Fin.sum_univ_three]; norm_num)
    have hx₂ : x₂ ∈ restrictedKnapsackPolytope w q S := hx_mem x₂
      (fun i ↦ by fin_cases i <;> simp [x₂])
      (by simp [w, x₂, q, dotProduct, Fin.sum_univ_three]; norm_num)
    have hx₃ : x₃ ∈ restrictedKnapsackPolytope w q S := hx_mem x₃
      (fun i ↦ by fin_cases i <;> simp [x₃])
      (by simp [w, x₃, q, dotProduct, Fin.sum_univ_three]; norm_num)
    have hspan : vectorSpan ℝ (restrictedKnapsackPolytope w q S) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hs0 : Pi.single (0 : Fin 3) (1 : ℝ) ∈
          vectorSpan ℝ (restrictedKnapsackPolytope w q S) := by
        have hEq : (Pi.single (0 : Fin 3) (1 : ℝ)) = x₀ - x₁ := by
          ext i; fin_cases i <;> simp [x₀, x₁]
        rw [hEq]
        exact vsub_mem_vectorSpan ℝ hx₀ hx₁
      have hs1 : Pi.single (1 : Fin 3) (1 : ℝ) ∈
          vectorSpan ℝ (restrictedKnapsackPolytope w q S) := by
        have hEq : (Pi.single (1 : Fin 3) (1 : ℝ)) = x₀ - x₂ := by
          ext i; fin_cases i <;> simp [x₀, x₂]
        rw [hEq]
        exact vsub_mem_vectorSpan ℝ hx₀ hx₂
      have hs2 : Pi.single (2 : Fin 3) (1 : ℝ) ∈
          vectorSpan ℝ (restrictedKnapsackPolytope w q S) := by
        have hEq : (Pi.single (2 : Fin 3) (1 : ℝ)) = x₀ - x₃ := by
          ext i; fin_cases i <;> simp [x₀, x₃]
        rw [hEq]
        exact vsub_mem_vectorSpan ℝ hx₀ hx₃
      have hv_eq : v = v 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
          v 1 • Pi.single (1 : Fin 3) (1 : ℝ) + v 2 • Pi.single (2 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hv_eq]
      exact ((vectorSpan ℝ _).add_mem
        ((vectorSpan ℝ _).add_mem ((vectorSpan ℝ _).smul_mem (v 0) hs0)
          ((vectorSpan ℝ _).smul_mem (v 1) hs1))
        ((vectorSpan ℝ _).smul_mem (v 2) hs2))
    rw [Convex.affineDim_def, hspan, finrank_top]
    simp
  have hF_empty : miscActiveFace w q S = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxsum⟩
    have hxsum' : ∑ i ∈ Sᶜ, x i = 1 := hxsum
    have hge2 : (2 : ℝ) ≤ ∑ i ∈ Sᶜ, x i := by
      have hconv : Convex ℝ {y : Fin 3 → ℝ | (2 : ℝ) ≤ ∑ i ∈ Sᶜ, y i} := by
        intro u hu v hv a b ha hb hab
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum] at hu hv ⊢
        nlinarith
      refine convexHull_min (fun y hy ↦ ?_) hconv hxP.1
      have hyw : 2 ≤ ∑ i : Fin 3, y i := by
        simpa [w, dotProduct, q, Fin.sum_univ_three] using hy.2
      change (2 : ℝ) ≤ ∑ i ∈ Sᶜ, y i
      rwa [show Sᶜ = Finset.univ from by decide]
    linarith
  have hnot_facet : ¬ Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) := by
    rw [Convex.isFacet_iff, hF_empty]
    rintro ⟨_, hne, _⟩
    exact Set.not_nonempty_empty hne
  exact ⟨hw_pos, hq_bounds, hS_ins, hcard, hnot_max, hdim3, hF_empty, hnot_facet⟩

/-- **Counterexample showing `2 ≤ Sᶜ.card` cannot be omitted in the `(MISC)` facet theorem**:
on `Fin 2` with strictly positive weights `w = ![2, 2]` and threshold `q = 3`, `S = {0}` is a
maximal insufficient subset with `Sᶜ.card = 1`. The restricted polytope and the active face both
collapse to `{1}` of affine dimension `0`, so `(MISC)` does not define a proper face (facet). -/
theorem counterexample_prop3_card_compl_one :
    let w : Fin 2 → ℝ := ![2, 2]
    let q : ℝ := 3
    let S : Finset (Fin 2) := {0}
    (∀ i, 0 < w i) ∧ (0 < q ∧ q < ∑ i, w i) ∧
      IsMaximalInsufficientSubset w q S ∧ Sᶜ.card = 1 ∧
      restrictedKnapsackPolytope w q S = {1} ∧
      miscActiveFace w q S = restrictedKnapsackPolytope w q S ∧
      ¬ Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) := by
  let w : Fin 2 → ℝ := ![2, 2]
  let q : ℝ := 3
  let S : Finset (Fin 2) := {0}
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hq_bounds : 0 < q ∧ q < ∑ i, w i := by
    simp [q, w, Fin.sum_univ_two]
    norm_num
  have hmax : IsMaximalInsufficientSubset w q S := by
    rw [isMaximalInsufficientSubset_iff, isInsufficientSubset_iff]
    refine ⟨by norm_num [S, w, q], fun j hj ↦ ?_⟩
    fin_cases j
    · simp [S] at hj
    · norm_num [S, w, q]
  have hcard : Sᶜ.card = 1 := by decide
  have hP_singleton : restrictedKnapsackPolytope w q S = {1} := by
    rw [restrictedKnapsackPolytope_eq_convexHull_inter]
    have hK_eq : minKnapsackFeasibleSet w q ∩ fixedOnesSlice S = {1} := by
      ext x
      simp only [Set.mem_inter_iff, mem_minKnapsackFeasibleSet_iff, isMinKnapsackFeasible_iff,
        mem_fixedOnesSlice_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hxbin, hxknap⟩, hxslice⟩
        have hx0 : x 0 = 1 := hxslice 0 (Finset.mem_singleton_self 0)
        have hx1 : x 1 = 1 := by
          rcases (UnitCommitment.isBinaryVec_iff x).mp hxbin 1 with h0 | h1
          · exfalso
            simp [w, q, dotProduct, Fin.sum_univ_two, hx0, h0] at hxknap
            norm_num at hxknap
          · exact h1
        ext i; fin_cases i <;> simp [hx0, hx1]
      · rintro rfl
        refine ⟨⟨UnitCommitment.isBinaryVec_one, ?_⟩, fun _ _ ↦ rfl⟩
        simp [w, q, dotProduct, Fin.sum_univ_two]
        norm_num
    rw [hK_eq, convexHull_singleton]
  have hF_eq : miscActiveFace w q S = restrictedKnapsackPolytope w q S := by
    ext x
    simp only [mem_miscActiveFace_iff, hP_singleton, Set.mem_singleton_iff]
    constructor
    · exact And.left
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rw [show Sᶜ = {1} from by decide]
      simp
  have hnot_facet : ¬ Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) := by
    rw [Convex.isFacet_iff]
    rintro ⟨_, _, hne, _⟩
    exact hne hF_eq
  exact ⟨hw_pos, hq_bounds, hmax, hcard, hP_singleton, hF_eq, hnot_facet⟩

/-- **Positive facet witness on `Fin 3`**: with `w = ![1, 1, 1]`, `q = 2`, and `S = {0}`,
`S` is a maximal insufficient subset with `Sᶜ.card = 2`; `restrictedKnapsackPolytope w q S` is
a 2-dimensional triangle in the plane `x 0 = 1` and `miscActiveFace w q S` is its 1-dimensional
facet `x 1 + x 2 = 1`. -/
theorem isFacet_miscActiveFace_fin3_witness :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let q : ℝ := 2
    let S : Finset (Fin 3) := {0}
    (∀ i, 0 < w i) ∧ (0 < q ∧ q < ∑ i, w i) ∧
      IsMaximalInsufficientSubset w q S ∧ 2 ≤ Sᶜ.card ∧
      Convex.IsFacet (restrictedKnapsackPolytope w q S) (miscActiveFace w q S) ∧
      Convex.affineDim (restrictedKnapsackPolytope w q S) = 2 ∧
      Convex.affineDim (miscActiveFace w q S) = 1 := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  let q : ℝ := 2
  let S : Finset (Fin 3) := {0}
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hq_bounds : 0 < q ∧ q < ∑ i, w i := by
    simp [q, w, Fin.sum_univ_three]
    norm_num
  have hmax : IsMaximalInsufficientSubset w q S := by
    rw [isMaximalInsufficientSubset_iff, isInsufficientSubset_iff]
    refine ⟨by norm_num [S, w, q], fun j hj ↦ ?_⟩
    fin_cases j
    · simp [S] at hj
    · norm_num [S, w, q]
    · norm_num [S, w, q]
  have hcard : 2 ≤ Sᶜ.card := by decide
  have hcard_eq : Sᶜ.card = 2 := by decide
  refine ⟨hw_pos, hq_bounds, hmax, hcard, isFacet_miscActiveFace hw_nn hmax hcard, ?_, ?_⟩
  · rw [affineDim_restrictedKnapsackPolytope hw_nn hmax hcard, hcard_eq]
  · rw [affineDim_miscActiveFace hmax (Finset.card_pos.mp (by omega)), hcard_eq]

end PolyhedralFacet

end Papers.arxiv_2504_17543
