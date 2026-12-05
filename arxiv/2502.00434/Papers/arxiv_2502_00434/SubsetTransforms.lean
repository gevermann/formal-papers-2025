module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
import CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.BigOperators

/-!
# Subset Zeta/Möbius Transforms, Union Product, and Fast Yates DP

Formalization of the subset zeta transform, subset Möbius transform, union product, and fast Yates
(sum-over-subsets) dynamic programming results from Section 5.2 of Alexis de Colnet, Stefan
Szeider, and Tianwei Zhang, *"Compilation and Fast Model Counting beyond CNF"*
(`arXiv:2502.00434`):

- **Subset transforms and union product**: `zetaTransform`, `moebiusTransform`, and `unionProduct`.
- **Discrepancy counterexample for line 1299**: `paperMoebiusFormula` (literal exponent $|Y \cap
  X|$)
  and `paperMoebiusFormula_counterexample` on `Finset (Fin 1)`.
- **Subset Möbius inversion and union-product theorem**: `moebiusTransform_zetaTransform`,
  `zetaTransform_moebiusTransform` (proved via `Cslib.BitString.subsetMobius_subsetZeta` and
  `Cslib.BitString.subsetZeta_subsetMobius` from
  `CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta`), `zetaTransform_unionProduct`, and
  `unionProduct_eq_moebius_mul_zeta`.
- **Fast Yates / SOS dynamic programming**: `fastZetaAux`, `fastZeta`, `fastMoebiusAux`,
  `fastMoebius`, `fastUnionProduct`, exact correctness (`fastZeta_eq_zetaTransform`,
  `fastMoebius_eq_moebiusTransform`, `fastUnionProduct_eq_unionProduct`), exact operation counts
  (`fastZetaOps_eq`, `fastMoebiusOps_eq`, `fastUnionProductOps_eq`), the $O(n \cdot 2^n)$ bound
  (`fastUnionProductOps_le`, `fast_union_product_theorem`), and concrete witnesses.

## Main declarations

- `Papers.«arxiv-2502.00434».zetaTransform`, `Papers.«arxiv-2502.00434».moebiusTransform`,
  `Papers.«arxiv-2502.00434».unionProduct`
- `Papers.«arxiv-2502.00434».paperMoebiusFormula`,
  `Papers.«arxiv-2502.00434».paperMoebiusFormula_counterexample`
- `Papers.«arxiv-2502.00434».moebiusTransform_zetaTransform`,
  `Papers.«arxiv-2502.00434».zetaTransform_moebiusTransform`,
  `Papers.«arxiv-2502.00434».zetaTransform_unionProduct`,
  `Papers.«arxiv-2502.00434».unionProduct_eq_moebius_mul_zeta`
- `Papers.«arxiv-2502.00434».fastZetaAux`, `Papers.«arxiv-2502.00434».fastZeta`,
  `Papers.«arxiv-2502.00434».fastMoebiusAux`, `Papers.«arxiv-2502.00434».fastMoebius`,
  `Papers.«arxiv-2502.00434».fastUnionProduct`
- `Papers.«arxiv-2502.00434».fastZeta_eq_zetaTransform`,
  `Papers.«arxiv-2502.00434».fastMoebius_eq_moebiusTransform`,
  `Papers.«arxiv-2502.00434».fastUnionProduct_eq_unionProduct`
- `Papers.«arxiv-2502.00434».fastZetaOps`, `Papers.«arxiv-2502.00434».fastMoebiusOps`,
  `Papers.«arxiv-2502.00434».fastUnionProductOps`,
  `Papers.«arxiv-2502.00434».fastUnionProductOps_le`,
  `Papers.«arxiv-2502.00434».fast_union_product_theorem`

## Source correspondence

Formalizes the subset-transform and union-product theory of Section 5.2
(`main.tex`, lines 1298–1305) of `arXiv:2502.00434`:

- Definition (`lines 1298–1300`): `zetaTransform`, `moebiusTransform`, `unionProduct`,
  `paperMoebiusFormula`, `paperMoebiusFormula_counterexample`.
- `\label{union-product}` (lines 1302–1305): `moebiusTransform_zetaTransform`,
  `zetaTransform_moebiusTransform`, `zetaTransform_unionProduct`,
  `unionProduct_eq_moebius_mul_zeta`, `fastZeta`, `fastMoebius`, `fastUnionProduct`,
  `fastUnionProductOps_le`, `fast_union_product_theorem`.

## Formalization notes

- In `main.tex` (`arXiv:2502.00434`, line 1299), the Möbius
  transform is written with exponent $(-1)^{|Y \cap X|}$ rather than $(-1)^{|X \setminus Y|}$.
  `paperMoebiusFormula_counterexample` proves that on `Fin 1` with indicator `f S = (if S = {0}
  then 1 else 0)`, `paperMoebiusFormula (fun X ↦ zetaTransform f X * zetaTransform f X) {0} = -1`
  whereas `unionProduct f f {0} = 1` and
  `moebiusTransform (fun X ↦ zetaTransform f X * zetaTransform f X) {0} = 1`.
-/

public section

namespace Papers.arxiv_2502_00434

open Finset

/-! ### Subset zeta transform, Möbius transform, union product, and discrepancy witness -/

section SubsetTransforms

/-- Subset zeta transform `(ζ f) X = ∑ Y ⊆ X, f Y`. -/
def zetaTransform {V R : Type*} [AddCommMonoid R] (f : Finset V → R) (X : Finset V) : R :=
  ∑ Y ∈ X.powerset, f Y

/-- Function-level unfolding of `zetaTransform`. -/
theorem zetaTransform_def {V R : Type*} [AddCommMonoid R] (f : Finset V → R) :
    zetaTransform f = fun X ↦ ∑ Y ∈ X.powerset, f Y := by rfl

/-- Pointwise evaluation of `zetaTransform`. -/
@[simp, grind =]
theorem zetaTransform_apply {V R : Type*} [AddCommMonoid R] (f : Finset V → R) (X : Finset V) :
    zetaTransform f X = ∑ Y ∈ X.powerset, f Y := by rfl

/-- Subset Möbius transform `(μ f) X = ∑ Y ⊆ X, (-1)^|X \ Y| • f Y`. -/
def moebiusTransform {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) (X : Finset V) : R :=
  ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • f Y

/-- Function-level unfolding of `moebiusTransform`. -/
theorem moebiusTransform_def {V R : Type*} [DecidableEq V] [AddCommGroup R] (f : Finset V → R) :
    moebiusTransform f = fun X ↦ ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • f Y := by rfl

/-- Pointwise evaluation of `moebiusTransform`. -/
@[simp, grind =]
theorem moebiusTransform_apply {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) (X : Finset V) :
    moebiusTransform f X = ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • f Y := by rfl

/-- Union product `(f ∪ g) X = ∑_{A ∪ B = X} f A * g B`. -/
def unionProduct {V R : Type*} [DecidableEq V] [CommSemiring R]
    (f g : Finset V → R) (X : Finset V) : R :=
  ∑ A ∈ X.powerset, ∑ B ∈ X.powerset, if A ∪ B = X then f A * g B else 0

/-- Function-level unfolding of `unionProduct`. -/
theorem unionProduct_def {V R : Type*} [DecidableEq V] [CommSemiring R]
    (f g : Finset V → R) :
    unionProduct f g = fun X ↦
      ∑ A ∈ X.powerset, ∑ B ∈ X.powerset, if A ∪ B = X then f A * g B else 0 := by rfl

/-- Pointwise evaluation of `unionProduct`. -/
@[simp, grind =]
theorem unionProduct_apply {V R : Type*} [DecidableEq V] [CommSemiring R]
    (f g : Finset V → R) (X : Finset V) :
    unionProduct f g X =
      ∑ A ∈ X.powerset, ∑ B ∈ X.powerset, if A ∪ B = X then f A * g B else 0 := by rfl

/-- Literal formula printed in line 1299 of `arXiv:2502.00434`, using exponent `|Y ∩ X|`
instead of `|X \ Y|`. -/
def paperMoebiusFormula {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) (X : Finset V) : R :=
  ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (Y ∩ X).card • f Y

/-- Function-level unfolding of `paperMoebiusFormula`. -/
theorem paperMoebiusFormula_def {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) :
    paperMoebiusFormula f = fun X ↦ ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (Y ∩ X).card • f Y := by rfl

/-- Pointwise evaluation of `paperMoebiusFormula`. -/
@[simp, grind =]
theorem paperMoebiusFormula_apply {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) (X : Finset V) :
    paperMoebiusFormula f X = ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (Y ∩ X).card • f Y := by rfl

/-- Discrepancy counterexample for line 1299 of `arXiv:2502.00434`: on `Fin 1`, the indicator
`f S = if S = {0} then 1 else 0` yields `paperMoebiusFormula (zetaTransform f * zetaTransform f) {0}
= -1` whereas `unionProduct f f {0} = 1` and
`moebiusTransform (zetaTransform f * zetaTransform f) {0} = 1`. -/
theorem paperMoebiusFormula_counterexample :
    let f : Finset (Fin 1) → ℤ := fun S ↦ if S = {0} then 1 else 0
    paperMoebiusFormula (fun X ↦ zetaTransform f X * zetaTransform f X) {0} = -1 ∧
      unionProduct f f {0} = 1 ∧
      moebiusTransform (fun X ↦ zetaTransform f X * zetaTransform f X) {0} = 1 := by
  decide

/-- Subset Möbius inversion: `moebiusTransform (zetaTransform f) = f`. -/
theorem moebiusTransform_zetaTransform {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) : moebiusTransform (zetaTransform f) = f := by
  have hmoeb : ∀ g : Finset V → R, moebiusTransform g = Cslib.BitString.subsetMobius g := by
    intro g
    ext X
    rw [moebiusTransform_apply, Cslib.BitString.subsetMobius]
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hY)]
  rw [hmoeb]
  exact Cslib.BitString.subsetMobius_subsetZeta f

/-- Converse subset Möbius inversion: `zetaTransform (moebiusTransform f) = f`. -/
theorem zetaTransform_moebiusTransform {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (f : Finset V → R) : zetaTransform (moebiusTransform f) = f := by
  have hmoeb : moebiusTransform f = Cslib.BitString.subsetMobius f := by
    ext X
    rw [moebiusTransform_apply, Cslib.BitString.subsetMobius]
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hY)]
  rw [hmoeb]
  exact Cslib.BitString.subsetZeta_subsetMobius f

/-- Multiplicativity of the zeta transform under union product:
`zetaTransform (unionProduct f g) X = zetaTransform f X * zetaTransform g X`. -/
theorem zetaTransform_unionProduct {V R : Type*} [DecidableEq V] [CommSemiring R]
    (f g : Finset V → R) (X : Finset V) :
    zetaTransform (unionProduct f g) X = zetaTransform f X * zetaTransform g X := by
  rw [zetaTransform_apply]
  have hsub : ∀ Y ∈ X.powerset,
      unionProduct f g Y =
        ∑ A ∈ X.powerset, ∑ B ∈ X.powerset, if A ∪ B = Y then f A * g B else 0 := by
    intro Y hY
    have hYX : Y ⊆ X := Finset.mem_powerset.1 hY
    rw [unionProduct_apply, Finset.sum_subset (Finset.powerset_mono.2 hYX) (fun A _ hAn ↦ ?_)]
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      exact Finset.sum_subset (Finset.powerset_mono.2 hYX) fun C _ hCn ↦
        ite_eq_right fun (hEq : B ∪ C = Y) ↦
          hCn (Finset.mem_powerset.2 (hEq ▸ Finset.subset_union_right))
    · refine Finset.sum_eq_zero fun B _ ↦ ite_eq_right fun hEq ↦ ?_
      exact hAn (Finset.mem_powerset.2 (hEq ▸ Finset.subset_union_left))
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  have hswap :
      (∑ A ∈ X.powerset, ∑ Y ∈ X.powerset, ∑ B ∈ X.powerset,
        if A ∪ B = Y then f A * g B else 0) =
        ∑ A ∈ X.powerset, ∑ B ∈ X.powerset, ∑ Y ∈ X.powerset,
          if A ∪ B = Y then f A * g B else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hcollapse :
      (∑ A ∈ X.powerset, ∑ B ∈ X.powerset, ∑ Y ∈ X.powerset,
        if A ∪ B = Y then f A * g B else 0) =
        ∑ A ∈ X.powerset, ∑ B ∈ X.powerset, f A * g B := by
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    have hmem : A ∪ B ∈ X.powerset :=
      Finset.mem_powerset.2 (Finset.union_subset (Finset.mem_powerset.1 hA)
        (Finset.mem_powerset.1 hB))
    simp [Finset.sum_ite_eq, hmem]
  rw [hcollapse, ← Finset.sum_mul_sum, zetaTransform_apply, zetaTransform_apply]

/-- **Union Product Theorem**:
`unionProduct f g = moebiusTransform (fun X ↦ zetaTransform f X * zetaTransform g X)`. -/
theorem unionProduct_eq_moebius_mul_zeta {V R : Type*} [DecidableEq V] [CommRing R]
    (f g : Finset V → R) :
    unionProduct f g = moebiusTransform (fun X ↦ zetaTransform f X * zetaTransform g X) := by
  have h : zetaTransform (unionProduct f g) = fun X ↦ zetaTransform f X * zetaTransform g X :=
    funext (zetaTransform_unionProduct f g)
  rw [← h, moebiusTransform_zetaTransform]

end SubsetTransforms

/-! ### Fast Yates / sum-over-subsets dynamic programming -/

section YatesDP

/-- Fast Yates / sum-over-subsets DP pass computing `zetaTransform` over `Fin n`. -/
def fastZetaAux {n : ℕ} {R : Type*} [AddCommMonoid R] :
    (k : ℕ) → k ≤ n → (Finset (Fin n) → R) → (Finset (Fin n) → R)
  | 0, _, f => f
  | k + 1, hk, f =>
    let prev := fastZetaAux k (Nat.le_of_lt hk) f
    let i₀ : Fin n := ⟨k, hk⟩
    fun X ↦ if i₀ ∈ X then prev X + prev (X.erase i₀) else prev X

/-- Fast Yates subset zeta transform over `Fin n`. -/
def fastZeta (n : ℕ) {R : Type*} [AddCommMonoid R] (f : Finset (Fin n) → R) :
    Finset (Fin n) → R :=
  fastZetaAux n le_rfl f

/-- Fast Yates / sum-over-subsets DP pass computing `moebiusTransform` over `Fin n`. -/
def fastMoebiusAux {n : ℕ} {R : Type*} [AddCommGroup R] :
    (k : ℕ) → k ≤ n → (Finset (Fin n) → R) → (Finset (Fin n) → R)
  | 0, _, f => f
  | k + 1, hk, f =>
    let prev := fastMoebiusAux k (Nat.le_of_lt hk) f
    let i₀ : Fin n := ⟨k, hk⟩
    fun X ↦ if i₀ ∈ X then prev X - prev (X.erase i₀) else prev X

/-- Fast Yates subset Möbius transform over `Fin n`. -/
def fastMoebius (n : ℕ) {R : Type*} [AddCommGroup R] (f : Finset (Fin n) → R) :
    Finset (Fin n) → R :=
  fastMoebiusAux n le_rfl f

/-- Fast union product over `Fin n` computed via two `fastZeta` passes, pointwise products,
and one `fastMoebius` pass. -/
def fastUnionProduct (n : ℕ) {R : Type*} [CommRing R] (f g : Finset (Fin n) → R) :
    Finset (Fin n) → R :=
  fastMoebius n (fun X ↦ fastZeta n f X * fastZeta n g X)

private lemma powerset_filter_ge_step {n k : ℕ} (hk : k < n) (X : Finset (Fin n))
    {M : Type*} [AddCommMonoid M] (h : Finset (Fin n) → M) :
    let i₀ : Fin n := ⟨k, hk⟩
    (∑ Y ∈ X.powerset.filter (fun Y ↦ ∀ i ∈ X, k + 1 ≤ i.val → i ∈ Y), h Y) =
      if i₀ ∈ X then
        (∑ Y ∈ X.powerset.filter (fun Y ↦ ∀ i ∈ X, k ≤ i.val → i ∈ Y), h Y) +
          (∑ Y ∈ (X.erase i₀).powerset.filter
            (fun Y ↦ ∀ i ∈ X.erase i₀, k ≤ i.val → i ∈ Y), h Y)
      else ∑ Y ∈ X.powerset.filter (fun Y ↦ ∀ i ∈ X, k ≤ i.val → i ∈ Y), h Y := by
  intro i₀
  by_cases hi₀ : i₀ ∈ X
  · rw [ite_eq_left hi₀, ← Finset.sum_filter_add_sum_filter_not _ (fun Y ↦ i₀ ∈ Y)]
    congr 1
    · congr 1; ext Y
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hYX, hge⟩, hiY⟩
        refine ⟨hYX, fun i hiX hik ↦ ?_⟩
        by_cases heq : i = i₀
        · subst heq; exact hiY
        · exact hge i hiX (by have hne : i.val ≠ k := fun hv ↦ heq (Fin.ext hv); omega)
      · rintro ⟨hYX, hge⟩
        exact ⟨⟨hYX, fun i hiX hik ↦ hge i hiX (Nat.le_of_succ_le hik)⟩, hge i₀ hi₀ le_rfl⟩
    · congr 1; ext Y
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      constructor
      · rintro ⟨⟨hYX, hge⟩, hiY⟩
        refine ⟨⟨hYX, hiY⟩, fun i hiXe hik ↦ ?_⟩
        have hmem := Finset.mem_erase.1 hiXe
        have hne : i.val ≠ k := fun hv ↦ hmem.1 (Fin.ext (by simpa [i₀] using hv))
        exact hge i hmem.2 (by omega)
      · rintro ⟨⟨hYX, hiY⟩, hge⟩
        refine ⟨⟨hYX, fun i hiX hik ↦ ?_⟩, hiY⟩
        have hne : i ≠ i₀ := fun heq ↦ by rw [heq] at hik; dsimp [i₀] at hik; omega
        exact hge i (Finset.mem_erase.2 ⟨hne, hiX⟩) (Nat.le_of_succ_le hik)
  · rw [ite_eq_right hi₀]
    refine Finset.sum_congr (by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hYX, hge⟩
        refine ⟨hYX, fun i hiX hik ↦ ?_⟩
        have hne : i.val ≠ k := fun hv ↦ hi₀ ((Fin.ext hv : i = i₀) ▸ hiX)
        exact hge i hiX (by omega)
      · rintro ⟨hYX, hge⟩
        exact ⟨hYX, fun i hiX hik ↦ hge i hiX (Nat.le_of_succ_le hik)⟩) fun _ _ ↦ rfl

private lemma fastZetaAux_eq {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Finset (Fin n) → R) :
    ∀ (k : ℕ) (hk : k ≤ n) (X : Finset (Fin n)),
      fastZetaAux k hk f X =
        ∑ Y ∈ X.powerset.filter (fun Y ↦ ∀ i ∈ X, k ≤ i.val → i ∈ Y), f Y := by
  intro k
  induction k with
  | zero =>
    intro hk X
    have hfilt : X.powerset.filter (fun Y ↦ ∀ i ∈ X, 0 ≤ i.val → i ∈ Y) = {X} := by
      ext Y; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 fun i hi ↦ h2 i hi (Nat.zero_le _),
        fun h ↦ h ▸ ⟨Finset.Subset.rfl, fun _ hi _ ↦ hi⟩⟩
    rw [fastZetaAux, hfilt, Finset.sum_singleton]
  | succ k ih =>
    intro hk X
    dsimp only [fastZetaAux]
    rw [powerset_filter_ge_step hk X f]
    split_ifs with hi₀
    · rw [ih (Nat.le_of_lt hk) X, ih (Nat.le_of_lt hk) (X.erase ⟨k, hk⟩)]
    · exact ih (Nat.le_of_lt hk) X

/-- Correctness of fast Yates DP for the zeta transform: `fastZeta n f = zetaTransform f`. -/
theorem fastZeta_eq_zetaTransform (n : ℕ) {R : Type*} [AddCommMonoid R] (f : Finset (Fin n) → R) :
    fastZeta n f = zetaTransform f := by
  ext X
  rw [fastZeta, fastZetaAux_eq f n le_rfl X, zetaTransform_apply]
  congr 1; ext Y
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
  intro _ i _ hi; exact absurd hi (not_le.2 i.isLt)

private lemma fastMoebiusAux_eq {n : ℕ} {R : Type*} [AddCommGroup R] (f : Finset (Fin n) → R) :
    ∀ (k : ℕ) (hk : k ≤ n) (X : Finset (Fin n)),
      fastMoebiusAux k hk f X =
        ∑ Y ∈ X.powerset.filter (fun Y ↦ ∀ i ∈ X, k ≤ i.val → i ∈ Y),
          (-1 : ℤ) ^ (X \ Y).card • f Y := by
  intro k
  induction k with
  | zero =>
    intro hk X
    have hfilt : X.powerset.filter (fun Y ↦ ∀ i ∈ X, 0 ≤ i.val → i ∈ Y) = {X} := by
      ext Y; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 fun i hi ↦ h2 i hi (Nat.zero_le _),
        fun h ↦ h ▸ ⟨Finset.Subset.rfl, fun _ hi _ ↦ hi⟩⟩
    rw [fastMoebiusAux, hfilt, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty,
      pow_zero, one_smul]
  | succ k ih =>
    intro hk X
    let i₀ : Fin n := ⟨k, hk⟩
    have hs := powerset_filter_ge_step hk X (fun Y ↦ (-1 : ℤ) ^ (X \ Y).card • f Y)
    dsimp only at hs
    dsimp only [fastMoebiusAux]
    by_cases hi₀ : i₀ ∈ X
    · rw [ite_eq_left hi₀]
      rw [ite_eq_left hi₀] at hs
      rw [hs, ih (Nat.le_of_lt hk) X, ih (Nat.le_of_lt hk) (X.erase i₀), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hsub : Y ⊆ X.erase i₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hY).1
      have hiY : i₀ ∉ Y := fun hm ↦ (Finset.mem_erase.1 (hsub hm)).1 rfl
      have hsdiff : X \ Y = insert i₀ ((X.erase i₀) \ Y) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hzi : z = i₀
        · subst hzi; simp [hi₀, hiY]
        · simp [hzi]
      have hnotmem : i₀ ∉ (X.erase i₀) \ Y := by simp
      rw [hsdiff, Finset.card_insert_of_notMem hnotmem, pow_succ, mul_neg_one, neg_smul]
    · rw [ite_eq_right hi₀]
      rw [ite_eq_right hi₀] at hs
      rw [hs, ih (Nat.le_of_lt hk) X]

/-- Correctness of fast Yates DP for the Möbius transform:
`fastMoebius n f = moebiusTransform f`. -/
theorem fastMoebius_eq_moebiusTransform (n : ℕ) {R : Type*} [AddCommGroup R]
    (f : Finset (Fin n) → R) :
    fastMoebius n f = moebiusTransform f := by
  ext X
  rw [fastMoebius, fastMoebiusAux_eq f n le_rfl X, moebiusTransform_apply]
  congr 1; ext Y
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
  intro _ i _ hi; exact absurd hi (not_le.2 i.isLt)

/-- Correctness of `fastUnionProduct`: `fastUnionProduct n f g = unionProduct f g`. -/
theorem fastUnionProduct_eq_unionProduct (n : ℕ) {R : Type*} [CommRing R]
    (f g : Finset (Fin n) → R) :
    fastUnionProduct n f g = unionProduct f g := by
  rw [fastUnionProduct, fastZeta_eq_zetaTransform, fastZeta_eq_zetaTransform,
    fastMoebius_eq_moebiusTransform, unionProduct_eq_moebius_mul_zeta]

/-- Exact addition count of `fastZeta n`: number of subsets `X` containing coordinate `i`, summed
over `i : Fin n`. -/
def fastZetaOps (n : ℕ) : ℕ :=
  ∑ i : Fin n, #{X : Finset (Fin n) | i ∈ X}

/-- Exact subtraction count of `fastMoebius n`: number of subsets `X` containing coordinate `i`,
summed over `i : Fin n`. -/
def fastMoebiusOps (n : ℕ) : ℕ :=
  ∑ i : Fin n, #{X : Finset (Fin n) | i ∈ X}

/-- Exact elementary operation count of `fastUnionProduct n`: two `fastZeta` transforms,
`2 ^ n` pointwise products, and one `fastMoebius` transform. -/
def fastUnionProductOps (n : ℕ) : ℕ :=
  2 * fastZetaOps n + Fintype.card (Finset (Fin n)) + fastMoebiusOps n

private lemma card_finset_mem_eq (n : ℕ) (i : Fin n) :
    #{X : Finset (Fin n) | i ∈ X} = 2 ^ (n - 1) := by
  have hbij : #{X : Finset (Fin n) | i ∈ X} = #((Finset.univ.erase i).powerset) := by
    refine Finset.card_bij (fun X _ ↦ X.erase i) ?_ ?_ ?_
    · intro X _; exact Finset.mem_powerset.2 (Finset.erase_subset_erase i (Finset.subset_univ X))
    · intro X₁ h₁ X₂ h₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.1 h₁).2, heq,
        Finset.insert_erase (Finset.mem_filter.1 h₂).2]
    · intro Y hY
      have hni : i ∉ Y := fun hm ↦ (Finset.mem_erase.1 (Finset.mem_powerset.1 hY hm)).1 rfl
      refine ⟨insert i Y, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self i Y⟩, ?_⟩
      exact Finset.erase_insert hni
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- Exact operation count `fastZetaOps n = n * 2 ^ (n - 1)`. -/
theorem fastZetaOps_eq (n : ℕ) : fastZetaOps n = n * 2 ^ (n - 1) := by
  rw [fastZetaOps]; simp_rw [card_finset_mem_eq n]; simp

/-- Exact operation count `fastMoebiusOps n = n * 2 ^ (n - 1)`. -/
theorem fastMoebiusOps_eq (n : ℕ) : fastMoebiusOps n = n * 2 ^ (n - 1) := by
  rw [fastMoebiusOps]; simp_rw [card_finset_mem_eq n]; simp

/-- Exact operation count `fastUnionProductOps n = 3 * n * 2 ^ (n - 1) + 2 ^ n`. -/
theorem fastUnionProductOps_eq (n : ℕ) :
    fastUnionProductOps n = 3 * n * 2 ^ (n - 1) + 2 ^ n := by
  rw [fastUnionProductOps, fastZetaOps_eq, fastMoebiusOps_eq, Fintype.card_finset,
    Fintype.card_fin, Nat.mul_assoc 3 n]
  omega

/-- Complexity bound `fastUnionProductOps n ≤ (3 * n + 1) * 2 ^ n`. -/
theorem fastUnionProductOps_le (n : ℕ) :
    fastUnionProductOps n ≤ (3 * n + 1) * 2 ^ n := by
  rw [fastUnionProductOps_eq, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left (3 * n) (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))) _

/-- **Union Product Algorithm Theorem**: over `Fin n`, `unionProduct f g` is computed exactly by
`fastUnionProduct n f g` in at most `(3 * n + 1) * 2 ^ n = O(n * 2 ^ n)` elementary operations. -/
theorem fast_union_product_theorem (n : ℕ) {R : Type*} [CommRing R] (f g : Finset (Fin n) → R) :
    fastUnionProduct n f g = unionProduct f g ∧
      fastUnionProductOps n ≤ (3 * n + 1) * 2 ^ n :=
  ⟨fastUnionProduct_eq_unionProduct n f g, fastUnionProductOps_le n⟩

end YatesDP

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete witness on `Finset (Fin 3)` over `ℤ` for `fastZeta`, `fastMoebius`,
`fastUnionProduct`, and the operation count `fastUnionProductOps 3 = 44`. -/
theorem fastUnionProduct_fin3_witness :
    let f : Finset (Fin 3) → ℤ := fun S ↦ (S.card : ℤ) + 1
    let g : Finset (Fin 3) → ℤ := fun S ↦ if (0 : Fin 3) ∈ S then 2 else 1
    fastUnionProduct 3 f g = unionProduct f g ∧
      unionProduct f g ∅ = 1 ∧
      unionProduct f g {0} = 8 ∧
      unionProduct f g Finset.univ = 132 ∧
      fastUnionProductOps 3 = 44 := by
  intro f g
  refine ⟨fastUnionProduct_eq_unionProduct 3 f g, ?_, ?_, ?_, by decide⟩
  · decide
  · decide
  · decide

end Witnesses

end Papers.arxiv_2502_00434
