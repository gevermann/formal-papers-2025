module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Optimization.IntegerProgramming.Basic
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Shared Embeddings, Norms, and Symmetric Group Actions

This module defines the ambient spaces (`ℕ →₀ ℝ`, `ℕ →₀ ℤ`, `ℕ → ℝ`, `Fin n → ℝ`, `Fin n → ℤ`),
canonical coordinate embeddings and zero-padding maps, support sizes, $\ell^1$-norms, Hilbert basis
projections, coordinate-sum functionals, and the actions of `Equiv.Perm.finitary ℕ` and
`Equiv.Perm (Fin n)` with their orbits and invariance predicates.

## Main declarations

- `intFinsuppHom`, `embedFinLinear`, `embedFinInt`, `padVecLinear`, `padIntHom`,
  `finsuppToPiLinear`, `truncPi`, `truncFinsupp`, `concatVec`: canonical coordinate embeddings and
  truncations.
- `supportSize`, `localSupportSize`, `localSupportSizeInt`, `vecNorm`, `localVecNorm`,
  `localIntNorm`, `hilbertBasisVec`, `hilbertBasisNorm`, `coordSum`, `coordSumInt`,
  `localCoordSum`, `localCoordSumInt`: support sizes, $\ell^1$-norms, Hilbert bases, and coordinate
  sums.
- `symAct`, `symActInt`, `symActSeq`, `localSymAct`, `localSymActInt`, `embedPerm`, `embedPermPad`,
  `exists_localPerm_of_finitary`, `symOrbit`, `localSymOrbit`, `symOrbitInt`, `localSymOrbitInt`,
  `IsSymInvariant`, `IsLocalSymInvariant`, `IsSymInvariantInt`, `IsLocalSymInvariantInt`:
  finitary and finite symmetric group actions, orbits, and invariance predicates.

## Source correspondence

Corresponds to Section 2.1 and notation in Sections 2.3, 4, and 5 of
`Minkowski-Weyl-and-Gordan_arXiv.tex` (`arXiv:2505.11786v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators

/-! ### Coordinate embeddings, projections, and concatenations -/

section Embeddings

/-- Coordinatewise integer cast `(ℕ →₀ ℤ) →+ (ℕ →₀ ℝ)`. -/
noncomputable def intFinsuppHom : (ℕ →₀ ℤ) →+ (ℕ →₀ ℝ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)

/-- Definitional unfolding of `intFinsuppHom`. -/
lemma intFinsuppHom_def :
    intFinsuppHom = Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) := by
  rfl

@[simp]
lemma intFinsuppHom_apply (u : ℕ →₀ ℤ) (i : ℕ) :
    intFinsuppHom u i = (u i : ℝ) := by
  rfl

@[simp]
lemma intFinsuppHom_single (i : ℕ) (a : ℤ) :
    intFinsuppHom (Finsupp.single i a) = Finsupp.single i (a : ℝ) := by
  ext j
  simp only [intFinsuppHom_apply, Finsupp.single_apply]
  split_ifs <;> simp

lemma intFinsuppHom_injective : Function.Injective intFinsuppHom := by
  intro u v huv
  ext i
  exact Int.cast_injective (DFunLike.congr_fun huv i)

private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hmem _ => simp [Finset.sum_insert hmem]

/-- Standard basis linear embedding `(Fin n → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)` extending by zeros. -/
noncomputable def embedFinLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun x := ∑ i : Fin n, Finsupp.single (i : ℕ) (x i)
  map_add' x y := by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.smul_single]

/-- Definitional unfolding of `embedFinLinear`. -/
lemma embedFinLinear_def (n : ℕ) (x : Fin n → ℝ) :
    embedFinLinear n x = ∑ i : Fin n, Finsupp.single (i : ℕ) (x i) := by
  rfl

@[simp]
lemma embedFinLinear_apply {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    embedFinLinear n x k = if hk : k < n then x ⟨k, hk⟩ else 0 := by
  classical
  rw [embedFinLinear_def, finsupp_sum_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : (b : ℕ) ≠ k := fun h ↦ hb (Fin.ext h)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (b : ℕ) ≠ k := fun h ↦ hk (h ▸ b.isLt)
    simp [hne]

lemma embedFinLinear_apply_lt {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    embedFinLinear n x k = x ⟨k, hk⟩ := by
  simp [hk]

lemma embedFinLinear_apply_ge {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    embedFinLinear n x k = 0 := by
  simp [not_lt_of_ge hk]

@[simp]
lemma embedFinLinear_single {n : ℕ} (i : Fin n) (a : ℝ) :
    embedFinLinear n (Pi.single i a) = Finsupp.single (i : ℕ) a := by
  classical
  ext k
  by_cases hk : k < n
  · by_cases hik : (i : ℕ) = k
    · have hfin : (⟨k, hk⟩ : Fin n) = i := Fin.ext hik.symm
      simp [hk, hik, hfin]
    · have hfin : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ hik (congrArg Fin.val h.symm)
      simp [hk, hik, hfin]
  · have hik : (i : ℕ) ≠ k := fun h ↦ hk (h ▸ i.isLt)
    simp [hk, hik]

lemma embedFinLinear_injective (n : ℕ) : Function.Injective (embedFinLinear n) := by
  intro x y hxy
  ext i
  simpa [embedFinLinear_apply_lt _ i.isLt] using DFunLike.congr_fun hxy (i : ℕ)

/-- Standard integer lattice embedding `(Fin n → ℤ) →+ (ℕ →₀ ℤ)`. -/
noncomputable def embedFinInt (n : ℕ) : (Fin n → ℤ) →+ (ℕ →₀ ℤ) where
  toFun x := ∑ i : Fin n, Finsupp.single (i : ℕ) (x i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]

/-- Definitional unfolding of `embedFinInt`. -/
lemma embedFinInt_def (n : ℕ) (x : Fin n → ℤ) :
    embedFinInt n x = ∑ i : Fin n, Finsupp.single (i : ℕ) (x i) := by
  rfl

@[simp]
lemma embedFinInt_apply {n : ℕ} (x : Fin n → ℤ) (k : ℕ) :
    embedFinInt n x k = if hk : k < n then x ⟨k, hk⟩ else 0 := by
  classical
  rw [embedFinInt_def, finsupp_sum_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : (b : ℕ) ≠ k := fun h ↦ hb (Fin.ext h)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (b : ℕ) ≠ k := fun h ↦ hk (h ▸ b.isLt)
    simp [hne]

lemma embedFinInt_apply_lt {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    embedFinInt n x k = x ⟨k, hk⟩ := by
  simp [hk]

lemma embedFinInt_apply_ge {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (hk : n ≤ k) :
    embedFinInt n x k = 0 := by
  simp [not_lt_of_ge hk]

@[simp]
lemma embedFinInt_single {n : ℕ} (i : Fin n) (a : ℤ) :
    embedFinInt n (Pi.single i a) = Finsupp.single (i : ℕ) a := by
  classical
  ext k
  by_cases hk : k < n
  · by_cases hik : (i : ℕ) = k
    · have hfin : (⟨k, hk⟩ : Fin n) = i := Fin.ext hik.symm
      simp [hk, hik, hfin]
    · have hfin : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ hik (congrArg Fin.val h.symm)
      simp [hk, hik, hfin]
  · have hik : (i : ℕ) ≠ k := fun h ↦ hk (h ▸ i.isLt)
    simp [hk, hik]

lemma embedFinInt_injective (n : ℕ) : Function.Injective (embedFinInt n) := by
  intro x y hxy
  ext i
  simpa [embedFinInt_apply_lt _ i.isLt] using DFunLike.congr_fun hxy (i : ℕ)

@[simp]
lemma intFinsuppHom_embedFinInt {n : ℕ} (x : Fin n → ℤ) :
    intFinsuppHom (embedFinInt n x) = embedFinLinear n (Pi.intCastAddMonoidHom (Fin n) x) := by
  ext k
  simp only [intFinsuppHom_apply, embedFinInt_apply, embedFinLinear_apply]
  split_ifs <;> simp

/-- Linear zero-padding map `(Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` for `m ≤ n`. -/
def padVecLinear {m n : ℕ} (_ : m ≤ n) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0
  map_add' x y := by
    ext i
    by_cases hi : (i : ℕ) < m <;> simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : (i : ℕ) < m <;> simp [hi]

/-- Definitional unfolding of `padVecLinear`. -/
lemma padVecLinear_def {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) :
    padVecLinear hmn x = fun i : Fin n ↦ if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0 := by
  rfl

@[simp]
lemma padVecLinear_apply {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) (i : Fin n) :
    padVecLinear hmn x i = if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0 := by
  rfl

lemma padVecLinear_apply_lt {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) {i : Fin n}
    (hi : (i : ℕ) < m) :
    padVecLinear hmn x i = x ⟨i, hi⟩ := by
  simp [hi]

lemma padVecLinear_apply_ge {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) {i : Fin n}
    (hi : m ≤ (i : ℕ)) :
    padVecLinear hmn x i = 0 := by
  simp [not_lt_of_ge hi]

@[simp]
lemma padVecLinear_refl {n : ℕ} (x : Fin n → ℝ) :
    padVecLinear (le_refl n) x = x := by
  ext i
  simp [i.isLt]

lemma padVecLinear_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (x : Fin k → ℝ) :
    padVecLinear hmn (padVecLinear hkm x) = padVecLinear (hkm.trans hmn) x := by
  ext i
  by_cases hi1 : (i : ℕ) < k
  · have hi2 : (i : ℕ) < m := lt_of_lt_of_le hi1 hkm
    simp [hi1, hi2]
  · by_cases hi2 : (i : ℕ) < m <;> simp [hi1, hi2]

lemma padVecLinear_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (padVecLinear hmn) := by
  intro x y hxy
  ext i
  have h1 := congr_fun hxy ⟨i, lt_of_lt_of_le i.isLt hmn⟩
  simpa [i.isLt] using h1

@[simp]
lemma embedFinLinear_padVecLinear {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) :
    embedFinLinear n (padVecLinear hmn x) = embedFinLinear m x := by
  ext k
  simp only [embedFinLinear_apply, padVecLinear_apply]
  split_ifs with hkn hkm hkm2
  · rfl
  · rfl
  · exact (hkn (lt_of_lt_of_le hkm2 hmn)).elim
  · rfl

@[simp]
lemma padVecLinear_single {m n : ℕ} (hmn : m ≤ n) (i : Fin m) (a : ℝ) :
    padVecLinear hmn (Pi.single i a) = Pi.single (Fin.castLE hmn i) a := by
  classical
  ext j
  by_cases hj : (j : ℕ) < m
  · simp [hj, Pi.single_apply, Fin.ext_iff]
  · have hne : j ≠ Fin.castLE hmn i := fun h ↦ hj (by simp [h])
    simp [hj, hne]

/-- Additive zero-padding homomorphism `(Fin m → ℤ) →+ (Fin n → ℤ)` for `m ≤ n`. -/
def padIntHom {m n : ℕ} (_ : m ≤ n) : (Fin m → ℤ) →+ (Fin n → ℤ) where
  toFun x i := if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0
  map_zero' := by ext i; split_ifs <;> rfl
  map_add' x y := by
    ext i
    by_cases hi : (i : ℕ) < m <;> simp [hi]

/-- Definitional unfolding of `padIntHom`. -/
lemma padIntHom_def {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℤ) :
    padIntHom hmn x = fun i : Fin n ↦ if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0 := by
  rfl

@[simp]
lemma padIntHom_apply {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℤ) (i : Fin n) :
    padIntHom hmn x i = if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0 := by
  rfl

lemma padIntHom_apply_lt {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℤ) {i : Fin n}
    (hi : (i : ℕ) < m) :
    padIntHom hmn x i = x ⟨i, hi⟩ := by
  simp [hi]

lemma padIntHom_apply_ge {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℤ) {i : Fin n}
    (hi : m ≤ (i : ℕ)) :
    padIntHom hmn x i = 0 := by
  simp [not_lt_of_ge hi]

@[simp]
lemma padIntHom_refl {n : ℕ} (x : Fin n → ℤ) :
    padIntHom (le_refl n) x = x := by
  ext i
  simp [i.isLt]

lemma padIntHom_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (x : Fin k → ℤ) :
    padIntHom hmn (padIntHom hkm x) = padIntHom (hkm.trans hmn) x := by
  ext i
  by_cases hi1 : (i : ℕ) < k
  · have hi2 : (i : ℕ) < m := lt_of_lt_of_le hi1 hkm
    simp [hi1, hi2]
  · by_cases hi2 : (i : ℕ) < m <;> simp [hi1, hi2]

lemma padIntHom_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (padIntHom hmn) := by
  intro x y hxy
  ext i
  have h1 := congr_fun hxy ⟨i, lt_of_lt_of_le i.isLt hmn⟩
  simpa [i.isLt] using h1

@[simp]
lemma embedFinInt_padIntHom {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℤ) :
    embedFinInt n (padIntHom hmn x) = embedFinInt m x := by
  ext k
  simp only [embedFinInt_apply, padIntHom_apply]
  split_ifs with hkn hkm hkm2
  · rfl
  · rfl
  · exact (hkn (lt_of_lt_of_le hkm2 hmn)).elim
  · rfl

@[simp]
lemma piIntCast_padIntHom {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℤ) :
    Pi.intCastAddMonoidHom (Fin n) (padIntHom hmn x) =
      padVecLinear hmn (Pi.intCastAddMonoidHom (Fin m) x) := by
  ext i
  simp only [Pi.intCastAddMonoidHom_apply, padIntHom_apply, padVecLinear_apply]
  split_ifs <;> simp

/-- Inclusion of `ℕ →₀ ℝ` into `ℕ → ℝ` as an `ℝ`-linear map. -/
def finsuppToPiLinear : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun u i := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma finsuppToPiLinear_apply (u : ℕ →₀ ℝ) (i : ℕ) :
    finsuppToPiLinear u i = u i := by
  rfl

lemma finsuppToPiLinear_injective : Function.Injective finsuppToPiLinear := by
  intro u v huv
  ext i
  exact congr_fun huv i

/-- Truncation of a sequence `v : ℕ → ℝ` to its first `n` coordinates. -/
def truncPi (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma truncPi_apply {n : ℕ} (v : ℕ → ℝ) (i : Fin n) :
    truncPi n v i = v i := by
  rfl

/-- Truncation of `u : ℕ →₀ ℝ` to its first `n` coordinates. -/
def truncFinsupp (n : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u i := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma truncFinsupp_apply {n : ℕ} (u : ℕ →₀ ℝ) (i : Fin n) :
    truncFinsupp n u i = u i := by
  rfl

/-- Concatenation `(u, v) ∈ ℝ^ℕ` of `u : Fin n → ℝ` and `v : ℕ → ℝ`. -/
def concatVec {n : ℕ} (u : Fin n → ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun i ↦ if hi : i < n then u ⟨i, hi⟩ else v (i - n)

/-- Definitional unfolding of `concatVec`. -/
lemma concatVec_def {n : ℕ} (u : Fin n → ℝ) (v : ℕ → ℝ) :
    concatVec u v = fun i ↦ if hi : i < n then u ⟨i, hi⟩ else v (i - n) := by
  rfl

@[simp]
lemma concatVec_apply_lt {n : ℕ} (u : Fin n → ℝ) (v : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    concatVec u v i = u ⟨i, hi⟩ := by
  simp [concatVec_def, hi]

@[simp]
lemma concatVec_apply_ge {n : ℕ} (u : Fin n → ℝ) (v : ℕ → ℝ) {i : ℕ} (hi : n ≤ i) :
    concatVec u v i = v (i - n) := by
  simp [concatVec_def, not_lt_of_ge hi]

end Embeddings

/-! ### Support sizes, norms, Hilbert bases, and coordinate sums -/

section NormsAndSupport

/-- Support size `|supp(u)|` of `u : ℕ →₀ ℝ`. -/
def supportSize (u : ℕ →₀ ℝ) : ℕ :=
  u.support.card

lemma supportSize_def (u : ℕ →₀ ℝ) : supportSize u = u.support.card := by
  rfl

/-- Support size `|supp(u)|` of `u : ℕ →₀ ℤ`. -/
def supportSizeInt (u : ℕ →₀ ℤ) : ℕ :=
  u.support.card

lemma supportSizeInt_def (u : ℕ →₀ ℤ) : supportSizeInt u = u.support.card := by
  rfl

/-- Support size `|{i : Fin n | u i ≠ 0}|` of `u : Fin n → ℝ`. -/
noncomputable def localSupportSize {n : ℕ} (u : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card

lemma localSupportSize_def {n : ℕ} (u : Fin n → ℝ) :
    localSupportSize u =
      (by classical exact (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card) := by
  rfl

/-- Support size `|{i : Fin n | u i ≠ 0}|` of `u : Fin n → ℤ`. -/
noncomputable def localSupportSizeInt {n : ℕ} (u : Fin n → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card

lemma localSupportSizeInt_def {n : ℕ} (u : Fin n → ℤ) :
    localSupportSizeInt u =
      (by classical exact (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card) := by
  rfl

@[simp]
lemma localSupportSize_zero (n : ℕ) : localSupportSize (0 : Fin n → ℝ) = 0 := by
  classical
  simp [localSupportSize]

@[simp]
lemma localSupportSize_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) :
    localSupportSize u = 0 ↔ u = 0 := by
  classical
  simp only [localSupportSize, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    ne_eq, not_not, true_implies]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

lemma localSupportSize_le {n : ℕ} (u : Fin n → ℝ) : localSupportSize u ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

lemma localSupportSize_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (u : Fin n → ℝ) :
    localSupportSize (c • u) = localSupportSize u := by
  classical
  simp [localSupportSize, hc]

@[simp]
lemma localSupportSize_neg {n : ℕ} (u : Fin n → ℝ) :
    localSupportSize (-u) = localSupportSize u := by
  classical
  simp [localSupportSize]

@[simp]
lemma supportSize_embedFinLinear {n : ℕ} (u : Fin n → ℝ) :
    supportSize (embedFinLinear n u) = localSupportSize u := by
  classical
  symm
  rw [localSupportSize_def, supportSize_def]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finsupp.mem_support_iff.mpr (by simpa [embedFinLinear_apply] using hi)
  · intro i _ j _ h
    exact Fin.ext h
  · intro k hk
    have hknz : embedFinLinear n u k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hlt : k < n := by
      by_contra hge
      exact hknz (embedFinLinear_apply_ge u (not_lt.mp hge))
    refine ⟨⟨k, hlt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [embedFinLinear_apply_lt u hlt] using hknz

@[simp]
lemma localSupportSize_padVecLinear {m n : ℕ} (hmn : m ≤ n) (u : Fin m → ℝ) :
    localSupportSize (padVecLinear hmn u) = localSupportSize u := by
  rw [← supportSize_embedFinLinear, ← supportSize_embedFinLinear, embedFinLinear_padVecLinear]

@[simp]
lemma localSupportSize_intCast {n : ℕ} (u : Fin n → ℤ) :
    localSupportSize (Pi.intCastAddMonoidHom (Fin n) u) = localSupportSizeInt u := by
  classical
  simp [localSupportSize, localSupportSizeInt]

@[simp]
lemma localSupportSizeInt_padIntHom {m n : ℕ} (hmn : m ≤ n) (u : Fin m → ℤ) :
    localSupportSizeInt (padIntHom hmn u) = localSupportSizeInt u := by
  rw [← localSupportSize_intCast, piIntCast_padIntHom, localSupportSize_padVecLinear,
    localSupportSize_intCast]

/-- The $\ell^1$-norm `‖u‖ = ∑ i, |u i|` of `u : ℕ →₀ ℝ`. -/
noncomputable def vecNorm (u : ℕ →₀ ℝ) : ℝ :=
  ∑ i ∈ u.support, |u i|

lemma vecNorm_def (u : ℕ →₀ ℝ) : vecNorm u = ∑ i ∈ u.support, |u i| := by
  rfl

/-- Local $\ell^1$-norm `‖u‖ = ∑ i, |u i|` on `Fin n → ℝ`. -/
noncomputable def localVecNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |u i|

lemma localVecNorm_def {n : ℕ} (u : Fin n → ℝ) : localVecNorm u = ∑ i : Fin n, |u i| := by
  rfl

/-- Integer $\ell^1$-norm `‖u‖ = ∑ i, |u i|` on `Fin n → ℤ`. -/
def localIntNorm {n : ℕ} (u : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (u i).natAbs

lemma localIntNorm_def {n : ℕ} (u : Fin n → ℤ) :
    localIntNorm u = ∑ i : Fin n, (u i).natAbs := by
  rfl

lemma localSupportSizeInt_le_localIntNorm {n : ℕ} (u : Fin n → ℤ) :
    localSupportSizeInt u ≤ localIntNorm u := by
  classical
  rw [localSupportSizeInt_def, localIntNorm_def, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact Int.natAbs_pos.mpr hi
  · exact Nat.zero_le _

@[simp]
lemma localIntNorm_padIntHom {m n : ℕ} (hmn : m ≤ n) (u : Fin m → ℤ) :
    localIntNorm (padIntHom hmn u) = localIntNorm u := by
  classical
  rw [localIntNorm_def, localIntNorm_def]
  have hn : m + (n - m) = n := Nat.add_sub_of_le hmn
  have hcast : (∑ i : Fin n, (padIntHom hmn u i).natAbs) =
      ∑ i : Fin (m + (n - m)), (padIntHom hmn u (Fin.cast hn i)).natAbs := by
    refine Fintype.sum_equiv (finCongr hn).symm _ _ fun i ↦ ?_
    simp
  rw [hcast, Fin.sum_univ_add]
  have hleft : (∑ i : Fin m, (padIntHom hmn u (Fin.cast hn (Fin.castAdd (n - m) i))).natAbs) =
      ∑ i : Fin m, (u i).natAbs := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((Fin.cast hn (Fin.castAdd (n - m) i) : Fin n) : ℕ) < m := by
      simp
    rw [padIntHom_apply_lt hmn u hi]
    rfl
  have hright : (∑ j : Fin (n - m),
      (padIntHom hmn u (Fin.cast hn (Fin.natAdd m j))).natAbs) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : m ≤ ((Fin.cast hn (Fin.natAdd m j) : Fin n) : ℕ) := by simp
    rw [padIntHom_apply_ge hmn u hj, Int.natAbs_zero]
  rw [hleft, hright, add_zero]

/-- The vectors of the Hilbert basis of `M : AddSubmonoid (Fin n → ℤ)` viewed in `Fin n → ℤ`. -/
noncomputable def hilbertBasisVec {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] : Finset (Fin n → ℤ) :=
  (AffineAddMonoid.hilbertBasis M).map ⟨Subtype.val, Subtype.val_injective⟩

lemma hilbertBasisVec_def {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] :
    hilbertBasisVec M =
      (AffineAddMonoid.hilbertBasis M).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

@[simp]
lemma mem_hilbertBasisVec_iff {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] {x : Fin n → ℤ} :
    x ∈ hilbertBasisVec M ↔ ∃ hx : x ∈ M, AddIrreducible (⟨x, hx⟩ : M) := by
  rw [hilbertBasisVec_def]
  simp only [Finset.mem_map, AffineAddMonoid.mem_hilbertBasis_iff, Function.Embedding.coeFn_mk,
    Subtype.exists]
  constructor
  · rintro ⟨a, ha, hirr, rfl⟩
    exact ⟨ha, hirr⟩
  · rintro ⟨hx, hirr⟩
    exact ⟨x, hx, hirr, rfl⟩

lemma hilbertBasisVec_subset {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] :
    (hilbertBasisVec M : Set (Fin n → ℤ)) ⊆ M := by
  intro x hx
  exact ((mem_hilbertBasisVec_iff M).mp hx).1

/-- Maximum $\ell^1$-norm of elements of the Hilbert basis of a positive affine monoid `M`. -/
noncomputable def hilbertBasisNorm {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] : ℕ :=
  (hilbertBasisVec M).sup localIntNorm

lemma hilbertBasisNorm_def {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] :
    hilbertBasisNorm M = (hilbertBasisVec M).sup localIntNorm := by
  rfl

lemma localIntNorm_le_hilbertBasisNorm {n : ℕ} (M : AddSubmonoid (Fin n → ℤ))
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] {x : Fin n → ℤ} (hx : x ∈ hilbertBasisVec M) :
    localIntNorm x ≤ hilbertBasisNorm M :=
  Finset.le_sup hx

/-- Coordinate sum `s(u) = ∑ i, u i` on `ℕ →₀ ℝ`. -/
noncomputable def coordSum : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _ ↦ LinearMap.id

lemma coordSum_def (u : ℕ →₀ ℝ) : coordSum u = u.sum fun _ c ↦ c := by
  rfl

lemma coordSum_apply (u : ℕ →₀ ℝ) : coordSum u = ∑ i ∈ u.support, u i := by
  rfl

@[simp]
lemma coordSum_single (i : ℕ) (a : ℝ) : coordSum (Finsupp.single i a) = a := by
  rw [coordSum_def, Finsupp.sum_single_index]
  rfl

/-- Coordinate sum `s(u) = ∑ i, u i` on `ℕ →₀ ℤ`. -/
noncomputable def coordSumInt : (ℕ →₀ ℤ) →+ ℤ where
  toFun u := u.sum fun _ c ↦ c
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

lemma coordSumInt_def (u : ℕ →₀ ℤ) : coordSumInt u = u.sum fun _ c ↦ c := by
  rfl

lemma coordSumInt_apply (u : ℕ →₀ ℤ) : coordSumInt u = ∑ i ∈ u.support, u i := by
  rfl

@[simp]
lemma intCast_coordSumInt (u : ℕ →₀ ℤ) : (coordSumInt u : ℝ) = coordSum (intFinsuppHom u) := by
  simp only [coordSumInt_apply, coordSum_apply, Int.cast_sum]
  refine Finset.sum_subset ?_ fun i _ hi ↦ ?_
  · intro i hi
    exact Finsupp.mem_support_iff.mpr (by simpa [Finsupp.mem_support_iff] using hi)
  · have hzero : u i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hzero]

/-- Local coordinate sum `s(u) = ∑ i : Fin n, u i` on `Fin n → ℝ`. -/
def localCoordSum (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i : Fin n, u i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c u := by simp [Finset.mul_sum]

lemma localCoordSum_apply {n : ℕ} (u : Fin n → ℝ) :
    localCoordSum n u = ∑ i : Fin n, u i := by
  rfl

@[simp]
lemma coordSum_embedFinLinear {n : ℕ} (u : Fin n → ℝ) :
    coordSum (embedFinLinear n u) = localCoordSum n u := by
  simp only [embedFinLinear_def, map_sum, coordSum_single, localCoordSum_apply]

/-- Local integer coordinate sum `s(u) = ∑ i : Fin n, u i` on `Fin n → ℤ`. -/
def localCoordSumInt (n : ℕ) : (Fin n → ℤ) →+ ℤ where
  toFun u := ∑ i : Fin n, u i
  map_zero' := by simp
  map_add' _ _ := Finset.sum_add_distrib

@[simp]
lemma localCoordSumInt_apply {n : ℕ} (u : Fin n → ℤ) :
    localCoordSumInt n u = ∑ i : Fin n, u i := by
  rfl

@[simp]
lemma coordSumInt_embedFinInt {n : ℕ} (u : Fin n → ℤ) :
    coordSumInt (embedFinInt n u) = localCoordSumInt n u := by
  classical
  simp only [embedFinInt_def, map_sum, coordSumInt_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : u i = 0 <;> simp [hi]

end NormsAndSupport

/-! ### Symmetric group actions and invariant sets -/

section SymActions

/-- Coordinate permutation action of `Equiv.Perm.finitary ℕ` on `ℕ →₀ ℝ`:
`(σ u) i = u (σ⁻¹ i)`. -/
noncomputable def symAct (σ : Equiv.Perm.finitary ℕ) : (ℕ →₀ ℝ) ≃ₗ[ℝ] (ℕ →₀ ℝ) where
  toAddEquiv := Finsupp.domCongr (σ : Equiv.Perm ℕ)
  map_smul' c u := by
    ext i
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

lemma symAct_def (σ : Equiv.Perm.finitary ℕ) :
    (symAct σ).toAddEquiv = Finsupp.domCongr (σ : Equiv.Perm ℕ) := by
  rfl

@[simp]
lemma symAct_apply (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℝ) (i : ℕ) :
    symAct σ u i = u ((σ : Equiv.Perm ℕ).symm i) := by
  simp [symAct, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
lemma symAct_single (σ : Equiv.Perm.finitary ℕ) (i : ℕ) (a : ℝ) :
    symAct σ (Finsupp.single i a) = Finsupp.single ((σ : Equiv.Perm ℕ) i) a := by
  ext j
  simp only [symAct_apply, Finsupp.single_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

@[simp]
lemma symAct_one (u : ℕ →₀ ℝ) : symAct (1 : Equiv.Perm.finitary ℕ) u = u := by
  ext i
  simp [symAct_apply, ← Equiv.Perm.inv_def]

lemma symAct_mul (σ τ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℝ) :
    symAct (σ * τ) u = symAct σ (symAct τ u) := by
  ext i
  simp [symAct_apply, Subgroup.coe_mul, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
lemma symAct_symm (σ : Equiv.Perm.finitary ℕ) : (symAct σ).symm = symAct σ⁻¹ := by
  refine LinearEquiv.ext fun u ↦ ?_
  rw [LinearEquiv.symm_apply_eq, ← symAct_mul, mul_inv_cancel, symAct_one]

@[simp]
lemma coordSum_symAct (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℝ) :
    coordSum (symAct σ u) = coordSum u := by
  rw [coordSum_def, coordSum_def]
  change (Finsupp.equivMapDomain (σ : Equiv.Perm ℕ) u).sum (fun _ c ↦ c) = u.sum (fun _ c ↦ c)
  exact Finsupp.sum_equivMapDomain _ _ _

@[simp]
lemma supportSize_symAct (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℝ) :
    supportSize (symAct σ u) = supportSize u := by
  classical
  rw [supportSize_def, supportSize_def]
  refine Finset.card_bij (fun i _ ↦ (σ : Equiv.Perm ℕ).symm i) ?_ ?_ ?_
  · intro i hi
    simpa [symAct_apply] using hi
  · intro i _ j _ h
    exact (σ : Equiv.Perm ℕ).symm.injective h
  · intro j hj
    exact ⟨(σ : Equiv.Perm ℕ) j, by simpa [symAct_apply] using hj, by simp⟩

/-- Coordinate permutation action of `Equiv.Perm.finitary ℕ` on `ℕ →₀ ℤ`. -/
noncomputable def symActInt (σ : Equiv.Perm.finitary ℕ) : (ℕ →₀ ℤ) ≃+ (ℕ →₀ ℤ) :=
  Finsupp.domCongr (σ : Equiv.Perm ℕ)

lemma symActInt_def (σ : Equiv.Perm.finitary ℕ) :
    symActInt σ = Finsupp.domCongr (σ : Equiv.Perm ℕ) := by
  rfl

@[simp]
lemma symActInt_apply (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℤ) (i : ℕ) :
    symActInt σ u i = u ((σ : Equiv.Perm ℕ).symm i) := by
  simp [symActInt, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
lemma symActInt_single (σ : Equiv.Perm.finitary ℕ) (i : ℕ) (a : ℤ) :
    symActInt σ (Finsupp.single i a) = Finsupp.single ((σ : Equiv.Perm ℕ) i) a := by
  ext j
  simp only [symActInt_apply, Finsupp.single_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

@[simp]
lemma symActInt_one (u : ℕ →₀ ℤ) : symActInt (1 : Equiv.Perm.finitary ℕ) u = u := by
  ext i
  simp [symActInt_apply, ← Equiv.Perm.inv_def]

lemma symActInt_mul (σ τ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℤ) :
    symActInt (σ * τ) u = symActInt σ (symActInt τ u) := by
  ext i
  simp [symActInt_apply, Subgroup.coe_mul, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
lemma symActInt_symm (σ : Equiv.Perm.finitary ℕ) : (symActInt σ).symm = symActInt σ⁻¹ := by
  ext u i
  simp [symActInt, ← Equiv.Perm.inv_def]

@[simp]
lemma intFinsuppHom_symActInt (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℤ) :
    intFinsuppHom (symActInt σ u) = symAct σ (intFinsuppHom u) := by
  ext i
  simp

/-- Coordinate permutation action of `Equiv.Perm.finitary ℕ` on `ℕ → ℝ`. -/
def symActSeq (σ : Equiv.Perm.finitary ℕ) : (ℕ → ℝ) ≃ₗ[ℝ] (ℕ → ℝ) where
  toFun v i := v ((σ : Equiv.Perm ℕ).symm i)
  invFun v i := v ((σ : Equiv.Perm ℕ) i)
  left_inv v := funext fun i ↦ by simp
  right_inv v := funext fun i ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma symActSeq_apply (σ : Equiv.Perm.finitary ℕ) (v : ℕ → ℝ) (i : ℕ) :
    symActSeq σ v i = v ((σ : Equiv.Perm ℕ).symm i) := by
  rfl

@[simp]
lemma symActSeq_finsupp (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℝ) :
    symActSeq σ (finsuppToPiLinear u) = finsuppToPiLinear (symAct σ u) := by
  ext i
  simp

/-- Local coordinate permutation action of `Equiv.Perm (Fin n)` on `Fin n → ℝ`. -/
def localSymAct (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := funext fun i ↦ by simp
  right_inv x := funext fun i ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma localSymAct_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    localSymAct n σ x i = x (σ.symm i) := by
  rfl

@[simp]
lemma localSymAct_one {n : ℕ} (x : Fin n → ℝ) : localSymAct n 1 x = x := by
  ext i
  simp [localSymAct_apply, ← Equiv.Perm.inv_def]

lemma localSymAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    localSymAct n (σ * τ) x = localSymAct n σ (localSymAct n τ x) := by
  ext i
  simp [localSymAct_apply, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
lemma localSymAct_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (localSymAct n σ).symm = localSymAct n σ⁻¹ := by
  rfl

@[simp]
lemma localSymAct_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (a : ℝ) :
    localSymAct n σ (Pi.single i a) = Pi.single (σ i) a := by
  classical
  ext j
  simp [Pi.single_apply, Equiv.symm_apply_eq]

@[simp]
lemma localCoordSum_localSymAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    localCoordSum n (localSymAct n σ x) = localCoordSum n x := by
  simp only [localCoordSum_apply, localSymAct_apply]
  exact Equiv.sum_comp σ.symm x

@[simp]
lemma localSupportSize_localSymAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    localSupportSize (localSymAct n σ x) = localSupportSize x := by
  classical
  simp only [localSupportSize_def]
  refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
  · intro i hi
    simpa [localSymAct_apply] using hi
  · intro i _ j _ h
    exact σ.symm.injective h
  · intro j hj
    exact ⟨σ j, by simpa [localSymAct_apply] using hj, by simp⟩

@[simp]
lemma localVecNorm_localSymAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    localVecNorm (localSymAct n σ x) = localVecNorm x := by
  simp only [localVecNorm_def, localSymAct_apply]
  exact Equiv.sum_comp σ.symm fun i ↦ |x i|

/-- Local coordinate permutation action of `Equiv.Perm (Fin n)` on `Fin n → ℤ`. -/
def localSymActInt (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := funext fun i ↦ by simp
  right_inv x := funext fun i ↦ by simp
  map_add' _ _ := rfl

@[simp]
lemma localSymActInt_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    localSymActInt n σ x i = x (σ.symm i) := by
  rfl

@[simp]
lemma localSymActInt_one {n : ℕ} (x : Fin n → ℤ) : localSymActInt n 1 x = x := by
  ext i
  simp [localSymActInt_apply, ← Equiv.Perm.inv_def]

lemma localSymActInt_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) :
    localSymActInt n (σ * τ) x = localSymActInt n σ (localSymActInt n τ x) := by
  ext i
  simp [localSymActInt_apply, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
lemma localSymActInt_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (localSymActInt n σ).symm = localSymActInt n σ⁻¹ := by
  rfl

@[simp]
lemma localSymActInt_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (a : ℤ) :
    localSymActInt n σ (Pi.single i a) = Pi.single (σ i) a := by
  classical
  ext j
  simp [Pi.single_apply, Equiv.symm_apply_eq]

@[simp]
lemma piIntCast_localSymActInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) :
    Pi.intCastAddMonoidHom (Fin n) (localSymActInt n σ x) =
      localSymAct n σ (Pi.intCastAddMonoidHom (Fin n) x) := by
  ext i
  simp

@[simp]
lemma localIntNorm_localSymActInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) :
    localIntNorm (localSymActInt n σ x) = localIntNorm x := by
  simp only [localIntNorm_def, localSymActInt_apply]
  exact Equiv.sum_comp σ.symm fun i ↦ (x i).natAbs

/-- Embedding `Equiv.Perm (Fin n) →* Equiv.Perm.finitary ℕ` fixing all indices `≥ n`. -/
noncomputable def embedPerm (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm.finitary ℕ where
  toFun σ := ⟨Equiv.Perm.viaFintypeEmbedding σ Fin.valEmbedding,
    Equiv.Perm.mem_finitary.mpr
      (TauCeti.finite_compl_fixedBy_of_eventually_eq_self ⟨n, fun k hk ↦ by
        refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ Fin.valEmbedding ?_
        rintro ⟨j, rfl⟩
        exact j.isLt.not_ge hk⟩)⟩
  map_one' := by
    apply Subtype.ext
    ext k
    by_cases hk : k < n
    · simpa using Equiv.Perm.viaFintypeEmbedding_apply_image
        (1 : Equiv.Perm (Fin n)) Fin.valEmbedding ⟨k, hk⟩
    · refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
        (1 : Equiv.Perm (Fin n)) Fin.valEmbedding ?_
      rintro ⟨j, rfl⟩
      exact hk j.isLt
  map_mul' σ τ := by
    apply Subtype.ext
    ext k
    by_cases hk : k < n
    · have h1 := Equiv.Perm.viaFintypeEmbedding_apply_image
        (σ * τ) Fin.valEmbedding ⟨k, hk⟩
      have h2 := Equiv.Perm.viaFintypeEmbedding_apply_image
        τ Fin.valEmbedding ⟨k, hk⟩
      have h3 := Equiv.Perm.viaFintypeEmbedding_apply_image
        σ Fin.valEmbedding (τ ⟨k, hk⟩)
      change (Equiv.Perm.viaFintypeEmbedding (σ * τ) Fin.valEmbedding) k =
        (Equiv.Perm.viaFintypeEmbedding σ Fin.valEmbedding)
          ((Equiv.Perm.viaFintypeEmbedding τ Fin.valEmbedding) k)
      change (Equiv.Perm.viaFintypeEmbedding (σ * τ) Fin.valEmbedding)
        (Fin.valEmbedding ⟨k, hk⟩) = _
      rw [h1]
      change Fin.valEmbedding (σ (τ ⟨k, hk⟩)) = _
      rw [← h3]
      congr 1
      exact h2.symm
    · have hf (π : Equiv.Perm (Fin n)) :
          Equiv.Perm.viaFintypeEmbedding π Fin.valEmbedding k = k := by
        refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range π Fin.valEmbedding ?_
        rintro ⟨j, rfl⟩
        exact hk j.isLt
      change Equiv.Perm.viaFintypeEmbedding (σ * τ) Fin.valEmbedding k =
        Equiv.Perm.viaFintypeEmbedding σ Fin.valEmbedding
          (Equiv.Perm.viaFintypeEmbedding τ Fin.valEmbedding k)
      rw [hf (σ * τ), hf τ, hf σ]

lemma embedPerm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    ((embedPerm n σ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) k = σ ⟨k, hk⟩ :=
  Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.valEmbedding ⟨k, hk⟩

lemma embedPerm_apply_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : n ≤ k) :
    ((embedPerm n σ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) k = k := by
  refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ Fin.valEmbedding ?_
  rintro ⟨j, rfl⟩
  exact j.isLt.not_ge hk

@[simp]
lemma symAct_embedPerm_embedFinLinear {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    symAct (embedPerm n σ) (embedFinLinear n x) = embedFinLinear n (localSymAct n σ x) := by
  ext k
  rw [symAct_apply, embedFinLinear_apply, embedFinLinear_apply]
  by_cases hk : k < n
  · have hsymm : (((embedPerm n σ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ).symm k) =
        (σ.symm ⟨k, hk⟩ : ℕ) := by
      rw [Equiv.symm_apply_eq]
      rw [embedPerm_apply_lt σ (σ.symm ⟨k, hk⟩).isLt]
      simp
    have hlt : (σ.symm ⟨k, hk⟩ : ℕ) < n := (σ.symm ⟨k, hk⟩).isLt
    simp [hsymm, hk, hlt]
  · have hsymm : (((embedPerm n σ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ).symm k) = k := by
      rw [Equiv.symm_apply_eq]
      exact (embedPerm_apply_ge σ (not_lt.mp hk)).symm
    simp [hsymm, hk]

@[simp]
lemma symActInt_embedPerm_embedFinInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) :
    symActInt (embedPerm n σ) (embedFinInt n x) = embedFinInt n (localSymActInt n σ x) := by
  apply intFinsuppHom_injective
  simp only [intFinsuppHom_symActInt, intFinsuppHom_embedFinInt, symAct_embedPerm_embedFinLinear,
    piIntCast_localSymActInt]

/-- Embedding `Equiv.Perm (Fin m) →* Equiv.Perm (Fin n)` for `m ≤ n` fixing indices `≥ m`. -/
noncomputable def embedPermPad {m n : ℕ} (hmn : m ≤ n) :
    Equiv.Perm (Fin m) →* Equiv.Perm (Fin n) where
  toFun σ := Equiv.Perm.viaFintypeEmbedding σ (Fin.castLEEmb hmn)
  map_one' := by
    refine Equiv.Perm.ext fun i ↦ ?_
    by_cases hi : (i : ℕ) < m
    · have hi' : Fin.castLEEmb hmn ⟨i, hi⟩ = i := Fin.ext rfl
      have h1 := Equiv.Perm.viaFintypeEmbedding_apply_image
        (1 : Equiv.Perm (Fin m)) (Fin.castLEEmb hmn) ⟨i, hi⟩
      rw [hi'] at h1
      simpa using h1
    · refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
        (1 : Equiv.Perm (Fin m)) (Fin.castLEEmb hmn) ?_
      rintro ⟨j, rfl⟩
      exact hi j.isLt
  map_mul' σ τ := by
    refine Equiv.Perm.ext fun i ↦ ?_
    by_cases hi : (i : ℕ) < m
    · have hi' : Fin.castLEEmb hmn ⟨i, hi⟩ = i := Fin.ext rfl
      have h1 := Equiv.Perm.viaFintypeEmbedding_apply_image
        (σ * τ) (Fin.castLEEmb hmn) ⟨i, hi⟩
      have h2 := Equiv.Perm.viaFintypeEmbedding_apply_image
        τ (Fin.castLEEmb hmn) ⟨i, hi⟩
      have h3 := Equiv.Perm.viaFintypeEmbedding_apply_image
        σ (Fin.castLEEmb hmn) (τ ⟨i, hi⟩)
      change (Equiv.Perm.viaFintypeEmbedding (σ * τ) (Fin.castLEEmb hmn)) i =
        (Equiv.Perm.viaFintypeEmbedding σ (Fin.castLEEmb hmn))
          ((Equiv.Perm.viaFintypeEmbedding τ (Fin.castLEEmb hmn)) i)
      conv_lhs => rw [← hi', h1]
      conv_rhs => rw [← hi', h2, h3]
      rfl
    · have hf (π : Equiv.Perm (Fin m)) :
          Equiv.Perm.viaFintypeEmbedding π (Fin.castLEEmb hmn) i = i := by
        refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range π (Fin.castLEEmb hmn) ?_
        rintro ⟨j, rfl⟩
        exact hi j.isLt
      change (Equiv.Perm.viaFintypeEmbedding (σ * τ) (Fin.castLEEmb hmn)) i =
        (Equiv.Perm.viaFintypeEmbedding σ (Fin.castLEEmb hmn))
          ((Equiv.Perm.viaFintypeEmbedding τ (Fin.castLEEmb hmn)) i)
      rw [hf (σ * τ), hf τ, hf σ]

lemma embedPermPad_apply_lt {m n : ℕ} (hmn : m ≤ n) (σ : Equiv.Perm (Fin m)) {i : Fin n}
    (hi : (i : ℕ) < m) :
    embedPermPad hmn σ i = Fin.castLE hmn (σ ⟨i, hi⟩) := by
  have hi' : Fin.castLEEmb hmn ⟨i, hi⟩ = i := Fin.ext rfl
  have h1 := Equiv.Perm.viaFintypeEmbedding_apply_image σ (Fin.castLEEmb hmn) ⟨i, hi⟩
  rw [hi'] at h1
  exact h1

lemma embedPermPad_apply_ge {m n : ℕ} (hmn : m ≤ n) (σ : Equiv.Perm (Fin m)) {i : Fin n}
    (hi : m ≤ (i : ℕ)) :
    embedPermPad hmn σ i = i := by
  refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ (Fin.castLEEmb hmn) ?_
  rintro ⟨j, rfl⟩
  exact j.isLt.not_ge hi

@[simp]
lemma localSymAct_embedPermPad_padVecLinear {m n : ℕ} (hmn : m ≤ n)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    localSymAct n (embedPermPad hmn σ) (padVecLinear hmn x) =
      padVecLinear hmn (localSymAct m σ x) := by
  ext i
  rw [localSymAct_apply, padVecLinear_apply, padVecLinear_apply]
  by_cases him : (i : ℕ) < m
  · have hsymm : (embedPermPad hmn σ).symm i = Fin.castLE hmn (σ.symm ⟨i, him⟩) := by
      rw [Equiv.symm_apply_eq,
        embedPermPad_apply_lt hmn σ (i := Fin.castLE hmn (σ.symm ⟨i, him⟩))
          (σ.symm ⟨i, him⟩).isLt]
      ext
      simp
    rw [hsymm]
    simp [him, (σ.symm ⟨i, him⟩).isLt]
  · have hsymm : (embedPermPad hmn σ).symm i = i := by
      rw [Equiv.symm_apply_eq]
      exact (embedPermPad_apply_ge hmn σ (not_lt.mp him)).symm
    rw [hsymm]
    simp [him]

@[simp]
lemma localSymActInt_embedPermPad_padIntHom {m n : ℕ} (hmn : m ≤ n)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℤ) :
    localSymActInt n (embedPermPad hmn σ) (padIntHom hmn x) =
      padIntHom hmn (localSymActInt m σ x) := by
  have hinj : Function.Injective (Pi.intCastAddMonoidHom (Fin n)) := fun a b h ↦ by
    ext i
    exact Int.cast_injective (congr_fun h i)
  apply hinj
  simp only [piIntCast_localSymActInt, piIntCast_padIntHom, localSymAct_embedPermPad_padVecLinear]

lemma exists_localPerm_of_finitary (σ : Equiv.Perm.finitary ℕ) (M : ℕ) :
    ∃ (n : ℕ) (_ : M ≤ n) (τ : Equiv.Perm (Fin n)), embedPerm n τ = σ := by
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy
    (Equiv.Perm.mem_finitary.mp σ.2)
  let n := max M N
  have hMn : M ≤ n := le_max_left M N
  have hNn : N ≤ n := le_max_right M N
  have hfix : ∀ k, n ≤ k → (σ : Equiv.Perm ℕ) k = k := fun k hk ↦ hN k (hNn.trans hk)
  have hlt : ∀ i : Fin n, ((σ : Equiv.Perm ℕ) i) < n := by
    intro i
    by_contra hge
    have h1 := hfix ((σ : Equiv.Perm ℕ) i) (not_lt.mp hge)
    have h3 : (σ : Equiv.Perm ℕ) i = i := (σ : Equiv.Perm ℕ).injective h1
    rw [h3] at hge
    exact hge i.isLt
  have hltInv : ∀ i : Fin n, ((σ : Equiv.Perm ℕ).symm i) < n := by
    intro i
    by_contra hge
    have h1 := hfix ((σ : Equiv.Perm ℕ).symm i) (not_lt.mp hge)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1] at hge
    exact hge i.isLt
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨(σ : Equiv.Perm ℕ) i, hlt i⟩
      invFun := fun i ↦ ⟨(σ : Equiv.Perm ℕ).symm i, hltInv i⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun i ↦ Fin.ext (by simp) }
  refine ⟨n, hMn, τ, ?_⟩
  apply Subtype.ext
  ext k
  by_cases hk : k < n
  · exact embedPerm_apply_lt τ hk
  · rw [embedPerm_apply_ge τ (not_lt.mp hk), hfix k (not_lt.mp hk)]

/-- Orbit `Sym(A)` in `ℕ →₀ ℝ`. -/
def symOrbit (A : Set (ℕ →₀ ℝ)) : Set (ℕ →₀ ℝ) :=
  {v | ∃ σ : Equiv.Perm.finitary ℕ, ∃ a ∈ A, symAct σ a = v}

lemma mem_symOrbit_iff {A : Set (ℕ →₀ ℝ)} {v : ℕ →₀ ℝ} :
    v ∈ symOrbit A ↔ ∃ σ : Equiv.Perm.finitary ℕ, ∃ a ∈ A, symAct σ a = v := by
  rfl

lemma subset_symOrbit (A : Set (ℕ →₀ ℝ)) : A ⊆ symOrbit A :=
  fun a ha ↦ ⟨1, a, ha, symAct_one a⟩

/-- Orbit `Sym(n)(A)` in `Fin n → ℝ`. -/
def localSymOrbit {n : ℕ} (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | ∃ σ : Equiv.Perm (Fin n), ∃ a ∈ A, localSymAct n σ a = v}

lemma mem_localSymOrbit_iff {n : ℕ} {A : Set (Fin n → ℝ)} {v : Fin n → ℝ} :
    v ∈ localSymOrbit A ↔ ∃ σ : Equiv.Perm (Fin n), ∃ a ∈ A, localSymAct n σ a = v := by
  rfl

lemma subset_localSymOrbit {n : ℕ} (A : Set (Fin n → ℝ)) : A ⊆ localSymOrbit A :=
  fun a ha ↦ ⟨1, a, ha, localSymAct_one a⟩

/-- Orbit `Sym(A)` in `ℕ →₀ ℤ`. -/
def symOrbitInt (A : Set (ℕ →₀ ℤ)) : Set (ℕ →₀ ℤ) :=
  {v | ∃ σ : Equiv.Perm.finitary ℕ, ∃ a ∈ A, symActInt σ a = v}

lemma mem_symOrbitInt_iff {A : Set (ℕ →₀ ℤ)} {v : ℕ →₀ ℤ} :
    v ∈ symOrbitInt A ↔ ∃ σ : Equiv.Perm.finitary ℕ, ∃ a ∈ A, symActInt σ a = v := by
  rfl

lemma subset_symOrbitInt (A : Set (ℕ →₀ ℤ)) : A ⊆ symOrbitInt A :=
  fun a ha ↦ ⟨1, a, ha, symActInt_one a⟩

/-- Orbit `Sym(n)(A)` in `Fin n → ℤ`. -/
def localSymOrbitInt {n : ℕ} (A : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {v | ∃ σ : Equiv.Perm (Fin n), ∃ a ∈ A, localSymActInt n σ a = v}

lemma mem_localSymOrbitInt_iff {n : ℕ} {A : Set (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ localSymOrbitInt A ↔ ∃ σ : Equiv.Perm (Fin n), ∃ a ∈ A, localSymActInt n σ a = v := by
  rfl

lemma subset_localSymOrbitInt {n : ℕ} (A : Set (Fin n → ℤ)) : A ⊆ localSymOrbitInt A :=
  fun a ha ↦ ⟨1, a, ha, localSymActInt_one a⟩

/-- `Sym`-invariance for a subset of `ℕ →₀ ℝ`. -/
def IsSymInvariant (A : Set (ℕ →₀ ℝ)) : Prop :=
  ∀ σ : Equiv.Perm.finitary ℕ, ∀ u ∈ A, symAct σ u ∈ A

lemma isSymInvariant_def (A : Set (ℕ →₀ ℝ)) :
    IsSymInvariant A = ∀ σ : Equiv.Perm.finitary ℕ, ∀ u ∈ A, symAct σ u ∈ A := by
  rfl

/-- `Sym(n)`-invariance for a subset of `Fin n → ℝ`. -/
def IsLocalSymInvariant {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ u ∈ A, localSymAct n σ u ∈ A

lemma isLocalSymInvariant_def {n : ℕ} (A : Set (Fin n → ℝ)) :
    IsLocalSymInvariant A = ∀ σ : Equiv.Perm (Fin n), ∀ u ∈ A, localSymAct n σ u ∈ A := by
  rfl

/-- `Sym`-invariance for a subset of `ℕ →₀ ℤ`. -/
def IsSymInvariantInt (A : Set (ℕ →₀ ℤ)) : Prop :=
  ∀ σ : Equiv.Perm.finitary ℕ, ∀ u ∈ A, symActInt σ u ∈ A

lemma isSymInvariantInt_def (A : Set (ℕ →₀ ℤ)) :
    IsSymInvariantInt A = ∀ σ : Equiv.Perm.finitary ℕ, ∀ u ∈ A, symActInt σ u ∈ A := by
  rfl

/-- `Sym(n)`-invariance for a subset of `Fin n → ℤ`. -/
def IsLocalSymInvariantInt {n : ℕ} (A : Set (Fin n → ℤ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ u ∈ A, localSymActInt n σ u ∈ A

lemma isLocalSymInvariantInt_def {n : ℕ} (A : Set (Fin n → ℤ)) :
    IsLocalSymInvariantInt A = ∀ σ : Equiv.Perm (Fin n), ∀ u ∈ A, localSymActInt n σ u ∈ A := by
  rfl

end SymActions

end Papers.arxiv_2505_11786
