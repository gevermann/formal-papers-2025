module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "One generator
   algebras", arXiv:2512.20187 (v1), https://arxiv.org/abs/2512.20187. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum

/-!
# Relative Automorphisms of Truncated Polynomial Algebras

Formalization of the first half of Section 3.2.1 of Mohamad Maassarani, *One generator algebras*
(`arXiv:2512.20187v1`) under standard Lean axioms: coefficient extraction and the canonical power
basis `(1, X, ..., X^{n-1})` on `L[X]/(X^n)`, together with the classification of the `L`-algebra
automorphism group `Aut_L(L[X]/(X^n))` over an arbitrary field `L`.

## Main declarations

- `TruncPoly`: canonical carrier `AdjoinRoot ((Polynomial.X : L[X]) ^ n)` for `L[X]/(X^n)`,
  with coefficient extraction `truncCoeff` / `truncCoeffHom` and power basis `truncPowerBasis`.
- `instSubsingletonAutTruncPolyOne`, `autTruncPolyOneUnique`: triviality of `Aut_L(L[X]/(X^1))`.
- `vecOfPair`, `pairOfVec`: parameterization conversions between `Lˣ × (Fin (n - 2) → L)` and
  nonvanishing-head vectors `Fin (n - 1) → L`.
- `aut_root_eq_sum_pos`, `autOfVec`, `existsUnique_aut_root_eq`, `autEquivProd`: classification
  of `Aut_L(L[X]/(X^n))` for `2 ≤ n` by `(λ_1, ..., λ_{n-1}) ∈ Lˣ × L^{n-2}` via
  `f(X) = λ_1 X + ... + λ_{n-1} X^{n-1}`.
- `sanityCheck_autEquivProd_rat_three`: non-vacuity check on `TruncPoly ℚ 3`.

## Source correspondence

- `one_generator_algebras.tex`:
  - Section 3.2.1, Proposition (`\label{O}`, lines 287–296):
    `autTruncPolyOneUnique`, `aut_root_eq_sum_pos`, `autOfVec`, `existsUnique_aut_root_eq`,
    `autEquivProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_20187

open Polynomial

/-- The truncated polynomial algebra `L[X]/(X^n)` over a field `L`, realized as
`AdjoinRoot ((Polynomial.X : L[X]) ^ n)`. -/
abbrev TruncPoly (L : Type*) [Field L] (n : ℕ) : Type _ :=
  AdjoinRoot ((Polynomial.X : L[X]) ^ n)

section BasicAPI

/-- The `k`-th coefficient of an element of `TruncPoly L n`, obtained by Euclidean reduction
modulo `X ^ n`. -/
noncomputable def truncCoeff (L : Type*) [Field L] (n k : ℕ) (x : TruncPoly L n) : L :=
  (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n) x).coeff k

section

variable {L : Type*} [Field L]

/-- Unfolding lemma for `truncCoeff`. -/
theorem truncCoeff_def (n k : ℕ) (x : TruncPoly L n) :
    truncCoeff L n k x = (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n) x).coeff k := by
  rfl

@[simp]
theorem truncCoeff_mk (n k : ℕ) (p : L[X]) :
    truncCoeff L n k (AdjoinRoot.mk ((Polynomial.X : L[X]) ^ n) p) =
      if k < n then p.coeff k else 0 := by
  rw [truncCoeff_def, AdjoinRoot.modByMonicHom_mk]
  split_ifs with hk
  · have hdvd := (Polynomial.X_pow_dvd_iff.mp
      (Polynomial.dvd_modByMonic_sub p ((Polynomial.X : L[X]) ^ n))) k hk
    rwa [Polynomial.coeff_sub, sub_eq_zero] at hdvd
  · refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Polynomial.modByMonic_one]
    refine (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow n)).trans_le ?_
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_le.mpr (by omega)

@[simp]
theorem truncCoeff_of_le {n k : ℕ} (hk : n ≤ k) (x : TruncPoly L n) :
    truncCoeff L n k x = 0 := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  rw [truncCoeff_mk, ite_eq_right (by omega)]

end

/-- The `k`-th coefficient extraction map on `TruncPoly L n` as an `L`-linear map. -/
noncomputable def truncCoeffHom (L : Type*) [Field L] (n k : ℕ) : TruncPoly L n →ₗ[L] L :=
  (Polynomial.lcoeff L k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n))

section

variable {L : Type*} [Field L]

@[simp]
theorem truncCoeffHom_apply (n k : ℕ) (x : TruncPoly L n) :
    truncCoeffHom L n k x = truncCoeff L n k x := by
  rfl

@[simp]
theorem truncCoeff_zero (n k : ℕ) : truncCoeff L n k (0 : TruncPoly L n) = 0 :=
  (truncCoeffHom L n k).map_zero

@[simp]
theorem truncCoeff_add (n k : ℕ) (x y : TruncPoly L n) :
    truncCoeff L n k (x + y) = truncCoeff L n k x + truncCoeff L n k y :=
  (truncCoeffHom L n k).map_add x y

@[simp]
theorem truncCoeff_sub (n k : ℕ) (x y : TruncPoly L n) :
    truncCoeff L n k (x - y) = truncCoeff L n k x - truncCoeff L n k y :=
  (truncCoeffHom L n k).map_sub x y

@[simp]
theorem truncCoeff_neg (n k : ℕ) (x : TruncPoly L n) :
    truncCoeff L n k (-x) = -truncCoeff L n k x :=
  (truncCoeffHom L n k).map_neg x

@[simp]
theorem truncCoeff_smul (n k : ℕ) (a : L) (x : TruncPoly L n) :
    truncCoeff L n k (a • x) = a * truncCoeff L n k x :=
  (truncCoeffHom L n k).map_smul a x

/-- `truncCoeff` commutes with finite sums. -/
theorem truncCoeff_sum {ι : Type*} (s : Finset ι) (n k : ℕ) (f : ι → TruncPoly L n) :
    truncCoeff L n k (∑ i ∈ s, f i) = ∑ i ∈ s, truncCoeff L n k (f i) :=
  map_sum (truncCoeffHom L n k) f s

/-- Coefficient of a scalar `algebraMap L (TruncPoly L n) a`. -/
theorem truncCoeff_algebraMap (n k : ℕ) (a : L) :
    truncCoeff L n k (algebraMap L (TruncPoly L n) a) = if k = 0 ∧ 0 < n then a else 0 := by
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.of, RingHom.comp_apply, truncCoeff_mk,
    Polynomial.coeff_C]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

@[simp]
theorem truncCoeff_of (n k : ℕ) (a : L) :
    truncCoeff L n k (AdjoinRoot.of ((Polynomial.X : L[X]) ^ n) a) =
      if k = 0 ∧ 0 < n then a else 0 := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact truncCoeff_algebraMap n k a

@[simp]
theorem truncCoeff_one (n k : ℕ) :
    truncCoeff L n k (1 : TruncPoly L n) = if k = 0 ∧ 0 < n then 1 else 0 := by
  rw [← map_one (algebraMap L (TruncPoly L n)), truncCoeff_algebraMap]

@[simp]
theorem truncCoeff_root_pow (n k d : ℕ) :
    truncCoeff L n k ((AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ d) =
      if k = d ∧ k < n then 1 else 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, truncCoeff_mk, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

/-- Coefficient of a monomial `algebraMap L (TruncPoly L n) a * X ^ d`. -/
theorem truncCoeff_algebraMap_mul_root_pow (n k d : ℕ) (a : L) :
    truncCoeff L n k
      (algebraMap L (TruncPoly L n) a * (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ d) =
      if k = d ∧ k < n then a else 0 := by
  rw [← Algebra.smul_def, truncCoeff_smul, truncCoeff_root_pow]
  split_ifs <;> simp

@[simp]
theorem truncCoeff_of_mul_root_pow (n k d : ℕ) (a : L) :
    truncCoeff L n k
      (AdjoinRoot.of ((Polynomial.X : L[X]) ^ n) a *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ d) =
      if k = d ∧ k < n then a else 0 := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact truncCoeff_algebraMap_mul_root_pow n k d a

/-- Powers `X ^ k` vanish in `TruncPoly L n` for `n ≤ k`. -/
theorem root_pow_eq_zero_of_le {n k : ℕ} (hk : n ≤ k) :
    (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, zero_mul]

/-- Powers `X ^ k` are nonzero in `TruncPoly L n` for `k < n`. -/
theorem root_pow_ne_zero_of_lt {n k : ℕ} (hk : k < n) :
    (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ k ≠ 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt (Polynomial.monic_X_pow n)
    (pow_ne_zero k X_ne_zero) ?_
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
  exact hk

/-- Expansion of any element of `TruncPoly L n` in the power basis `(1, X, ..., X^{n-1})`. -/
theorem eq_sum_truncCoeff (n : ℕ) (x : TruncPoly L n) :
    x = ∑ k : Fin n, algebraMap L (TruncPoly L n) (truncCoeff L n k x) *
      (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ (k : ℕ) := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  have hmod : AdjoinRoot.mk ((Polynomial.X : L[X]) ^ n) p =
      AdjoinRoot.mk ((Polynomial.X : L[X]) ^ n) (p %ₘ (Polynomial.X : L[X]) ^ n) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact dvd_sub_comm.mp (Polynomial.dvd_modByMonic_sub p _)
  rw [hmod]
  conv_lhs =>
    rw [← Polynomial.sum_modByMonic_coeff (Polynomial.monic_X_pow n)
      (Polynomial.degree_le_natDegree (p := (Polynomial.X : L[X]) ^ n))]
  rw [Polynomial.natDegree_X_pow, map_sum]
  refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq, map_pow, AdjoinRoot.mk_X, truncCoeff_mk, ite_eq_left hk]

/-- Two elements of `TruncPoly L n` are equal iff their coefficients `0, ..., n - 1` agree. -/
theorem truncCoeff_eq_iff (n : ℕ) (x y : TruncPoly L n) :
    x = y ↔ ∀ k : Fin n, truncCoeff L n k x = truncCoeff L n k y := by
  refine ⟨fun h k ↦ by rw [h], fun h ↦ ?_⟩
  rw [eq_sum_truncCoeff n x, eq_sum_truncCoeff n y]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [h k]

/-- For `1 ≤ n`, the scalar map `L → TruncPoly L n` is injective. -/
theorem algebraMap_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (algebraMap L (TruncPoly L n)) := by
  rw [AdjoinRoot.algebraMap_eq]
  refine AdjoinRoot.of.injective_of_monic_of_degree_pos (Polynomial.monic_X_pow n) ?_
  rw [Polynomial.degree_X_pow]
  exact Nat.cast_pos.mpr hn

/-- An element of `TruncPoly L n` lies in the image of `L` iff all positive-degree coefficients
vanish. -/
theorem eq_algebraMap_iff {n : ℕ} (x : TruncPoly L n) :
    (∃ a : L, x = algebraMap L (TruncPoly L n) a) ↔
      ∀ k : ℕ, 1 ≤ k → k < n → truncCoeff L n k x = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩ k hk _
    rw [truncCoeff_algebraMap, ite_eq_right (by omega)]
  · rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨0, ?_⟩
      rw [eq_sum_truncCoeff 0 x, eq_sum_truncCoeff 0 (algebraMap L _ 0)]
      simp
    refine ⟨truncCoeff L n 0 x, ?_⟩
    rw [truncCoeff_eq_iff]
    intro ⟨k, hk⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [truncCoeff_algebraMap, ite_eq_left ⟨rfl, Nat.pos_of_ne_zero hn⟩]
    · rw [h k (by omega) hk, truncCoeff_algebraMap, ite_eq_right (by simp [hk0])]

/-- Decomposition `x = a₀ + X * z` for `1 ≤ n`. -/
theorem eq_add_root_mul {n : ℕ} (hn : 1 ≤ n) (x : TruncPoly L n) :
    ∃ z : TruncPoly L n, x = algebraMap L (TruncPoly L n) (truncCoeff L n 0 x) +
      AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) * z := by
  let r := AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)
  let z : TruncPoly L n := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)),
    algebraMap L (TruncPoly L n) (truncCoeff L n k x) * r ^ ((k : ℕ) - 1)
  refine ⟨z, ?_⟩
  conv_lhs => rw [eq_sum_truncCoeff n x]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  simp only [pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext ⟨k, hk⟩; simp [Fin.ext_iff]) fun ⟨k, hk⟩ hk' ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk']

end

/-- The canonical power basis `(1, X, ..., X^{n-1})` of `TruncPoly L n` over `L`. -/
noncomputable def truncPowerBasis (L : Type*) [Field L] (n : ℕ) : PowerBasis L (TruncPoly L n) :=
  AdjoinRoot.powerBasis (pow_ne_zero n Polynomial.X_ne_zero)

section

variable {L : Type*} [Field L]

/-- Unfolding lemma for `truncPowerBasis`. -/
theorem truncPowerBasis_def (n : ℕ) :
    truncPowerBasis L n = AdjoinRoot.powerBasis (pow_ne_zero n Polynomial.X_ne_zero) := by
  rfl

@[simp]
theorem truncPowerBasis_gen (n : ℕ) :
    (truncPowerBasis L n).gen = AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) :=
  AdjoinRoot.powerBasis_gen (pow_ne_zero n Polynomial.X_ne_zero)

/-- The dimension of `truncPowerBasis L n` is `n`. -/
theorem truncPowerBasis_dim (n : ℕ) : (truncPowerBasis L n).dim = n := by
  rw [truncPowerBasis_def, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]

/-- The `i`-th vector of `truncPowerBasis L n` is `X ^ i`. -/
theorem truncPowerBasis_basis_apply (n : ℕ) (i : Fin (truncPowerBasis L n).dim) :
    (truncPowerBasis L n).basis i =
      (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ (i : ℕ) := by
  rw [(truncPowerBasis L n).basis_eq_pow i, truncPowerBasis_gen]

/-- Coordinates in `truncPowerBasis L n` coincide with `truncCoeff`. -/
theorem truncPowerBasis_repr_apply (n : ℕ) (x : TruncPoly L n)
    (i : Fin (truncPowerBasis L n).dim) :
    (truncPowerBasis L n).basis.repr x i = truncCoeff L n i x := by
  let b := (truncPowerBasis L n).basis
  let e : Fin n ≃ Fin (truncPowerBasis L n).dim := finCongr (truncPowerBasis_dim n).symm
  have hx : x = ∑ k : Fin (truncPowerBasis L n).dim, truncCoeff L n k x • b k := by
    conv_lhs => rw [eq_sum_truncCoeff n x]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [truncPowerBasis_basis_apply, Algebra.smul_def]
    rfl
  conv_lhs => rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne hj.symm,
      smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end

end BasicAPI

section AutClassification

variable {L : Type*} [Field L]

/-- For `n = 1`, `TruncPoly L 1 ≃ₐ[L] TruncPoly L 1` is a subsingleton. -/
scoped instance instSubsingletonAutTruncPolyOne :
    Subsingleton (TruncPoly L 1 ≃ₐ[L] TruncPoly L 1) := by
  refine ⟨fun f g ↦ AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext ?_)⟩
  have hr : AdjoinRoot.root ((Polynomial.X : L[X]) ^ 1) = 0 := by
    rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero, pow_one]
  rw [hr, map_zero, map_zero]

/-- For `n = 1`, `TruncPoly L 1 ≃ₐ[L] TruncPoly L 1` has a unique element (`1`). -/
@[instance_reducible]
noncomputable def autTruncPolyOneUnique : Unique (TruncPoly L 1 ≃ₐ[L] TruncPoly L 1) :=
  uniqueOfSubsingleton 1

/-- Convert `(u, rest) : Lˣ × (Fin (n - 2) → L)` into `lam : Fin (n - 1) → L`. -/
def vecOfPair {n : ℕ} (u : Lˣ) (rest : Fin (n - 2) → L) : Fin (n - 1) → L :=
  fun k ↦ if hk : (k : ℕ) = 0 then (u : L) else rest ⟨(k : ℕ) - 1, by omega⟩

/-- Unfolding lemma for `vecOfPair`. -/
theorem vecOfPair_def {n : ℕ} (u : Lˣ) (rest : Fin (n - 2) → L) :
    vecOfPair u rest =
      fun k : Fin (n - 1) ↦ if hk : (k : ℕ) = 0 then (u : L) else rest ⟨(k : ℕ) - 1, by omega⟩ := by
  rfl

/-- Coordinate evaluation of `vecOfPair`. -/
theorem vecOfPair_apply {n : ℕ} (u : Lˣ) (rest : Fin (n - 2) → L) (k : Fin (n - 1)) :
    vecOfPair u rest k =
      if hk : (k : ℕ) = 0 then (u : L) else rest ⟨(k : ℕ) - 1, by omega⟩ := by
  rfl

@[simp]
theorem vecOfPair_zero {n : ℕ} (hn : 2 ≤ n) (u : Lˣ) (rest : Fin (n - 2) → L) :
    vecOfPair u rest ⟨0, by omega⟩ = (u : L) := by
  simp [vecOfPair]

@[simp]
theorem vecOfPair_succ {n : ℕ} (hn : 2 ≤ n) (u : Lˣ) (rest : Fin (n - 2) → L)
    (j : Fin (n - 2)) :
    vecOfPair u rest ⟨(j : ℕ) + 1, by omega⟩ = rest j := by
  simp [vecOfPair]

/-- Extract `(u, rest) : Lˣ × (Fin (n - 2) → L)` from a vector `lam : Fin (n - 1) → L` whose
first entry is nonzero. -/
def pairOfVec {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) : Lˣ × (Fin (n - 2) → L) :=
  (Units.mk0 (lam ⟨0, by omega⟩) h0, fun j ↦ lam ⟨(j : ℕ) + 1, by omega⟩)

/-- Unfolding lemma for `pairOfVec`. -/
theorem pairOfVec_def {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) :
    pairOfVec hn lam h0 =
      (Units.mk0 (lam ⟨0, by omega⟩) h0, fun j : Fin (n - 2) ↦ lam ⟨(j : ℕ) + 1, by omega⟩) := by
  rfl

@[simp]
theorem pairOfVec_fst {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) :
    (pairOfVec hn lam h0).1 = Units.mk0 (lam ⟨0, by omega⟩) h0 := by
  rfl

@[simp]
theorem pairOfVec_snd_apply {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) (j : Fin (n - 2)) :
    (pairOfVec hn lam h0).2 j = lam ⟨(j : ℕ) + 1, by omega⟩ := by
  rfl

/-- Reassembling `pairOfVec hn lam h0` via `vecOfPair` recovers `lam`. -/
theorem vecOfPair_pairOfVec {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) :
    vecOfPair (pairOfVec hn lam h0).1 (pairOfVec hn lam h0).2 = lam := by
  ext ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [pairOfVec, vecOfPair]
  · simp only [pairOfVec, vecOfPair, hk0, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

@[simp]
theorem vecOfPair_mk0_pairOfVec_snd {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) :
    vecOfPair (Units.mk0 (lam ⟨0, by omega⟩) h0) (pairOfVec hn lam h0).2 = lam :=
  vecOfPair_pairOfVec hn lam h0

@[simp]
theorem pairOfVec_vecOfPair {n : ℕ} (hn : 2 ≤ n) (u : Lˣ) (rest : Fin (n - 2) → L) :
    pairOfVec hn (vecOfPair u rest) (by rw [vecOfPair_zero hn]; exact u.ne_zero) = (u, rest) := by
  ext <;> simp [pairOfVec, vecOfPair]

/-- First part of the characterization of `Aut_L(L[X]/(X^n))` (`2 ≤ n`): any
`f : TruncPoly L n ≃ₐ[L] TruncPoly L n` sends `X` to `∑_{k=1}^{n-1} λ_k X^k` with `λ_1 ≠ 0`. -/
theorem aut_root_eq_sum_pos {n : ℕ} (hn : 2 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    ∃ lam : Fin (n - 1) → L, lam ⟨0, by omega⟩ ≠ 0 ∧
      f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
        ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
          (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
  let r := AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)
  have hrn : r ^ n = 0 := root_pow_eq_zero_of_le (le_refl n)
  have hfn : (f r) ^ n = 0 := by rw [← map_pow, hrn, map_zero]
  let ε : TruncPoly L n →ₐ[L] L :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : L[X]) ^ n) (AlgHom.id L L) 0
      (by simp [zero_pow (by omega : n ≠ 0)])
  have hε0 : ε (f r) = 0 := by
    have hpow : (ε (f r)) ^ n = 0 := by rw [← map_pow, hfn, map_zero]
    exact eq_zero_of_pow_eq_zero hpow
  have hc0 : truncCoeff L n 0 (f r) = 0 := by
    obtain ⟨z, hz⟩ := eq_add_root_mul (by omega) (f r)
    have hzε := congrArg ε hz
    rw [map_add, map_mul, ε.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      AdjoinRoot.liftAlgHom_root, zero_mul, add_zero] at hzε
    exact hzε.symm.trans hε0
  let lam : Fin (n - 1) → L := fun k ↦ truncCoeff L n ((k : ℕ) + 1) (f r)
  have hfr : f r = ∑ k : Fin (n - 1),
      algebraMap L (TruncPoly L n) (lam k) * r ^ ((k : ℕ) + 1) := by
    conv_lhs => rw [eq_sum_truncCoeff n (f r)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    simp only [hc0, map_zero, zero_mul, zero_add]
    let e : Fin (n - 1) ≃ (Finset.univ.erase (⟨0, by omega⟩ : Fin n) : Finset (Fin n)) :=
      { toFun := fun k ↦ ⟨⟨(k : ℕ) + 1, by omega⟩, by simp [Finset.mem_erase, Fin.ext_iff]⟩
        invFun := fun k ↦ ⟨(k.1 : ℕ) - 1, by
          have hk := k.2
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hne : (k.1 : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
          omega⟩
        left_inv := fun k ↦ by ext; simp
        right_inv := fun ⟨⟨k, hk⟩, hmem⟩ ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmem
          have hne : k ≠ 0 := fun h ↦ hmem (Fin.ext h)
          ext; dsimp; omega }
    rw [← Finset.sum_coe_sort (Finset.univ.erase (⟨0, by omega⟩ : Fin n)), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ rfl
  refine ⟨lam, ?_, hfr⟩
  intro hlam0
  have h2 : ∃ w : TruncPoly L n, f r = r ^ 2 * w := by
    refine ⟨∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (if (k : ℕ) = 0 then 0 else lam k) *
      r ^ ((k : ℕ) - 1), ?_⟩
    rw [hfr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, map_zero, zero_mul, mul_zero]
      rw [show lam ⟨0, hk⟩ = 0 from hlam0, map_zero, zero_mul]
    · rw [ite_eq_right hk0, mul_left_comm, ← pow_add, show 2 + (k - 1) = k + 1 by omega]
  obtain ⟨w, hw⟩ := h2
  have hpow0 : (f r) ^ (n - 1) = 0 := by
    rw [hw, mul_pow, ← pow_mul, root_pow_eq_zero_of_le (by omega), zero_mul]
  have hrnm : r ^ (n - 1) = 0 := f.injective (by rw [map_pow, hpow0, map_zero])
  exact root_pow_ne_zero_of_lt (by omega : n - 1 < n) hrnm

/-- Construct the `L`-algebra automorphism of `TruncPoly L n` (`2 ≤ n`) sending `X` to
`∑_{k=1}^{n-1} λ_k X^k` when `λ_1 ≠ 0`. -/
noncomputable def autOfVec {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) : TruncPoly L n ≃ₐ[L] TruncPoly L n :=
  let r := AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)
  let v : TruncPoly L n := ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
    r ^ ((k : ℕ) + 1)
  let q : TruncPoly L n := ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) * r ^ (k : ℕ)
  have hvq : v = r * q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, pow_succ']
  have hvn : v ^ n = 0 := by
    rw [hvq, mul_pow, root_pow_eq_zero_of_le (le_refl n), zero_mul]
  let φ : TruncPoly L n →ₐ[L] TruncPoly L n :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : L[X]) ^ n) (Algebra.ofId L (TruncPoly L n)) v
      (by simpa [Polynomial.aeval_X_pow] using hvn)
  have hq_unit : IsUnit q := by
    let w : TruncPoly L n := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 < (k : ℕ)),
      algebraMap L (TruncPoly L n) (lam k) * r ^ ((k : ℕ) - 1)
    have hq_split : q = algebraMap L (TruncPoly L n) (lam ⟨0, by omega⟩) + r * w := by
      dsimp [q]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))]
      simp only [pow_zero, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by ext ⟨k, hk⟩; simp [Fin.ext_iff]) fun ⟨k, hk⟩ hk' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk']
      rfl
    have hnil : IsNilpotent (r * w) :=
      ⟨n, by rw [mul_pow, root_pow_eq_zero_of_le (le_refl n), zero_mul]⟩
    have hu : IsUnit (algebraMap L (TruncPoly L n) (lam ⟨0, by omega⟩)) :=
      (IsUnit.mk0 _ h0).map (algebraMap L _)
    rw [hq_split]
    exact hnil.isUnit_add_left_of_commute hu (Commute.all _ _)
  have hφ_inj : Function.Injective φ := by
    classical
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hy0
    have hex : ∃ m : ℕ, m < n ∧ truncCoeff L n m y ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hy0
      rw [eq_sum_truncCoeff n y]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hnone k k.isLt, map_zero, zero_mul]
    let m := Nat.find hex
    have hm_lt : m < n := (Nat.find_spec hex).1
    have hm_ne : truncCoeff L n m y ≠ 0 := (Nat.find_spec hex).2
    have hlt_zero : ∀ j < m, truncCoeff L n j y = 0 := fun j hj ↦ by
      by_contra hj0
      exact Nat.find_min hex hj ⟨lt_trans hj hm_lt, hj0⟩
    let tail : TruncPoly L n :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m < (k : ℕ)),
        algebraMap L (TruncPoly L n) (truncCoeff L n k y) * r ^ ((k : ℕ) - (m + 1))
    have hy_decomp : y = algebraMap L (TruncPoly L n) (truncCoeff L n m y) * r ^ m +
        r ^ (m + 1) * tail := by
      conv_lhs => rw [eq_sum_truncCoeff n y]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m, hm_lt⟩ : Fin n))]
      congr 1
      have hsub : Finset.univ.erase (⟨m, hm_lt⟩ : Fin n) =
          (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < m) ∪
          (Finset.univ.filter fun k : Fin n ↦ m < (k : ℕ)) := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, ne_eq]
        constructor
        · intro hne
          rcases Nat.lt_trichotomy k m with hlt | heq | hgt
          · exact Or.inl ⟨trivial, hlt⟩
          · exact absurd (Fin.ext heq) hne
          · exact Or.inr ⟨trivial, hgt⟩
        · rintro (hlt | hgt) h
          · have hkm : k = m := by simpa using congrArg Fin.val h
            omega
          · have hkm : k = m := by simpa using congrArg Fin.val h
            omega
      rw [hsub, Finset.sum_union]
      · have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m),
            algebraMap L (TruncPoly L n) (truncCoeff L n k y) * r ^ (k : ℕ) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_filter] at hk
            rw [hlt_zero k hk.2, map_zero, zero_mul]
        rw [hzero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hk.2]
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        omega
    have hφy : φ y = r ^ m * (algebraMap L (TruncPoly L n) (truncCoeff L n m y) * q ^ m +
        r * (q ^ (m + 1) * φ tail)) := by
      conv_lhs =>
        rw [hy_decomp, map_add, map_mul, map_mul, φ.commutes, map_pow, map_pow,
          AdjoinRoot.liftAlgHom_root, hvq, mul_pow, mul_pow]
      ring
    have hnil2 : IsNilpotent (r * (q ^ (m + 1) * φ tail)) :=
      ⟨n, by rw [mul_pow, root_pow_eq_zero_of_le (le_refl n), zero_mul]⟩
    have hu2 : IsUnit (algebraMap L (TruncPoly L n) (truncCoeff L n m y) * q ^ m) :=
      ((IsUnit.mk0 _ hm_ne).map (algebraMap L _)).mul (hq_unit.pow m)
    have hunit : IsUnit (algebraMap L (TruncPoly L n) (truncCoeff L n m y) * q ^ m +
        r * (q ^ (m + 1) * φ tail)) :=
      hnil2.isUnit_add_left_of_commute hu2 (Commute.all _ _)
    rw [hy] at hφy
    have hrm0 : r ^ m = 0 := by
      obtain ⟨u, hu⟩ := hunit
      calc r ^ m = r ^ m * (u * u⁻¹) := by simp
        _ = (r ^ m * u) * u⁻¹ := by ring
        _ = 0 * u⁻¹ := by rw [hu, ← hφy]
        _ = 0 := zero_mul _
    exact root_pow_ne_zero_of_lt hm_lt hrm0
  have _ : FiniteDimensional L (TruncPoly L n) :=
    (truncPowerBasis L n).finite
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj,
      LinearMap.injective_iff_surjective.mp (show Function.Injective φ.toLinearMap from hφ_inj)⟩
  AlgEquiv.ofBijective φ hφ_bij

@[simp]
theorem autOfVec_root {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) :
    autOfVec hn lam h0 (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
  simp [autOfVec]

/-- For every `λ = (λ_1, ..., λ_{n-1})` with `λ_1 ≠ 0` (`2 ≤ n`), there exists a unique
`L`-algebra automorphism of `TruncPoly L n` sending `X` to `∑_{k=1}^{n-1} λ_k X^k`. -/
theorem existsUnique_aut_root_eq {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → L)
    (h0 : lam ⟨0, by omega⟩ ≠ 0) :
    ∃! f : TruncPoly L n ≃ₐ[L] TruncPoly L n,
      f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
        ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
          (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
  refine ⟨autOfVec hn lam h0, autOfVec_root hn lam h0, fun f hf ↦ ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  dsimp only [AlgEquiv.coe_toAlgHom]
  rw [hf, autOfVec_root]

/-- Extracting the `((k : ℕ) + 1)`-th coefficient of `∑_{j=1}^{n-1} λ_j X^j` recovers `lam k`. -/
theorem truncCoeff_sum_pos (n : ℕ) (lam : Fin (n - 1) → L) (k : Fin (n - 1)) :
    truncCoeff L n ((k : ℕ) + 1) (∑ j : Fin (n - 1), algebraMap L (TruncPoly L n) (lam j) *
      (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((j : ℕ) + 1)) = lam k := by
  rw [truncCoeff_sum, Finset.sum_eq_single k]
  · rw [truncCoeff_algebraMap_mul_root_pow, ite_eq_left ⟨rfl, by omega⟩]
  · intro j _ hj
    rw [truncCoeff_algebraMap_mul_root_pow, ite_eq_right]
    intro ⟨heq, _⟩
    exact hj (Fin.ext (by omega))
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Bijection between `Aut_L(L[X]/(X^n))` and `Lˣ × L^{n-2}` for `2 ≤ n`. -/
noncomputable def autEquivProd {n : ℕ} (hn : 2 ≤ n) :
    (TruncPoly L n ≃ₐ[L] TruncPoly L n) ≃ Lˣ × (Fin (n - 2) → L) where
  toFun f :=
    let lam : Fin (n - 1) → L :=
      fun k ↦ truncCoeff L n ((k : ℕ) + 1) (f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)))
    have h0 : lam ⟨0, by omega⟩ ≠ 0 := by
      obtain ⟨lam', _, hfr⟩ := aut_root_eq_sum_pos hn f
      have hcoeff : lam ⟨0, by omega⟩ = lam' ⟨0, by omega⟩ := by
        dsimp [lam]
        rw [hfr]
        exact truncCoeff_sum_pos n lam' ⟨0, by omega⟩
      rwa [hcoeff]
    pairOfVec hn lam h0
  invFun p :=
    autOfVec hn (vecOfPair p.1 p.2) (by rw [vecOfPair_zero hn]; exact p.1.ne_zero)
  left_inv f := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    dsimp only [AlgEquiv.coe_toAlgHom]
    rw [autOfVec_root, vecOfPair_pairOfVec]
    obtain ⟨lam', _, hfr⟩ := aut_root_eq_sum_pos hn f
    rw [hfr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    exact truncCoeff_sum_pos n lam' k
  right_inv p := by
    rcases p with ⟨u, rest⟩
    dsimp only
    have hlam : (fun k : Fin (n - 1) ↦ truncCoeff L n ((k : ℕ) + 1)
        (autOfVec hn (vecOfPair u rest) (by rw [vecOfPair_zero hn]; exact u.ne_zero)
          (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)))) = vecOfPair u rest := by
      ext k
      rw [autOfVec_root, truncCoeff_sum_pos]
    simp_rw [hlam]
    exact pairOfVec_vecOfPair hn u rest

@[simp]
theorem autEquivProd_apply_fst_val {n : ℕ} (hn : 2 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    ((autEquivProd hn f).1 : L) =
      truncCoeff L n 1 (f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n))) := by
  rfl

@[simp]
theorem autEquivProd_apply_snd {n : ℕ} (hn : 2 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (j : Fin (n - 2)) :
    (autEquivProd hn f).2 j =
      truncCoeff L n ((j : ℕ) + 2) (f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n))) := by
  rfl

/-- Inverse formula for `autEquivProd`. -/
theorem autEquivProd_symm_apply {n : ℕ} (hn : 2 ≤ n) (p : Lˣ × (Fin (n - 2) → L)) :
    (autEquivProd hn).symm p =
      autOfVec hn (vecOfPair p.1 p.2) (by rw [vecOfPair_zero hn]; exact p.1.ne_zero) := by
  rfl

@[simp]
theorem autEquivProd_symm_apply_root {n : ℕ} (hn : 2 ≤ n) (p : Lˣ × (Fin (n - 2) → L)) :
    (autEquivProd hn).symm p (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (vecOfPair p.1 p.2 k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) :=
  autOfVec_root hn (vecOfPair p.1 p.2) (by rw [vecOfPair_zero hn]; exact p.1.ne_zero)

/-- Recovering the coefficient vector `lam` of `f(X)` via `autEquivProd`. -/
theorem autEquivProd_apply_of_root_eq {n : ℕ} (hn : 2 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (lam : Fin (n - 1) → L)
    (hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1)) :
    vecOfPair (autEquivProd hn f).1 (autEquivProd hn f).2 = lam := by
  ext ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [vecOfPair_zero hn, autEquivProd_apply_fst_val, hfr]
    exact truncCoeff_sum_pos n lam ⟨0, hk⟩
  · have hj_lt : k - 1 < n - 2 := by omega
    have hk_eq : (⟨k, hk⟩ : Fin (n - 1)) = ⟨(⟨k - 1, hj_lt⟩ : Fin (n - 2)) + 1, by omega⟩ := by
      ext; dsimp; omega
    conv_lhs => rw [hk_eq]
    rw [vecOfPair_succ hn, autEquivProd_apply_snd, hfr]
    have hidx : ((⟨k - 1, hj_lt⟩ : Fin (n - 2)) : ℕ) + 2 =
        ((⟨k, hk⟩ : Fin (n - 1)) : ℕ) + 1 := by
      dsimp; omega
    rw [hidx]
    exact truncCoeff_sum_pos n lam ⟨k, hk⟩

end AutClassification

section SanityCheck

/-- Non-vacuity benchmark on `TruncPoly ℚ 3`: the `ℚ`-algebra automorphism sending
`X ↦ 2 X + 3 X^2` corresponds under `autEquivProd` to `(2, ![3])` and sends `X^2` to `4 X^2`. -/
theorem sanityCheck_autEquivProd_rat_three :
    let hn : 2 ≤ 3 := by decide
    let p : ℚˣ × (Fin 1 → ℚ) := (Units.mk0 2 (by norm_num), fun _ ↦ 3)
    let f : TruncPoly ℚ 3 ≃ₐ[ℚ] TruncPoly ℚ 3 := (autEquivProd hn).symm p
    autEquivProd hn f = p ∧
      truncCoeff ℚ 3 2 (f ((AdjoinRoot.root ((Polynomial.X : ℚ[X]) ^ 3)) ^ 2)) = 4 := by
  intro hn p f
  refine ⟨(autEquivProd hn).apply_symm_apply p, ?_⟩
  rw [map_pow, show f (AdjoinRoot.root ((Polynomial.X : ℚ[X]) ^ 3)) = _ from
    autEquivProd_symm_apply_root hn p]
  rw [Fin.sum_univ_two]
  have hv0 : vecOfPair (n := 3) p.1 p.2 0 = 2 := vecOfPair_zero hn p.1 p.2
  have hv1 : vecOfPair (n := 3) p.1 p.2 1 = 3 := vecOfPair_succ hn p.1 p.2 0
  rw [hv0, hv1]
  let r := AdjoinRoot.root ((Polynomial.X : ℚ[X]) ^ 3)
  have hr3 : r ^ 3 = 0 := root_pow_eq_zero_of_le (le_refl 3)
  have hr4 : r ^ 4 = 0 := root_pow_eq_zero_of_le (by decide)
  have hexp : (algebraMap ℚ (TruncPoly ℚ 3) 2 * r ^ 1 +
      algebraMap ℚ (TruncPoly ℚ 3) 3 * r ^ 2) ^ 2 =
      algebraMap ℚ (TruncPoly ℚ 3) 4 * r ^ 2 := by
    calc (algebraMap ℚ (TruncPoly ℚ 3) 2 * r ^ 1 +
            algebraMap ℚ (TruncPoly ℚ 3) 3 * r ^ 2) ^ 2
        = (algebraMap ℚ (TruncPoly ℚ 3) 2) ^ 2 * r ^ 2 +
          2 * (algebraMap ℚ (TruncPoly ℚ 3) 2) * (algebraMap ℚ (TruncPoly ℚ 3) 3) * r ^ 3 +
          (algebraMap ℚ (TruncPoly ℚ 3) 3) ^ 2 * r ^ 4 := by ring
      _ = algebraMap ℚ (TruncPoly ℚ 3) 4 * r ^ 2 := by
          rw [hr3, hr4, mul_zero, mul_zero, add_zero, add_zero, ← map_pow]
          norm_num
  change truncCoeff ℚ 3 2 ((algebraMap ℚ (TruncPoly ℚ 3) 2 * r ^ 1 +
    algebraMap ℚ (TruncPoly ℚ 3) 3 * r ^ 2) ^ 2) = 4
  rw [hexp, truncCoeff_algebraMap_mul_root_pow]
  simp

end SanityCheck

end Papers.arxiv_2512_20187

end
