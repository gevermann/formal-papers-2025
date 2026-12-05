module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11349.Authentication
public import Papers.arxiv_2506_11349.CompleteWeightDistribution
public import Papers.arxiv_2506_11349.ConcreteFieldsAndVectors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Complete Weight Enumerators, Section VII Optimality, and Domain Witnesses

Formalization of Examples 4 and 5, Section VII optimality for $\mathcal{C}_4 / \mathbb{F}_9$,
and joint intended-domain instantiations of Theorems 3, 4, and 6 on concrete quadratic finite-field
extensions:

1. **Example 4**: explicit `[9, 2]` (`q = 8`), `[10, 2]` (`q = 9`), and
   `[12, 2]` (`q = 11`) complete weight enumerators for $\mathcal{C}_{q-1}$, together with the
   shifted vectors $\sigma^j(W_0)$ and $\sigma^j(W_1)$.
2. **Example 5**: explicit `[51, 2]` (`q = 16, N = 5`), `[20, 2]`
   (`q = 9, N = 4`), and `[24, 2]` (`q = 11, N = 5`) complete weight enumerators for
   $\mathcal{C}_N$ (`N ∣ q - 1`), including the merged `2 * z₀²…z₇²` term in `(9, 4)`.
3. **Section VII**: direct verification that the systematic Cartesian
   authentication code based on $\mathcal{C}_4$ over $\mathbb{F}_9$ is optimal (`d = 16`, `n = 20`)
   with $P_I = 1/9$ and $P_S = 2/10$.
4. **Joint domain witnesses (`joint_domain_witnesses`)**: non-vacuous instantiation of Theorems 3,
   4, and 6 on `(E8/F8, γ8, α8)`, `(E9/F9, γ9, α9)`, `(E11/ZMod 11, γ11, 2)`, and
   `(E16/F16, γ16, α16)`.

## Source correspondence

* `GVegaIEEE25.tex`:
  - Example 4 (`\label{ejcuatro}`, lines 651–680): `example4A_F8_completeWeightEnumerator`,
    `example4B_F9_completeWeightEnumerator`, `example4C_F11_completeWeightEnumerator`.
  - Example 5 (`\label{ejcinco}`, lines 796–859): `example5A_F16_completeWeightEnumerator`,
    `example5B_F9_completeWeightEnumerator`, `example5C_F11_completeWeightEnumerator`.
  - Section VII (`\label{conclusiones}`, line 912): `section7_F9_N4_auth_optimal`.

## Formalization Notes

None. Benign source presentation typos in the text of Example 5(A) and 5(C) (where `\sigma^4` was
printed as `\sigma^3`) and Section VII (where `$W_0, W_1$` was printed as `$W_1, W_2$`) are noted
in `README.md`; all algebraic formulas in Example 5 are exact.
-/

namespace Papers.arxiv_2506_11349

open Finset MvPolynomial

public section

/-! ### Private congruence and monomial-expansion helpers -/

section Helpers

private lemma indexedCompleteWeightEnumerator_congr
    {F E κ : Type*} [Field F] [Field E] [Algebra F E] [Fintype κ]
    (u : κ → F) (γ : E) {N N' n n' : ℕ} (hN : N = N') (hn : n = n') :
    Set.indexedCompleteWeightEnumerator u (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      Set.indexedCompleteWeightEnumerator u
        (irreducibleCyclicCode F γ N' n' : Set (Fin n' → F)) := by
  subst hN; subst hn; rfl

private lemma weightDistribution_congr
    {F E : Type*} [Field F] [Field E] [Algebra F E] [DecidableEq F]
    (γ : E) {N N' n n' : ℕ} (hN : N = N') (hn : n = n') (w : ℕ) :
    Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
      Set.weightDistribution (irreducibleCyclicCode F γ N' n' : Set (Fin n' → F)) w := by
  subst hN; subst hn; rfl

private lemma finrank_congr
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (γ : E) {N N' n n' : ℕ} (hN : N = N') (hn : n = n') :
    Module.finrank F (irreducibleCyclicCode F γ N n) =
      Module.finrank F (irreducibleCyclicCode F γ N' n') := by
  subst hN; subst hn; rfl

private lemma isCyclicCode_congr
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (γ : E) {N N' n n' : ℕ} (hN : N = N') (hn : n = n') :
    TauCeti.IsCyclicCode (irreducibleCyclicCode F γ N n) ↔
      TauCeti.IsCyclicCode (irreducibleCyclicCode F γ N' n') := by
  subst hN; subst hn; exact Iff.rfl

private lemma rename_indexedCompleteWeightEnumerator {ι α κ₁ κ₂ : Type*}
    [Fintype ι] [Finite α] [Fintype κ₁] [Fintype κ₂]
    (e : κ₁ ≃ κ₂) (u : κ₁ → α) (C : Set (ι → α)) :
    MvPolynomial.rename e (Set.indexedCompleteWeightEnumerator u C) =
      Set.indexedCompleteWeightEnumerator (u ∘ e.symm) C := by
  have hC : C.Finite := Set.toFinite C
  rw [Set.indexedCompleteWeightEnumerator_eq_sum u hC,
    Set.indexedCompleteWeightEnumerator_eq_sum (u ∘ e.symm) hC, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [CodingTheory.completeWeightMonomial_def, CodingTheory.completeWeightMonomial_def, map_prod]
  refine Fintype.prod_equiv e _ _ fun j ↦ ?_
  simp [CodingTheory.indexedCompleteWeight_apply]

private lemma rename_finCongr_completeWeightMonomial {k m : ℕ} (h : k = m) (w : Fin k → ℕ) :
    MvPolynomial.rename (finCongr h) (CodingTheory.completeWeightMonomial w) =
      CodingTheory.completeWeightMonomial (w ∘ Fin.cast h.symm) := by
  subst h; simp [finCongr]

private lemma prod_fin7 {R : Type*} [CommMonoid R] (f : Fin 7 → R) :
    ∏ i : Fin 7, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← mul_assoc]; rfl

private lemma prod_fin8 {R : Type*} [CommMonoid R] (f : Fin 8 → R) :
    ∏ i : Fin 8, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← mul_assoc]; rfl

private lemma prod_fin10 {R : Type*} [CommMonoid R] (f : Fin 10 → R) :
    ∏ i : Fin 10, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← mul_assoc]; rfl

private lemma prod_fin15 {R : Type*} [CommMonoid R] (f : Fin 15 → R) :
    ∏ i : Fin 15, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 *
      f 9 * f 10 * f 11 * f 12 * f 13 * f 14 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← mul_assoc]; rfl

private lemma monom7_eq {w : Fin 7 → ℕ} {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (h : w = ![a0, a1, a2, a3, a4, a5, a6]) :
    CodingTheory.completeWeightMonomial w =
      MvPolynomial.X (0 : Fin 7) ^ a0 * MvPolynomial.X 1 ^ a1 *
        MvPolynomial.X 2 ^ a2 * MvPolynomial.X 3 ^ a3 * MvPolynomial.X 4 ^ a4 *
        MvPolynomial.X 5 ^ a5 * MvPolynomial.X 6 ^ a6 := by
  rw [h, CodingTheory.completeWeightMonomial_def, prod_fin7]; simp

private lemma monom8_eq {w : Fin 8 → ℕ} {a0 a1 a2 a3 a4 a5 a6 a7 : ℕ}
    (h : w = ![a0, a1, a2, a3, a4, a5, a6, a7]) :
    CodingTheory.completeWeightMonomial w =
      MvPolynomial.X (0 : Fin 8) ^ a0 * MvPolynomial.X 1 ^ a1 *
        MvPolynomial.X 2 ^ a2 * MvPolynomial.X 3 ^ a3 * MvPolynomial.X 4 ^ a4 *
        MvPolynomial.X 5 ^ a5 * MvPolynomial.X 6 ^ a6 * MvPolynomial.X 7 ^ a7 := by
  rw [h, CodingTheory.completeWeightMonomial_def, prod_fin8]; simp

private lemma monom10_eq {w : Fin 10 → ℕ} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ}
    (h : w = ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]) :
    CodingTheory.completeWeightMonomial w =
      MvPolynomial.X (0 : Fin 10) ^ a0 * MvPolynomial.X 1 ^ a1 *
        MvPolynomial.X 2 ^ a2 * MvPolynomial.X 3 ^ a3 * MvPolynomial.X 4 ^ a4 *
        MvPolynomial.X 5 ^ a5 * MvPolynomial.X 6 ^ a6 * MvPolynomial.X 7 ^ a7 *
        MvPolynomial.X 8 ^ a8 * MvPolynomial.X 9 ^ a9 := by
  rw [h, CodingTheory.completeWeightMonomial_def, prod_fin10]; simp

private lemma monom15_eq {w : Fin 15 → ℕ}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ}
    (h : w = ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]) :
    CodingTheory.completeWeightMonomial w =
      MvPolynomial.X (0 : Fin 15) ^ a0 * MvPolynomial.X 1 ^ a1 *
        MvPolynomial.X 2 ^ a2 * MvPolynomial.X 3 ^ a3 * MvPolynomial.X 4 ^ a4 *
        MvPolynomial.X 5 ^ a5 * MvPolynomial.X 6 ^ a6 * MvPolynomial.X 7 ^ a7 *
        MvPolynomial.X 8 ^ a8 * MvPolynomial.X 9 ^ a9 * MvPolynomial.X 10 ^ a10 *
        MvPolynomial.X 11 ^ a11 * MvPolynomial.X 12 ^ a12 * MvPolynomial.X 13 ^ a13 *
        MvPolynomial.X 14 ^ a14 := by
  rw [h, CodingTheory.completeWeightMonomial_def, prod_fin15]; simp

private lemma vecRepeat_finCongr {α : Type*} {n n' m m' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (h1 : n = n') (h2 : m = m') (v : Fin n → α) :
    vecRepeat m hn v ∘ Fin.cast h2.symm = vecRepeat m' hn' (v ∘ Fin.cast h1.symm) := by
  subst h1; subst h2; ext i; simp [vecRepeat_apply]

private lemma vecFold_finCongr {R : Type*} [AddCommMonoid R] {k k' l : ℕ}
    (hk : k = k') (V : Fin k → R) :
    vecFold V l = vecFold (V ∘ Fin.cast hk.symm) l := by
  subst hk; rfl

private lemma cyclicShiftEquiv_pow_finCongr {R : Type*} [Semiring R] {k m : ℕ} (hk : k = m)
    (j : ℕ) (v : Fin k → R) :
    (TauCeti.cyclicShiftEquiv R k ^ j) v ∘ Fin.cast hk.symm =
      (TauCeti.cyclicShiftEquiv R m ^ j) (v ∘ Fin.cast hk.symm) := by
  subst hk; rfl

private lemma F9_setup :
    Fintype.card E9 = Fintype.card F9 ^ 2 ∧ IsPrimitiveRoot γ9 (Fintype.card F9 ^ 2 - 1) ∧
      algebraMap F9 E9 α9 = γ9 ^ (Fintype.card F9 + 1) ∧ Odd (Fintype.card F9) := by
  refine ⟨by rw [card_E9, card_F9]; decide, ?_, ?_, by rw [card_F9]; decide⟩
  · rw [card_F9]; exact isPrimitiveRoot_gamma9
  · rw [card_F9]; exact algebraMap_alpha9

end Helpers

/-! ### Example 4: Explicit CWEs for $\mathcal{C}_{q-1}$ (`q = 8, 9, 11`) -/

section ExampleFour

/-- **Example 4(A)**: for `q = 8`, $\mathcal{C}_7$ is a `[9, 2]` one-weight
irreducible cyclic code of nonzero weight `8` and explicit indexed complete weight enumerator
`1 + 9 * ∑_{j=0}^6 Z^{σ^j(W)}`. -/
theorem example4A_F8_completeWeightEnumerator :
    let C := irreducibleCyclicCode F8 γ8 7 9
    let z : Fin 7 → MvPolynomial (Fin 7) ℤ := MvPolynomial.X
    TauCeti.IsCyclicCode C ∧ Module.finrank F8 C = 2 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (Fin 9 → F8)) w =
        if w = 0 then 1 else if w = 8 then 63 else 0) ∧
      Set.indexedCompleteWeightEnumerator (alphaOrderIdx α8 ∘ Fin.cast (by rw [card_F8]))
          (C : Set (Fin 9 → F8)) =
        1 + 9 * (
          z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 0 * z 3 ^ 0 * z 4 ^ 2 * z 5 ^ 2 * z 6 ^ 2 +
          z 0 ^ 2 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 0 * z 4 ^ 0 * z 5 ^ 2 * z 6 ^ 2 +
          z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 0 * z 5 ^ 0 * z 6 ^ 2 +
          z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 0 * z 4 ^ 2 * z 5 ^ 0 * z 6 ^ 0 +
          z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 0 * z 5 ^ 2 * z 6 ^ 0 +
          z 0 ^ 0 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 2 * z 5 ^ 0 * z 6 ^ 2 +
          z 0 ^ 2 * z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 2 * z 5 ^ 2 * z 6 ^ 0) := by
  dsimp only
  have hq2 : Fintype.card E8 = Fintype.card F8 ^ 2 := by rw [card_E8, card_F8]; decide
  have hγ : IsPrimitiveRoot γ8 (Fintype.card F8 ^ 2 - 1) := by
    rw [card_F8]; exact isPrimitiveRoot_gamma8
  have hα : algebraMap F8 E8 α8 = γ8 ^ (Fintype.card F8 + 1) := by
    rw [card_F8]; exact algebraMap_alpha8
  have hq_even : Even (Fintype.card F8) := by rw [card_F8]; decide
  have hN7 : Fintype.card F8 - 1 = 7 := by rw [card_F8]
  have hn9 : Fintype.card F8 + 1 = 9 := by rw [card_F8]
  have hc := (isCyclicCode_congr γ8 hN7 hn9).mp
    (isCyclicCode_irreducibleCyclicCode_sub_one hq2 hγ)
  have hf : Module.finrank F8 (irreducibleCyclicCode F8 γ8 7 9) = 2 :=
    (finrank_congr γ8 hN7 hn9).symm.trans (finrank_irreducibleCyclicCode_sub_one' hq2 hγ).2
  have hw : ∀ w : ℕ, Set.weightDistribution
      (irreducibleCyclicCode F8 γ8 7 9 : Set (Fin 9 → F8)) w =
      if w = 0 then 1 else if w = 8 then 63 else 0 := fun w ↦ by
    have hd := weightDistribution_irreducibleCyclicCode_sub_one_even hq2 hγ hq_even w
    rw [weightDistribution_congr γ8 hN7 hn9 w, card_F8] at hd
    simpa using hd
  refine ⟨hc, hf, hw, ?_⟩
  have hind := indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_even hq2 hγ hα hq_even
  rw [indexedCompleteWeightEnumerator_congr (alphaOrderIdx α8) γ8 hN7 hn9] at hind
  have hren := congrArg (MvPolynomial.rename (finCongr hN7)) hind
  rw [rename_indexedCompleteWeightEnumerator] at hren
  have hcast : (alphaOrderIdx α8 ∘ ⇑(finCongr hN7).symm) =
      alphaOrderIdx α8 ∘ Fin.cast (by rw [card_F8]) := rfl
  rw [hcast] at hren; rw [hren]
  simp only [map_add, map_one, map_mul, map_sum, MvPolynomial.rename_C,
    rename_finCongr_completeWeightMonomial hN7]
  have hsh : ∀ j : ℕ,
      (TauCeti.cyclicShiftEquiv ℕ (Fintype.card F8 - 1) ^ j) (weightVecEven α8) ∘
          Fin.cast (by rw [card_F8] : 7 = Fintype.card F8 - 1) =
        (TauCeti.cyclicShiftEquiv ℕ 7 ^ j) ![0, 2, 0, 0, 2, 2, 2] := fun j ↦ by
    rw [cyclicShiftEquiv_pow_finCongr hN7, ← weightVecEven_F8]
  simp_rw [hsh]
  rw [show (MvPolynomial.C ((Fintype.card F8 + 1 : ℕ) : ℤ) : MvPolynomial (Fin 7) ℤ) = 9 by
      rw [card_F8]; norm_num,
    hN7, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 0) ![0, 2, 0, 0, 2, 2, 2] =
      ![0, 2, 0, 0, 2, 2, 2]),
    monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 1) ![0, 2, 0, 0, 2, 2, 2] =
      ![2, 0, 2, 0, 0, 2, 2]),
    monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 2) ![0, 2, 0, 0, 2, 2, 2] =
      ![2, 2, 0, 2, 0, 0, 2]),
    monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 3) ![0, 2, 0, 0, 2, 2, 2] =
      ![2, 2, 2, 0, 2, 0, 0]),
    monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 4) ![0, 2, 0, 0, 2, 2, 2] =
      ![0, 2, 2, 2, 0, 2, 0]),
    monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 5) ![0, 2, 0, 0, 2, 2, 2] =
      ![0, 0, 2, 2, 2, 0, 2]),
    monom7_eq (by decide : (TauCeti.cyclicShiftEquiv ℕ 7 ^ 6) ![0, 2, 0, 0, 2, 2, 2] =
      ![2, 0, 0, 2, 2, 2, 0])]

/-- **Example 4(B)**: for `q = 9`, $\mathcal{C}_8$ is a `[10, 2]` two-weight
irreducible cyclic code of nonzero weights `8, 10`, shifted weight vectors `σ^j(W₀), σ^j(W₁)`, and
explicit complete weight enumerator `1 + 10 * ∑_{j=0}^3 (Z^{R(σ^j(W₀))} + Z^{R(σ^j(W₁))})`. -/
theorem example4B_F9_completeWeightEnumerator :
    let C := irreducibleCyclicCode F9 γ9 8 10
    let W0 := weightVecOddZero α9 ∘ Fin.cast (by rw [card_F9])
    let W1 := weightVecOddOne α9 ∘ Fin.cast (by rw [card_F9])
    let z : Fin 8 → MvPolynomial (Fin 8) ℤ := MvPolynomial.X
    (TauCeti.cyclicShiftEquiv ℕ 4 ^ 1) W0 = ![2, 1, 2, 0] ∧
      (TauCeti.cyclicShiftEquiv ℕ 4 ^ 2) W0 = ![0, 2, 1, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 4 ^ 3) W0 = ![2, 0, 2, 1] ∧
      (TauCeti.cyclicShiftEquiv ℕ 4 ^ 1) W1 = ![0, 0, 2, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 4 ^ 2) W1 = ![2, 0, 0, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 4 ^ 3) W1 = ![2, 2, 0, 0] ∧
      TauCeti.IsCyclicCode C ∧ Module.finrank F9 C = 2 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (Fin 10 → F9)) w =
        if w = 0 then 1 else if w = 8 then 40 else if w = 10 then 40 else 0) ∧
      Set.indexedCompleteWeightEnumerator (alphaOrderIdx α9 ∘ Fin.cast (by rw [card_F9]))
          (C : Set (Fin 10 → F9)) =
        1 + 10 * (
          (z 0 ^ 1 * z 1 ^ 2 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 1 * z 5 ^ 2 * z 6 ^ 0 * z 7 ^ 2 +
           z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 0 * z 4 ^ 0 * z 5 ^ 2 * z 6 ^ 2 * z 7 ^ 0) +
          (z 0 ^ 2 * z 1 ^ 1 * z 2 ^ 2 * z 3 ^ 0 * z 4 ^ 2 * z 5 ^ 1 * z 6 ^ 2 * z 7 ^ 0 +
           z 0 ^ 0 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 0 * z 5 ^ 0 * z 6 ^ 2 * z 7 ^ 2) +
          (z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 1 * z 3 ^ 2 * z 4 ^ 0 * z 5 ^ 2 * z 6 ^ 1 * z 7 ^ 2 +
           z 0 ^ 2 * z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 2 * z 5 ^ 0 * z 6 ^ 0 * z 7 ^ 2) +
          (z 0 ^ 2 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 1 * z 4 ^ 2 * z 5 ^ 0 * z 6 ^ 2 * z 7 ^ 1 +
           z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 0 * z 3 ^ 0 * z 4 ^ 2 * z 5 ^ 2 * z 6 ^ 0 * z 7 ^ 0)) := by
  dsimp only
  rw [weightVecOddZero_F9, weightVecOddOne_F9]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  obtain ⟨hq2, hγ, hα, hq_odd⟩ := F9_setup
  have hh_pos : 0 < (Fintype.card F9 - 1) / 2 := by rw [card_F9]; decide
  have hN8 : Fintype.card F9 - 1 = 8 := by rw [card_F9]
  have hn10 : Fintype.card F9 + 1 = 10 := by rw [card_F9]
  have hhalf4 : (Fintype.card F9 - 1) / 2 = 4 := by rw [card_F9]
  have hc := (isCyclicCode_congr γ9 hN8 hn10).mp
    (isCyclicCode_irreducibleCyclicCode_sub_one hq2 hγ)
  have hf : Module.finrank F9 (irreducibleCyclicCode F9 γ9 8 10) = 2 :=
    (finrank_congr γ9 hN8 hn10).symm.trans (finrank_irreducibleCyclicCode_sub_one' hq2 hγ).2
  have hw : ∀ w : ℕ, Set.weightDistribution
      (irreducibleCyclicCode F9 γ9 8 10 : Set (Fin 10 → F9)) w =
      if w = 0 then 1 else if w = 8 then 40 else if w = 10 then 40 else 0 := fun w ↦ by
    have hd := weightDistribution_irreducibleCyclicCode_sub_one_odd hq2 hγ hq_odd w
    rw [weightDistribution_congr γ9 hN8 hn10 w, card_F9] at hd
    simpa using hd
  refine ⟨hc, hf, hw, ?_⟩
  have hind := indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_odd
    hq2 hγ hα hq_odd hh_pos
  rw [indexedCompleteWeightEnumerator_congr (alphaOrderIdx α9) γ9 hN8 hn10] at hind
  have hren := congrArg (MvPolynomial.rename (finCongr hN8)) hind
  rw [rename_indexedCompleteWeightEnumerator] at hren
  have hcast : (alphaOrderIdx α9 ∘ ⇑(finCongr hN8).symm) =
      alphaOrderIdx α9 ∘ Fin.cast (by rw [card_F9]) := rfl
  rw [hcast] at hren; rw [hren]
  simp only [map_add, map_one, map_mul, map_sum, MvPolynomial.rename_C,
    rename_finCongr_completeWeightMonomial hN8]
  have hsh0 : ∀ j : ℕ,
      vecRepeat (Fintype.card F9 - 1) hh_pos
          ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F9 - 1) / 2) ^ j) (weightVecOddZero α9)) ∘
          Fin.cast (by rw [card_F9] : 8 = Fintype.card F9 - 1) =
        vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ j) ![1, 2, 0, 2]) := fun j ↦ by
    rw [vecRepeat_finCongr hh_pos (by decide) hhalf4 hN8,
      cyclicShiftEquiv_pow_finCongr hhalf4, ← weightVecOddZero_F9]
  have hsh1 : ∀ j : ℕ,
      vecRepeat (Fintype.card F9 - 1) hh_pos
          ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F9 - 1) / 2) ^ j) (weightVecOddOne α9)) ∘
          Fin.cast (by rw [card_F9] : 8 = Fintype.card F9 - 1) =
        vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ j) ![0, 2, 2, 0]) := fun j ↦ by
    rw [vecRepeat_finCongr hh_pos (by decide) hhalf4 hN8,
      cyclicShiftEquiv_pow_finCongr hhalf4, ← weightVecOddOne_F9]
  simp_rw [hsh0, hsh1]
  rw [show (MvPolynomial.C ((Fintype.card F9 + 1 : ℕ) : ℤ) : MvPolynomial (Fin 8) ℤ) = 10 by
      rw [card_F9]; norm_num,
    hhalf4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 0)
      ![1, 2, 0, 2]) = ![1, 2, 0, 2, 1, 2, 0, 2]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 0)
      ![0, 2, 2, 0]) = ![0, 2, 2, 0, 0, 2, 2, 0]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 1)
      ![1, 2, 0, 2]) = ![2, 1, 2, 0, 2, 1, 2, 0]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 1)
      ![0, 2, 2, 0]) = ![0, 0, 2, 2, 0, 0, 2, 2]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 2)
      ![1, 2, 0, 2]) = ![0, 2, 1, 2, 0, 2, 1, 2]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 2)
      ![0, 2, 2, 0]) = ![2, 0, 0, 2, 2, 0, 0, 2]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 3)
      ![1, 2, 0, 2]) = ![2, 0, 2, 1, 2, 0, 2, 1]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 4 ^ 3)
      ![0, 2, 2, 0]) = ![2, 2, 0, 0, 2, 2, 0, 0])]

section F11ExampleFourFive

local instance instFactPrime11_ex45 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Example 4(C)**: for `q = 11`, $\mathcal{C}_{10}$ is a `[12, 2]`
two-weight irreducible cyclic code of nonzero weights `10, 12`, shifted weight vectors
`σ^j(W₀), σ^j(W₁)`, and explicit complete weight enumerator
`1 + 12 * ∑_{j=0}^4 (Z^{R(σ^j(W₀))} + Z^{R(σ^j(W₁))})`. -/
theorem example4C_F11_completeWeightEnumerator :
    let C := irreducibleCyclicCode (ZMod 11) γ11 10 12
    let W0 := weightVecOddZero (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card])
    let W1 := weightVecOddOne (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card])
    let z : Fin 10 → MvPolynomial (Fin 10) ℤ := MvPolynomial.X
    (TauCeti.cyclicShiftEquiv ℕ 5 ^ 1) W0 = ![2, 2, 1, 0, 0] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) W0 = ![0, 2, 2, 1, 0] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 3) W0 = ![0, 0, 2, 2, 1] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 4) W0 = ![1, 0, 0, 2, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 1) W1 = ![2, 0, 2, 2, 0] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) W1 = ![0, 2, 0, 2, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 3) W1 = ![2, 0, 2, 0, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 4) W1 = ![2, 2, 0, 2, 0] ∧
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 11) C = 2 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (Fin 12 → ZMod 11)) w =
        if w = 0 then 1 else if w = 10 then 60 else if w = 12 then 60 else 0) ∧
      Set.indexedCompleteWeightEnumerator
          (alphaOrderIdx (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card]))
          (C : Set (Fin 12 → ZMod 11)) =
        1 + 12 * (
          (z 0 ^ 2 * z 1 ^ 1 * z 2 ^ 0 * z 3 ^ 0 * z 4 ^ 2 *
            z 5 ^ 2 * z 6 ^ 1 * z 7 ^ 0 * z 8 ^ 0 * z 9 ^ 2 +
           z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 0 * z 4 ^ 2 *
            z 5 ^ 0 * z 6 ^ 2 * z 7 ^ 2 * z 8 ^ 0 * z 9 ^ 2) +
          (z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 1 * z 3 ^ 0 * z 4 ^ 0 *
            z 5 ^ 2 * z 6 ^ 2 * z 7 ^ 1 * z 8 ^ 0 * z 9 ^ 0 +
           z 0 ^ 2 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 0 *
            z 5 ^ 2 * z 6 ^ 0 * z 7 ^ 2 * z 8 ^ 2 * z 9 ^ 0) +
          (z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 1 * z 4 ^ 0 *
            z 5 ^ 0 * z 6 ^ 2 * z 7 ^ 2 * z 8 ^ 1 * z 9 ^ 0 +
           z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 2 *
            z 5 ^ 0 * z 6 ^ 2 * z 7 ^ 0 * z 8 ^ 2 * z 9 ^ 2) +
          (z 0 ^ 0 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 1 *
            z 5 ^ 0 * z 6 ^ 0 * z 7 ^ 2 * z 8 ^ 2 * z 9 ^ 1 +
           z 0 ^ 2 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 0 * z 4 ^ 2 *
            z 5 ^ 2 * z 6 ^ 0 * z 7 ^ 2 * z 8 ^ 0 * z 9 ^ 2) +
          (z 0 ^ 1 * z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 2 *
            z 5 ^ 1 * z 6 ^ 0 * z 7 ^ 0 * z 8 ^ 2 * z 9 ^ 2 +
           z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 0 *
            z 5 ^ 2 * z 6 ^ 2 * z 7 ^ 0 * z 8 ^ 2 * z 9 ^ 0)) := by
  dsimp only
  have hW0 : weightVecOddZero (2 : ZMod 11) ∘
      Fin.cast (by rw [ZMod.card] : 5 = (Fintype.card (ZMod 11) - 1) / 2) = ![2, 1, 0, 0, 2] := by
    ext i; exact congr_fun weightVecOddZero_F11 ⟨i.1, i.2⟩
  have hW1 : weightVecOddOne (2 : ZMod 11) ∘
      Fin.cast (by rw [ZMod.card] : 5 = (Fintype.card (ZMod 11) - 1) / 2) = ![0, 2, 2, 0, 2] := by
    ext i; exact congr_fun weightVecOddOne_F11 ⟨i.1, i.2⟩
  rw [hW0, hW1]
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  have hq2 : Fintype.card E11 = Fintype.card (ZMod 11) ^ 2 := by
    rw [card_E11, ZMod.card]; decide
  have hγ : IsPrimitiveRoot γ11 (Fintype.card (ZMod 11) ^ 2 - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_gamma11
  have hα : algebraMap (ZMod 11) E11 (2 : ZMod 11) =
      γ11 ^ (Fintype.card (ZMod 11) + 1) := by
    rw [ZMod.card]; exact algebraMap_two_F11
  have hq_odd : Odd (Fintype.card (ZMod 11)) := by rw [ZMod.card]; decide
  have hh_pos : 0 < (Fintype.card (ZMod 11) - 1) / 2 := by rw [ZMod.card]; decide
  have hN10 : Fintype.card (ZMod 11) - 1 = 10 := by rw [ZMod.card]
  have hn12 : Fintype.card (ZMod 11) + 1 = 12 := by rw [ZMod.card]
  have hhalf5 : (Fintype.card (ZMod 11) - 1) / 2 = 5 := by rw [ZMod.card]
  have hc := (isCyclicCode_congr γ11 hN10 hn12).mp
    (isCyclicCode_irreducibleCyclicCode_sub_one hq2 hγ)
  have hf : Module.finrank (ZMod 11) (irreducibleCyclicCode (ZMod 11) γ11 10 12) = 2 :=
    (finrank_congr γ11 hN10 hn12).symm.trans (finrank_irreducibleCyclicCode_sub_one' hq2 hγ).2
  have hw : ∀ w : ℕ, Set.weightDistribution
      (irreducibleCyclicCode (ZMod 11) γ11 10 12 : Set (Fin 12 → ZMod 11)) w =
      if w = 0 then 1 else if w = 10 then 60 else if w = 12 then 60 else 0 := fun w ↦ by
    have hd := weightDistribution_irreducibleCyclicCode_sub_one_odd hq2 hγ hq_odd w
    rw [weightDistribution_congr γ11 hN10 hn12 w, ZMod.card] at hd
    simpa using hd
  refine ⟨hc, hf, hw, ?_⟩
  have hind := indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_odd
    hq2 hγ hα hq_odd hh_pos
  rw [indexedCompleteWeightEnumerator_congr (alphaOrderIdx (2 : ZMod 11)) γ11 hN10 hn12] at hind
  have hren := congrArg (MvPolynomial.rename (finCongr hN10)) hind
  rw [rename_indexedCompleteWeightEnumerator] at hren
  have hcast : (alphaOrderIdx (2 : ZMod 11) ∘ ⇑(finCongr hN10).symm) =
      alphaOrderIdx (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card]) := rfl
  rw [hcast] at hren; rw [hren]
  simp only [map_add, map_one, map_mul, map_sum, MvPolynomial.rename_C,
    rename_finCongr_completeWeightMonomial hN10]
  have hsh0 : ∀ j : ℕ,
      vecRepeat (Fintype.card (ZMod 11) - 1) hh_pos
          ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card (ZMod 11) - 1) / 2) ^ j)
            (weightVecOddZero (2 : ZMod 11))) ∘
          Fin.cast (by rw [ZMod.card] : 10 = Fintype.card (ZMod 11) - 1) =
        vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ j) ![2, 1, 0, 0, 2]) := by
    intro j
    rw [vecRepeat_finCongr hh_pos (by decide) hhalf5 hN10,
      cyclicShiftEquiv_pow_finCongr hhalf5]
    exact congrArg (vecRepeat 10 (by decide) ∘ (TauCeti.cyclicShiftEquiv ℕ 5 ^ j)) hW0
  have hsh1 : ∀ j : ℕ,
      vecRepeat (Fintype.card (ZMod 11) - 1) hh_pos
          ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card (ZMod 11) - 1) / 2) ^ j)
            (weightVecOddOne (2 : ZMod 11))) ∘
          Fin.cast (by rw [ZMod.card] : 10 = Fintype.card (ZMod 11) - 1) =
        vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ j) ![0, 2, 2, 0, 2]) := by
    intro j
    rw [vecRepeat_finCongr hh_pos (by decide) hhalf5 hN10,
      cyclicShiftEquiv_pow_finCongr hhalf5]
    exact congrArg (vecRepeat 10 (by decide) ∘ (TauCeti.cyclicShiftEquiv ℕ 5 ^ j)) hW1
  simp_rw [hsh0, hsh1]
  rw [show (MvPolynomial.C ((Fintype.card (ZMod 11) + 1 : ℕ) : ℤ) :
        MvPolynomial (Fin 10) ℤ) = 12 by rw [ZMod.card]; norm_num,
    hhalf5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 0)
      ![2, 1, 0, 0, 2]) = ![2, 1, 0, 0, 2, 2, 1, 0, 0, 2]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 0)
      ![0, 2, 2, 0, 2]) = ![0, 2, 2, 0, 2, 0, 2, 2, 0, 2]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 1)
      ![2, 1, 0, 0, 2]) = ![2, 2, 1, 0, 0, 2, 2, 1, 0, 0]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 1)
      ![0, 2, 2, 0, 2]) = ![2, 0, 2, 2, 0, 2, 0, 2, 2, 0]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 2)
      ![2, 1, 0, 0, 2]) = ![0, 2, 2, 1, 0, 0, 2, 2, 1, 0]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 2)
      ![0, 2, 2, 0, 2]) = ![0, 2, 0, 2, 2, 0, 2, 0, 2, 2]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 3)
      ![2, 1, 0, 0, 2]) = ![0, 0, 2, 2, 1, 0, 0, 2, 2, 1]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 3)
      ![0, 2, 2, 0, 2]) = ![2, 0, 2, 0, 2, 2, 0, 2, 0, 2]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 4)
      ![2, 1, 0, 0, 2]) = ![1, 0, 0, 2, 2, 1, 0, 0, 2, 2]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 4)
      ![0, 2, 2, 0, 2]) = ![2, 2, 0, 2, 0, 2, 2, 0, 2, 0])]

end F11ExampleFourFive

end ExampleFour

/-! ### Example 5: Explicit CWEs for $\mathcal{C}_N$ (`N ∣ q - 1`) -/

section ExampleFive

/-- **Example 5(A)**: for `(q, N) = (16, 5)`, $\mathcal{C}_5$ is a
`[51, 2]` one-weight irreducible cyclic code of nonzero weight `48`, with shifted folded vectors
`σ^j(G(W, 5))` and explicit indexed complete weight enumerator `1 + 51 * ∑_{j=0}^4 Z^{...}`. -/
theorem example5A_F16_completeWeightEnumerator :
    let C := irreducibleCyclicCode F16 γ16 5 51
    let GW := vecFold (weightVecEven α16 ∘ Fin.cast (by rw [card_F16] : 15 = Fintype.card F16 - 1))
      5
    let z : Fin 15 → MvPolynomial (Fin 15) ℤ := MvPolynomial.X
    GW = ![4, 4, 4, 0, 4] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 1) GW = ![4, 4, 4, 4, 0] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) GW = ![0, 4, 4, 4, 4] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 3) GW = ![4, 0, 4, 4, 4] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 4) GW = ![4, 4, 0, 4, 4] ∧
      TauCeti.IsCyclicCode C ∧ Module.finrank F16 C = 2 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (Fin 51 → F16)) w =
        if w = 0 then 1 else if w = 48 then 255 else 0) ∧
      Set.indexedCompleteWeightEnumerator (alphaOrderIdx α16 ∘ Fin.cast (by rw [card_F16]))
          (C : Set (Fin 51 → F16)) =
        1 + 51 * (
          (z 0 ^ 4 * z 1 ^ 4 * z 2 ^ 4 * z 3 ^ 0 * z 4 ^ 4 *
            z 5 ^ 4 * z 6 ^ 4 * z 7 ^ 4 * z 8 ^ 0 * z 9 ^ 4 *
            z 10 ^ 4 * z 11 ^ 4 * z 12 ^ 4 * z 13 ^ 0 * z 14 ^ 4) +
          (z 0 ^ 4 * z 1 ^ 4 * z 2 ^ 4 * z 3 ^ 4 * z 4 ^ 0 *
            z 5 ^ 4 * z 6 ^ 4 * z 7 ^ 4 * z 8 ^ 4 * z 9 ^ 0 *
            z 10 ^ 4 * z 11 ^ 4 * z 12 ^ 4 * z 13 ^ 4 * z 14 ^ 0) +
          (z 0 ^ 0 * z 1 ^ 4 * z 2 ^ 4 * z 3 ^ 4 * z 4 ^ 4 *
            z 5 ^ 0 * z 6 ^ 4 * z 7 ^ 4 * z 8 ^ 4 * z 9 ^ 4 *
            z 10 ^ 0 * z 11 ^ 4 * z 12 ^ 4 * z 13 ^ 4 * z 14 ^ 4) +
          (z 0 ^ 4 * z 1 ^ 0 * z 2 ^ 4 * z 3 ^ 4 * z 4 ^ 4 *
            z 5 ^ 4 * z 6 ^ 0 * z 7 ^ 4 * z 8 ^ 4 * z 9 ^ 4 *
            z 10 ^ 4 * z 11 ^ 0 * z 12 ^ 4 * z 13 ^ 4 * z 14 ^ 4) +
          (z 0 ^ 4 * z 1 ^ 4 * z 2 ^ 0 * z 3 ^ 4 * z 4 ^ 4 *
            z 5 ^ 4 * z 6 ^ 4 * z 7 ^ 0 * z 8 ^ 4 * z 9 ^ 4 *
            z 10 ^ 4 * z 11 ^ 4 * z 12 ^ 0 * z 13 ^ 4 * z 14 ^ 4)) := by
  dsimp only
  rw [weightVecEven_F16]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hq2 : Fintype.card E16 = Fintype.card F16 ^ 2 := by rw [card_E16, card_F16]; decide
  have hγ : IsPrimitiveRoot γ16 (Fintype.card F16 ^ 2 - 1) := by
    rw [card_F16]; exact isPrimitiveRoot_gamma16
  have hα : algebraMap F16 E16 α16 = γ16 ^ (Fintype.card F16 + 1) := by
    rw [card_F16]; exact algebraMap_alpha16
  have hq_even : Even (Fintype.card F16) := by rw [card_F16]; decide
  have hN_dvd : 5 ∣ Fintype.card F16 - 1 := by rw [card_F16]; decide
  have hnN : 51 * 5 = Fintype.card F16 ^ 2 - 1 := by rw [card_F16]; decide
  have hN15 : Fintype.card F16 - 1 = 15 := by rw [card_F16]
  have hthm := theorem_four_completeWeightDistribution hq2 hγ hα (by decide : 0 < 5) hN_dvd hnN
  have hc := hthm.2.1
  have hf := hthm.2.2.2.1
  have h4 := hthm.2.2.2.2.1 hq_even
  have hw : ∀ w : ℕ, Set.weightDistribution
      (irreducibleCyclicCode F16 γ16 5 51 : Set (Fin 51 → F16)) w =
      if w = 0 then 1 else if w = 48 then 255 else 0 := fun w ↦ by
    have hd := h4.1 w; rw [card_F16] at hd; simpa using hd
  refine ⟨hc, hf, hw, ?_⟩
  have hind := h4.2
  have hren := congrArg (MvPolynomial.rename (finCongr hN15)) hind
  rw [rename_indexedCompleteWeightEnumerator] at hren
  have hcast : (alphaOrderIdx α16 ∘ ⇑(finCongr hN15).symm) =
      alphaOrderIdx α16 ∘ Fin.cast (by rw [card_F16]) := rfl
  rw [hcast] at hren; rw [hren]
  simp only [map_add, map_one, map_mul, map_sum, MvPolynomial.rename_C,
    rename_finCongr_completeWeightMonomial hN15]
  have hsh : ∀ j : ℕ,
      vecRepeat (Fintype.card F16 - 1) (by decide)
          ((TauCeti.cyclicShiftEquiv ℕ 5 ^ j) (vecFold (weightVecEven α16) 5)) ∘
          Fin.cast (by rw [card_F16] : 15 = Fintype.card F16 - 1) =
        vecRepeat 15 (by decide)
          ((TauCeti.cyclicShiftEquiv ℕ 5 ^ j)
            (vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5)) := fun j ↦ by
    have hfold : vecFold (weightVecEven α16) 5 =
        vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5 := by
      rw [vecFold_finCongr hN15]
      exact congrArg (fun v : Fin 15 → ℕ ↦ vecFold v 5) weightVecEven_F16
    rw [vecRepeat_finCongr (by decide) (by decide) (rfl : 5 = 5) hN15, hfold]
    simp only [Fin.cast_refl, Function.comp_id]
  simp_rw [hsh]
  rw [show (MvPolynomial.C ((51 : ℕ) : ℤ) : MvPolynomial (Fin 15) ℤ) = 51 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [monom15_eq (by decide : vecRepeat 15 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 0)
        (vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5)) =
      ![4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4]),
    monom15_eq (by decide : vecRepeat 15 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 1)
        (vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5)) =
      ![4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0]),
    monom15_eq (by decide : vecRepeat 15 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 2)
        (vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5)) =
      ![0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4]),
    monom15_eq (by decide : vecRepeat 15 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 3)
        (vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5)) =
      ![4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4]),
    monom15_eq (by decide : vecRepeat 15 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 4)
        (vecFold ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] 5)) =
      ![4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4])]

/-- **Example 5(B)**: for `(q, N) = (9, 4)`, $\mathcal{C}_4$ is a
`[20, 2]` two-weight irreducible cyclic code of nonzero weights `16, 20`, with
`G(W₀, 2) = (1, 4)`, `G(W₁, 2) = (2, 2)`, and explicit indexed complete weight enumerator
`1 + 20 * (z₀z₁⁴…z₇⁴ + 2*z₀²z₁²…z₇² + z₀⁴z₁¹…z₇¹)`. -/
theorem example5B_F9_completeWeightEnumerator :
    let C := irreducibleCyclicCode F9 γ9 4 20
    let GW0 := vecFold (weightVecOddZero α9 ∘ Fin.cast (by rw [card_F9] : 4 = _)) 2
    let GW1 := vecFold (weightVecOddOne α9 ∘ Fin.cast (by rw [card_F9] : 4 = _)) 2
    let z : Fin 8 → MvPolynomial (Fin 8) ℤ := MvPolynomial.X
    GW0 = ![1, 4] ∧ GW1 = ![2, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 2 ^ 1) GW0 = ![4, 1] ∧
      (TauCeti.cyclicShiftEquiv ℕ 2 ^ 1) GW1 = ![2, 2] ∧
      TauCeti.IsCyclicCode C ∧ Module.finrank F9 C = 2 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (Fin 20 → F9)) w =
        if w = 0 then 1 else if w = 16 then 40 else if w = 20 then 40 else 0) ∧
      Set.indexedCompleteWeightEnumerator (alphaOrderIdx α9 ∘ Fin.cast (by rw [card_F9]))
          (C : Set (Fin 20 → F9)) =
        1 + 20 * (
          z 0 ^ 1 * z 1 ^ 4 * z 2 ^ 1 * z 3 ^ 4 * z 4 ^ 1 * z 5 ^ 4 * z 6 ^ 1 * z 7 ^ 4 +
          2 * (z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 2 * z 5 ^ 2 * z 6 ^ 2 * z 7 ^ 2) +
          z 0 ^ 4 * z 1 ^ 1 * z 2 ^ 4 * z 3 ^ 1 * z 4 ^ 4 * z 5 ^ 1 * z 6 ^ 4 * z 7 ^ 1) := by
  dsimp only
  rw [weightVecOddZero_F9, weightVecOddOne_F9]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  obtain ⟨hq2, hγ, hα, hq_odd⟩ := F9_setup
  have hN_even : Even 4 := ⟨2, rfl⟩
  have hN_dvd : 4 ∣ Fintype.card F9 - 1 := by rw [card_F9]; decide
  have hnN : 20 * 4 = Fintype.card F9 ^ 2 - 1 := by rw [card_F9]; decide
  have hN8 : Fintype.card F9 - 1 = 8 := by rw [card_F9]
  have hhalf4 : (Fintype.card F9 - 1) / 2 = 4 := by rw [card_F9]
  have hthm := theorem_four_completeWeightDistribution hq2 hγ hα (by decide : 0 < 4) hN_dvd hnN
  have hc := hthm.2.1
  have hf := hthm.2.2.2.1
  have h4 := hthm.2.2.2.2.2.1 hq_odd hN_even (by decide)
  have hw : ∀ w : ℕ, Set.weightDistribution
      (irreducibleCyclicCode F9 γ9 4 20 : Set (Fin 20 → F9)) w =
      if w = 0 then 1 else if w = 16 then 40 else if w = 20 then 40 else 0 := fun w ↦ by
    have hd := h4.1 w; rw [card_F9] at hd; simpa using hd
  refine ⟨hc, hf, hw, ?_⟩
  have hind := h4.2
  have hren := congrArg (MvPolynomial.rename (finCongr hN8)) hind
  rw [rename_indexedCompleteWeightEnumerator] at hren
  have hcast : (alphaOrderIdx α9 ∘ ⇑(finCongr hN8).symm) =
      alphaOrderIdx α9 ∘ Fin.cast (by rw [card_F9]) := rfl
  rw [hcast] at hren; rw [hren]
  simp only [map_add, map_one, map_mul, map_sum, MvPolynomial.rename_C,
    rename_finCongr_completeWeightMonomial hN8]
  have hsh0 : ∀ j : ℕ,
      vecRepeat (Fintype.card F9 - 1) (by decide)
          ((TauCeti.cyclicShiftEquiv ℕ (4 / 2) ^ j) (vecFold (weightVecOddZero α9) (4 / 2))) ∘
          Fin.cast (by rw [card_F9] : 8 = Fintype.card F9 - 1) =
        vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ j) (vecFold ![1, 2, 0, 2] 2)) := by
    intro j
    have hfold : vecFold (weightVecOddZero α9) (4 / 2) = vecFold ![1, 2, 0, 2] 2 := by
      change vecFold (weightVecOddZero α9) 2 = vecFold ![1, 2, 0, 2] 2
      rw [vecFold_finCongr hhalf4]
      exact congrArg (fun v : Fin 4 → ℕ ↦ vecFold v 2) weightVecOddZero_F9
    rw [vecRepeat_finCongr (by decide) (by decide) (rfl : 2 = 2) hN8, hfold]
    simp only [Fin.cast_refl, Function.comp_id]
  have hsh1 : ∀ j : ℕ,
      vecRepeat (Fintype.card F9 - 1) (by decide)
          ((TauCeti.cyclicShiftEquiv ℕ (4 / 2) ^ j) (vecFold (weightVecOddOne α9) (4 / 2))) ∘
          Fin.cast (by rw [card_F9] : 8 = Fintype.card F9 - 1) =
        vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ j) (vecFold ![0, 2, 2, 0] 2)) := by
    intro j
    have hfold : vecFold (weightVecOddOne α9) (4 / 2) = vecFold ![0, 2, 2, 0] 2 := by
      change vecFold (weightVecOddOne α9) 2 = vecFold ![0, 2, 2, 0] 2
      rw [vecFold_finCongr hhalf4]
      exact congrArg (fun v : Fin 4 → ℕ ↦ vecFold v 2) weightVecOddOne_F9
    rw [vecRepeat_finCongr (by decide) (by decide) (rfl : 2 = 2) hN8, hfold]
    simp only [Fin.cast_refl, Function.comp_id]
  simp_rw [hsh0, hsh1]
  rw [show (MvPolynomial.C ((20 : ℕ) : ℤ) : MvPolynomial (Fin 8) ℤ) = 20 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ 0)
      (vecFold ![1, 2, 0, 2] 2)) = ![1, 4, 1, 4, 1, 4, 1, 4]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ 0)
      (vecFold ![0, 2, 2, 0] 2)) = ![2, 2, 2, 2, 2, 2, 2, 2]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ 1)
      (vecFold ![1, 2, 0, 2] 2)) = ![4, 1, 4, 1, 4, 1, 4, 1]),
    monom8_eq (by decide : vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ 1)
      (vecFold ![0, 2, 2, 0] 2)) = ![2, 2, 2, 2, 2, 2, 2, 2])]
  ring

section F11ExampleFiveC

local instance instFactPrime11_ex5c : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Example 5(C)**: for `(q, N) = (11, 5)` (`e = 2`), $\mathcal{C}_5$ is
a `[24, 2]` one-weight irreducible cyclic code of nonzero weight `22`, with
`G(W₀ + σ²(W₁), 5) = (2, 3, 0, 2, 4)`, shifts `σ^j(...)`, and explicit indexed complete weight
enumerator `1 + 24 * ∑_{j=0}^4 Z^{...}`. -/
theorem example5C_F11_completeWeightEnumerator :
    let C := irreducibleCyclicCode (ZMod 11) γ11 5 24
    let G01 := vecFold (weightVecOddZero (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card]) +
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2)
        (weightVecOddOne (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card]))) 5
    let z : Fin 10 → MvPolynomial (Fin 10) ℤ := MvPolynomial.X
    G01 = ![2, 3, 0, 2, 4] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 1) G01 = ![4, 2, 3, 0, 2] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) G01 = ![2, 4, 2, 3, 0] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 3) G01 = ![0, 2, 4, 2, 3] ∧
      (TauCeti.cyclicShiftEquiv ℕ 5 ^ 4) G01 = ![3, 0, 2, 4, 2] ∧
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 11) C = 2 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (Fin 24 → ZMod 11)) w =
        if w = 0 then 1 else if w = 22 then 120 else 0) ∧
      Set.indexedCompleteWeightEnumerator
          (alphaOrderIdx (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card]))
          (C : Set (Fin 24 → ZMod 11)) =
        1 + 24 * (
          (z 0 ^ 2 * z 1 ^ 3 * z 2 ^ 0 * z 3 ^ 2 * z 4 ^ 4 *
            z 5 ^ 2 * z 6 ^ 3 * z 7 ^ 0 * z 8 ^ 2 * z 9 ^ 4) +
          (z 0 ^ 4 * z 1 ^ 2 * z 2 ^ 3 * z 3 ^ 0 * z 4 ^ 2 *
            z 5 ^ 4 * z 6 ^ 2 * z 7 ^ 3 * z 8 ^ 0 * z 9 ^ 2) +
          (z 0 ^ 2 * z 1 ^ 4 * z 2 ^ 2 * z 3 ^ 3 * z 4 ^ 0 *
            z 5 ^ 2 * z 6 ^ 4 * z 7 ^ 2 * z 8 ^ 3 * z 9 ^ 0) +
          (z 0 ^ 0 * z 1 ^ 2 * z 2 ^ 4 * z 3 ^ 2 * z 4 ^ 3 *
            z 5 ^ 0 * z 6 ^ 2 * z 7 ^ 4 * z 8 ^ 2 * z 9 ^ 3) +
          (z 0 ^ 3 * z 1 ^ 0 * z 2 ^ 2 * z 3 ^ 4 * z 4 ^ 2 *
            z 5 ^ 3 * z 6 ^ 0 * z 7 ^ 2 * z 8 ^ 4 * z 9 ^ 2)) := by
  dsimp only
  have hW0 : weightVecOddZero (2 : ZMod 11) ∘
      Fin.cast (by rw [ZMod.card] : 5 = (Fintype.card (ZMod 11) - 1) / 2) = ![2, 1, 0, 0, 2] := by
    ext i; exact congr_fun weightVecOddZero_F11 ⟨i.1, i.2⟩
  have hW1 : weightVecOddOne (2 : ZMod 11) ∘
      Fin.cast (by rw [ZMod.card] : 5 = (Fintype.card (ZMod 11) - 1) / 2) = ![0, 2, 2, 0, 2] := by
    ext i; exact congr_fun weightVecOddOne_F11 ⟨i.1, i.2⟩
  rw [hW0, hW1]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hq2 : Fintype.card E11 = Fintype.card (ZMod 11) ^ 2 := by
    rw [card_E11, ZMod.card]; decide
  have hγ : IsPrimitiveRoot γ11 (Fintype.card (ZMod 11) ^ 2 - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_gamma11
  have hα : algebraMap (ZMod 11) E11 (2 : ZMod 11) =
      γ11 ^ (Fintype.card (ZMod 11) + 1) := by
    rw [ZMod.card]; exact algebraMap_two_F11
  have hq_odd : Odd (Fintype.card (ZMod 11)) := by rw [ZMod.card]; decide
  have hN_odd : Odd 5 := ⟨2, rfl⟩
  have hN_dvd : 5 ∣ Fintype.card (ZMod 11) - 1 := by rw [ZMod.card]; decide
  have hnN : 24 * 5 = Fintype.card (ZMod 11) ^ 2 - 1 := by rw [ZMod.card]; decide
  have hN10 : Fintype.card (ZMod 11) - 1 = 10 := by rw [ZMod.card]
  have hhalf5 : (Fintype.card (ZMod 11) - 1) / 2 = 5 := by rw [ZMod.card]
  have hthm := theorem_four_completeWeightDistribution hq2 hγ hα (by decide : 0 < 5) hN_dvd hnN
  have hc := hthm.2.1
  have hf := hthm.2.2.2.1
  have h4 := hthm.2.2.2.2.2.2 hq_odd hN_odd
  have hw : ∀ w : ℕ, Set.weightDistribution
      (irreducibleCyclicCode (ZMod 11) γ11 5 24 : Set (Fin 24 → ZMod 11)) w =
      if w = 0 then 1 else if w = 22 then 120 else 0 := fun w ↦ by
    have hd := h4.1 w; rw [ZMod.card] at hd; simpa using hd
  refine ⟨hc, hf, hw, ?_⟩
  have hind := h4.2
  have hren := congrArg (MvPolynomial.rename (finCongr hN10)) hind
  rw [rename_indexedCompleteWeightEnumerator] at hren
  have hcast : (alphaOrderIdx (2 : ZMod 11) ∘ ⇑(finCongr hN10).symm) =
      alphaOrderIdx (2 : ZMod 11) ∘ Fin.cast (by rw [ZMod.card]) := rfl
  rw [hcast] at hren; rw [hren]
  simp only [map_add, map_one, map_mul, map_sum, MvPolynomial.rename_C,
    rename_finCongr_completeWeightMonomial hN10]
  rw [show (5 - 1) / 2 = 2 by decide]
  have hsh : ∀ j : ℕ,
      vecRepeat (Fintype.card (ZMod 11) - 1) (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ j)
        (vecFold (weightVecOddZero (2 : ZMod 11) +
          (TauCeti.cyclicShiftEquiv ℕ ((Fintype.card (ZMod 11) - 1) / 2) ^ 2)
            (weightVecOddOne (2 : ZMod 11))) 5)) ∘
          Fin.cast (by rw [ZMod.card] : 10 = Fintype.card (ZMod 11) - 1) =
        vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ j)
          (vecFold (![2, 1, 0, 0, 2] +
            (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5)) := fun j ↦ by
    have hfold : vecFold (weightVecOddZero (2 : ZMod 11) +
        (TauCeti.cyclicShiftEquiv ℕ ((Fintype.card (ZMod 11) - 1) / 2) ^ 2)
          (weightVecOddOne (2 : ZMod 11))) 5 =
        vecFold (![2, 1, 0, 0, 2] + (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5 := by
      rw [vecFold_finCongr hhalf5]
      refine congrArg (fun v : Fin 5 → ℕ ↦ vecFold v 5) (funext fun k ↦ ?_)
      simp only [Function.comp_apply, Pi.add_apply]
      refine congrArg₂ (· + ·) (congr_fun hW0 k) ?_
      exact congr_fun ((cyclicShiftEquiv_pow_finCongr hhalf5 2 _).trans
        (congrArg (fun x ↦ (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) x) hW1)) k
    rw [vecRepeat_finCongr (by decide) (by decide) (rfl : 5 = 5) hN10, hfold]
    simp only [Fin.cast_refl, Function.comp_id]
  simp_rw [hsh]
  rw [show (MvPolynomial.C ((24 : ℕ) : ℤ) : MvPolynomial (Fin 10) ℤ) = 24 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 0)
        (vecFold (![2, 1, 0, 0, 2] +
          (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5)) =
      ![2, 3, 0, 2, 4, 2, 3, 0, 2, 4]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 1)
        (vecFold (![2, 1, 0, 0, 2] +
          (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5)) =
      ![4, 2, 3, 0, 2, 4, 2, 3, 0, 2]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 2)
        (vecFold (![2, 1, 0, 0, 2] +
          (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5)) =
      ![2, 4, 2, 3, 0, 2, 4, 2, 3, 0]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 3)
        (vecFold (![2, 1, 0, 0, 2] +
          (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5)) =
      ![0, 2, 4, 2, 3, 0, 2, 4, 2, 3]),
    monom10_eq (by decide : vecRepeat 10 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 5 ^ 4)
        (vecFold (![2, 1, 0, 0, 2] +
          (TauCeti.cyclicShiftEquiv ℕ 5 ^ 2) ![0, 2, 2, 0, 2]) 5)) =
      ![3, 0, 2, 4, 2, 3, 0, 2, 4, 2])]

end F11ExampleFiveC

end ExampleFive

/-! ### Section VII: Optimal authentication code from `C_4 / F_9` -/

section SectionSevenConclusions

/-- **Section VII**: the systematic Cartesian authentication code based on
the `[20, 2, 16]` irreducible cyclic code $\mathcal{C}_4$ over $\mathbb{F}_9$ is optimal
(`¬ IsAlmostOptimalLinearAuthCode`) with `P_I = 1 / 9` and `P_S = 2 / 10`. -/
theorem section7_F9_N4_auth_optimal {S : Type*} [Fintype S]
    (enc : S ≃ irreducibleCyclicCode F9 γ9 4 20) :
    let C := irreducibleCyclicCode F9 γ9 4 20
    Set.hammingMinDist (C : Set (Fin 20 → F9)) = 16 ∧
      CodingTheory.impersonationProb (irreducibleCyclicAuthRule F9 γ9 4 20 enc) = 1 / 9 ∧
      CodingTheory.substitutionProb (irreducibleCyclicAuthRule F9 γ9 4 20 enc) = 2 / 10 ∧
      CodingTheory.IsOptimalLinearAuthCode C enc ∧
      ¬ CodingTheory.IsAlmostOptimalLinearAuthCode C enc := by
  dsimp only
  obtain ⟨hq2, hγ, hα, hq_odd⟩ := F9_setup
  have hα_prim : IsPrimitiveRoot α9 (Fintype.card F9 - 1) := isPrimitiveRoot_alpha hq2 hγ hα
  have hN_even : Even 4 := ⟨2, rfl⟩
  have hN_dvd : 4 ∣ Fintype.card F9 - 1 := by rw [card_F9]; decide
  have hnN : 20 * 4 = Fintype.card F9 ^ 2 - 1 := by rw [card_F9]; decide
  have hcw : ∀ a : E9, a ≠ 0 →
      (CodingTheory.indexedCompleteWeight (alphaOrderIdx α9) (traceCodeword F9 γ9 4 20 a) ∘
          Fin.cast (by rw [card_F9]) = ![1, 4, 1, 4, 1, 4, 1, 4]) ∨
      (CodingTheory.indexedCompleteWeight (alphaOrderIdx α9) (traceCodeword F9 γ9 4 20 a) ∘
          Fin.cast (by rw [card_F9]) = ![4, 1, 4, 1, 4, 1, 4, 1]) ∨
      (CodingTheory.indexedCompleteWeight (alphaOrderIdx α9) (traceCodeword F9 γ9 4 20 a) ∘
          Fin.cast (by rw [card_F9]) = ![2, 2, 2, 2, 2, 2, 2, 2]) := fun a ha ↦ by
    obtain ⟨i, hi_lt, rfl⟩ := exists_pow_eq_of_isPrimitiveRoot (hq2 ▸ hγ) ha
    set r := i % 4; set j := r / 2; set v := r % 2
    have hr_lt : r < 4 := Nat.mod_lt i (by decide)
    have hrv : r = 2 * j + v := (Nat.div_add_mod r 2).symm
    have hcw' := indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass
      hq2 hγ hα hq_odd hN_even (by decide : 0 < 4 / 2) hN_dvd hnN (i := i) (j := j) (v := v)
      (Nat.mod_lt r (by decide)) hrv (a := γ9 ^ i) ⟨0, by simp⟩
    have hcw8 : CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
          (traceCodeword F9 γ9 4 20 (γ9 ^ i)) ∘ Fin.cast (by rw [card_F9]) =
        vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ j)
          (vecFold (if v = 0 then weightVecOddZero α9 ∘ Fin.cast (by rw [card_F9])
            else weightVecOddOne α9 ∘ Fin.cast (by rw [card_F9])) 2)) := by
      ext k; simp only [Function.comp_apply, hcw', vecRepeat_apply, Fin.val_cast]
      rw [cyclicShiftEquiv_pow_apply_eq (by decide), cyclicShiftEquiv_pow_apply_eq (by decide)]
      simp only [vecFold_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> rfl
    rw [weightVecOddZero_F9, weightVecOddOne_F9] at hcw8
    have hj_cases : j = 0 ∨ j = 1 := by omega
    have hv_cases : v = 0 ∨ v = 1 := by omega
    rcases hj_cases with hj | hj <;> rcases hv_cases with hv | hv <;> rw [hj, hv] at hcw8
    · exact Or.inl (hcw8.trans (by decide))
    · exact Or.inr (Or.inr (hcw8.trans (by decide)))
    · exact Or.inr (Or.inl (hcw8.trans (by decide)))
    · exact Or.inr (Or.inr (hcw8.trans (by decide)))
  have hnorm_mem : ∀ a : E9, a ≠ 0 →
      hammingNorm (traceCodeword F9 γ9 4 20 a) = 20 ∨
      hammingNorm (traceCodeword F9 γ9 4 20 a) = 16 := fun a ha ↦ by
    have hsum := CodingTheory.sum_indexedCompleteWeight_eq_hammingNorm
      (alphaOrderIdx_ne_zero hα_prim) (alphaOrderIdx_injective hα_prim)
      (alphaOrderIdx_surjective hα_prim) (traceCodeword F9 γ9 4 20 a)
    have hsum_cast : ∑ k : Fin 8, (CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
        (traceCodeword F9 γ9 4 20 a) ∘ Fin.cast (by rw [card_F9])) k =
        hammingNorm (traceCodeword F9 γ9 4 20 a) := by
      rw [← hsum]
      exact (Fintype.sum_equiv (finCongr (by rw [card_F9] : Fintype.card F9 - 1 = 8)).symm
        _ _ fun _ ↦ rfl).symm
    rcases hcw a ha with h1 | h2 | h3
    · rw [h1] at hsum_cast; exact Or.inl (by rw [← hsum_cast]; decide)
    · rw [h2] at hsum_cast; exact Or.inl (by rw [← hsum_cast]; decide)
    · rw [h3] at hsum_cast; exact Or.inr (by rw [← hsum_cast]; decide)
  have h_γ_cw : CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
      (traceCodeword F9 γ9 4 20 γ9) ∘ Fin.cast (by rw [card_F9]) = ![2, 2, 2, 2, 2, 2, 2, 2] := by
    have hcw' := indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass
      hq2 hγ hα hq_odd hN_even (by decide : 0 < 4 / 2) hN_dvd hnN (i := 1) (j := 0) (v := 1)
      (by decide) (by decide) (a := γ9) ⟨0, by simp⟩
    have hcw8 : CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
          (traceCodeword F9 γ9 4 20 γ9) ∘ Fin.cast (by rw [card_F9]) =
        vecRepeat 8 (by decide) ((TauCeti.cyclicShiftEquiv ℕ 2 ^ 0)
          (vecFold (weightVecOddOne α9 ∘ Fin.cast (by rw [card_F9])) 2)) := by
      ext k; simp only [Function.comp_apply, hcw', vecRepeat_apply, Fin.val_cast]
      rw [cyclicShiftEquiv_pow_apply_eq (by decide), cyclicShiftEquiv_pow_apply_eq (by decide)]
      simp only [vecFold_apply, Nat.one_ne_zero, ↓reduceIte]; rfl
    rw [weightVecOddOne_F9] at hcw8
    exact hcw8.trans (by decide)
  have h_γ_ne : traceCodeword F9 γ9 4 20 γ9 ≠ 0 := fun h0 ↦ by
    have hk := congrFun h_γ_cw 0
    rw [Function.comp_apply, h0, CodingTheory.indexedCompleteWeight_apply,
      CodingTheory.wordSymbolCount_zero_of_ne (alphaOrderIdx_ne_zero hα_prim _)] at hk
    revert hk; decide
  have h_γ_norm : hammingNorm (traceCodeword F9 γ9 4 20 γ9) = 16 := by
    have hsum := CodingTheory.sum_indexedCompleteWeight_eq_hammingNorm
      (alphaOrderIdx_ne_zero hα_prim) (alphaOrderIdx_injective hα_prim)
      (alphaOrderIdx_surjective hα_prim) (traceCodeword F9 γ9 4 20 γ9)
    have hsum_cast : ∑ k : Fin 8, (CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
        (traceCodeword F9 γ9 4 20 γ9) ∘ Fin.cast (by rw [card_F9])) k =
        hammingNorm (traceCodeword F9 γ9 4 20 γ9) := by
      rw [← hsum]
      exact (Fintype.sum_equiv (finCongr (by rw [card_F9] : Fintype.card F9 - 1 = 8)).symm
        _ _ fun _ ↦ rfl).symm
    rw [h_γ_cw] at hsum_cast; rw [← hsum_cast]; decide
  have hd : Set.hammingMinDist (irreducibleCyclicCode F9 γ9 4 20 : Set (Fin 20 → F9)) = 16 := by
    have hbot : (irreducibleCyclicCode F9 γ9 4 20).toAddSubgroup ≠ ⊥ := fun h ↦
      h_γ_ne (AddSubgroup.mem_bot.mp (by
        rw [← h]; exact traceCodeword_mem_irreducibleCyclicCode F9 γ9 4 20 γ9))
    refine le_antisymm ?_ ((Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun v hv hv_ne ↦ ?_)
    · exact (Set.hammingMinDist_le_hammingNorm (irreducibleCyclicCode F9 γ9 4 20).zero_mem
        (traceCodeword_mem_irreducibleCyclicCode F9 γ9 4 20 γ9) h_γ_ne).trans_eq h_γ_norm
    · obtain ⟨a, rfl⟩ := mem_irreducibleCyclicCode_iff.mp hv
      have ha_ne : a ≠ 0 := fun ha0 ↦ hv_ne (by subst ha0; ext k; simp)
      rcases hnorm_mem a ha_ne with h20 | h16 <;> omega
  have hle : ∀ c ∈ irreducibleCyclicCode F9 γ9 4 20, c ≠ 0 → ∀ u : F9,
      CodingTheory.wordSymbolCount c u ≤ 4 := fun c hc hc_ne u ↦ by
    obtain ⟨a, rfl⟩ := mem_irreducibleCyclicCode_iff.mp hc
    have ha_ne : a ≠ 0 := fun ha0 ↦ hc_ne (by subst ha0; ext k; simp)
    by_cases hu : u = 0
    · subst hu
      rw [CodingTheory.wordSymbolCount_zero_eq_card_sub_hammingNorm, Fintype.card_fin]
      rcases hnorm_mem a ha_ne with h20 | h16 <;> omega
    · obtain ⟨j, hj⟩ := alphaOrderIdx_surjective hα_prim u hu
      rw [← hj, ← CodingTheory.indexedCompleteWeight_apply]
      have hj_le : ∀ w : Fin 8 → ℕ,
          CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
            (traceCodeword F9 γ9 4 20 a) ∘ Fin.cast (by rw [card_F9]) = w →
          (∀ k : Fin 8, w k ≤ 4) →
          CodingTheory.indexedCompleteWeight (alphaOrderIdx α9)
            (traceCodeword F9 γ9 4 20 a) j ≤ 4 := fun w hw hle_w ↦ by
        have hk := congrFun hw (Fin.cast (by rw [card_F9]) j)
        simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] at hk
        rw [hk]; exact hle_w _
      rcases hcw a ha_ne with h1 | h2 | h3
      · exact hj_le _ h1 (by decide)
      · exact hj_le _ h2 (by decide)
      · exact hj_le _ h3 (by decide)
  have hex : ∃ c ∈ irreducibleCyclicCode F9 γ9 4 20, c ≠ 0 ∧
      ∃ u : F9, CodingTheory.wordSymbolCount c u = 4 := by
    refine ⟨traceCodeword F9 γ9 4 20 γ9,
      traceCodeword_mem_irreducibleCyclicCode F9 γ9 4 20 γ9, h_γ_ne, 0, ?_⟩
    rw [CodingTheory.wordSymbolCount_zero_eq_card_sub_hammingNorm, Fintype.card_fin, h_γ_norm]
  have hpi := impersonationProb_irreducibleCyclicCode (by decide : 0 < 20) enc
  rw [card_F9] at hpi; norm_num at hpi
  have hps := CodingTheory.substitutionProb_linearCodeAuthRule_eq_div_of_bounds
    (irreducibleCyclicCode F9 γ9 4 20) enc (m := 4) hle hex
  rw [Fintype.card_fin, ← irreducibleCyclicAuthRule_eq_linearCodeAuthRule F9] at hps
  have hps' :
      CodingTheory.substitutionProb (irreducibleCyclicAuthRule F9 γ9 4 20 enc) = 2 / 10 := by
    rw [hps]; norm_num
  have hopt : CodingTheory.IsOptimalLinearAuthCode (irreducibleCyclicCode F9 γ9 4 20) enc := by
    rw [isOptimalLinearAuthCode_irreducibleCyclicCode_iff, hps', hd]; norm_num
  have : Nonempty (Fin 20) := ⟨0⟩
  exact ⟨hd, hpi, hps', hopt, hopt.not_isAlmostOptimalLinearAuthCode⟩

end SectionSevenConclusions

/-! ### Joint intended-domain witnesses for Theorems 3, 4, and 6 -/

section JointDomainWitnesses

local instance instFactPrime11_jw : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Joint non-vacuous instantiation of Theorems 3, 4, and 6 across all four concrete quadratic
finite-field extensions `(E8/F8, γ8, α8)`, `(E9/F9, γ9, α9)`, `(E11/ZMod 11, γ11, 2)`, and
`(E16/F16, γ16, α16)`. -/
theorem joint_domain_witnesses :
    (Fintype.card E8 = Fintype.card F8 ^ 2 ∧ IsPrimitiveRoot γ8 (Fintype.card F8 ^ 2 - 1) ∧
      algebraMap F8 E8 α8 = γ8 ^ (Fintype.card F8 + 1) ∧ Even (Fintype.card F8)) ∧
    (Fintype.card E9 = Fintype.card F9 ^ 2 ∧ IsPrimitiveRoot γ9 (Fintype.card F9 ^ 2 - 1) ∧
      algebraMap F9 E9 α9 = γ9 ^ (Fintype.card F9 + 1) ∧ Odd (Fintype.card F9) ∧
      CodingTheory.IsOptimalLinearAuthCode
        (irreducibleCyclicCode F9 γ9 (Fintype.card F9 - 1) (Fintype.card F9 + 1))
        (Equiv.refl _)) ∧
    (Fintype.card E11 = Fintype.card (ZMod 11) ^ 2 ∧
      IsPrimitiveRoot γ11 (Fintype.card (ZMod 11) ^ 2 - 1) ∧
      algebraMap (ZMod 11) E11 (2 : ZMod 11) = γ11 ^ (Fintype.card (ZMod 11) + 1) ∧
      Odd (Fintype.card (ZMod 11)) ∧
      CodingTheory.IsOptimalLinearAuthCode
        (irreducibleCyclicCode (ZMod 11) γ11
          (Fintype.card (ZMod 11) - 1) (Fintype.card (ZMod 11) + 1))
        (Equiv.refl _)) ∧
    (Fintype.card E16 = Fintype.card F16 ^ 2 ∧
      IsPrimitiveRoot γ16 (Fintype.card F16 ^ 2 - 1) ∧
      algebraMap F16 E16 α16 = γ16 ^ (Fintype.card F16 + 1) ∧
      CodingTheory.IsAlmostOptimalLinearAuthCode
        (irreducibleCyclicCode F16 γ16 (Fintype.card F16 - 1) (Fintype.card F16 + 1))
        (Equiv.refl _)) := by
  have h8_card : Fintype.card E8 = Fintype.card F8 ^ 2 := by rw [card_E8, card_F8]; decide
  have h8_γ : IsPrimitiveRoot γ8 (Fintype.card F8 ^ 2 - 1) := by
    rw [card_F8]; exact isPrimitiveRoot_gamma8
  have h8_α : algebraMap F8 E8 α8 = γ8 ^ (Fintype.card F8 + 1) := by
    rw [card_F8]; exact algebraMap_alpha8
  obtain ⟨h9_card, h9_γ, h9_α, h9_odd⟩ := F9_setup
  have h11_card : Fintype.card E11 = Fintype.card (ZMod 11) ^ 2 := by
    rw [card_E11, ZMod.card]; decide
  have h11_γ : IsPrimitiveRoot γ11 (Fintype.card (ZMod 11) ^ 2 - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_gamma11
  have h11_α : algebraMap (ZMod 11) E11 (2 : ZMod 11) =
      γ11 ^ (Fintype.card (ZMod 11) + 1) := by
    rw [ZMod.card]; exact algebraMap_two_F11
  have h11_odd : Odd (Fintype.card (ZMod 11)) := by rw [ZMod.card]; decide
  have h16_card : Fintype.card E16 = Fintype.card F16 ^ 2 := by rw [card_E16, card_F16]; decide
  have h16_γ : IsPrimitiveRoot γ16 (Fintype.card F16 ^ 2 - 1) := by
    rw [card_F16]; exact isPrimitiveRoot_gamma16
  have h16_α : algebraMap F16 E16 α16 = γ16 ^ (Fintype.card F16 + 1) := by
    rw [card_F16]; exact algebraMap_alpha16
  have h16_even : Even (Fintype.card F16) := by rw [card_F16]; decide
  exact ⟨⟨h8_card, h8_γ, h8_α, by rw [card_F8]; decide⟩,
    ⟨h9_card, h9_γ, h9_α, h9_odd,
      (isOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_odd
        h9_card h9_γ h9_α h9_odd (Equiv.refl _)).1⟩,
    ⟨h11_card, h11_γ, h11_α, h11_odd,
      (isOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_odd
        h11_card h11_γ h11_α h11_odd (Equiv.refl _)).1⟩,
    ⟨h16_card, h16_γ, h16_α,
      (isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_even
        h16_card h16_γ h16_α h16_even (Equiv.refl _)).1⟩⟩

end JointDomainWitnesses

end

end Papers.arxiv_2506_11349
