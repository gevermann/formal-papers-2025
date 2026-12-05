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

public import PaperLib.InformationTheory.Coding.CompleteWeight
public import Papers.arxiv_2506_11349.CyclicCodeWeightAndMultiplicity
public import Papers.arxiv_2506_11349.NormFactorization
public import Papers.arxiv_2506_11349.ShiftFolding

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Complete Weight Vectors $W$, $W_0$, $W_1$ and Codeword Weights in $\mathcal{C}_{q-1}$

Primitive-element ordering of nonzero symbols in $\mathbb{F}_q$, the three fundamental weight
vectors $W \in \mathbb{N}^{q-1}$ (for $q$ even) and $W_0, W_1 \in \mathbb{N}^{(q-1)/2}$ (for $q$
odd), and Proposition 2 expressing the indexed complete weight of every nonzero codeword in
$\mathcal{C}_{q-1}$ as a right circular shift of $W$, $W_0 \mid W_0$, or $W_1 \mid W_1$.

## Main declarations

* `Papers.arxiv_2506_11349.alphaOrderIdx`, `Papers.arxiv_2506_11349.alphaOrderIdx_ne_zero`,
  `Papers.arxiv_2506_11349.alphaOrderIdx_injective`,
  `Papers.arxiv_2506_11349.alphaOrderIdx_surjective`.
* `Papers.arxiv_2506_11349.weightVecEven`, `Papers.arxiv_2506_11349.twoTraceShiftIdx`,
  `Papers.arxiv_2506_11349.exists_unique_twoTraceShiftIdx`,
  `Papers.arxiv_2506_11349.twoTraceShiftIdx_notMem_oddIrredSetZero`,
  `Papers.arxiv_2506_11349.weightVecOddZero`, `Papers.arxiv_2506_11349.weightVecOddOne`.
* `Papers.arxiv_2506_11349.indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass`,
  `Papers.arxiv_2506_11349.indexedCompleteWeight_traceCodeword_one_even`,
  `Papers.arxiv_2506_11349.indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass`,
  `Papers.arxiv_2506_11349.indexedCompleteWeight_traceCodeword_zero_odd`,
  `Papers.arxiv_2506_11349.indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass`,
  `Papers.arxiv_2506_11349.indexedCompleteWeight_traceCodeword_one_odd`.

## Source correspondence

* `GVegaIEEE25.tex`:
  - Definition 1 (`\label{defcero}`, lines 108–125) & Section V-A (`\label{seccinco}`,
    lines 395–425): `alphaOrderIdx` $(\alpha^0, \alpha^1, \dots, \alpha^{q-2})$, `weightVecEven`
    ($W$), `twoTraceShiftIdx` ($s$), `weightVecOddZero` ($W_0$), and `weightVecOddOne` ($W_1$).
  - Section V-B (`\label{seccinco}`, lines 450–491): Proposition 2, equations
    `\label{pr2eq1}` (`indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass`),
    `\label{pr2eq2}` (`indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass`), and
    `\label{pr2eq3}` (`indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2506_11349

/-! ### Primitive-element nonzero symbol ordering -/

section AlphaOrdering

/-- Ordering `(α^0, α^1, …, α^{q-2})` of the nonzero elements of `F` induced by a primitive
`(q - 1)`-st root of unity `α`. -/
@[expose]
def alphaOrderIdx {F : Type*} [Field F] [Fintype F] (α : F) : Fin (Fintype.card F - 1) → F :=
  fun j ↦ α ^ (j : ℕ)

/-- Defining equation for `alphaOrderIdx`. -/
theorem alphaOrderIdx_def {F : Type*} [Field F] [Fintype F] (α : F) :
    alphaOrderIdx α = fun j : Fin (Fintype.card F - 1) ↦ α ^ (j : ℕ) :=
  rfl

/-- Coordinate evaluation of `alphaOrderIdx`. -/
@[simp]
theorem alphaOrderIdx_apply {F : Type*} [Field F] [Fintype F] (α : F)
    (j : Fin (Fintype.card F - 1)) :
    alphaOrderIdx α j = α ^ (j : ℕ) :=
  rfl

/-- Every entry `α ^ j` of `alphaOrderIdx α` is nonzero when `α` is a primitive `(q - 1)`-st root
of unity. -/
theorem alphaOrderIdx_ne_zero {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (j : Fin (Fintype.card F - 1)) :
    alphaOrderIdx α j ≠ 0 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact pow_ne_zero _ (hα.ne_zero (by omega))

/-- `alphaOrderIdx α` is injective when `α` is a primitive `(q - 1)`-st root of unity. -/
theorem alphaOrderIdx_injective {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    Function.Injective (alphaOrderIdx α) :=
  fun j₁ j₂ h ↦ Fin.ext (hα.pow_inj j₁.2 j₂.2 h)

/-- `alphaOrderIdx α` enumerates every nonzero element of `F`. -/
theorem alphaOrderIdx_surjective {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    ∀ a : F, a ≠ 0 → ∃ j : Fin (Fintype.card F - 1), alphaOrderIdx α j = a :=
  fun _ ha ↦ let ⟨k, hk, hka⟩ := exists_pow_eq_of_isPrimitiveRoot hα ha; ⟨⟨k, hk⟩, hka⟩

end AlphaOrdering

/-! ### The three fundamental weight vectors $W$, $W_0$, and $W_1$ (Section V-A) -/

section WeightVectors

private lemma two_ne_zero_of_odd {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hchar : CharP F 2 := ⟨fun n ↦ ⟨fun hn ↦ by
    obtain ⟨k, hk⟩ := (Nat.even_or_odd n).resolve_right fun ⟨k, hk⟩ ↦ by
      rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : F) = 0 by exact_mod_cast h2] at hn
      simp at hn
    exact ⟨k, hk.trans (two_mul k).symm⟩, fun ⟨k, hk⟩ ↦ by
    rw [hk, Nat.cast_mul, show ((2 : ℕ) : F) = 0 by exact_mod_cast h2, zero_mul]⟩⟩
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  exact Nat.not_even_iff_odd.mpr hq (hcard ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 n.ne_zero))

/-- The weight vector `W : Fin (q - 1) → ℕ` for even `q`, taking value `2` on `evenIrredSet α q`
and `0` elsewhere. -/
@[expose]
def weightVecEven {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    Fin (Fintype.card F - 1) → ℕ :=
  fun i ↦ if (i : ℕ) ∈ evenIrredSet α (Fintype.card F) then 2 else 0

/-- Defining equation for `weightVecEven`. -/
theorem weightVecEven_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    weightVecEven α = fun i : Fin (Fintype.card F - 1) ↦
      if (i : ℕ) ∈ evenIrredSet α (Fintype.card F) then 2 else 0 :=
  rfl

/-- Coordinate evaluation of `weightVecEven`. -/
@[simp]
theorem weightVecEven_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F)
    (i : Fin (Fintype.card F - 1)) :
    weightVecEven α i = if (i : ℕ) ∈ evenIrredSet α (Fintype.card F) then 2 else 0 :=
  rfl

/-- For odd `q`, there exists a unique `s < (q - 1) / 2` such that `α ^ s = 2` or `α ^ s = -2`. -/
theorem exists_unique_twoTraceShiftIdx {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    ∃! s, s < (Fintype.card F - 1) / 2 ∧ (α ^ s = (2 : F) ∨ α ^ s = -(2 : F)) := by
  have hq_lt : 1 < Fintype.card F := Fintype.one_lt_card
  have h2 : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq odd_one))
  have hm1 : (-1 : F) = α ^ ((Fintype.card F - 1) / 2) := neg_one_eq_pow_half hq hα
  obtain ⟨k, hk_lt, hk_eq⟩ := exists_pow_eq_of_isPrimitiveRoot hα (two_ne_zero_of_odd hq)
  set h := (Fintype.card F - 1) / 2
  refine ⟨if k < h then k else k - h, ?_, ?_⟩
  · by_cases hkh : k < h
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hkh hn)]
      exact ⟨hkh, Or.inl hk_eq⟩
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hkh)]
      refine ⟨by omega, Or.inr ?_⟩
      calc α ^ (k - h) = -(α ^ (k - h) * (-1 : F)) := by ring
        _ = -(α ^ (k - h + h)) := by rw [hm1, ← pow_add]
        _ = -(2 : F) := by rw [Nat.sub_add_cancel (by omega), hk_eq]
  · rintro s ⟨hs_lt, hs_eq⟩
    have huniq : ∀ s₁ < h, ∀ s₂ < h,
        (α ^ s₁ = (2 : F) ∨ α ^ s₁ = -(2 : F)) →
        (α ^ s₂ = (2 : F) ∨ α ^ s₂ = -(2 : F)) → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ h₁ h₂
      have hcases : α ^ s₁ = α ^ s₂ ∨ α ^ s₁ = -(α ^ s₂) := by
        rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2 <;>
          [left; right; right; left] <;> simp [h1, h2]
      rcases hcases with hpos | hneg
      · exact hα.pow_inj (by omega) (by omega) hpos
      · exfalso
        have hpow : α ^ s₁ = α ^ (s₂ + h) := by
          calc α ^ s₁ = α ^ s₂ * (-1 : F) := by linear_combination hneg
            _ = α ^ (s₂ + h) := by rw [hm1, ← pow_add]
        have := hα.pow_inj (by omega) (by omega) hpow
        omega
    by_cases hkh : k < h
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hkh hn)]
      exact huniq s hs_lt k hkh hs_eq (Or.inl hk_eq)
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hkh)]
      refine huniq s hs_lt (k - h) (by omega) hs_eq (Or.inr ?_)
      calc α ^ (k - h) = -(α ^ (k - h) * (-1 : F)) := by ring
        _ = -(α ^ (k - h + h)) := by rw [hm1, ← pow_add]
        _ = -(2 : F) := by rw [Nat.sub_add_cancel (by omega), hk_eq]

/-- The unique exponent `0 ≤ s < (q - 1) / 2` such that `α ^ s = 2` or `α ^ s = -2` when `q` is
odd and `α` is a primitive `(q - 1)`-st root of unity. -/
@[expose]
noncomputable def twoTraceShiftIdx {F : Type*} [Field F] [Fintype F] (α : F) : ℕ :=
  @dite ℕ (∃ s < (Fintype.card F - 1) / 2, α ^ s = (2 : F) ∨ α ^ s = -(2 : F))
    (Classical.propDecidable _) Classical.choose (fun _ ↦ 0)

/-- Defining equation for `twoTraceShiftIdx`. -/
theorem twoTraceShiftIdx_def {F : Type*} [Field F] [Fintype F] (α : F) :
    twoTraceShiftIdx α =
      @dite ℕ (∃ s < (Fintype.card F - 1) / 2, α ^ s = (2 : F) ∨ α ^ s = -(2 : F))
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) :=
  rfl

/-- Strict upper bound `twoTraceShiftIdx α < (q - 1) / 2` for odd `q`. -/
theorem twoTraceShiftIdx_lt {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    twoTraceShiftIdx α < (Fintype.card F - 1) / 2 := by
  have hex := (exists_unique_twoTraceShiftIdx hq hα).exists
  rw [twoTraceShiftIdx_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Defining property `α ^ (twoTraceShiftIdx α) = 2 ∨ α ^ (twoTraceShiftIdx α) = -2` for odd `q`. -/
theorem twoTraceShiftIdx_spec {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    α ^ twoTraceShiftIdx α = (2 : F) ∨ α ^ twoTraceShiftIdx α = -(2 : F) := by
  have hex := (exists_unique_twoTraceShiftIdx hq hα).exists
  rw [twoTraceShiftIdx_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Characterization of `twoTraceShiftIdx α` when `α ^ s = 2` for `s < (q - 1) / 2`. -/
theorem twoTraceShiftIdx_eq_of_pow_eq_two {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {s : ℕ} (hs : s < (Fintype.card F - 1) / 2) (hpow : α ^ s = (2 : F)) :
    twoTraceShiftIdx α = s :=
  (exists_unique_twoTraceShiftIdx hq hα).unique
    ⟨twoTraceShiftIdx_lt hq hα, twoTraceShiftIdx_spec hq hα⟩ ⟨hs, Or.inl hpow⟩

/-- Characterization of `twoTraceShiftIdx α` when `α ^ s = -2` for `s < (q - 1) / 2`. -/
theorem twoTraceShiftIdx_eq_of_pow_eq_neg_two {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {s : ℕ} (hs : s < (Fintype.card F - 1) / 2) (hpow : α ^ s = -(2 : F)) :
    twoTraceShiftIdx α = s :=
  (exists_unique_twoTraceShiftIdx hq hα).unique
    ⟨twoTraceShiftIdx_lt hq hα, twoTraceShiftIdx_spec hq hα⟩ ⟨hs, Or.inr hpow⟩

/-- `twoTraceShiftIdx α` never belongs to `oddIrredSetZero α q` because `X^2 ± 2 X + 1 = (X ± 1)^2`
is reducible over `F`. -/
theorem twoTraceShiftIdx_notMem_oddIrredSetZero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    twoTraceShiftIdx α ∉ oddIrredSetZero α (Fintype.card F) := by
  intro hs_mem
  have hs_lt := twoTraceShiftIdx_lt hq hα
  have hirr : Irreducible (X ^ 2 + C (α ^ twoTraceShiftIdx α) * X + 1 : F[X]) :=
    (irreducible_quad_odd_zero_iff hq hα (twoTraceShiftIdx α)).mpr
      (by rwa [Nat.mod_eq_of_lt hs_lt])
  rcases twoTraceShiftIdx_spec hq hα with h2 | hm2
  · have hfac : (X ^ 2 + C (α ^ twoTraceShiftIdx α) * X + 1 : F[X]) = (X + 1) * (X + 1) := by
      rw [h2, map_ofNat]; ring
    rw [hfac] at hirr
    have hu : IsUnit (X + 1 : F[X]) :=
      (hirr.isUnit_or_isUnit rfl).elim id id
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [← C_1, natDegree_X_add_C] at hdeg
    omega
  · have hfac : (X ^ 2 + C (α ^ twoTraceShiftIdx α) * X + 1 : F[X]) = (X - 1) * (X - 1) := by
      rw [hm2, map_neg, map_ofNat]; ring
    rw [hfac] at hirr
    have hu : IsUnit (X - 1 : F[X]) :=
      (hirr.isUnit_or_isUnit rfl).elim id id
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [← C_1, natDegree_X_sub_C] at hdeg
    omega

/-- The weight vector `W₀ : Fin ((q - 1) / 2) → ℕ` for odd `q`, taking value `2` on
`oddIrredSetZero α q`, `1` at `twoTraceShiftIdx α`, and `0` elsewhere. -/
@[expose]
noncomputable def weightVecOddZero {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    Fin ((Fintype.card F - 1) / 2) → ℕ :=
  fun i ↦ if (i : ℕ) ∈ oddIrredSetZero α (Fintype.card F) then 2
    else if (i : ℕ) = twoTraceShiftIdx α then 1 else 0

/-- Defining equation for `weightVecOddZero`. -/
theorem weightVecOddZero_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    weightVecOddZero α = fun i : Fin ((Fintype.card F - 1) / 2) ↦
      if (i : ℕ) ∈ oddIrredSetZero α (Fintype.card F) then 2
      else if (i : ℕ) = twoTraceShiftIdx α then 1 else 0 :=
  rfl

/-- Coordinate evaluation of `weightVecOddZero`. -/
@[simp]
theorem weightVecOddZero_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F)
    (i : Fin ((Fintype.card F - 1) / 2)) :
    weightVecOddZero α i = if (i : ℕ) ∈ oddIrredSetZero α (Fintype.card F) then 2
      else if (i : ℕ) = twoTraceShiftIdx α then 1 else 0 :=
  rfl

/-- The weight vector `W₁ : Fin ((q - 1) / 2) → ℕ` for odd `q`, taking value `2` on
`oddIrredSetOne α q` and `0` elsewhere. -/
@[expose]
def weightVecOddOne {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    Fin ((Fintype.card F - 1) / 2) → ℕ :=
  fun i ↦ if (i : ℕ) ∈ oddIrredSetOne α (Fintype.card F) then 2 else 0

/-- Defining equation for `weightVecOddOne`. -/
theorem weightVecOddOne_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    weightVecOddOne α = fun i : Fin ((Fintype.card F - 1) / 2) ↦
      if (i : ℕ) ∈ oddIrredSetOne α (Fintype.card F) then 2 else 0 :=
  rfl

/-- Coordinate evaluation of `weightVecOddOne`. -/
@[simp]
theorem weightVecOddOne_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F)
    (i : Fin ((Fintype.card F - 1) / 2)) :
    weightVecOddOne α i = if (i : ℕ) ∈ oddIrredSetOne α (Fintype.card F) then 2 else 0 :=
  rfl

end WeightVectors

/-! ### Complete weight of codewords in $\mathcal{C}_{q-1}$ (Proposition 2) -/

private lemma shift_sub_add_mod_eq {m : ℕ} (hm : 0 < m) (k j : ℕ) :
    (((k % m + m - j % m) % m) + j) % m = k % m := by
  have hj_lt : j % m < m := Nat.mod_lt j hm
  have hdiv_j : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
  have hsum : (k % m + m - j % m) + j = k % m + m * (j / m + 1) := by
    have h1 : (k % m + m - j % m) + (m * (j / m) + j % m) = k % m + m * (j / m + 1) := by
      have : m * (j / m + 1) = m * (j / m) + m := Nat.mul_add_one m (j / m)
      omega
    rwa [← hdiv_j] at h1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_mod]

private lemma mod_eq_shift_add_iff {m : ℕ} (hm : 0 < m) {x : ℕ} (hx : x < m) (k j : ℕ) :
    k % m = (x + j) % m ↔ (k % m + m - j % m) % m = x := by
  constructor
  · intro hk
    have h2 : ((x + j) % m + m - j % m) % m = x := by
      have hj_lt : j % m < m := Nat.mod_lt j hm
      have hdiv_j : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
      have hsum : (x + j) = (x + j % m) + m * (j / m) := by omega
      rw [hsum, Nat.add_mul_mod_self_left]
      by_cases hlt : x + j % m < m
      · rw [Nat.mod_eq_of_lt hlt, show x + j % m + m - j % m = x + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · have hsub : x + j % m - m < m := by omega
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ x + j % m), Nat.mod_eq_of_lt hsub,
          show x + j % m - m + m - j % m = x by omega, Nat.mod_eq_of_lt hx]
    rw [hk, h2]
  · intro hr
    have h1 := shift_sub_add_mod_eq hm k j
    rw [hr] at h1
    exact h1.symm

private lemma monic_quad_not_dvd_linear {F : Type*} [Field F] {f L : F[X]}
    (hf_deg : f.natDegree = 2) (hL_deg : L.natDegree = 1) : ¬ (f ∣ L) := by
  intro hdvd
  have hL0 : L ≠ 0 := fun h0 ↦ by simp [h0] at hL_deg
  have hle := Polynomial.natDegree_le_of_dvd hdvd hL0
  omega

private lemma prime_dvd_finset_prod {ι M : Type*} [CommMonoidWithZero M] {s : Finset ι}
    {g : ι → M} {p : M} (hp : Prime p) (hdvd : p ∣ ∏ i ∈ s, g i) :
    ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

private lemma monic_eq_of_irreducible_dvd_finset_prod {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (g : ι → F[X]) (hg_mon : ∀ i ∈ s, (g i).Monic)
    (hg_irr : ∀ i ∈ s, Irreducible (g i)) {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hdvd : f ∣ ∏ i ∈ s, g i) :
    ∃ i ∈ s, f = g i := by
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
  obtain ⟨i, hi, hfi⟩ := prime_dvd_finset_prod hf_prime hdvd
  exact ⟨i, hi, Polynomial.eq_of_monic_of_associated hf_mon (hg_mon i hi)
    (hf_irr.associated_of_dvd (hg_irr i hi) hfi)⟩

private lemma pow_mod_eq_of_isPrimitiveRoot {M : Type*} [CommMonoid M] {ζ : M} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (k : ℕ) : ζ ^ (k % m) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
    mul_one]

section PropositionTwo

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

private lemma charP_two_of_even_card_field (hq_even : Even (Fintype.card F)) : CharP F 2 := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hdvd : 2 ∣ ringChar F ^ (n : ℕ) := hcard ▸ even_iff_two_dvd.mp hq_even
  have h2 : 2 ∣ ringChar F := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  exact ringChar.of_eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm

private lemma norm_eq_of_mem_cyclotomicClass (hq2 : Fintype.card E = Fintype.card F ^ 2)
    {γ : E} (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {m : ℕ} {r : E}
    (hr : r ∈ cyclotomicClass γ (Fintype.card F - 1) m) :
    Algebra.norm F r = α ^ m :=
  (algebraMap F E).injective
    ((algebraMap_norm_eq hq2 r).trans (pow_succ_card_eq_of_mem_cyclotomicClass hq2 hγ hα hr))

private lemma exists_nonrange_trace_eq_even_iff [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    (j : ℕ) (k : Fin (Fintype.card F - 1)) :
    (∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + 1),
        r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = α ^ (k : ℕ)) ↔
      ∃ i ∈ evenIrredSet α (Fintype.card F), (k : ℕ) = (i + j) % (Fintype.card F - 1) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hm_pos : 0 < q - 1 := by omega
  have hα_prim : IsPrimitiveRoot α (q - 1) := isPrimitiveRoot_alpha hq2 hγ hα
  have hchar : CharP F 2 := charP_two_of_even_card_field hq_even
  let f : F[X] := X ^ 2 + Polynomial.C (α ^ (k : ℕ)) * X + Polynomial.C (α ^ (2 * j + 1))
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hiff_dvd :
      (∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + 1),
          r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = α ^ (k : ℕ)) ↔
        Irreducible f ∧ f ∣ X ^ (Fintype.card F + 1) + Polynomial.C (α ^ (2 * j + 1)) := by
    rw [show X ^ (Fintype.card F + 1) + Polynomial.C (α ^ (2 * j + 1)) =
        X ^ (Fintype.card F + 1) - Polynomial.C (α ^ (2 * j + 1)) by
          simp [sub_eq_add_neg, CharTwo.neg_eq],
      quadratic_add_dvd_X_pow_succ_sub_C_iff hq2 hγ hα rfl (α ^ (k : ℕ))]
    exact ⟨fun ⟨r, hm, hnm, htr⟩ ↦
        ⟨r, hm, hnm, htr.symm, (norm_eq_of_mem_cyclotomicClass hq2 hγ hα hm).symm⟩,
      fun ⟨r, hm, hnm, htr, _⟩ ↦ ⟨r, hm, hnm, htr.symm⟩⟩
  rw [hiff_dvd, factorization_X_pow_card_add_one_add_alpha_pow_even hq_even hα_prim j]
  obtain ⟨_, hQ_irr⟩ := irreducible_factors_even hq_even hα_prim j
  let L : F[X] := X + Polynomial.C (α ^ (q / 2 + j))
  let Q : ℕ → F[X] := fun i ↦
    X ^ 2 + Polynomial.C (α ^ (i + j)) * X + Polynomial.C (α ^ (2 * j + 1))
  have hQ_mon : ∀ i ∈ evenIrredSet α q, (Q i).Monic := fun i _ ↦ by dsimp only [Q]; monicity!
  constructor
  · rintro ⟨hf_irr, hdvd⟩
    have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
    rcases hf_prime.dvd_mul.mp hdvd with hL | hprod
    · exact absurd hL (monic_quad_not_dvd_linear hf_deg (natDegree_X_add_C _))
    · obtain ⟨i, hi, hfi⟩ := monic_eq_of_irreducible_dvd_finset_prod (evenIrredSet α q) Q
        hQ_mon hQ_irr hf_mon hf_irr hprod
      have hc1 : f.coeff 1 = (Q i).coeff 1 := congrArg (fun p : F[X] ↦ p.coeff 1) hfi
      dsimp only [f, Q] at hc1
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
      norm_num at hc1
      have hmod : (k : ℕ) % (q - 1) = (i + j) % (q - 1) := by
        refine hα_prim.pow_inj (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos) ?_
        rw [pow_mod_eq_of_isPrimitiveRoot hα_prim, pow_mod_eq_of_isPrimitiveRoot hα_prim]
        exact hc1
      rw [Nat.mod_eq_of_lt k.2] at hmod
      exact ⟨i, hi, hmod⟩
  · rintro ⟨i, hi, hk_eq⟩
    have hpow : α ^ (k : ℕ) = α ^ (i + j) := by
      rw [hk_eq, pow_mod_eq_of_isPrimitiveRoot hα_prim]
    have hfeq : f = Q i := by dsimp only [f, Q]; rw [hpow]
    rw [hfeq]
    exact ⟨hQ_irr i hi, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q hi) L⟩

private lemma exists_nonrange_trace_eq_odd_iff [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (j : ℕ) {v : ℕ} (hv : v < 2) (k : Fin (Fintype.card F - 1)) :
    (∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + v),
        r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = α ^ (k : ℕ)) ↔
      ∃ i ∈ (if v = 0 then oddIrredSetZero α (Fintype.card F)
          else oddIrredSetOne α (Fintype.card F)),
        (k : ℕ) % ((Fintype.card F - 1) / 2) = (i + j) % ((Fintype.card F - 1) / 2) := by
  rcases k with ⟨k, _⟩
  dsimp only
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h2 : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))
  have hh_pos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hα_prim : IsPrimitiveRoot α (Fintype.card F - 1) := isPrimitiveRoot_alpha hq2 hγ hα
  have hα_ne : α ≠ 0 := hα_prim.ne_zero (by omega)
  have hm1 : (-1 : F) = α ^ ((Fintype.card F - 1) / 2) := neg_one_eq_pow_half hq_odd hα_prim
  set I_v := if v = 0 then oddIrredSetZero α (Fintype.card F)
    else oddIrredSetOne α (Fintype.card F)
  set w := if deltaOdd (Fintype.card F) = v then 0 else 1
  let f : F[X] := X ^ 2 + Polynomial.C (α ^ k) * X + Polynomial.C (α ^ (2 * j + v))
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hiff_dvd :
      (∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + v),
          r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = α ^ k) ↔
        Irreducible f ∧ f ∣ X ^ (Fintype.card F + 1) - Polynomial.C (α ^ (2 * j + v)) := by
    rw [quadratic_add_dvd_X_pow_succ_sub_C_iff hq2 hγ hα rfl (α ^ k)]
    exact ⟨fun ⟨r, hm, hnm, htr⟩ ↦
        ⟨r, hm, hnm, htr.symm, (norm_eq_of_mem_cyclotomicClass hq2 hγ hα hm).symm⟩,
      fun ⟨r, hm, hnm, htr, _⟩ ↦ ⟨r, hm, hnm, htr.symm⟩⟩
  rw [hiff_dvd, factorization_X_pow_card_add_one_sub_alpha_pow_odd hq_odd hα_prim j hv]
  obtain ⟨_, hmu_irr, hQ_irr⟩ := irreducible_factors_odd hq_odd hα_prim j hv
  let Qp : ℕ → F[X] := fun i ↦
    X ^ 2 + Polynomial.C (α ^ (i + j)) * X + Polynomial.C (α ^ (2 * j + v))
  let Qm : ℕ → F[X] := fun i ↦
    X ^ 2 - Polynomial.C (α ^ (i + j)) * X + Polynomial.C (α ^ (2 * j + v))
  have hQp_mon : ∀ i ∈ I_v, (Qp i).Monic := fun i _ ↦ by dsimp only [Qp]; monicity!
  have hQm_mon : ∀ i ∈ I_v, (Qm i).Monic := fun i _ ↦ by dsimp only [Qm]; monicity!
  have hpow_mod_h : ∀ i : ℕ,
      ((α ^ k = α ^ (i + j) ∨ α ^ k = -(α ^ (i + j))) ↔
        k % ((Fintype.card F - 1) / 2) = (i + j) % ((Fintype.card F - 1) / 2)) := by
    intro i
    have h1 : α ^ k = α ^ (i + j) ↔
        k % (Fintype.card F - 1) = (i + j) % (Fintype.card F - 1) := by
      refine ⟨fun hpow ↦ hα_prim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_,
        fun hm ↦ ?_⟩
      · rw [pow_mod_eq_of_isPrimitiveRoot hα_prim, pow_mod_eq_of_isPrimitiveRoot hα_prim, hpow]
      · rw [← pow_mod_eq_of_isPrimitiveRoot hα_prim k,
          ← pow_mod_eq_of_isPrimitiveRoot hα_prim (i + j), hm]
    have h2' : α ^ k = -(α ^ (i + j)) ↔
        k % (Fintype.card F - 1) = (i + j + (Fintype.card F - 1) / 2) % (Fintype.card F - 1) := by
      rw [show -(α ^ (i + j)) = α ^ (i + j + (Fintype.card F - 1) / 2) by
        calc -(α ^ (i + j)) = α ^ (i + j) * (-1 : F) := by ring
          _ = α ^ (i + j + (Fintype.card F - 1) / 2) := by rw [hm1, ← pow_add]]
      refine ⟨fun hpow ↦ hα_prim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_,
        fun hm ↦ ?_⟩
      · rw [pow_mod_eq_of_isPrimitiveRoot hα_prim, pow_mod_eq_of_isPrimitiveRoot hα_prim, hpow]
      · rw [← pow_mod_eq_of_isPrimitiveRoot hα_prim k,
          ← pow_mod_eq_of_isPrimitiveRoot hα_prim (i + j + (Fintype.card F - 1) / 2), hm]
    have hdvd_h : ((Fintype.card F - 1) / 2) ∣ Fintype.card F - 1 := ⟨2, by omega⟩
    rw [h1, h2', ← Nat.mod_mod_of_dvd k hdvd_h, ← Nat.mod_mod_of_dvd (i + j) hdvd_h]
    have hlt := Nat.mod_lt k (show 0 < Fintype.card F - 1 by omega)
    have hlt_ij := Nat.mod_lt (i + j) (show 0 < Fintype.card F - 1 by omega)
    have hsub_lt : ∀ a < Fintype.card F - 1,
        a % ((Fintype.card F - 1) / 2) =
          if a < (Fintype.card F - 1) / 2 then a else a - (Fintype.card F - 1) / 2 := fun a ha ↦ by
      by_cases hah : a < (Fintype.card F - 1) / 2
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hah hn), Nat.mod_eq_of_lt hah]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hah),
          Nat.mod_eq_sub_mod (by omega : (Fintype.card F - 1) / 2 ≤ a), Nat.mod_eq_of_lt (by omega)]
    rw [hsub_lt _ hlt, hsub_lt _ hlt_ij]
    have hshift : (i + j + (Fintype.card F - 1) / 2) % (Fintype.card F - 1) =
        if (i + j) % (Fintype.card F - 1) < (Fintype.card F - 1) / 2 then
          (i + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2
        else (i + j) % (Fintype.card F - 1) - (Fintype.card F - 1) / 2 := by
      have hdiv_ij : i + j = (Fintype.card F - 1) * ((i + j) / (Fintype.card F - 1)) +
          (i + j) % (Fintype.card F - 1) := (Nat.div_add_mod (i + j) (Fintype.card F - 1)).symm
      have heq_add : i + j + (Fintype.card F - 1) / 2 =
          ((i + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2) +
            (Fintype.card F - 1) * ((i + j) / (Fintype.card F - 1)) := by omega
      rw [heq_add, Nat.add_mul_mod_self_left]
      by_cases hlt_c : (i + j) % (Fintype.card F - 1) < (Fintype.card F - 1) / 2
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt_c hn),
          Nat.mod_eq_of_lt (by omega :
            (i + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2 < Fintype.card F - 1)]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hlt_c),
          Nat.mod_eq_sub_mod (by omega :
            Fintype.card F - 1 ≤ (i + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2),
          Nat.mod_eq_of_lt (by omega :
            (i + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2 - (Fintype.card F - 1) <
              Fintype.card F - 1)]
        omega
    rw [hshift]
    by_cases h1' : k % (Fintype.card F - 1) < (Fintype.card F - 1) / 2 <;>
      by_cases h2'' : (i + j) % (Fintype.card F - 1) < (Fintype.card F - 1) / 2 <;>
      simp [h1', h2''] <;> omega
  constructor
  · rintro ⟨hf_irr, hdvd⟩
    have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
    rcases hf_prime.dvd_mul.mp hdvd with heta_mu | hprod
    · exfalso
      rcases hf_prime.dvd_mul.mp heta_mu with heta | hmu
      · by_cases hv0 : v = 0
        · rw [hv0, etaPoly_zero] at heta
          rcases hf_prime.dvd_mul.mp heta with h1 | h2'
          · exact monic_quad_not_dvd_linear hf_deg (natDegree_X_add_C _) h1
          · exact monic_quad_not_dvd_linear hf_deg (natDegree_X_sub_C _) h2'
        · rw [etaPoly_of_ne_zero α hv0] at heta
          exact hf_irr.not_isUnit (isUnit_of_dvd_one heta)
      · change f ∣ muPoly α w (2 * j + v) at hmu
        by_cases hw1 : w = 1
        · rw [hw1, muPoly_one] at hmu
          have hmu_mon : (X ^ 2 + Polynomial.C (α ^ (2 * j + v)) : F[X]).Monic := by
            rw [show (X ^ 2 + Polynomial.C (α ^ (2 * j + v)) : F[X]) =
              X ^ 2 + Polynomial.C 0 * X + Polynomial.C (α ^ (2 * j + v)) by simp]; monicity!
          have hfeq := Polynomial.eq_of_monic_of_associated hf_mon hmu_mon
            (hf_irr.associated_of_dvd (hmu_irr hw1) hmu)
          have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) hfeq
          dsimp only [f] at hc1
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
          norm_num at hc1
          exact hα_ne hc1.1
        · rw [muPoly_of_ne_one α hw1] at hmu
          exact hf_irr.not_isUnit (isUnit_of_dvd_one hmu)
    · obtain ⟨i, hi, hfi⟩ := prime_dvd_finset_prod hf_prime hprod
      have hfeq_or : f = Qp i ∨ f = Qm i := by
        rcases hf_prime.dvd_mul.mp hfi with hp | hm
        · exact Or.inl (Polynomial.eq_of_monic_of_associated hf_mon (hQp_mon i hi)
            (hf_irr.associated_of_dvd (hQ_irr i hi).1 hp))
        · exact Or.inr (Polynomial.eq_of_monic_of_associated hf_mon (hQm_mon i hi)
            (hf_irr.associated_of_dvd (hQ_irr i hi).2 hm))
      have hpow_or : α ^ k = α ^ (i + j) ∨ α ^ k = -(α ^ (i + j)) := by
        rcases hfeq_or with h1 | h2'
        · left
          have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) h1
          dsimp only [f, Qp] at hc1
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
          norm_num at hc1; exact hc1
        · right
          have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) h2'
          dsimp only [f, Qm] at hc1
          simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
          norm_num at hc1; exact hc1
      exact ⟨i, hi, (hpow_mod_h i).mp hpow_or⟩
  · rintro ⟨i, hi, hk_mod⟩
    have hfeq_or : f = Qp i ∨ f = Qm i := by
      rcases (hpow_mod_h i).mpr hk_mod with hp | hn
      · left; dsimp only [f, Qp]; rw [hp]
      · right; dsimp only [f, Qm]; rw [hn, sub_eq_add_neg, map_neg, neg_mul]
    change Irreducible f ∧ f ∣
      etaPoly α v j * muPoly α w (2 * j + v) * ∏ x ∈ I_v, Qp x * Qm x
    rcases hfeq_or with h1 | h2'
    · rw [h1]
      exact ⟨(hQ_irr i hi).1, dvd_mul_of_dvd_right (dvd_trans (dvd_mul_right (Qp i) (Qm i))
        (Finset.dvd_prod_of_mem (fun x ↦ Qp x * Qm x) hi)) _⟩
    · rw [h2']
      exact ⟨(hQ_irr i hi).2, dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left (Qm i) (Qp i))
        (Finset.dvd_prod_of_mem (fun x ↦ Qp x * Qm x) hi)) _⟩

private lemma exists_unit_trace_eq_odd_iff
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (j : ℕ) {v : ℕ} (hv : v < 2) (k : Fin (Fintype.card F - 1)) :
    (∃ e : Fˣ, algebraMap F E (e : F) ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + v) ∧
        Algebra.trace F E (algebraMap F E (e : F)) = α ^ (k : ℕ)) ↔
      v = 0 ∧
        (k : ℕ) % ((Fintype.card F - 1) / 2) =
          (twoTraceShiftIdx α + j) % ((Fintype.card F - 1) / 2) := by
  rcases k with ⟨k, _⟩
  dsimp only
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h2 : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))
  have hh_pos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hα_prim : IsPrimitiveRoot α (Fintype.card F - 1) := isPrimitiveRoot_alpha hq2 hγ hα
  have hα_ne : α ≠ 0 := hα_prim.ne_zero (by omega)
  have hm1 : (-1 : F) = α ^ ((Fintype.card F - 1) / 2) := neg_one_eq_pow_half hq_odd hα_prim
  have htr_self : ∀ e : F, Algebra.trace F E (algebraMap F E e) = 2 * e := fun e ↦
    (algebraMap F E).injective (by
      rw [algebraMap_trace_eq hq2, ← map_pow, FiniteField.pow_card, ← two_mul, map_mul, map_ofNat])
  constructor
  · rintro ⟨e, he_mem, he_tr⟩
    have he_sq : (e : F) ^ 2 = α ^ (2 * j + v) := by
      have hpow_q1 : (e : F) ^ (Fintype.card F + 1) = α ^ (2 * j + v) := by
        have h1 : algebraMap F E ((e : F) ^ (Fintype.card F + 1)) =
            algebraMap F E (α ^ (2 * j + v)) := by
          rw [map_pow, pow_succ_card_eq_of_mem_cyclotomicClass hq2 hγ hα he_mem, map_pow]
        exact (algebraMap F E).injective h1
      calc (e : F) ^ 2 = (e : F) ^ 2 * (e : F) ^ (Fintype.card F - 1) := by
            rw [FiniteField.pow_card_sub_one_eq_one (e : F) e.ne_zero, mul_one]
        _ = (e : F) ^ (Fintype.card F + 1) := by rw [← pow_add]; congr 1; omega
        _ = α ^ (2 * j + v) := hpow_q1
    have hv0 : v = 0 := by
      by_contra hv_ne
      have hv1 : v = 1 := by omega
      subst hv1
      obtain ⟨a, _, ha_eq⟩ := exists_pow_eq_of_isPrimitiveRoot hα_prim e.ne_zero
      have hpow : α ^ (2 * a) = α ^ (2 * j + 1) := by
        rw [mul_comm 2 a, pow_mul, ha_eq, he_sq]
      have hmod : (2 * a) % (Fintype.card F - 1) = (2 * j + 1) % (Fintype.card F - 1) := by
        refine hα_prim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
        rw [pow_mod_eq_of_isPrimitiveRoot hα_prim, pow_mod_eq_of_isPrimitiveRoot hα_prim, hpow]
      have hdvd2 : 2 ∣ Fintype.card F - 1 := ⟨(Fintype.card F - 1) / 2, h2.symm⟩
      have hm2 : (2 * a) % 2 = (2 * j + 1) % 2 := by
        rw [← Nat.mod_mod_of_dvd (2 * a) hdvd2, hmod, Nat.mod_mod_of_dvd _ hdvd2]
      omega
    refine ⟨hv0, ?_⟩
    subst hv0
    rw [add_zero, show α ^ (2 * j) = (α ^ j) ^ 2 by rw [mul_comm 2 j, pow_mul]] at he_sq
    have he_or : (e : F) = α ^ j ∨ (e : F) = -(α ^ j) := sq_eq_sq_iff_eq_or_eq_neg.mp he_sq
    rw [htr_self] at he_tr
    set s := twoTraceShiftIdx α
    have h2j_or : (2 : F) * α ^ j = α ^ (s + j) ∨ (2 : F) * α ^ j = -(α ^ (s + j)) := by
      rcases twoTraceShiftIdx_spec hq_odd hα_prim with hs2 | hsm2
      · left; rw [pow_add, hs2]
      · right; rw [pow_add, hsm2]; ring
    have hk_or : α ^ k = α ^ (s + j) ∨ α ^ k = -(α ^ (s + j)) := by
      rcases he_or with he1 | he2 <;> rcases h2j_or with h21 | h22
      · left; rw [← he_tr, he1, h21]
      · right; rw [← he_tr, he1, h22]
      · right
        calc α ^ k = (2 : F) * -(α ^ j) := by rw [← he_tr, he2]
          _ = -((2 : F) * α ^ j) := by ring
          _ = -(α ^ (s + j)) := by rw [h21]
      · left
        calc α ^ k = (2 : F) * -(α ^ j) := by rw [← he_tr, he2]
          _ = -((2 : F) * α ^ j) := by ring
          _ = -(-(α ^ (s + j))) := by rw [h22]
          _ = α ^ (s + j) := neg_neg _
    have hpow_h : α ^ k = α ^ (s + j) ∨
        α ^ k = α ^ (s + j + (Fintype.card F - 1) / 2) := by
      rcases hk_or with hp | hn
      · exact Or.inl hp
      · right; rw [hn]; calc -(α ^ (s + j)) = α ^ (s + j) * (-1 : F) := by ring
          _ = α ^ (s + j + (Fintype.card F - 1) / 2) := by rw [hm1, ← pow_add]
    have hmod_q : k % (Fintype.card F - 1) = (s + j) % (Fintype.card F - 1) ∨
        k % (Fintype.card F - 1) =
          (s + j + (Fintype.card F - 1) / 2) % (Fintype.card F - 1) := by
      rcases hpow_h with hp | hn
      · left
        refine hα_prim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
        rw [pow_mod_eq_of_isPrimitiveRoot hα_prim, pow_mod_eq_of_isPrimitiveRoot hα_prim, hp]
      · right
        refine hα_prim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
        rw [pow_mod_eq_of_isPrimitiveRoot hα_prim, pow_mod_eq_of_isPrimitiveRoot hα_prim, hn]
    have hdvd_h : ((Fintype.card F - 1) / 2) ∣ Fintype.card F - 1 := ⟨2, by omega⟩
    rw [← Nat.mod_mod_of_dvd k hdvd_h, ← Nat.mod_mod_of_dvd (s + j) hdvd_h]
    rcases hmod_q with hm_a | hm_b
    · rw [hm_a]
    · rw [hm_b, Nat.mod_mod_of_dvd _ hdvd_h, Nat.add_mod_right,
        ← Nat.mod_mod_of_dvd (s + j) hdvd_h]
  · rintro ⟨rfl, hk_mod⟩
    rw [add_zero]
    set s := twoTraceShiftIdx α
    have hdvd_h : ((Fintype.card F - 1) / 2) ∣ Fintype.card F - 1 := ⟨2, by omega⟩
    have hpow_or : α ^ k = α ^ (s + j) ∨ α ^ k = -(α ^ (s + j)) := by
      have hk_lt := Nat.mod_lt k (show 0 < Fintype.card F - 1 by omega)
      have hsj_lt := Nat.mod_lt (s + j) (show 0 < Fintype.card F - 1 by omega)
      have hmod_h : (k % (Fintype.card F - 1)) % ((Fintype.card F - 1) / 2) =
          ((s + j) % (Fintype.card F - 1)) % ((Fintype.card F - 1) / 2) := by
        rw [Nat.mod_mod_of_dvd _ hdvd_h, Nat.mod_mod_of_dvd _ hdvd_h, hk_mod]
      have hsub_lt : ∀ a < Fintype.card F - 1,
          a % ((Fintype.card F - 1) / 2) =
            if a < (Fintype.card F - 1) / 2 then a
            else a - (Fintype.card F - 1) / 2 := fun a ha ↦ by
        by_cases hah : a < (Fintype.card F - 1) / 2
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hah hn), Nat.mod_eq_of_lt hah]
        · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hah),
            Nat.mod_eq_sub_mod (by omega : (Fintype.card F - 1) / 2 ≤ a),
            Nat.mod_eq_of_lt (by omega)]
      rw [hsub_lt _ hk_lt, hsub_lt _ hsj_lt] at hmod_h
      have hpow_q : ∀ m : ℕ, α ^ (m % (Fintype.card F - 1)) = α ^ m :=
        pow_mod_eq_of_isPrimitiveRoot hα_prim
      have hpow_h : ∀ m : ℕ, α ^ (m + (Fintype.card F - 1) / 2) = -(α ^ m) := fun m ↦ by
        rw [pow_add, ← hm1]; ring
      by_cases h1 : k % (Fintype.card F - 1) < (Fintype.card F - 1) / 2 <;>
        by_cases h2' : (s + j) % (Fintype.card F - 1) < (Fintype.card F - 1) / 2
      · simp only [h1, h2', ↓reduceIte] at hmod_h
        left; rw [← hpow_q k, ← hpow_q (s + j), hmod_h]
      · simp only [h1, h2', ↓reduceIte] at hmod_h
        right
        have heq : (s + j) % (Fintype.card F - 1) =
            k % (Fintype.card F - 1) + (Fintype.card F - 1) / 2 := by omega
        calc α ^ k = -(-(α ^ (k % (Fintype.card F - 1)))) := by rw [hpow_q k, neg_neg]
          _ = -(α ^ (k % (Fintype.card F - 1) + (Fintype.card F - 1) / 2)) := by rw [hpow_h]
          _ = -(α ^ (s + j)) := by rw [← heq, hpow_q (s + j)]
      · simp only [h1, h2', ↓reduceIte] at hmod_h
        right
        have heq : k % (Fintype.card F - 1) =
            (s + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2 := by omega
        calc α ^ k = α ^ ((s + j) % (Fintype.card F - 1) + (Fintype.card F - 1) / 2) := by
              rw [← hpow_q k, heq]
          _ = -(α ^ (s + j)) := by rw [hpow_h, hpow_q (s + j)]
      · simp only [h1, h2', ↓reduceIte] at hmod_h
        left; rw [← hpow_q k, ← hpow_q (s + j)]; congr 1; omega
    have h2j_or : (2 : F) * α ^ j = α ^ (s + j) ∨ (2 : F) * α ^ j = -(α ^ (s + j)) := by
      rcases twoTraceShiftIdx_spec hq_odd hα_prim with hs2 | hsm2
      · left; rw [pow_add, hs2]
      · right; rw [pow_add, hsm2]; ring
    have he_choice : ∃ ε : F, (ε = α ^ j ∨ ε = -(α ^ j)) ∧ (2 : F) * ε = α ^ k := by
      rcases hpow_or with hkp | hkn <;> rcases h2j_or with h2p | h2n
      · exact ⟨α ^ j, Or.inl rfl, h2p.trans hkp.symm⟩
      · exact ⟨-(α ^ j), Or.inr rfl, by rw [mul_neg, h2n, neg_neg, hkp]⟩
      · exact ⟨-(α ^ j), Or.inr rfl, by rw [mul_neg, h2p, hkn]⟩
      · exact ⟨α ^ j, Or.inl rfl, h2n.trans hkn.symm⟩
    obtain ⟨ε, hε_or, hε_tr⟩ := he_choice
    have hε_ne : ε ≠ 0 := by
      rcases hε_or with rfl | rfl
      · exact pow_ne_zero j hα_ne
      · exact neg_ne_zero.mpr (pow_ne_zero j hα_ne)
    have hε_dvd : (X - Polynomial.C ε) ∣
        X ^ (Fintype.card F + 1) - Polynomial.C (α ^ (2 * j)) := by
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
      have hsq : ε ^ 2 = α ^ (2 * j) := by
        rcases hε_or with rfl | rfl
        · rw [← pow_mul, mul_comm j 2]
        · rw [neg_sq, ← pow_mul, mul_comm j 2]
      calc ε ^ (Fintype.card F + 1) = ε ^ (Fintype.card F - 1) * ε ^ 2 := by
            rw [← pow_add]; congr 1; omega
        _ = α ^ (2 * j) := by rw [FiniteField.pow_card_sub_one_eq_one ε hε_ne, one_mul, hsq]
    obtain ⟨hε_mem, _⟩ := (linear_sub_dvd_X_pow_succ_sub_C_iff hq2 hγ hα rfl ε).mp hε_dvd
    exact ⟨Units.mk0 ε hε_ne, hε_mem, (htr_self ε).trans hε_tr⟩

/-- **Proposition 2 (`\label{prodos}`, equation `\label{pr2eq1}`)**: for even `q` and any
`b ∈ cyclotomicClass γ (q - 1) (2 * j + 1)`, the `alphaOrderIdx α`-indexed complete weight of
`traceCodeword F γ (q - 1) (q + 1) b` equals
`(cyclicShiftEquiv ℕ (q - 1) ^ j) (weightVecEven α)`. -/
theorem indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    (j : ℕ) {b : E} (hb : b ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + 1)) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) b) =
      (TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ j) (weightVecEven α) := by
  set q := Fintype.card F
  set m := q - 1
  have hq : 1 < q := Fintype.one_lt_card
  have hm_pos : 0 < m := by omega
  have hchar : CharP F 2 := charP_two_of_even_card_field hq_even
  ext k
  rw [CodingTheory.indexedCompleteWeight_apply, alphaOrderIdx_apply,
    cyclicShiftEquiv_pow_apply_eq hm_pos j (weightVecEven α) k,
    weightVecEven_apply]
  dsimp only
  have hiff := exists_nonrange_trace_eq_even_iff hq2 hγ hα hq_even j k
  rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα hb (α ^ (k : ℕ)) with
    ⟨h2, hcnt2⟩ | ⟨_, ⟨e, _, he_tr⟩, _⟩ | ⟨hnone, hcnt0⟩
  · rw [hcnt2]
    obtain ⟨i, hi, hk_eq⟩ := hiff.mp h2
    have hi_lt : i < m := (mem_evenIrredSet.mp hi).1
    have hr_eq : ((k : ℕ) + m - j % m) % m = i := by
      have hk_lt : (k : ℕ) % m = (k : ℕ) := Nat.mod_eq_of_lt k.2
      rw [← hk_lt] at hk_eq ⊢
      exact (mod_eq_shift_add_iff hm_pos hi_lt (k : ℕ) j).mp hk_eq
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hr_eq ▸ hi) hn)]
  · exfalso
    have htr0 : Algebra.trace F E (algebraMap F E (e : F)) = 0 := (algebraMap F E).injective (by
      rw [algebraMap_trace_eq hq2, ← map_pow, FiniteField.pow_card, ← two_mul,
        ← map_ofNat (algebraMap F E) 2, ← map_mul, CharTwo.two_eq_zero, zero_mul, map_zero])
    exact pow_ne_zero _ ((isPrimitiveRoot_alpha hq2 hγ hα).ne_zero (by omega))
      (he_tr.symm.trans htr0)
  · rw [hcnt0]
    refine (ite_eq_right_iff.mpr fun hr_mem ↦ absurd (hiff.mpr ?_) ?_).symm
    · refine ⟨((k : ℕ) + m - j % m) % m, hr_mem, ?_⟩
      change (k : ℕ) = (((k : ℕ) + m - j % m) % m + j) % m
      have hk_lt : (k : ℕ) % m = (k : ℕ) := Nat.mod_eq_of_lt k.2
      nth_rw 1 [← hk_lt]
      exact (mod_eq_shift_add_iff hm_pos (mem_evenIrredSet.mp hr_mem).1 (k : ℕ) j).mpr
        (by rw [hk_lt])
    · rintro ⟨r, hr, _, htr⟩
      exact hnone r hr htr

/-- Section V-A base case (`j = 0`) for even `q`: for `a ∈ cyclotomicClass γ (q - 1) 1`,
`indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ (q - 1) (q + 1) a) =
weightVecEven α`. -/
theorem indexedCompleteWeight_traceCodeword_one_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) 1) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) =
      weightVecEven α := by
  simpa using indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass hq2 hγ hα hq_even 0 ha

/-- **Proposition 2 (`\label{prodos}`, equation `\label{pr2eq2}`)**: for odd `q` and any
`b ∈ cyclotomicClass γ (q - 1) (2 * j)`, the `alphaOrderIdx α`-indexed complete weight of
`traceCodeword F γ (q - 1) (q + 1) b` equals
`vecSelfConcat hhalf ((cyclicShiftEquiv ℕ ((q - 1) / 2) ^ j) (weightVecOddZero α))`. -/
theorem indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2))
    (j : ℕ) {b : E} (hb : b ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j)) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) b) =
      vecSelfConcat hhalf
        ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j) (weightVecOddZero α)) := by
  set q := Fintype.card F
  set h := (q - 1) / 2
  have hq : 1 < q := Fintype.one_lt_card
  have hh_pos : 0 < h := by omega
  have hα_prim : IsPrimitiveRoot α (q - 1) := isPrimitiveRoot_alpha hq2 hγ hα
  have hs_lt : twoTraceShiftIdx α < h := twoTraceShiftIdx_lt hq_odd hα_prim
  ext k
  rw [CodingTheory.indexedCompleteWeight_apply, alphaOrderIdx_apply,
    vecSelfConcat_apply,
    cyclicShiftEquiv_pow_apply_eq hh_pos j (weightVecOddZero α), weightVecOddZero_apply]
  dsimp only
  have hb' : b ∈ cyclotomicClass γ (q - 1) (2 * j + 0) := by simpa using hb
  have hiff2 := exists_nonrange_trace_eq_odd_iff hq2 hγ hα hq_odd j (v := 0) (by decide) k
  have hiff1 := exists_unit_trace_eq_odd_iff hq2 hγ hα hq_odd j (v := 0) (by decide) k
  simp only [↓reduceIte, true_and, add_zero] at hiff2 hiff1
  set r := ((k : ℕ) % h + h - j % h) % h
  have hr_eq_s_iff : r = twoTraceShiftIdx α ↔
      (k : ℕ) % h = (twoTraceShiftIdx α + j) % h :=
    (mod_eq_shift_add_iff hh_pos hs_lt (k : ℕ) j).symm
  rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα hb' (α ^ (k : ℕ)) with
    ⟨h2, hcnt2⟩ | ⟨_, h1, hcnt1⟩ | ⟨hnone, hcnt0⟩
  · rw [hcnt2]
    obtain ⟨i, hi, hk_eq⟩ := hiff2.mp h2
    have hr_eq : r = i :=
      (mod_eq_shift_add_iff hh_pos (mem_oddIrredSetZero.mp hi).1 (k : ℕ) j).mp hk_eq
    have hr_mem : r ∈ oddIrredSetZero α q := by rw [hr_eq]; exact hi
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hr_mem hn)]
  · rw [hcnt1]
    have hr_s : r = twoTraceShiftIdx α := hr_eq_s_iff.mpr (hiff1.mp h1)
    have hr_not_mem : r ∉ oddIrredSetZero α q :=
      hr_s ▸ twoTraceShiftIdx_notMem_oddIrredSetZero hq_odd hα_prim
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hr_not_mem),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hr_s hn)]
  · rw [hcnt0]
    have hr_not_mem : r ∉ oddIrredSetZero α q := fun hm ↦ by
      obtain ⟨u, hu, _, htr⟩ := hiff2.mpr ⟨r, hm,
        (mod_eq_shift_add_iff hh_pos (mem_oddIrredSetZero.mp hm).1 (k : ℕ) j).mpr rfl⟩
      exact hnone u hu htr
    have hr_ne_s : r ≠ twoTraceShiftIdx α := fun hs ↦ by
      obtain ⟨e, he_mem, he_tr⟩ := hiff1.mpr (hr_eq_s_iff.mp hs)
      exact hnone (algebraMap F E (e : F)) he_mem he_tr
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hr_not_mem),
      ite_eq_right_iff.mpr (fun hs ↦ absurd hs hr_ne_s)]

/-- Periodic-repetition (`vecRepeat`) formulation of equation `\label{pr2eq2}` for odd `q`. -/
theorem indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass_vecRepeat
    [DecidableEq F] (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hh_pos : 0 < (Fintype.card F - 1) / 2)
    (j : ℕ) {b : E} (hb : b ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j)) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) b) =
      vecRepeat (Fintype.card F - 1) hh_pos
        ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j) (weightVecOddZero α)) := by
  have hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))).symm
  rw [vecRepeat_eq_vecSelfConcat hhalf hh_pos]
  exact indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass
    hq2 hγ hα hq_odd hhalf j hb

/-- Section V-A base case (`j = 0`) for odd `q` and `a ∈ cyclotomicClass γ (q - 1) 0`:
`indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ (q - 1) (q + 1) a) =
vecSelfConcat hhalf (weightVecOddZero α)`. -/
theorem indexedCompleteWeight_traceCodeword_zero_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2))
    {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) 0) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) =
      vecSelfConcat hhalf (weightVecOddZero α) := by
  simpa using
    indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass hq2 hγ hα hq_odd hhalf 0 ha

/-- Periodic-repetition (`vecRepeat`) base case (`j = 0`) for odd `q` and
`a ∈ cyclotomicClass γ (q - 1) 0`. -/
theorem indexedCompleteWeight_traceCodeword_zero_odd_vecRepeat [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hh_pos : 0 < (Fintype.card F - 1) / 2)
    {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) 0) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) =
      vecRepeat (Fintype.card F - 1) hh_pos (weightVecOddZero α) := by
  simpa using indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass_vecRepeat
    hq2 hγ hα hq_odd hh_pos 0 ha

/-- **Proposition 2 (`\label{prodos}`, equation `\label{pr2eq3}`)**: for odd `q` and any
`b' ∈ cyclotomicClass γ (q - 1) (2 * j + 1)`, the `alphaOrderIdx α`-indexed complete weight of
`traceCodeword F γ (q - 1) (q + 1) b'` equals
`vecSelfConcat hhalf ((cyclicShiftEquiv ℕ ((q - 1) / 2) ^ j) (weightVecOddOne α))`. -/
theorem indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2))
    (j : ℕ) {b' : E} (hb' : b' ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + 1)) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) b') =
      vecSelfConcat hhalf
        ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j) (weightVecOddOne α)) := by
  set q := Fintype.card F
  set h := (q - 1) / 2
  have hq : 1 < q := Fintype.one_lt_card
  have hh_pos : 0 < h := by omega
  ext k
  rw [CodingTheory.indexedCompleteWeight_apply, alphaOrderIdx_apply,
    vecSelfConcat_apply,
    cyclicShiftEquiv_pow_apply_eq hh_pos j (weightVecOddOne α), weightVecOddOne_apply]
  dsimp only
  have hiff2 := exists_nonrange_trace_eq_odd_iff hq2 hγ hα hq_odd j (v := 1) (by decide) k
  have hiff1 := exists_unit_trace_eq_odd_iff hq2 hγ hα hq_odd j (v := 1) (by decide) k
  simp only [Nat.one_ne_zero, ↓reduceIte, false_and, iff_false] at hiff2 hiff1
  set r := ((k : ℕ) % h + h - j % h) % h
  rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα hb' (α ^ (k : ℕ)) with
    ⟨h2, hcnt2⟩ | ⟨_, h1, _⟩ | ⟨hnone, hcnt0⟩
  · rw [hcnt2]
    obtain ⟨i, hi, hk_eq⟩ := hiff2.mp h2
    have hr_eq : r = i :=
      (mod_eq_shift_add_iff hh_pos (mem_oddIrredSetOne.mp hi).1 (k : ℕ) j).mp hk_eq
    have hr_mem : r ∈ oddIrredSetOne α q := by rw [hr_eq]; exact hi
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hr_mem hn)]
  · exact absurd h1 hiff1
  · rw [hcnt0]
    have hr_not_mem : r ∉ oddIrredSetOne α q := fun hm ↦ by
      obtain ⟨u, hu, _, htr⟩ := hiff2.mpr ⟨r, hm,
        (mod_eq_shift_add_iff hh_pos (mem_oddIrredSetOne.mp hm).1 (k : ℕ) j).mpr rfl⟩
      exact hnone u hu htr
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hr_not_mem)]

/-- Periodic-repetition (`vecRepeat`) formulation of equation `\label{pr2eq3}` for odd `q`. -/
theorem indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass_vecRepeat
    [DecidableEq F] (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hh_pos : 0 < (Fintype.card F - 1) / 2)
    (j : ℕ) {b' : E} (hb' : b' ∈ cyclotomicClass γ (Fintype.card F - 1) (2 * j + 1)) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) b') =
      vecRepeat (Fintype.card F - 1) hh_pos
        ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j) (weightVecOddOne α)) := by
  have hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))).symm
  rw [vecRepeat_eq_vecSelfConcat hhalf hh_pos]
  exact indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass
    hq2 hγ hα hq_odd hhalf j hb'

/-- Section V-A base case (`j = 0`) for odd `q` and `a ∈ cyclotomicClass γ (q - 1) 1`:
`indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ (q - 1) (q + 1) a) =
vecSelfConcat hhalf (weightVecOddOne α)`. -/
theorem indexedCompleteWeight_traceCodeword_one_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2))
    {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) 1) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) =
      vecSelfConcat hhalf (weightVecOddOne α) := by
  simpa using
    indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass hq2 hγ hα hq_odd hhalf 0 ha

/-- Periodic-repetition (`vecRepeat`) base case (`j = 0`) for odd `q` and
`a ∈ cyclotomicClass γ (q - 1) 1`. -/
theorem indexedCompleteWeight_traceCodeword_one_odd_vecRepeat [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hh_pos : 0 < (Fintype.card F - 1) / 2)
    {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) 1) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) =
      vecRepeat (Fintype.card F - 1) hh_pos (weightVecOddOne α) := by
  simpa using indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass_vecRepeat
    hq2 hγ hα hq_odd hh_pos 0 ha

end PropositionTwo

end Papers.arxiv_2506_11349
