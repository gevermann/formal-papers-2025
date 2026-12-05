module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A generalization of
   Deterministic Finite Automata related to discharging", arXiv:2506.14072 (v1),
   https://arxiv.org/abs/2506.14072v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.RegularSequence.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2506_14072.FredholmRueppelExample

import PaperLib.Computability.AutomaticSequence.Basic
import PaperLib.Computability.RegularSequence.ModularReduction
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-`k`-Regular Sequences and Singleton Reduction to `k`-Regularity

This module formalizes Section 3 of John M. Campbell, *"A generalization of Deterministic Finite
Automata related to discharging"* (`arXiv:2506.14072v1`), establishing the affine-combination
formulation of integer `k`-regular sequences, its equivalence with `TauCeti.IsKRegular ℤ k`,
quasi-`k`-regular integer sequences, the binary sum-of-digits and prime-twisted binary recurrence
examples, quasi-`4`-regularity of the DDFAO-derived sequence `eSeq`, and the singleton-option
reduction theorem back to `k`-regularity. All declarations hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_14072.IsPaperKRegular`,
  `Papers.arxiv_2506_14072.isPaperKRegular_iff_isKRegular`
- `Papers.arxiv_2506_14072.binaryDigitSum`,
  `Papers.arxiv_2506_14072.isPaperKRegular_binaryDigitSum`,
  `Papers.arxiv_2506_14072.isKRegular_binaryDigitSum`
- `Papers.arxiv_2506_14072.IsQuasiKRegularWith`, `Papers.arxiv_2506_14072.IsQuasiKRegular`,
  `Papers.arxiv_2506_14072.isPaperKRegular_of_isQuasiKRegularWith_singleton`,
  `Papers.arxiv_2506_14072.isKRegular_of_isQuasiKRegularWith_singleton`,
  `Papers.arxiv_2506_14072.IsPaperKRegular.isQuasiKRegular`
- `Papers.arxiv_2506_14072.mathcalT`, `Papers.arxiv_2506_14072.isQuasiKRegular_two_mathcalT`,
  `Papers.arxiv_2506_14072.not_isKRegular_mathcalT`,
  `Papers.arxiv_2506_14072.not_isPaperKRegular_mathcalT`
- `Papers.arxiv_2506_14072.isQuasiKRegular_four_of_dyadic_relations`,
  `Papers.arxiv_2506_14072.isQuasiKRegular_four_eSeq`,
  `Papers.arxiv_2506_14072.isQuasiKRegular_of_range_subset_finset`,
  `Papers.arxiv_2506_14072.exists_isQuasiKRegular_mul_not_isQuasiKRegular`,
  `Papers.arxiv_2506_14072.exists_isQuasiKRegular_cauchyConv_not_isQuasiKRegular`

## Source correspondence

- `DischargingDFAv193.tex` (`arXiv:2506.14072v1`), Section 3:
  - Equivalence remark (lines 865–867) and `\label{definitionkreg}` (lines 869–875):
    `IsPaperKRegular`, `isPaperKRegular_iff_isKRegular`
  - Binary sum-of-digits example (lines 877–882): `binaryDigitSum`, `binaryDigitSum_two_mul`,
    `binaryDigitSum_two_mul_add_one`, `isPaperKRegular_binaryDigitSum`, `isKRegular_binaryDigitSum`
  - `\label{definitionquasi}` (lines 952–967): `IsQuasiKRegularWith`, `IsQuasiKRegular`
  - `\label{exmathcalT}`, `\eqref{mathcalevenin}` (lines 969–984): `mathcalT`,
    `mathcalT_two_mul_mem`, `mathcalT_prefix`, `isQuasiKRegular_two_mathcalT`,
    `not_isKRegular_mathcalT`, `not_isPaperKRegular_mathcalT`
  - `\label{showequasi}` (lines 988–993): `isQuasiKRegular_four_of_dyadic_relations`,
    `isQuasiKRegular_four_eSeq`
  - `\label{quasiktheorem}` (lines 1002–1020): `isPaperKRegular_of_isQuasiKRegularWith_singleton`,
    `isPaperKRegular_of_isQuasiKRegularWith_eq_singleton`,
    `isKRegular_of_isQuasiKRegularWith_singleton`

## Formalization Notes

- Lines 1022–1023 (`arXiv:2506.14072v1`) remark without proof that the set of all quasi-`k`-regular
  integer sequences forms a ring structure generalizing the ring of `k`-regular sequences. Under
  `\label{definitionquasi}` (lines 952–967), every integer sequence taking finitely many values is
  quasi-`k`-regular (`isQuasiKRegular_of_range_subset_finset`), whereas neither pointwise
  multiplication (`exists_isQuasiKRegular_mul_not_isQuasiKRegular`) nor Cauchy convolution
  (`exists_isQuasiKRegular_cauchyConv_not_isQuasiKRegular`) preserves quasi-`k`-regularity for any
  base `k ≥ 2`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_14072

open TauCeti PaperLib.Computability

/-! ### Affine-combination `k`-regularity and equivalence with `TauCeti.IsKRegular` -/

/-- Affine-combination `k`-regularity for `s : ℕ → ℤ`: for some `E : ℕ` and all `e > E`,
`r < k ^ e`, `n ↦ s (k ^ e * n + r)` is an integer linear combination of a constant sequence and
subsequences `n ↦ s (k ^ f * n + b)` with `f ≤ E` and `b < k ^ f`. -/
def IsPaperKRegular (k : ℕ) (s : ℕ → ℤ) : Prop :=
  ∃ E : ℕ, ∀ e > E, ∀ r < k ^ e, ∃ (d : ℕ) (cConst : ℤ) (c : Fin d → ℤ) (f b : Fin d → ℕ),
    (∀ i, f i ≤ E ∧ b i < k ^ f i) ∧
      ∀ n : ℕ, s (k ^ e * n + r) = cConst + ∑ i : Fin d, c i * s (k ^ f i * n + b i)

/-- Definitional unfolding of `IsPaperKRegular`. -/
theorem isPaperKRegular_def (k : ℕ) (s : ℕ → ℤ) :
    IsPaperKRegular k s = ∃ E : ℕ, ∀ e > E, ∀ r < k ^ e,
      ∃ (d : ℕ) (cConst : ℤ) (c : Fin d → ℤ) (f b : Fin d → ℕ), (∀ i, f i ≤ E ∧ b i < k ^ f i) ∧
        ∀ n : ℕ, s (k ^ e * n + r) = cConst + ∑ i : Fin d, c i * s (k ^ f i * n + b i) := by rfl

/-- Equivalence between `IsPaperKRegular k s` and `TauCeti.IsKRegular ℤ k s`. -/
theorem isPaperKRegular_iff_isKRegular (k : ℕ) (s : ℕ → ℤ) :
    IsPaperKRegular k s ↔ IsKRegular ℤ k s := by
  constructor
  · rintro ⟨E, hE⟩
    let S : Set (ℕ → ℤ) := insert (fun _ : ℕ ↦ (1 : ℤ)) (boundedKernel k E s)
    have hW_fg : (Submodule.span ℤ S).FG :=
      Submodule.fg_def.mpr ⟨S, (finite_boundedKernel k E s).insert _, rfl⟩
    have hsub : kernel k s ⊆ (Submodule.span ℤ S : Set (ℕ → ℤ)) := by
      intro g hg; rcases mem_kernel.mp hg with ⟨e, r, hr, rfl⟩
      by_cases he : e ≤ E
      · exact Submodule.subset_span
          (Set.mem_insert_of_mem _ (mem_boundedKernel.mpr ⟨e, he, r, hr, rfl⟩))
      · obtain ⟨d, cConst, c, f, b, hfb, hcomb⟩ := hE e (Nat.lt_of_not_ge he) r hr
        have hfun : (fun n : ℕ ↦ s (k ^ e * n + r)) = cConst • (fun _ : ℕ ↦ (1 : ℤ)) +
            ∑ i : Fin d, c i • (fun n : ℕ ↦ s (k ^ f i * n + b i)) := by
          ext n; simp [hcomb n, Finset.sum_apply]
        rw [hfun]
        refine add_mem (Submodule.smul_mem _ cConst (Submodule.subset_span (Set.mem_insert _ _)))
          (sum_mem fun i _ ↦ Submodule.smul_mem _ (c i) (Submodule.subset_span ?_))
        exact Set.mem_insert_of_mem _ (mem_boundedKernel.mpr ⟨f i, (hfb i).1, b i, (hfb i).2, rfl⟩)
    exact (isKRegular_iff (R := ℤ) (k := k) s).mpr
      (Submodule.FG.of_le hW_fg (Submodule.span_le.mpr hsub))
  · intro hs
    obtain ⟨E, hE⟩ := (isKRegular_iff_exists_linearCombination (R := ℤ) (k := k) (s := s)).mp hs
    refine ⟨E, fun e he r hr ↦ ?_⟩
    obtain ⟨ι, hfin, c, f, b, hfb, hcomb⟩ := hE e he r hr
    let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, 0, c ∘ eqv, f ∘ eqv, b ∘ eqv, fun i ↦ hfb (eqv i), fun n ↦ ?_⟩
    rw [zero_add, hcomb n]
    simpa [Function.comp_apply, zsmul_eq_mul] using
      (Equiv.sum_comp eqv fun j ↦ c j * s (k ^ f j * n + b j)).symm

/-! ### Prototypical `2`-regular example: binary sum of digits -/

/-- The integer-valued base-`2` sum-of-digits sequence `s₂(n)` counting `1`-digits of `n`. -/
def binaryDigitSum (n : ℕ) : ℤ := ((Nat.digits 2 n).sum : ℤ)

/-- Definitional unfolding of `binaryDigitSum`. -/
theorem binaryDigitSum_def (n : ℕ) : binaryDigitSum n = ((Nat.digits 2 n).sum : ℤ) := by rfl

@[simp] theorem binaryDigitSum_zero : binaryDigitSum 0 = 0 := by rfl
@[simp] theorem binaryDigitSum_one : binaryDigitSum 1 = 1 := by decide

/-- Doubling `n` preserves the number of `1`-digits in base `2`. -/
theorem binaryDigitSum_two_mul (n : ℕ) : binaryDigitSum (2 * n) = binaryDigitSum n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [binaryDigitSum_def, binaryDigitSum_def,
      Nat.digits_def' (by decide : 2 ≤ 2) (by omega : 0 < 2 * n)]; simp

/-- Appending a trailing `1`-bit increments the base-`2` sum of digits by `1`. -/
theorem binaryDigitSum_two_mul_add_one (n : ℕ) :
    binaryDigitSum (2 * n + 1) = binaryDigitSum n + 1 := by
  rw [binaryDigitSum_def, binaryDigitSum_def,
    Nat.digits_def' (by decide : 2 ≤ 2) (Nat.succ_pos _),
    show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, List.sum_cons]; omega

private lemma binaryDigitSum_two_pow_mul_add {e r : ℕ} (hr : r < 2 ^ e) (n : ℕ) :
    binaryDigitSum (2 ^ e * n + r) = binaryDigitSum r + binaryDigitSum n := by
  induction e generalizing r with
  | zero => rcases (by omega : r = 0) with rfl; simp
  | succ e ih =>
    have hq : r / 2 < 2 ^ e := by omega
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hrr : binaryDigitSum r = binaryDigitSum (r / 2) := by
        conv_lhs => rw [show r = 2 * (r / 2) by omega]
        exact binaryDigitSum_two_mul (r / 2)
      rw [show 2 ^ (e + 1) * n + r = 2 * (2 ^ e * n + r / 2) by rw [pow_succ', mul_assoc]; omega,
        binaryDigitSum_two_mul, ih hq, hrr]
    · have hrr : binaryDigitSum r = binaryDigitSum (r / 2) + 1 := by
        conv_lhs => rw [show r = 2 * (r / 2) + 1 by omega]
        exact binaryDigitSum_two_mul_add_one (r / 2)
      rw [show 2 ^ (e + 1) * n + r = 2 * (2 ^ e * n + r / 2) + 1 by
          rw [pow_succ', mul_assoc]; omega, binaryDigitSum_two_mul_add_one, ih hq, hrr]; ring

/-- The binary sum-of-digits sequence `binaryDigitSum` satisfies `IsPaperKRegular 2`. -/
theorem isPaperKRegular_binaryDigitSum : IsPaperKRegular 2 binaryDigitSum :=
  ⟨0, fun _ _ r hr ↦ ⟨1, binaryDigitSum r, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ by simp, fun n ↦ by simp [binaryDigitSum_two_pow_mul_add hr n]⟩⟩

/-- The binary sum-of-digits sequence `binaryDigitSum` is `(ℤ, 2)`-regular. -/
theorem isKRegular_binaryDigitSum : IsKRegular ℤ 2 binaryDigitSum :=
  (isPaperKRegular_iff_isKRegular 2 binaryDigitSum).mp isPaperKRegular_binaryDigitSum

/-! ### Quasi-`k`-regular sequences and singleton reduction to `k`-regularity -/

/-- Parameterized quasi-`k`-regularity of `s : ℕ → ℤ` with exponent bound `E`, threshold `m`, and
option sets `I e he r hr = {1, ..., N}`: for each `e > E`, `r < k ^ e`, and `n ≥ m`, some option
`j ∈ I e he r hr` expresses `s (k ^ e * n + r)` as an affine `ℤ`-combination of `s (k ^ f * n + b)`
with `f ≤ E` and `b < k ^ f`. -/
def IsQuasiKRegularWith (k E m : ℕ) (I : ∀ e > E, ∀ r < k ^ e, Finset ℕ) (s : ℕ → ℤ) : Prop :=
  (∀ e (he : e > E) r (hr : r < k ^ e), ∃ N ≥ 1, I e he r hr = Finset.Icc 1 N) ∧
    ∀ e (he : e > E) r (hr : r < k ^ e),
      ∃ (d : ℕ → ℕ) (cConst : ℕ → ℤ) (c : ℕ → ℕ → ℤ) (f b : ℕ → ℕ → ℕ),
        (∀ j ∈ I e he r hr, ∀ i < d j, f j i ≤ E ∧ b j i < k ^ f j i) ∧
          ∀ n ≥ m, ∃ j ∈ I e he r hr, s (k ^ e * n + r) =
            cConst j + ∑ i ∈ Finset.range (d j), c j i * s (k ^ f j i * n + b j i)

/-- Definitional unfolding of `IsQuasiKRegularWith`. -/
theorem isQuasiKRegularWith_def (k E m : ℕ) (I : ∀ e > E, ∀ r < k ^ e, Finset ℕ) (s : ℕ → ℤ) :
    IsQuasiKRegularWith k E m I s =
      ((∀ e (he : e > E) r (hr : r < k ^ e), ∃ N ≥ 1, I e he r hr = Finset.Icc 1 N) ∧
        ∀ e (he : e > E) r (hr : r < k ^ e),
          ∃ (d : ℕ → ℕ) (cConst : ℕ → ℤ) (c : ℕ → ℕ → ℤ) (f b : ℕ → ℕ → ℕ),
            (∀ j ∈ I e he r hr, ∀ i < d j, f j i ≤ E ∧ b j i < k ^ f j i) ∧
              ∀ n ≥ m, ∃ j ∈ I e he r hr, s (k ^ e * n + r) =
                cConst j + ∑ i ∈ Finset.range (d j), c j i * s (k ^ f j i * n + b j i)) := by rfl

/-- An integer sequence `s : ℕ → ℤ` is quasi-`k`-regular if it satisfies `IsQuasiKRegularWith`
for some exponent bound `E`, threshold `m`, and finite consecutive option sets `I`. -/
def IsQuasiKRegular (k : ℕ) (s : ℕ → ℤ) : Prop :=
  ∃ (E m : ℕ) (I : ∀ e > E, ∀ r < k ^ e, Finset ℕ), IsQuasiKRegularWith k E m I s

/-- Definitional unfolding of `IsQuasiKRegular`. -/
theorem isQuasiKRegular_def (k : ℕ) (s : ℕ → ℤ) :
    IsQuasiKRegular k s =
      ∃ (E m : ℕ) (I : ∀ e > E, ∀ r < k ^ e, Finset ℕ), IsQuasiKRegularWith k E m I s := by rfl

/-- If `s` is quasi-`k`-regular with `m = 0` and singleton option sets `{j₀}`, then `s` satisfies
`IsPaperKRegular k s`. -/
theorem isPaperKRegular_of_isQuasiKRegularWith_eq_singleton {k E : ℕ}
    {I : ∀ e > E, ∀ r < k ^ e, Finset ℕ} {s : ℕ → ℤ} (hQ : IsQuasiKRegularWith k E 0 I s)
    (hsing : ∀ e (he : e > E) r (hr : r < k ^ e), ∃ j₀ : ℕ, I e he r hr = {j₀}) :
    IsPaperKRegular k s := by
  refine ⟨E, fun e he r hr ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hsing e he r hr
  obtain ⟨d, cConst, c, f, b, hfb, hcomb⟩ := hQ.2 e he r hr
  refine ⟨d j₀, cConst j₀, fun i ↦ c j₀ i.val, fun i ↦ f j₀ i.val, fun i ↦ b j₀ i.val,
    fun i ↦ hfb j₀ (by simp [hj₀]) i.val i.isLt, fun n ↦ ?_⟩
  obtain ⟨j, hj, hjn⟩ := hcomb n (Nat.zero_le n)
  rcases Finset.mem_singleton.mp (hj₀ ▸ hj) with rfl
  rw [hjn, ← Fin.sum_univ_eq_sum_range]

/-- If `s` is quasi-`k`-regular with `m = 0` and every option set `I e he r hr` has cardinality
`1`, then `s` is `k`-regular in the sense of `IsPaperKRegular k s`. -/
theorem isPaperKRegular_of_isQuasiKRegularWith_singleton {k E : ℕ}
    {I : ∀ e > E, ∀ r < k ^ e, Finset ℕ} {s : ℕ → ℤ} (hQ : IsQuasiKRegularWith k E 0 I s)
    (hcard : ∀ e (he : e > E) r (hr : r < k ^ e), (I e he r hr).card = 1) :
    IsPaperKRegular k s :=
  isPaperKRegular_of_isQuasiKRegularWith_eq_singleton hQ fun e he r hr ↦
    Finset.card_eq_one.mp (hcard e he r hr)

/-- Canonical `TauCeti.IsKRegular` form of the singleton reduction theorem. -/
theorem isKRegular_of_isQuasiKRegularWith_singleton {k E : ℕ}
    {I : ∀ e > E, ∀ r < k ^ e, Finset ℕ} {s : ℕ → ℤ} (hQ : IsQuasiKRegularWith k E 0 I s)
    (hcard : ∀ e (he : e > E) r (hr : r < k ^ e), (I e he r hr).card = 1) :
    IsKRegular ℤ k s :=
  (isPaperKRegular_iff_isKRegular k s).mp
    (isPaperKRegular_of_isQuasiKRegularWith_singleton hQ hcard)

/-- Every `k`-regular integer sequence is quasi-`k`-regular with `m = 0` and `I = {1}`. -/
theorem IsPaperKRegular.isQuasiKRegular {k : ℕ} {s : ℕ → ℤ} (hs : IsPaperKRegular k s) :
    IsQuasiKRegular k s := by
  obtain ⟨E, hE⟩ := hs
  refine ⟨E, 0, fun _ _ _ _ ↦ Finset.Icc 1 1,
    ⟨fun _ _ _ _ ↦ ⟨1, le_rfl, rfl⟩, fun e he r hr ↦ ?_⟩⟩
  obtain ⟨d₀, cConst₀, c₀, f₀, b₀, hfb₀, hcomb₀⟩ := hE e he r hr
  refine ⟨fun _ ↦ d₀, fun _ ↦ cConst₀, fun _ i ↦ if hi : i < d₀ then c₀ ⟨i, hi⟩ else 0,
    fun _ i ↦ if hi : i < d₀ then f₀ ⟨i, hi⟩ else 0,
    fun _ i ↦ if hi : i < d₀ then b₀ ⟨i, hi⟩ else 0,
    fun _ _ i hi ↦ by simp [hi, hfb₀ ⟨i, hi⟩], fun n _ ↦ ⟨1, by simp, ?_⟩⟩
  rw [hcomb₀ n, ← Fin.sum_univ_eq_sum_range]; simp

/-- Every `(ℤ, k)`-regular sequence is quasi-`k`-regular. -/
theorem isQuasiKRegular_of_isKRegular {k : ℕ} {s : ℕ → ℤ} (hs : IsKRegular ℤ k s) :
    IsQuasiKRegular k s :=
  ((isPaperKRegular_iff_isKRegular k s).mpr hs).isQuasiKRegular

/-! ### Prime-twisted binary sequence `mathcalT`: quasi-`2`-regular but not `k`-regular -/

/-- The prime-twisted binary sequence `𝒯 : ℕ → ℤ` defined by `𝒯(0) = 0`,
`𝒯(2n) = 1 - 𝒯(n)` if `n` is prime and `𝒯(n)` otherwise, and `𝒯(2n + 1) = 1 - 𝒯(n)`. -/
def mathcalT (n : ℕ) : ℤ :=
  if n = 0 then 0
  else if n % 2 = 0 then if (n / 2).Prime then 1 - mathcalT (n / 2) else mathcalT (n / 2)
  else 1 - mathcalT (n / 2)
termination_by n
decreasing_by all_goals omega

@[simp] theorem mathcalT_zero : mathcalT 0 = 0 := by rw [mathcalT]; simp

/-- Even-index recurrence for `mathcalT`: flips `𝒯(n)` when `n` is prime and preserves it else. -/
theorem mathcalT_two_mul (n : ℕ) :
    mathcalT (2 * n) = if n.Prime then 1 - mathcalT n else mathcalT n := by
  by_cases hn : n = 0
  · subst hn; simp [Nat.not_prime_zero]
  · rw [mathcalT]
    simp [show 2 * n ≠ 0 by omega, show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

/-- Odd-index recurrence for `mathcalT`: `𝒯(2n + 1) = 1 - 𝒯(n)` for all `n : ℕ`. -/
@[simp] theorem mathcalT_two_mul_add_one (n : ℕ) : mathcalT (2 * n + 1) = 1 - mathcalT n := by
  rw [mathcalT]; simp [show (2 * n + 1) / 2 = n by omega]

/-- For every `n : ℕ`, `mathcalT (2 * n)` belongs to `{1 - mathcalT n, mathcalT n}`. -/
theorem mathcalT_two_mul_mem (n : ℕ) :
    mathcalT (2 * n) = 1 - mathcalT n ∨ mathcalT (2 * n) = mathcalT n := by
  rw [mathcalT_two_mul]; split_ifs <;> simp

/-- Every value of `mathcalT` is `0` or `1`. -/
theorem mathcalT_mem_zero_one (n : ℕ) : mathcalT n = 0 ∨ mathcalT n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; exact Or.inl mathcalT_zero
    · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · rw [show n = 2 * (n / 2) by omega]
        rcases mathcalT_two_mul_mem (n / 2) with h | h <;>
          rcases ih (n / 2) (by omega) with ih0 | ih1 <;> omega
      · rw [show n = 2 * (n / 2) + 1 by omega, mathcalT_two_mul_add_one]
        rcases ih (n / 2) (by omega) with ih0 | ih1 <;> omega

/-- Explicit verification of the initial 23 entries of `mathcalT`. -/
theorem mathcalT_prefix :
    List.map mathcalT (List.range 23) =
      [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0] := by
  rw [show List.range 23 =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] by rfl]
  simp only [List.map]; norm_num [mathcalT]

private lemma mathcalT_two_pow_mul_add_mem {e r : ℕ} (hr : r < 2 ^ e) (n : ℕ) :
    mathcalT (2 ^ e * n + r) = mathcalT n ∨ mathcalT (2 ^ e * n + r) = 1 - mathcalT n := by
  induction e generalizing r with
  | zero => rcases (by omega : r = 0) with rfl; exact Or.inl (by simp)
  | succ e ih =>
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · rw [show 2 ^ (e + 1) * n + r = 2 * (2 ^ e * n + r / 2) by rw [pow_succ', mul_assoc]; omega]
      rcases mathcalT_two_mul_mem (2 ^ e * n + r / 2) with h1 | h1 <;>
        rcases ih (by omega : r / 2 < 2 ^ e) with h2 | h2 <;> omega
    · rw [show 2 ^ (e + 1) * n + r = 2 * (2 ^ e * n + r / 2) + 1 by
          rw [pow_succ', mul_assoc]; omega, mathcalT_two_mul_add_one]
      rcases ih (by omega : r / 2 < 2 ^ e) with h2 | h2 <;> omega

/-- The prime-twisted sequence `mathcalT` is quasi-`2`-regular. -/
theorem isQuasiKRegular_two_mathcalT : IsQuasiKRegular 2 mathcalT := by
  refine ⟨0, 0, fun _ _ _ _ ↦ Finset.Icc 1 2, ⟨fun _ _ _ _ ↦ ⟨2, by decide, rfl⟩,
    fun e _ r hr ↦ ⟨fun _ ↦ 1, fun j ↦ if j = 1 then 0 else 1,
      fun j _ ↦ if j = 1 then 1 else -1, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ _ ↦ by simp,
      fun n _ ↦ ?_⟩⟩⟩
  rcases mathcalT_two_pow_mul_add_mem hr n with h | h
  · exact ⟨1, by simp, by simp [h]⟩
  · exact ⟨2, by simp, by simp [h]; ring⟩

private lemma not_isAutomatic_decide_prime {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ IsAutomatic k (fun n : ℕ ↦ decide n.Prime) := by
  intro hauto
  let p : ℕ → Bool := fun n ↦ decide n.Prime
  let _ : Finite (kernel k p) := (isAutomatic_iff_finite_kernel hk).mp hauto
  have hpow_gt (e : ℕ) : 1 < k ^ (e + 1) :=
    lt_of_lt_of_le (by omega : 1 < k) (Nat.le_self_pow (by omega) k)
  obtain ⟨x, y, hxy, heq_sub⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun e : ℕ ↦ (⟨_, mem_kernel.mpr ⟨e + 1, 1, hpow_gt e, rfl⟩⟩ : kernel k p))
  obtain ⟨e₁, e₂, hlt, hfeq⟩ : ∃ e₁ e₂ : ℕ, e₁ < e₂ ∧
      (fun n : ℕ ↦ p (k ^ (e₁ + 1) * n + 1)) = (fun n : ℕ ↦ p (k ^ (e₂ + 1) * n + 1)) := by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, Subtype.ext_iff.mp heq_sub⟩
    · exact ⟨y, x, h, (Subtype.ext_iff.mp heq_sub).symm⟩
  have ha_step (n : ℕ) : p (k ^ (e₁ + 1) * n + 1) = p (k ^ (e₁ + 1 + (e₂ - e₁)) * n + 1) := by
    simpa [show e₂ + 1 = e₁ + 1 + (e₂ - e₁) by omega] using congr_fun hfeq n
  have ha_iter (t n : ℕ) :
      p (k ^ (e₁ + 1) * n + 1) = p (k ^ (e₁ + 1 + t * (e₂ - e₁)) * n + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      conv_rhs =>
        rw [show e₁ + 1 + (t + 1) * (e₂ - e₁) = (e₁ + 1 + (e₂ - e₁)) + t * (e₂ - e₁) by ring,
          pow_add, mul_assoc, ← ha_step, ← mul_assoc, ← pow_add]
      exact ih
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_modEq 1
    (by positivity : k ^ (e₁ + 1) ≠ 0) (Nat.coprime_one_left _)
  have hq_rem : q % k ^ (e₁ + 1) = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (hpow_gt e₁)] using hq_mod
  have hq_eq : k ^ (e₁ + 1) * (q / k ^ (e₁ + 1)) + 1 = q := by
    have := Nat.div_add_mod q (k ^ (e₁ + 1)); omega
  have hn₀_pos : 1 ≤ q / k ^ (e₁ + 1) := by
    rcases Nat.eq_zero_or_pos (q / k ^ (e₁ + 1)) with h0 | hpos
    · rw [h0, mul_zero, zero_add] at hq_eq; omega
    · exact hpos
  have hM_prime : (k ^ (e₁ + 1 + (q - 1) * (e₂ - e₁)) * (q / k ^ (e₁ + 1)) + 1).Prime := by
    have hpM := ha_iter (q - 1) (q / k ^ (e₁ + 1))
    rw [hq_eq] at hpM; simpa [p, hq_prime] using hpM.symm
  have hq_lt_M : q < k ^ (e₁ + 1 + (q - 1) * (e₂ - e₁)) * (q / k ^ (e₁ + 1)) + 1 := by
    have hexp_lt : e₁ + 1 < e₁ + 1 + (q - 1) * (e₂ - e₁) := by
      have := Nat.mul_pos (by have := hq_prime.two_le; omega : 0 < q - 1) (by omega : 0 < e₂ - e₁)
      omega
    have := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < k) hexp_lt) hn₀_pos
    omega
  let _ : Fact q.Prime := ⟨hq_prime⟩
  have hkd_ne_zero : ((k ^ (e₂ - e₁) : ℕ) : ZMod q) ≠ 0 := by
    intro hzero; rw [Nat.cast_pow] at hzero
    have hqk : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp (eq_zero_of_pow_eq_zero hzero)
    have hq_dvd_ka : q ∣ k ^ (e₁ + 1) * (q / k ^ (e₁ + 1)) :=
      dvd_mul_of_dvd_left (dvd_trans hqk (dvd_pow_self k (by omega))) _
    have hq_dvd_q : q ∣ k ^ (e₁ + 1) * (q / k ^ (e₁ + 1)) + 1 := by rw [hq_eq]
    have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hq_dvd_ka).mp hq_dvd_q); omega
  have hM_mod_zero :
      ((k ^ (e₁ + 1 + (q - 1) * (e₂ - e₁)) * (q / k ^ (e₁ + 1)) + 1 : ℕ) : ZMod q) = 0 := by
    have hpow_eq : ((k ^ (e₁ + 1 + (q - 1) * (e₂ - e₁)) : ℕ) : ZMod q) =
        ((k ^ (e₁ + 1) : ℕ) : ZMod q) := by
      rw [show e₁ + 1 + (q - 1) * (e₂ - e₁) = (e₁ + 1) + (e₂ - e₁) * (q - 1) by ring,
        pow_add, pow_mul, Nat.cast_mul, Nat.cast_pow (k ^ (e₂ - e₁)),
        ZMod.pow_card_sub_one_eq_one hkd_ne_zero, mul_one]
    rw [Nat.cast_add, Nat.cast_mul, hpow_eq, ← Nat.cast_mul, ← Nat.cast_add,
      show k ^ (e₁ + 1) * (q / k ^ (e₁ + 1)) + 1 = q from hq_eq]
    exact ZMod.natCast_self q
  rcases hM_prime.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff _ q).mp hM_mod_zero) with
    hq1 | hqM <;> omega

/-- For every base `k ≥ 2`, `mathcalT` is not `(ℤ, k)`-regular. -/
theorem not_isKRegular_mathcalT {k : ℕ} (hk : 2 ≤ k) : ¬ IsKRegular ℤ k mathcalT := by
  let _ : NeZero k := ⟨by omega⟩
  intro hreg
  have hmod : (fun n : ℕ ↦ mathcalT n % ((2 : ℕ) : ℤ)) = mathcalT := by
    ext n; rcases mathcalT_mem_zero_one n with h | h <;> simp [h]
  have hauto : IsAutomatic k mathcalT := by
    have h := hreg.isAutomatic_emod hk (by decide : 0 < 2); rwa [hmod] at h
  have hp_eq :
      (fun n : ℕ ↦ decide (mathcalT (2 * n) ≠ mathcalT n)) = fun n : ℕ ↦ decide n.Prime := by
    ext n; rw [mathcalT_two_mul]
    by_cases hp : n.Prime
    · rcases mathcalT_mem_zero_one n with h | h <;> simp [hp, h]
    · simp [hp]
  have hauto_prime : IsAutomatic k (fun n : ℕ ↦ decide n.Prime) := by
    have h := (hauto.comp_mul_left 2).map₂ hauto (fun x y ↦ decide (x ≠ y)); rwa [hp_eq] at h
  exact not_isAutomatic_decide_prime hk hauto_prime

/-- For every base `k ≥ 2`, `mathcalT` does not satisfy `IsPaperKRegular k`. -/
theorem not_isPaperKRegular_mathcalT {k : ℕ} (hk : 2 ≤ k) : ¬ IsPaperKRegular k mathcalT :=
  fun h ↦ not_isKRegular_mathcalT hk ((isPaperKRegular_iff_isKRegular k mathcalT).mp h)

/-! ### Dyadic reduction criterion for quasi-`4`-regularity -/

private lemma exists_dyadic_options {s : ℕ → ℤ} (heven : ∀ n : ℕ, s (2 * n) = s n)
    (hmod1 : ∀ n : ℕ, s (4 * n + 1) = s (2 * n) ∨ s (4 * n + 1) = 2 * s (2 * n + 1) + 1)
    (hmod3 : ∀ n : ℕ, 1 ≤ n → s (4 * n + 3) = s (2 * n) ∨ s (4 * n + 3) = s (2 * n + 1))
    (t r : ℕ) (hr : r < 2 ^ t) :
    ∃ L : List (ℤ × ℤ × ℤ), L ≠ [] ∧
      (∀ n ≥ 1, ∃ p ∈ L, s (2 ^ t * n + r) = p.1 + p.2.1 * s n + p.2.2 * s (2 * n + 1)) ∧
      (∀ n ≥ 1, ∃ p ∈ L,
        s (2 * (2 ^ t * n + r) + 1) = p.1 + p.2.1 * s n + p.2.2 * s (2 * n + 1)) := by
  induction t generalizing r with
  | zero =>
    rcases (by omega : r = 0) with rfl
    exact ⟨[(0, 1, 0), (0, 0, 1)], by simp,
      fun n _ ↦ ⟨(0, 1, 0), by simp, by simp⟩, fun n _ ↦ ⟨(0, 0, 1), by simp, by simp⟩⟩
  | succ t ih =>
    obtain ⟨L₀, hL₀_ne, ih_even, ih_odd⟩ := ih (r / 2) (by omega)
    refine ⟨L₀ ++ L₀.map fun p ↦ (2 * p.1 + 1, 2 * p.2.1, 2 * p.2.2),
      List.append_ne_nil_of_left_ne_nil hL₀_ne _, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
      · obtain ⟨p, hp, hpeq⟩ := ih_even n hn
        exact ⟨p, List.mem_append_left _ hp, by
          rw [show 2 ^ (t + 1) * n + r = 2 * (2 ^ t * n + r / 2) by
            rw [pow_succ', mul_assoc]; omega, heven, hpeq]⟩
      · obtain ⟨p, hp, hpeq⟩ := ih_odd n hn
        exact ⟨p, List.mem_append_left _ hp, by
          rw [show 2 ^ (t + 1) * n + r = 2 * (2 ^ t * n + r / 2) + 1 by
            rw [pow_succ', mul_assoc]; omega, hpeq]⟩
    · have hM : 1 ≤ 2 ^ t * n + r / 2 := by
        have := Nat.mul_pos (Nat.one_le_two_pow (n := t)) hn; omega
      rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
      · rw [show 2 * (2 ^ (t + 1) * n + r) + 1 = 4 * (2 ^ t * n + r / 2) + 1 by
          rw [pow_succ', mul_assoc]; omega]
        rcases hmod1 (2 ^ t * n + r / 2) with h1 | h1
        · obtain ⟨p, hp, hpeq⟩ := ih_even n hn
          exact ⟨p, List.mem_append_left _ hp, by rw [h1, heven, hpeq]⟩
        · obtain ⟨p, hp, hpeq⟩ := ih_odd n hn
          exact ⟨(2 * p.1 + 1, 2 * p.2.1, 2 * p.2.2),
            List.mem_append_right _ (List.mem_map_of_mem hp), by rw [h1, hpeq]; ring⟩
      · rw [show 2 * (2 ^ (t + 1) * n + r) + 1 = 4 * (2 ^ t * n + r / 2) + 3 by
          rw [pow_succ', mul_assoc]; omega]
        rcases hmod3 (2 ^ t * n + r / 2) hM with h3 | h3
        · obtain ⟨p, hp, hpeq⟩ := ih_even n hn
          exact ⟨p, List.mem_append_left _ hp, by rw [h3, heven, hpeq]⟩
        · obtain ⟨p, hp, hpeq⟩ := ih_odd n hn
          exact ⟨p, List.mem_append_left _ hp, by rw [h3, hpeq]⟩

/-- Any integer sequence `s : ℕ → ℤ` satisfying `s(2n) = s(n)`,
`s(4n + 1) ∈ {s(2n), 2s(2n + 1) + 1}` for all `n ≥ 0`, and `s(4n + 3) ∈ {s(2n), s(2n + 1)}` for
all `n ≥ 1` is quasi-`4`-regular. -/
theorem isQuasiKRegular_four_of_dyadic_relations {s : ℕ → ℤ}
    (heven : ∀ n : ℕ, s (2 * n) = s n)
    (hmod1 : ∀ n : ℕ, s (4 * n + 1) = s (2 * n) ∨ s (4 * n + 1) = 2 * s (2 * n + 1) + 1)
    (hmod3 : ∀ n : ℕ, 1 ≤ n → s (4 * n + 3) = s (2 * n) ∨ s (4 * n + 3) = s (2 * n + 1)) :
    IsQuasiKRegular 4 s := by
  classical
  have hpow4 (e : ℕ) : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  let optList (e r : ℕ) (hr : r < 4 ^ e) : List (ℤ × ℤ × ℤ) :=
    (exists_dyadic_options heven hmod1 hmod3 (2 * e) r (hpow4 e ▸ hr)).choose
  have hopt_spec (e r : ℕ) (hr : r < 4 ^ e) :=
    (exists_dyadic_options heven hmod1 hmod3 (2 * e) r (hpow4 e ▸ hr)).choose_spec
  refine ⟨1, 1, fun e _ r hr ↦ Finset.Icc 1 (optList e r hr).length,
    ⟨fun e _ r hr ↦ ⟨_, List.length_pos_iff_ne_nil.mpr (hopt_spec e r hr).1, rfl⟩, ?_⟩⟩
  intro e _ r hr
  let getOpt (j : ℕ) : ℤ × ℤ × ℤ :=
    if hj : j - 1 < (optList e r hr).length then (optList e r hr)[j - 1] else (0, 0, 0)
  refine ⟨fun _ ↦ 2, fun j ↦ (getOpt j).1,
    fun j i ↦ if i = 0 then (getOpt j).2.1 else (getOpt j).2.2,
    fun _ i ↦ if i = 0 then 0 else 1, fun _ i ↦ if i = 0 then 0 else 2,
    fun _ _ i hi ↦ by dsimp only at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp,
    fun n hn ↦ ?_⟩
  obtain ⟨p, hp_mem, hpeq⟩ := (hopt_spec e r hr).2.1 n hn
  obtain ⟨idx, hidx, hp_idx⟩ := List.mem_iff_getElem.mp hp_mem
  have hlen : idx < (optList e r hr).length := hidx
  refine ⟨idx + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hget : getOpt (idx + 1) = p := by
    simp only [getOpt, Nat.add_sub_cancel, hlen, ↓reduceDIte]; exact hp_idx
  have hs42 : s (4 * n + 2) = s (2 * n + 1) := by
    rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, heven]
  rw [hpow4 e, hpeq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hget, ↓reduceIte, pow_zero, one_mul, add_zero, Nat.one_ne_zero, pow_one, hs42]; ring

/-- The integer sequence `eSeq` determined by the four-state discharging DFAO
`fredholmRueppelDDFAO` is quasi-`4`-regular. -/
theorem isQuasiKRegular_four_eSeq : IsQuasiKRegular 4 eSeq :=
  isQuasiKRegular_four_of_dyadic_relations eSeq_two_mul eSeq_four_mul_add_one fun _ hn ↦
    eSeq_four_mul_add_three hn

/-! ### Bounded-range quasi-regularity and non-closure under multiplication and convolution -/

/-- Every integer sequence whose values lie in a nonempty finite set `B` is quasi-`k`-regular. -/
theorem isQuasiKRegular_of_range_subset_finset (k : ℕ) {s : ℕ → ℤ} {B : Finset ℤ}
    (hB : B.Nonempty) (hs : ∀ n : ℕ, s n ∈ B) : IsQuasiKRegular k s := by
  have hL_pos : 1 ≤ B.toList.length := Finset.length_toList B ▸ Finset.Nonempty.card_pos hB
  refine ⟨0, 0, fun _ _ _ _ ↦ Finset.Icc 1 B.toList.length,
    ⟨fun _ _ _ _ ↦ ⟨B.toList.length, hL_pos, rfl⟩, fun e _ r _ ↦ ?_⟩⟩
  refine ⟨fun _ ↦ 0, fun j ↦ if hj : j - 1 < B.toList.length then B.toList[j - 1] else 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ i hi ↦ by simp at hi, fun n _ ↦ ?_⟩
  obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr (hs (k ^ e * n + r)))
  exact ⟨idx + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
    simp only [Finset.sum_range_zero, add_zero, Nat.add_sub_cancel, hidx, ↓reduceDIte, hval]⟩

private lemma lt_pow_sq {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : t < k ^ (t ^ 2) :=
  lt_of_lt_of_le Nat.lt_two_pow_self (le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) t))
    (Nat.pow_le_pow_left hk _))

private lemma gap_bounds_pow_sq {k E t f b : ℕ} (hk : 2 ≤ k) (ht : E + 3 ≤ t)
    (hf : f ≤ E) (hb : b < k ^ f) (u : ℕ) :
    (u ≤ t - 1 → k ^ (u ^ 2) + u < k ^ f * k ^ (t ^ 2 - (E + 1)) + b) ∧
      (t ≤ u → k ^ f * k ^ (t ^ 2 - (E + 1)) + b + u < k ^ (u ^ 2)) := by
  have hpow_pos : 1 ≤ k ^ f := Nat.one_le_pow f k (by omega)
  have hstep {a : ℕ} : 2 * k ^ a ≤ k ^ (a + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hk
  constructor
  · intro hu
    have hexp_le : (t - 1) ^ 2 + 1 ≤ t ^ 2 - (E + 1) := by
      have h1 : (t - 1) ^ 2 + 1 + (E + 1) ≤ ((t - 1) + 1) ^ 2 := by
        have : E + 2 ≤ t - 1 := by omega
        nlinarith
      rw [show (t - 1) + 1 = t by omega] at h1; omega
    have hx_ge : 2 * k ^ ((t - 1) ^ 2) ≤ k ^ f * k ^ (t ^ 2 - (E + 1)) + b :=
      le_trans hstep (le_trans (Nat.pow_le_pow_right (by omega) hexp_le)
        (le_trans (Nat.le_mul_of_pos_left _ hpow_pos) (Nat.le_add_right _ b)))
    have hu_sq : k ^ (u ^ 2) ≤ k ^ ((t - 1) ^ 2) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hu 2)
    have hu_lt : u < k ^ ((t - 1) ^ 2) := lt_of_le_of_lt hu (lt_pow_sq hk (t - 1))
    omega
  · intro hu
    have hf_exp : f + (t ^ 2 - (E + 1)) ≤ t ^ 2 - 1 := by
      have : E + 1 ≤ t ^ 2 := by nlinarith
      omega
    have hx_part1 : k ^ f * k ^ (t ^ 2 - (E + 1)) ≤ k ^ (t ^ 2 - 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hf_exp
    have hb_lt : b < k ^ E := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hf)
    have hu_sq_bound : u + E + 4 ≤ u ^ 2 := by nlinarith
    have hkE_le : k ^ E ≤ k ^ (u ^ 2 - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hu_lt : u < k ^ (u ^ 2 - 2) := lt_of_lt_of_le Nat.lt_two_pow_self
      (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left hk _))
    have ht_le_u1 : k ^ (t ^ 2 - 1) ≤ k ^ (u ^ 2 - 1) := by
      have : t ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu 2
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hstep1 : 2 * k ^ (u ^ 2 - 2) ≤ k ^ (u ^ 2 - 1) := by
      rw [← show u ^ 2 - 2 + 1 = u ^ 2 - 1 by omega]; exact hstep
    have hstep2 : 2 * k ^ (u ^ 2 - 1) ≤ k ^ (u ^ 2) := by
      rw [← show u ^ 2 - 1 + 1 = u ^ 2 by omega]; exact hstep
    omega

private lemma not_isQuasiKRegular_of_sparse_growth {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hvanish : ∀ E t f b : ℕ, E + 3 ≤ t → f ≤ E → b < k ^ f →
      F (k ^ f * k ^ (t ^ 2 - (E + 1)) + b) = 0)
    (hgrow : ∀ t : ℕ, 3 ≤ t → (t : ℤ) ≤ F (k ^ (t ^ 2))) : ¬ IsQuasiKRegular k F := by
  rintro ⟨E, m, I, hI, hQ⟩
  have he : E + 1 > E := by omega
  have hr : 0 < k ^ (E + 1) := Nat.pos_of_ne_zero (by positivity)
  obtain ⟨N, _, hIN⟩ := hI (E + 1) he 0 hr
  obtain ⟨d, cConst, c, f, b, hfb, hcomb⟩ := hQ (E + 1) he 0 hr
  let Bsum : ℤ := ∑ j ∈ Finset.Icc 1 N, |cConst j|
  let t : ℕ := m + E + Bsum.toNat + 3
  have ht_def : t = m + E + Bsum.toNat + 3 := rfl
  have hexp_m : m ≤ t ^ 2 - (E + 1) := by
    have : m + (E + 1) ≤ t ^ 2 := by rw [ht_def]; nlinarith
    omega
  have hn_ge_m : m ≤ k ^ (t ^ 2 - (E + 1)) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (le_trans (Nat.pow_le_pow_right (by decide) hexp_m) (Nat.pow_le_pow_left hk _))
  obtain ⟨j, hjI, hjn⟩ := hcomb (k ^ (t ^ 2 - (E + 1))) hn_ge_m
  have hzero_rhs :
      ∑ i ∈ Finset.range (d j), c j i * F (k ^ f j i * k ^ (t ^ 2 - (E + 1)) + b j i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨hfi, hbi⟩ := hfb j hjI i (Finset.mem_range.mp hi)
      rw [hvanish E t (f j i) (b j i) (by omega) hfi hbi, mul_zero]
  have hexp_eq : k ^ (E + 1) * k ^ (t ^ 2 - (E + 1)) + 0 = k ^ (t ^ 2) := by
    rw [add_zero, ← pow_add]; congr 1; have : E + 1 ≤ t ^ 2 := by nlinarith
    omega
  rw [hexp_eq, hzero_rhs, add_zero] at hjn
  have hc_le : cConst j ≤ Bsum := le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun j' ↦ |cConst j'|) (fun _ _ ↦ abs_nonneg _) (hIN ▸ hjI))
  have hgrow_t : (t : ℤ) ≤ F (k ^ (t ^ 2)) := hgrow t (by omega)
  have ht_gt : Bsum < (t : ℤ) := by
    have : Bsum.toNat < t := by omega
    omega
  linarith

/-- Pointwise multiplication does not preserve quasi-`k`-regularity for any base `k ≥ 2`: there
exist quasi-`k`-regular sequences `s₁, s₂` whose pointwise product `s₁ * s₂` is not. -/
theorem exists_isQuasiKRegular_mul_not_isQuasiKRegular {k : ℕ} (hk : 2 ≤ k) :
    ∃ s₁ s₂ : ℕ → ℤ,
      IsQuasiKRegular k s₁ ∧ IsQuasiKRegular k s₂ ∧ ¬ IsQuasiKRegular k (s₁ * s₂) := by
  classical
  let s₁ : ℕ → ℤ := fun n ↦ (n : ℤ)
  let s₂ : ℕ → ℤ := fun n ↦ if ∃ u : ℕ, 1 ≤ u ∧ n = k ^ (u ^ 2) then 1 else 0
  refine ⟨s₁, s₂, isQuasiKRegular_of_isKRegular (isKRegular_natCast ℤ k),
    isQuasiKRegular_of_range_subset_finset k (B := {0, 1}) (by simp)
      (fun n ↦ by dsimp only [s₂]; split_ifs <;> simp),
    not_isQuasiKRegular_of_sparse_growth hk ?_ ?_⟩
  · intro E t f b htE hf hb
    have hs₂_zero : s₂ (k ^ f * k ^ (t ^ 2 - (E + 1)) + b) = 0 := by
      dsimp only [s₂]; refine ite_eq_right_iff.mpr fun ⟨u, _, hxeq⟩ ↦ ?_
      have hgap := gap_bounds_pow_sq hk htE hf hb u
      by_cases hu : u ≤ t - 1
      · have := hgap.1 hu; omega
      · have := hgap.2 (by omega); omega
    simp [Pi.mul_apply, hs₂_zero]
  · intro t ht
    have hs₂_one : s₂ (k ^ (t ^ 2)) = 1 :=
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨t, by omega, rfl⟩)
    simp only [Pi.mul_apply, s₁, hs₂_one, mul_one]; exact_mod_cast le_of_lt (lt_pow_sq hk t)

private def tentTerm (k t m : ℕ) : ℤ := max 0 ((t : ℤ) - |(m : ℤ) - Nat.cast (k ^ (t ^ 2))|)
private def tentSum (k m : ℕ) : ℤ := (Finset.Icc 1 (m + 1)).sup' (by simp) fun t ↦ tentTerm k t m
private lemma tentTerm_nonneg (k t m : ℕ) : 0 ≤ tentTerm k t m := le_max_left 0 _

private lemma tentSum_zero {k : ℕ} (hk : 2 ≤ k) : tentSum k 0 = 0 := by
  have hk1 : (1 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have h1 : tentTerm k 1 0 = 0 := by
    simp only [tentTerm, Nat.cast_one, Nat.cast_zero, one_pow, pow_one, zero_sub, abs_neg]
    rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  simp [tentSum, h1]

private lemma max_zero_step {u v : ℤ} (h1 : u - 1 ≤ v) (h2 : v ≤ u + 1) :
    max 0 u - 1 ≤ max 0 v ∧ max 0 v ≤ max 0 u + 1 := by omega

private lemma tentSum_step_abs {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    |tentSum k (m + 1) - tentSum k m| ≤ 1 := by
  have htop_zero : tentTerm k (m + 2) (m + 1) = 0 := by
    have hpow : 2 * (m + 2) < k ^ ((m + 2) ^ 2) := by
      have hsq : m + 2 + 1 ≤ (m + 2) ^ 2 := by nlinarith
      have hlt : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
      exact lt_of_lt_of_le (by rw [pow_succ']; omega : 2 * (m + 2) < 2 ^ (m + 2 + 1))
        (le_trans (Nat.pow_le_pow_right (by decide) hsq) (Nat.pow_le_pow_left hk _))
    have hcast : (2 * (m + 2) : ℤ) < Nat.cast (k ^ ((m + 2) ^ 2)) := by exact_mod_cast hpow
    dsimp only [tentTerm]; rw [← abs_neg, neg_sub, abs_of_nonneg (by push_cast; linarith)]
    exact max_eq_left (by push_cast; linarith)
  let S' : ℤ := (Finset.Icc 1 (m + 1)).sup' (by simp) fun t ↦ tentTerm k t (m + 1)
  have hsup_eq : tentSum k (m + 1) = S' := le_antisymm
    (Finset.sup'_le _ _ fun t ht ↦ by
      by_cases htm : t ≤ m + 1
      · exact Finset.le_sup' (f := fun u ↦ tentTerm k u (m + 1))
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, htm⟩)
      · rw [show t = m + 2 by have := (Finset.mem_Icc.mp ht).2; omega, htop_zero]
        exact le_trans (tentTerm_nonneg k 1 (m + 1))
          (Finset.le_sup' (f := fun u ↦ tentTerm k u (m + 1)) (by simp)))
    (Finset.sup'_le _ _ fun t ht ↦ Finset.le_sup' (f := fun u ↦ tentTerm k u (m + 1))
      (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, le_trans (Finset.mem_Icc.mp ht).2 (by omega)⟩))
  have hterm_step (t : ℕ) :
      tentTerm k t m - 1 ≤ tentTerm k t (m + 1) ∧ tentTerm k t (m + 1) ≤ tentTerm k t m + 1 := by
    let c : ℤ := Nat.cast (k ^ (t ^ 2))
    have habs : -1 ≤ |((m : ℤ) + 1) - c| - |(m : ℤ) - c| ∧
        |((m : ℤ) + 1) - c| - |(m : ℤ) - c| ≤ 1 := by
      rcases le_total ((m : ℤ) + 1) c with h1 | h1
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; omega
      · rcases le_total (m : ℤ) c with h2 | h2
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; omega
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; omega
    dsimp only [tentTerm]; rw [Nat.cast_add, Nat.cast_one]
    exact max_zero_step
      (by change (t : ℤ) - |(m : ℤ) - c| - 1 ≤ (t : ℤ) - |((m : ℤ) + 1) - c|; omega)
      (by change (t : ℤ) - |((m : ℤ) + 1) - c| ≤ (t : ℤ) - |(m : ℤ) - c| + 1; omega)
  have h1 : tentSum k m ≤ S' + 1 := Finset.sup'_le _ _ fun t ht ↦ by
    have := Finset.le_sup' (f := fun u ↦ tentTerm k u (m + 1)) ht; linarith [(hterm_step t).1]
  have h2 : S' ≤ tentSum k m + 1 := Finset.sup'_le _ _ fun t ht ↦ by
    have : tentTerm k t m ≤ tentSum k m := Finset.le_sup' (f := fun u ↦ tentTerm k u m) ht
    linarith [(hterm_step t).2]
  rw [hsup_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Cauchy convolution does not preserve quasi-`k`-regularity for any base `k ≥ 2`: there exist
quasi-`k`-regular sequences `s₁, s₂` whose Cauchy product `TauCeti.cauchyConv s₁ s₂` is not. -/
theorem exists_isQuasiKRegular_cauchyConv_not_isQuasiKRegular {k : ℕ} (hk : 2 ≤ k) :
    ∃ s₁ s₂ : ℕ → ℤ,
      IsQuasiKRegular k s₁ ∧ IsQuasiKRegular k s₂ ∧ ¬ IsQuasiKRegular k (cauchyConv s₁ s₂) := by
  let s₁ : ℕ → ℤ := fun _ ↦ 1
  let s₂ : ℕ → ℤ := fun n ↦ if n = 0 then 0 else tentSum k n - tentSum k (n - 1)
  have hs₂ : IsQuasiKRegular k s₂ := by
    refine isQuasiKRegular_of_range_subset_finset k (B := {-1, 0, 1}) (by simp) fun n ↦ ?_
    rcases n with _ | m
    · simp [s₂]
    · have habs := abs_le.mp (tentSum_step_abs hk m)
      rcases (by omega : tentSum k (m + 1) - tentSum k m = -1 ∨
          tentSum k (m + 1) - tentSum k m = 0 ∨ tentSum k (m + 1) - tentSum k m = 1) with
        h | h | h <;> simp [s₂, h]
  have hsum_s₂ (m : ℕ) : ∑ j ∈ Finset.range (m + 1), s₂ j = tentSum k m := by
    induction m with
    | zero => simp [s₂, tentSum_zero hk]
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp [s₂]
  have hcauchy_eq (m : ℕ) : cauchyConv s₁ s₂ m = tentSum k m := by
    rw [cauchyConv_def]; simp only [s₁, one_mul]
    rw [show (∑ i ∈ Finset.range (m + 1), s₂ (m - i)) = ∑ j ∈ Finset.range (m + 1), s₂ j by
      simpa using Finset.sum_range_reflect s₂ (m + 1), hsum_s₂]
  refine ⟨s₁, s₂,
    isQuasiKRegular_of_range_subset_finset k (B := {1}) (by simp) (fun _ ↦ by simp [s₁]),
    hs₂, not_isQuasiKRegular_of_sparse_growth hk ?_ ?_⟩
  · intro E t f b htE hf hb
    rw [hcauchy_eq]; apply le_antisymm
    · refine Finset.sup'_le _ _ fun u _ ↦ ?_
      have hgap := gap_bounds_pow_sq hk htE hf hb u
      dsimp only [tentTerm]
      by_cases hu : u ≤ t - 1
      · have hcast : Nat.cast (k ^ (u ^ 2)) + (u : ℤ) <
            Nat.cast (k ^ f * k ^ (t ^ 2 - (E + 1)) + b) := by exact_mod_cast hgap.1 hu
        rw [abs_of_nonneg (by linarith)]; exact le_of_eq (max_eq_left (by linarith))
      · have hcast : Nat.cast (k ^ f * k ^ (t ^ 2 - (E + 1)) + b) + (u : ℤ) <
            Nat.cast (k ^ (u ^ 2)) := by exact_mod_cast hgap.2 (by omega)
        rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
        exact le_of_eq (max_eq_left (by linarith))
    · exact le_trans (tentTerm_nonneg k 1 _)
        (Finset.le_sup' (f := fun u ↦ tentTerm k u _) (by simp))
  · intro t ht
    rw [hcauchy_eq]
    have ht_mem : t ∈ Finset.Icc 1 (k ^ (t ^ 2) + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by have := lt_pow_sq hk t; omega⟩
    have hpeak : tentTerm k t (k ^ (t ^ 2)) = (t : ℤ) := by
      dsimp only [tentTerm]; rw [sub_self, abs_zero, sub_zero]
      exact max_eq_right (Int.natCast_nonneg t)
    exact hpeak ▸ Finset.le_sup' (f := fun u ↦ tentTerm k u _) ht_mem

end Papers.arxiv_2506_14072
