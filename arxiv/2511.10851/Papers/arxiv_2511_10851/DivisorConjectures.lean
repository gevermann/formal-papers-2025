module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.arxiv_2511_10851.AlgebraicComputation
public import Mathlib.NumberTheory.Chebyshev

/-!
# The `n`-Divisor Property and Divisor-Covering Difference-Set Conjectures

This module formalizes Section 3 (Definition 3.1, Conjecture 3.2, Conjecture 3.3, and the
Chebyshev trade-off `1 - 2 * β ≤ α`) and Section 5 (Conjecture 5.1) of Chris Umans and Siki Wang,
`arXiv:2511.10851` (`distinct_degree_factor.tex` lines 121–150 and 440–443), proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib
open scoped BigOperators

/-! ### Tuple Encoding of Generalized Arithmetic Progressions -/

/-- Encodes a `Nat.GeneralizedAP` as `[(p.start, (p.step, p.bound))]` for structured programs. -/
@[expose] def encodeGAP (g : Nat.GeneralizedAP) : List (ℕ × (ℕ × ℕ)) :=
  g.components.map fun p ↦ (p.start, (p.step, p.bound))

/-- Definitional expansion of `encodeGAP`. -/
theorem encodeGAP_def (g : Nat.GeneralizedAP) :
    encodeGAP g = g.components.map (fun p ↦ (p.start, (p.step, p.bound))) := by rfl

@[simp]
theorem length_encodeGAP (g : Nat.GeneralizedAP) : (encodeGAP g).length = g.dim := by
  simp [encodeGAP, Nat.GeneralizedAP.dim_eq_length]

/-! ### Definition 3.1: Divisor-Covering Integer Sets -/

/-- Definition 3.1: a subset `A ⊆ ℤ` satisfies the `n`-divisor property if
all elements of `A` are strictly positive and every integer `i` with `1 ≤ i ≤ n` divides at least
one element of `A`. -/
def HasDivisorProperty (n : ℕ) (A : Set ℤ) : Prop :=
  (∀ a ∈ A, (0 : ℤ) < a) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ a ∈ A, (i : ℤ) ∣ a

/-- Definitional expansion of `HasDivisorProperty`. -/
theorem hasDivisorProperty_def (n : ℕ) (A : Set ℤ) :
    HasDivisorProperty n A =
      ((∀ a ∈ A, (0 : ℤ) < a) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ a ∈ A, (i : ℤ) ∣ a) := by rfl

/-- Characterization of `HasDivisorProperty`. -/
theorem hasDivisorProperty_iff {n : ℕ} {A : Set ℤ} :
    HasDivisorProperty n A ↔
      (∀ a ∈ A, (0 : ℤ) < a) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ a ∈ A, (i : ℤ) ∣ a := by rfl

/-- Every element of a set satisfying `HasDivisorProperty` is strictly positive. -/
theorem HasDivisorProperty.pos {n : ℕ} {A : Set ℤ} (h : HasDivisorProperty n A) {a : ℤ}
    (ha : a ∈ A) : (0 : ℤ) < a := h.1 a ha

/-- Every `i` with `1 ≤ i ≤ n` divides some member of a set satisfying `HasDivisorProperty n`. -/
theorem HasDivisorProperty.exists_dvd {n : ℕ} {A : Set ℤ} (h : HasDivisorProperty n A) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) : ∃ a ∈ A, (i : ℤ) ∣ a := h.2 i hi₁ hi₂

/-- Downward monotonicity of `HasDivisorProperty` in the threshold `n`. -/
theorem HasDivisorProperty.mono {m n : ℕ} {A : Set ℤ} (hmn : m ≤ n)
    (h : HasDivisorProperty n A) : HasDivisorProperty m A :=
  ⟨h.1, fun i hi₁ hi₂ ↦ h.2 i hi₁ (hi₂.trans hmn)⟩

/-- At `n = 0`, `HasDivisorProperty 0 A` reduces to strict positivity of all members of `A`. -/
theorem hasDivisorProperty_zero {A : Set ℤ} :
    HasDivisorProperty 0 A ↔ ∀ a ∈ A, (0 : ℤ) < a := by
  simp only [hasDivisorProperty_iff, and_iff_left_iff_imp]
  intro _ i hi₁ hi₂; omega

/-- Upward monotonicity of `HasDivisorProperty` along positive supersets. -/
theorem HasDivisorProperty.subset {n : ℕ} {A B : Set ℤ} (hAB : A ⊆ B)
    (hBpos : ∀ b ∈ B, (0 : ℤ) < b) (hA : HasDivisorProperty n A) : HasDivisorProperty n B :=
  ⟨hBpos, fun i hi₁ hi₂ ↦ let ⟨a, ha, hdvd⟩ := hA.2 i hi₁ hi₂; ⟨a, hAB ha, hdvd⟩⟩

/-- When `1 ≤ n`, any set satisfying `HasDivisorProperty n` is nonempty. -/
theorem HasDivisorProperty.nonempty {n : ℕ} {A : Set ℤ} (hn : 1 ≤ n)
    (hA : HasDivisorProperty n A) : A.Nonempty :=
  let ⟨a, ha, _⟩ := hA.exists_dvd (le_refl 1) hn; ⟨a, ha⟩

/-- Every element of a finite natural-number set whose cast image satisfies `HasDivisorProperty`
is strictly positive. -/
theorem pos_of_mem_of_hasDivisorProperty_image {n : ℕ} {A : Finset ℕ}
    (hA : HasDivisorProperty n ((A : Set ℕ).image (Nat.cast : ℕ → ℤ))) {a : ℕ} (ha : a ∈ A) :
    0 < a := by
  have hpos : (0 : ℤ) < (a : ℤ) := hA.pos ⟨a, ha, rfl⟩
  omega

/-- The product of a finite natural-number set satisfying `HasDivisorProperty` is positive. -/
theorem prod_pos_of_hasDivisorProperty {n : ℕ} {A : Finset ℕ}
    (hA : HasDivisorProperty n ((A : Set ℕ).image (Nat.cast : ℕ → ℤ))) : 0 < ∏ a ∈ A, a :=
  Finset.prod_pos fun _ ha ↦ pos_of_mem_of_hasDivisorProperty_image hA ha

/-- If `A : Finset ℕ` satisfies `HasDivisorProperty n` after casting to `ℤ`, then `Nat.lcmUpto n`
divides `∏ a ∈ A, a`. -/
theorem lcmUpto_dvd_prod_of_hasDivisorProperty {n : ℕ} {A : Finset ℕ}
    (hA : HasDivisorProperty n ((A : Set ℕ).image (Nat.cast : ℕ → ℤ))) :
    Nat.lcmUpto n ∣ ∏ a ∈ A, a := by
  refine Finset.lcm_dvd fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  obtain ⟨z, ⟨a, ha, rfl⟩, hdvd⟩ := hA.exists_dvd hi.1 hi.2
  exact (Int.ofNat_dvd.mp hdvd).trans (Finset.dvd_prod_of_mem _ ha)

/-- If `A : Finset ℕ` satisfies `HasDivisorProperty n` after casting to `ℤ`, then `primorial n`
divides `∏ a ∈ A, a`. -/
theorem primorial_dvd_prod_of_hasDivisorProperty {n : ℕ} {A : Finset ℕ}
    (hA : HasDivisorProperty n ((A : Set ℕ).image (Nat.cast : ℕ → ℤ))) :
    primorial n ∣ ∏ a ∈ A, a :=
  (Nat.primorial_dvd_lcmUpto n).trans (lcmUpto_dvd_prod_of_hasDivisorProperty hA)

/-- Chebyshev prime-sum upper bound for finite divisor-covering sets: if `A : Finset ℕ` covers all
divisors up to `n` and every `a ∈ A` satisfies `a ≤ B` with `1 ≤ B`, then
`Chebyshev.theta n ≤ |A| * log B`. -/
theorem theta_le_card_mul_log_of_hasDivisorProperty {n : ℕ} {A : Finset ℕ} {B : ℝ}
    (hA : HasDivisorProperty n ((A : Set ℕ).image (Nat.cast : ℕ → ℤ)))
    (hB : ∀ a ∈ A, (a : ℝ) ≤ B) (hB₁ : 1 ≤ B) :
    Chebyshev.theta (n : ℝ) ≤ (A.card : ℝ) * Real.log B := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hprod_pos : 0 < ∏ a ∈ A, a := prod_pos_of_hasDivisorProperty hA
  have hprim_le : (primorial n : ℝ) ≤ ((∏ a ∈ A, a : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hprod_pos (primorial_dvd_prod_of_hasDivisorProperty hA)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB₁
  have hprod_le : ((∏ a ∈ A, a : ℕ) : ℝ) ≤ B ^ (A.card : ℝ) := by
    rw [Real.rpow_natCast, Nat.cast_prod, ← Finset.prod_const]
    gcongr with a ha
    exact hB a ha
  calc
    Real.log (primorial n) ≤ Real.log ((∏ a ∈ A, a : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast primorial_pos n) hprim_le
    _ ≤ Real.log (B ^ (A.card : ℝ)) := Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
    _ = (A.card : ℝ) * Real.log B := Real.log_rpow hB_pos (A.card : ℝ)

/-- Negative benchmark: `{0}` fails `HasDivisorProperty n` for every `n` due to non-positivity. -/
theorem not_hasDivisorProperty_singleton_zero (n : ℕ) : ¬ HasDivisorProperty n {(0 : ℤ)} :=
  fun h ↦ lt_irrefl (0 : ℤ) (h.pos rfl)

/-- Negative benchmark: `{2, 3}` fails `HasDivisorProperty 4` because `4` divides neither `2`
nor `3`. -/
theorem not_hasDivisorProperty_four_pair_two_three :
    ¬ HasDivisorProperty 4 ({2, 3} : Set ℤ) := by
  intro h
  obtain ⟨a, ha, hdvd⟩ := h.exists_dvd (by decide : 1 ≤ 4) (le_refl 4)
  rcases ha with rfl | rfl <;> omega

/-- Positive benchmark: `{3, 4}` satisfies `HasDivisorProperty 4` since `1, 3 ∣ 3` and
`2, 4 ∣ 4`. -/
theorem hasDivisorProperty_four_pair_three_four : HasDivisorProperty 4 ({3, 4} : Set ℤ) := by
  refine ⟨fun a ha ↦ by rcases ha with rfl | rfl <;> omega, fun i hi₁ hi₂ ↦ ?_⟩
  interval_cases i <;>
    first | exact ⟨3, Or.inl rfl, by omega⟩ | exact ⟨4, Or.inr rfl, by omega⟩

/-! ### Conjectures 3.2, 3.3, 5.1, Hierarchy, and Chebyshev Barrier -/

/-- A pair `(S, T)` of nonempty generalized arithmetic progressions is an `(n, α, β, δ)`-strong
divisor pair if their dimensions are bounded by `n ^ δ`, all component steps and values are
positive and bounded by `exp (n ^ α)`, their formal product sizes are bounded by `n ^ β`, and
the difference set `S - T` satisfies `HasDivisorProperty n`. -/
def IsStrongDivisorPair (n : ℕ) (α β δ : ℝ) (S T : Nat.GeneralizedAP) : Prop :=
  S.components ≠ [] ∧ T.components ≠ [] ∧
  (S.dim : ℝ) ≤ (n : ℝ) ^ δ ∧
  (T.dim : ℝ) ≤ (n : ℝ) ^ δ ∧
  (∀ p ∈ S.components, 0 < p.step ∧
    (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (∀ p ∈ T.components, 0 < p.step ∧
    (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (∀ s ∈ S.toFinset, 0 < s ∧ (s : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (∀ t ∈ T.toFinset, 0 < t ∧ (t : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (S.prodSize : ℝ) ≤ (n : ℝ) ^ β ∧
  (T.prodSize : ℝ) ≤ (n : ℝ) ^ β ∧
  HasDivisorProperty n
    { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) }

/-- Characterization of `IsStrongDivisorPair`. -/
theorem isStrongDivisorPair_iff {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP} :
    IsStrongDivisorPair n α β δ S T ↔
      S.components ≠ [] ∧ T.components ≠ [] ∧
      (S.dim : ℝ) ≤ (n : ℝ) ^ δ ∧ (T.dim : ℝ) ≤ (n : ℝ) ^ δ ∧
      (∀ p ∈ S.components, 0 < p.step ∧
        (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
      (∀ p ∈ T.components, 0 < p.step ∧
        (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
      (∀ s ∈ S.toFinset, 0 < s ∧ (s : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
      (∀ t ∈ T.toFinset, 0 < t ∧ (t : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
      (S.prodSize : ℝ) ≤ (n : ℝ) ^ β ∧ (T.prodSize : ℝ) ≤ (n : ℝ) ^ β ∧
      HasDivisorProperty n
        { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) } := by rfl

/-- Monotonicity of `IsStrongDivisorPair` in `(α, β, δ)` whenever `1 ≤ n`. -/
theorem IsStrongDivisorPair.mono {n : ℕ} {α₁ α₂ β₁ β₂ δ₁ δ₂ : ℝ} {S T : Nat.GeneralizedAP}
    (hn : 1 ≤ n) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) (hδ : δ₁ ≤ δ₂)
    (h : IsStrongDivisorPair n α₁ β₁ δ₁ S T) : IsStrongDivisorPair n α₂ β₂ δ₂ S T := by
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp : Real.exp ((n : ℝ) ^ α₁) ≤ Real.exp ((n : ℝ) ^ α₂) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hn₁ hα)
  have hrβ : (n : ℝ) ^ β₁ ≤ (n : ℝ) ^ β₂ := Real.rpow_le_rpow_of_exponent_le hn₁ hβ
  have hrδ : (n : ℝ) ^ δ₁ ≤ (n : ℝ) ^ δ₂ := Real.rpow_le_rpow_of_exponent_le hn₁ hδ
  obtain ⟨hS, hT, hdS, hdT, hcS, hcT, hvS, hvT, hpS, hpT, hdiv⟩ := h
  exact ⟨hS, hT, hdS.trans hrδ, hdT.trans hrδ,
    fun p hp ↦ ⟨(hcS p hp).1, (hcS p hp).2.1.trans hexp, (hcS p hp).2.2.trans hexp⟩,
    fun p hp ↦ ⟨(hcT p hp).1, (hcT p hp).2.1.trans hexp, (hcT p hp).2.2.trans hexp⟩,
    fun s hs ↦ ⟨(hvS s hs).1, (hvS s hs).2.trans hexp⟩,
    fun t ht ↦ ⟨(hvT t ht).1, (hvT t ht).2.trans hexp⟩,
    hpS.trans hrβ, hpT.trans hrβ, hdiv⟩

/-- Conjecture 3.2 (`distinct_degree_factor.tex` lines 129–135, `arXiv:2511.10851`): the
`(α, β)`-Divisor Conjecture of Chris Umans and Siki Wang. For infinitely many `n ∈ ℕ`, there exist
finite sets `S, T ⊆ ℕ ∩ (0, exp(n ^ α)]` of cardinalities at most `n ^ β` whose difference set
`S - T` satisfies `HasDivisorProperty n`. -/
def DivisorConjecture (α β : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ S T : Finset ℕ,
    (∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
    (∀ t ∈ T, 0 < t ∧ (t : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
    (S.card : ℝ) ≤ (n : ℝ) ^ β ∧
    (T.card : ℝ) ≤ (n : ℝ) ^ β ∧
    HasDivisorProperty n { a : ℤ | ∃ s ∈ S, ∃ t ∈ T, a = (s : ℤ) - (t : ℤ) }

/-- Characterization of `DivisorConjecture`. -/
theorem divisorConjecture_iff {α β : ℝ} :
    DivisorConjecture α β ↔
      ∀ N : ℕ, ∃ n ≥ N, ∃ S T : Finset ℕ,
        (∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
        (∀ t ∈ T, 0 < t ∧ (t : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
        (S.card : ℝ) ≤ (n : ℝ) ^ β ∧ (T.card : ℝ) ≤ (n : ℝ) ^ β ∧
        HasDivisorProperty n { a : ℤ | ∃ s ∈ S, ∃ t ∈ T, a = (s : ℤ) - (t : ℤ) } := by rfl

/-- Conjecture 3.3 (`\label{gap}`, `distinct_degree_factor.tex` lines 141–150, `arXiv:2511.10851`):
the Strong `(α, β)`-Divisor Conjecture of Chris Umans and Siki Wang. There exists a nonnegative
function `o : ℕ → ℝ` tending to `0` such that for infinitely many `n ∈ ℕ`, there exist generalized
arithmetic progressions `S, T` forming an `(n, α, β, o(n))`-strong divisor pair. -/
def StrongDivisorConjecture (α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : Nat.GeneralizedAP, IsStrongDivisorPair n α β (o n) S T

/-- Characterization of `StrongDivisorConjecture`. -/
theorem strongDivisorConjecture_iff {α β : ℝ} :
    StrongDivisorConjecture α β ↔
      ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ N : ℕ, ∃ n ≥ N, ∃ S T : Nat.GeneralizedAP, IsStrongDivisorPair n α β (o n) S T := by rfl

/-- Conjecture 5.1 (`\label{conj:strong-prefactored}`, `distinct_degree_factor.tex` lines 440–443,
`arXiv:2511.10851`): the Strong Prefactored `(α, β)`-Divisor Conjecture of Chris Umans and Siki
Wang, strengthening `StrongDivisorConjecture α β` with a deterministic pure-integer structured
program `P` outputting the sorted prime factorization of every positive difference `s - t` in bit
cost `O(n ^ α * (log (n + 2)) ^ c)`. -/
def StrongPrefactoredDivisorConjecture (α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∃ (P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat)) (C c : ℕ),
      ∀ N : ℕ, ∃ n ≥ N, ∃ S T : Nat.GeneralizedAP,
        IsStrongDivisorPair n α β (o n) S T ∧
        ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
          let m : ℕ := ((s : ℤ) - (t : ℤ)).toNat
          P.evalInt (n, m) = m.primeFactorsList ∧
          (P.bitCostInt (n, m) : ℝ) ≤
            (C : ℝ) * (n : ℝ) ^ α * (Real.log ((n : ℝ) + 2)) ^ c

/-- Characterization of `StrongPrefactoredDivisorConjecture`. -/
theorem strongPrefactoredDivisorConjecture_iff {α β : ℝ} :
    StrongPrefactoredDivisorConjecture α β ↔
      ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∃ (P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat)) (C c : ℕ),
          ∀ N : ℕ, ∃ n ≥ N, ∃ S T : Nat.GeneralizedAP,
            IsStrongDivisorPair n α β (o n) S T ∧
            ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
              let m : ℕ := ((s : ℤ) - (t : ℤ)).toNat
              P.evalInt (n, m) = m.primeFactorsList ∧
              (P.bitCostInt (n, m) : ℝ) ≤
                (C : ℝ) * (n : ℝ) ^ α * (Real.log ((n : ℝ) + 2)) ^ c := by rfl

/-- `StrongPrefactoredDivisorConjecture α β` implies `StrongDivisorConjecture α β` by forgetting
the prefactoring program witness. -/
theorem StrongPrefactoredDivisorConjecture.strongDivisorConjecture {α β : ℝ}
    (h : StrongPrefactoredDivisorConjecture α β) : StrongDivisorConjecture α β :=
  let ⟨o, ho₀, hot, _, _, _, hN⟩ := h
  ⟨o, ho₀, hot, fun N ↦ let ⟨n, hn, S, T, hST, _⟩ := hN N; ⟨n, hn, S, T, hST⟩⟩

/-- `StrongDivisorConjecture α β` implies `DivisorConjecture α β` by evaluating each generalized
arithmetic progression to its underlying finite set. -/
theorem StrongDivisorConjecture.divisorConjecture {α β : ℝ}
    (h : StrongDivisorConjecture α β) : DivisorConjecture α β := by
  obtain ⟨_, _, _, hN⟩ := h
  intro N
  obtain ⟨n, hn, S, T, _, _, _, _, _, _, hvS, hvT, hpS, hpT, hdiv⟩ := hN N
  exact ⟨n, hn, S.toFinset, T.toFinset, hvS, hvT,
    (Nat.cast_le.mpr S.card_toFinset_le_prodSize).trans hpS,
    (Nat.cast_le.mpr T.card_toFinset_le_prodSize).trans hpT, hdiv⟩

/-- Monotonicity of `StrongDivisorConjecture` in both exponent parameters `(α, β)`. -/
theorem StrongDivisorConjecture.mono {α₁ α₂ β₁ β₂ : ℝ} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂)
    (h : StrongDivisorConjecture α₁ β₁) : StrongDivisorConjecture α₂ β₂ := by
  obtain ⟨o, ho₀, hot, hN⟩ := h
  refine ⟨o, ho₀, hot, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hST⟩ := hN (max N 1)
  exact ⟨n, (le_max_left N 1).trans hn, S, T,
    hST.mono ((le_max_right N 1).trans hn) hα hβ (le_refl _)⟩

/-- Monotonicity of `DivisorConjecture` in both exponent parameters `(α, β)`. -/
theorem DivisorConjecture.mono {α₁ α₂ β₁ β₂ : ℝ} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂)
    (h : DivisorConjecture α₁ β₁) : DivisorConjecture α₂ β₂ := by
  intro N
  obtain ⟨n, hn, S, T, hvS, hvT, hcS, hcT, hdiv⟩ := h (max N 1)
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr ((le_max_right N 1).trans hn)
  have hexp : Real.exp ((n : ℝ) ^ α₁) ≤ Real.exp ((n : ℝ) ^ α₂) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hn₁ hα)
  have hrβ : (n : ℝ) ^ β₁ ≤ (n : ℝ) ^ β₂ := Real.rpow_le_rpow_of_exponent_le hn₁ hβ
  exact ⟨n, (le_max_left N 1).trans hn, S, T,
    fun s hs ↦ ⟨(hvS s hs).1, (hvS s hs).2.trans hexp⟩,
    fun t ht ↦ ⟨(hvT t ht).1, (hvT t ht).2.trans hexp⟩,
    hcS.trans hrβ, hcT.trans hrβ, hdiv⟩

private theorem div_four_le_theta_of_large {n : ℕ} (hn : 64 ^ 4 ≤ n) :
    (n : ℝ) / 4 ≤ Chebyshev.theta (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (64 : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hu_pos : 0 < u := by positivity
  have hu_sq : u ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (n : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hu_sq]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hu_ge : 64 ≤ u := by
    have h1 : (64 : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64)]
    exact Real.sqrt_le_sqrt h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  have hlog2_upper : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)]
  have hlog_n : Real.log (n : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hsqrt_term : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 8 := by
    have hu3 : 8 * u ^ 3 ≤ u ^ 4 / 8 := by
      have hnn : 0 ≤ u ^ 3 * (u - 64) / 8 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      linarith
    calc
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) = 2 * u ^ 2 * Real.log (n : ℝ) := by rw [hu_sq]
      _ ≤ 2 * u ^ 2 * (4 * u) := mul_le_mul_of_nonneg_left hlog_n (by positivity)
      _ = 8 * u ^ 3 := by ring
      _ ≤ u ^ 4 / 8 := hu3
      _ = (n : ℝ) / 8 := by rw [hu4]
  have hlog_succ : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) / 8 := by
    have hle : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) hn_pos.ne'] at hle
    have hu3_ge : (64 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu_ge 3
    have hprod : (64 : ℝ) ^ 3 * u ≤ u ^ 3 * u := mul_le_mul_of_nonneg_right hu3_ge hu_pos.le
    linarith
  have hn_log2 : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog2 hn_pos.le
    linarith
  linarith [Chebyshev.theta_ge n]

/-- Unconditional Chebyshev exponent trade-off (`distinct_degree_factor.tex` line 137): if
`DivisorConjecture α β` holds, then `1 - 2 * β ≤ α`. -/
theorem DivisorConjecture.one_sub_two_mul_le {α β : ℝ} (h : DivisorConjecture α β) :
    1 - 2 * β ≤ α := by
  by_contra! hlt
  set δ : ℝ := 1 - (α + 2 * β)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let N : ℕ := max (64 ^ 4) (⌈(5 : ℝ) ^ (1 / δ)⌉₊ + 1)
  obtain ⟨n, hn, S, T, hvS, _, hcS, hcT, hdiv⟩ := h N
  have hn64 : 64 ^ 4 ≤ n := (le_max_left _ _).trans hn
  have hnM : ⌈(5 : ℝ) ^ (1 / δ)⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let A : Finset ℕ := ((S ×ˢ T).filter fun p ↦ p.2 < p.1).image fun p ↦ p.1 - p.2
  have hA_eq : ((A : Set ℕ).image (Nat.cast : ℕ → ℤ)) =
      { a : ℤ | ∃ s ∈ S, ∃ t ∈ T, a = (s : ℤ) - (t : ℤ) } := by
    ext z
    simp only [A, Finset.coe_image, Finset.coe_filter, Set.image_image, Set.mem_image,
      Set.mem_ofPred_eq, Prod.exists, Finset.mem_product]
    refine ⟨fun ⟨s, t, ⟨⟨hs, ht⟩, _⟩, h⟩ ↦ ⟨s, hs, t, ht, by omega⟩, ?_⟩
    rintro ⟨s, hs, t, ht, rfl⟩
    have hpos : (0 : ℤ) < (s : ℤ) - (t : ℤ) := hdiv.pos ⟨s, hs, t, ht, rfl⟩
    exact ⟨s, t, ⟨⟨hs, ht⟩, by omega⟩, by omega⟩
  have hA_div : HasDivisorProperty n ((A : Set ℕ).image (Nat.cast : ℕ → ℤ)) := hA_eq ▸ hdiv
  have hA_card : (A.card : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    have hc1 : A.card ≤ S.card * T.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_product S T))
    calc
      (A.card : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by exact_mod_cast hc1
      _ ≤ (n : ℝ) ^ β * (n : ℝ) ^ β :=
        mul_le_mul hcS hcT (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (2 * β) := by rw [← Real.rpow_add hn_pos, ← two_mul]
  let B : ℝ := Real.exp ((n : ℝ) ^ α)
  have hA_bound : ∀ a ∈ A, (a : ℝ) ≤ B := by
    intro a ha
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists] at ha
    obtain ⟨s, t, ⟨⟨hs, _⟩, _⟩, rfl⟩ := ha
    exact (Nat.cast_le.mpr (Nat.sub_le s t)).trans (hvS s hs).2
  have htheta_le : Chebyshev.theta (n : ℝ) ≤ (n : ℝ) ^ (α + 2 * β) := by
    calc
      Chebyshev.theta (n : ℝ) ≤ (A.card : ℝ) * Real.log B :=
        theta_le_card_mul_log_of_hasDivisorProperty hA_div hA_bound
          (Real.one_le_exp (Real.rpow_nonneg hn_pos.le α))
      _ = (A.card : ℝ) * (n : ℝ) ^ α := by simp [B]
      _ ≤ (n : ℝ) ^ (2 * β) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hA_card (Real.rpow_nonneg hn_pos.le α)
      _ = (n : ℝ) ^ (α + 2 * β) := by rw [← Real.rpow_add hn_pos, add_comm]
  have htheta_ge : (n : ℝ) / 4 ≤ (n : ℝ) ^ (α + 2 * β) :=
    (div_four_le_theta_of_large hn64).trans htheta_le
  have hn_δ_le : (n : ℝ) ^ δ ≤ 4 := by
    have hsplit : (n : ℝ) = (n : ℝ) ^ δ * (n : ℝ) ^ (α + 2 * β) := by
      rw [← Real.rpow_add hn_pos, show δ + (α + 2 * β) = 1 by dsimp [δ]; ring, Real.rpow_one]
    have hpos_rpow : 0 < (n : ℝ) ^ (α + 2 * β) := Real.rpow_pos_of_pos hn_pos _
    nlinarith
  have h5_lt : (5 : ℝ) < (n : ℝ) ^ δ := by
    have hlt_n : (5 : ℝ) ^ (1 / δ) < (n : ℝ) := by
      have hceil : (5 : ℝ) ^ (1 / δ) ≤ (⌈(5 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : (⌈(5 : ℝ) ^ (1 / δ)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnM
      linarith
    calc
      (5 : ℝ) = ((5 : ℝ) ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ < (n : ℝ) ^ δ := Real.rpow_lt_rpow (by positivity) hlt_n hδ
  linarith

end Papers.arxiv_2511_10851
