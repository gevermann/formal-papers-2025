module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Polynomial Continued
   Fractions for Algebraic Numbers", arXiv:2502.19575, https://arxiv.org/abs/2502.19575.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Continued Fractions of Polynomial Type and $\mathrm{GL}_2(\mathbb{Q})$ Action

Formalizes Section 1 (Definition 1.1) and the initial lemmas of Section 2 (Definition 2.1,
Lemma 2.2, and Lemma 2.3) of Henri Cohen's *Polynomial Continued Fractions for Algebraic
Numbers* (`arXiv:2502.19575`).

## Main declarations

- `ofCohenSeq`: constructs a `GenContFract ℚ` from sequences `a b : ℕ → ℚ` representing
  `a 0 + b 0 / (a 1 + b 1 / (a 2 + ...))`.
- `IsGeneralizedCF`: predicate that a `GenContFract ℚ` is non-terminating with all partial
  numerators nonzero and at most finitely many zero partial denominators.
- `IsPolynomialType`: predicate that a generalized continued fraction has partial denominators
  `a n` and partial numerators `b n` agreeing with polynomials over `ℚ` for all sufficiently
  large `n`.
- `IsOfContinuedFractionType`, `continuedFractionTypeSet`: the set
  $\mathcal{C} \subset \mathbb{R}$ of real numbers that are limits of convergent continued
  fractions of polynomial type with eventually nonzero convergent denominators.
- `ratCast_isOfContinuedFractionType`: every rational number belongs to $\mathcal{C}$.
- `shiftHeadCF`, `scaleFirstCF`, `prependCF`: elementary continued-fraction transformations
  preserving `IsPolynomialType` and realizing affine and fractional-linear shifts on convergents.
- `eventually_dens_ne_zero_of_tendsto_ne_zero`: convergent denominators are eventually nonzero
  when convergents tend to a nonzero real limit.
- `mobius_den_ne_zero_of_not_rat`: non-vanishing of the denominator $(cu + d)$ for
  $M \in \mathrm{GL}_2(\mathbb{Q})$ at irrational $u \in \mathbb{R}$.
- `mobius_mem_continuedFractionType`: invariance of $\mathcal{C}$ under fractional linear
  transformations in $\mathrm{GL}_2(\mathbb{Q})$ (Lemma 2.2 / `\label{lem01}`).
- `exists_mobius_eq_of_cubicField`: any irrational element of a cubic number field $\mathbb{Q}(u)$
  is the $\mathrm{GL}_2(\mathbb{Q})$-image of $u$ (Lemma 2.3 / `\label{lem02}`).
- `cubicField_exists_mobius_eq`: abstract cubic field version of Lemma 2.3 for any cubic
  extension $K / \mathbb{Q}$.

## Source correspondence

From `main.tex` (`arXiv:2502.19575`):
- Definition 1.1 (lines 67–75): `ofCohenSeq`, `IsGeneralizedCF`, `IsPolynomialType`.
- Definition 2.1 (lines 110–114): `IsOfContinuedFractionType`, `continuedFractionTypeSet`.
- Lemma 2.2 (`\label{lem01}`, lines 116–126): `mobius_mem_continuedFractionType`.
- Lemma 2.3 (`\label{lem02}`, lines 128–134): `exists_mobius_eq_of_cubicField`,
  `cubicField_exists_mobius_eq`.
-/

public section

namespace Papers.arxiv_2502_19575

open Filter Topology
open scoped Matrix

/-! ### Generalized continued fractions of polynomial type -/

/-- Constructs a `GenContFract ℚ` from sequences `a b : ℕ → ℚ`, corresponding to
`a 0 + b 0 / (a 1 + b 1 / (a 2 + ...))`. -/
def ofCohenSeq (a b : ℕ → ℚ) : GenContFract ℚ where
  h := a 0
  s := ⟨fun n ↦ some ⟨b n, a (n + 1)⟩, by intro n h; cases h⟩

/-- Unfolding formula for `ofCohenSeq`. -/
theorem ofCohenSeq_def (a b : ℕ → ℚ) :
    ofCohenSeq a b =
      ⟨a 0, ⟨fun n ↦ some ⟨b n, a (n + 1)⟩, by intro n h; cases h⟩⟩ := by rfl

/-- The leading partial denominator of `ofCohenSeq a b`. -/
@[simp, grind =]
theorem ofCohenSeq_h (a b : ℕ → ℚ) : (ofCohenSeq a b).h = a 0 := by rfl

/-- The `n`-th tail pair of `ofCohenSeq a b`. -/
@[simp, grind =]
theorem ofCohenSeq_s_get? (a b : ℕ → ℚ) (n : ℕ) :
    (ofCohenSeq a b).s.get? n = some ⟨b n, a (n + 1)⟩ := by rfl

/-- `ofCohenSeq a b` never terminates. -/
@[simp]
theorem not_ofCohenSeq_terminatedAt (a b : ℕ → ℚ) (n : ℕ) :
    ¬(ofCohenSeq a b).TerminatedAt n := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- A `GenContFract ℚ` is a *generalized continued fraction* if it is non-terminating, every
partial numerator `b n` is nonzero, and at most finitely many partial denominators `a n` vanish.
-/
def IsGeneralizedCF (g : GenContFract ℚ) : Prop :=
  (∀ n : ℕ, ∃ aₙ bₙ : ℚ, g.s.get? n = some ⟨bₙ, aₙ⟩ ∧ bₙ ≠ 0) ∧
    ∀ᶠ n in atTop, ∀ aₙ bₙ : ℚ, g.s.get? n = some ⟨bₙ, aₙ⟩ → aₙ ≠ 0

/-- Characterization of `IsGeneralizedCF`. -/
theorem isGeneralizedCF_iff (g : GenContFract ℚ) :
    IsGeneralizedCF g ↔
      (∀ n : ℕ, ∃ aₙ bₙ : ℚ, g.s.get? n = some ⟨bₙ, aₙ⟩ ∧ bₙ ≠ 0) ∧
        ∀ᶠ n in atTop, ∀ aₙ bₙ : ℚ, g.s.get? n = some ⟨bₙ, aₙ⟩ → aₙ ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsGeneralizedCF` for `ofCohenSeq a b`. -/
theorem isGeneralizedCF_ofCohenSeq_iff (a b : ℕ → ℚ) :
    IsGeneralizedCF (ofCohenSeq a b) ↔ (∀ n : ℕ, b n ≠ 0) ∧ ∀ᶠ n in atTop, a (n + 1) ≠ 0 := by
  simp [isGeneralizedCF_iff]

/-- A `GenContFract ℚ` is of *polynomial type* if it is a generalized continued fraction whose
partial denominators `a(n+1)` and partial numerators `b(n)` agree with rational polynomials for
all sufficiently large `n`. -/
def IsPolynomialType (g : GenContFract ℚ) : Prop :=
  IsGeneralizedCF g ∧
    ∃ (A B : Polynomial ℚ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      g.s.get? n = some ⟨B.eval (n : ℚ), A.eval ((n + 1 : ℕ) : ℚ)⟩

/-- Characterization of `IsPolynomialType`. -/
theorem isPolynomialType_iff (g : GenContFract ℚ) :
    IsPolynomialType g ↔
      IsGeneralizedCF g ∧
        ∃ (A B : Polynomial ℚ) (N : ℕ), ∀ n : ℕ, N ≤ n →
          g.s.get? n = some ⟨B.eval (n : ℚ), A.eval ((n + 1 : ℕ) : ℚ)⟩ :=
  Iff.rfl

/-- Sufficient condition for `ofCohenSeq a b` to be of polynomial type. -/
theorem isPolynomialType_ofCohenSeq {a b : ℕ → ℚ} (hb : ∀ n : ℕ, b n ≠ 0)
    (ha : ∀ᶠ n in atTop, a (n + 1) ≠ 0) {A B : Polynomial ℚ} {N : ℕ}
    (hpoly : ∀ n : ℕ, N ≤ n → a (n + 1) = A.eval ((n + 1 : ℕ) : ℚ) ∧ b n = B.eval (n : ℚ)) :
    IsPolynomialType (ofCohenSeq a b) := by
  refine ⟨(isGeneralizedCF_ofCohenSeq_iff a b).mpr ⟨hb, ha⟩, A, B, N, fun n hn ↦ ?_⟩
  obtain ⟨ha_eq, hb_eq⟩ := hpoly n hn
  simp [ha_eq, hb_eq]

/-- A real number `u` is of *continued fraction type* (`u ∈ 𝒞`) if it is the limit of the
convergents of a continued fraction of polynomial type with eventually nonzero convergent
denominators. -/
def IsOfContinuedFractionType (u : ℝ) : Prop :=
  ∃ g : GenContFract ℚ, IsPolynomialType g ∧
    (∀ᶠ n in atTop, g.dens n ≠ 0) ∧
    Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 u)

/-- Characterization of `IsOfContinuedFractionType`. -/
theorem isOfContinuedFractionType_iff (u : ℝ) :
    IsOfContinuedFractionType u ↔
      ∃ g : GenContFract ℚ, IsPolynomialType g ∧
        (∀ᶠ n in atTop, g.dens n ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 u) :=
  Iff.rfl

/-- The set `𝒞 ⊂ ℝ` of real numbers of continued fraction type. -/
def continuedFractionTypeSet : Set ℝ :=
  { u : ℝ | IsOfContinuedFractionType u }

/-- Unfolding formula for `continuedFractionTypeSet`. -/
theorem continuedFractionTypeSet_def :
    continuedFractionTypeSet = { u : ℝ | IsOfContinuedFractionType u } := by rfl

/-- Membership characterization for `continuedFractionTypeSet`. -/
@[simp, grind =]
theorem mem_continuedFractionTypeSet_iff {u : ℝ} :
    u ∈ continuedFractionTypeSet ↔ IsOfContinuedFractionType u :=
  Iff.rfl

/-! ### Elementary operations and rational membership in `𝒞` -/

private lemma ofCohenSeq_const_nums_dens (h b₀ : ℚ) :
    ∀ n : ℕ,
      (ofCohenSeq (fun k ↦ if k = 0 then h else 1) (fun k ↦ if k = 0 then b₀ else 2)).nums n =
        h * ((2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1)) / 3 +
          b₀ * ((2 : ℚ) ^ n - (-1 : ℚ) ^ n) / 3 ∧
      (ofCohenSeq (fun k ↦ if k = 0 then h else 1) (fun k ↦ if k = 0 then b₀ else 2)).dens n =
        ((2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1)) / 3 := by
  let g := ofCohenSeq (fun k ↦ if k = 0 then h else 1) (fun k ↦ if k = 0 then b₀ else 2)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · constructor
      · simp; ring
      · simp; ring
    · have hs0 : g.s.get? 0 = some ⟨b₀, 1⟩ := by simp [g]
      constructor
      · change g.nums 1 = _
        rw [GenContFract.first_num_eq hs0]; simp [g]; ring
      · change g.dens 1 = _
        rw [GenContFract.first_den_eq hs0]; ring
    · have hs : g.s.get? (k + 1) = some ⟨2, 1⟩ := by simp [g]
      have hA := GenContFract.nums_recurrence hs rfl rfl
      have hB := GenContFract.dens_recurrence hs rfl rfl
      obtain ⟨ihA0, ihB0⟩ := ih k (by omega)
      obtain ⟨ihA1, ihB1⟩ := ih (k + 1) (by omega)
      constructor
      · rw [hA, ihA1, ihA0]
        simp only [pow_succ]
        ring
      · rw [hB, ihB1, ihB0]
        simp only [pow_succ]
        ring

private lemma ofCohenSeq_const_dens_ne_zero (h b₀ : ℚ) (n : ℕ) :
    (ofCohenSeq (fun k ↦ if k = 0 then h else 1) (fun k ↦ if k = 0 then b₀ else 2)).dens n ≠
      0 := by
  rw [(ofCohenSeq_const_nums_dens h b₀ n).2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - (-1 : ℝ) ^ (n + 1) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm1 : (-1 : ℝ) ^ (n + 1) ≤ 1 := by
      calc (-1 : ℝ) ^ (n + 1) ≤ |(-1 : ℝ) ^ (n + 1)| := le_abs_self _
        _ = 1 := by simp
    linarith
  intro h0
  have h0R : (((2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1)) / 3 : ℝ) = 0 := by
    exact_mod_cast h0
  linarith

private lemma tendsto_const_cf (h b₀ : ℚ) :
    Tendsto
      (fun n : ℕ ↦
        ((ofCohenSeq (fun k ↦ if k = 0 then h else 1)
          (fun k ↦ if k = 0 then b₀ else 2)).convs n : ℝ))
      atTop (𝓝 ((h : ℝ) + (b₀ : ℝ) / 2)) := by
  let g := ofCohenSeq (fun k ↦ if k = 0 then h else 1) (fun k ↦ if k = 0 then b₀ else 2)
  change Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 ((h : ℝ) + (b₀ : ℝ) / 2))
  have hconv : ∀ n : ℕ, (g.convs n : ℝ) =
      (h : ℝ) + (b₀ : ℝ) * ((1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ (n + 1)) /
        (1 - (-1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨hA, hB⟩ := ofCohenSeq_const_nums_dens h b₀ n
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - (-1 : ℝ) ^ (n + 1) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hm1 : (-1 : ℝ) ^ (n + 1) ≤ 1 := by
        calc (-1 : ℝ) ^ (n + 1) ≤ |(-1 : ℝ) ^ (n + 1)| := le_abs_self _
          _ = 1 := by simp
      linarith
    have hBne : ((2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1)) / 3 ≠ 0 := by
      simpa [hB] using ofCohenSeq_const_dens_ne_zero h b₀ n
    have hBne' : (2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1) ≠ 0 := by
      intro h0
      apply hBne
      rw [h0, zero_div]
    have hq : g.convs n =
        h + b₀ * ((2 : ℚ) ^ n - (-1 : ℚ) ^ n) / ((2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1)) := by
      rw [GenContFract.conv_eq_num_div_den, hA, hB]
      field_simp [hBne, hBne']
    rw [hq]
    push_cast
    have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hneg : (2 : ℝ) * (-1 / 2 : ℝ) = -1 := by norm_num
    have h1 : (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ (n + 1)) =
        (2 : ℝ) ^ n - (-1 : ℝ) ^ n := by
      rw [mul_add, ← mul_pow, hneg, pow_succ', pow_succ (-1 : ℝ) n]
      ring
    have h2 : (2 : ℝ) ^ (n + 1) * (1 - (-1 / 2 : ℝ) ^ (n + 1)) =
        (2 : ℝ) ^ (n + 1) - (-1 : ℝ) ^ (n + 1) := by
      rw [mul_sub, mul_one, ← mul_pow, hneg]
    have hden_real : (1 : ℝ) - (-1 / 2 : ℝ) ^ (n + 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      linarith
    rw [← h1, ← h2]
    field_simp
  simp_rw [hconv]
  have ht : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun n : ℕ ↦ (b₀ : ℝ) * ((1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ (n + 1)))
      atTop (𝓝 ((b₀ : ℝ) * (1 / 2 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add ht)
  have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (-1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ht
  have hlim := tendsto_const_nhds (x := (h : ℝ)).add (hnum.div hden (by norm_num))
  convert hlim using 2
  ring

/-- Every rational number belongs to `𝒞` (`IsOfContinuedFractionType (q : ℝ)`). -/
theorem ratCast_isOfContinuedFractionType (q : ℚ) : IsOfContinuedFractionType (q : ℝ) := by
  refine ⟨ofCohenSeq (fun k ↦ if k = 0 then q - 1 else 1) (fun k ↦ if k = 0 then 2 else 2),
    ?_, Eventually.of_forall (ofCohenSeq_const_dens_ne_zero (q - 1) 2), ?_⟩
  · refine isPolynomialType_ofCohenSeq (A := Polynomial.C 1) (B := Polynomial.C 2) (N := 1)
      (fun n ↦ by split_ifs <;> norm_num)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ by simp⟩)
      (fun n hn ↦ ⟨by simp, by simp [show n ≠ 0 by omega]⟩)
  · have hlim := tendsto_const_cf (q - 1) 2
    have hq : ((q - 1 : ℚ) : ℝ) + ((2 : ℚ) : ℝ) / 2 = (q : ℝ) := by
      push_cast
      ring
    rwa [hq] at hlim

/-- Shifts the leading partial denominator `g.h` of a generalized continued fraction by
`q : ℚ`. -/
def shiftHeadCF (q : ℚ) (g : GenContFract ℚ) : GenContFract ℚ where
  h := q + g.h
  s := g.s

/-- Unfolding formula for `shiftHeadCF`. -/
theorem shiftHeadCF_def (q : ℚ) (g : GenContFract ℚ) :
    shiftHeadCF q g = ⟨q + g.h, g.s⟩ := by rfl

/-- The leading partial denominator of `shiftHeadCF q g`. -/
@[simp, grind =]
theorem shiftHeadCF_h (q : ℚ) (g : GenContFract ℚ) : (shiftHeadCF q g).h = q + g.h := by rfl

/-- The stream of partial quotients of `shiftHeadCF q g`. -/
@[simp, grind =]
theorem shiftHeadCF_s (q : ℚ) (g : GenContFract ℚ) : (shiftHeadCF q g).s = g.s := by rfl

/-- The `n`-th tail pair of `shiftHeadCF q g`. -/
theorem shiftHeadCF_s_get? (q : ℚ) (g : GenContFract ℚ) (n : ℕ) :
    (shiftHeadCF q g).s.get? n = g.s.get? n := by rfl

/-- Termination characterization for `shiftHeadCF q g`. -/
@[simp]
theorem shiftHeadCF_terminatedAt_iff (q : ℚ) (g : GenContFract ℚ) (n : ℕ) :
    (shiftHeadCF q g).TerminatedAt n ↔ g.TerminatedAt n := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Exact numerator and denominator identities for `shiftHeadCF q g`. -/
theorem shiftHeadCF_nums_dens (q : ℚ) (g : GenContFract ℚ) (n : ℕ) :
    (shiftHeadCF q g).nums n = g.nums n + q * g.dens n ∧
      (shiftHeadCF q g).dens n = g.dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp; ring
    · rcases h0 : g.s.get? 0 with _ | gp
      · have ht0 : g.TerminatedAt 0 := GenContFract.terminatedAt_iff_s_none.mpr h0
        have ht0' : (shiftHeadCF q g).TerminatedAt 0 :=
          (shiftHeadCF_terminatedAt_iff q g 0).mpr ht0
        change (shiftHeadCF q g).nums 1 = g.nums 1 + q * g.dens 1 ∧
          (shiftHeadCF q g).dens 1 = g.dens 1
        rw [GenContFract.nums_stable_of_terminated zero_le_one ht0',
          GenContFract.nums_stable_of_terminated zero_le_one ht0,
          GenContFract.dens_stable_of_terminated zero_le_one ht0',
          GenContFract.dens_stable_of_terminated zero_le_one ht0]
        simp
        ring
      · have h0' : (shiftHeadCF q g).s.get? 0 = some gp := by simp [h0]
        change (shiftHeadCF q g).nums 1 = g.nums 1 + q * g.dens 1 ∧
          (shiftHeadCF q g).dens 1 = g.dens 1
        rw [GenContFract.first_num_eq h0', GenContFract.first_num_eq h0,
          GenContFract.first_den_eq h0', GenContFract.first_den_eq h0]
        simp
        ring
    · rcases hk : g.s.get? (k + 1) with _ | gp
      · have htk : g.TerminatedAt (k + 1) := GenContFract.terminatedAt_iff_s_none.mpr hk
        have htk' : (shiftHeadCF q g).TerminatedAt (k + 1) :=
          (shiftHeadCF_terminatedAt_iff q g (k + 1)).mpr htk
        obtain ⟨ihA, ihB⟩ := ih (k + 1) (by omega)
        rw [GenContFract.nums_stable_of_terminated (Nat.le_succ _) htk',
          GenContFract.nums_stable_of_terminated (Nat.le_succ _) htk,
          GenContFract.dens_stable_of_terminated (Nat.le_succ _) htk',
          GenContFract.dens_stable_of_terminated (Nat.le_succ _) htk]
        exact ⟨ihA, ihB⟩
      · have hk' : (shiftHeadCF q g).s.get? (k + 1) = some gp := by simp [hk]
        obtain ⟨ihA0, ihB0⟩ := ih k (by omega)
        obtain ⟨ihA1, ihB1⟩ := ih (k + 1) (by omega)
        rw [GenContFract.nums_recurrence hk' rfl rfl, GenContFract.nums_recurrence hk rfl rfl,
          GenContFract.dens_recurrence hk' rfl rfl, GenContFract.dens_recurrence hk rfl rfl,
          ihA1, ihA0, ihB1, ihB0]
        constructor <;> ring

/-- Exact convergent identity for `shiftHeadCF q g` whenever `g.dens n ≠ 0`. -/
theorem shiftHeadCF_convs_of_dens_ne_zero (q : ℚ) (g : GenContFract ℚ) {n : ℕ}
    (hB : g.dens n ≠ 0) : (shiftHeadCF q g).convs n = q + g.convs n := by
  obtain ⟨hA, hB'⟩ := shiftHeadCF_nums_dens q g n
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den, hA, hB']
  field_simp
  ring

/-- Scales the initial value `g.h` and first partial numerator `b₀` of a generalized continued
fraction by `r : ℚ`, multiplying all convergents with nonzero denominator by `r`. -/
def scaleFirstCF (r : ℚ) (g : GenContFract ℚ) : GenContFract ℚ where
  h := r * g.h
  s := g.s.enum.map fun (n, gp) ↦ match n with
    | 0 => ⟨r * gp.a, gp.b⟩
    | _ + 1 => gp

/-- Unfolding formula for `scaleFirstCF`. -/
theorem scaleFirstCF_def (r : ℚ) (g : GenContFract ℚ) :
    scaleFirstCF r g =
      ⟨r * g.h, g.s.enum.map fun (n, gp) ↦ match n with
        | 0 => ⟨r * gp.a, gp.b⟩
        | _ + 1 => gp⟩ := by rfl

/-- The leading partial denominator of `scaleFirstCF r g`. -/
@[simp, grind =]
theorem scaleFirstCF_h (r : ℚ) (g : GenContFract ℚ) : (scaleFirstCF r g).h = r * g.h := by rfl

/-- The zeroth tail pair of `scaleFirstCF r g`. -/
@[simp]
theorem scaleFirstCF_s_get?_zero (r : ℚ) (g : GenContFract ℚ) :
    (scaleFirstCF r g).s.get? 0 = (g.s.get? 0).map (fun gp ↦ ⟨r * gp.a, gp.b⟩) := by
  cases h : g.s.get? 0 <;> simp [scaleFirstCF, h]

/-- The `(k + 1)`-th tail pair of `scaleFirstCF r g`. -/
@[simp]
theorem scaleFirstCF_s_get?_succ (r : ℚ) (g : GenContFract ℚ) (k : ℕ) :
    (scaleFirstCF r g).s.get? (k + 1) = g.s.get? (k + 1) := by
  cases h : g.s.get? (k + 1) <;> simp [scaleFirstCF, h]

/-- Termination characterization for `scaleFirstCF r g`. -/
@[simp]
theorem scaleFirstCF_terminatedAt_iff (r : ℚ) (g : GenContFract ℚ) (n : ℕ) :
    (scaleFirstCF r g).TerminatedAt n ↔ g.TerminatedAt n := by
  cases n <;> simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Exact numerator and denominator identities for `scaleFirstCF r g`. -/
theorem scaleFirstCF_nums_dens (r : ℚ) (g : GenContFract ℚ) (n : ℕ) :
    (scaleFirstCF r g).nums n = r * g.nums n ∧ (scaleFirstCF r g).dens n = g.dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rcases h0 : g.s.get? 0 with _ | gp
      · have ht0 : g.TerminatedAt 0 := GenContFract.terminatedAt_iff_s_none.mpr h0
        have ht0' : (scaleFirstCF r g).TerminatedAt 0 :=
          (scaleFirstCF_terminatedAt_iff r g 0).mpr ht0
        change (scaleFirstCF r g).nums 1 = r * g.nums 1 ∧ (scaleFirstCF r g).dens 1 = g.dens 1
        rw [GenContFract.nums_stable_of_terminated zero_le_one ht0',
          GenContFract.nums_stable_of_terminated zero_le_one ht0,
          GenContFract.dens_stable_of_terminated zero_le_one ht0',
          GenContFract.dens_stable_of_terminated zero_le_one ht0]
        simp
      · have h0' : (scaleFirstCF r g).s.get? 0 = some ⟨r * gp.a, gp.b⟩ := by simp [h0]
        change (scaleFirstCF r g).nums 1 = r * g.nums 1 ∧ (scaleFirstCF r g).dens 1 = g.dens 1
        rw [GenContFract.first_num_eq h0', GenContFract.first_num_eq h0,
          GenContFract.first_den_eq h0', GenContFract.first_den_eq h0]
        simp
        ring
    · rcases hk : g.s.get? (k + 1) with _ | gp
      · have htk : g.TerminatedAt (k + 1) := GenContFract.terminatedAt_iff_s_none.mpr hk
        have htk' : (scaleFirstCF r g).TerminatedAt (k + 1) :=
          (scaleFirstCF_terminatedAt_iff r g (k + 1)).mpr htk
        obtain ⟨ihA, ihB⟩ := ih (k + 1) (by omega)
        rw [GenContFract.nums_stable_of_terminated (Nat.le_succ _) htk',
          GenContFract.nums_stable_of_terminated (Nat.le_succ _) htk,
          GenContFract.dens_stable_of_terminated (Nat.le_succ _) htk',
          GenContFract.dens_stable_of_terminated (Nat.le_succ _) htk]
        exact ⟨ihA, ihB⟩
      · have hk' : (scaleFirstCF r g).s.get? (k + 1) = some gp := by simp [hk]
        obtain ⟨ihA0, ihB0⟩ := ih k (by omega)
        obtain ⟨ihA1, ihB1⟩ := ih (k + 1) (by omega)
        rw [GenContFract.nums_recurrence hk' rfl rfl, GenContFract.nums_recurrence hk rfl rfl,
          GenContFract.dens_recurrence hk' rfl rfl, GenContFract.dens_recurrence hk rfl rfl,
          ihA1, ihA0, ihB1, ihB0]
        constructor <;> ring

/-- Exact convergent identity for `scaleFirstCF r g` whenever `g.dens n ≠ 0`. -/
theorem scaleFirstCF_convs_of_dens_ne_zero (r : ℚ) (g : GenContFract ℚ) {n : ℕ}
    (hB : g.dens n ≠ 0) : (scaleFirstCF r g).convs n = r * g.convs n := by
  obtain ⟨hA, hB'⟩ := scaleFirstCF_nums_dens r g n
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den, hA, hB']
  field_simp

/-- Prepends a partial fraction step `h' + b' / ((g.h + δ) + ...)` in front of `g`. -/
def prependCF (h' b' δ : ℚ) (g : GenContFract ℚ) : GenContFract ℚ where
  h := h'
  s := ⟨fun n ↦ match n with
    | 0 => some ⟨b', g.h + δ⟩
    | k + 1 => g.s.get? k, by
      intro n hn
      rcases n with _ | k
      · simp at hn
      · exact g.s.2 hn⟩

/-- Unfolding formula for `prependCF`. -/
theorem prependCF_def (h' b' δ : ℚ) (g : GenContFract ℚ) :
    prependCF h' b' δ g =
      ⟨h', ⟨fun n ↦ match n with
        | 0 => some ⟨b', g.h + δ⟩
        | k + 1 => g.s.get? k, by
          intro n hn
          rcases n with _ | k
          · simp at hn
          · exact g.s.2 hn⟩⟩ := by rfl

/-- The leading partial denominator of `prependCF h' b' δ g`. -/
@[simp, grind =]
theorem prependCF_h (h' b' δ : ℚ) (g : GenContFract ℚ) :
    (prependCF h' b' δ g).h = h' := by rfl

/-- The zeroth tail pair of `prependCF h' b' δ g`. -/
@[simp, grind =]
theorem prependCF_s_get?_zero (h' b' δ : ℚ) (g : GenContFract ℚ) :
    (prependCF h' b' δ g).s.get? 0 = some ⟨b', g.h + δ⟩ := by rfl

/-- The `(k + 1)`-th tail pair of `prependCF h' b' δ g`. -/
@[simp, grind =]
theorem prependCF_s_get?_succ (h' b' δ : ℚ) (g : GenContFract ℚ) (k : ℕ) :
    (prependCF h' b' δ g).s.get? (k + 1) = g.s.get? k := by rfl

/-- `prependCF h' b' δ g` does not terminate at index `0`. -/
@[simp]
theorem not_prependCF_terminatedAt_zero (h' b' δ : ℚ) (g : GenContFract ℚ) :
    ¬(prependCF h' b' δ g).TerminatedAt 0 := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Termination characterization for `prependCF h' b' δ g` at positive indices. -/
@[simp]
theorem prependCF_terminatedAt_succ_iff (h' b' δ : ℚ) (g : GenContFract ℚ) (k : ℕ) :
    (prependCF h' b' δ g).TerminatedAt (k + 1) ↔ g.TerminatedAt k := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Exact numerator and denominator identities for `prependCF h' b' δ g`. -/
theorem prependCF_nums_dens (h' b' δ : ℚ) (g : GenContFract ℚ) (n : ℕ) :
    (prependCF h' b' δ g).nums (n + 1) = h' * (g.nums n + δ * g.dens n) + b' * g.dens n ∧
      (prependCF h' b' δ g).dens (n + 1) = g.nums n + δ * g.dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · have hs0 : (prependCF h' b' δ g).s.get? 0 = some ⟨b', g.h + δ⟩ := by simp
      rw [GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0]
      simp
      ring
    · rcases hg0 : g.s.get? 0 with _ | gp
      · have htg : g.TerminatedAt 0 := GenContFract.terminatedAt_iff_s_none.mpr hg0
        have htp : (prependCF h' b' δ g).TerminatedAt 1 :=
          (prependCF_terminatedAt_succ_iff h' b' δ g 0).mpr htg
        obtain ⟨ih0A, ih0B⟩ := ih 0 (by omega)
        change (prependCF h' b' δ g).nums 2 = h' * (g.nums 1 + δ * g.dens 1) + b' * g.dens 1 ∧
          (prependCF h' b' δ g).dens 2 = g.nums 1 + δ * g.dens 1
        rw [GenContFract.nums_stable_of_terminated (by omega : 1 ≤ 2) htp,
          GenContFract.nums_stable_of_terminated zero_le_one htg,
          GenContFract.dens_stable_of_terminated (by omega : 1 ≤ 2) htp,
          GenContFract.dens_stable_of_terminated zero_le_one htg]
        exact ⟨ih0A, ih0B⟩
      · have hp1 : (prependCF h' b' δ g).s.get? 1 = some gp := by simp [hg0]
        obtain ⟨ih0A, ih0B⟩ := ih 0 (by omega)
        rw [GenContFract.nums_recurrence hp1 rfl rfl, GenContFract.dens_recurrence hp1 rfl rfl,
          ih0A, ih0B, GenContFract.first_num_eq hg0, GenContFract.first_den_eq hg0]
        simp only [prependCF_h, GenContFract.zeroth_num_eq_h, GenContFract.zeroth_den_eq_one]
        constructor <;> ring
    · rcases hgk : g.s.get? (k + 1) with _ | gp
      · have htg : g.TerminatedAt (k + 1) := GenContFract.terminatedAt_iff_s_none.mpr hgk
        have htp : (prependCF h' b' δ g).TerminatedAt (k + 2) :=
          (prependCF_terminatedAt_succ_iff h' b' δ g (k + 1)).mpr htg
        obtain ⟨ih1A, ih1B⟩ := ih (k + 1) (by omega)
        rw [GenContFract.nums_stable_of_terminated (by omega) htp,
          GenContFract.nums_stable_of_terminated (Nat.le_succ _) htg,
          GenContFract.dens_stable_of_terminated (by omega) htp,
          GenContFract.dens_stable_of_terminated (Nat.le_succ _) htg]
        exact ⟨ih1A, ih1B⟩
      · have hpk : (prependCF h' b' δ g).s.get? (k + 2) = some gp := by simp [hgk]
        obtain ⟨ih0A, ih0B⟩ := ih k (by omega)
        obtain ⟨ih1A, ih1B⟩ := ih (k + 1) (by omega)
        rw [GenContFract.nums_recurrence hpk rfl rfl, GenContFract.dens_recurrence hpk rfl rfl,
          GenContFract.nums_recurrence hgk rfl rfl, GenContFract.dens_recurrence hgk rfl rfl,
          ih1A, ih0A, ih1B, ih0B]
        constructor <;> ring

/-- Exact convergent identity for `prependCF h' b' δ g` whenever `g.dens n ≠ 0` and
`g.convs n + δ ≠ 0`. -/
theorem prependCF_convs_succ (h' b' δ : ℚ) (g : GenContFract ℚ) {n : ℕ}
    (hB : g.dens n ≠ 0) (hden : g.convs n + δ ≠ 0) :
    (prependCF h' b' δ g).convs (n + 1) = h' + b' / (g.convs n + δ) := by
  obtain ⟨hA, hB'⟩ := prependCF_nums_dens h' b' δ g n
  have hconv : g.convs n = g.nums n / g.dens n := GenContFract.conv_eq_num_div_den
  have hsum : g.nums n + δ * g.dens n = g.dens n * (g.convs n + δ) := by
    rw [hconv]
    field_simp
  rw [GenContFract.conv_eq_num_div_den, hA, hB', hsum]
  have hne : g.dens n * (g.convs n + δ) ≠ 0 := mul_ne_zero hB hden
  field_simp

/-- Prepending a nonzero partial numerator step preserves `IsPolynomialType`. -/
theorem isPolynomialType_prependCF {h' b' δ : ℚ} (hb' : b' ≠ 0) {g : GenContFract ℚ}
    (hg : IsPolynomialType g) : IsPolynomialType (prependCF h' b' δ g) := by
  rw [isPolynomialType_iff] at hg ⊢
  obtain ⟨⟨hb, ha⟩, A, B, N, hpoly⟩ := hg
  refine ⟨⟨?_, ?_⟩, A.comp (Polynomial.X - Polynomial.C 1),
    B.comp (Polynomial.X - Polynomial.C 1), N + 1, fun n hn ↦ ?_⟩
  · intro n
    rcases n with _ | k
    · exact ⟨g.h + δ, b', by simp, hb'⟩
    · simpa using hb k
  · rw [eventually_atTop] at ha ⊢
    obtain ⟨M, hM⟩ := ha
    refine ⟨M + 1, fun n hn aₙ bₙ hs ↦ ?_⟩
    rcases n with _ | k
    · omega
    · simp only [prependCF_s_get?_succ] at hs
      exact hM k (by omega) aₙ bₙ hs
  · rcases n with _ | k
    · omega
    · have hk : N ≤ k := by omega
      rw [prependCF_s_get?_succ, hpoly k hk]
      congr 2
      · simp [Polynomial.eval_comp]
      · simp [Polynomial.eval_comp]

/-- If the convergents of `g` tend to a nonzero real number, then `g.dens n ≠ 0` eventually. -/
theorem eventually_dens_ne_zero_of_tendsto_ne_zero {g : GenContFract ℚ} {u : ℝ}
    (hu : u ≠ 0) (htend : Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 u)) :
    ∀ᶠ n in atTop, g.dens n ≠ 0 := by
  filter_upwards [htend.eventually_ne hu] with n hn hB0
  apply hn
  rw [GenContFract.conv_eq_num_div_den, hB0, div_zero, Rat.cast_zero]

/-- Shifting the leading partial denominator preserves `IsPolynomialType`. -/
theorem isPolynomialType_shiftHeadCF {q : ℚ} {g : GenContFract ℚ}
    (hg : IsPolynomialType g) : IsPolynomialType (shiftHeadCF q g) := by
  rw [isPolynomialType_iff] at hg ⊢
  obtain ⟨⟨hb, ha⟩, A, B, N, hpoly⟩ := hg
  refine ⟨⟨?_, ?_⟩, A, B, N, ?_⟩
  · simpa using hb
  · simpa using ha
  · simpa using hpoly

/-- Scaling the initial value and first partial numerator by a nonzero rational preserves
`IsPolynomialType`. -/
theorem isPolynomialType_scaleFirstCF {r : ℚ} (hr : r ≠ 0) {g : GenContFract ℚ}
    (hg : IsPolynomialType g) : IsPolynomialType (scaleFirstCF r g) := by
  rw [isPolynomialType_iff] at hg ⊢
  obtain ⟨⟨hb, ha⟩, A, B, N, hpoly⟩ := hg
  refine ⟨⟨?_, ?_⟩, A, B, max N 1, fun n hn ↦ ?_⟩
  · intro n
    rcases n with _ | k
    · obtain ⟨a₀, b₀, hs₀, hb₀⟩ := hb 0
      exact ⟨a₀, r * b₀, by simp [hs₀], mul_ne_zero hr hb₀⟩
    · obtain ⟨aₖ, bₖ, hsₖ, hbₖ⟩ := hb (k + 1)
      exact ⟨aₖ, bₖ, by simp [hsₖ], hbₖ⟩
  · rw [eventually_atTop] at ha ⊢
    obtain ⟨M, hM⟩ := ha
    refine ⟨max M 1, fun n hn aₙ bₙ hs ↦ ?_⟩
    rcases n with _ | k
    · omega
    · simp only [scaleFirstCF_s_get?_succ] at hs
      exact hM (k + 1) (by omega) aₙ bₙ hs
  · rcases n with _ | k
    · omega
    · rw [scaleFirstCF_s_get?_succ, hpoly (k + 1) (by omega)]

/-- The denominator $(M_{1,0} u + M_{1,1})$ of a fractional linear transformation
$M \in \mathrm{GL}_2(\mathbb{Q})$ does not vanish at any irrational real number $u$. -/
theorem mobius_den_ne_zero_of_not_rat (M : Matrix.GeneralLinearGroup (Fin 2) ℚ) {u : ℝ}
    (hu : u ∉ Set.range (algebraMap ℚ ℝ)) :
    (M.val 1 0 : ℝ) * u + (M.val 1 1 : ℝ) ≠ 0 := by
  intro h0
  set c : ℚ := M.val 1 0
  set d : ℚ := M.val 1 1
  rcases eq_or_ne c 0 with hc0 | hc_ne
  · have hd0 : d = 0 := by
      have h0' : (d : ℝ) = 0 := by
        simpa [c, d, hc0] using h0
      exact_mod_cast h0'
    have hdet : M.val.det ≠ 0 := (Units.isUnit (Matrix.GeneralLinearGroup.det M)).ne_zero
    rw [Matrix.det_fin_two] at hdet
    apply hdet
    change M.val 0 0 * d - M.val 0 1 * c = 0
    rw [hc0, hd0, mul_zero, mul_zero, sub_zero]
  · apply hu
    refine ⟨-d / c, ?_⟩
    have hc_real : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
    change ((-d / c : ℚ) : ℝ) = u
    push_cast
    rw [div_eq_iff hc_real]
    change (c : ℝ) * u + (d : ℝ) = 0 at h0
    linarith

/-- Invariance of `IsOfContinuedFractionType` under fractional linear transformations in
$\mathrm{GL}_2(\mathbb{Q})$: if $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Q})$, $u \in \mathcal{C}$, and $cu + d \ne 0$, then
$(au + b)/(cu + d) \in \mathcal{C}$. -/
theorem mobius_mem_continuedFractionType (M : Matrix.GeneralLinearGroup (Fin 2) ℚ) {u : ℝ}
    (hu : IsOfContinuedFractionType u)
    (hden : (M.val 1 0 : ℝ) * u + (M.val 1 1 : ℝ) ≠ 0) :
    IsOfContinuedFractionType
      (((M.val 0 0 : ℚ) * u + (M.val 0 1 : ℚ)) /
        ((M.val 1 0 : ℚ) * u + (M.val 1 1 : ℚ))) := by
  set a : ℚ := M.val 0 0
  set b : ℚ := M.val 0 1
  set c : ℚ := M.val 1 0
  set d : ℚ := M.val 1 1
  have hdet : a * d - b * c ≠ 0 := by
    have hunit : IsUnit M.val.det := Units.isUnit (Matrix.GeneralLinearGroup.det M)
    rw [Matrix.det_fin_two] at hunit
    exact hunit.ne_zero
  rcases eq_or_ne u 0 with rfl | hu0
  · have hd_ne : d ≠ 0 := by
      intro hd0
      apply hden
      simp [c, d, hd0]
    have hrat : (((a : ℝ) * 0 + (b : ℝ)) / ((c : ℝ) * 0 + (d : ℝ))) = ((b / d : ℚ) : ℝ) := by
      have hd_real : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
      push_cast
      refine (div_eq_div_iff (by simpa using hd_real) hd_real).mpr ?_
      ring
    rw [hrat]
    exact ratCast_isOfContinuedFractionType (b / d)
  · rw [isOfContinuedFractionType_iff] at hu
    obtain ⟨g, hg, _, htend⟩ := hu
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · have hd_ne : d ≠ 0 := by
        intro hd0
        rw [hc0, hd0, mul_zero, mul_zero, sub_zero] at hdet
        exact hdet rfl
      rcases eq_or_ne a 0 with ha0 | ha_ne
      · have hrat : (((a : ℝ) * u + (b : ℝ)) / ((c : ℝ) * u + (d : ℝ))) = ((b / d : ℚ) : ℝ) := by
          simp only [ha0, hc0, Rat.cast_zero, zero_mul, zero_add]
          push_cast
          ring
        rw [hrat]
        exact ratCast_isOfContinuedFractionType (b / d)
      · set r : ℚ := a / d
        set q : ℚ := b / d
        have hr_ne : r ≠ 0 := div_ne_zero ha_ne hd_ne
        have hB_ev := eventually_dens_ne_zero_of_tendsto_ne_zero hu0 htend
        refine ⟨shiftHeadCF q (scaleFirstCF r g),
          isPolynomialType_shiftHeadCF (isPolynomialType_scaleFirstCF hr_ne hg), ?_, ?_⟩
        · filter_upwards [hB_ev] with n hBn
          rw [(shiftHeadCF_nums_dens q (scaleFirstCF r g) n).2,
            (scaleFirstCF_nums_dens r g n).2]
          exact hBn
        · have hconv_ev : ∀ᶠ n in atTop,
              ((shiftHeadCF q (scaleFirstCF r g)).convs n : ℝ) =
                (r : ℝ) * (g.convs n : ℝ) + (q : ℝ) := by
            filter_upwards [hB_ev] with n hBn
            have hBs : (scaleFirstCF r g).dens n ≠ 0 := by
              rw [(scaleFirstCF_nums_dens r g n).2]
              exact hBn
            rw [shiftHeadCF_convs_of_dens_ne_zero q (scaleFirstCF r g) hBs,
              scaleFirstCF_convs_of_dens_ne_zero r g hBn, add_comm q]
            push_cast
            rfl
          have hlim : Tendsto (fun n : ℕ ↦ (r : ℝ) * (g.convs n : ℝ) + (q : ℝ)) atTop
              (𝓝 ((r : ℝ) * u + (q : ℝ))) :=
            (tendsto_const_nhds (x := (r : ℝ)).mul htend).add tendsto_const_nhds
          have hlim' := hlim.congr' (hconv_ev.mono fun n hn ↦ hn.symm)
          convert hlim' using 2
          dsimp [r, q]
          rw [hc0]
          push_cast
          rw [zero_mul, zero_add, add_div, mul_div_right_comm]
    · have hc_real : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
      have hden_ne : u + (d / c : ℚ) ≠ 0 := by
        intro h0
        apply hden
        have hcd : (c : ℝ) * u + (d : ℝ) = (c : ℝ) * (u + ((d / c : ℚ) : ℝ)) := by
          push_cast
          rw [mul_add, mul_div_cancel₀ _ hc_real]
        change (c : ℝ) * u + (d : ℝ) = 0
        rw [hcd, h0, mul_zero]
      set h' : ℚ := a / c
      set b' : ℚ := -(a * d - b * c) / c ^ 2
      set δ : ℚ := d / c
      have hb'_ne : b' ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hc_ne)
      have hB_ev := eventually_dens_ne_zero_of_tendsto_ne_zero hu0 htend
      have hsum_tend : Tendsto (fun n : ℕ ↦ (g.convs n : ℝ) + (δ : ℝ)) atTop
          (𝓝 (u + (δ : ℝ))) :=
        htend.add tendsto_const_nhds
      have hsum_ne_ev : ∀ᶠ n in atTop, g.convs n + δ ≠ 0 := by
        filter_upwards [hsum_tend.eventually_ne hden_ne] with n hn h0
        apply hn
        exact_mod_cast h0
      refine ⟨prependCF h' b' δ g, isPolynomialType_prependCF hb'_ne hg, ?_, ?_⟩
      · obtain ⟨N, hN⟩ := eventually_atTop.mp (hB_ev.and hsum_ne_ev)
        refine eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩
        rcases m with _ | n
        · omega
        · obtain ⟨hBn, hsn⟩ := hN n (by omega)
          rw [(prependCF_nums_dens h' b' δ g n).2]
          have hconv : g.convs n = g.nums n / g.dens n := GenContFract.conv_eq_num_div_den
          have hsum : g.nums n + δ * g.dens n = g.dens n * (g.convs n + δ) := by
            rw [hconv]
            field_simp
          rw [hsum]
          exact mul_ne_zero hBn hsn
      · rw [← Filter.tendsto_add_atTop_iff_nat 1]
        have hconv_ev : ∀ᶠ n in atTop,
            ((prependCF h' b' δ g).convs (n + 1) : ℝ) =
              (h' : ℝ) + (b' : ℝ) / ((g.convs n : ℝ) + (δ : ℝ)) := by
          filter_upwards [hB_ev, hsum_ne_ev] with n hBn hsn
          rw [prependCF_convs_succ h' b' δ g hBn hsn]
          push_cast
          rfl
        have hlim : Tendsto (fun n : ℕ ↦ (h' : ℝ) + (b' : ℝ) / ((g.convs n : ℝ) + (δ : ℝ)))
            atTop (𝓝 ((h' : ℝ) + (b' : ℝ) / (u + (δ : ℝ)))) :=
          tendsto_const_nhds.add (tendsto_const_nhds (x := (b' : ℝ)).div hsum_tend hden_ne)
        have hlim' := hlim.congr' (hconv_ev.mono fun n hn ↦ hn.symm)
        convert hlim' using 2
        have hne_sum : u + (d : ℝ) / (c : ℝ) ≠ 0 := by
          simpa [δ] using hden_ne
        have hcd_ne : u * (c : ℝ) + (d : ℝ) ≠ 0 := by
          rwa [mul_comm]
        dsimp [h', b', δ]
        push_cast
        field_simp
        ring

/-! ### Fractional linear relation in cubic number fields -/

/-- Let $K = \mathbb{Q}(u)$ be a cubic number field with $u \in \mathbb{R}$ satisfying
`(minpoly ℚ u).natDegree = 3`. Any irrational element $v \in K \setminus \mathbb{Q}$ is of the
form $v = (au + b)/(cu + d)$ for some matrix
$\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_mobius_eq_of_cubicField {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (v : IntermediateField.adjoin ℚ ({u} : Set ℝ))
    (hv : (v : ℝ) ∉ Set.range (algebraMap ℚ ℝ)) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      (v : ℝ) =
        ((M.val 0 0 : ℚ) * u + (M.val 0 1 : ℚ)) /
          ((M.val 1 0 : ℚ) * u + (M.val 1 1 : ℚ)) := by
  let K := IntermediateField.adjoin ℚ ({u} : Set ℝ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hu
  have hfin : Module.finrank ℚ K = 3 := by
    rw [IntermediateField.adjoin.finrank hu, hdeg]
  let uK : K := IntermediateField.AdjoinSimple.gen ℚ u
  have huK_val : (uK : ℝ) = u := rfl
  let f : Fin 4 → K := ![uK * v, v, uK, 1]
  have hnot_lin : ¬LinearIndependent ℚ f := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, hfin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_lin
  obtain ⟨g, hsum, i₀, hi₀⟩ := hnot_lin
  rw [Fin.sum_univ_four] at hsum
  set c : ℚ := g 0
  set d : ℚ := g 1
  set a : ℚ := -g 2
  set b : ℚ := -g 3
  have hrelK : (c : ℚ) • (uK * v) + (d : ℚ) • v - (a : ℚ) • uK - (b : ℚ) • (1 : K) = 0 := by
    have hf0 : f 0 = uK * v := rfl
    have hf1 : f 1 = v := rfl
    have hf2 : f 2 = uK := rfl
    have hf3 : f 3 = (1 : K) := rfl
    rw [hf0, hf1, hf2, hf3] at hsum
    dsimp [a, b, c, d]
    simp only [neg_smul, sub_neg_eq_add]
    rw [add_assoc, add_assoc] at hsum
    simpa [add_assoc] using hsum
  have hrel : (c : ℝ) * (u * (v : ℝ)) + (d : ℝ) * (v : ℝ) - (a : ℝ) * u - (b : ℝ) = 0 := by
    have hval := congrArg (Subtype.val : K → ℝ) hrelK
    simpa [Algebra.smul_def, huK_val] using hval
  have hu_not_rat : u ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨q, rfl⟩
    have hdvd := minpoly.dvd ℚ (algebraMap ℚ ℝ q) (by simp : Polynomial.aeval (algebraMap ℚ ℝ q)
      (Polynomial.X - Polynomial.C q) = 0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero q)
    rw [Polynomial.natDegree_X_sub_C] at hle
    omega
  have hcd_ne : (c : ℝ) * u + (d : ℝ) ≠ 0 := by
    intro hcd0
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · have hd0 : d = 0 := by
        simp only [hc0, Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at hcd0
        exact hcd0
      have hab0 : (a : ℝ) * u + (b : ℝ) = 0 := by
        simp only [hc0, hd0, Rat.cast_zero, zero_mul, zero_add] at hrel
        linarith
      rcases eq_or_ne a 0 with ha0 | ha_ne
      · have hb0 : b = 0 := by
          simp only [ha0, Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at hab0
          exact hab0
        fin_cases i₀ <;> simp_all [a, b, c, d]
      · apply hu_not_rat
        refine ⟨-b / a, ?_⟩
        have ha_real : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha_ne
        change ((-b / a : ℚ) : ℝ) = u
        push_cast
        rw [div_eq_iff ha_real]
        linarith
    · apply hu_not_rat
      refine ⟨-d / c, ?_⟩
      have hc_real : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
      change ((-d / c : ℚ) : ℝ) = u
      push_cast
      rw [div_eq_iff hc_real]
      linarith
  have hv_eq : (v : ℝ) = ((a : ℝ) * u + (b : ℝ)) / ((c : ℝ) * u + (d : ℝ)) := by
    have hfac : ((c : ℝ) * u + (d : ℝ)) * (v : ℝ) = (a : ℝ) * u + (b : ℝ) := by
      linear_combination hrel
    exact (eq_div_iff hcd_ne).mpr (by linarith)
  have hdet : a * d - b * c ≠ 0 := by
    intro hdet0
    apply hv
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · have hd_ne : d ≠ 0 := by
        intro hd0
        simp [hc0, hd0] at hcd_ne
      have ha0 : a = 0 := by
        rw [hc0, mul_zero, sub_zero] at hdet0
        exact (mul_eq_zero.mp hdet0).resolve_right hd_ne
      refine ⟨b / d, ?_⟩
      change ((b / d : ℚ) : ℝ) = (v : ℝ)
      rw [hv_eq]
      have hd_real : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
      simp only [ha0, hc0, Rat.cast_zero, zero_mul, zero_add]
      push_cast
      rw [div_eq_div_iff hd_real hd_real]
    · refine ⟨a / c, ?_⟩
      change ((a / c : ℚ) : ℝ) = (v : ℝ)
      rw [hv_eq]
      have hc_real : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
      have had_bc : (a : ℝ) * (d : ℝ) = (b : ℝ) * (c : ℝ) := by
        exact_mod_cast sub_eq_zero.mp hdet0
      push_cast
      rw [div_eq_div_iff hc_real hcd_ne]
      linear_combination had_bc
  let Mmat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d
  have hunit : IsUnit Mmat.det := by
    rw [Matrix.det_fin_two]
    exact IsUnit.mk0 _ hdet
  refine ⟨Matrix.GeneralLinearGroup.mk'' Mmat hunit, ?_⟩
  simpa [Mmat] using hv_eq

/-- Abstract cubic field version of Lemma 2.3: for any cubic field extension $K / \mathbb{Q}$
and irrational elements $u, v \in K \setminus \mathbb{Q}$, there exists
$M \in \mathrm{GL}_2(\mathbb{Q})$ with $v = (M_{0,0} u + M_{0,1}) / (M_{1,0} u + M_{1,1})$. -/
theorem cubicField_exists_mobius_eq {K : Type*} [Field K] [Algebra ℚ K]
    (hfin : Module.finrank ℚ K = 3) {u v : K}
    (hu : u ∉ Set.range (algebraMap ℚ K))
    (hv : v ∉ Set.range (algebraMap ℚ K)) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      v = (algebraMap ℚ K (M.val 0 0) * u + algebraMap ℚ K (M.val 0 1)) /
        (algebraMap ℚ K (M.val 1 0) * u + algebraMap ℚ K (M.val 1 1)) := by
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let f : Fin 4 → K := ![u * v, v, u, 1]
  have hnot_lin : ¬LinearIndependent ℚ f := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, hfin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_lin
  obtain ⟨g, hsum, i₀, hi₀⟩ := hnot_lin
  rw [Fin.sum_univ_four] at hsum
  set c : ℚ := g 0
  set d : ℚ := g 1
  set a : ℚ := -g 2
  set b : ℚ := -g 3
  have hrelK : (c : ℚ) • (u * v) + (d : ℚ) • v - (a : ℚ) • u - (b : ℚ) • (1 : K) = 0 := by
    have hf0 : f 0 = u * v := rfl
    have hf1 : f 1 = v := rfl
    have hf2 : f 2 = u := rfl
    have hf3 : f 3 = (1 : K) := rfl
    rw [hf0, hf1, hf2, hf3] at hsum
    dsimp [a, b, c, d]
    simp only [neg_smul, sub_neg_eq_add]
    rw [add_assoc, add_assoc] at hsum
    simpa [add_assoc] using hsum
  have hrel :
      algebraMap ℚ K c * (u * v) + algebraMap ℚ K d * v -
        algebraMap ℚ K a * u - algebraMap ℚ K b = 0 := by
    simpa [Algebra.smul_def] using hrelK
  have hcd_ne : algebraMap ℚ K c * u + algebraMap ℚ K d ≠ 0 := by
    intro hcd0
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · have hd0 : d = 0 := by
        have hdK : algebraMap ℚ K d = 0 := by
          simpa [hc0] using hcd0
        exact (map_eq_zero (algebraMap ℚ K)).mp hdK
      have hab0 : algebraMap ℚ K a * u + algebraMap ℚ K b = 0 := by
        have hrel' := hrel
        simp only [hc0, hd0, map_zero, zero_mul, zero_add, zero_sub] at hrel'
        linear_combination -hrel'
      rcases eq_or_ne a 0 with ha0 | ha_ne
      · have hb0 : b = 0 := by
          have hbK : algebraMap ℚ K b = 0 := by
            simpa [ha0] using hab0
          exact (map_eq_zero (algebraMap ℚ K)).mp hbK
        fin_cases i₀ <;> simp_all [a, b, c, d]
      · apply hu
        refine ⟨-b / a, ?_⟩
        have haK : algebraMap ℚ K a ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr ha_ne
        rw [map_div₀, map_neg, div_eq_iff haK]
        linear_combination -hab0
    · apply hu
      refine ⟨-d / c, ?_⟩
      have hcK : algebraMap ℚ K c ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hc_ne
      rw [map_div₀, map_neg, div_eq_iff hcK]
      linear_combination -hcd0
  have hv_eq :
      v = (algebraMap ℚ K a * u + algebraMap ℚ K b) /
        (algebraMap ℚ K c * u + algebraMap ℚ K d) := by
    refine (eq_div_iff hcd_ne).mpr ?_
    linear_combination hrel
  have hdet : a * d - b * c ≠ 0 := by
    intro hdet0
    apply hv
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · have hd_ne : d ≠ 0 := by
        intro hd0
        apply hcd_ne
        simp [hc0, hd0]
      have ha0 : a = 0 := by
        rw [hc0, mul_zero, sub_zero] at hdet0
        exact (mul_eq_zero.mp hdet0).resolve_right hd_ne
      refine ⟨b / d, ?_⟩
      rw [hv_eq, ha0, hc0, map_zero, zero_mul, zero_add, zero_add, map_div₀]
    · refine ⟨a / c, ?_⟩
      have hcK : algebraMap ℚ K c ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hc_ne
      have had_bc : a * d = b * c := sub_eq_zero.mp hdet0
      have had_bcK : algebraMap ℚ K a * algebraMap ℚ K d = algebraMap ℚ K b * algebraMap ℚ K c := by
        simpa [map_mul] using congrArg (algebraMap ℚ K) had_bc
      rw [hv_eq, map_div₀, div_eq_div_iff hcK hcd_ne]
      linear_combination had_bcK
  let Mmat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d
  have hunit : IsUnit Mmat.det := by
    rw [Matrix.det_fin_two]
    exact IsUnit.mk0 _ hdet
  refine ⟨Matrix.GeneralLinearGroup.mk'' Mmat hunit, ?_⟩
  simpa [Mmat] using hv_eq

end Papers.arxiv_2502_19575
