/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Data.Nat.BitIndices
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Definitions for Local Differential Privacy Factorization and Fisher Efficiency

Core mathematical definitions and canonical-carrier bridges for Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):

1. **Discrete `α`-LDP mechanisms, extremal (staircase) mechanisms, and kernel composition**:
   bridging `InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.IsPureDP`, and
   `InformationTheory.compKernel` to discrete pointwise density ratios and probability measures.
2. **Staircase pattern matrix (`def: staircase matrix`)**: binary dyadic digits, columns `r_β`,
   matrix `R` of dimension `d × 2^d`, level sets `F⁺_β` / `F⁻_β`, and indicator expansions.
3. **Parametric models, DQM (`def: DQM`), and Fisher information**: discrete PMF measures,
   conditional score formulas, and equivalence with `InformationTheory.HasScoreAt` /
   `InformationTheory.HasLinearScoreOpAt`.
4. **Continuous `α`-LDP mechanisms and weak-* dual subsets**: `L^∞(𝒳) ≃ StrongDual ℝ (L¹(𝒳))`
   carriers, the weak-* compact convex set `C = {1 ≤ r ≤ e^α a.e.}`, closed ball `B̂`, and the
   extremal locus `ℰ = {r(x) ∈ {1, e^α} a.e.}`.

## Main declarations

- `Papers.arxiv_2507_21769.IsDiscreteAlphaLDP`, `Papers.arxiv_2507_21769.IsDiscreteExtremal`,
  `Papers.arxiv_2507_21769.discretePMFMeasure`,
  `Papers.arxiv_2507_21769.discreteKernelToKernel`.
- `Papers.arxiv_2507_21769.dyadicBit`, `Papers.arxiv_2507_21769.staircaseVec`,
  `Papers.arxiv_2507_21769.staircaseMatrix`, `Papers.arxiv_2507_21769.staircasePosSet`.
- `Papers.arxiv_2507_21769.domainMeasure`, `Papers.arxiv_2507_21769.toLpWeakDual`,
  `Papers.arxiv_2507_21769.hyperrectSet`, `Papers.arxiv_2507_21769.closedBallSet`,
  `Papers.arxiv_2507_21769.extremalSet`, `Papers.arxiv_2507_21769.IsContAlphaLDP`.

## Source correspondence

Corresponds to `FactorizationFisher.tex`:
- Section 2 (`L510–586`): `IsDiscreteAlphaLDP`, `IsContAlphaLDP`.
- Section 3.1 & `\label{def: staircase matrix}` (`L588–652`): `IsDiscreteExtremal`, `dyadicBit`,
  `staircaseVec`, `staircaseMatrix`, `staircasePosSet`, `staircaseNegSet`.
- Subsection 3.2 & `\label{def: DQM}` (`L766–840`): `discretePMFMeasure`,
  `discreteKernelToKernel`, `toReal_fisherInfo_discretePMFMeasure`.
- Section 4 & Section 6 (`L960–1086`, `L1921–2074`): `domainMeasure`, `toLpWeakDual`,
  `ofLpWeakDual`, `hyperrectSet`, `closedBallSet`, `extremalSet`, `contPosLevelSet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2507_21769

/-! ### Discrete Alpha-LDP and Extremal Mechanisms -/

section DiscreteMechanisms

variable {𝒳 𝒵 𝒲 : Type*}

/-- A discrete `α`-locally differentially private (`α`-LDP) mechanism `q : 𝒳 → 𝒵 → ℝ` on finite
spaces `𝒳`, `𝒵`: a discrete Markov kernel satisfying `q x z ≤ exp α * q x' z` for all `x, x' ∈ 𝒳`
and `z ∈ 𝒵`. -/
@[expose] def IsDiscreteAlphaLDP [Fintype 𝒵] (q : 𝒳 → 𝒵 → ℝ) (α : ℝ) : Prop :=
  IsDiscreteMarkovKernel q ∧ ∀ (x x' : 𝒳) (z : 𝒵), q x z ≤ Real.exp α * q x' z

/-- Definitional equality for `IsDiscreteAlphaLDP`. -/
lemma isDiscreteAlphaLDP_def [Fintype 𝒵] (q : 𝒳 → 𝒵 → ℝ) (α : ℝ) :
    IsDiscreteAlphaLDP q α =
      (IsDiscreteMarkovKernel q ∧ ∀ (x x' : 𝒳) (z : 𝒵), q x z ≤ Real.exp α * q x' z) := rfl

/-- Characterization of `IsDiscreteAlphaLDP`. -/
lemma isDiscreteAlphaLDP_iff [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ} {α : ℝ} :
    IsDiscreteAlphaLDP q α ↔
      IsDiscreteMarkovKernel q ∧ ∀ (x x' : 𝒳) (z : 𝒵), q x z ≤ Real.exp α * q x' z :=
  Iff.rfl

/-- Bridge to canonical pure differential privacy: `IsDiscreteAlphaLDP q α` is equivalent to being
a discrete Markov kernel satisfying `InformationTheory.IsPureDP (· ≠ ·) q α` (when `0 ≤ α`). -/
theorem isDiscreteAlphaLDP_iff_isPureDP [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ} {α : ℝ}
    (hα : 0 ≤ α) :
    IsDiscreteAlphaLDP q α ↔ IsDiscreteMarkovKernel q ∧ IsPureDP (· ≠ ·) q α := by
  rw [isDiscreteAlphaLDP_iff, isPureDP_iff, isApproxDP_iff]
  refine and_congr_right fun hq ↦ ⟨?_, ?_⟩
  · intro h x x' _ S
    simpa only [add_zero, Finset.mul_sum] using Finset.sum_le_sum fun z _ ↦ h x x' z
  · intro h x x' z
    by_cases hxx' : x = x'
    · subst hxx'
      have h1 : (1 : ℝ) ≤ Real.exp α := Real.one_le_exp hα
      nlinarith [hq.nonneg x z]
    · simpa only [Finset.sum_singleton, add_zero] using h hxx' {z}

/-- Nonnegativity of `q x z` under `IsDiscreteAlphaLDP`. -/
lemma IsDiscreteAlphaLDP.nonneg [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ} {α : ℝ}
    (hq : IsDiscreteAlphaLDP q α) (x : 𝒳) (z : 𝒵) : 0 ≤ q x z :=
  hq.1.nonneg x z

/-- Row-sum normalization `∑ z, q x z = 1` under `IsDiscreteAlphaLDP`. -/
lemma IsDiscreteAlphaLDP.sum_eq_one [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ} {α : ℝ}
    (hq : IsDiscreteAlphaLDP q α) (x : 𝒳) : ∑ z : 𝒵, q x z = 1 :=
  hq.1.sum_eq_one x

/-- Pointwise privacy ratio bound `q x z ≤ exp α * q x' z`. -/
lemma IsDiscreteAlphaLDP.le_exp_mul [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ} {α : ℝ}
    (hq : IsDiscreteAlphaLDP q α) (x x' : 𝒳) (z : 𝒵) : q x z ≤ Real.exp α * q x' z :=
  hq.2 x x' z

/-- If `q x' z = 0` under `α`-LDP, then `q x z = 0` for all `x ∈ 𝒳` (Section 2, L580). -/
lemma IsDiscreteAlphaLDP.eq_zero_of_eq_zero [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ} {α : ℝ}
    (hq : IsDiscreteAlphaLDP q α) {x' : 𝒳} {z : 𝒵} (hz : q x' z = 0) (x : 𝒳) : q x z = 0 := by
  have hle := hq.2 x x' z
  rw [hz, mul_zero] at hle
  exact le_antisymm hle (hq.nonneg x z)

/-- A discrete `α`-LDP mechanism `q` preserves nonemptiness of `𝒵` whenever `𝒳` is nonempty. -/
lemma IsDiscreteAlphaLDP.nonempty_codomain [Nonempty 𝒳] [Fintype 𝒵]
    {q : 𝒳 → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) : Nonempty 𝒵 := by
  obtain ⟨x⟩ := ‹Nonempty 𝒳›
  by_contra h_empty
  have : IsEmpty 𝒵 := not_nonempty_iff.mp h_empty
  have h0 := hq.sum_eq_one x
  simp at h0

/-- Composition of discrete Markov kernels preserves `IsDiscreteMarkovKernel`. -/
theorem compKernel_isDiscreteMarkovKernel [Fintype 𝒵] [Fintype 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ}
    (hq₁ : IsDiscreteMarkovKernel q₁) (hq₂ : IsDiscreteMarkovKernel q₂) :
    IsDiscreteMarkovKernel (compKernel q₁ q₂) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x w ↦ ?_, fun x ↦ ?_⟩
  · rw [compKernel_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hq₁.nonneg x z) (hq₂.nonneg z w)
  · simp_rw [compKernel_apply]
    rw [Finset.sum_comm]
    calc ∑ z : 𝒵, ∑ w : 𝒲, q₁ x z * q₂ z w
        = ∑ z : 𝒵, q₁ x z * ∑ w : 𝒲, q₂ z w := by simp_rw [Finset.mul_sum]
      _ = ∑ z : 𝒵, q₁ x z := by simp_rw [hq₂.sum_eq_one, mul_one]
      _ = 1 := hq₁.sum_eq_one x

/-- Post-processing: composing an `α`-LDP mechanism `q₁` with a Markov kernel `q₂` stays
`α`-LDP. -/
theorem compKernel_isDiscreteAlphaLDP [Fintype 𝒵] [Fintype 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ} {α : ℝ}
    (hq₁ : IsDiscreteAlphaLDP q₁ α) (hq₂ : IsDiscreteMarkovKernel q₂) :
    IsDiscreteAlphaLDP (compKernel q₁ q₂) α := by
  refine ⟨compKernel_isDiscreteMarkovKernel hq₁.1 hq₂, fun x x' w ↦ ?_⟩
  simp_rw [compKernel_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_right (hq₁.le_exp_mul x x' z) (hq₂.nonneg z w)
  linarith

/-- Extremal discrete randomization constraint:
for each `(z, x, x')`, either `q · z ≡ 0` or `q x z / q x' z ∈ {e^{-α}, 1, e^α}`. -/
@[expose] def IsDiscreteExtremal (q : 𝒳 → 𝒵 → ℝ) (α : ℝ) : Prop :=
  ∀ (z : 𝒵) (x x' : 𝒳),
    (∀ u : 𝒳, q u z = 0) ∨
      (0 < q x' z ∧
        (q x z = Real.exp (-α) * q x' z ∨ q x z = q x' z ∨ q x z = Real.exp α * q x' z))

/-- Definitional unfolding of `IsDiscreteExtremal`. -/
lemma isDiscreteExtremal_def (q : 𝒳 → 𝒵 → ℝ) (α : ℝ) :
    IsDiscreteExtremal q α =
      (∀ (z : 𝒵) (x x' : 𝒳),
        (∀ u : 𝒳, q u z = 0) ∨
          (0 < q x' z ∧
            (q x z = Real.exp (-α) * q x' z ∨ q x z = q x' z ∨ q x z = Real.exp α * q x' z))) :=
  rfl

/-- Division ratio equivalence for `IsDiscreteExtremal`: when `0 < q x' z`, the multiplicative
criterion is equivalent to `q x z / q x' z ∈ {exp (-α), 1, exp α}`. -/
theorem isDiscreteExtremal_iff_div {q : 𝒳 → 𝒵 → ℝ} {α : ℝ}
    (hq_nn : ∀ x z, 0 ≤ q x z) :
    IsDiscreteExtremal q α ↔
      ∀ (z : 𝒵) (x x' : 𝒳),
        (∀ u : 𝒳, q u z = 0) ∨
          (q x' z ≠ 0 ∧ q x z / q x' z ∈ ({Real.exp (-α), 1, Real.exp α} : Set ℝ)) := by
  refine forall₃_congr fun z x x' ↦ or_congr Iff.rfl ?_
  constructor
  · rintro ⟨hpos, hcases⟩
    refine ⟨hpos.ne', ?_⟩
    rcases hcases with h | h | h
    · left; rw [h, mul_div_cancel_right₀ _ hpos.ne']
    · right; left; rw [h, div_self hpos.ne']
    · right; right; simp [h, hpos.ne']
  · rintro ⟨hne, hmem⟩
    have hpos : 0 < q x' z := lt_of_le_of_ne (hq_nn x' z) hne.symm
    refine ⟨hpos, ?_⟩
    rcases hmem with h | h | h
    · left; calc q x z = (q x z / q x' z) * q x' z := (div_mul_cancel₀ _ hne).symm
        _ = Real.exp (-α) * q x' z := by rw [h]
    · right; left; exact (div_eq_one_iff_eq hne).mp h
    · right; right; calc q x z = (q x z / q x' z) * q x' z := (div_mul_cancel₀ _ hne).symm
        _ = Real.exp α * q x' z := by
            have h' : q x z / q x' z = Real.exp α := by simpa using h
            rw [h']

end DiscreteMechanisms

/-! ### Staircase Pattern Matrix (`def: staircase matrix`) -/

section StaircaseMatrix

/-- Binary dyadic digit `d_j(β) ∈ {false, true}` (`{0, 1}`) of `β ∈ {0, ..., 2^d - 1}`. -/
@[expose] def dyadicBit (d : ℕ) (β : Fin (2 ^ d)) (j : Fin d) : Bool :=
  β.1.testBit j.1

/-- Definitional unfolding of `dyadicBit`. -/
lemma dyadicBit_def (d : ℕ) (β : Fin (2 ^ d)) (j : Fin d) :
    dyadicBit d β j = β.1.testBit j.1 := rfl

/-- Reconstruction of `β` from its `d` dyadic bits: `β = ∑ j < d, d_j(β) 2^j`. -/
theorem sum_dyadicBit_mul_two_pow (d : ℕ) (β : Fin (2 ^ d)) :
    (∑ j : Fin d, (if dyadicBit d β j then 1 else 0) * 2 ^ j.1) = β.1 := by
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k,
      (if β.1.testBit j then 1 else 0) * 2 ^ j) = β.1 % 2 ^ k := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : β.1 % 2 ^ (k + 1) = (β.1 / 2 ^ k % 2) * 2 ^ k + β.1 % 2 ^ k := by
        have h1 : β.1 = 2 ^ k * (β.1 / 2 ^ k) + β.1 % 2 ^ k := (Nat.div_add_mod β.1 (2 ^ k)).symm
        have h2 : β.1 % 2 ^ (k + 1) =
            (2 ^ k * (β.1 / 2 ^ k) + β.1 % 2 ^ k) % (2 ^ k * 2) := by
          rw [← h1, pow_succ]
        rw [h2, mul_comm (2 ^ k) 2]
        have hmod : ∀ q r : ℕ, r < 2 ^ k → (2 ^ k * q + r) % (2 * 2 ^ k) = q % 2 * 2 ^ k + r := by
          intro q r hr
          rcases Nat.mod_two_eq_zero_or_one q with h0 | h1 <;>
            have hq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
          · rw [hq, h0, add_zero]
            have hmul : 2 ^ k * (2 * (q / 2)) + r = (2 * 2 ^ k) * (q / 2) + r := by ring
            rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hr (by omega))]
            simp
          · rw [hq, h1]
            have hmul : 2 ^ k * (2 * (q / 2) + 1) + r = (2 * 2 ^ k) * (q / 2) + (2 ^ k + r) := by
              ring
            rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp [add_comm]
        exact hmod (β.1 / 2 ^ k) (β.1 % 2 ^ k) (Nat.mod_lt _ (pow_pos (by norm_num) k))
      have hlt : β.1 / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases hbit : β.1 / 2 ^ k % 2 = 1
      · simp [hbit, hdiv, add_comm]
      · have h0 : β.1 / 2 ^ k % 2 = 0 := by omega
        simp [h0, hdiv, add_comm]
  have hsum_fin : (∑ j : Fin d, (if dyadicBit d β j then 1 else 0) * 2 ^ j.1) =
      ∑ j : Fin d, (if β.1.testBit j.1 then 1 else 0) * 2 ^ j.1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hb : β.1.testBit j.1 <;> simp [dyadicBit_def, hb]
  rw [hsum_fin,
    Fin.sum_univ_eq_sum_range (fun j ↦ (if β.1.testBit j then 1 else 0) * 2 ^ j) d,
    hsum d, Nat.mod_eq_of_lt β.2]

/-- The `β`-th staircase pattern vector `r_β ∈ {1, exp α}^d` (`def: staircase matrix`,
`eq : R matrix by slice`). -/
@[expose] noncomputable def staircaseVec (d : ℕ) (α : ℝ) (β : Fin (2 ^ d)) (j : Fin d) : ℝ :=
  if dyadicBit d β j then Real.exp α else 1

/-- Definitional equality for `staircaseVec`. -/
lemma staircaseVec_def (d : ℕ) (α : ℝ) (β : Fin (2 ^ d)) (j : Fin d) :
    staircaseVec d α β j = if dyadicBit d β j then Real.exp α else 1 := rfl

/-- The `d × 2^d` staircase pattern matrix `R` (`def: staircase matrix`). -/
@[expose] noncomputable def staircaseMatrix (d : ℕ) (α : ℝ) : Matrix (Fin d) (Fin (2 ^ d)) ℝ :=
  Matrix.of fun j β ↦ staircaseVec d α β j

/-- Entry lookup for `staircaseMatrix`. -/
@[simp]
lemma staircaseMatrix_apply (d : ℕ) (α : ℝ) (j : Fin d) (β : Fin (2 ^ d)) :
    staircaseMatrix d α j β = staircaseVec d α β j := rfl

/-- Level set `F⁺_β = { j | r_β(j) = exp α }` expressed via the dyadic
bit `dyadicBit d β j`. -/
@[expose] def staircasePosSet (d : ℕ) (β : Fin (2 ^ d)) : Set (Fin d) :=
  { j : Fin d | dyadicBit d β j = true }

/-- Complementary level set `F⁻_β = { j | dyadicBit d β j = false }`. -/
@[expose] def staircaseNegSet (d : ℕ) (β : Fin (2 ^ d)) : Set (Fin d) :=
  (staircasePosSet d β)ᶜ

@[simp]
lemma mem_staircasePosSet {d : ℕ} {β : Fin (2 ^ d)} {j : Fin d} :
    j ∈ staircasePosSet d β ↔ dyadicBit d β j = true := Iff.rfl

@[simp]
lemma mem_staircaseNegSet {d : ℕ} {β : Fin (2 ^ d)} {j : Fin d} :
    j ∈ staircaseNegSet d β ↔ dyadicBit d β j = false := by
  simp [staircaseNegSet, staircasePosSet]

/-- Indicator expansion `r_β(j) = 1 + (exp α - 1) * 1_{F⁺_β}(j)`. -/
theorem staircaseVec_eq_one_add (d : ℕ) (α : ℝ) (β : Fin (2 ^ d)) (j : Fin d) :
    staircaseVec d α β j =
      1 + (Real.exp α - 1) * (staircasePosSet d β).indicator (fun _ ↦ (1 : ℝ)) j := by
  rw [staircaseVec_def]
  by_cases hb : dyadicBit d β j = true
  · simp [hb, mem_staircasePosSet]
  · simp [hb, mem_staircasePosSet]

/-- Every entry of `staircaseVec d α` lies in `{1, exp α}` (`[1, exp α]` when `0 ≤ α`). -/
theorem staircaseVec_mem_pair (d : ℕ) (α : ℝ) (β : Fin (2 ^ d)) (j : Fin d) :
    staircaseVec d α β j = 1 ∨ staircaseVec d α β j = Real.exp α := by
  rw [staircaseVec_def]
  cases h : dyadicBit d β j <;> simp

/-- For `0 ≤ α`, `staircaseVec d α β j ∈ [1, exp α]`. -/
theorem staircaseVec_mem_Icc {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (β : Fin (2 ^ d)) (j : Fin d) :
    staircaseVec d α β j ∈ Set.Icc 1 (Real.exp α) := by
  rcases staircaseVec_mem_pair d α β j with h | h <;> rw [h]
  · exact ⟨le_rfl, Real.one_le_exp hα⟩
  · exact ⟨Real.one_le_exp hα, le_rfl⟩

/-- At `β = 0`, `r_0 = (1, ..., 1)` and `F⁺_0 = ∅` (`L625`, `L645`). -/
@[simp]
theorem staircaseVec_zero (d : ℕ) (α : ℝ) (j : Fin d) :
    staircaseVec d α 0 j = 1 := by
  simp [staircaseVec_def, dyadicBit_def]

@[simp]
theorem staircasePosSet_zero (d : ℕ) :
    staircasePosSet d 0 = ∅ := by
  ext j
  simp [mem_staircasePosSet, dyadicBit_def]

/-- At `β = 2^d - 1`, `r_{2^d - 1} = (exp α, ..., exp α)` and `F⁺_{2^d - 1} = univ`. -/
@[simp]
theorem staircaseVec_last (d : ℕ) (α : ℝ) (j : Fin d) :
    staircaseVec d α ⟨2 ^ d - 1, Nat.sub_lt (pow_pos (by norm_num) d) one_pos⟩ j =
      Real.exp α := by
  have hb : dyadicBit d ⟨2 ^ d - 1, Nat.sub_lt (pow_pos (by norm_num) d) one_pos⟩ j = true := by
    rw [dyadicBit_def, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ d - 1 = 2 ^ j.1 * (2 ^ (d - j.1) - 1) + (2 ^ j.1 - 1) := by
      have hj : j.1 ≤ d := j.2.le
      have h1 : 1 ≤ 2 ^ (d - j.1) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ j.1 := Nat.one_le_two_pow
      have hsub : 2 ^ j.1 * (2 ^ (d - j.1) - 1) = 2 ^ j.1 * 2 ^ (d - j.1) - 2 ^ j.1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hadd : 2 ^ d = 2 ^ j.1 * 2 ^ (d - j.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      have hle : 2 ^ j.1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hj
      omega
    have hdiv : (2 ^ d - 1) / 2 ^ j.1 = 2 ^ (d - j.1) - 1 := by
      rw [hpow, add_comm, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) j.1),
        Nat.div_eq_of_lt (Nat.sub_lt (pow_pos (by norm_num) j.1) one_pos), zero_add]
    have hd_sub : 1 ≤ d - j.1 := Nat.sub_pos_of_lt j.2
    have heven : 2 ∣ 2 ^ (d - j.1) := dvd_pow_self 2 (by omega)
    have hmod : (2 ^ (d - j.1) - 1) % 2 = 1 := by
      obtain ⟨m, hm⟩ := heven
      have hm1 : 1 ≤ m := by
        have hpos : 0 < 2 ^ (d - j.1) := Nat.one_le_two_pow
        omega
      rw [hm]
      omega
    simp [hdiv, hmod]
  simp [staircaseVec_def, hb]

@[simp]
theorem staircasePosSet_last (d : ℕ) :
    staircasePosSet d ⟨2 ^ d - 1, Nat.sub_lt (pow_pos (by norm_num) d) one_pos⟩ = Set.univ := by
  ext j
  have hv := staircaseVec_last d 1 j
  rw [staircaseVec_def] at hv
  by_cases hb : dyadicBit d ⟨2 ^ d - 1, Nat.sub_lt (pow_pos (by norm_num) d) one_pos⟩ j = true
  · simp [hb]
  · exfalso
    simp only [Bool.not_eq_true] at hb
    rw [hb] at hv
    exact (Real.one_lt_exp_iff.mpr one_pos).ne hv

/-- Bijection between column indices `β : Fin (2 ^ d)` and subsets `S : Set (Fin d)` via
`staircasePosSet d`. -/
theorem staircasePosSet_bijective (d : ℕ) :
    Function.Bijective (staircasePosSet d) := by
  refine ⟨fun β₁ β₂ h ↦ ?_, fun S ↦ ?_⟩
  · apply Fin.ext
    rw [← sum_dyadicBit_mul_two_pow d β₁, ← sum_dyadicBit_mul_two_pow d β₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : dyadicBit d β₁ j = dyadicBit d β₂ j := by
      have heq := congrArg (fun T : Set (Fin d) ↦ j ∈ T) h
      simpa only [mem_staircasePosSet, eq_iff_iff, Bool.coe_iff_coe] using heq
    rw [hj]
  · classical
    let F : Finset ℕ := (Finset.univ.filter fun j : Fin d ↦ j ∈ S).image (·.1)
    let n : ℕ := ∑ k ∈ F, 2 ^ k
    have hn_lt : n < 2 ^ d := by
      have hsub : F ⊆ Finset.range d := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr j.2
      calc n ≤ ∑ k ∈ Finset.range d, 2 ^ k :=
            Finset.sum_le_sum_of_subset hsub
        _ = 2 ^ d - 1 := by
            have := Nat.geomSum_eq (show 1 < 2 by norm_num) d
            simpa using this
        _ < 2 ^ d := Nat.sub_lt (pow_pos (by norm_num) d) one_pos
    refine ⟨⟨n, hn_lt⟩, ?_⟩
    ext j
    rw [mem_staircasePosSet, dyadicBit_def]
    change n.testBit j.1 = true ↔ j ∈ S
    rw [show n = ∑ k ∈ F, 2 ^ k from rfl, Nat.testBit_sum_two_pow]
    simp only [decide_eq_true_eq, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨j', hj', heq⟩ ↦ (Fin.ext heq) ▸ hj', fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- Canonical discrete `Equiv` between `Fin (2 ^ d)` and `Set (Fin d)` induced by
`staircasePosSet d`. -/
noncomputable def staircaseSubsetEquiv (d : ℕ) : Fin (2 ^ d) ≃ Set (Fin d) :=
  Equiv.ofBijective (staircasePosSet d) (staircasePosSet_bijective d)

@[simp]
lemma staircaseSubsetEquiv_apply (d : ℕ) (β : Fin (2 ^ d)) :
    staircaseSubsetEquiv d β = staircasePosSet d β := by
  rfl

/-- Any multiplicative scaling `q x β = ω β * r_β x` with `ω β ≥ 0` and row-sums `1` satisfies
`IsDiscreteExtremal q α`. -/
theorem isDiscreteExtremal_of_mul_staircaseVec {d : ℕ} {α : ℝ} {ω : Fin (2 ^ d) → ℝ}
    (hω : ∀ β, 0 ≤ ω β) :
    IsDiscreteExtremal (fun (x : Fin d) (β : Fin (2 ^ d)) ↦ ω β * staircaseVec d α β x) α := by
  intro β x x'
  rcases eq_or_lt_of_le (hω β) with h0 | hpos
  · left; intro u; simp [← h0]
  · right
    have hx' : 0 < ω β * staircaseVec d α β x' := by
      refine mul_pos hpos ?_
      rcases staircaseVec_mem_pair d α β x' with h | h <;> rw [h]
      · exact one_pos
      · exact Real.exp_pos α
    refine ⟨hx', ?_⟩
    change ω β * staircaseVec d α β x = Real.exp (-α) * (ω β * staircaseVec d α β x') ∨
        ω β * staircaseVec d α β x = ω β * staircaseVec d α β x' ∨
        ω β * staircaseVec d α β x = Real.exp α * (ω β * staircaseVec d α β x')
    rcases staircaseVec_mem_pair d α β x with h1 | h2 <;>
      rcases staircaseVec_mem_pair d α β x' with k1 | k2
    · right; left; rw [h1, k1]
    · left; rw [h1, k2, Real.exp_neg]; field_simp [(Real.exp_pos α).ne']
    · right; right; rw [h2, k1]; ring
    · right; left; rw [h2, k2]

end StaircaseMatrix

/-! ### Discrete Probability Measures, Kernels, and DQM Scores (`def: DQM`) -/

section DiscreteStatisticalModels

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]

/-- Canonical probability measure associated with a discrete distribution `p : 𝒳 → ℝ` on a finite
type `𝒳`. -/
@[expose] noncomputable def discretePMFMeasure (p : 𝒳 → ℝ) : Measure 𝒳 :=
  Measure.sum fun x : 𝒳 ↦ ENNReal.ofReal (p x) • Measure.dirac x

omit [MeasurableSingletonClass 𝒳] in
/-- Definitional equality for `discretePMFMeasure`. -/
lemma discretePMFMeasure_def (p : 𝒳 → ℝ) :
    discretePMFMeasure p = Measure.sum fun x : 𝒳 ↦ ENNReal.ofReal (p x) • Measure.dirac x := rfl

lemma discretePMFMeasure_apply [Countable 𝒳] (p : 𝒳 → ℝ) (s : Set 𝒳) :
    discretePMFMeasure p s = ∑' x : 𝒳, s.indicator (fun x ↦ ENNReal.ofReal (p x)) x := by
  rw [discretePMFMeasure_def, Measure.sum_apply_of_countable]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp [smul_eq_mul, Measure.dirac_apply_of_mem hx, hx]
  · simp [smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem hx]

@[simp]
lemma discretePMFMeasure_singleton [Finite 𝒳] (p : 𝒳 → ℝ) (x : 𝒳) :
    discretePMFMeasure p {x} = ENNReal.ofReal (p x) := by
  classical
  have := Fintype.ofFinite 𝒳
  rw [discretePMFMeasure_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma discretePMFMeasure_real_singleton [Finite 𝒳] (p : 𝒳 → ℝ) (x : 𝒳) :
    (discretePMFMeasure p).real {x} = p x ∨ p x < 0 := by
  by_cases hp : 0 ≤ p x
  · left; rw [measureReal_def, discretePMFMeasure_singleton, ENNReal.toReal_ofReal hp]
  · right; exact lt_of_not_ge hp

lemma discretePMFMeasure_real_singleton_of_nonneg [Finite 𝒳] {p : 𝒳 → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : 𝒳) :
    (discretePMFMeasure p).real {x} = p x := by
  rw [measureReal_def, discretePMFMeasure_singleton, ENNReal.toReal_ofReal (hp x)]

omit [MeasurableSingletonClass 𝒳] in
scoped instance discretePMFMeasure_isFiniteMeasure [Finite 𝒳] (p : 𝒳 → ℝ) :
    IsFiniteMeasure (discretePMFMeasure p) := by
  have := Fintype.ofFinite 𝒳
  refine ⟨?_⟩
  rw [discretePMFMeasure_def, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- If `p : 𝒳 → ℝ` is a probability distribution (`IsProbDist p`), `discretePMFMeasure p` is a
probability measure. -/
theorem isProbabilityMeasure_discretePMFMeasure [Fintype 𝒳] {p : 𝒳 → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (discretePMFMeasure p) := by
  refine ⟨?_⟩
  rw [discretePMFMeasure_apply, tsum_fintype]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp.nonneg x, hp.sum_eq_one, ENNReal.ofReal_one]

/-- Integration against `discretePMFMeasure p` evaluates as `∑ x, p x * f x` for nonnegative
`p`. -/
theorem integral_discretePMFMeasure [Fintype 𝒳] {p : 𝒳 → ℝ} (hp : ∀ x, 0 ≤ p x) (f : 𝒳 → ℝ) :
    ∫ x, f x ∂(discretePMFMeasure p) = ∑ x : 𝒳, p x * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, discretePMFMeasure_real_singleton_of_nonneg hp x]

/-- Any discrete Markov kernel `q : 𝒳 → 𝒵 → ℝ` defines a `ProbabilityTheory.Kernel 𝒳 𝒵`. -/
@[expose] noncomputable def discreteKernelToKernel [Finite 𝒳] [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ}
    (_hq : IsDiscreteMarkovKernel q) : Kernel 𝒳 𝒵 :=
  ⟨fun x ↦ discretePMFMeasure (q x), measurable_of_finite _⟩

omit [MeasurableSingletonClass 𝒵] in
lemma discreteKernelToKernel_apply [Finite 𝒳] [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ}
    (hq : IsDiscreteMarkovKernel q) (x : 𝒳) :
    discreteKernelToKernel hq x = discretePMFMeasure (q x) := rfl

omit [MeasurableSingletonClass 𝒵] in
scoped instance isMarkovKernel_discreteKernelToKernel [Finite 𝒳] [Fintype 𝒵] {q : 𝒳 → 𝒵 → ℝ}
    (hq : IsDiscreteMarkovKernel q) : IsMarkovKernel (discreteKernelToKernel hq) :=
  ⟨fun x ↦ isProbabilityMeasure_discretePMFMeasure (hq x)⟩

/-- Pushing `discretePMFMeasure p` through `discreteKernelToKernel hq` yields `discretePMFMeasure`
of the matrix-vector marginal `fun z ↦ ∑ x, p x * q x z`. -/
theorem bind_discreteKernelToKernel_eq [Fintype 𝒳] [Fintype 𝒵] {p : 𝒳 → ℝ}
    (hp : ∀ x, 0 ≤ p x) {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteMarkovKernel q) :
    discreteKernelToKernel hq ∘ₘ discretePMFMeasure p =
      discretePMFMeasure (fun z ↦ ∑ x : 𝒳, p x * q x z) := by
  classical
  ext s hs
  rw [Measure.bind_apply hs (discreteKernelToKernel hq).aemeasurable, lintegral_fintype]
  let S : Finset 𝒵 := Finset.univ.filter fun z : 𝒵 ↦ z ∈ s
  have hsum_ind : ∀ f : 𝒵 → ℝ≥0∞,
      (∑ z : 𝒵, s.indicator f z) = ∑ z ∈ S, f z := fun f ↦ by
    calc ∑ z : 𝒵, s.indicator f z
        = ∑ z : 𝒵, if z ∈ s then f z else 0 := Finset.sum_congr rfl fun z _ ↦
          Set.indicator_apply s f z
      _ = ∑ z ∈ S, f z := by rw [← Finset.sum_filter]
  have hrhs : discretePMFMeasure (fun z ↦ ∑ x : 𝒳, p x * q x z) s =
      ∑ z ∈ S, ENNReal.ofReal (∑ x : 𝒳, p x * q x z) := by
    rw [discretePMFMeasure_apply, tsum_fintype]
    exact hsum_ind _
  have hlhs : ∑ x : 𝒳, discreteKernelToKernel hq x s * discretePMFMeasure p {x} =
      ∑ z ∈ S, ENNReal.ofReal (∑ x : 𝒳, p x * q x z) := by
    have h_each : ∀ x : 𝒳, discreteKernelToKernel hq x s =
        ∑ z ∈ S, ENNReal.ofReal (q x z) := fun x ↦ by
      rw [discreteKernelToKernel_apply, discretePMFMeasure_apply, tsum_fintype]
      exact hsum_ind _
    simp_rw [discretePMFMeasure_singleton, h_each, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hp x) (hq.nonneg x z)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (hp x)]
  exact hlhs.trans hrhs.symm

/-- Scalar Fisher information formula when `HasScoreAt P θ₀ u` holds on `discretePMFMeasure p₀`
and `u` is represented by `s : 𝒳 → ℝ`. -/
theorem toReal_fisherInfo_discretePMFMeasure [Fintype 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) {θ₀ : ℝ} (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : InformationTheory.HasScoreAt P θ₀ u)
    (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s) :
    (InformationTheory.fisherInfo P θ₀).toReal = ∑ x : 𝒳, p₀ x * s x ^ 2 := by
  have hint1 : ∫ x, u x ^ 2 ∂(P θ₀) = ∫ x, s x ^ 2 ∂(P θ₀) :=
    integral_congr_ae (hu.mono fun x hx ↦ by dsimp only; rw [hx])
  calc (InformationTheory.fisherInfo P θ₀).toReal
      = ∫ x, u x ^ 2 ∂(P θ₀) := hP.toReal_fisherInfo_eq_integral_sq
    _ = ∫ x, s x ^ 2 ∂(P θ₀) := hint1
    _ = ∫ x, s x ^ 2 ∂(discretePMFMeasure p₀) := by rw [hPθ₀]
    _ = ∑ x : 𝒳, p₀ x * s x ^ 2 := integral_discretePMFMeasure hp₀ (fun x ↦ s x ^ 2)

end DiscreteStatisticalModels

/-! ### Continuous Domain, Weak-* Dual Hyperrectangle `C`, and Extreme Locus `E` -/

section ContinuousSetting

/-- Canonical domain Lebesgue measure on `𝒳 ⊆ ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
@[expose] noncomputable def domainMeasure {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict 𝒳

/-- Definitional equality for `domainMeasure`. -/
lemma domainMeasure_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    domainMeasure 𝒳 = (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict 𝒳 := rfl

scoped instance domainMeasure_sigmaFinite {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    SigmaFinite (domainMeasure 𝒳) := by
  rw [domainMeasure_def]
  infer_instance

/-- Canonical weak-* dual representation of `Lp ℝ ∞ (domainMeasure 𝒳)` via
`Lp.dualOneEquivSigmaFinite`. -/
noncomputable def toLpWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ ∞ (domainMeasure 𝒳) →ₗ[ℝ]
      WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) :=
  (StrongDual.toWeakDual (𝕜 := ℝ) (E := Lp ℝ 1 (domainMeasure 𝒳))).toLinearMap.comp
    (Lp.dualOneEquivSigmaFinite ℝ (domainMeasure 𝒳)).toLinearMap

/-- Recover the `L^∞(𝒳)` element associated with `r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
noncomputable def ofLpWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) →ₗ[ℝ]
      Lp ℝ ∞ (domainMeasure 𝒳) :=
  (Lp.dualOneEquivSigmaFinite ℝ (domainMeasure 𝒳)).symm.toLinearMap.comp
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := Lp ℝ 1 (domainMeasure 𝒳))).toLinearMap

@[simp]
lemma ofLpWeakDual_toLpWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ ∞ (domainMeasure 𝒳)) :
    ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 f) = f :=
  (Lp.dualOneEquivSigmaFinite ℝ (domainMeasure 𝒳)).symm_apply_apply f

@[simp]
lemma toLpWeakDual_ofLpWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    toLpWeakDual 𝒳 (ofLpWeakDual 𝒳 r) = r := by
  apply DFunLike.coe_injective
  funext φ
  exact congrArg (fun ψ : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) ↦ ψ φ)
    ((Lp.dualOneEquivSigmaFinite ℝ (domainMeasure 𝒳)).apply_symm_apply
      (WeakDual.toStrongDual r))

/-- Exact pairing identity `r φ = ∫ x, (ofLpWeakDual 𝒳 r x) * φ x ∂(domainMeasure 𝒳)`. -/
theorem weakDual_apply_eq_integral {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (φ : Lp ℝ 1 (domainMeasure 𝒳)) :
    r φ = ∫ x, ofLpWeakDual 𝒳 r x * φ x ∂(domainMeasure 𝒳) :=
  (Lp.integral_dualOneEquivSigmaFinite_symm_mul (WeakDual.toStrongDual r) φ).symm

/-- Weak-* closed ball `B̂ = B_{‖·‖_∞}(0, exp α)` inside `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
@[expose] noncomputable def closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Set (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    (Real.exp α)

/-- Weak-* compact convex set `C = { v ∈ L^∞(𝒳) | 1 ≤ v(x) ≤ exp α a.e. }`. -/
@[expose] noncomputable def hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Set (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :=
  { r | ∀ᵐ x ∂(domainMeasure 𝒳),
    1 ≤ ofLpWeakDual 𝒳 r x ∧ ofLpWeakDual 𝒳 r x ≤ Real.exp α }

/-- Extreme locus `ℰ = { r ∈ C | r(x) ∈ {1, exp α} a.e. }` (Section 4, L1019). -/
@[expose] noncomputable def extremalSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Set (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :=
  { r ∈ hyperrectSet 𝒳 α | ∀ᵐ x ∂(domainMeasure 𝒳),
    ofLpWeakDual 𝒳 r x = 1 ∨ ofLpWeakDual 𝒳 r x = Real.exp α }

/-- Level set `F⁺_r = { x ∈ 𝒳 | (ofLpWeakDual 𝒳 r) x = exp α }` (Section 4, L1023). -/
noncomputable def contPosLevelSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ 𝒳 | ofLpWeakDual 𝒳 r x = Real.exp α }

lemma closedBallSet_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    closedBallSet 𝒳 α = WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (Real.exp α) := rfl

lemma hyperrectSet_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    hyperrectSet 𝒳 α = { r | ∀ᵐ x ∂(domainMeasure 𝒳),
      1 ≤ ofLpWeakDual 𝒳 r x ∧ ofLpWeakDual 𝒳 r x ≤ Real.exp α } := rfl

lemma extremalSet_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    extremalSet 𝒳 α = { r ∈ hyperrectSet 𝒳 α | ∀ᵐ x ∂(domainMeasure 𝒳),
      ofLpWeakDual 𝒳 r x = 1 ∨ ofLpWeakDual 𝒳 r x = Real.exp α } := rfl

lemma mem_hyperrectSet_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} :
    r ∈ hyperrectSet 𝒳 α ↔ ∀ᵐ x ∂(domainMeasure 𝒳),
      1 ≤ ofLpWeakDual 𝒳 r x ∧ ofLpWeakDual 𝒳 r x ≤ Real.exp α := Iff.rfl

lemma mem_extremalSet_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} :
    r ∈ extremalSet 𝒳 α ↔ r ∈ hyperrectSet 𝒳 α ∧ ∀ᵐ x ∂(domainMeasure 𝒳),
      ofLpWeakDual 𝒳 r x = 1 ∨ ofLpWeakDual 𝒳 r x = Real.exp α := Iff.rfl

lemma mem_closedBallSet_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} :
    r ∈ closedBallSet 𝒳 α ↔ ∀ᵐ x ∂(domainMeasure 𝒳), |ofLpWeakDual 𝒳 r x| ≤ Real.exp α := by
  rw [closedBallSet_def, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖WeakDual.toStrongDual r‖ = ‖ofLpWeakDual 𝒳 r‖ := by
    exact ((Lp.dualOneEquivSigmaFinite ℝ (domainMeasure 𝒳)).symm.norm_map
      (WeakDual.toStrongDual r)).symm
  rw [hnorm]
  constructor
  · intro h
    filter_upwards [Lp.ae_norm_le_norm_top (ofLpWeakDual 𝒳 r)] with x hx
    rw [Real.norm_eq_abs] at hx
    exact hx.trans h
  · intro h
    refine Lp.norm_top_le_of_ae_bound (Real.exp_pos α).le ?_
    filter_upwards [h] with x hx
    rwa [Real.norm_eq_abs]

lemma hyperrectSet_subset_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hα : 0 ≤ α) :
    hyperrectSet 𝒳 α ⊆ closedBallSet 𝒳 α := by
  intro r hr
  rw [mem_closedBallSet_iff]
  filter_upwards [hr] with x hx
  have hexp : 1 ≤ Real.exp α := Real.one_le_exp hα
  exact abs_le.mpr ⟨by linarith, hx.2⟩

lemma extremalSet_subset_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    extremalSet 𝒳 α ⊆ hyperrectSet 𝒳 α :=
  fun _ hr ↦ hr.1

lemma measurableSet_contPosLevelSet {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (α : ℝ) :
    MeasurableSet (contPosLevelSet 𝒳 r α) :=
  h𝒳.inter ((ofLpWeakDual 𝒳 r).1.measurable (measurableSet_singleton _))

/-- Indicator formula `r(x) = 1 + (exp α - 1) 1_{F⁺_r}(x)` a.e. on `domainMeasure 𝒳`. -/
theorem ae_eq_one_add_indicator_of_mem_extremalSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ extremalSet 𝒳 α) :
    (ofLpWeakDual 𝒳 r : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
      fun x ↦ 1 + (Real.exp α - 1) * (contPosLevelSet 𝒳 r α).indicator (fun _ ↦ (1 : ℝ)) x := by
  filter_upwards [hr.2, ae_restrict_mem h𝒳] with x hx hx𝒳
  by_cases hval : ofLpWeakDual 𝒳 r x = Real.exp α
  · have hmem : x ∈ contPosLevelSet 𝒳 r α := ⟨hx𝒳, hval⟩
    simp [hval, Set.indicator_of_mem hmem]
  · have h1 : ofLpWeakDual 𝒳 r x = 1 := hx.resolve_right hval
    have hnot : x ∉ contPosLevelSet 𝒳 r α := fun hm ↦ hval hm.2
    simp [h1, Set.indicator_of_notMem hnot]

/-- A continuous-domain `α`-LDP randomization mechanism `q : E → 𝒵 → ℝ` from an open subset
`𝒳 ⊆ ℝ^d` to a countable output space `𝒵` (`L995-1000`). -/
@[expose] def IsContAlphaLDP {d : ℕ} {𝒵 : Type*} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (α : ℝ) : Prop :=
  (∀ x z, 0 ≤ q x z) ∧
  (∀ z : 𝒵, Measurable fun x ↦ q x z) ∧
  (∀ᵐ x ∂(domainMeasure 𝒳), ∑' z : 𝒵, q x z = 1) ∧
  (∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ x' ∂(domainMeasure 𝒳),
    q x z ≤ Real.exp α * q x' z)

lemma isContAlphaLDP_def {d : ℕ} {𝒵 : Type*} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (α : ℝ) :
    IsContAlphaLDP 𝒳 q α =
      ((∀ x z, 0 ≤ q x z) ∧
       (∀ z : 𝒵, Measurable fun x ↦ q x z) ∧
       (∀ᵐ x ∂(domainMeasure 𝒳), ∑' z : 𝒵, q x z = 1) ∧
       (∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ x' ∂(domainMeasure 𝒳),
         q x z ≤ Real.exp α * q x' z)) := rfl

end ContinuousSetting

end Papers.arxiv_2507_21769
