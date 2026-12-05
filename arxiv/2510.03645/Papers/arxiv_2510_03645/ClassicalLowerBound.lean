module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Papers.arxiv_2510_03645.Defs
public import Papers.arxiv_2510_03645.HardnessAmplification
public import Papers.arxiv_2510_03645.OracleCircuitCounting
public import Papers.arxiv_2510_03645.PairwiseExtraction
public import Papers.arxiv_2510_03645.YZCode

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Sampling Lower Bound against Subexponential-Size Oracle Circuits

This module formalizes Section 5.2 (`HittingProof.tex:581-668`) of Blanc–Koch–Lange–Strassle–Tan
(`arXiv:2510.03645`), proving Claim `claim:set-is-big` and Theorem `thm:classical-lb-hitting`
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_03645.yzBlockBits`, `Papers.arxiv_2510_03645.yzSymBits`,
  `Papers.arxiv_2510_03645.yzOutBits`: explicit bit widths for blocks, oracle symbols, and
  codewords of `yzCode n`.
* `Papers.arxiv_2510_03645.yzSymEnc`, `Papers.arxiv_2510_03645.yzCodewordEquiv`: injective
  Boolean oracle symbol encoding and bijective codeword bitstring encoding.
* `Papers.arxiv_2510_03645.yzClassicalSizeBound`: subexponential circuit-size threshold
  `2 ^ (n / (256 * yzFieldDeg n) / 100)`.

## Main results

* `Papers.arxiv_2510_03645.prob_nullCodewords_small_le`: general Chebyshev bound for Claim
  `claim:set-is-big` (`HittingProof.tex:585-639`).
* `Papers.arxiv_2510_03645.yzCode_set_is_big`: Claim `claim:set-is-big` specialized to `yzCode n`,
  showing `|C_O| ≥ 2 ^ (n / 64)` with probability at least `1 - 2 ^ (-n)`.
* `Papers.arxiv_2510_03645.classical_lower_bound_hitting`: Theorem `thm:classical-lb-hitting`
  (`HittingProof.tex:479-482`), showing that for every `n ≥ 2 ^ 30`, with probability at least
  `1 - 2 / 2 ^ n` over a uniform random Boolean oracle `O_bool : BitString (yzSymBits n) → Bool`,
  `|C_O| ≥ 2 ^ (n / 64)` and no classical oracle circuit of size at most `yzClassicalSizeBound n`
  (with any number of random input bits `l : ℕ`) samples a distribution within TV distance
  `1 - 2 ^ (-(n / 128))` of the encoded `Unif(C_O)`.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability InformationTheory
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Claim `claim:set-is-big` (`HittingProof.tex:585-639`) -/

section SetIsBig

private theorem card_codewordSymbols_eq {n : ℕ} {β : Type*} [DecidableEq β]
    (c : Fin n → β) :
    (codewordSymbols c).card = n := by
  have heq : codewordSymbols c =
      Finset.univ.image (fun i : Fin n => (⟨i, c i⟩ : Sigma fun _ : Fin n => β)) := by
    ext s
    simp [mem_codewordSymbols]
  have hinj : Function.Injective (fun i : Fin n => (⟨i, c i⟩ : Sigma fun _ : Fin n => β)) :=
    fun _ _ h => congrArg Sigma.fst h
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem card_union_codewordSymbols {n : ℕ} {β : Type*} [AddCommGroup β] [DecidableEq β]
    (c₁ c₂ : Fin n → β) :
    (codewordSymbols c₁ ∪ codewordSymbols c₂).card =
      n + (Finset.univ.filter fun i : Fin n => (c₁ - c₂) i ≠ 0).card := by
  classical
  have hinter : (codewordSymbols c₁ ∩ codewordSymbols c₂).card =
      (Finset.univ.filter fun i : Fin n => c₁ i = c₂ i).card := by
    refine Finset.card_bij (fun s _ => s.1) (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h1 => ?_)
      (fun i hi => ?_)
    · rcases Finset.mem_inter.mp hs with ⟨h1, h2⟩
      obtain ⟨i₁, hi₁⟩ := mem_codewordSymbols.mp h1
      obtain ⟨i₂, hi₂⟩ := mem_codewordSymbols.mp h2
      have hsame : (⟨i₁, c₁ i₁⟩ : Sigma fun _ : Fin n => β) = ⟨i₂, c₂ i₂⟩ := hi₁.trans hi₂.symm
      have hi_eq : i₁ = i₂ := congrArg Sigma.fst hsame
      subst hi_eq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : c₁ i₁ = c₂ i₁ := eq_of_heq (Sigma.mk.inj hsame).2
      have hs1 : s.1 = i₁ := congrArg Sigma.fst hi₁.symm
      rw [hs1]
      exact hval
    · obtain ⟨i₁, hi₁⟩ := mem_codewordSymbols.mp (Finset.mem_inter.mp hs₁).1
      obtain ⟨i₂, hi₂⟩ := mem_codewordSymbols.mp (Finset.mem_inter.mp hs₂).1
      have h12 : i₁ = i₂ := by
        have a : i₁ = s₁.1 := congrArg Sigma.fst hi₁
        have b : i₂ = s₂.1 := congrArg Sigma.fst hi₂
        omega
      rw [← hi₁, ← hi₂, h12]
    · refine ⟨⟨i, c₁ i⟩, ?_, rfl⟩
      rw [Finset.mem_inter, mem_codewordSymbols, mem_codewordSymbols]
      exact ⟨⟨i, rfl⟩, ⟨i, by rw [(Finset.mem_filter.mp hi).2]⟩⟩
  have hsum := Finset.card_union_add_card_inter (codewordSymbols c₁) (codewordSymbols c₂)
  rw [card_codewordSymbols_eq c₁, card_codewordSymbols_eq c₂, hinter] at hsum
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n => c₁ i = c₂ i)
  rw [Finset.card_univ, Fintype.card_fin] at hcomp
  have hdiff : (Finset.univ.filter fun i : Fin n => (c₁ - c₂) i ≠ 0) =
      Finset.univ.filter fun i : Fin n => ¬c₁ i = c₂ i := by
    ext i
    simp [Pi.sub_apply, sub_ne_zero]
  rw [hdiff]
  omega

private theorem unifProb_mem_nullCodewords {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {C : Finset (Fin n → β)} {c : Fin n → β} (hc : c ∈ C) :
    unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool => c ∈ nullCodewords C O) =
      ((2 : ℝ) ^ n)⁻¹ := by
  classical
  have hcongr : unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool => c ∈ nullCodewords C O) =
      unifProb (ConsistentWith (codewordSymbols c) (fun _ => false)) := by
    refine unifProb_congr fun O => ?_
    rw [mem_nullCodewords]
    constructor
    · rintro ⟨_, h⟩ ⟨s, hs⟩
      obtain ⟨i, rfl⟩ := mem_codewordSymbols.mp hs
      exact h i
    · intro h
      exact ⟨hc, fun i => h ⟨⟨i, c i⟩, mem_codewordSymbols.mpr ⟨i, rfl⟩⟩⟩
  rw [hcongr, unifProb_consistentWith, card_codewordSymbols_eq, inv_pow]

private theorem unifProb_mem_nullCodewords_and {n : ℕ} {β : Type*}
    [AddCommGroup β] [Fintype β] [DecidableEq β]
    {C : Finset (Fin n → β)} {c₁ c₂ : Fin n → β} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
        c₁ ∈ nullCodewords C O ∧ c₂ ∈ nullCodewords C O) =
      ((2 : ℝ) ^ (n + (Finset.univ.filter fun i : Fin n => (c₁ - c₂) i ≠ 0).card))⁻¹ := by
  classical
  have hcongr : unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
        c₁ ∈ nullCodewords C O ∧ c₂ ∈ nullCodewords C O) =
      unifProb (ConsistentWith (codewordSymbols c₁ ∪ codewordSymbols c₂) (fun _ => false)) := by
    refine unifProb_congr fun O => ?_
    rw [mem_nullCodewords, mem_nullCodewords]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ⟨s, hs⟩
      rcases Finset.mem_union.mp hs with hs1 | hs2
      · obtain ⟨i, rfl⟩ := mem_codewordSymbols.mp hs1
        exact h1 i
      · obtain ⟨i, rfl⟩ := mem_codewordSymbols.mp hs2
        exact h2 i
    · intro h
      refine ⟨⟨hc₁, fun i => h ⟨⟨i, c₁ i⟩, Finset.mem_union_left _ ?_⟩⟩,
        ⟨hc₂, fun i => h ⟨⟨i, c₂ i⟩, Finset.mem_union_right _ ?_⟩⟩⟩ <;>
      exact mem_codewordSymbols.mpr ⟨i, rfl⟩
  rw [hcongr, unifProb_consistentWith, card_union_codewordSymbols, inv_pow]

private theorem geom_sum_real_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, r ^ l ≤ (1 - r)⁻¹ := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ l ∈ Finset.range n, r ^ l = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle : (1 - r) * ∑ l ∈ Finset.range n, r ^ l ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hr0 n]
  calc ∑ l ∈ Finset.range n, r ^ l
      = (1 - r)⁻¹ * ((1 - r) * ∑ l ∈ Finset.range n, r ^ l) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1r_pos.ne', one_mul]
    _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1r_pos.le)
    _ = (1 - r)⁻¹ := mul_one _

/-- **Claim `claim:set-is-big` (general linear-code Chebyshev bound)**
(`HittingProof.tex:585-639`): for any additive subgroup `C` of `Fin n → β` satisfying the weight
bound `Pr[hw(c) = n - l] ≤ (n / S₀)^l` for all `l < n` with `2 n < S₀`,
`Pr[|C_O| < |C| * 2^{-n} / 2] ≤ 4 / (|C| * 2^{-n}) + 8 n / (S₀ - 2 n)`. -/
theorem prob_nullCodewords_small_le {n : ℕ} {β : Type*}
    [AddCommGroup β] [Fintype β] [DecidableEq β]
    (C : Finset (Fin n → β)) (h0 : (0 : Fin n → β) ∈ C)
    (hsub : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ - c₂ ∈ C)
    (S₀ : ℝ) (hS₀ : 2 * (n : ℝ) < S₀)
    (hhw : ∀ l < n,
      (((C.filter fun c => (Finset.univ.filter fun i : Fin n => c i ≠ 0).card = n - l).card : ℝ) /
          (C.card : ℝ)) ≤ ((n : ℝ) / S₀) ^ l) :
    unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
        ((nullCodewords C O).card : ℝ) < (C.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ / 2) ≤
      4 / ((C.card : ℝ) * ((2 : ℝ) ^ n)⁻¹) + 8 * (n : ℝ) / (S₀ - 2 * (n : ℝ)) := by
  classical
  let Ω := Sigma (fun _ : Fin n => β) → Bool
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let Z : Ω → ℝ := fun O => ((nullCodewords C O).card : ℝ)
  set μ : ℝ := (C.card : ℝ) * ((2 : ℝ) ^ n)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hZ_sum : ∀ O : Ω, Z O = ∑ c ∈ C, if c ∈ nullCodewords C O then (1 : ℝ) else 0 := by
    intro O
    have hfilt : C.filter (fun c => c ∈ nullCodewords C O) = nullCodewords C O := by
      ext c
      simp only [Finset.mem_filter, mem_nullCodewords]
      tauto
    simp only [Z, Finset.sum_boole, hfilt]
  -- First moment: `𝔼[Z] = μ`.
  have hEZ : (∑ O : Ω, Z O) / (Fintype.card Ω : ℝ) = μ := by
    simp_rw [hZ_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ c ∈ C,
        (∑ O : Ω, if c ∈ nullCodewords C O then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) =
          ((2 : ℝ) ^ n)⁻¹ := by
      intro c hc
      have h := unifProb_mem_nullCodewords hc
      rw [unifProb_eq] at h
      simpa [Ω, Finset.sum_boole] using h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  -- Second moment: `𝔼[Z^2] ≤ μ + μ^2 * (1 + 2 n / (S₀ - 2 n))`.
  let hw : (Fin n → β) → ℕ := fun c => (Finset.univ.filter fun i : Fin n => c i ≠ 0).card
  have hEZ2 : (∑ O : Ω, (Z O) ^ 2) / (Fintype.card Ω : ℝ) ≤
      μ + μ ^ 2 * (1 + 2 * (n : ℝ) / (S₀ - 2 * (n : ℝ))) := by
    have hZ2_sum : ∀ O : Ω, (Z O) ^ 2 =
        ∑ c₁ ∈ C, ∑ c₂ ∈ C,
          if c₁ ∈ nullCodewords C O ∧ c₂ ∈ nullCodewords C O then (1 : ℝ) else 0 := by
      intro O
      rw [sq, hZ_sum O, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      by_cases h1 : c₁ ∈ nullCodewords C O <;> by_cases h2 : c₂ ∈ nullCodewords C O <;>
        simp [h1, h2]
    have hexact : (∑ O : Ω, (Z O) ^ 2) / (Fintype.card Ω : ℝ) =
        ∑ c₁ ∈ C, ∑ c₂ ∈ C, ((2 : ℝ) ^ (n + hw (c₁ - c₂)))⁻¹ := by
      simp_rw [hZ2_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      have h := unifProb_mem_nullCodewords_and hc₁ hc₂
      rw [unifProb_eq] at h
      simpa [Ω, hw, Finset.sum_boole] using h
    rw [hexact]
    have hshift : ∀ c₁ ∈ C,
        ∑ c₂ ∈ C, ((2 : ℝ) ^ (n + hw (c₁ - c₂)))⁻¹ = ∑ d ∈ C, ((2 : ℝ) ^ (n + hw d))⁻¹ := by
      intro c₁ hc₁
      refine Finset.sum_bij (fun c₂ _ => c₁ - c₂) (fun c₂ hc₂ => hsub c₁ hc₁ c₂ hc₂)
        (fun a _ b _ hab => by
          have : c₁ - (c₁ - a) = c₁ - (c₁ - b) := congrArg (c₁ - ·) hab
          simpa using this)
        (fun d hd => ⟨c₁ - d, hsub c₁ hc₁ d hd, by simp⟩) (fun _ _ => rfl)
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
    have hsplit : ∑ d ∈ C, ((2 : ℝ) ^ (n + hw d))⁻¹ =
        ((2 : ℝ) ^ n)⁻¹ +
          ∑ l ∈ Finset.range n,
            ((C.filter fun d => hw d = n - l).card : ℝ) * ((2 : ℝ) ^ (n + (n - l)))⁻¹ := by
      have h0_hw : hw (0 : Fin n → β) = 0 := by simp [hw]
      rw [← Finset.add_sum_erase C (fun d => ((2 : ℝ) ^ (n + hw d))⁻¹) h0, h0_hw, add_zero]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to (s := C.erase 0) (t := Finset.range n)
        (g := fun d => n - hw d) (f := fun d => ((2 : ℝ) ^ (n + hw d))⁻¹) (fun d hd => by
          rw [Finset.mem_range]
          have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
          have hpos : 0 < hw d := by
            have hex : ∃ i : Fin n, d i ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hd0 (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          have hle : hw d ≤ n := by
            simpa [hw] using
              Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => d i ≠ 0)
          omega)
      rw [← hfib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl_lt : l < n := Finset.mem_range.mp hl
      have hset :
          (C.erase 0).filter (fun d => n - hw d = l) = C.filter (fun d => hw d = n - l) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hdC⟩, heq⟩
          have hle : hw d ≤ n := by
            simpa [hw] using
              Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => d i ≠ 0)
          exact ⟨hdC, by omega⟩
        · rintro ⟨hdC, heq⟩
          refine ⟨⟨fun hd0 => ?_, hdC⟩, by omega⟩
          rw [hd0, h0_hw] at heq
          omega
      rw [hset]
      have hconst : ∑ d ∈ C.filter (fun d => hw d = n - l), ((2 : ℝ) ^ (n + hw d))⁻¹ =
          ∑ _d ∈ C.filter (fun d => hw d = n - l), ((2 : ℝ) ^ (n + (n - l)))⁻¹ :=
        Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, mul_add]
    have hS₀_pos : 0 < S₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr_nonneg : 0 ≤ 2 * (n : ℝ) / S₀ := by positivity
    have hr_lt : 2 * (n : ℝ) / S₀ < 1 := (div_lt_one hS₀_pos).mpr hS₀
    have hgeom := geom_sum_real_le hr_nonneg hr_lt n
    have hinv_eq : (1 - 2 * (n : ℝ) / S₀)⁻¹ = 1 + 2 * (n : ℝ) / (S₀ - 2 * (n : ℝ)) := by
      have hne1 : S₀ ≠ 0 := hS₀_pos.ne'
      have hne2 : S₀ - 2 * (n : ℝ) ≠ 0 := (sub_pos.mpr hS₀).ne'
      field_simp
      ring
    rw [hinv_eq] at hgeom
    have hterm_le : ∀ l ∈ Finset.range n,
        (C.card : ℝ) * (((C.filter fun d => hw d = n - l).card : ℝ) *
          ((2 : ℝ) ^ (n + (n - l)))⁻¹) ≤
        μ ^ 2 * (2 * (n : ℝ) / S₀) ^ l := by
      intro l hl
      have hl_lt : l < n := Finset.mem_range.mp hl
      have hpow_eq : ((2 : ℝ) ^ (n + (n - l)))⁻¹ =
          ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ l := by
        have h2n : (2 : ℝ) ^ (n + (n - l)) * (2 : ℝ) ^ l = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hne1 : (2 : ℝ) ^ (n + (n - l)) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hne1, hne2]
        linarith
      have hbound : ((C.filter fun d => hw d = n - l).card : ℝ) ≤
          (C.card : ℝ) * ((n : ℝ) / S₀) ^ l := by
        have h1 := hhw l hl_lt
        rwa [div_le_iff₀ hC_pos, mul_comm] at h1
      calc (C.card : ℝ) * (((C.filter fun d => hw d = n - l).card : ℝ) *
              ((2 : ℝ) ^ (n + (n - l)))⁻¹)
          = (C.card : ℝ) * ((C.filter fun d => hw d = n - l).card : ℝ) *
              (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ l) := by rw [hpow_eq]; ring
        _ ≤ (C.card : ℝ) * ((C.card : ℝ) * ((n : ℝ) / S₀) ^ l) *
              (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ l) := by gcongr
        _ = μ ^ 2 * (2 * (n : ℝ) / S₀) ^ l := by
            have h2div : (2 * (n : ℝ) / S₀) ^ l = (2 : ℝ) ^ l * ((n : ℝ) / S₀) ^ l := by
              rw [mul_div_assoc, mul_pow]
            rw [h2div]
            ring
    have htail_le :
        (C.card : ℝ) * ∑ l ∈ Finset.range n,
            ((C.filter fun d => hw d = n - l).card : ℝ) * ((2 : ℝ) ^ (n + (n - l)))⁻¹ ≤
          μ ^ 2 * (1 + 2 * (n : ℝ) / (S₀ - 2 * (n : ℝ))) := by
      rw [Finset.mul_sum]
      calc ∑ l ∈ Finset.range n,
              (C.card : ℝ) * (((C.filter fun d => hw d = n - l).card : ℝ) *
                ((2 : ℝ) ^ (n + (n - l)))⁻¹)
          ≤ ∑ l ∈ Finset.range n, μ ^ 2 * (2 * (n : ℝ) / S₀) ^ l :=
            Finset.sum_le_sum hterm_le
        _ = μ ^ 2 * ∑ l ∈ Finset.range n, (2 * (n : ℝ) / S₀) ^ l := by rw [← Finset.mul_sum]
        _ ≤ μ ^ 2 * (1 + 2 * (n : ℝ) / (S₀ - 2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hgeom (sq_nonneg μ)
    linarith
  have hvar : (∑ O : Ω, (Z O - μ) ^ 2) / (Fintype.card Ω : ℝ) ≤
      μ + μ ^ 2 * (2 * (n : ℝ) / (S₀ - 2 * (n : ℝ))) := by
    have hexpand : (∑ O : Ω, (Z O - μ) ^ 2) / (Fintype.card Ω : ℝ) =
        (∑ O : Ω, (Z O) ^ 2) / (Fintype.card Ω : ℝ) - μ ^ 2 := by
      have h1 : ∑ O : Ω, (Z O - μ) ^ 2 =
          (∑ O : Ω, (Z O) ^ 2) - 2 * μ * (∑ O : Ω, Z O) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
        have hsq : ∀ O : Ω, (Z O - μ) ^ 2 = (Z O) ^ 2 - 2 * μ * Z O + μ ^ 2 := fun O => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [h1]
      have hsumZ : ∑ O : Ω, Z O = (Fintype.card Ω : ℝ) * μ := by
        have := hEZ
        rwa [div_eq_iff hΩ_pos.ne', mul_comm] at this
      rw [hsumZ]
      field_simp [hΩ_pos.ne']
      ring
    rw [hexpand]
    linarith
  have hmarkov : (μ / 2) ^ 2 * unifProb (fun O : Ω => Z O < μ / 2) ≤
      (∑ O : Ω, (Z O - μ) ^ 2) / (Fintype.card Ω : ℝ) := by
    rw [unifProb_eq, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
    calc (μ / 2) ^ 2 * ((Finset.univ.filter fun O : Ω => Z O < μ / 2).card : ℝ)
        = ∑ _O ∈ Finset.univ.filter fun O : Ω => Z O < μ / 2, (μ / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ O ∈ Finset.univ.filter fun O : Ω => Z O < μ / 2, (Z O - μ) ^ 2 := by
          refine Finset.sum_le_sum fun O hO => ?_
          have hlt : Z O < μ / 2 := (Finset.mem_filter.mp hO).2
          have hle : μ / 2 ≤ μ - Z O := by linarith
          nlinarith
      _ ≤ ∑ O : Ω, (Z O - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun O => sq_nonneg _
  have hcheb : unifProb (fun O : Ω => Z O < μ / 2) ≤
      (μ + μ ^ 2 * (2 * (n : ℝ) / (S₀ - 2 * (n : ℝ)))) / (μ / 2) ^ 2 := by
    rw [le_div_iff₀' (by positivity : (0 : ℝ) < (μ / 2) ^ 2)]
    exact hmarkov.trans hvar
  have hrhs_eq : (μ + μ ^ 2 * (2 * (n : ℝ) / (S₀ - 2 * (n : ℝ)))) / (μ / 2) ^ 2 =
      4 / μ + 8 * (n : ℝ) / (S₀ - 2 * (n : ℝ)) := by
    have hμne : μ ≠ 0 := hμ_pos.ne'
    have hSne : S₀ - 2 * (n : ℝ) ≠ 0 := (sub_pos.mpr hS₀).ne'
    field_simp [hμne, hSne]
    ring
  exact hcheb.trans_eq hrhs_eq

/-- **Claim `claim:set-is-big` specialized to `yzCode n`** (`HittingProof.tex:585-639`):
for every `n ≥ 1`, `Pr[|C_O| < 2 ^ (n / 64)] ≤ 2 ^ (-n)`. -/
theorem yzCode_set_is_big {n : ℕ} (hn : 1 ≤ n) :
    unifProb (fun O : Sigma (fun _ : Fin n => Fin (yzFolding n) →
          Cslib.BinaryField (yzFieldDeg n)) → Bool =>
        (nullCodewords (yzCode n) O).card < 2 ^ (n / 64)) ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  classical
  let β := Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)
  let S₀ : ℝ := ((2 ^ yzFieldDeg n : ℕ) : ℝ) ^ yzFolding n
  have h2w : 4 ≤ 2 ^ yzFieldDeg n := by
    have := yzFieldDeg_ge_two n
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ yzFieldDeg n := Nat.pow_le_pow_right (by norm_num) this
  have hS₀_ge_nat : 2 ^ (64 * n) ≤ (2 ^ yzFieldDeg n) ^ yzFolding n := by
    calc 2 ^ (64 * n) = 2 ^ (2 * (32 * n)) := by congr 1; ring
      _ = (2 ^ 2) ^ (32 * n) := pow_mul 2 2 (32 * n)
      _ = 4 ^ yzFolding n := by rw [yzFolding_eq]; norm_num
      _ ≤ (2 ^ yzFieldDeg n) ^ yzFolding n := Nat.pow_le_pow_left h2w _
  have hS₀_ge : (2 : ℝ) ^ (64 * n) ≤ S₀ := by
    have hcast : ((2 ^ (64 * n) : ℕ) : ℝ) ≤ (((2 ^ yzFieldDeg n) ^ yzFolding n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hS₀_ge_nat
    simpa [S₀] using hcast
  have h2n_lt : 2 * (n : ℝ) < (2 : ℝ) ^ (64 * n) / 2 := by
    have hnat : 4 * n < 2 ^ (64 * n) := by
      have h1 : 4 * n < 2 ^ (4 * n) := Nat.lt_two_pow_self
      exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hr : (4 * n : ℝ) < (2 : ℝ) ^ (64 * n) := by exact_mod_cast hnat
    linarith
  have hS₀_gt : 2 * (n : ℝ) < S₀ := by linarith
  have hcheb := prob_nullCodewords_small_le (yzCode n) (zero_mem_yzCode n)
    (fun _ h1 _ h2 => sub_mem_yzCode h1 h2) S₀ hS₀_gt fun l hl => by
      simpa [S₀, blockHammingWeight_eq] using yzCode_blockHammingWeight_le (n := n) hl
  have hcard_ge_nat : 2 ^ (56 * n ^ 2) ≤ (yzCode n).card := by
    rw [card_yzCode]
    calc 2 ^ (56 * n ^ 2) = 2 ^ (2 * (28 * n ^ 2)) := by congr 1; ring
      _ = (2 ^ 2) ^ (28 * n ^ 2) := pow_mul 2 2 (28 * n ^ 2)
      _ = 4 ^ yzDim n := by rw [yzDim_eq]; norm_num
      _ ≤ (2 ^ yzFieldDeg n) ^ yzDim n := Nat.pow_le_pow_left h2w _
  have hcard_ge : (2 : ℝ) ^ (56 * n ^ 2) ≤ ((yzCode n).card : ℝ) := by exact_mod_cast hcard_ge_nat
  have hμ_ge : (2 : ℝ) ^ (55 * n) ≤ ((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    have hexp : 56 * n ≤ 56 * n ^ 2 := by nlinarith
    have h1 : (2 : ℝ) ^ (56 * n) ≤ ((yzCode n).card : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) hexp).trans hcard_ge
    have h2 : (2 : ℝ) ^ (55 * n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (56 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), h2]
    exact h1
  have hμ_pos : (0 : ℝ) < ((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ :=
    lt_of_lt_of_le (by positivity) hμ_ge
  have hthresh : ((2 ^ (n / 64) : ℕ) : ℝ) ≤ ((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ / 2 := by
    have h1 : (2 : ℝ) ^ (n / 64 + 1) ≤ (2 : ℝ) ^ (55 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((2 ^ (n / 64) : ℕ) : ℝ) * 2 = (2 : ℝ) ^ (n / 64 + 1) := by
      push_cast; rw [pow_succ]
    linarith
  have hmono : unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
        (nullCodewords (yzCode n) O).card < 2 ^ (n / 64)) ≤
      unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
        ((nullCodewords (yzCode n) O).card : ℝ) <
          ((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ / 2) := by
    simp only [unifProb_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
    intro O hO
    rw [Finset.mem_filter] at hO ⊢
    refine ⟨hO.1, ?_⟩
    have hlt : ((nullCodewords (yzCode n) O).card : ℝ) < ((2 ^ (n / 64) : ℕ) : ℝ) := by
      exact_mod_cast hO.2
    linarith
  have hterm1 : 4 / (((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹) ≤ ((2 : ℝ) ^ n)⁻¹ / 2 := by
    have h1 : 8 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (55 * n) := by
      have : (2 : ℝ) ^ (3 + n) ≤ (2 : ℝ) ^ (55 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (3 + n) = 8 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
      linarith
    have h2 : 8 * (2 : ℝ) ^ n ≤ ((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := h1.trans hμ_ge
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [div_le_iff₀ hμ_pos]
    calc (4 : ℝ) = ((2 : ℝ) ^ n)⁻¹ / 2 * (8 * (2 : ℝ) ^ n) := by field_simp [h2n_ne]; ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ / 2 * (((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by gcongr
  have hterm2 : 8 * (n : ℝ) / (S₀ - 2 * (n : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ / 2 := by
    have hdenom : (2 : ℝ) ^ (64 * n) / 2 ≤ S₀ - 2 * (n : ℝ) := by linarith
    have hnum : 32 * (n : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (64 * n) := by
      have hnat : 32 * n * 2 ^ n ≤ 2 ^ (64 * n) := by
        have h1 : 32 * n ≤ 2 ^ (32 * n) := Nat.le_of_lt Nat.lt_two_pow_self
        calc 32 * n * 2 ^ n ≤ 2 ^ (32 * n) * 2 ^ n := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (32 * n + n) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (64 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hSdiff_pos : 0 < S₀ - 2 * (n : ℝ) := sub_pos.mpr hS₀_gt
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hSdiff_pos]
    calc 8 * (n : ℝ) = (32 * (n : ℝ) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ / 4 := by
          field_simp [h2n_pos.ne']
          ring
      _ ≤ (2 : ℝ) ^ (64 * n) * ((2 : ℝ) ^ n)⁻¹ / 4 := by gcongr
      _ = ((2 : ℝ) ^ n)⁻¹ / 2 * ((2 : ℝ) ^ (64 * n) / 2) := by ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ / 2 * (S₀ - 2 * (n : ℝ)) := by gcongr
  calc unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
          (nullCodewords (yzCode n) O).card < 2 ^ (n / 64))
      ≤ unifProb (fun O : Sigma (fun _ : Fin n => β) → Bool =>
          ((nullCodewords (yzCode n) O).card : ℝ) <
            ((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ / 2) := hmono
    _ ≤ 4 / (((yzCode n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹) +
          8 * (n : ℝ) / (S₀ - 2 * (n : ℝ)) := hcheb
    _ ≤ ((2 : ℝ) ^ n)⁻¹ / 2 + ((2 : ℝ) ^ n)⁻¹ / 2 := add_le_add hterm1 hterm2
    _ = ((2 : ℝ) ^ n)⁻¹ := by ring

end SetIsBig

/-! ### 2. Explicit Boolean encodings for `yzCode n` and Theorem `thm:classical-lb-hitting` -/

section ClassicalLowerBoundTheorem

/-- Number of bits per folded block of `yzCode n`: `32 * n * yzFieldDeg n`. -/
def yzBlockBits (n : ℕ) : ℕ :=
  yzFolding n * yzFieldDeg n

/-- Number of bits in an oracle symbol `⟨i, b⟩` for `yzCode n`: `(32 * n + 1) * yzFieldDeg n`. -/
def yzSymBits (n : ℕ) : ℕ :=
  yzFieldDeg n + yzBlockBits n

/-- Total number of bits per codeword of `yzCode n`: `n * yzBlockBits n`. -/
def yzOutBits (n : ℕ) : ℕ :=
  n * yzBlockBits n

/-- Subexponential classical circuit-size bound `2 ^ (n / (256 * yzFieldDeg n) / 100)`. -/
def yzClassicalSizeBound (n : ℕ) : ℕ :=
  2 ^ (n / (256 * yzFieldDeg n) / 100)

theorem yzBlockBits_eq (n : ℕ) : yzBlockBits n = yzFolding n * yzFieldDeg n := by rfl

theorem yzSymBits_eq (n : ℕ) : yzSymBits n = yzFieldDeg n + yzBlockBits n := by rfl

theorem yzOutBits_eq (n : ℕ) : yzOutBits n = n * yzBlockBits n := by rfl

theorem yzClassicalSizeBound_eq (n : ℕ) :
    yzClassicalSizeBound n = 2 ^ (n / (256 * yzFieldDeg n) / 100) := by rfl

/-- Bijection between a single folded block `Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)`
and `BitString (yzBlockBits n)`, via power-basis coordinates `Cslib.BinaryField.equivBits`. -/
noncomputable def yzBlockEquiv (n : ℕ) :
    (Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) ≃ BitString (yzBlockBits n) :=
  (Equiv.piCongrRight fun _ => (Cslib.BinaryField.equivBits (yzFieldDeg_ne_zero n)).toEquiv).trans
    ((Equiv.curry (Fin (yzFolding n)) (Fin (yzFieldDeg n)) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv))

/-- Bijection between codewords of `yzCode n` and `BitString (yzOutBits n)`. -/
noncomputable def yzCodewordEquiv (n : ℕ) :
    (Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) ≃ BitString (yzOutBits n) :=
  (Equiv.piCongrRight fun _ => yzBlockEquiv n).trans
    ((Equiv.curry (Fin n) (Fin (yzBlockBits n)) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv))

theorem yzBlockEquiv_apply (n : ℕ) (b : Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n))
    (j : Fin (yzFolding n)) (u : Fin (yzFieldDeg n)) :
    yzBlockEquiv n b (finCongr (yzBlockBits_eq n).symm (finProdFinEquiv (j, u))) =
      Cslib.BinaryField.equivBits (yzFieldDeg_ne_zero n) (b j) u := by
  change (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv)
    (Function.uncurry ((Equiv.piCongrRight fun _ =>
      (Cslib.BinaryField.equivBits (yzFieldDeg_ne_zero n)).toEquiv) b))
    (finProdFinEquiv (j, u)) = _
  rw [Equiv.piCongrLeft'_apply]
  simp

theorem yzBlockEquiv_zero (n : ℕ) : yzBlockEquiv n 0 = 0 := by
  funext k
  rcases (finProdFinEquiv.trans (finCongr (yzBlockBits_eq n).symm)).surjective k with ⟨⟨j, u⟩, rfl⟩
  simpa using yzBlockEquiv_apply n 0 j u

theorem yzBlockEquiv_add (n : ℕ) (b₁ b₂ : Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) :
    yzBlockEquiv n (b₁ + b₂) = yzBlockEquiv n b₁ + yzBlockEquiv n b₂ := by
  funext k
  rcases (finProdFinEquiv.trans (finCongr (yzBlockBits_eq n).symm)).surjective k with ⟨⟨j, u⟩, rfl⟩
  change yzBlockEquiv n (b₁ + b₂) (finCongr (yzBlockBits_eq n).symm (finProdFinEquiv (j, u))) =
    yzBlockEquiv n b₁ (finCongr (yzBlockBits_eq n).symm (finProdFinEquiv (j, u))) +
    yzBlockEquiv n b₂ (finCongr (yzBlockBits_eq n).symm (finProdFinEquiv (j, u)))
  rw [yzBlockEquiv_apply, yzBlockEquiv_apply, yzBlockEquiv_apply, Pi.add_apply, map_add,
    Pi.add_apply]

theorem yzCodewordEquiv_apply (n : ℕ)
    (c : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n))
    (i : Fin n) (k : Fin (yzBlockBits n)) :
    yzCodewordEquiv n c (finCongr (yzOutBits_eq n).symm (finProdFinEquiv (i, k))) =
      yzBlockEquiv n (c i) k := by
  change (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv)
    (Function.uncurry ((Equiv.piCongrRight fun _ => yzBlockEquiv n) c))
    (finProdFinEquiv (i, k)) = _
  rw [Equiv.piCongrLeft'_apply]
  simp

theorem yzCodewordEquiv_add (n : ℕ)
    (c₁ c₂ : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) :
    yzCodewordEquiv n (c₁ + c₂) = yzCodewordEquiv n c₁ + yzCodewordEquiv n c₂ := by
  funext idx
  rcases (finProdFinEquiv.trans (finCongr (yzOutBits_eq n).symm)).surjective idx with ⟨⟨i, k⟩, rfl⟩
  change yzCodewordEquiv n (c₁ + c₂) (finCongr (yzOutBits_eq n).symm (finProdFinEquiv (i, k))) =
    yzCodewordEquiv n c₁ (finCongr (yzOutBits_eq n).symm (finProdFinEquiv (i, k))) +
    yzCodewordEquiv n c₂ (finCongr (yzOutBits_eq n).symm (finProdFinEquiv (i, k)))
  rw [yzCodewordEquiv_apply, yzCodewordEquiv_apply, yzCodewordEquiv_apply, Pi.add_apply,
    yzBlockEquiv_add, Pi.add_apply]

/-- Injective encoding of code oracle symbols `⟨i, b⟩` into `BitString (yzSymBits n)`:
little-endian `w`-bit binary representation of block index `i`, followed by the `32 * n * w`
power-basis bits of block `b`. -/
noncomputable def yzSymEnc (n : ℕ) :
    Sigma (fun _ : Fin n => Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) →
      BitString (yzSymBits n) := fun s =>
  have hn_lt : n < 2 ^ yzFieldDeg n := by
    have hgt := two_pow_yzFieldDeg_gt n
    nlinarith
  let idxBits : BitString (yzFieldDeg n) :=
    (BitString.equivFin (yzFieldDeg n)).symm (Fin.castLT s.1 (lt_trans s.1.isLt hn_lt))
  let blkBits : BitString (yzBlockBits n) := yzBlockEquiv n s.2
  fun k => (finSumFinEquiv.symm k).elim idxBits blkBits

theorem yzSymEnc_apply_lt (n : ℕ)
    (s : Sigma (fun _ : Fin n => Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)))
    (k : Fin (yzSymBits n)) (hk : k.val < yzFieldDeg n) :
    yzSymEnc n s k =
      (BitString.equivFin (yzFieldDeg n)).symm
        (Fin.castLT s.1 (lt_trans s.1.isLt (by have := two_pow_yzFieldDeg_gt n; nlinarith)))
        ⟨k.val, hk⟩ := by
  let k' : Fin (yzFieldDeg n + yzBlockBits n) := ⟨k.val, k.isLt⟩
  have hsym_k : finSumFinEquiv.symm k' = Sum.inl ⟨k.val, hk⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  change (finSumFinEquiv.symm k').elim _ _ = _
  rw [hsym_k, Sum.elim_inl]

theorem yzSymEnc_apply_ge (n : ℕ)
    (s : Sigma (fun _ : Fin n => Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)))
    (k : Fin (yzSymBits n)) (hk : yzFieldDeg n ≤ k.val) :
    yzSymEnc n s k =
      yzBlockEquiv n s.2
        ⟨k.val - yzFieldDeg n, by have h1 := yzSymBits_eq n; have := k.isLt; omega⟩ := by
  let k' : Fin (yzFieldDeg n + yzBlockBits n) := ⟨k.val, k.isLt⟩
  have hsym_k : finSumFinEquiv.symm k' =
      Sum.inr ⟨k.val - yzFieldDeg n, by have h1 := yzSymBits_eq n; have := k.isLt; omega⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    apply Fin.ext
    simp only [Fin.val_natAdd, k']
    omega
  change (finSumFinEquiv.symm k').elim _ _ = _
  rw [hsym_k, Sum.elim_inr]

theorem injective_yzSymEnc (n : ℕ) : Function.Injective (yzSymEnc n) := by
  intro s₁ s₂ heq
  have hn_lt : n < 2 ^ yzFieldDeg n := by
    have hgt := two_pow_yzFieldDeg_gt n
    nlinarith
  have h1 : ∀ a : Fin (yzFieldDeg n),
      (BitString.equivFin (yzFieldDeg n)).symm (Fin.castLT s₁.1 (lt_trans s₁.1.isLt hn_lt)) a =
        (BitString.equivFin (yzFieldDeg n)).symm
          (Fin.castLT s₂.1 (lt_trans s₂.1.isLt hn_lt)) a := by
    intro a
    have h := congrFun heq (finSumFinEquiv (Sum.inl a))
    simpa [yzSymEnc] using h
  have h2 : ∀ b : Fin (yzBlockBits n),
      yzBlockEquiv n s₁.2 b = yzBlockEquiv n s₂.2 b := by
    intro b
    have h := congrFun heq (finSumFinEquiv (Sum.inr b))
    simpa [yzSymEnc] using h
  have hfst : s₁.1 = s₂.1 := by
    have hfin := (BitString.equivFin (yzFieldDeg n)).symm.injective (funext h1)
    have hval : (s₁.1 : ℕ) = (s₂.1 : ℕ) := by
      simpa using congrArg Fin.val hfin
    exact Fin.ext hval
  have hsnd : s₁.2 = s₂.2 := (yzBlockEquiv n).injective (funext h2)
  cases s₁; cases s₂
  dsimp only at hfst hsnd
  subst hfst
  rw [hsnd]

/-- Elementary `Nat` induction showing `2 ^ (k - 8) ≥ (2 * k + 8) * 100 * (3 * k + 20)` for all
`k ≥ 30`. -/
private theorem two_pow_sub_eight_ge {k : ℕ} (hk : 30 ≤ k) :
    (2 * k + 8) * 100 * (3 * k + 20) ≤ 2 ^ (k - 8) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow : 2 ^ (30 + (d + 1) - 8) = 2 * 2 ^ (30 + d - 8) := by
      have : 30 + (d + 1) - 8 = (30 + d - 8) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    nlinarith

/-- Key exponent dominance for `n ≥ 2 ^ 30`: the union-bound exponent over all canonical
size-`≤ yzClassicalSizeBound n` circuits and Joffe seeds is strictly dominated by the hardness
amplification exponent `(n / 32) * ⌊ℓ / (s + n)⌋ - n`. -/
private theorem yz_exponent_dominance {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    let w := yzFieldDeg n
    let s_code := n / (256 * w)
    let s := yzClassicalSizeBound n
    let r := yzSymBits n
    let N := yzOutBits n
    3 ≤ s_code ∧ s_code ≤ n ∧ s + n ≤ 2 * s ∧
      1 ≤ (2 ^ (s_code / 25)) / (s + n) ∧
      ((s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
          (s * max 2 r + N + s + 2) ^ N *
          2 ^ (2 * (s * max 2 r + N + 1)) : ℝ) *
        ((2 : ℝ) ^ (n / 32))⁻¹ ^ ((2 ^ (s_code / 25)) / (s + n)) ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  intro w s_code s r N
  set k : ℕ := Nat.log 2 n
  have hk30 : 30 ≤ k := Nat.le_log_of_pow_le (by norm_num) hn
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hw_le : w ≤ 2 * k + 8 := by
    have hlt : 32 * n ^ 2 + 2 < 2 ^ (2 * k + 8) := by
      have hn_le : n ≤ 2 ^ (k + 1) := hn_lt.le
      calc 32 * n ^ 2 + 2 ≤ 32 * (2 ^ (k + 1)) ^ 2 + 2 := by gcongr
        _ = 32 * 2 ^ (2 * k + 2) + 2 := by rw [← pow_mul]; ring
        _ = 2 ^ (2 * k + 7) + 2 := by
            have : 32 * 2 ^ (2 * k + 2) = 2 ^ 5 * 2 ^ (2 * k + 2) := by norm_num
            rw [this, ← pow_add]
            ring_nf
        _ < 2 ^ (2 * k + 7) + 2 ^ (2 * k + 7) := by
            have : 2 < 2 ^ (2 * k + 7) := by
              calc 2 < 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (2 * k + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
        _ = 2 ^ (2 * k + 8) := by rw [pow_succ]; ring
    have hlog : Nat.log 2 (32 * n ^ 2 + 2) < 2 * k + 8 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
    have hw_eq : w = Nat.log 2 (32 * n ^ 2 + 2) + 1 := yzFieldDeg_eq n
    omega
  have hs_div_ge : 3 * k + 20 ≤ s_code / 100 := by
    have h1 := two_pow_sub_eight_ge hk30
    have hmul_le : (256 * w) * (100 * (3 * k + 20)) ≤ n := by
      calc (256 * w) * (100 * (3 * k + 20))
          ≤ (256 * (2 * k + 8)) * (100 * (3 * k + 20)) := by gcongr
        _ = 2 ^ 8 * ((2 * k + 8) * 100 * (3 * k + 20)) := by ring
        _ ≤ 2 ^ 8 * 2 ^ (k - 8) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ ≤ n := h2k_le
    have hs_ge : 100 * (3 * k + 20) ≤ s_code :=
      (Nat.le_div_iff_mul_le (by have := yzFieldDeg_ge_two n; omega)).mpr (by linarith)
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hs3 : 3 ≤ s_code := by omega
  have hsn : s_code ≤ n := Nat.div_le_self n _
  have hn_le_s : n ≤ s := by
    calc n ≤ 2 ^ (k + 1) := hn_lt.le
      _ ≤ 2 ^ (s_code / 100) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsn_le : s + n ≤ 2 * s := by omega
  set q100 : ℕ := s_code / 100
  have hq25 : 4 * q100 ≤ s_code / 25 := by omega
  have hexp_ge : 2 ^ (3 * q100 - 1) ≤ 2 ^ (s_code / 25) / (s + n) := by
    have hmul : 2 ^ (3 * q100 - 1) * (s + n) ≤ 2 ^ (s_code / 25) := by
      calc 2 ^ (3 * q100 - 1) * (s + n)
          ≤ 2 ^ (3 * q100 - 1) * (2 * 2 ^ q100) := Nat.mul_le_mul_left _ hsn_le
        _ = 2 ^ (3 * q100 - 1 + 1 + q100) := by rw [← mul_assoc, ← pow_succ, ← pow_add]
        _ = 2 ^ (4 * q100) := by congr 1; omega
        _ ≤ 2 ^ (s_code / 25) := Nat.pow_le_pow_right (by norm_num) hq25
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
  have hexp_pos : 1 ≤ 2 ^ (s_code / 25) / (s + n) :=
    (Nat.one_le_pow _ 2 (by norm_num)).trans hexp_ge
  refine ⟨hs3, hsn, hsn_le, hexp_pos, ?_⟩
  have hr_ge2 : 2 ≤ r := by
    have := yzFieldDeg_ge_two n
    have hr_eq : r = w + 32 * n * w := by rw [show r = yzSymBits n from rfl, yzSymBits_eq,
      yzBlockBits_eq, yzFolding_eq]
    omega
  have hmax_r : max 2 r = r := max_eq_right hr_ge2
  rw [hmax_r]
  have hr_le : r ≤ 33 * n * w := by
    have hr_eq : r = w + 32 * n * w := by rw [show r = yzSymBits n from rfl, yzSymBits_eq,
      yzBlockBits_eq, yzFolding_eq]
    have : 1 ≤ n := by omega
    nlinarith
  have hN_le : N ≤ 32 * n ^ 2 * w := by
    have hN_eq : N = n * (32 * n * w) := by rw [show N = yzOutBits n from rfl, yzOutBits_eq,
      yzBlockBits_eq, yzFolding_eq]
    have : n * (32 * n * w) = 32 * n ^ 2 * w := by ring
    omega
  have hw_le_n : w ≤ n := by
    have : 2 * k + 8 < 2 ^ k := by
      have h1 := two_pow_sub_eight_ge hk30
      have h2 : 2 ^ (k - 8) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  set B : ℕ := s * r + N + s + 2
  have hB_le : B ≤ 2 ^ (2 * q100) := by
    have h4 : r + N + 3 ≤ 2 ^ q100 := by
      have hsum_le : r + N + 3 ≤ 66 * n ^ 3 := by
        have : 1 ≤ n := by omega
        nlinarith
      have h66 : 66 * n ^ 3 ≤ 2 ^ (3 * k + 10) := by
        calc 66 * n ^ 3 ≤ 128 * (2 ^ (k + 1)) ^ 3 := by gcongr; norm_num
          _ = 2 ^ 7 * 2 ^ (3 * k + 3) := by rw [← pow_mul]; norm_num; ring
          _ = 2 ^ (3 * k + 10) := by rw [← pow_add]; congr 1; omega
      exact hsum_le.trans (h66.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hs1 : 1 ≤ s := Nat.one_le_pow _ 2 (by norm_num)
    calc B = s * r + N + s + 2 := rfl
      _ ≤ s * r + s * N + s * 3 := by nlinarith
      _ = s * (r + N + 3) := by ring
      _ ≤ 2 ^ q100 * 2 ^ q100 := Nat.mul_le_mul le_rfl h4
      _ = 2 ^ (2 * q100) := by rw [← pow_add]; congr 1; omega
  have hmult_le :
      (s + 1) * (6 * B ^ r) ^ s * B ^ N * 2 ^ (2 * (s * r + N + 1)) ≤
        2 ^ (4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N)) := by
    have hs_1 : s + 1 ≤ 2 ^ s := by
      have := Nat.lt_two_pow_self (n := s)
      omega
    have h6s : 6 ^ s ≤ 2 ^ (3 * s) := by
      calc 6 ^ s ≤ (2 ^ 3) ^ s := Nat.pow_le_pow_left (by norm_num) s
        _ = 2 ^ (3 * s) := (pow_mul 2 3 s).symm
    have hB_pow : B ^ (s * r + N) ≤ 2 ^ (2 * q100 * (s * r + N)) := by
      calc B ^ (s * r + N) ≤ (2 ^ (2 * q100)) ^ (s * r + N) := Nat.pow_le_pow_left hB_le _
        _ = 2 ^ (2 * q100 * (s * r + N)) := (pow_mul 2 _ _).symm
    have hre : (6 * B ^ r) ^ s * B ^ N = 6 ^ s * B ^ (s * r + N) := by
      rw [mul_pow, ← pow_mul, mul_comm r s, mul_assoc, ← pow_add]
    rw [mul_assoc (s + 1), hre]
    calc (s + 1) * (6 ^ s * B ^ (s * r + N)) * 2 ^ (2 * (s * r + N + 1))
        = (s + 1) * 6 ^ s * 2 ^ (2 * (s * r + N + 1)) * B ^ (s * r + N) := by ring
      _ ≤ 2 ^ s * 2 ^ (3 * s) * 2 ^ (2 * (s * r + N + 1)) * 2 ^ (2 * q100 * (s * r + N)) := by
          gcongr
      _ = 2 ^ (4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
  have hexp_dom :
      4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N) + n ≤
        (n / 32) * (2 ^ (s_code / 25) / (s + n)) := by
    have hq_le_n : q100 ≤ n := by omega
    have hsrN : s * r + N ≤ s * (66 * n ^ 3) := by
      have hs1 : 1 ≤ s := Nat.one_le_pow _ 2 (by norm_num)
      have hrN : r + N ≤ 66 * n ^ 3 := by
        have : 1 ≤ n := by omega
        nlinarith
      nlinarith
    have hlhs_le :
        4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N) + n ≤
          s * (200 * n ^ 4) := by
      have hs1 : 1 ≤ s := Nat.one_le_pow _ 2 (by norm_num)
      have hn1 : 1 ≤ n := by omega
      have h1_le_n4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn1
      have hn_le_n4 : n ≤ n ^ 4 := by
        simpa using Nat.pow_le_pow_right hn1 (by norm_num : 1 ≤ 4)
      have h1 : 2 * q100 * (s * r + N) ≤ s * (132 * n ^ 4) := by
        calc 2 * q100 * (s * r + N) ≤ 2 * n * (s * (66 * n ^ 3)) :=
              Nat.mul_le_mul (by omega) hsrN
          _ = s * (132 * (n * n ^ 3)) := by ring
          _ = s * (132 * n ^ 4) := by ring
      have h3_tight : 2 * (s * r + N) ≤ s * (60 * n ^ 4) := by
        have h2n : 132 * n ^ 3 ≤ 60 * n ^ 4 := by
          have hc : 132 ≤ 60 * n := by omega
          calc 132 * n ^ 3 ≤ (60 * n) * n ^ 3 := Nat.mul_le_mul_right _ hc
            _ = 60 * n ^ 4 := by ring
        calc 2 * (s * r + N) ≤ 2 * (s * (66 * n ^ 3)) := Nat.mul_le_mul_left 2 hsrN
          _ = s * (132 * n ^ 3) := by ring
          _ ≤ s * (60 * n ^ 4) := Nat.mul_le_mul_left s h2n
      have h4_small : 4 * s + 2 + n ≤ s * (8 * n ^ 4) := by
        have h4s : 4 * s ≤ s * (4 * n ^ 4) := by
          calc 4 * s = s * 4 := by ring
            _ ≤ s * (4 * n ^ 4) := Nat.mul_le_mul_left s (by omega)
        have h2s : 2 ≤ s * (2 * n ^ 4) := by
          calc 2 = 1 * 2 := by norm_num
            _ ≤ s * (2 * n ^ 4) := Nat.mul_le_mul hs1 (by omega)
        have hsn4 : n ≤ s * n ^ 4 := by
          calc n ≤ 1 * n ^ 4 := by omega
            _ ≤ s * n ^ 4 := Nat.mul_le_mul_right _ hs1
        have hsplit :
            s * (8 * n ^ 4) = s * (4 * n ^ 4) + s * (2 * n ^ 4) + s * n ^ 4 + s * n ^ 4 := by
          ring
        omega
      have hsum_split :
          s * (200 * n ^ 4) = s * (132 * n ^ 4) + s * (60 * n ^ 4) + s * (8 * n ^ 4) := by
        ring
      omega
    have hn32 : n ≤ 33 * (n / 32) := by omega
    have hpoly : 33 * (200 * n ^ 3) ≤ 2 ^ (2 * q100 - 1) := by
      have h6600 : 33 * (200 * n ^ 3) ≤ 2 ^ (3 * k + 16) := by
        have h3pow : (2 ^ (k + 1)) ^ 3 = 2 ^ (3 * k + 3) := by
          rw [← pow_mul]; congr 1; ring
        have h8192 : 8192 = 2 ^ 13 := by norm_num
        calc 33 * (200 * n ^ 3) = 6600 * n ^ 3 := by ring
          _ ≤ 8192 * (2 ^ (k + 1)) ^ 3 :=
              Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn_lt.le 3)
          _ = 2 ^ 13 * 2 ^ (3 * k + 3) := by rw [h8192, h3pow]
          _ = 2 ^ (3 * k + 16) := by rw [← pow_add]; congr 1; omega
      exact h6600.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmul_dom : s * (200 * n ^ 4) ≤ (n / 32) * 2 ^ (3 * q100 - 1) := by
      have hpow_split : 2 ^ (3 * q100 - 1) = s * 2 ^ (2 * q100 - 1) := by
        change 2 ^ (3 * q100 - 1) = 2 ^ q100 * 2 ^ (2 * q100 - 1)
        rw [← pow_add]
        congr 1; omega
      rw [hpow_split]
      calc s * (200 * n ^ 4) = s * (n * (200 * n ^ 3)) := by ring
        _ ≤ s * ((33 * (n / 32)) * (200 * n ^ 3)) :=
            Nat.mul_le_mul_left s (Nat.mul_le_mul_right _ hn32)
        _ = (n / 32) * (s * (33 * (200 * n ^ 3))) := by ring
        _ ≤ (n / 32) * (s * 2 ^ (2 * q100 - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hpoly)
    exact hlhs_le.trans (hmul_dom.trans (Nat.mul_le_mul_left _ hexp_ge))
  have hreal_mult :
      ((s + 1) * (6 * B ^ r) ^ s * B ^ N * 2 ^ (2 * (s * r + N + 1)) : ℝ) ≤
        (2 : ℝ) ^ (4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N)) := by
    exact_mod_cast hmult_le
  have hinv_pow : ((2 : ℝ) ^ (n / 32))⁻¹ ^ ((2 ^ (s_code / 25)) / (s + n)) =
      ((2 : ℝ) ^ ((n / 32) * ((2 ^ (s_code / 25)) / (s + n))))⁻¹ := by
    rw [inv_pow, ← pow_mul]
  rw [hinv_pow]
  have hpow_le : (2 : ℝ) ^ (4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N)) * (2 : ℝ) ^ n ≤
      (2 : ℝ) ^ ((n / 32) * ((2 ^ (s_code / 25)) / (s + n))) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp_dom
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((n / 32) * ((2 ^ (s_code / 25)) / (s + n))) := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hB_cast : ((s : ℝ) * (r : ℝ) + (N : ℝ) + (s : ℝ) + 2) = (B : ℝ) := by
    push_cast [B]
    rfl
  rw [hB_cast]
  calc ((s + 1) * (6 * B ^ r) ^ s * B ^ N * 2 ^ (2 * (s * r + N + 1)) : ℝ) *
          ((2 : ℝ) ^ ((n / 32) * ((2 ^ (s_code / 25)) / (s + n))))⁻¹
      ≤ (2 : ℝ) ^ (4 * s + 2 * (s * r + N + 1) + 2 * q100 * (s * r + N)) *
          ((2 : ℝ) ^ ((n / 32) * ((2 ^ (s_code / 25)) / (s + n))))⁻¹ := by gcongr
    _ ≤ ((2 : ℝ) ^ n)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ h2_pos, inv_mul_eq_div, le_div_iff₀ h2n_pos]
        exact hpow_le

/-- **Theorem `thm:classical-lb-hitting`** (`HittingProof.tex:479-482`):
for every `n ≥ 2 ^ 30`, with probability at least `1 - 2 / 2 ^ n` over a uniform random Boolean
oracle `O_bool : BitString (yzSymBits n) → Bool`:
1. `|C_O| ≥ 2 ^ (n / 64)` (in particular `C_O` is nonempty), and
2. for EVERY `l : ℕ` and EVERY classical oracle circuit
   `G : Circuit oracleSignature l (yzOutBits n)` of size at most `yzClassicalSizeBound n`,
   the TV distance between `G^{O_bool}(Unif)` and the encoded uniform distribution on `C_O` is
   strictly greater than `1 - 2 ^ (-(n / 128))`. -/
theorem classical_lower_bound_hitting {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    @unifProb (BitString (yzSymBits n) → Bool) _
      (fun O_bool : BitString (yzSymBits n) → Bool =>
        let O := O_bool ∘ yzSymEnc n
        ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
          2 ^ (n / 64) ≤ (nullCodewords (yzCode n) O).card ∧
          ∀ (l : ℕ) (G : Circuit oracleSignature l (yzOutBits n)),
            G.size ≤ yzClassicalSizeBound n →
            1 - ((2 : ℝ) ^ (n / 128))⁻¹ <
              tvDist (G.outputDist (fixedOracleInterp (yzSymBits n) O_bool))
                ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n)))
      (Classical.decPred _) ≥
      1 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
  classical
  set w : ℕ := yzFieldDeg n
  set s_code : ℕ := n / (256 * w)
  set s : ℕ := yzClassicalSizeBound n
  set r : ℕ := yzSymBits n
  set N : ℕ := yzOutBits n
  set m_samp : ℕ := 2 ^ (n / 64)
  set ε : ℝ := ((2 : ℝ) ^ (n / 128))⁻¹
  set ℓ : ℕ := 2 ^ (s_code / 25)
  set L : ℕ := (2 ^ w) ^ s_code
  set t : ℕ := (15 * n + 15) / 16
  obtain ⟨hs3, hsn, _, _, hdom⟩ := yz_exponent_dominance hn
  have hn3 : 3 ≤ n := by omega
  have hLR : IsListRecoverable (yzCode n) ℓ L t :=
    yzCode_isListRecoverable hn3 hs3 hsn
  let BadSmall : (BitString r → Bool) → Prop := fun O_bool =>
    (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).card < m_samp
  let BadHit : (BitString r → Bool) → Prop := fun O_bool =>
    let O := O_bool ∘ yzSymEnc n
    ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
      m_samp ≤ (nullCodewords (yzCode n) O).card ∧
      ∃ (l : ℕ) (G : Circuit oracleSignature l N),
        G.size ≤ s ∧
        tvDist (G.outputDist (fixedOracleInterp r O_bool))
          ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n)) ≤ 1 - ε
  have hProbSmall : unifProb BadSmall ≤ ((2 : ℝ) ^ n)⁻¹ := by
    have hcomp := unifProb_comp_enc (injective_yzSymEnc n)
      (fun O => (nullCodewords (yzCode n) O).card < m_samp)
    change unifProb (fun O_bool =>
      (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).card < m_samp) ≤ _
    rw [hcomp]
    exact yzCode_set_is_big (by omega)
  have hProbHit : unifProb BadHit ≤ ((2 : ℝ) ^ n)⁻¹ := by
    refine unifProb_le_of_embedOracle (injective_yzSymEnc n) fun O_rest => ?_
    let _ : Fintype (CanonCircuitSpace r s N) := instFintypeCanonCircuitSpace r s N
    have hcoll_ex : ∀ c : CanonCircuitSpace r s N,
        ∃ (u : ℕ) (ℱ : Fin u → Fin m_samp → DecisionTree
            (Sigma fun _ : Fin n => Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n))
            (Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n))),
          u ≤ 2 ^ (2 * (s * max 2 r + N + 1)) ∧
          (∀ a j, (ℱ a j).depth ≤ s) ∧
          ∀ (O : Sigma (fun _ : Fin n => Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) →
              Bool) (hC : (nullCodewords (yzCode n) O).Nonempty),
            m_samp ≤ (nullCodewords (yzCode n) O).card →
            tvDist (((canonSpaceToOracleCircuit c).outputDist
                (fixedOracleInterp r (embedOracle (yzSymEnc n) O_rest O))).map
                  (yzCodewordEquiv n).symm)
              (uniformFinsetPMF (nullCodewords (yzCode n) O) hC) ≤ 1 - ε →
            ∃ a : Fin u, ForestSucceeds (yzCode n) (ℱ a) (L + 1) O := by
      intro c
      obtain ⟨u, ℱ, hu, hdepth, hspec⟩ := exists_forestCollection_of_oracleCircuit
        (m := m_samp) (yzCode n) (yzSymEnc n) O_rest (yzCodewordEquiv n).symm
        (canonSpaceToOracleCircuit c)
      refine ⟨u, ℱ, hu, fun a j => (hdepth a j).trans (size_canonSpaceToOracleCircuit_le c),
        fun O hC hcard hclose => ?_⟩
      obtain ⟨a, ha⟩ := hspec O hC ε hcard hclose
      refine ⟨a, ha (L + 1) ?_⟩
      have hL_nat : L + 1 ≤ 2 ^ (n / 128 - 1) := by
        have hw_s : w * s_code ≤ n / 256 := by
          have h1 : (256 * w) * s_code ≤ n := Nat.mul_div_le n (256 * w)
          have h2 : 256 * (w * s_code) ≤ n := by linarith
          exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
        have hL_le : L ≤ 2 ^ (n / 256) := by
          change (2 ^ w) ^ s_code ≤ 2 ^ (n / 256)
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) hw_s
        have hgap : 2 ^ (n / 256) + 1 ≤ 2 ^ (n / 128 - 1) := by
          have : n / 256 + 1 ≤ n / 128 - 1 := by omega
          have h2 : 2 ^ (n / 256) + 2 ^ (n / 256) ≤ 2 ^ (n / 128 - 1) := by
            calc 2 ^ (n / 256) + 2 ^ (n / 256) = 2 ^ (n / 256 + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ (n / 128 - 1) := Nat.pow_le_pow_right (by norm_num) this
          have hpos : 1 ≤ 2 ^ (n / 256) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        omega
      have hmeps : ((2 ^ (n / 128 - 1) : ℕ) : ℝ) ≤ (m_samp : ℝ) * ε / 2 := by
        have hexp : (n / 128 - 1) + (n / 128) + 1 ≤ n / 64 := by omega
        have h2 : (2 : ℝ) ^ (n / 128 - 1) * (2 : ℝ) ^ (n / 128) * 2 ≤ (2 : ℝ) ^ (n / 64) := by
          calc (2 : ℝ) ^ (n / 128 - 1) * (2 : ℝ) ^ (n / 128) * 2
              = (2 : ℝ) ^ ((n / 128 - 1) + (n / 128) + 1) := by rw [pow_succ, pow_add]
            _ ≤ (2 : ℝ) ^ (n / 64) := pow_le_pow_right₀ (by norm_num) hexp
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n / 128) := by positivity
        have hm_cast : (m_samp : ℝ) = (2 : ℝ) ^ (n / 64) := by simp [m_samp]
        rw [hm_cast]
        push_cast
        dsimp only [ε]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← div_eq_mul_inv, le_div_iff₀ h2pos]
        linarith
      exact (Nat.cast_le.mpr hL_nat).trans hmeps
    choose u ℱ hu hdepth hspec using hcoll_ex
    have himp : ∀ O, BadHit (embedOracle (yzSymEnc n) O_rest O) →
        ∃ c : CanonCircuitSpace r s N, ∃ a : Fin (u c),
          ForestSucceeds (yzCode n) (ℱ c a) (L + 1) O := by
      intro O hbad
      have hcomp : embedOracle (yzSymEnc n) O_rest O ∘ yzSymEnc n = O :=
        funext fun sym => embedOracle_apply_enc (injective_yzSymEnc n) O_rest O sym
      rcases hbad with ⟨hC0, hcard, l, G, hGsize, hclose⟩
      have hC : (nullCodewords (yzCode n) O).Nonempty := hcomp ▸ hC0
      rw [hcomp] at hcard
      have hclose_O : tvDist
          (G.outputDist (fixedOracleInterp r (embedOracle (yzSymEnc n) O_rest O)))
          ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n)) ≤
          1 - ε := by
        simpa [hcomp] using hclose
      obtain ⟨c, hdist_eq⟩ := exists_canonical_circuit_equiv (r := r) G hGsize
      have hdist_c := hdist_eq (embedOracle (yzSymEnc n) O_rest O)
      have hclose' : tvDist (((canonSpaceToOracleCircuit c).outputDist
            (fixedOracleInterp r (embedOracle (yzSymEnc n) O_rest O))).map
              (yzCodewordEquiv n).symm)
          (uniformFinsetPMF (nullCodewords (yzCode n) O) hC) ≤ 1 - ε := by
        have htv := tvDist_map_equiv (yzCodewordEquiv n).symm
          (G.outputDist (fixedOracleInterp r (embedOracle (yzSymEnc n) O_rest O)))
          ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n))
        have hsym : ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map
            (yzCodewordEquiv n)).map (yzCodewordEquiv n).symm =
            uniformFinsetPMF (nullCodewords (yzCode n) O) hC := by
          rw [PMF.map_comp]
          have : (yzCodewordEquiv n).symm ∘ yzCodewordEquiv n = id := by funext x; simp
          rw [this, PMF.map_id]
        rw [hsym] at htv
        rw [hdist_c, htv]
        exact hclose_O
      obtain ⟨a, ha⟩ := hspec c O hC hcard hclose'
      exact ⟨c, a, ha⟩
    have hbase_le : ((m_samp * L : ℕ) : ℝ) / (2 : ℝ) ^ (n - t) ≤ ((2 : ℝ) ^ (n / 32))⁻¹ := by
      have hw_s : w * s_code ≤ n / 256 := by
        have h1 : (256 * w) * s_code ≤ n := Nat.mul_div_le n (256 * w)
        have h2 : 256 * (w * s_code) ≤ n := by linarith
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      have hL_le : L ≤ 2 ^ (n / 256) := by
        change (2 ^ w) ^ s_code ≤ 2 ^ (n / 256)
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) hw_s
      have hnt : n / 64 + n / 256 + n / 32 ≤ n - t := by omega
      have hnat : m_samp * L * 2 ^ (n / 32) ≤ 2 ^ (n - t) := by
        calc m_samp * L * 2 ^ (n / 32)
            ≤ 2 ^ (n / 64) * 2 ^ (n / 256) * 2 ^ (n / 32) := by gcongr
          _ = 2 ^ (n / 64 + n / 256 + n / 32) := by rw [pow_add, pow_add]
          _ ≤ 2 ^ (n - t) := Nat.pow_le_pow_right (by norm_num) hnt
      have hreal : ((m_samp * L : ℕ) : ℝ) * (2 : ℝ) ^ (n / 32) ≤ (2 : ℝ) ^ (n - t) := by
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hreal
    have hforest_le : ∀ (c : CanonCircuitSpace r s N) (a : Fin (u c)),
        unifProb (ForestSucceeds (yzCode n) (ℱ c a) (L + 1)) ≤
          ((2 : ℝ) ^ (n / 32))⁻¹ ^ (ℓ / (s + n)) := by
      intro c a
      have ht_le : t ≤ Fintype.card (Fin n) := by simp [t]; omega
      have h1 := prob_forestSucceeds_le_of_depth hLR ht_le (ℱ c a) (q := s) (hdepth c a)
      simp only [Fintype.card_fin] at h1
      have hbase_eq : (m_samp : ℝ) * (L : ℝ) * (2 : ℝ)⁻¹ ^ (n - t) =
          ((m_samp * L : ℕ) : ℝ) / (2 : ℝ) ^ (n - t) := by
        push_cast
        rw [inv_pow, div_eq_mul_inv]
      rw [hbase_eq] at h1
      have h2 : (((m_samp * L : ℕ) : ℝ) / (2 : ℝ) ^ (n - t)) ^ (ℓ / (s + n)) ≤
          ((2 : ℝ) ^ (n / 32))⁻¹ ^ (ℓ / (s + n)) :=
        pow_le_pow_left₀ (by positivity) hbase_le _
      exact h1.trans h2
    let Ω₀ := Sigma (fun _ : Fin n => Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) → Bool
    have hunion : unifProb (fun O : Ω₀ => BadHit (embedOracle (yzSymEnc n) O_rest O)) ≤
        ∑ c : CanonCircuitSpace r s N, ∑ a : Fin (u c),
          unifProb (ForestSucceeds (yzCode n) (ℱ c a) (L + 1)) := by
      simp only [unifProb_eq]
      simp_rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsub_fin :
          (Finset.univ.filter fun O : Ω₀ => BadHit (embedOracle (yzSymEnc n) O_rest O)) ⊆
          (Finset.univ : Finset (CanonCircuitSpace r s N)).biUnion fun c =>
            (Finset.univ : Finset (Fin (u c))).biUnion fun a =>
              Finset.univ.filter (ForestSucceeds (yzCode n) (ℱ c a) (L + 1)) := by
        intro O hO
        obtain ⟨c, a, ha⟩ := himp O (Finset.mem_filter.mp hO).2
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
            Finset.mem_filter.mpr ⟨Finset.mem_univ O, ha⟩⟩⟩
      have hcard_le :
          (Finset.univ.filter fun O : Ω₀ => BadHit (embedOracle (yzSymEnc n) O_rest O)).card ≤
            ∑ c : CanonCircuitSpace r s N, ∑ a : Fin (u c),
              (Finset.univ.filter (ForestSucceeds (yzCode n) (ℱ c a) (L + 1))).card := by
        calc (Finset.univ.filter fun O : Ω₀ => BadHit (embedOracle (yzSymEnc n) O_rest O)).card
            ≤ ∑ c : CanonCircuitSpace r s N,
                ((Finset.univ : Finset (Fin (u c))).biUnion fun a =>
                  Finset.univ.filter (ForestSucceeds (yzCode n) (ℱ c a) (L + 1))).card :=
              (Finset.card_le_card hsub_fin).trans Finset.card_biUnion_le
          _ ≤ ∑ c : CanonCircuitSpace r s N, ∑ a : Fin (u c),
                (Finset.univ.filter (ForestSucceeds (yzCode n) (ℱ c a) (L + 1))).card :=
              Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
      exact_mod_cast hcard_le
    calc unifProb (fun O : Ω₀ => BadHit (embedOracle (yzSymEnc n) O_rest O))
        ≤ ∑ c : CanonCircuitSpace r s N, ∑ a : Fin (u c),
            unifProb (ForestSucceeds (yzCode n) (ℱ c a) (L + 1)) := hunion
      _ ≤ ∑ c : CanonCircuitSpace r s N, ∑ _a : Fin (u c),
            ((2 : ℝ) ^ (n / 32))⁻¹ ^ (ℓ / (s + n)) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => hforest_le c a
      _ = (∑ c : CanonCircuitSpace r s N, (u c : ℝ)) *
            ((2 : ℝ) ^ (n / 32))⁻¹ ^ (ℓ / (s + n)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul]
      _ ≤ ((Fintype.card (CanonCircuitSpace r s N) : ℝ) *
            ((2 ^ (2 * (s * max 2 r + N + 1)) : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (n / 32))⁻¹ ^ (ℓ / (s + n)) := by
          gcongr
          calc ∑ c : CanonCircuitSpace r s N, (u c : ℝ)
              ≤ ∑ _c : CanonCircuitSpace r s N, ((2 ^ (2 * (s * max 2 r + N + 1)) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun c _ => Nat.cast_le.mpr (hu c)
            _ = (Fintype.card (CanonCircuitSpace r s N) : ℝ) *
                  ((2 ^ (2 * (s * max 2 r + N + 1)) : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (((s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
            (s * max 2 r + N + s + 2) ^ N *
            2 ^ (2 * (s * max 2 r + N + 1)) : ℝ)) *
            ((2 : ℝ) ^ (n / 32))⁻¹ ^ (ℓ / (s + n)) := by
          gcongr
          · have hcard := card_canonCircuitSpace_le r s N
            have hcast : (Fintype.card (CanonCircuitSpace r s N) : ℝ) ≤
                ((s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
                  (s * max 2 r + N + s + 2) ^ N : ℝ) := by exact_mod_cast hcard
            push_cast at hcast ⊢
            linarith [mul_le_mul_of_nonneg_right hcast
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (s * max 2 r + N + 1)))]
          · push_cast
            exact le_rfl
      _ ≤ ((2 : ℝ) ^ n)⁻¹ := hdom
  let Good : (BitString r → Bool) → Prop := fun O_bool =>
    let O := O_bool ∘ yzSymEnc n
    ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
      m_samp ≤ (nullCodewords (yzCode n) O).card ∧
      ∀ (l : ℕ) (G : Circuit oracleSignature l N), G.size ≤ s →
        1 - ε < tvDist (G.outputDist (fixedOracleInterp r O_bool))
          ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n))
  have hGood_compl : ∀ O_bool : BitString r → Bool,
      ¬Good O_bool → BadSmall O_bool ∨ BadHit O_bool := by
    intro O_bool hnot
    by_cases hsm : BadSmall O_bool
    · exact Or.inl hsm
    · refine Or.inr ?_
      have hge : m_samp ≤ (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).card :=
        Nat.le_of_not_lt hsm
      have hm_pos : 0 < m_samp := Nat.pos_of_ne_zero (by positivity)
      have hC : (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le hm_pos hge)
      refine ⟨hC, hge, ?_⟩
      by_contra hno
      push Not at hno
      exact hnot ⟨hC, hge, hno⟩
  have hnotGood_le : unifProb (fun O_bool => ¬Good O_bool) ≤
      unifProb BadSmall + unifProb BadHit := by
    simp only [unifProb_eq]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub : (Finset.univ.filter fun O_bool => ¬Good O_bool) ⊆
        Finset.univ.filter BadSmall ∪ Finset.univ.filter BadHit := by
      intro O_bool hO
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hGood_compl O_bool (Finset.mem_filter.mp hO).2 with h | h
      · exact Or.inl ⟨Finset.mem_univ _, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, h⟩
    have hnat : (Finset.univ.filter fun O_bool => ¬Good O_bool).card ≤
        (Finset.univ.filter BadSmall).card + (Finset.univ.filter BadHit).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hcomp_sum : unifProb Good + unifProb (fun O_bool => ¬Good O_bool) = 1 := by
    simp only [unifProb_eq, ← add_div]
    have hnat :
        (Finset.univ.filter Good).card +
          (Finset.univ.filter fun O_bool => ¬Good O_bool).card =
        Fintype.card (BitString r → Bool) := by
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := Good)
    have hr : ((Finset.univ.filter Good).card : ℝ) +
        ((Finset.univ.filter fun O_bool => ¬Good O_bool).card : ℝ) =
        (Fintype.card (BitString r → Bool) : ℝ) := by exact_mod_cast hnat
    rw [hr, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hGood_ge : 1 - 2 * ((2 : ℝ) ^ n)⁻¹ ≤ unifProb Good := by linarith
  exact hGood_ge.trans (@unifProb_mono _ _ _ _ _ (Classical.decPred _) fun _ h => h)

end ClassicalLowerBoundTheorem

end Papers.arxiv_2510_03645
