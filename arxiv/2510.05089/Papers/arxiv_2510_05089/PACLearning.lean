module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Cslib.MachineLearning.PACLearning.VersionSpace
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
public import CslibFrontier.MachineLearning.PACLearning.VCUniformConvergence
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Set.Card

/-!
# PAC Learning, VC-Dimension of Majority Ensembles, and Generalization Bounds

This module formalizes Section 2.3 (PAC learning definitions, Claim on VC-dimension of majority
ensembles `H̄`, and Claim `claim:errors` relating generalization and empirical error) of
`arXiv:2510.05089`, directly building on `Cslib.MachineLearning.PACLearning` and
`CslibFrontier.MachineLearning.PACLearning`. It also provides the finite-domain No-Free-Lunch
lower bound and the VC-dimension-3 singleton/co-singleton hypothesis class used to prove the
counterexample to the unadjusted sample-size formula in Corollary `cor:generror`.

## Main definitions

- `PACConceptClass`, `PACSample`, `PACLearner`, `pacError`, `IsPACLearner`, `IsRPACLearner`,
  `VCDim`, `HasFiniteVC`, `empMiscount`, `empError`: 1:1 abbreviations for canonical upstream
  `Cslib.MachineLearning.PACLearning` declarations.
- `majVote`, `majClass`: unweighted majority vote of `T` Boolean hypotheses and the ensemble
  hypothesis class `H̄ = {MAJ(h_1, ..., h_T) | h_i ∈ H}`.
- `singletonClass`: constants, singletons, and co-singletons on `Fin N` (VC-dimension `≤ 3`,
  and exact `= 3` for `N ≥ 3`).

## Main results

- `growthFunction_majClass_le`, `vcDim_majClass_le` (Claim `main.tex:372-374`):
  `Π_{H̄}(m) ≤ Π_H(m)^T` and `vcDim (majClass H T) ≤ ⌊3 T d log (3 T)⌋₊ = Õ(T d)`.
- `vc_generalization_empirical_bound` (`claim:errors`, `main.tex:394-399`):
  `Pr[∃ h ∈ H, err(h) - err̂(h) > η] ≤ 8 (e m / d)^d exp (-m η² / 32)`.
- `vcDim_singletonClass_le`, `vcDim_singletonClass_eq`, `exists_weak_hyp_singletonClass`, and
  `no_free_lunch_uniform`: VC-dimension-3 weak-learnability of all Boolean functions on `Fin N`
  with edge `1 / (2 N)` and the finite-sample No-Free-Lunch error lower bound.
-/

public section

open Finset MeasureTheory Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2510_05089

/-! ### Direct 1:1 recalls of upstream `Cslib.MachineLearning.PACLearning` definitions -/

/-- Concept class over domain `α` with labels in `β` (`Cslib.MachineLearning.PACLearning`). -/
public abbrev PACConceptClass (α β : Type*) := ConceptClass α β

/-- Labeled training sample of size `m` (`Cslib.MachineLearning.PACLearning`). -/
public abbrev PACSample (α β : Type*) (m : ℕ) := LabeledSample α β m

/-- Deterministic learning algorithm mapping `m` examples to a hypothesis. -/
public abbrev PACLearner (α β : Type*) (m : ℕ) := Learner α β m

/-- Generalization error `Pr_{(x,y) ~ D}[h(x) ≠ y]`. -/
public noncomputable abbrev pacError {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (D : Measure (α × β)) (h : α → β) : ℝ≥0∞ := error D h

/-- `(ε, δ)`-PAC learner (`valiant1984theory`, `main.tex:361-366`). -/
public abbrev IsPACLearner {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) (C : ConceptClass α β)
    (𝒟 : Set (Measure (α × β))) : Prop := IsPACLearnerFor m ε δ C 𝒟

/-- Randomized `(ε, δ)`-PAC learner (`Cslib.MachineLearning.PACLearning`). -/
public abbrev IsRPACLearner.{u, v, w} {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (m : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) (C : ConceptClass α β)
    (𝒟 : Set (Measure (α × β))) : Prop := IsRPACLearnerFor.{u, v, w} m ε δ C 𝒟

/-- VC-dimension of a binary concept class (`main.tex:368`). -/
public noncomputable abbrev VCDim {α : Type*} (C : ConceptClass α Bool) : ℕ := vcDim C

/-- Finiteness of the VC-dimension of a binary concept class. -/
public abbrev HasFiniteVC {α : Type*} (C : ConceptClass α Bool) : Prop := HasFiniteVCDim C

/-- Number of misclassified training examples (`Cslib.MachineLearning.PACLearning`). -/
public abbrev empMiscount {α β : Type*} [DecidableEq β] {m : ℕ}
    (h : α → β) (S : LabeledSample α β m) : ℕ := empiricalMiscount h S

/-- Empirical error `Pr_{i ~ [m]}[h(x_i) ≠ y_i]` (`main.tex:388`). -/
public noncomputable abbrev empError {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (h : α → β) (S : LabeledSample α β m) : ℝ≥0∞ := empiricalError h S

/-! ### Majority Vote Ensembles and Claim 10 (`VC-dimension of H̄`) -/

section MajorityVC

/-- Unweighted majority vote of `T` Boolean predictions: outputs `true` iff strictly more than
`T / 2` votes are `true`. -/
@[expose] def majVote (T : ℕ) (v : Fin T → Bool) : Bool :=
  decide (T < 2 * (Finset.univ.filter fun t : Fin T => v t = true).card)

/-- If the majority vote `majVote T v` disagrees with target label `y`, then at most `T / 2`
constituent votes agree with `y`. -/
theorem card_agree_le_half_of_majVote_ne {T : ℕ} {v : Fin T → Bool} {y : Bool}
    (hne : majVote T v ≠ y) :
    ((Finset.univ.filter fun t : Fin T => v t = y).card : ℝ) ≤ (T : ℝ) / 2 := by
  have hpart : (Finset.univ.filter fun t : Fin T => v t = true).card +
      (Finset.univ.filter fun t : Fin T => v t = false).card = T := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      (p := fun t => v t = true)
    have h2 : (Finset.univ.filter fun t : Fin T => ¬ v t = true) =
        Finset.univ.filter fun t : Fin T => v t = false := by
      ext t; simp
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  cases y
  · simp only [majVote, ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hne
    have hle : 2 * (Finset.univ.filter fun t : Fin T => v t = false).card ≤ T := by omega
    have hR : 2 * ((Finset.univ.filter fun t : Fin T => v t = false).card : ℝ) ≤ T := by
      exact_mod_cast hle
    linarith
  · simp only [majVote, ne_eq, Bool.not_eq_true, decide_eq_false_iff_not, not_lt] at hne
    have hR : 2 * ((Finset.univ.filter fun t : Fin T => v t = true).card : ℝ) ≤ T := by
      exact_mod_cast hne
    linarith

/-- The hypothesis class `H̄ = {MAJ(h_1, ..., h_T) | h_i ∈ H}` of `T`-fold majority votes
over `H` (`main.tex:373`). -/
@[expose] def majClass {α : Type*} (H : ConceptClass α Bool) (T : ℕ) : ConceptClass α Bool :=
  {g : α → Bool | ∃ h : Fin T → α → Bool,
    (∀ t, h t ∈ H) ∧ g = fun x => majVote T fun t => h t x}

/-- Growth function of `majClass H T` is at most `(growthFunction H m) ^ T`. -/
theorem growthFunction_majClass_le {α : Type*} (H : ConceptClass α Bool) (T m : ℕ) :
    growthFunction (majClass H T) m ≤ (growthFunction H m) ^ T := by
  classical
  refine growthFunction_le fun x => ?_
  let R : Set (Fin m → Bool) := restriction H x
  let F : Finset (Fin m → Bool) := (Set.toFinite R).toFinset
  let tuples : Finset (Fin T → Fin m → Bool) := Fintype.piFinset fun _ : Fin T => F
  let φ : (Fin T → Fin m → Bool) → (Fin m → Bool) :=
    fun f i => majVote T fun t => f t i
  have hsub : restriction (majClass H T) x ⊆ ↑(tuples.image φ) := by
    intro v hv
    obtain ⟨g, ⟨h, hh, rfl⟩, hgx⟩ := mem_restriction.mp hv
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun t i => h t (x i), ?_, funext fun i => hgx i⟩
    rw [Fintype.mem_piFinset]
    intro t
    exact (Set.Finite.mem_toFinset _).mpr (mem_restriction.mpr ⟨h t, hh t, fun _ => rfl⟩)
  have hncard_le : (restriction (majClass H T) x).ncard ≤ (tuples.image φ).card := by
    calc (restriction (majClass H T) x).ncard
        ≤ (↑(tuples.image φ) : Set (Fin m → Bool)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (tuples.image φ).card := Set.ncard_coe_finset _
  have hcard_F : F.card = R.ncard := (Set.ncard_eq_toFinset_card R (Set.toFinite R)).symm
  calc (restriction (majClass H T) x).ncard
      ≤ (tuples.image φ).card := hncard_le
    _ ≤ tuples.card := Finset.card_image_le
    _ = F.card ^ T := by
        simp only [tuples, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
    _ = R.ncard ^ T := by rw [hcard_F]
    _ ≤ (growthFunction H m) ^ T := Nat.pow_le_pow_left (ncard_restriction_le_growthFunction H x) T

/-- Every set shattered by `majClass H T` has size at most `⌊3 T d log (3 T)⌋₊` when `1 ≤ T` and
`1 ≤ d` (and `0` when `T = 0` or `d = 0`). -/
theorem card_le_of_setShatters_majClass {α : Type*} {H : ConceptClass α Bool} {d T : ℕ}
    (hH : ∀ W : Finset α, SetShatters H ↑W → W.card ≤ d)
    {W : Finset α} (hW : SetShatters (majClass H T) ↑W) :
    W.card ≤ if T = 0 ∨ d = 0 then 0 else ⌊3 * (T : ℝ) * d * Real.log (3 * T)⌋₊ := by
  have h2pow : 2 ^ W.card ≤ (growthFunction H W.card) ^ T := by
    rw [← growthFunction_eq_two_pow_of_setShatters hW]
    exact growthFunction_majClass_le H T W.card
  split_ifs with hzero
  · rcases hzero with rfl | rfl
    · simp only [pow_zero] at h2pow
      by_contra hpos
      have h1 : 1 ≤ W.card := Nat.pos_of_ne_zero (by omega)
      have h2 : 2 ≤ 2 ^ W.card := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos h1)
      omega
    · have hgf1 : growthFunction H W.card ≤ 1 := by
        have h := growthFunction_le_sum_choose hH W.card
        simpa using h
      have h1 : 2 ^ W.card ≤ 1 := h2pow.trans (by simpa using Nat.pow_le_pow_left hgf1 T)
      by_contra hpos
      have hge1 : 1 ≤ W.card := Nat.pos_of_ne_zero (by omega)
      have h2 : 2 ≤ 2 ^ W.card := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hge1)
      omega
  · push Not at hzero
    obtain ⟨hT0, hd0⟩ := hzero
    have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hlog3 : (1 : ℝ) < Real.log (3 * T) := by
      have hexp : Real.exp 1 < 3 * (T : ℝ) := by
        have := Real.exp_one_lt_d9
        nlinarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    refine Nat.le_floor ?_
    by_cases hkd : W.card ≤ d
    · have hkR : (W.card : ℝ) ≤ d := by exact_mod_cast hkd
      have h3T : (1 : ℝ) ≤ 3 * (T : ℝ) * Real.log (3 * T) := by nlinarith
      nlinarith
    · push Not at hkd
      have hkpos : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
      have hsauer : (growthFunction H W.card : ℝ) ≤ (Real.exp 1 * W.card / d) ^ d :=
        growthFunction_le_exp_one_mul_div_pow hH hkd.le
      have hpow_le : (2 : ℝ) ^ W.card ≤ (Real.exp 1 * W.card / d) ^ (T * d) := by
        calc (2 : ℝ) ^ W.card ≤ ((growthFunction H W.card : ℝ)) ^ T := by exact_mod_cast h2pow
          _ ≤ ((Real.exp 1 * W.card / d) ^ d) ^ T :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hsauer T
          _ = (Real.exp 1 * W.card / d) ^ (T * d) := by rw [← pow_mul, mul_comm d T]
      have hu_pos : 0 < Real.exp 1 * W.card / d := by positivity
      have hlog_ineq : (W.card : ℝ) * Real.log 2 ≤
          ((T * d : ℕ) : ℝ) * Real.log (Real.exp 1 * W.card / d) := by
        have h := Real.log_le_log (by positivity) hpow_le
        rwa [Real.log_pow, Real.log_pow] at h
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      set c : ℝ := 2 * Real.exp 1 * T / Real.log 2
      have hc_pos : 0 < c := by positivity
      have hlog_u : Real.log (Real.exp 1 * W.card / d) ≤
          (Real.exp 1 * W.card / d) / c + Real.log c - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hu_pos hc_pos)
        rw [Real.log_div hu_pos.ne' hc_pos.ne'] at h
        linarith
      have huc : ((T * d : ℕ) : ℝ) * ((Real.exp 1 * W.card / d) / c) =
          (W.card : ℝ) * Real.log 2 / 2 := by
        simp only [c, Nat.cast_mul]
        field_simp [hT1, hd1, Real.exp_pos 1, hlog2_pos.ne']
      have hlogc : Real.log c - 1 = Real.log (2 * T / Real.log 2) := by
        have heq : c = Real.exp 1 * (2 * T / Real.log 2) := by simp only [c]; ring
        rw [heq, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
        ring
      have hhalf : (W.card : ℝ) * Real.log 2 / 2 ≤
          (T : ℝ) * d * Real.log (2 * T / Real.log 2) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_u
          (Nat.cast_nonneg (T * d) : (0 : ℝ) ≤ (T * d : ℕ))
        have hrhs : ((T * d : ℕ) : ℝ) * ((Real.exp 1 * W.card / d) / c + Real.log c - 1) =
            (W.card : ℝ) * Real.log 2 / 2 + (T : ℝ) * d * Real.log (2 * T / Real.log 2) := by
          rw [← hlogc]
          linear_combination huc + ((Nat.cast_mul T d : ((T * d : ℕ) : ℝ) = (T : ℝ) * d) *
            (Real.log c - 1))
        linarith
      have h2div : 2 / Real.log 2 < 3 := by
        rw [div_lt_iff₀ hlog2_pos]; linarith
      have hlog_le : Real.log (2 * T / Real.log 2) ≤ Real.log (3 * T) := by
        refine Real.log_le_log (by positivity) ?_
        have : 2 * (T : ℝ) / Real.log 2 = (2 / Real.log 2) * T := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h2div.le (by positivity)
      have hW_le : (W.card : ℝ) ≤ (2 / Real.log 2) * ((T : ℝ) * d * Real.log (3 * T)) := by
        have h1 : (W.card : ℝ) * (Real.log 2 / 2) ≤ (T : ℝ) * d * Real.log (3 * T) := by
          have hTd : (0 : ℝ) ≤ (T : ℝ) * d := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hTd]
        rw [← le_div_iff₀ (by positivity)] at h1
        calc (W.card : ℝ) ≤ (T : ℝ) * d * Real.log (3 * T) / (Real.log 2 / 2) := h1
          _ = (2 / Real.log 2) * ((T : ℝ) * d * Real.log (3 * T)) := by ring
      have hprod_pos : 0 ≤ (T : ℝ) * d * Real.log (3 * T) :=
        mul_nonneg (by positivity) (by linarith)
      calc (W.card : ℝ) ≤ (2 / Real.log 2) * ((T : ℝ) * d * Real.log (3 * T)) := hW_le
        _ ≤ 3 * ((T : ℝ) * d * Real.log (3 * T)) := mul_le_mul_of_nonneg_right h2div.le hprod_pos
        _ = 3 * (T : ℝ) * d * Real.log (3 * T) := by ring

/-- **Claim 10 (`VC-dimension of H̄`, `main.tex:372-374`)**: If `H` has finite VC-dimension `d`,
then `majClass H T` has finite VC-dimension bounded by `⌊3 T d log (3 T)⌋₊` (for `T, d ≥ 1`),
establishing `VC-dim(H̄) = Õ(T · d)`. -/
theorem vcDim_majClass_le {α : Type*} {H : ConceptClass α Bool} (hH : HasFiniteVCDim H) (T : ℕ) :
    HasFiniteVCDim (majClass H T) ∧
      vcDim (majClass H T) ≤
        if T = 0 ∨ vcDim H = 0 then 0
        else ⌊3 * (T : ℝ) * vcDim H * Real.log (3 * T)⌋₊ := by
  have hbound : ∀ W : Finset α, SetShatters (majClass H T) ↑W →
      W.card ≤ if T = 0 ∨ vcDim H = 0 then 0
        else ⌊3 * (T : ℝ) * vcDim H * Real.log (3 * T)⌋₊ :=
    fun W hW => card_le_of_setShatters_majClass (fun V hV => SetShatters.card_le_vcDim hH hV) hW
  refine ⟨hasFiniteVCDim_iff.mpr ⟨_, hbound⟩, ?_⟩
  exact csSup_le' fun _ ⟨_, hWc, hW⟩ => hWc ▸ hbound _ hW

end MajorityVC

/-! ### Claim 11 (`claim:errors`, Generalization Error vs. Empirical Error) -/

section UniformConvergence

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- **Claim 11 (`claim:errors`, `main.tex:394-399`)**: Let `H` have finite VC-dimension at most `d`
with `d ≤ m`. For a randomly chosen i.i.d. training set `S` of size `m` from `D` and any `η > 0`,
`Pr[∃ h ∈ H, err(h) - err̂(h) > η] ≤ 8 (e m / d)^d exp (-m η² / 32)`. -/
theorem vc_generalization_empirical_bound (D : Measure (α × Bool)) [IsProbabilityMeasure D]
    {H : ConceptClass α Bool} {d m : ℕ}
    (hH : ∀ W : Finset α, SetShatters H ↑W → W.card ≤ d) (hdm : d ≤ m)
    {η : ℝ} (hη : 0 < η) :
    Measure.pi (fun _ : Fin m => D)
      {S | ∃ h ∈ H, (error D h).toReal - (empiricalMiscount h S : ℝ) / m > η} ≤
      ENNReal.ofReal (8 * (Real.exp 1 * m / d) ^ d * Real.exp (-(m * η ^ 2 / 32))) := by
  set rhs : ℝ := 8 * (Real.exp 1 * m / d) ^ d * Real.exp (-(m * η ^ 2 / 32))
  -- Trivial when the bound is at least `1`.
  by_cases hbig : 1 ≤ rhs
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hbig)
  push Not at hbig
  -- Otherwise `rhs < 1`, and we reduce directly to `CslibFrontier`'s VC uniform convergence bound.
  have hsub : {S : LabeledSample α Bool m |
        ∃ h ∈ H, (error D h).toReal - (empiricalMiscount h S : ℝ) / m > η} ⊆
      {S : LabeledSample α Bool m |
        ∃ h ∈ H, η ≤ |(empiricalMiscount h S : ℝ) / m - (error D h).toReal|} := by
    rintro S ⟨h, hh, hgt⟩
    refine ⟨h, hh, ?_⟩
    rw [abs_sub_comm]
    exact le_trans hgt.le (le_abs_self _)
  refine (measure_mono hsub).trans ?_
  refine (measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le D H m hη.le).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hgf : (growthFunction H (m + m) : ℝ) ≤ 1 := by
      have := growthFunction_le_sum_choose hH (m + m)
      simpa using this
    have hexp_le : Real.exp (-(m * η ^ 2 / 8)) ≤ Real.exp (-(m * η ^ 2 / 32)) :=
      Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), sq_nonneg η])
    simp only [pow_zero, mul_one, rhs]
    nlinarith [Real.exp_pos (-(m * η ^ 2 / 8)), Real.exp_pos (-(m * η ^ 2 / 32))]
  · have h2m : d ≤ m + m := by omega
    have hsauer : (growthFunction H (m + m) : ℝ) ≤ (Real.exp 1 * (m + m : ℕ) / d) ^ d :=
      growthFunction_le_exp_one_mul_div_pow hH h2m
    have hsplit : (Real.exp 1 * (m + m : ℕ) / d) ^ d =
        (2 : ℝ) ^ d * (Real.exp 1 * m / d) ^ d := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
    have hdmR : (d : ℝ) ≤ m := by exact_mod_cast hdm
    have hge2 : (2 : ℝ) ≤ Real.exp 1 * m / d := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (Real.add_one_le_exp 1)
      rw [le_div_iff₀ hdR]
      nlinarith
    have h2pow_le : (2 : ℝ) ^ d ≤ (Real.exp 1 * m / d) ^ d := pow_le_pow_left₀ zero_le_two hge2 d
    have hbase_pos : 0 < (Real.exp 1 * m / d) ^ d := pow_pos (by positivity) d
    -- From `rhs < 1`, we have `2^d ≤ (e m / d)^d < exp (m η² / 32) / 8 < exp (3 m η² / 32)`.
    have h2_lt_exp : (2 : ℝ) ^ d * Real.exp (-(3 * (m * η ^ 2 / 32))) ≤ 1 := by
      have h1 : (Real.exp 1 * m / d) ^ d * Real.exp (-(m * η ^ 2 / 32)) < 1 / 8 := by
        simp only [rhs] at hbig; linarith
      have h2 : (2 : ℝ) ^ d * Real.exp (-(m * η ^ 2 / 32)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h2pow_le (Real.exp_pos (-(m * η ^ 2 / 32))).le
        linarith
      have h3 : Real.exp (-(3 * (m * η ^ 2 / 32))) ≤ Real.exp (-(m * η ^ 2 / 32)) :=
        Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), sq_nonneg η])
      calc (2 : ℝ) ^ d * Real.exp (-(3 * (m * η ^ 2 / 32)))
          ≤ (2 : ℝ) ^ d * Real.exp (-(m * η ^ 2 / 32)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 1 := h2
    have hexp_split : Real.exp (-(m * η ^ 2 / 8)) =
        Real.exp (-(3 * (m * η ^ 2 / 32))) * Real.exp (-(m * η ^ 2 / 32)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 4 * (growthFunction H (m + m) : ℝ) * Real.exp (-(m * η ^ 2 / 8))
        ≤ 4 * ((2 : ℝ) ^ d * (Real.exp 1 * m / d) ^ d) * Real.exp (-(m * η ^ 2 / 8)) := by
          rw [← hsplit]; gcongr
      _ = 4 * ((2 : ℝ) ^ d * Real.exp (-(3 * (m * η ^ 2 / 32)))) *
            ((Real.exp 1 * m / d) ^ d * Real.exp (-(m * η ^ 2 / 32))) := by
          rw [hexp_split]; ring
      _ ≤ 4 * 1 * ((Real.exp 1 * m / d) ^ d * Real.exp (-(m * η ^ 2 / 32))) := by gcongr
      _ ≤ 8 * (Real.exp 1 * m / d) ^ d * Real.exp (-(m * η ^ 2 / 32)) := by
          nlinarith [mul_pos hbase_pos (Real.exp_pos (-(m * η ^ 2 / 32)))]

end UniformConvergence

/-! ### Finite-Domain No-Free-Lunch and VC-Dimension-3 Weak-Learner Class -/

section NoFreeLunch

/-- The hypothesis class on `Fin N` consisting of the two constant functions, all singletons, and
all co-singletons. It has VC-dimension `≤ 3` (equal to `3` for `N ≥ 3`) independent of `N`, yet
admits a `1 / (2 N)`-weak learner for ALL Boolean functions on `Fin N`. -/
@[expose] def singletonClass (N : ℕ) : ConceptClass (Fin N) Bool :=
  {h : Fin N → Bool |
    h = (fun _ => false) ∨ h = (fun _ => true) ∨
      (∃ i : Fin N, h = fun x => decide (x = i)) ∨
      (∃ i : Fin N, h = fun x => decide (x ≠ i))}

/-- Every set shattered by `singletonClass N` has cardinality at most `3`. -/
theorem card_le_three_of_setShatters_singletonClass {N : ℕ} {W : Finset (Fin N)}
    (hW : SetShatters (singletonClass N) ↑W) : W.card ≤ 3 := by
  classical
  by_contra hgt
  push Not at hgt
  -- Extract 4 distinct elements `a, b, c, d ∈ W`.
  have h1 : 0 < W.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (W.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp h2
  have hb : b ∈ W := Finset.mem_of_mem_erase hb'
  have hab : b ≠ a := Finset.ne_of_mem_erase hb'
  have h3 : 0 < ((W.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp h3
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc'
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc')
  have hc : c ∈ W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')
  have h4 : 0 < (((W.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  obtain ⟨d, hd'⟩ := Finset.card_pos.mp h4
  have hdc : d ≠ c := Finset.ne_of_mem_erase hd'
  have hdb : d ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd')
  have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd'))
  have hd : d ∈ W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd'))
  -- Require `{a, b}` to be labeled `true` and `{c, d}` to be labeled `false`.
  obtain ⟨h, hh, hsh⟩ := hW ({a, b} : Set (Fin N)) (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›)
  have hmem (x : Fin N) (hx : x ∈ W) : h x = true ↔ x = a ∨ x = b := by
    have := congrArg (fun s : Set (Fin N) => x ∈ s) hsh
    simpa [Finset.mem_coe.mpr hx] using this
  have hha : h a = true := (hmem a ha).mpr (Or.inl rfl)
  have hhb : h b = true := (hmem b hb).mpr (Or.inr rfl)
  have hhc : h c = false := Bool.eq_false_iff.mpr fun ht => by
    rcases (hmem c hc).mp ht with h1 | h2
    · exact hca h1
    · exact hcb h2
  have hhd : h d = false := Bool.eq_false_iff.mpr fun ht => by
    rcases (hmem d hd).mp ht with h1 | h2
    · exact hda h1
    · exact hdb h2
  rcases hh with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp at hha
  · simp at hhc
  · simp only [decide_eq_true_eq] at hha hhb
    exact hab (hhb.trans hha.symm)
  · simp only [decide_eq_false_iff_not, not_not] at hhc hhd
    exact hdc (hhd.trans hhc.symm)

/-- For `N ≥ 3`, `vcDim (singletonClass N) = 3`. -/
theorem vcDim_singletonClass_eq {N : ℕ} (hN : 3 ≤ N) : vcDim (singletonClass N) = 3 := by
  have hfin : HasFiniteVCDim (singletonClass N) :=
    hasFiniteVCDim_iff.mpr ⟨3, fun _ hW => card_le_three_of_setShatters_singletonClass hW⟩
  refine le_antisymm (csSup_le' fun _ ⟨_, hWc, hW⟩ =>
    hWc ▸ card_le_three_of_setShatters_singletonClass hW) ?_
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let c : Fin N := ⟨2, by omega⟩
  let W : Finset (Fin N) := {a, b, c}
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hcard : W.card = 3 := by
    simp [W, hab, hac, hbc]
  have hsh : SetShatters (singletonClass N) ↑W := by
    classical
    intro T hT
    have hfinT : T.Finite := (Finset.finite_toSet W).subset hT
    set F : Finset (Fin N) := hfinT.toFinset
    have hFW : F ⊆ W := fun x hx => Finset.mem_coe.mp (hT ((Set.Finite.mem_toFinset _).mp hx))
    have hFcard : F.card ≤ 3 := (Finset.card_le_card hFW).trans_eq hcard
    have hFcoe : (F : Set (Fin N)) = T := Set.Finite.coe_toFinset hfinT
    rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 by omega) with
      h0 | h1 | h2 | h3
    · refine ⟨fun _ => false, Or.inl rfl, ?_⟩
      have hFe : F = ∅ := Finset.card_eq_zero.mp h0
      rw [← hFcoe, hFe]; ext x; simp
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      refine ⟨fun x => decide (x = i), Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), ?_⟩
      rw [← hFcoe, hi]
      have hiW : i ∈ W := hFW (by simp [hi])
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
        Finset.mem_coe, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hiW⟩⟩
    · have hcompl : (W \ F).card = 1 := by
        rw [Finset.card_sdiff_of_subset hFW, hcard, h2]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
      refine ⟨fun x => decide (x ≠ i), Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)), ?_⟩
      rw [← hFcoe]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
        Finset.mem_coe]
      constructor
      · rintro ⟨hne, hxW⟩
        by_contra hxF
        have : x ∈ W \ F := Finset.mem_sdiff.mpr ⟨hxW, hxF⟩
        rw [hi, Finset.mem_singleton] at this
        exact hne this
      · intro hxF
        refine ⟨?_, hFW hxF⟩
        rintro rfl
        have : x ∈ W \ F := by rw [hi]; exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp this).2 hxF
    · have hFeq : F = W := Finset.eq_of_subset_of_card_le hFW (by omega)
      refine ⟨fun _ => true, Or.inr (Or.inl rfl), ?_⟩
      rw [← hFcoe, hFeq]; ext x; simp
  have hle := SetShatters.card_le_vcDim hfin hsh
  omega

/-- Every target function `f : Fin N → Bool` (`N ≥ 1`) and every unit-sum weight vector `D` on
`Fin N` admits a hypothesis `h ∈ singletonClass N` with agreement weight at least
`1 / 2 + 1 / (2 N)` (i.e., edge `γ = 1 / (2 N)`). -/
theorem exists_weak_hyp_singletonClass {N : ℕ} (hN : 0 < N) (f : Fin N → Bool)
    (D : Fin N → ℝ) (hD1 : ∑ i : Fin N, D i = 1) :
    ∃ h ∈ singletonClass N, 1 / 2 + 1 / (2 * (N : ℝ)) ≤ ∑ i with h i = f i, D i := by
  classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set p1 : ℝ := ∑ i with f i = true, D i
  set p0 : ℝ := ∑ i with f i = false, D i
  have hp_sum : p1 + p0 = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i => f i = true) (f := D)
    have hfilt : (Finset.univ.filter fun i : Fin N => ¬ f i = true) =
        Finset.univ.filter fun i : Fin N => f i = false := by ext i; simp
    rw [hfilt, hD1] at h
    exact h
  by_cases h1 : 1 / 2 + 1 / (2 * (N : ℝ)) ≤ p1
  · refine ⟨fun _ => true, Or.inr (Or.inl rfl), ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin N => true = f i) =
        Finset.univ.filter fun i : Fin N => f i = true := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
    rw [hfilt]; exact h1
  · by_cases h0 : 1 / 2 + 1 / (2 * (N : ℝ)) ≤ p0
    · refine ⟨fun _ => false, Or.inl rfl, ?_⟩
      have hfilt : (Finset.univ.filter fun i : Fin N => false = f i) =
          Finset.univ.filter fun i : Fin N => f i = false := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
      rw [hfilt]; exact h0
    · push Not at h1 h0
      -- Pigeonhole: some `i₀ : Fin N` has `D i₀ ≥ 1 / N`.
      have hex : ∃ i₀ : Fin N, 1 / (N : ℝ) ≤ D i₀ := by
        by_contra hall
        push Not at hall
        have hlt : ∑ i : Fin N, D i < ∑ _i : Fin N, (1 / (N : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
            fun i _ => hall i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hN0.ne'] at hlt
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      cases hf : f i₀
      · -- `f i₀ = false`: take co-singleton `fun x => decide (x ≠ i₀)`.
        refine ⟨fun x => decide (x ≠ i₀), Or.inr (Or.inr (Or.inr ⟨i₀, rfl⟩)), ?_⟩
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => f i = true) {i₀} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp [hf]
        have hfilt : (Finset.univ.filter fun i : Fin N => decide (i ≠ i₀) = f i) =
            (Finset.univ.filter fun i : Fin N => f i = true) ∪ {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton]
          by_cases heq : i = i₀
          · subst heq; simp [hf]
          · simp [heq]
        rw [hfilt, Finset.sum_union hdisj, Finset.sum_singleton]
        change 1 / 2 + 1 / (2 * (N : ℝ)) ≤ p1 + D i₀
        have hp1_gt : 1 / 2 - 1 / (2 * (N : ℝ)) < p1 := by linarith
        have hstep : (1 : ℝ) / N = 2 * (1 / (2 * N)) := by field_simp
        linarith
      · -- `f i₀ = true`: take singleton `fun x => decide (x = i₀)`.
        refine ⟨fun x => decide (x = i₀), Or.inr (Or.inr (Or.inl ⟨i₀, rfl⟩)), ?_⟩
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => f i = false) {i₀} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp [hf]
        have hfilt : (Finset.univ.filter fun i : Fin N => decide (i = i₀) = f i) =
            (Finset.univ.filter fun i : Fin N => f i = false) ∪ {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton]
          by_cases heq : i = i₀
          · subst heq; simp [hf]
          · simp [heq]
        rw [hfilt, Finset.sum_union hdisj, Finset.sum_singleton]
        change 1 / 2 + 1 / (2 * (N : ℝ)) ≤ p0 + D i₀
        have hp0_gt : 1 / 2 - 1 / (2 * (N : ℝ)) < p0 := by linarith
        have hstep : (1 : ℝ) / N = 2 * (1 / (2 * N)) := by field_simp
        linarith

/-- **Finite-domain No-Free-Lunch theorem**: for ANY deterministic learner `A` taking `m` labeled
examples on `Fin N` with `2 * m ≤ N` (`0 < N`), there exists a target concept `f : Fin N → Bool`
whose failure probability under `m` i.i.d. uniform examples exceeds `1 / 8` for error threshold
`1 / 8` (in fact `Pr_{S ~ Unif^m}[err_Unif(A(S), f) > 1 / 8] ≥ 1 / 8`). -/
theorem no_free_lunch_uniform {N m : ℕ} (hN : 0 < N) (h2m : 2 * m ≤ N)
    (A : LabeledSample (Fin N) Bool m → (Fin N → Bool)) :
    ∃ f : Fin N → Bool,
      (1 / 8 : ℝ) ≤
        ((Finset.univ.filter fun xs : Fin m → Fin N =>
          (1 / 8 : ℝ) <
            ((Finset.univ.filter fun x : Fin N =>
              A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N).card : ℝ) / (N ^ m : ℝ) := by
  classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNm0 : (0 : ℝ) < (N ^ m : ℝ) := pow_pos hN0 m
  have h2N0 : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  -- For a fixed sample tuple `xs` and an unseen point `x ∉ range xs`, pairing `f` with `flip x f`
  -- leaves `S = fun i => (xs i, f (xs i))` unchanged and flips `f x`, so exactly half of all `f`
  -- disagree with `A(S)` at `x`.
  have hpair_unseen : ∀ (xs : Fin m → Fin N) (x : Fin N),
      (∀ i : Fin m, xs i ≠ x) →
      ∑ f : Fin N → Bool, (if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) =
        (2 ^ N : ℝ) / 2 := by
    intro xs x hx
    let flip : (Fin N → Bool) → (Fin N → Bool) := fun f y => if y = x then !f y else f y
    have hflip_inv : Function.Involutive flip := fun f => by
      funext y; simp only [flip]; split_ifs <;> simp
    have hflip_sample : ∀ f : Fin N → Bool,
        (fun i => (xs i, flip f (xs i))) = fun i => (xs i, f (xs i)) := fun f => by
      funext i; simp [flip, hx i]
    have hsum_flip : ∑ f : Fin N → Bool,
          (if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) =
        ∑ f : Fin N → Bool,
          (if A (fun i => (xs i, flip f (xs i))) x ≠ flip f x then (1 : ℝ) else 0) :=
      (Fintype.sum_equiv (Function.Involutive.toPerm flip hflip_inv) _ _ fun _ => rfl).symm
    have hadd : ∑ f : Fin N → Bool,
          ((if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) +
           (if A (fun i => (xs i, f (xs i))) x ≠ !f x then (1 : ℝ) else 0)) =
        (2 ^ N : ℝ) := by
      have hpt : ∀ f : Fin N → Bool,
          (if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) +
          (if A (fun i => (xs i, f (xs i))) x ≠ !f x then (1 : ℝ) else 0) = 1 := fun f => by
        cases A (fun i => (xs i, f (xs i))) x <;> cases f x <;> norm_num
      simp_rw [hpt]
      simp
    have hsum_eq : ∑ f : Fin N → Bool,
          (if A (fun i => (xs i, flip f (xs i))) x ≠ flip f x then (1 : ℝ) else 0) =
        ∑ f : Fin N → Bool,
          (if A (fun i => (xs i, f (xs i))) x ≠ !f x then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hflip_sample f]; simp [flip]
    rw [Finset.sum_add_distrib] at hadd
    linarith
  -- Average over all `f : Fin N → Bool` and all `xs : Fin m → Fin N` is at least `1 / 4`.
  have havg_ge : (1 / 4 : ℝ) * (2 ^ N : ℝ) * (N ^ m : ℝ) ≤
      ∑ f : Fin N → Bool, ∑ xs : Fin m → Fin N,
        ((Finset.univ.filter fun x : Fin N =>
          A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N := by
    rw [Finset.sum_comm]
    have hinner : ∀ xs : Fin m → Fin N,
        (1 / 4 : ℝ) * (2 ^ N : ℝ) ≤
          ∑ f : Fin N → Bool,
            ((Finset.univ.filter fun x : Fin N =>
              A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N := fun xs => by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ← Finset.sum_div]
      rw [Finset.sum_comm, le_div_iff₀ hN0]
      let unseen : Finset (Fin N) := Finset.univ.filter fun x => ∀ i : Fin m, xs i ≠ x
      have hunseen_card : N - m ≤ unseen.card := by
        have hcompl : Finset.univ \ unseen ⊆ Finset.univ.image xs := by
          intro x hx
          have hnot : ¬ (∀ i : Fin m, xs i ≠ x) := by
            intro hall
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
          push Not at hnot
          obtain ⟨i, hi⟩ := hnot
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
        have hle : (Finset.univ \ unseen).card ≤ m :=
          (Finset.card_le_card hcompl).trans (Finset.card_image_le.trans_eq (by simp))
        have hpart : unseen.card + (Finset.univ \ unseen).card = N := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          have : unseen.card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
          omega
        omega
      have hge_unseen : (unseen.card : ℝ) * ((2 ^ N : ℝ) / 2) ≤
          ∑ x : Fin N, ∑ f : Fin N → Bool,
            (if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) := by
        calc (unseen.card : ℝ) * ((2 ^ N : ℝ) / 2)
            = ∑ _x ∈ unseen, ((2 ^ N : ℝ) / 2) := by simp
          _ = ∑ x ∈ unseen, ∑ f : Fin N → Bool,
                (if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun x hx => (hpair_unseen xs x (Finset.mem_filter.mp hx).2).symm
          _ ≤ ∑ x : Fin N, ∑ f : Fin N → Bool,
                (if A (fun i => (xs i, f (xs i))) x ≠ f x then (1 : ℝ) else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hN2 : (N : ℝ) / 2 ≤ unseen.card := by
        have h1 : (N : ℝ) ≤ 2 * (N - m : ℕ) := by
          exact_mod_cast (by omega : N ≤ 2 * (N - m))
        have h2 : ((N - m : ℕ) : ℝ) ≤ unseen.card := by exact_mod_cast hunseen_card
        linarith
      nlinarith
    calc (1 / 4 : ℝ) * (2 ^ N : ℝ) * (N ^ m : ℝ)
        = ∑ _xs : Fin m → Fin N, (1 / 4 : ℝ) * (2 ^ N : ℝ) := by
          simp; ring
      _ ≤ ∑ xs : Fin m → Fin N, ∑ f : Fin N → Bool,
            ((Finset.univ.filter fun x : Fin N =>
              A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N :=
          Finset.sum_le_sum fun xs _ => hinner xs
  -- Pigeonhole over `f : Fin N → Bool`: some `f` achieves expected error `≥ 1 / 4`.
  have hex_f : ∃ f : Fin N → Bool,
      (1 / 4 : ℝ) * (N ^ m : ℝ) ≤
        ∑ xs : Fin m → Fin N,
          ((Finset.univ.filter fun x : Fin N =>
            A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N := by
    by_contra hall
    push Not at hall
    have hlt : ∑ f : Fin N → Bool, ∑ xs : Fin m → Fin N,
          ((Finset.univ.filter fun x : Fin N =>
            A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N <
        ∑ _f : Fin N → Bool, (1 / 4 : ℝ) * (N ^ m : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hall f
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
    linarith
  obtain ⟨f, hf⟩ := hex_f
  refine ⟨f, ?_⟩
  -- Reverse Markov: each `err ≤ 1`, so `err ≤ 1/8 + 1_{err > 1/8}`.
  have hmarkov : ∑ xs : Fin m → Fin N,
        ((Finset.univ.filter fun x : Fin N =>
          A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N ≤
      (1 / 8 : ℝ) * (N ^ m : ℝ) +
        ((Finset.univ.filter fun xs : Fin m → Fin N =>
          (1 / 8 : ℝ) <
            ((Finset.univ.filter fun x : Fin N =>
              A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N).card : ℝ) := by
    have hpt : ∀ xs : Fin m → Fin N,
        ((Finset.univ.filter fun x : Fin N =>
          A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N ≤
        1 / 8 + if (1 / 8 : ℝ) <
            ((Finset.univ.filter fun x : Fin N =>
              A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N then 1 else 0 := fun xs => by
      split_ifs with hgt
      · have hle1 : ((Finset.univ.filter fun x : Fin N =>
            A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N ≤ 1 := by
          rw [div_le_one hN0]
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
        linarith
      · push Not at hgt; linarith
    calc ∑ xs : Fin m → Fin N,
          ((Finset.univ.filter fun x : Fin N =>
            A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N
        ≤ ∑ xs : Fin m → Fin N,
            (1 / 8 + if (1 / 8 : ℝ) <
              ((Finset.univ.filter fun x : Fin N =>
                A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun xs _ => hpt xs
      _ = (1 / 8 : ℝ) * (N ^ m : ℝ) +
            ((Finset.univ.filter fun xs : Fin m → Fin N =>
              (1 / 8 : ℝ) <
                ((Finset.univ.filter fun x : Fin N =>
                  A (fun i => (xs i, f (xs i))) x ≠ f x).card : ℝ) / N).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          simp [mul_comm]
  rw [le_div_iff₀ hNm0]
  linarith

/-- **Randomized finite-domain No-Free-Lunch theorem**: for ANY randomized learner
`B : LabeledSample (Fin N) Bool m → PMF (Fin N → Bool)` with `2 * m ≤ N` (`0 < N`), there exists
a target function `f : Fin N → Bool` whose joint failure probability over `S ~ Unif^m` and
`h ~ B(S)` for error threshold `1 / 8` is at least `1 / 8`. -/
theorem no_free_lunch_uniform_randomized {N m : ℕ} (hN : 0 < N) (h2m : 2 * m ≤ N)
    (B : LabeledSample (Fin N) Bool m → PMF (Fin N → Bool)) :
    ∃ f : Fin N → Bool,
      (1 / 8 : ℝ) ≤
        (∑ xs : Fin m → Fin N,
          ((B (fun i => (xs i, f (xs i)))).toOuterMeasure
            {h : Fin N → Bool | (1 / 8 : ℝ) <
              ((Finset.univ.filter fun x : Fin N => h x ≠ f x).card : ℝ) / N}).toReal) /
          (N ^ m : ℝ) := by
  classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNm0 : (0 : ℝ) < (N ^ m : ℝ) := pow_pos hN0 m
  have h2N0 : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  let errF (f h : Fin N → Bool) : ℝ :=
    ((Finset.univ.filter fun x : Fin N => h x ≠ f x).card : ℝ) / N
  let expErr (xs : Fin m → Fin N) (f : Fin N → Bool) : ℝ :=
    ∑ h : Fin N → Bool, (B (fun i => (xs i, f (xs i))) h).toReal * errF f h
  have hpair_unseen : ∀ (xs : Fin m → Fin N) (x : Fin N), (∀ i : Fin m, xs i ≠ x) →
      ∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
        (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0) =
        (2 ^ N : ℝ) / 2 := by
    intro xs x hx
    let flip : (Fin N → Bool) → (Fin N → Bool) := fun f y => if y = x then !f y else f y
    have hflip_inv : Function.Involutive flip := fun f => by
      funext y; simp only [flip]; split_ifs <;> simp
    have hflip_sample : ∀ f : Fin N → Bool,
        (fun i => (xs i, flip f (xs i))) = fun i => (xs i, f (xs i)) := fun f => by
      funext i; simp [flip, hx i]
    have hsum_flip :
        (∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
          (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0)) =
        ∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
          (B (fun i => (xs i, flip f (xs i))) h).toReal *
            (if h x ≠ flip f x then (1 : ℝ) else 0) :=
      (Fintype.sum_equiv (Function.Involutive.toPerm flip hflip_inv) _ _ fun _ => rfl).symm
    have hsum_eq :
        (∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
          (B (fun i => (xs i, flip f (xs i))) h).toReal *
            (if h x ≠ flip f x then (1 : ℝ) else 0)) =
        ∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
          (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ !f x then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun h _ => ?_
      rw [hflip_sample f]; simp [flip]
    have hadd :
        (∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
          (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0)) +
        (∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
          (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ !f x then (1 : ℝ) else 0)) =
        (2 ^ N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ f : Fin N → Bool,
          (∑ h : Fin N → Bool,
            (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0)) +
          (∑ h : Fin N → Bool,
            (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ !f x then (1 : ℝ) else 0)) =
          1 := fun f => by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ h : Fin N → Bool,
            (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0) +
            (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ !f x then (1 : ℝ) else 0) =
            (B (fun i => (xs i, f (xs i))) h).toReal := fun h => by
          cases h x <;> cases f x <;> simp
        simp_rw [hpt]
        have hts := (B (fun i => (xs i, f (xs i)))).tsum_coe
        rw [tsum_fintype] at hts
        have hto := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at hto
        exact hto
      simp_rw [hinner]
      simp
    linarith
  have havg_ge : (1 / 4 : ℝ) * (2 ^ N : ℝ) * (N ^ m : ℝ) ≤
      ∑ f : Fin N → Bool, ∑ xs : Fin m → Fin N, expErr xs f := by
    rw [Finset.sum_comm]
    have hinner : ∀ xs : Fin m → Fin N, (1 / 4 : ℝ) * (2 ^ N : ℝ) ≤
        ∑ f : Fin N → Bool, expErr xs f := fun xs => by
      have hexp : ∀ f : Fin N → Bool, expErr xs f =
          (∑ x : Fin N, ∑ h : Fin N → Bool,
            (B (fun i => (xs i, f (xs i))) h).toReal *
              (if h x ≠ f x then (1 : ℝ) else 0)) / N := fun f => by
        simp only [expErr, errF, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
        simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
        congr 1
        exact Finset.sum_comm
      simp_rw [hexp, ← Finset.sum_div]
      rw [Finset.sum_comm, le_div_iff₀ hN0]
      let unseen : Finset (Fin N) := Finset.univ.filter fun x => ∀ i : Fin m, xs i ≠ x
      have hunseen_card : N - m ≤ unseen.card := by
        have hcompl : Finset.univ \ unseen ⊆ Finset.univ.image xs := by
          intro x hx
          have hnot : ¬ (∀ i : Fin m, xs i ≠ x) := fun hall =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
          push Not at hnot
          obtain ⟨i, hi⟩ := hnot
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
        have hle : (Finset.univ \ unseen).card ≤ m :=
          (Finset.card_le_card hcompl).trans (Finset.card_image_le.trans_eq (by simp))
        have hpart : unseen.card + (Finset.univ \ unseen).card = N := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          have : unseen.card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
          omega
        omega
      have hge_unseen : (unseen.card : ℝ) * ((2 ^ N : ℝ) / 2) ≤
          ∑ x : Fin N, ∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
            (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0) := by
        calc (unseen.card : ℝ) * ((2 ^ N : ℝ) / 2)
            = ∑ _x ∈ unseen, ((2 ^ N : ℝ) / 2) := by simp
          _ = ∑ x ∈ unseen, ∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
                (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun x hx => (hpair_unseen xs x (Finset.mem_filter.mp hx).2).symm
          _ ≤ ∑ x : Fin N, ∑ f : Fin N → Bool, ∑ h : Fin N → Bool,
                (B (fun i => (xs i, f (xs i))) h).toReal * (if h x ≠ f x then (1 : ℝ) else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hN2 : (N : ℝ) / 2 ≤ unseen.card := by
        have h1 : (N : ℝ) ≤ 2 * (N - m : ℕ) := by exact_mod_cast (by omega : N ≤ 2 * (N - m))
        have h2 : ((N - m : ℕ) : ℝ) ≤ unseen.card := by exact_mod_cast hunseen_card
        linarith
      nlinarith
    calc (1 / 4 : ℝ) * (2 ^ N : ℝ) * (N ^ m : ℝ)
        = ∑ _xs : Fin m → Fin N, (1 / 4 : ℝ) * (2 ^ N : ℝ) := by simp; ring
      _ ≤ ∑ xs : Fin m → Fin N, ∑ f : Fin N → Bool, expErr xs f :=
          Finset.sum_le_sum fun xs _ => hinner xs
  have hex_f : ∃ f : Fin N → Bool,
      (1 / 4 : ℝ) * (N ^ m : ℝ) ≤ ∑ xs : Fin m → Fin N, expErr xs f := by
    by_contra hall
    push Not at hall
    have hlt : ∑ f : Fin N → Bool, ∑ xs : Fin m → Fin N, expErr xs f <
        ∑ _f : Fin N → Bool, (1 / 4 : ℝ) * (N ^ m : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hall f
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
    linarith
  obtain ⟨f, hf⟩ := hex_f
  refine ⟨f, ?_⟩
  have hrev : ∀ xs : Fin m → Fin N,
      expErr xs f ≤ (1 / 8 : ℝ) +
        ((B (fun i => (xs i, f (xs i)))).toOuterMeasure
          {h : Fin N → Bool | (1 / 8 : ℝ) < errF f h}).toReal := fun xs => by
    set q := B (fun i => (xs i, f (xs i)))
    have hprob : (q.toOuterMeasure {h : Fin N → Bool | (1 / 8 : ℝ) < errF f h}).toReal =
        ∑ h : Fin N → Bool, (q h).toReal * (if (1 / 8 : ℝ) < errF f h then 1 else 0) := by
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun h _ => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    have hsum1 : ∑ h : Fin N → Bool, (q h).toReal = 1 := by
      have hts := q.tsum_coe
      rw [tsum_fintype] at hts
      have hto := congrArg ENNReal.toReal hts
      rwa [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at hto
    rw [hprob]
    calc expErr xs f
        ≤ ∑ h : Fin N → Bool, (q h).toReal *
            ((1 / 8 : ℝ) + if (1 / 8 : ℝ) < errF f h then 1 else 0) := by
          refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hgt
          · have hle1 : errF f h ≤ 1 := by
              simp only [errF]
              rw [div_le_one hN0]
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
            linarith
          · push Not at hgt; linarith
      _ = (1 / 8 : ℝ) +
            ∑ h : Fin N → Bool, (q h).toReal * (if (1 / 8 : ℝ) < errF f h then 1 else 0) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  have hsum_rev : ∑ xs : Fin m → Fin N, expErr xs f ≤
      (1 / 8 : ℝ) * (N ^ m : ℝ) +
        ∑ xs : Fin m → Fin N,
          ((B (fun i => (xs i, f (xs i)))).toOuterMeasure
            {h : Fin N → Bool | (1 / 8 : ℝ) < errF f h}).toReal := by
    calc ∑ xs : Fin m → Fin N, expErr xs f
        ≤ ∑ xs : Fin m → Fin N, ((1 / 8 : ℝ) +
            ((B (fun i => (xs i, f (xs i)))).toOuterMeasure
              {h : Fin N → Bool | (1 / 8 : ℝ) < errF f h}).toReal) :=
          Finset.sum_le_sum fun xs _ => hrev xs
      _ = (1 / 8 : ℝ) * (N ^ m : ℝ) +
            ∑ xs : Fin m → Fin N,
              ((B (fun i => (xs i, f (xs i)))).toOuterMeasure
                {h : Fin N → Bool | (1 / 8 : ℝ) < errF f h}).toReal := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          ring
  rw [le_div_iff₀ hNm0]
  linarith

end NoFreeLunch

end Papers.arxiv_2510_05089
