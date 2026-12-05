module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "On the $L^p$ Norms of Random
   Exponential Sums and the Metric Domination Principle over the Simple Random Walk",
   arXiv:2512.16124, https://arxiv.org/abs/2512.16124. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset

/-!
# Simple Random Walk and Collision Probability Kernel

This module formalizes Section 2 (Preliminaries) of Yunfan Zhao,
*On the $L^p$ Norms of Random Exponential Sums and the Metric Domination Principle over the
Simple Random Walk* (`arXiv:2512.16124`), under standard Lean axioms.

## Main Definitions

* `RademacherStep`: the discrete step alphabet `{-1, 1} ⊂ ℤ`.
* `stepMeasure`: the uniform probability measure on `RademacherStep`.
* `WalkSpace`: the infinite product sample space `ℕ → RademacherStep`.
* `cylinderSet`: finite-dimensional cylinder events on `WalkSpace`.
* `walkMeasure`: the product probability measure on `WalkSpace`.
* `walkStep`: the `i`-th coordinate Rademacher increment `ω i : ℤ`.
* `simpleRandomWalk`: the simple random walk `R_n(ω) = ∑_{i=1}^n X_i(ω)` with `R_0(ω) = 0`.
* `balancedSequences`: finite balanced Rademacher sequences `v ∈ {-1, 1}^d` with `∑ i, v i = 0`.
* `collisionKernel`: the return probability kernel `K(d) = ℙ(R_d = 0)`.

## Main Results

* `walkMeasure_finiteSum_eq_zero`: `ℙ(S_d = 0) = |A_d| 2^{-d}`.
* `card_balancedSequences_odd` and `card_balancedSequences_even`: exact cardinality of `A_d`.
* `centralBinom_mul_four_pow_le`: inductive upper bound
  `Nat.choose (2 * n) n * 4^{-n} ≤ (2 * n + 1)^{-1/2}`.
* `collisionKernel_odd`, `collisionKernel_even`, `collisionKernel_le_rpow`, and
  `collisionKernel_le_decay`: exact evaluation and `O(d^{-1/2})` decay of `K(d)`.
* `walkMeasure_sub_eq_zero` and `walkMeasure_sub_eq_zero_symm`: stationarity and symmetry of
  increment return probabilities `ℙ(R_k - R_j = 0) = K(|k - j|)`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16124

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Step Space, Product Measure, and Simple Random Walk -/

/-- The discrete Rademacher step space `E = {-1, 1} ⊂ ℤ`. -/
abbrev RademacherStep : Type := ({-1, 1} : Set ℤ)

/-- Equivalence between `RademacherStep` and `Bool` sending `1` to `true` and `-1` to `false`. -/
private def rademacherEquivBool : RademacherStep ≃ Bool where
  toFun x := decide ((x : ℤ) = 1)
  invFun b := if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  right_inv b := by
    cases b <;> simp

private lemma card_rademacherStep : Fintype.card RademacherStep = 2 := by
  rw [Fintype.card_congr rademacherEquivBool, Fintype.card_bool]

/-- The uniform probability measure on `RademacherStep = {-1, 1}`. -/
noncomputable def stepMeasure : Measure RademacherStep :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset RademacherStep)

theorem stepMeasure_def :
    stepMeasure = MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset RademacherStep) :=
  rfl

instance instIsProbabilityMeasureStepMeasure : IsProbabilityMeasure stepMeasure := by
  refine ⟨?_⟩
  rw [stepMeasure, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard : (Finset.univ : Finset RademacherStep).card ≠ 0 := by
    rw [Finset.card_univ, card_rademacherStep]
    norm_num
  simp [ENNReal.div_self]

@[simp]
theorem stepMeasure_apply_singleton (x : RademacherStep) :
    stepMeasure {x} = (2 : ℝ≥0∞)⁻¹ := by
  rw [stepMeasure, MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
    Finset.card_univ, card_rademacherStep]
  norm_num

/-- The infinite product sample space `Ω = E^ℕ` for the simple random walk. -/
abbrev WalkSpace : Type := ℕ → RademacherStep

/-- Cylinder set on `WalkSpace` determined by coordinates in `I : Finset ℕ`. -/
def cylinderSet (I : Finset ℕ) (A : Set (I → RademacherStep)) : Set WalkSpace :=
  MeasureTheory.cylinder I A

theorem cylinderSet_def (I : Finset ℕ) (A : Set (I → RademacherStep)) :
    cylinderSet I A = MeasureTheory.cylinder I A :=
  rfl

/-- The infinite product probability measure `ℙ = stepMeasure^{⊗ ℕ}` on `WalkSpace`. -/
noncomputable def walkMeasure : Measure WalkSpace :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)

theorem walkMeasure_def :
    walkMeasure = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ stepMeasure) :=
  rfl

instance instIsProbabilityMeasureWalkMeasure : IsProbabilityMeasure walkMeasure := by
  rw [walkMeasure_def]
  infer_instance

/-- The `i`-th coordinate Rademacher random variable `X_i(ω) = ω_i ∈ {-1, 1}`. -/
def walkStep (i : ℕ) (ω : WalkSpace) : ℤ :=
  (ω i : ℤ)

@[simp]
theorem walkStep_apply (i : ℕ) (ω : WalkSpace) : walkStep i ω = (ω i : ℤ) :=
  rfl

/-- The simple random walk `R_n(ω) = ∑_{i=1}^n X_i(ω)` with `R_0(ω) = 0`. -/
def simpleRandomWalk (n : ℕ) (ω : WalkSpace) : ℤ :=
  ∑ i ∈ Finset.Icc 1 n, walkStep i ω

@[simp]
theorem simpleRandomWalk_zero (ω : WalkSpace) : simpleRandomWalk 0 ω = 0 := by
  simp [simpleRandomWalk]

theorem simpleRandomWalk_succ (n : ℕ) (ω : WalkSpace) :
    simpleRandomWalk (n + 1) ω = simpleRandomWalk n ω + walkStep (n + 1) ω := by
  simp only [simpleRandomWalk]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

theorem measurable_walkStep (i : ℕ) : Measurable (walkStep i) :=
  measurable_subtype_coe.comp (measurable_pi_apply i)

theorem measurable_simpleRandomWalk (n : ℕ) : Measurable (simpleRandomWalk n) := by
  unfold simpleRandomWalk
  exact Finset.measurable_sum _ fun i _ ↦ measurable_walkStep i

/-- The finite set `A_d = {v ∈ {-1, 1}^d : ∑_{i=1}^d v_i = 0}` of balanced step sequences. -/
def balancedSequences (d : ℕ) : Finset (Fin d → RademacherStep) :=
  Finset.univ.filter fun v ↦ ∑ i : Fin d, (v i : ℤ) = 0

/-- The collision probability kernel `K(d) = ℙ(R_d = 0)`. -/
noncomputable def collisionKernel (d : ℕ) : ℝ :=
  walkMeasure.real {ω : WalkSpace | simpleRandomWalk d ω = 0}

theorem collisionKernel_def (d : ℕ) :
    collisionKernel d = walkMeasure.real {ω : WalkSpace | simpleRandomWalk d ω = 0} :=
  rfl

theorem collisionKernel_nonneg (d : ℕ) : 0 ≤ collisionKernel d :=
  MeasureTheory.measureReal_nonneg

theorem collisionKernel_le_one (d : ℕ) : collisionKernel d ≤ 1 :=
  MeasureTheory.measureReal_le_one

@[simp]
theorem collisionKernel_zero : collisionKernel 0 = 1 := by
  simp [collisionKernel]

/-! ### Measure of Finite Sum Projections and Increment Stationarity -/

/-- Order-preserving index equivalence `Fin d ≃ Finset.Icc (m + 1) (m + d)`. -/
private def shiftFinEquiv (m d : ℕ) : Fin d ≃ Finset.Icc (m + 1) (m + d) where
  toFun i := ⟨m + 1 + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.1 - (m + 1), by
    have hx := Finset.mem_Icc.mp x.2
    omega⟩
  left_inv i := by
    ext
    dsimp
    omega
  right_inv x := by
    ext
    have hx := Finset.mem_Icc.mp x.2
    dsimp
    omega

private lemma card_Icc_shift (m d : ℕ) : (Finset.Icc (m + 1) (m + d)).card = d := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (shiftFinEquiv m d)).symm.trans (Fintype.card_fin d)

/-- Product measure of any finite set `F` of configurations `I → RademacherStep`. -/
private lemma measure_pi_stepMeasure_coe_finset
    (I : Finset ℕ) (F : Finset (I → RademacherStep)) :
    Measure.pi (fun _ : I ↦ stepMeasure) (F : Set (I → RademacherStep)) =
      (F.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ I.card := by
  have hF : (F : Set (I → RademacherStep)) = ⋃ u ∈ F, ({u} : Set (I → RademacherStep)) := by
    ext u
    simp
  rw [hF, measure_biUnion_finset]
  · simp only [Measure.pi_singleton, stepMeasure_apply_singleton, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.sum_const, nsmul_eq_mul]
  · intro u _ v _ huv
    exact Set.disjoint_singleton.mpr huv
  · intro u _
    exact MeasurableSet.of_discrete

/-- For any offset `m` and length `d`, the probability that the block sum over `Icc (m + 1) (m + d)`
vanishes equals `|A_d| * 2^{-d}`. -/
private lemma walkMeasure_sum_Icc_eq_zero (m d : ℕ) :
    walkMeasure.real {ω : WalkSpace | ∑ i ∈ Finset.Icc (m + 1) (m + d), walkStep i ω = 0} =
      ((balancedSequences d).card : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
  let I : Finset ℕ := Finset.Icc (m + 1) (m + d)
  let F : Finset (I → RademacherStep) := Finset.univ.filter fun u ↦ ∑ i : I, (u i : ℤ) = 0
  have hevent :
      {ω : WalkSpace | ∑ i ∈ I, walkStep i ω = 0} =
        cylinderSet I (F : Set (I → RademacherStep)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, cylinderSet_def, MeasureTheory.cylinder, Set.mem_preimage,
      Finset.restrict_def, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and,
      walkStep_apply]
    rw [← Finset.sum_coe_sort I (fun i ↦ (ω i : ℤ))]
  have hcard_eq : F.card = (balancedSequences d).card := by
    refine Finset.card_bij
      (fun u _ ↦ fun i : Fin d ↦ u (shiftFinEquiv m d i))
      (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ ?_)
      (fun v hv ↦ ?_)
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [balancedSequences, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.sum_comp (shiftFinEquiv m d) (fun x : I ↦ (u x : ℤ))]
      exact hu
    · ext x
      exact congr_arg Subtype.val (by simpa using congr_fun h ((shiftFinEquiv m d).symm x))
    · refine ⟨fun x : I ↦ v ((shiftFinEquiv m d).symm x), ?_, ?_⟩
      · simp only [balancedSequences, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum :
            (∑ x : I, (v ((shiftFinEquiv m d).symm x) : ℤ)) = ∑ i : Fin d, (v i : ℤ) :=
          Equiv.sum_comp (shiftFinEquiv m d).symm (fun i : Fin d ↦ (v i : ℤ))
        rw [hsum]
        exact hv
      · ext i
        simp
  have hcyl :
      MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)
          (MeasureTheory.cylinder I (F : Set (I → RademacherStep))) =
        Measure.pi (fun _ : I ↦ stepMeasure) (F : Set (I → RademacherStep)) :=
    MeasureTheory.Measure.infinitePi_cylinder (fun _ : ℕ ↦ stepMeasure) F.measurableSet
  rw [hevent, MeasureTheory.Measure.real, walkMeasure_def, cylinderSet_def,
    hcyl, measure_pi_stepMeasure_coe_finset, hcard_eq, card_Icc_shift]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]

/-- **Lemma 2.3** (`lem:Measure of Finite Sum Projections`):
`ℙ({ω ∈ Ω : S_d(ω) = 0}) = |A_d| 2^{-d}`. -/
theorem walkMeasure_finiteSum_eq_zero (d : ℕ) :
    walkMeasure.real {ω : WalkSpace | simpleRandomWalk d ω = 0} =
      ((balancedSequences d).card : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
  have h0 := walkMeasure_sum_Icc_eq_zero 0 d
  simpa [simpleRandomWalk] using h0

/-- Stationarity of increment collision probabilities: for `j ≤ k`,
`ℙ(R_k - R_j = 0) = K(k - j)`. -/
theorem walkMeasure_sub_eq_zero (j k : ℕ) (hjk : j ≤ k) :
    walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0} =
      collisionKernel (k - j) := by
  have hsplit (ω : WalkSpace) :
      simpleRandomWalk k ω - simpleRandomWalk j ω =
        ∑ i ∈ Finset.Icc (j + 1) (j + (k - j)), walkStep i ω := by
    have hk : j + (k - j) = k := Nat.add_sub_of_le hjk
    have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) k) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2
      omega
    have hunion : Finset.Icc 1 k = Finset.Icc 1 j ∪ Finset.Icc (j + 1) k := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hk, simpleRandomWalk, simpleRandomWalk, hunion, Finset.sum_union hdisj,
      add_sub_cancel_left]
  simp_rw [hsplit]
  rw [walkMeasure_sum_Icc_eq_zero j (k - j), collisionKernel_def, walkMeasure_finiteSum_eq_zero]

/-- Symmetry of increment collision probabilities:
`ℙ(R_k - R_j = 0) = ℙ(R_j - R_k = 0)`. -/
theorem walkMeasure_sub_eq_zero_symm (j k : ℕ) :
    walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0} =
      walkMeasure.real {ω : WalkSpace | simpleRandomWalk j ω - simpleRandomWalk k ω = 0} := by
  have heq :
      {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0} =
        {ω : WalkSpace | simpleRandomWalk j ω - simpleRandomWalk k ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> omega
  rw [heq]

/-! ### Cardinality of Balanced Rademacher Sequences -/

/-- Support of `+1` entries of a Rademacher sequence `v : Fin d → RademacherStep`. -/
private def posSupport {d : ℕ} (v : Fin d → RademacherStep) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ (v i : ℤ) = 1

/-- Reconstruct a Rademacher sequence `v : Fin d → RademacherStep` from its `+1` support `S`. -/
private def ofPosSupport {d : ℕ} (S : Finset (Fin d)) : Fin d → RademacherStep :=
  fun i ↦ if i ∈ S then ⟨1, by simp⟩ else ⟨-1, by simp⟩

private lemma posSupport_ofPosSupport {d : ℕ} (S : Finset (Fin d)) :
    posSupport (ofPosSupport S) = S := by
  unfold posSupport ofPosSupport
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi <;> simp [hi]

private lemma ofPosSupport_posSupport {d : ℕ} (v : Fin d → RademacherStep) :
    ofPosSupport (posSupport v) = v := by
  unfold ofPosSupport posSupport
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v i with ⟨x, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp

private lemma sum_rademacher_eq_two_mul_card_sub (d : ℕ) (v : Fin d → RademacherStep) :
    (∑ i : Fin d, (v i : ℤ)) = 2 * ((posSupport v).card : ℤ) - (d : ℤ) := by
  have hterm (i : Fin d) : (v i : ℤ) = if i ∈ posSupport v then 1 else -1 := by
    unfold posSupport
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases v i with ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
  have hpos_eq : (Finset.univ.filter fun i : Fin d ↦ i ∈ posSupport v) = posSupport v := by
    ext i
    simp
  have hneg_eq :
      (Finset.univ.filter fun i : Fin d ↦ i ∉ posSupport v) = Finset.univ \ posSupport v := by
    ext i
    simp
  have hcompl : (Finset.univ \ posSupport v).card + (posSupport v).card = d := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [hpos_eq, hneg_eq]
  omega

/-- **Lemma 2.4 (odd case)** (`lem:Cardinality of Balanced Sequences`):
If `d` is odd, then `|A_d| = 0`. -/
theorem card_balancedSequences_odd (d : ℕ) (hd : Odd d) : (balancedSequences d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [balancedSequences, Finset.mem_filter, Finset.mem_univ, true_and,
    sum_rademacher_eq_two_mul_card_sub] at hv
  rcases hd with ⟨k, rfl⟩
  omega

/-- **Lemma 2.4 (even case)** (`lem:Cardinality of Balanced Sequences`):
If `d` is even, then `|A_d| = Nat.choose d (d / 2)`. -/
theorem card_balancedSequences_even (d : ℕ) (hd : Even d) :
    (balancedSequences d).card = Nat.choose d (d / 2) := by
  have hcard :
      (balancedSequences d).card =
        ((Finset.univ : Finset (Fin d)).powersetCard (d / 2)).card := by
    refine Finset.card_bij
      (fun v _ ↦ posSupport v)
      (fun v hv ↦ ?_)
      (fun u _ v _ huv ↦ ?_)
      (fun S hS ↦ ?_)
    · simp only [balancedSequences, Finset.mem_filter, Finset.mem_univ, true_and,
        sum_rademacher_eq_two_mul_card_sub] at hv
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rcases hd with ⟨k, rfl⟩
      omega
    · calc
        u = ofPosSupport (posSupport u) := (ofPosSupport_posSupport u).symm
        _ = ofPosSupport (posSupport v) := by rw [huv]
        _ = v := ofPosSupport_posSupport v
    · rw [Finset.mem_powersetCard] at hS
      refine ⟨ofPosSupport S, ?_, posSupport_ofPosSupport S⟩
      simp only [balancedSequences, Finset.mem_filter, Finset.mem_univ, true_and,
        sum_rademacher_eq_two_mul_card_sub, posSupport_ofPosSupport, hS.2]
      rcases hd with ⟨k, rfl⟩
      omega
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Central Binomial Majorization and Collision Kernel Decay -/

/-- Algebraic recurrence for consecutive central binomial coefficients:
`(k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k`. -/
private lemma succ_mul_centralBinom (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [← hsub, Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
  have h1 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k2, Nat.choose_succ_succ, hsymm, ← two_mul]
  have h2 : Nat.choose (2 * k + 1) k * (k + 1) = Nat.choose (2 * k) k * (2 * k + 1) := by
    have hright := Nat.choose_succ_right_eq (2 * k) k
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hright
    rw [← hsymm, Nat.choose_succ_succ]
    calc
      (Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1)) * (k + 1)
        = Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) (k + 1) * (k + 1) := by ring
      _ = Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) k * k := by rw [hright]
      _ = Nat.choose (2 * k) k * (2 * k + 1) := by ring
  calc
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)
      = 2 * (Nat.choose (2 * k + 1) k * (k + 1)) := by rw [h1]; ring
    _ = 2 * (Nat.choose (2 * k) k * (2 * k + 1)) := by rw [h2]
    _ = (4 * k + 2) * Nat.choose (2 * k) k := by ring

/-- **Lemma 2.5** (`lem:Strict Inductive Majorization of the Central Binomial Coefficient`):
For all `n ≥ 1`, `Nat.choose (2 * n) n * 4^{-n} ≤ 1 / √(2 * n + 1)`. -/
theorem centralBinom_mul_four_pow_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (2 * n) n : ℝ) * (4 : ℝ) ^ (-(n : ℤ)) ≤ 1 / Real.sqrt (2 * (n : ℝ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hchoose : (Nat.choose (2 * 1) 1 : ℝ) = 2 := by norm_num
    have hpow : (4 : ℝ) ^ (-(1 : ℕ) : ℤ) = 1 / 4 := by norm_num
    rw [hchoose, hpow]
    norm_num only [Nat.cast_one]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hsqrt : Real.sqrt 3 ≤ 2 := by
      calc
        Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = Real.sqrt (2 ^ 2) := by rw [h4]
        _ = 2 := Real.sqrt_sq (by norm_num)
    rw [one_div_le_one_div (by positivity) (Real.sqrt_pos.mpr (by norm_num))]
    exact hsqrt
  | succ k hk ih =>
    have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2k1_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
    have h2k2_pos : 0 < 2 * (k : ℝ) + 2 := by positivity
    have h2k3_pos : 0 < 2 * (k : ℝ) + 3 := by positivity
    have hrec_real :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          (Nat.choose (2 * k) k : ℝ) * ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      have hnat : ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          ((4 * k + 2) * Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast succ_mul_centralBinom k
      field_simp [hk1_ne] at hnat ⊢
      linarith
    have hpow_succ :
        (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (4 : ℝ) ^ (-(k : ℤ)) * (1 / 4) := by
      have hcast : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) := by
        push_cast
        ring
      rw [hcast, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
      norm_num
    have hstep_eq :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
          ((Nat.choose (2 * k) k : ℝ) * (4 : ℝ) ^ (-(k : ℤ))) *
            ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
      rw [hrec_real, hpow_succ]
      field_simp [hk1_ne]
      ring
    have hratio_nonneg : 0 ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by positivity
    have hstep_le :
        ((Nat.choose (2 * k) k : ℝ) * (4 : ℝ) ^ (-(k : ℤ))) *
            ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ≤
          Real.sqrt (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
      calc
        ((Nat.choose (2 * k) k : ℝ) * (4 : ℝ) ^ (-(k : ℤ))) *
            ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))
          ≤ (1 / Real.sqrt (2 * (k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
            gcongr
        _ = Real.sqrt (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
            have hsq : Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) =
                2 * (k : ℝ) + 1 := Real.mul_self_sqrt h2k1_pos.le
            have hsqrt_ne : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 :=
              (Real.sqrt_pos.mpr h2k1_pos).ne'
            calc
              (1 / Real.sqrt (2 * (k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))
                = (1 / Real.sqrt (2 * (k : ℝ) + 1)) *
                    ((Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) /
                      (2 * (k : ℝ) + 2)) := by rw [hsq]
              _ = Real.sqrt (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
                    field_simp [hsqrt_ne]
    have hsqrt_compare :
        Real.sqrt (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤
          1 / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      have hcast_rhs : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by
        push_cast
        ring
      rw [hcast_rhs, div_le_div_iff₀ h2k2_pos (Real.sqrt_pos.mpr h2k3_pos), one_mul,
        ← Real.sqrt_mul h2k1_pos.le]
      rw [Real.sqrt_le_iff]
      refine ⟨h2k2_pos.le, ?_⟩
      nlinarith
    rw [hstep_eq]
    exact hstep_le.trans hsqrt_compare

/-- **Proposition 2.6 (odd case)** (`prop:Strict Evaluation of the Collision Probability Kernel`):
If `d` is odd, then `K(d) = 0`. -/
theorem collisionKernel_odd (d : ℕ) (hd : Odd d) : collisionKernel d = 0 := by
  rw [collisionKernel_def, walkMeasure_finiteSum_eq_zero, card_balancedSequences_odd d hd]
  simp

/-- **Proposition 2.6 (even case)** (`prop:Strict Evaluation of the Collision Probability Kernel`):
If `d` is even, then `K(d) = Nat.choose d (d / 2) * 2^{-d}`. -/
theorem collisionKernel_even (d : ℕ) (hd : Even d) :
    collisionKernel d = (Nat.choose d (d / 2) : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
  rw [collisionKernel_def, walkMeasure_finiteSum_eq_zero, card_balancedSequences_even d hd]

/-- **Proposition 2.6 (explicit bound `C_RW = 1`)**:
For all `d ≥ 1`, `K(d) ≤ d^{-1/2}`. -/
theorem collisionKernel_le_rpow (d : ℕ) (hd : 1 ≤ d) :
    collisionKernel d ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.even_or_odd d with heven | hodd
  · rcases heven with ⟨n, rfl⟩
    have hn : 1 ≤ n := by omega
    have h2n : n + n = 2 * n := (two_mul n).symm
    rw [h2n, collisionKernel_even (2 * n) (even_two_mul n), Nat.mul_div_right n (by positivity)]
    have hpow : (2 : ℝ) ^ (-((2 * n : ℕ) : ℤ)) = (4 : ℝ) ^ (-(n : ℤ)) := by
      have hexp : (-((2 * n : ℕ) : ℤ)) = (2 : ℤ) * (-(n : ℤ)) := by
        push_cast
        ring
      rw [hexp, zpow_mul]
      norm_num
    rw [hpow]
    have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := by positivity
    have hsqrt_le :
        1 / Real.sqrt (2 * (n : ℝ) + 1) ≤ 1 / Real.sqrt ((2 * n : ℕ) : ℝ) := by
      rw [one_div_le_one_div (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr h2n_pos)]
      apply Real.sqrt_le_sqrt
      push_cast
      linarith
    have hrpow_eq : 1 / Real.sqrt ((2 * n : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg h2n_pos.le, one_div]
    exact (centralBinom_mul_four_pow_le n hn).trans (hsqrt_le.trans_eq hrpow_eq)
  · rw [collisionKernel_odd d hodd]
    exact Real.rpow_nonneg (Nat.cast_nonneg d) _

/-- **Proposition 2.6 (decay bound)**
(`prop:Strict Evaluation of the Collision Probability Kernel`):
There exists `C_RW > 0` such that `K(d) ≤ C_RW * d^{-1/2}` for all `d ≥ 1`. -/
theorem collisionKernel_le_decay :
    ∃ C_RW : ℝ, 0 < C_RW ∧
      ∀ d : ℕ, 1 ≤ d → collisionKernel d ≤ C_RW * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨1, zero_lt_one, fun d hd ↦ ?_⟩
  simpa using collisionKernel_le_rpow d hd

end Papers.arxiv_2512_16124
