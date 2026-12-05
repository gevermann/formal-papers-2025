module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.StructuralAndDomination
public import Papers.arxiv_2506_02982.PeriodicWalks
public import Papers.arxiv_2506_02982.LukasiewiczAndHermite
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences

/-!
# V3 Remarks, Algebraic Properties, Taylor Check, and Non-Vacuity Witnesses

This module formalizes Remarks 2–3, Example 1, and joint non-vacuity witnesses from Pierre
Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`), using only standard Lean axioms:

1. Remark 2 (`rem:reduced`): step-size gcd `stepGcd`, lattice containment, walk reduction
   `DirectedWalk.reduce`, invariance of `P(u^r)`, unbounded bridge counts, and exceeding bridge
   counts.
2. Remark 3 (`rem:algebrprop`): algebraicity of kernel roots, derivatives via bivariate polynomials
   and `RatFunc ℂ`, vanishing of `Q_r(v_r)` at root collisions, and concrete instantiation on
   `branchPointWalk`.
3. Example 1 (`ex:negcoef`) standing hypotheses and `O(z^{5/3})` small-root Taylor verification,
   together with joint non-vacuity witnesses for `theorem_heightm`, `lemma_domin_aperiodic`, and
   `lemma_pdomin`. (Remark 4 `rem:domi` and Example 3 `ex:Hj` reside in `StripDomination.lean`.)
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology IntermediateField
open Polynomial Finset Filter

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-! ### Section 1: Remark 2 (`rem:reduced`) — Walk Reduction -/

/-- Step-size greatest common divisor `r = gcd(S)` of all active jumps of `W`. -/
def DirectedWalk.stepGcd (W : DirectedWalk) : ℕ :=
  W.jumpSet.gcd Int.natAbs

lemma DirectedWalk.stepGcd_def (W : DirectedWalk) :
    W.stepGcd = W.jumpSet.gcd Int.natAbs := by
  unfold DirectedWalk.stepGcd; rfl

theorem DirectedWalk.stepGcd_dvd_jump {W : DirectedWalk} {j : ℤ} (hj : j ∈ W.jumpSet) :
    (W.stepGcd : ℤ) ∣ j := by
  rw [W.stepGcd_def]
  exact Int.ofNat_dvd_left.mpr (Finset.gcd_dvd hj)

theorem DirectedWalk.stepGcd_dvd_c (W : DirectedWalk) : W.stepGcd ∣ W.c := by
  rw [W.stepGcd_def]
  simpa using (Finset.gcd_dvd (f := Int.natAbs) W.neg_c_mem_jumpSet)

theorem DirectedWalk.stepGcd_dvd_d (W : DirectedWalk) : W.stepGcd ∣ W.d := by
  rw [W.stepGcd_def]
  simpa using (Finset.gcd_dvd (f := Int.natAbs) W.d_mem_jumpSet)

theorem DirectedWalk.stepGcd_pos (W : DirectedWalk) : 0 < W.stepGcd :=
  Nat.pos_of_dvd_of_pos W.stepGcd_dvd_d W.hd

theorem DirectedWalk.stepGcd_pos_and_dvd (W : DirectedWalk) :
    0 < W.stepGcd ∧ (W.stepGcd : ℤ) ∣ (W.c : ℤ) ∧ (W.stepGcd : ℤ) ∣ (W.d : ℤ) :=
  ⟨W.stepGcd_pos, Int.ofNat_dvd.mpr W.stepGcd_dvd_c, Int.ofNat_dvd.mpr W.stepGcd_dvd_d⟩

theorem DirectedWalk.stepGcd_dvd_fundamentalPeriod (W : DirectedWalk) :
    W.stepGcd ∣ W.fundamentalPeriod := by
  rw [W.fundamentalPeriod_def]
  refine Finset.dvd_gcd fun j hj => ?_
  exact Int.ofNat_dvd_left.mp (dvd_add (W.stepGcd_dvd_jump hj)
    (Int.ofNat_dvd.mpr W.stepGcd_dvd_c))

/-- Every aperiodic walk is reduced (`gcd(S) = 1`). -/
theorem DirectedWalk.isReduced_of_isAperiodic (W : DirectedWalk) (haper : W.IsAperiodic) :
    W.IsReduced := by
  rw [W.isReduced_iff, ← W.stepGcd_def]
  have hdvd := W.stepGcd_dvd_fundamentalPeriod
  rw [W.isAperiodic_iff.mp haper] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Any path `s` with nonzero weight stays on the sublattice `(W.stepGcd : ℤ) ∣ partialSum s k`. -/
theorem DirectedWalk.partialSum_dvd_of_walkWeight_ne_zero (W : DirectedWalk) {n : ℕ}
    {s : Fin n → W.jumpRange} (hs : W.walkWeight s ≠ 0) (k : Fin (n + 1)) :
    (W.stepGcd : ℤ) ∣ partialSum s k := by
  rw [partialSum_def]
  refine Finset.dvd_sum fun i _ => W.stepGcd_dvd_jump ?_
  rw [W.mem_jumpSet_iff]
  refine lt_of_le_of_ne (W.weight_nonneg _) fun h0 => ?_
  apply hs
  rw [W.walkWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm

/-- Reduced walk obtained by dividing all jumps by `r = W.stepGcd` (`rem:reduced`). -/
def DirectedWalk.reduce (W : DirectedWalk) : DirectedWalk where
  c := W.c / W.stepGcd
  d := W.d / W.stepGcd
  hc := Nat.div_pos (Nat.le_of_dvd W.hc W.stepGcd_dvd_c) W.stepGcd_pos
  hd := Nat.div_pos (Nat.le_of_dvd W.hd W.stepGcd_dvd_d) W.stepGcd_pos
  weight j := W.weight ((W.stepGcd : ℤ) * j)
  weight_nonneg j := W.weight_nonneg _
  weight_eq_zero_of_lt j hj := by
    apply W.weight_eq_zero_of_lt
    have hr_pos : (0 : ℤ) < (W.stepGcd : ℤ) := Int.natCast_pos.mpr W.stepGcd_pos
    have hc_eq : (W.stepGcd : ℤ) * ((W.c / W.stepGcd : ℕ) : ℤ) = (W.c : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' W.stepGcd_dvd_c
    have hlt := mul_lt_mul_of_pos_left hj hr_pos
    linarith
  weight_eq_zero_of_gt j hj := by
    apply W.weight_eq_zero_of_gt
    have hr_pos : (0 : ℤ) < (W.stepGcd : ℤ) := Int.natCast_pos.mpr W.stepGcd_pos
    have hd_eq : (W.stepGcd : ℤ) * ((W.d / W.stepGcd : ℕ) : ℤ) = (W.d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' W.stepGcd_dvd_d
    have hlt := mul_lt_mul_of_pos_left hj hr_pos
    linarith
  weight_neg_c_pos := by
    have h : (W.stepGcd : ℤ) * ((W.c / W.stepGcd : ℕ) : ℤ) = (W.c : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' W.stepGcd_dvd_c
    rw [show (W.stepGcd : ℤ) * (-((W.c / W.stepGcd : ℕ) : ℤ)) = -(W.c : ℤ) by linarith]
    exact W.weight_neg_c_pos
  weight_d_pos := by
    have h : (W.stepGcd : ℤ) * ((W.d / W.stepGcd : ℕ) : ℤ) = (W.d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' W.stepGcd_dvd_d
    rw [h]
    exact W.weight_d_pos

lemma DirectedWalk.reduce_weight (W : DirectedWalk) (j : ℤ) :
    W.reduce.weight j = W.weight ((W.stepGcd : ℤ) * j) := by
  unfold DirectedWalk.reduce; rfl

lemma DirectedWalk.mem_reduce_jumpSet_iff (W : DirectedWalk) {j : ℤ} :
    j ∈ W.reduce.jumpSet ↔ (W.stepGcd : ℤ) * j ∈ W.jumpSet := by
  rw [W.reduce.mem_jumpSet_iff, W.mem_jumpSet_iff, W.reduce_weight]

/-- The reduced walk `W.reduce` is always reduced (`gcd(S_red) = 1`). -/
theorem DirectedWalk.reduce_isReduced (W : DirectedWalk) : W.reduce.IsReduced := by
  rw [W.reduce.isReduced_iff]
  set r : ℕ := W.stepGcd
  set g : ℕ := W.reduce.jumpSet.gcd Int.natAbs
  have hrg_dvd : r * g ∣ r := by
    change r * g ∣ W.stepGcd
    rw [W.stepGcd_def]
    refine Finset.dvd_gcd fun m hm => ?_
    rcases W.stepGcd_dvd_jump hm with ⟨j, rfl⟩
    have hmul : r * g ∣ r * j.natAbs :=
      Nat.mul_dvd_mul_left r (Finset.gcd_dvd (W.mem_reduce_jumpSet_iff.mpr hm))
    simpa [Int.natAbs_mul] using hmul
  exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left W.stepGcd_pos).mp (by simpa using hrg_dvd))

/-- Reduction identity for characteristic Laurent polynomials: `P_red(u^r) = P(u)` for `u ≠ 0`. -/
theorem DirectedWalk.reduce_evalP_pow (W : DirectedWalk) {u : ℂ} (_hu : u ≠ 0) :
    W.reduce.evalP (u ^ W.stepGcd) = W.evalP u := by
  rw [W.reduce.evalP_def, W.evalP_def]
  have hsub1 : W.reduce.jumpSet ⊆ W.reduce.jumpRange := by
    rw [W.reduce.jumpSet_def]; exact Finset.filter_subset _ _
  have hsub2 : W.jumpSet ⊆ W.jumpRange := by
    rw [W.jumpSet_def]; exact Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub1 (fun j _ hj => by
      have h0 : W.reduce.weight j = 0 := by
        by_contra hne
        exact hj (W.reduce.mem_jumpSet_iff.mpr
          (lt_of_le_of_ne (W.reduce.weight_nonneg j) (Ne.symm hne)))
      simp [h0]),
    ← Finset.sum_subset hsub2 (fun m _ hm => by
      have h0 : W.weight m = 0 := by
        by_contra hne
        exact hm (W.mem_jumpSet_iff.mpr (lt_of_le_of_ne (W.weight_nonneg m) (Ne.symm hne)))
      simp [h0])]
  have hr_ne : (W.stepGcd : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt W.stepGcd_pos)
  refine Finset.sum_bij (fun j _ => (W.stepGcd : ℤ) * j)
    (fun j hj => W.mem_reduce_jumpSet_iff.mp hj)
    (fun _ _ _ _ h => mul_left_cancel₀ hr_ne h)
    (fun m hm => by
      rcases W.stepGcd_dvd_jump hm with ⟨j, rfl⟩
      exact ⟨j, W.mem_reduce_jumpSet_iff.mpr hm, rfl⟩)
    (fun j _ => by
      rw [W.reduce_weight]
      congr 1
      rw [← zpow_natCast u W.stepGcd, ← zpow_mul])

private lemma reduce_step_mem_jumpRange (W : DirectedWalk) {j : ℤ}
    (hj : 0 < W.reduce.weight j) : (W.stepGcd : ℤ) * j ∈ W.jumpRange := by
  have hm := W.mem_reduce_jumpSet_iff.mp (W.reduce.mem_jumpSet_iff.mpr hj)
  rw [W.jumpSet_def] at hm
  exact Finset.mem_of_mem_filter _ hm

private lemma jump_div_stepGcd_mem_reduce_jumpRange (W : DirectedWalk) {m : ℤ}
    (hm : 0 < W.weight m) : m / (W.stepGcd : ℤ) ∈ W.reduce.jumpRange := by
  have hm_set : m ∈ W.jumpSet := W.mem_jumpSet_iff.mpr hm
  rcases W.stepGcd_dvd_jump hm_set with ⟨j, rfl⟩
  have hr_ne : (W.stepGcd : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt W.stepGcd_pos)
  rw [mul_comm, Int.mul_ediv_cancel _ hr_ne]
  have hj_set := W.mem_reduce_jumpSet_iff.mpr (by simpa [mul_comm] using hm_set)
  rw [W.reduce.jumpSet_def] at hj_set
  exact Finset.mem_of_mem_filter _ hj_set

private def liftReducePath (W : DirectedWalk) {n : ℕ} (s : Fin n → W.reduce.jumpRange)
    (hs : ∀ i, 0 < W.reduce.weight (s i).1) : Fin n → W.jumpRange :=
  fun i => ⟨(W.stepGcd : ℤ) * (s i).1, reduce_step_mem_jumpRange W (hs i)⟩

private lemma partialSum_liftReducePath (W : DirectedWalk) {n : ℕ}
    (s : Fin n → W.reduce.jumpRange) (hs : ∀ i, 0 < W.reduce.weight (s i).1) (k : Fin (n + 1)) :
    partialSum (liftReducePath W s hs) k = (W.stepGcd : ℤ) * partialSum s k := by
  rw [partialSum_def, partialSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => rfl

private lemma walkWeight_eq_zero_of_not_pos (W : DirectedWalk) {n : ℕ}
    (s : Fin n → W.jumpRange) (h : ¬ ∀ i, 0 < W.weight (s i).1) : W.walkWeight s = 0 := by
  push Not at h
  rcases h with ⟨i, hi⟩
  rw [W.walkWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (W.weight_nonneg _))

private lemma sum_reduce_paths (W : DirectedWalk) (n : ℕ)
    (P₁ : (Fin n → W.reduce.jumpRange) → Prop) (P₂ : (Fin n → W.jumpRange) → Prop)
    (hP : ∀ s (hs : ∀ i, 0 < W.reduce.weight (s i).1), P₂ (liftReducePath W s hs) ↔ P₁ s) :
    (∑ s : Fin n → W.reduce.jumpRange,
      @ite _ (P₁ s) (Classical.propDecidable _) (W.reduce.walkWeight s) 0) =
    (∑ f : Fin n → W.jumpRange,
      @ite _ (P₂ f) (Classical.propDecidable _) (W.walkWeight f) 0) := by
  classical
  let S₁ : Finset (Fin n → W.reduce.jumpRange) :=
    Finset.univ.filter fun s => ∀ i, 0 < W.reduce.weight (s i).1
  let S₂ : Finset (Fin n → W.jumpRange) :=
    Finset.univ.filter fun f => ∀ i, 0 < W.weight (f i).1
  rw [← Finset.sum_subset (Finset.subset_univ S₁) (fun s _ hs => by
      simp [walkWeight_eq_zero_of_not_pos W.reduce s
        (fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]),
    ← Finset.sum_subset (Finset.subset_univ S₂) (fun f _ hf => by
      simp [walkWeight_eq_zero_of_not_pos W f
        (fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))])]
  have hr_ne : (W.stepGcd : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt W.stepGcd_pos)
  refine Finset.sum_bij (fun s hs => liftReducePath W s (Finset.mem_filter.mp hs).2)
    (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      simpa [liftReducePath, W.reduce_weight] using (Finset.mem_filter.mp hs).2 i⟩)
    (fun _ _ _ _ h => by ext i; exact mul_left_cancel₀ hr_ne (congrArg (fun g => (g i).1) h))
    (fun f hf => by
      have hfpos := (Finset.mem_filter.mp hf).2
      refine ⟨fun i => ⟨(f i).1 / (W.stepGcd : ℤ),
          jump_div_stepGcd_mem_reduce_jumpRange W (hfpos i)⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        rw [W.reduce_weight,
          Int.mul_ediv_cancel' (W.stepGcd_dvd_jump (W.mem_jumpSet_iff.mpr (hfpos i)))]
        exact hfpos i
      · ext i
        exact Int.mul_ediv_cancel' (W.stepGcd_dvd_jump (W.mem_jumpSet_iff.mpr (hfpos i))))
    (fun s hs => by
      have hs' := (Finset.mem_filter.mp hs).2
      have hwt : W.reduce.walkWeight s = W.walkWeight (liftReducePath W s hs') := by
        rw [W.reduce.walkWeight_def, W.walkWeight_def]
        exact Finset.prod_congr rfl fun i _ => W.reduce_weight _
      by_cases h1 : P₁ s
      · simp [h1, (hP s hs').mpr h1, hwt]
      · simp [h1, mt (hP s hs').mp h1])

/-- Unbounded bridge counts are preserved by reduction (`rem:reduced`). -/
theorem DirectedWalk.reduce_unboundedBridgeCount (W : DirectedWalk) (n : ℕ) :
    W.reduce.unboundedBridgeCount n = W.unboundedBridgeCount n := by
  rw [W.reduce.unboundedBridgeCount_def, W.unboundedBridgeCount_def]
  have hr_ne : (W.stepGcd : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt W.stepGcd_pos)
  exact sum_reduce_paths W n IsBridge IsBridge fun s hs => by
    rw [isBridge_iff, isBridge_iff, partialSum_liftReducePath, mul_eq_zero, or_iff_right hr_ne]

/-- Height-exceeding bridge counts satisfy `b_n^{>h/r}(W.reduce) = b_n^{>h}(W)` (`rem:reduced`). -/
theorem DirectedWalk.reduce_bridgeExceedingCount (W : DirectedWalk) (h : ℝ) (n : ℕ) :
    W.reduce.bridgeExceedingCount (h / W.stepGcd) n = W.bridgeExceedingCount h n := by
  rw [W.reduce.bridgeExceedingCount_def, W.bridgeExceedingCount_def]
  have hr_posR : (0 : ℝ) < (W.stepGcd : ℝ) := Nat.cast_pos.mpr W.stepGcd_pos
  have hr_ne : (W.stepGcd : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt W.stepGcd_pos)
  exact sum_reduce_paths W n (fun s => IsBridge s ∧ ExceedsHeight (h / W.stepGcd) s)
    (fun f => IsBridge f ∧ ExceedsHeight h f) fun s hs => by
      refine and_congr ?_ ?_
      · rw [isBridge_iff, isBridge_iff, partialSum_liftReducePath, mul_eq_zero, or_iff_right hr_ne]
      · rw [exceedsHeight_iff, exceedsHeight_iff]
        refine exists_congr fun k => ?_
        rw [partialSum_liftReducePath, Int.cast_mul, Int.cast_natCast, div_lt_iff₀' hr_posR]

/-! ### Section 2: Remark 3 (`rem:algebrprop`) — Algebraicity of Roots and Derivatives -/

private lemma isAlgebraic_zpow {R K : Type*} [Field R] [Field K] [Algebra R K]
    {a : K} (ha : IsAlgebraic R a) : ∀ j : ℤ, IsAlgebraic R (a ^ j)
  | (n : ℕ) => by simpa using ha.pow n
  | Int.negSucc n => by simpa [zpow_negSucc] using IsAlgebraic.inv_iff.mpr (ha.pow (n + 1))

private lemma isAlgebraic_sum {R K : Type*} [Field R] [Field K] [Algebra R K]
    {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, IsAlgebraic R (f i)) :
    IsAlgebraic R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isAlgebraic_algebraMap (0 : R) (A := K))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isAlgebraic_aeval {R K : Type*} [Field R] [Field K] [Algebra R K]
    {y : K} (hy : IsAlgebraic R y) (P : Polynomial R) : IsAlgebraic R (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine isAlgebraic_sum (Finset.range (P.natDegree + 1)) _ fun i _ => ?_
  simpa [Algebra.smul_def] using (isAlgebraic_algebraMap (P.coeff i)).mul (hy.pow i)

private lemma isAlgebraic_evalP {u : ℂ} (W : DirectedWalk) (hu : IsAlgebraic ℚ u) :
    IsAlgebraic ℚ (W.evalP u) := by
  rw [W.evalP_def]
  refine isAlgebraic_sum W.jumpRange _ fun j _ => ?_
  have hw : IsAlgebraic ℚ (W.weight j : ℂ) := by
    simpa using isAlgebraic_algebraMap (A := ℂ) (W.weight j)
  exact hw.mul (isAlgebraic_zpow hu j)

private lemma isAlgebraic_derivP {u : ℂ} (W : DirectedWalk) (hu : IsAlgebraic ℚ u) :
    IsAlgebraic ℚ (W.derivP u) := by
  rw [W.derivP_def]
  refine isAlgebraic_sum W.jumpRange _ fun j _ => ?_
  have hw : IsAlgebraic ℚ (W.weight j : ℂ) := by
    simpa using isAlgebraic_algebraMap (A := ℂ) (W.weight j)
  have hj : IsAlgebraic ℚ (j : ℂ) := by
    simpa using isAlgebraic_algebraMap (A := ℂ) (j : ℚ)
  exact (hw.mul hj).mul (isAlgebraic_zpow hu (j - 1))

private lemma kernelPoly_coeff_c_add_d (W : DirectedWalk) (z : ℂ) :
    (W.kernelPoly z).coeff (W.c + W.d) = -z * (W.weight (W.d : ℤ) : ℂ) := by
  rw [W.kernelPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  have hne : W.c + W.d ≠ W.c := by have := W.hd; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_sub, Polynomial.coeff_C_mul,
    W.shiftedPoly_def, Polynomial.map_sum, coeff_finset_sum]
  have hsum : (∑ k ∈ Finset.range (W.c + W.d + 1),
      ((Polynomial.C (W.weight ((k : ℤ) - W.c)) * Polynomial.X ^ k).map
        (algebraMap ℚ ℂ)).coeff (W.c + W.d)) = (W.weight (W.d : ℤ) : ℂ) := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, eq_ratCast]
    rw [Finset.sum_eq_single (W.c + W.d)]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hsum]; ring

private lemma kernelPoly_ne_zero_of_ne_zero (W : DirectedWalk) {z : ℂ} (hz : z ≠ 0) :
    W.kernelPoly z ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff (W.c + W.d)) h0
  rw [kernelPoly_coeff_c_add_d, Polynomial.coeff_zero] at hc
  exact mul_ne_zero (neg_ne_zero.mpr hz) (Rat.cast_ne_zero.mpr (ne_of_gt W.weight_d_pos)) hc

private lemma kernelPoly_eval_zero (W : DirectedWalk) (z : ℂ) :
    (W.kernelPoly z).eval 0 = -z * (W.weight (-(W.c : ℤ)) : ℂ) := by
  rw [W.kernelPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.ne_of_gt W.hc), zero_sub, Polynomial.eval_mul, Polynomial.eval_C,
    W.shiftedPoly_def, Polynomial.map_sum]
  have heval : (∑ k ∈ Finset.range (W.c + W.d + 1),
      (Polynomial.C (W.weight ((k : ℤ) - W.c)) * Polynomial.X ^ k).map (algebraMap ℚ ℂ)).eval 0 =
      (W.weight (-(W.c : ℤ)) : ℂ) := by
    change (Polynomial.evalRingHom (0 : ℂ)) (∑ k ∈ Finset.range (W.c + W.d + 1), _) = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, eq_ratCast]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [zero_pow hk0]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
  rw [heval]; ring

private lemma ne_zero_of_kernelPoly_eval_zero (W : DirectedWalk) {z u : ℂ} (hz : z ≠ 0)
    (hker : (W.kernelPoly z).eval u = 0) : u ≠ 0 := by
  intro hu
  rw [hu, kernelPoly_eval_zero] at hker
  exact mul_ne_zero (neg_ne_zero.mpr hz) (Rat.cast_ne_zero.mpr (ne_of_gt W.weight_neg_c_pos)) hker

private lemma kernelPoly_deriv_eval (W : DirectedWalk) (z : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (Polynomial.derivative (W.kernelPoly z)).eval u =
      (W.c : ℂ) * u ^ (W.c - 1) * (1 - z * W.evalP u) - z * u ^ W.c * W.derivP u := by
  have h1 := (W.kernelPoly z).hasDerivAt u
  have h2 : HasDerivAt (fun w : ℂ => w ^ W.c * (1 - z * W.evalP w))
      (((W.c : ℂ) * u ^ (W.c - 1)) * (1 - z * W.evalP u) + u ^ W.c * (0 - z * W.derivP u)) u :=
    (hasDerivAt_pow W.c u).mul
      ((hasDerivAt_const u (1 : ℂ)).sub ((W.hasDerivAt_evalP hu).const_mul z))
  have hev : (fun w : ℂ => (W.kernelPoly z).eval w) =ᶠ[𝓝 u]
      (fun w : ℂ => w ^ W.c * (1 - z * W.evalP w)) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with w hw
    exact W.kernelPoly_eval_eq z hw
  rw [h1.unique (h2.congr_of_eventuallyEq hev)]
  ring

/-- Remark 3(i) (`rem:algebrprop`, `rhbridge.tex:713`): if `z` is algebraic over `ℚ`, then every
nonzero kernel root `u` is algebraic over `ℚ`, and so is its implicit derivative `u'` satisfying
`1 + z^2 * P'(u) * u' = 0` when `P'(u) ≠ 0`. -/
theorem isAlgebraic_of_kernel_root (W : DirectedWalk) {z u : ℂ}
    (hz : IsAlgebraic ℚ z) (hu : u ≠ 0) (hker : (W.kernelPoly z).eval u = 0) :
    IsAlgebraic ℚ u ∧
      ∀ u' : ℂ, W.derivP u ≠ 0 → 1 + z ^ 2 * W.derivP u * u' = 0 → IsAlgebraic ℚ u' := by
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, W.kernelPoly_def, Polynomial.C_0, zero_mul, sub_zero, Polynomial.eval_pow,
      Polynomial.eval_X] at hker
    exact hu (eq_zero_of_pow_eq_zero hker)
  have halg_field : Algebra.IsAlgebraic ℚ ℚ⟮z⟯ :=
    IntermediateField.isAlgebraic_adjoin_simple (isAlgebraic_iff_isIntegral.mp hz)
  have hint_field : Algebra.IsIntegral ℚ ℚ⟮z⟯ := Algebra.isAlgebraic_iff_isIntegral.mp halg_field
  let zK : ℚ⟮z⟯ := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  let p : Polynomial ℚ⟮z⟯ :=
    Polynomial.X ^ W.c - Polynomial.C zK * W.shiftedPoly.map (algebraMap ℚ ℚ⟮z⟯)
  have hp_map : p.map (algebraMap ℚ⟮z⟯ ℂ) = W.kernelPoly z := by
    simp only [p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_map, IntermediateField.algebraMap_apply, zK]
    rw [← IsScalarTower.algebraMap_eq ℚ ℚ⟮z⟯ ℂ, W.kernelPoly_def]
  have hp_ne : p ≠ 0 := fun hp0 =>
    kernelPoly_ne_zero_of_ne_zero W hz_ne (by rw [← hp_map, hp0, Polynomial.map_zero])
  have hu_intK : IsIntegral ℚ⟮z⟯ u := isAlgebraic_iff_isIntegral.mp
    ⟨p, hp_ne, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp_map, hker]⟩
  have hu_alg : IsAlgebraic ℚ u :=
    isAlgebraic_iff_isIntegral.mpr
      (@isIntegral_trans ℚ ℚ⟮z⟯ ℂ _ _ _ _ _ _ _ hint_field u hu_intK)
  refine ⟨hu_alg, fun u' hder hu' => ?_⟩
  have hu'_eq : u' = -((z ^ 2 * W.derivP u)⁻¹) := by
    have hmul : z ^ 2 * W.derivP u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz_ne) hder
    field_simp [hmul]
    linear_combination hu'
  rw [hu'_eq]
  exact (IsAlgebraic.inv_iff.mpr ((hz.pow 2).mul (isAlgebraic_derivP W hu_alg))).neg

/-- Coefficient-wise `Z`-derivative of a bivariate polynomial `F(Z, Y) ∈ (ℂ[Z])[Y]`. -/
noncomputable def partialDerivZ (F : Polynomial (Polynomial ℂ)) : Polynomial (Polynomial ℂ) :=
  ∑ i ∈ F.support, Polynomial.C (Polynomial.derivative (F.coeff i)) * Polynomial.X ^ i

private lemma partialDerivZ_coeff (F : Polynomial (Polynomial ℂ)) (n : ℕ) :
    (partialDerivZ F).coeff n = Polynomial.derivative (F.coeff n) := by
  rw [partialDerivZ, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n ∈ F.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hmem; exact absurd hn hmem
  · rw [Polynomial.notMem_support_iff.mp hn, Polynomial.derivative_zero]
    exact Finset.sum_eq_zero fun k hk => by simp [show n ≠ k from fun h => hn (h ▸ hk)]

private lemma partialDerivZ_add (F G : Polynomial (Polynomial ℂ)) :
    partialDerivZ (F + G) = partialDerivZ F + partialDerivZ G := by
  ext n; simp [partialDerivZ_coeff]

private lemma partialDerivZ_C_mul_X_pow (a : Polynomial ℂ) (n : ℕ) :
    partialDerivZ (Polynomial.C a * Polynomial.X ^ n) =
      Polynomial.C (Polynomial.derivative a) * Polynomial.X ^ n := by
  ext k
  simp only [partialDerivZ_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

/-- Chain rule for evaluating a bivariate polynomial `F(Z, Y)` along `(z, u z)`. -/
theorem bivariate_hasDerivAt_eval (F : Polynomial (Polynomial ℂ)) {u : ℂ → ℂ} {z₀ u' : ℂ}
    (hderiv : HasDerivAt u u' z₀) :
    HasDerivAt (fun z : ℂ => (F.map (Polynomial.evalRingHom z)).eval (u z))
      (((partialDerivZ F).map (Polynomial.evalRingHom z₀)).eval (u z₀) +
        (F.derivative.map (Polynomial.evalRingHom z₀)).eval (u z₀) * u') z₀ := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z : ℂ => ((p + q).map (Polynomial.evalRingHom z)).eval (u z)) =
        (fun z => (p.map (Polynomial.evalRingHom z)).eval (u z) +
          (q.map (Polynomial.evalRingHom z)).eval (u z)) := by ext z; simp
    rw [heq, partialDerivZ_add, Polynomial.derivative_add]
    convert hp.fun_add hq using 1
    simp [add_mul]; ring
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have heq : (fun z : ℂ => ((Polynomial.C a * Polynomial.X ^ n).map
        (Polynomial.evalRingHom z)).eval (u z)) = fun z => a.eval z * (u z) ^ n := by
      ext z; simp
    rw [heq, partialDerivZ_C_mul_X_pow]
    have ha : HasDerivAt (fun z : ℂ => a.eval z) ((Polynomial.derivative a).eval z₀) z₀ :=
      a.hasDerivAt z₀
    have hu_pow : HasDerivAt (fun z : ℂ => (u z) ^ n) ((n : ℂ) * (u z₀) ^ (n - 1) * u') z₀ :=
      hderiv.pow n
    convert ha.fun_mul hu_pow using 1
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul_X_pow]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_natCast]
      ring

/-- Bivariate kernel polynomial `K(Z, Y) = Y^c - Z * Π(Y) ∈ (ℂ[Z])[Y]`. -/
noncomputable def DirectedWalk.kernelBivariatePoly (W : DirectedWalk) :
    Polynomial (Polynomial ℂ) :=
  Polynomial.X ^ W.c -
    Polynomial.C Polynomial.X * (W.shiftedPoly.map (algebraMap ℚ ℂ)).map Polynomial.C

lemma DirectedWalk.kernelBivariatePoly_map_eval (W : DirectedWalk) (z : ℂ) :
    W.kernelBivariatePoly.map (Polynomial.evalRingHom z) = W.kernelPoly z := by
  rw [DirectedWalk.kernelBivariatePoly, W.kernelPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.map_map]
  rw [show (Polynomial.evalRingHom z).comp (Polynomial.C.comp (algebraMap ℚ ℂ)) =
      algebraMap ℚ ℂ from RingHom.ext (fun q => by simp)]

/-- Remark 3(i) (`rem:algebrprop`, `rhbridge.tex:715-716`): bivariate implicit derivative formula
and `RatFunc ℂ` algebraicity of the formal derivative. -/
theorem remark_algebrprop_part_i (F : Polynomial (Polynomial ℂ)) :
    (∀ {u : ℂ → ℂ} {z₀ u' : ℂ},
      (∀ᶠ z in 𝓝 z₀, (F.map (Polynomial.evalRingHom z)).eval (u z) = 0) →
      HasDerivAt u u' z₀ →
      (F.derivative.map (Polynomial.evalRingHom z₀)).eval (u z₀) ≠ 0 →
      u' = -(((partialDerivZ F).map (Polynomial.evalRingHom z₀)).eval (u z₀)) /
        (F.derivative.map (Polynomial.evalRingHom z₀)).eval (u z₀)) ∧
    (∀ (K : Type*) [Field K] [Algebra (RatFunc ℂ) K] (y : K),
      Polynomial.aeval y (F.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) = 0 →
      Polynomial.aeval y (F.derivative.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) ≠ 0 →
      let y' : K :=
        -(Polynomial.aeval y ((partialDerivZ F).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)))) /
          Polynomial.aeval y (F.derivative.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)))
      IsAlgebraic (RatFunc ℂ) y ∧ IsAlgebraic (RatFunc ℂ) y') := by
  refine ⟨?_, ?_⟩
  · intro u z₀ u' hzero hderiv hdy
    have hd := bivariate_hasDerivAt_eval F hderiv
    have hd0 : HasDerivAt (fun z : ℂ => (F.map (Polynomial.evalRingHom z)).eval (u z)) 0 z₀ :=
      (hasDerivAt_const z₀ (0 : ℂ)).congr_of_eventuallyEq hzero
    have heq := hd.unique hd0
    field_simp [hdy]
    linear_combination heq
  · intro K _ _ y hy hdy y'
    let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    have hFrat_ne : F.map f ≠ 0 := by
      intro h0
      have hd0 : (F.map f).derivative = 0 := by rw [h0, Polynomial.derivative_zero]
      rw [Polynomial.derivative_map] at hd0
      rw [hd0, map_zero] at hdy
      exact hdy rfl
    have hy_alg : IsAlgebraic (RatFunc ℂ) y := ⟨F.map f, hFrat_ne, hy⟩
    have hnum_alg := isAlgebraic_aeval hy_alg ((partialDerivZ F).map f)
    have hden_alg := isAlgebraic_aeval hy_alg (F.derivative.map f)
    refine ⟨hy_alg, ?_⟩
    simpa [y', div_eq_mul_inv] using hnum_alg.neg.mul (IsAlgebraic.inv_iff.mpr hden_alg)

/-- Concrete `W.kernelBivariatePoly` instantiation of Remark 3(i) recovering
`1 + z₀^2 * W.derivP (u z₀) * u' = 0`. -/
theorem kernelBivariatePoly_deriv_formula (W : DirectedWalk) {u : ℂ → ℂ} {z₀ u' : ℂ}
    (hz₀ : z₀ ≠ 0) (hu₀ : u z₀ ≠ 0) (hder : W.derivP (u z₀) ≠ 0)
    (hderiv : HasDerivAt u u' z₀)
    (hker : ∀ᶠ z in 𝓝 z₀, (W.kernelPoly z).eval (u z) = 0) :
    u' = -(((partialDerivZ W.kernelBivariatePoly).map (Polynomial.evalRingHom z₀)).eval (u z₀)) /
      (W.kernelBivariatePoly.derivative.map (Polynomial.evalRingHom z₀)).eval (u z₀) ∧
    1 + z₀ ^ 2 * W.derivP (u z₀) * u' = 0 := by
  have hker_biv : ∀ᶠ z in 𝓝 z₀,
      (W.kernelBivariatePoly.map (Polynomial.evalRingHom z)).eval (u z) = 0 := by
    filter_upwards [hker] with z hz
    rw [W.kernelBivariatePoly_map_eval, hz]
  have h1zP : 1 - z₀ * W.evalP (u z₀) = 0 := by
    have h0 := hker.self_of_nhds
    rw [W.kernelPoly_eval_eq z₀ hu₀] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hu₀)
  have hdY_eq : (W.kernelBivariatePoly.derivative.map (Polynomial.evalRingHom z₀)).eval (u z₀) =
      -(z₀ * u z₀ ^ W.c * W.derivP (u z₀)) := by
    rw [← Polynomial.derivative_map, W.kernelBivariatePoly_map_eval,
      kernelPoly_deriv_eval W z₀ hu₀, h1zP]
    ring
  have hdY_ne : (W.kernelBivariatePoly.derivative.map (Polynomial.evalRingHom z₀)).eval (u z₀) ≠
      0 := by
    rw [hdY_eq]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz₀ (pow_ne_zero _ hu₀)) hder)
  have hu'_form := (remark_algebrprop_part_i.{0} W.kernelBivariatePoly).1 hker_biv hderiv hdY_ne
  refine ⟨hu'_form, ?_⟩
  have hpd : partialDerivZ W.kernelBivariatePoly =
      -((W.shiftedPoly.map (algebraMap ℚ ℂ)).map Polynomial.C) := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k => ?_)
    rw [partialDerivZ_coeff, DirectedWalk.kernelBivariatePoly]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_neg, Polynomial.coeff_map, map_sub]
    have hconst : Polynomial.derivative (if k = W.c then (1 : Polynomial ℂ) else 0) = 0 := by
      split_ifs <;> simp
    rw [hconst, zero_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_C, mul_zero, add_zero]
  have hdz_eq :
      ((partialDerivZ W.kernelBivariatePoly).map (Polynomial.evalRingHom z₀)).eval (u z₀) =
        -((W.shiftedPoly.map (algebraMap ℚ ℂ)).eval (u z₀)) := by
    rw [hpd, Polynomial.map_neg, Polynomial.map_map,
      show (Polynomial.evalRingHom z₀).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext (fun x => by simp), Polynomial.map_id, Polynomial.eval_neg]
  have hP_eq : W.evalP (u z₀) = z₀⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination -h1zP)
  rw [hu'_form, hdz_eq, hdY_eq, W.shiftedPoly_eval_eq hu₀, hP_eq]
  have hu_pow_ne : u z₀ ^ W.c ≠ 0 := pow_ne_zero _ hu₀
  field_simp [hz₀, hu_pow_ne, hder]
  ring

private noncomputable def DirectedWalk.derivShiftedPoly (W : DirectedWalk) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (W.c + W.d + 1),
    Polynomial.C (((k : ℤ) - W.c) * W.weight ((k : ℤ) - W.c)) * Polynomial.X ^ k

private lemma derivShiftedPoly_ne_zero (W : DirectedWalk) : W.derivShiftedPoly ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff (W.c + W.d)) h0
  rw [DirectedWalk.derivShiftedPoly, coeff_finset_sum, Polynomial.coeff_zero] at hc
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  rw [Finset.sum_eq_single (W.c + W.d)] at hc
  · simp only [↓reduceIte, mul_one, show ((W.c + W.d : ℕ) : ℤ) - W.c = (W.d : ℤ) by omega] at hc
    push_cast at hc
    rw [add_sub_cancel_left] at hc
    exact (mul_pos (Nat.cast_pos.mpr W.hd) W.weight_d_pos).ne' hc
  · intro k _ hkn; simp [Ne.symm hkn]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma derivShiftedPoly_eval_eq (W : DirectedWalk) {u : ℂ} (hu : u ≠ 0) :
    (W.derivShiftedPoly.map (algebraMap ℚ ℂ)).eval u = u ^ (W.c + 1) * W.derivP u := by
  rw [DirectedWalk.derivShiftedPoly, W.derivP_def, Polynomial.map_sum]
  change (Polynomial.evalRingHom u) (∑ k ∈ Finset.range (W.c + W.d + 1), _) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mul_sum, eq_ratCast, Rat.cast_mul]
  refine Finset.sum_bij (fun k _ => (k : ℤ) - W.c)
    (fun k hk => by rw [Finset.mem_range] at hk; rw [W.mem_jumpRange_iff]; omega)
    (fun _ _ _ _ h => by omega)
    (fun j hj => by
      rw [W.mem_jumpRange_iff] at hj
      exact ⟨(j + W.c).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun k _ => by
      have hpow : u ^ k = u ^ (W.c + 1) * u ^ (((k : ℤ) - W.c) - 1) := by
        rw [← zpow_natCast u k, ← zpow_natCast u (W.c + 1), ← zpow_add₀ hu]; congr 1; omega
      rw [hpow]; push_cast; ring)

/-- Remark 3(ii) (`rem:algebrprop`, `rhbridge.tex:717-722`): when two roots `v r` and `v s`
(`r ≠ s`) of a kernel root tuple `v : Fin W.d → ℂ` collide (`v r = v s = υ`), the Lagrange
denominator `(lagrangeQ v r).eval υ` vanishes, `υ ≠ 0`, `1 - z P(υ) = 0`, `P'(υ) = 0`, and
both `υ` and `z` are algebraic over `ℚ`. -/
theorem remark_algebrprop_part_ii (W : DirectedWalk) {z : ℂ} (hz : z ≠ 0)
    (v : Fin W.d → ℂ) {r s : Fin W.d} (hrs : r ≠ s) (hcol : v r = v s)
    (hdiv : (∏ k : Fin W.d, (Polynomial.X - Polynomial.C (v k))) ∣ W.kernelPoly z) :
    let υ := v r
    (lagrangeQ v r).eval υ = 0 ∧
    υ ≠ 0 ∧ 1 - z * W.evalP υ = 0 ∧ W.derivP υ = 0 ∧
    IsAlgebraic ℚ υ ∧ IsAlgebraic ℚ z := by
  intro υ
  have hQ0 : (lagrangeQ v r).eval υ = 0 := by
    rw [lagrangeQ_eval]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
      (by simp [υ, hcol])
  have hsq_dvd : (Polynomial.X - Polynomial.C υ) ^ 2 ∣ W.kernelPoly z := by
    have hprod_eq : (∏ k : Fin W.d, (Polynomial.X - Polynomial.C (v k))) =
        (Polynomial.X - Polynomial.C υ) ^ 2 *
          ∏ k ∈ (Finset.univ.erase r).erase s, (Polynomial.X - Polynomial.C (v k)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => Polynomial.X - Polynomial.C (v k))
          (Finset.mem_univ r),
        ← Finset.mul_prod_erase (Finset.univ.erase r)
          (fun k => Polynomial.X - Polynomial.C (v k))
          (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
      simp only [υ, hcol]; ring
    exact dvd_trans ⟨_, hprod_eq⟩ hdiv
  rcases hsq_dvd with ⟨R, hR⟩
  have hK_eval : (W.kernelPoly z).eval υ = 0 := by
    rw [hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow two_ne_zero, zero_mul]
  have hK_deriv : (Polynomial.derivative (W.kernelPoly z)).eval υ = 0 := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
  have hυ_ne : υ ≠ 0 := ne_zero_of_kernelPoly_eval_zero W hz hK_eval
  have h1zP : 1 - z * W.evalP υ = 0 := by
    rw [W.kernelPoly_eval_eq z hυ_ne] at hK_eval
    exact (mul_eq_zero.mp hK_eval).resolve_left (pow_ne_zero _ hυ_ne)
  have hderivP0 : W.derivP υ = 0 := by
    have hder := kernelPoly_deriv_eval W z hυ_ne
    rw [hK_deriv, h1zP, mul_zero, zero_sub] at hder
    exact (mul_eq_zero.mp (neg_eq_zero.mp hder.symm)).resolve_left
      (mul_ne_zero hz (pow_ne_zero _ hυ_ne))
  have hυ_alg : IsAlgebraic ℚ υ := ⟨W.derivShiftedPoly, derivShiftedPoly_ne_zero W, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, derivShiftedPoly_eval_eq W hυ_ne,
      hderivP0, mul_zero]⟩
  have hz_alg : IsAlgebraic ℚ z := by
    rw [show z = (W.evalP υ)⁻¹ from eq_inv_of_mul_eq_one_right (by linear_combination -h1zP)]
    exact IsAlgebraic.inv_iff.mpr (isAlgebraic_evalP W hυ_alg)
  exact ⟨hQ0, hυ_ne, h1zP, hderivP0, hυ_alg, hz_alg⟩

private lemma branchPointWalk_kernelPoly_natDegree {ζ : ℂ} (hζ : ζ ≠ 0) :
    (branchPointWalk.kernelPoly ζ).natDegree = 4 ∧
      (branchPointWalk.kernelPoly ζ).leadingCoeff = -ζ := by
  have hcoeff4 : (branchPointWalk.kernelPoly ζ).coeff 4 = -ζ := by
    have h4 := kernelPoly_coeff_c_add_d branchPointWalk ζ
    rw [branchPointWalk_c, branchPointWalk_d] at h4
    have hwd : (branchPointWalk.weight (3 : ℤ) : ℂ) = 1 := by
      rw [branchPointWalk_weight]; norm_num
    simpa [hwd] using h4
  have hdeg_le : (branchPointWalk.kernelPoly ζ).natDegree ≤ 4 := by
    rw [branchPointWalk.kernelPoly_def, branchPointWalk_c, branchPointWalk_shiftedPoly]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    have hmap : ((1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 : Polynomial ℚ).map (algebraMap ℚ ℂ)).natDegree ≤ 4 := by
      refine le_trans (Polynomial.natDegree_map_le) ?_
      compute_degree!
    exact hmap
  have hdeg : (branchPointWalk.kernelPoly ζ).natDegree = 4 :=
    le_antisymm hdeg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff4]; exact neg_ne_zero.mpr hζ))
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff4]⟩

/-- Concrete instantiation of Remark 3(ii) (`rem:algebrprop`) on `branchPointWalk` at `(v, ζ)`
from `property_domin_false`. -/
theorem branchPointWalk_remark_algebrprop_part_ii :
    ∃ (ζ : ℂ) (u : Fin branchPointWalk.c → ℂ) (v_vec : Fin branchPointWalk.d → ℂ)
      (r s : Fin branchPointWalk.d),
      0 < ‖ζ‖ ∧ ‖ζ‖ < branchPointWalk.domSingularity ∧ r ≠ s ∧ v_vec r = v_vec s ∧
      branchPointWalk.kernelPoly ζ =
        Polynomial.C (-(branchPointWalk.weight branchPointWalk.d : ℂ) * ζ) *
          (∏ j : Fin branchPointWalk.c, (Polynomial.X - Polynomial.C (u j))) *
          (∏ k : Fin branchPointWalk.d, (Polynomial.X - Polynomial.C (v_vec k))) ∧
      (lagrangeQ v_vec r).eval (v_vec r) = 0 ∧
      (v_vec r) ≠ 0 ∧ 1 - ζ * branchPointWalk.evalP (v_vec r) = 0 ∧
      branchPointWalk.derivP (v_vec r) = 0 ∧
      IsAlgebraic ℚ (v_vec r) ∧ IsAlgebraic ℚ ζ := by
  rcases property_domin_false with ⟨v, ζ, _, _, _, _, hζ_pos, hζ_lt, hK_eval, hK_deriv⟩
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  set K : Polynomial ℂ := branchPointWalk.kernelPoly ζ
  set υ : ℂ := (v : ℂ)
  rcases Polynomial.dvd_iff_isRoot.mpr hK_eval with ⟨Q, hKQ⟩
  have hQ_eval : Q.eval υ = 0 := by
    have hd := congrArg Polynomial.derivative hKQ
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hd
    have hde := congrArg (Polynomial.eval υ) hd
    rw [hK_deriv] at hde
    simpa using hde.symm
  rcases Polynomial.dvd_iff_isRoot.mpr hQ_eval with ⟨R, hQR⟩
  have hKR : K = (Polynomial.X - Polynomial.C υ) ^ 2 * R := by rw [hKQ, hQR]; ring
  obtain ⟨hK_deg, hK_lc⟩ := branchPointWalk_kernelPoly_natDegree hζ_ne
  have hR_ne : R ≠ 0 := fun h0 => by
    have h0' := hKR; rw [h0, mul_zero] at h0'
    have hd0 : K.natDegree = 0 := by rw [h0', Polynomial.natDegree_zero]
    rw [show K.natDegree = 4 from hK_deg] at hd0
    norm_num at hd0
  have hX2_monic : ((Polynomial.X - Polynomial.C υ) ^ 2).Monic := (Polynomial.monic_X_sub_C υ).pow 2
  have hR_deg : R.natDegree = 2 := by
    have hsum := Polynomial.natDegree_mul hX2_monic.ne_zero hR_ne
    rw [← hKR, hK_deg, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hsum; omega
  have hR_lc : R.leadingCoeff = -ζ := by
    have hmul := Polynomial.leadingCoeff_mul ((Polynomial.X - Polynomial.C υ) ^ 2) R
    rw [← hKR, hK_lc, hX2_monic.leadingCoeff, one_mul] at hmul
    exact hmul.symm
  have hR_splits : R.Splits := IsAlgClosed.splits R
  rcases Multiset.card_eq_two.mp (hR_deg ▸ hR_splits.natDegree_eq_card_roots.symm) with
    ⟨r₁, r₂, hR_roots⟩
  have hR_fac : R = Polynomial.C (-ζ) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) := by
    have hprod := hR_splits.eq_prod_roots; rw [hR_lc, hR_roots] at hprod
    simpa [mul_assoc] using hprod
  let u : Fin branchPointWalk.c → ℂ := fun _ => r₁
  let v_vec : Fin branchPointWalk.d → ℂ := fun k =>
    if k.1 = 0 then υ else if k.1 = 1 then υ else r₂
  let r₀ : Fin branchPointWalk.d := ⟨0, by rw [branchPointWalk_d]; omega⟩
  let s₀ : Fin branchPointWalk.d := ⟨1, by rw [branchPointWalk_d]; omega⟩
  have hrs : r₀ ≠ s₀ := fun h => by
    have hv := congrArg Fin.val h
    simp [r₀, s₀] at hv
  have hcol : v_vec r₀ = v_vec s₀ := by simp [v_vec, r₀, s₀]
  have hu_prod : (∏ j : Fin branchPointWalk.c, (Polynomial.X - Polynomial.C (u j))) =
      Polynomial.X - Polynomial.C r₁ := by
    rw [← (finCongr branchPointWalk_c.symm).prod_comp, Fin.prod_univ_one]
  have hv_prod : (∏ k : Fin branchPointWalk.d, (Polynomial.X - Polynomial.C (v_vec k))) =
      (Polynomial.X - Polynomial.C υ) ^ 2 * (Polynomial.X - Polynomial.C r₂) := by
    rw [← (finCongr branchPointWalk_d.symm).prod_comp, Fin.prod_univ_three]
    have h0 : (finCongr branchPointWalk_d.symm 0).1 = 0 := rfl
    have h1 : (finCongr branchPointWalk_d.symm 1).1 = 1 := rfl
    have h2 : (finCongr branchPointWalk_d.symm 2).1 = 2 := rfl
    simp only [v_vec, h0, h1, h2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    ring
  have hwd : (branchPointWalk.weight branchPointWalk.d : ℂ) = 1 := by
    rw [branchPointWalk_d, branchPointWalk_weight]; norm_num
  have hfac : K = Polynomial.C (-(branchPointWalk.weight branchPointWalk.d : ℂ) * ζ) *
      (∏ j : Fin branchPointWalk.c, (Polynomial.X - Polynomial.C (u j))) *
      (∏ k : Fin branchPointWalk.d, (Polynomial.X - Polynomial.C (v_vec k))) := by
    rw [hKR, hR_fac, hwd, hu_prod, hv_prod]; ring
  have hdiv : (∏ k : Fin branchPointWalk.d, (Polynomial.X - Polynomial.C (v_vec k))) ∣
      branchPointWalk.kernelPoly ζ :=
    ⟨Polynomial.C (-(branchPointWalk.weight branchPointWalk.d : ℂ) * ζ) *
      (∏ j : Fin branchPointWalk.c, (Polynomial.X - Polynomial.C (u j))),
      by rw [mul_comm, ← hfac]⟩
  exact ⟨ζ, u, v_vec, r₀, s₀, hζ_pos, hζ_lt, hrs, hcol, hfac,
    remark_algebrprop_part_ii branchPointWalk hζ_ne v_vec hrs hcol hdiv⟩

/-! ### Section 3: `Example 1` (`ex:negcoef`) and Joint Non-Vacuity Witnesses -/

private lemma exampleNegCoeffWalk_weights :
    exampleNegCoeffWalk.weight (-3) = 1 / 8 ∧
    exampleNegCoeffWalk.weight (-2) = 1 / 6 ∧
    exampleNegCoeffWalk.weight (-1) = 0 ∧
    exampleNegCoeffWalk.weight 0 = 0 ∧
    exampleNegCoeffWalk.weight 1 = 17 / 24 := by
  have heval : ∀ u : ℝ, u ≠ 0 →
      (exampleNegCoeffWalk.weight (-3) : ℝ) + (exampleNegCoeffWalk.weight (-2) : ℝ) * u +
        (exampleNegCoeffWalk.weight (-1) : ℝ) * u ^ 2 + (exampleNegCoeffWalk.weight 0 : ℝ) * u ^ 3 +
        (exampleNegCoeffWalk.weight 1 : ℝ) * u ^ 4 =
      (1 / 8 : ℝ) + (1 / 6 : ℝ) * u + (17 / 24 : ℝ) * u ^ 4 := by
    intro u hu
    have hdef := exampleNegCoeffWalk_evalPReal u
    rw [DirectedWalk.evalPReal_def, exampleNegCoeffWalk_jumpRange,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hdef
    have hm1 : u ^ (-1 : ℤ) = u⁻¹ := zpow_neg_one u
    have hm2 : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hm3 : u ^ (-3 : ℤ) = (u ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [hm1, hm2, hm3, zpow_zero, zpow_one] at hdef
    field_simp [hu] at hdef
    linarith [hdef]
  have h1 := heval 1 (by norm_num)
  have h2 := heval 2 (by norm_num)
  have h3 := heval 3 (by norm_num)
  have h4 := heval 4 (by norm_num)
  have h5 := heval 5 (by norm_num)
  norm_num at h1 h2 h3 h4 h5
  exact ⟨Rat.cast_injective (α := ℝ) (by push_cast; linarith),
    Rat.cast_injective (α := ℝ) (by push_cast; linarith),
    Rat.cast_injective (α := ℝ) (by push_cast; linarith),
    Rat.cast_injective (α := ℝ) (by push_cast; linarith),
    Rat.cast_injective (α := ℝ) (by push_cast; linarith)⟩

/-- Verification of standing hypotheses for `exampleNegCoeffWalk` (`ex:negcoef`,
`rhbridge.tex:823`): aperiodic, reduced, probability walk (`P(1) = 1`), and `P'(1) = 0`. -/
theorem exampleNegCoeffWalk_standing_hypotheses :
    exampleNegCoeffWalk.IsAperiodic ∧ exampleNegCoeffWalk.IsReduced ∧
      exampleNegCoeffWalk.IsProbabilityWalk ∧ exampleNegCoeffWalk.derivPReal 1 = 0 := by
  obtain ⟨hw_m3, hw_m2, hw_m1, hw_0, hw_1⟩ := exampleNegCoeffWalk_weights
  have hjset : exampleNegCoeffWalk.jumpSet = {-3, -2, 1} := by
    rw [exampleNegCoeffWalk.jumpSet_def, exampleNegCoeffWalk_jumpRange]
    ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hj⟩ <;> simp [hw_m1, hw_0] at hj ⊢
    · rintro (rfl | rfl | rfl) <;> simp [hw_m3, hw_m2, hw_1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exampleNegCoeffWalk.isAperiodic_iff, exampleNegCoeffWalk.fundamentalPeriod_def,
      hjset, exampleNegCoeffWalk_c]
    decide
  · rw [exampleNegCoeffWalk.isReduced_iff, hjset]; decide
  · rw [exampleNegCoeffWalk.isProbabilityWalk_iff, exampleNegCoeffWalk_jumpRange,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hw_m3, hw_m2, hw_m1, hw_0, hw_1]
    norm_num
  · rw [exampleNegCoeffWalk_derivPReal]; norm_num

private lemma exampleNegCoeffWalk_kernel_poly_eq {t q : ℝ} (ht : t ≠ 0) (hq : q ≠ 0) :
    8 * q ^ 3 * (1 - t ^ 3 * exampleNegCoeffWalk.evalPReal (t * q)) =
      (8 * q ^ 3 - (4 / 3 : ℝ) * t * q - 1) - (17 / 3 : ℝ) * t ^ 4 * q ^ 4 := by
  rw [exampleNegCoeffWalk_evalPReal]
  have hu : t * q ≠ 0 := mul_ne_zero ht hq
  have h1 : (t * q) ^ (-2 : ℤ) = (t ^ 2 * q ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, mul_pow]
  have h2 : (t * q) ^ (-3 : ℤ) = (t ^ 3 * q ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, mul_pow]
  rw [h1, h2]; field_simp [ht, hq, hu]; ring

private noncomputable def exQlo (t : ℝ) : ℝ := 1 / 2 + t / 9 - 4 * t ^ 3 / 2187
private noncomputable def exE5 (t : ℝ) : ℝ := (37435 / 629856 : ℝ) * t ^ 4
private noncomputable def exQ5 (t : ℝ) : ℝ := exQlo t + exE5 t

private lemma exQlo_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    1 / 2 < exQlo t ∧ exQlo t < 5 / 9 ∧ exQlo t - 1 / 2 ≤ t / 9 := by
  have ht2 : t ^ 2 < 1 / 4 := by
    have := pow_lt_pow_left₀ ht1 (le_of_lt ht0) (by norm_num : 2 ≠ 0)
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have h4t3 : 4 * t ^ 3 < t :=
    calc 4 * t ^ 3 = 4 * t ^ 2 * t := by ring
      _ < 4 * (1 / 4) * t := by gcongr
      _ = t := by ring
  have hpos : 0 < 4 * t ^ 3 / 2187 := by positivity
  unfold exQlo; exact ⟨by linarith, by linarith, by linarith⟩

private lemma exE5_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    0 < exE5 t ∧ exE5 t ≤ (1 / 16 : ℝ) * t ^ 4 ∧ t ^ 3 ≤ 1 / 8 ∧ t ^ 4 < 1 / 16 := by
  have hc : (37435 / 629856 : ℝ) ≤ 1 / 16 := by norm_num
  have h3 := pow_le_pow_left₀ (le_of_lt ht0) (le_of_lt ht1) 3
  have h4 := pow_lt_pow_left₀ ht1 (le_of_lt ht0) (by norm_num : 4 ≠ 0)
  exact ⟨by unfold exE5; positivity, by unfold exE5; gcongr,
    by linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num],
    by linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]⟩

private lemma exampleNegCoeffWalk_res5_A {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    |((8 * exQlo t ^ 3 - (4 / 3 : ℝ) * t * exQlo t - 1) + (16 / 6561 : ℝ) * t ^ 4)| ≤
      (1 / 1000 : ℝ) * t ^ 5 := by
  have ht5 : 0 < t ^ 5 := pow_pos ht0 5
  have hle1 : t ≤ 1 := by linarith
  rw [show ((8 * exQlo t ^ 3 - (4 / 3 : ℝ) * t * exQlo t - 1) + (16 / 6561 : ℝ) * t ^ 4) =
      t ^ 5 * (-(32 / 59049 : ℝ) + (64 / 1594323 : ℝ) * t +
        (128 / 14348907 : ℝ) * t ^ 2 - (512 / 10460353203 : ℝ) * t ^ 4) by unfold exQlo; ring,
    abs_mul, abs_of_pos ht5]
  have hbd : ∀ {c : ℝ} {n : ℕ}, 0 ≤ c → c ≤ 1 / 10000 → c * t ^ n ≤ 1 / 10000 :=
    fun {c n} _ hc => by
      have : t ^ n ≤ 1 := pow_le_one₀ (le_of_lt ht0) hle1
      calc c * t ^ n ≤ (1 / 10000 : ℝ) * 1 := by gcongr
        _ = 1 / 10000 := by ring
  have hfac : |-(32 / 59049 : ℝ) + (64 / 1594323 : ℝ) * t +
      (128 / 14348907 : ℝ) * t ^ 2 - (512 / 10460353203 : ℝ) * t ^ 4| ≤ (1 / 1000 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [
      by simpa using hbd (c := 64 / 1594323) (n := 1) (by norm_num) (by norm_num),
      hbd (c := 128 / 14348907) (n := 2) (by norm_num) (by norm_num),
      hbd (c := 512 / 10460353203) (n := 4) (by norm_num) (by norm_num),
      show -(6 / 10000 : ℝ) ≤ -(32 / 59049 : ℝ) by norm_num,
      show -(32 / 59049 : ℝ) ≤ 0 by norm_num,
      show 0 ≤ (64 / 1594323 : ℝ) * t by positivity,
      show 0 ≤ (128 / 14348907 : ℝ) * t ^ 2 by positivity,
      show 0 ≤ (512 / 10460353203 : ℝ) * t ^ 4 by positivity]
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfac (le_of_lt ht5)

private lemma exampleNegCoeffWalk_lo_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    1 - t ^ 3 * exampleNegCoeffWalk.evalPReal (t * exQlo t) < 0 ∧
      -(1 / 100 : ℝ) * t ^ 4 < 8 * exQlo t ^ 3 - (4 / 3 : ℝ) * t * exQlo t - 1 := by
  have hq_lo_gt : 1 / 2 < exQlo t := (exQlo_bounds ht0 ht1).1
  have ht4 : 0 < t ^ 4 := pow_pos ht0 4
  have hA := abs_le.mp (exampleNegCoeffWalk_res5_A ht0 ht1)
  have ht54 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one (le_of_lt ht0) (by linarith) (by decide)
  have hpoly_neg :
      (8 * exQlo t ^ 3 - (4 / 3 : ℝ) * t * exQlo t - 1) - (17 / 3 : ℝ) * t ^ 4 * exQlo t ^ 4 < 0 :=
    by linarith only [hA.2, ht54, ht4, show 0 < (17 / 3 : ℝ) * t ^ 4 * exQlo t ^ 4 by positivity]
  have hhid := exampleNegCoeffWalk_kernel_poly_eq (q := exQlo t) (ne_of_gt ht0) (by linarith)
  exact ⟨neg_of_mul_neg_right (hhid.symm ▸ hpoly_neg) (by positivity),
    by linarith only [hA.1, ht54, ht4]⟩

private lemma exampleNegCoeffWalk_hi_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let q_hi : ℝ := exQlo t + (1 / 4 : ℝ) * t ^ 4
    0 < 1 - t ^ 3 * exampleNegCoeffWalk.evalPReal (t * q_hi) := by
  intro q_hi
  let e_hi : ℝ := (1 / 4 : ℝ) * t ^ 4
  have ht4 : t ^ 4 < 1 / 16 := (exE5_bounds ht0 ht1).2.2.2
  obtain ⟨hq_lo_gt, hq_lo_lt, _⟩ := exQlo_bounds ht0 ht1
  have hqhi_eq : q_hi = exQlo t + e_hi := rfl
  have hq_hi_gt : 1 / 2 < q_hi := by
    linarith only [hqhi_eq, hq_lo_gt, show 0 < e_hi by dsimp [e_hi]; positivity]
  have hq_hi_lt : q_hi < 3 / 5 := by
    linarith only [hqhi_eq, hq_lo_lt, show e_hi < 1 / 64 by dsimp [e_hi]; linarith only [ht4]]
  have hexp : 8 * q_hi ^ 3 - (4 / 3 : ℝ) * t * q_hi - 1 =
      (8 * exQlo t ^ 3 - (4 / 3 : ℝ) * t * exQlo t - 1) + 24 * exQlo t ^ 2 * e_hi +
        24 * exQlo t * e_hi ^ 2 + 8 * e_hi ^ 3 - (4 / 3 : ℝ) * t * e_hi := by rw [hqhi_eq]; ring
  have h24 : (3 / 2 : ℝ) * t ^ 4 < 24 * exQlo t ^ 2 * e_hi := by
    have hq2 : (1 / 4 : ℝ) < exQlo t ^ 2 := by
      have := pow_lt_pow_left₀ hq_lo_gt (by positivity) (by norm_num : 2 ≠ 0)
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    calc (3 / 2 : ℝ) * t ^ 4 = 24 * (1 / 4 : ℝ) * ((1 / 4 : ℝ) * t ^ 4) := by ring
      _ < 24 * exQlo t ^ 2 * e_hi := by dsimp [e_hi]; gcongr
  have hte : (4 / 3 : ℝ) * t * e_hi < (1 / 6 : ℝ) * t ^ 4 :=
    calc (4 / 3 : ℝ) * t * e_hi < (4 / 3 : ℝ) * (1 / 2 : ℝ) * ((1 / 4 : ℝ) * t ^ 4) := by
          dsimp [e_hi]; gcongr
      _ = (1 / 6 : ℝ) * t ^ 4 := by ring
  have h17 : (17 / 3 : ℝ) * t ^ 4 * q_hi ^ 4 < (3 / 4 : ℝ) * t ^ 4 := by
    have hq4 := pow_lt_pow_left₀ hq_hi_lt (by linarith only [hq_hi_gt]) (by norm_num : 4 ≠ 0)
    have hc : (17 / 3 : ℝ) * (3 / 5 : ℝ) ^ 4 < 3 / 4 := by norm_num
    calc (17 / 3 : ℝ) * t ^ 4 * q_hi ^ 4 < (17 / 3 : ℝ) * t ^ 4 * (3 / 5 : ℝ) ^ 4 := by gcongr
      _ = ((17 / 3 : ℝ) * (3 / 5 : ℝ) ^ 4) * t ^ 4 := by ring
      _ < (3 / 4 : ℝ) * t ^ 4 := by gcongr
  have hpos_rhs :
      0 < (8 * q_hi ^ 3 - (4 / 3 : ℝ) * t * q_hi - 1) - (17 / 3 : ℝ) * t ^ 4 * q_hi ^ 4 := by
    linarith only [hexp, (exampleNegCoeffWalk_lo_neg ht0 ht1).2, h24, hte, h17, pow_pos ht0 4,
      show 0 < 24 * exQlo t * e_hi ^ 2 + 8 * e_hi ^ 3 by positivity]
  have hid := exampleNegCoeffWalk_kernel_poly_eq (q := q_hi) (ne_of_gt ht0) (by linarith)
  exact pos_of_mul_pos_right (hid.symm ▸ hpos_rhs) (by positivity)

private lemma exampleNegCoeffWalk_res5_B {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    |24 * (exQlo t ^ 2 - 1 / 4) * exE5 t + 24 * exQlo t * exE5 t ^ 2 + 8 * exE5 t ^ 3 -
      (4 / 3 : ℝ) * t * exE5 t| ≤ (1 / 5 : ℝ) * t ^ 5 := by
  obtain ⟨hq_lo_gt, hq_lo_lt, hqsub_le⟩ := exQlo_bounds ht0 ht1
  obtain ⟨he5_pos, he5_le, ht3_le, _⟩ := exE5_bounds ht0 ht1
  have ht7_le : t ^ 7 ≤ 1 := pow_le_one₀ (le_of_lt ht0) (by linarith)
  have hq2_pos : 0 < exQlo t ^ 2 - 1 / 4 := by
    rw [show exQlo t ^ 2 - 1 / 4 = (exQlo t - 1 / 2) * (exQlo t + 1 / 2) by ring]
    exact mul_pos (by linarith only [hq_lo_gt]) (by linarith only [hq_lo_gt])
  have hq2_le : 24 * (exQlo t ^ 2 - 1 / 4) ≤ 3 * t := by
    have hsum_le : exQlo t + 1 / 2 ≤ 9 / 8 := by linarith only [hq_lo_lt]
    have hsub_nn : 0 ≤ exQlo t - 1 / 2 := by linarith only [hq_lo_gt]
    calc 24 * (exQlo t ^ 2 - 1 / 4) = 24 * ((exQlo t - 1 / 2) * (exQlo t + 1 / 2)) := by ring
      _ ≤ 24 * ((t / 9) * (9 / 8)) := by gcongr
      _ = 3 * t := by ring
  have hT1_lo : -(1 / 12 : ℝ) * t ^ 5 ≤
      (24 * (exQlo t ^ 2 - 1 / 4) - (4 / 3 : ℝ) * t) * exE5 t := by
    have h2 : (4 / 3 : ℝ) * t * exE5 t ≤ (1 / 12 : ℝ) * t ^ 5 :=
      calc (4 / 3 : ℝ) * t * exE5 t ≤ (4 / 3 : ℝ) * t * ((1 / 16 : ℝ) * t ^ 4) := by gcongr
        _ = (1 / 12 : ℝ) * t ^ 5 := by ring
    linarith only [h2, show 0 ≤ 24 * (exQlo t ^ 2 - 1 / 4) * exE5 t by positivity]
  have hT1_hi :
      (24 * (exQlo t ^ 2 - 1 / 4) - (4 / 3 : ℝ) * t) * exE5 t ≤ (5 / 48 : ℝ) * t ^ 5 :=
    calc (24 * (exQlo t ^ 2 - 1 / 4) - (4 / 3 : ℝ) * t) * exE5 t
        ≤ (5 / 3 : ℝ) * t * exE5 t := by
          have : 24 * (exQlo t ^ 2 - 1 / 4) - (4 / 3 : ℝ) * t ≤ (5 / 3 : ℝ) * t := by
            linarith only [hq2_le]
          gcongr
      _ ≤ (5 / 3 : ℝ) * t * ((1 / 16 : ℝ) * t ^ 4) := by gcongr
      _ = (5 / 48 : ℝ) * t ^ 5 := by ring
  have hT2_hi : 24 * exQlo t * exE5 t ^ 2 ≤ (1 / 50 : ℝ) * t ^ 5 := by
    have hq_le1 : exQlo t ≤ 1 := by linarith only [hq_lo_lt]
    have hc : (24 / 2048 : ℝ) ≤ 1 / 50 := by norm_num
    calc 24 * exQlo t * exE5 t ^ 2 ≤ 24 * 1 * ((1 / 16 : ℝ) * t ^ 4) ^ 2 := by gcongr
      _ = (24 / 256 : ℝ) * t ^ 3 * t ^ 5 := by ring
      _ ≤ (24 / 256 : ℝ) * (1 / 8 : ℝ) * t ^ 5 := by gcongr
      _ = (24 / 2048 : ℝ) * t ^ 5 := by ring
      _ ≤ (1 / 50 : ℝ) * t ^ 5 := by gcongr
  have hT3_hi : 8 * exE5 t ^ 3 ≤ (1 / 500 : ℝ) * t ^ 5 := by
    have hc : (8 / 4096 : ℝ) ≤ 1 / 500 := by norm_num
    calc 8 * exE5 t ^ 3 ≤ 8 * ((1 / 16 : ℝ) * t ^ 4) ^ 3 := by gcongr
      _ = (8 / 4096 : ℝ) * t ^ 7 * t ^ 5 := by ring
      _ ≤ (8 / 4096 : ℝ) * 1 * t ^ 5 := by gcongr
      _ = (8 / 4096 : ℝ) * t ^ 5 := by ring
      _ ≤ (1 / 500 : ℝ) * t ^ 5 := by gcongr
  rw [show 24 * (exQlo t ^ 2 - 1 / 4) * exE5 t + 24 * exQlo t * exE5 t ^ 2 + 8 * exE5 t ^ 3 -
      (4 / 3 : ℝ) * t * exE5 t = (24 * (exQlo t ^ 2 - 1 / 4) - (4 / 3 : ℝ) * t) * exE5 t +
        24 * exQlo t * exE5 t ^ 2 + 8 * exE5 t ^ 3 by ring, abs_le]
  constructor <;> linarith only [hT1_lo, hT1_hi, hT2_hi, hT3_hi, show 0 < t ^ 5 from pow_pos ht0 5,
    show 0 ≤ 24 * exQlo t * exE5 t ^ 2 by positivity, show 0 ≤ 8 * exE5 t ^ 3 by positivity]

private lemma exampleNegCoeffWalk_res5_C {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    |(17 / 3 : ℝ) * t ^ 4 * (exQ5 t - 1 / 2) *
      (exQ5 t ^ 3 + exQ5 t ^ 2 / 2 + exQ5 t / 4 + 1 / 8)| ≤ (17 / 40 : ℝ) * t ^ 5 := by
  obtain ⟨hq_lo_gt, hq_lo_lt, hqsub_le⟩ := exQlo_bounds ht0 ht1
  obtain ⟨he5_pos, he5_le, ht3_le, ht4_lt⟩ := exE5_bounds ht0 ht1
  have he5_le_t : exE5 t ≤ (1 / 128 : ℝ) * t :=
    calc exE5 t ≤ (1 / 16 : ℝ) * t ^ 4 := he5_le
      _ = (1 / 16 : ℝ) * t ^ 3 * t := by ring
      _ ≤ (1 / 16 : ℝ) * (1 / 8 : ℝ) * t := by gcongr
      _ = (1 / 128 : ℝ) * t := by ring
  have hq5_eq : exQ5 t = exQlo t + exE5 t := rfl
  have hq5_gt : 1 / 2 < exQ5 t := by linarith only [hq5_eq, hq_lo_gt, he5_pos]
  have hq5_sub_le : exQ5 t - 1 / 2 ≤ (1 / 8 : ℝ) * t := by
    linarith only [hq5_eq, hqsub_le, he5_le_t, ht0]
  have hq5_le : exQ5 t ≤ 14 / 25 := by
    linarith only [hq5_eq, hq_lo_lt, show exE5 t ≤ 1 / 256 by linarith only [he5_le, ht4_lt]]
  have hq5_nn : 0 ≤ exQ5 t := by linarith only [hq5_gt]
  have hqcub_le : exQ5 t ^ 3 + exQ5 t ^ 2 / 2 + exQ5 t / 4 + 1 / 8 ≤ 3 / 5 := by
    linarith only [pow_le_pow_left₀ hq5_nn hq5_le 3, pow_le_pow_left₀ hq5_nn hq5_le 2, hq5_le,
      show (14 / 25 : ℝ) ^ 3 + (14 / 25 : ℝ) ^ 2 / 2 + (14 / 25 : ℝ) / 4 + 1 / 8 ≤ 3 / 5 by
        norm_num]
  have hsub_nn : 0 ≤ exQ5 t - 1 / 2 := by linarith only [hq5_gt]
  have hcub_nn : 0 ≤ exQ5 t ^ 3 + exQ5 t ^ 2 / 2 + exQ5 t / 4 + 1 / 8 := by positivity
  rw [abs_of_nonneg (by positivity)]
  calc (17 / 3 : ℝ) * t ^ 4 * (exQ5 t - 1 / 2) *
        (exQ5 t ^ 3 + exQ5 t ^ 2 / 2 + exQ5 t / 4 + 1 / 8)
      ≤ (17 / 3 : ℝ) * t ^ 4 * ((1 / 8 : ℝ) * t) * (3 / 5 : ℝ) := by gcongr
    _ = (17 / 40 : ℝ) * t ^ 5 := by ring

private lemma exampleNegCoeffWalk_res5_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let u_approx5 := t / 2 + t ^ 2 / 9 - 4 * t ^ 4 / 2187 + (37435 / 629856 : ℝ) * t ^ 5
    |1 - t ^ 3 * exampleNegCoeffWalk.evalPReal u_approx5| ≤ (1 : ℝ) * t ^ 5 := by
  intro u_approx5
  have hq_5_gt : 1 / 2 < exQ5 t := by
    linarith only [(exQlo_bounds ht0 ht1).1, (exE5_bounds ht0 ht1).1,
      show exQ5 t = exQlo t + exE5 t from rfl]
  have hid5 := exampleNegCoeffWalk_kernel_poly_eq (q := exQ5 t) (ne_of_gt ht0) (by linarith)
  rw [show t * exQ5 t = u_approx5 by dsimp [u_approx5]; unfold exQ5 exQlo exE5; ring] at hid5
  have hq5_8 : (1 : ℝ) ≤ 8 * exQ5 t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) (le_of_lt hq_5_gt) 3
    linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
  let A : ℝ := (8 * exQlo t ^ 3 - (4 / 3 : ℝ) * t * exQlo t - 1) + (16 / 6561 : ℝ) * t ^ 4
  let B : ℝ := 24 * (exQlo t ^ 2 - 1 / 4) * exE5 t + 24 * exQlo t * exE5 t ^ 2 +
    8 * exE5 t ^ 3 - (4 / 3 : ℝ) * t * exE5 t
  let C : ℝ := (17 / 3 : ℝ) * t ^ 4 * (exQ5 t - 1 / 2) *
    (exQ5 t ^ 3 + exQ5 t ^ 2 / 2 + exQ5 t / 4 + 1 / 8)
  have hpoly5_bound :
      |8 * exQ5 t ^ 3 - (4 / 3 : ℝ) * t * exQ5 t - 1 - (17 / 3 : ℝ) * t ^ 4 * exQ5 t ^ 4| ≤
        (1 : ℝ) * t ^ 5 := by
    rw [show 8 * exQ5 t ^ 3 - (4 / 3 : ℝ) * t * exQ5 t - 1 - (17 / 3 : ℝ) * t ^ 4 * exQ5 t ^ 4 =
        A + B - C by
      dsimp [A, B, C]; rw [show exQ5 t = exQlo t + exE5 t from rfl,
        show exE5 t = (37435 / 629856 : ℝ) * t ^ 4 from rfl]; ring]
    have hA : |A| ≤ (1 / 1000 : ℝ) * t ^ 5 := exampleNegCoeffWalk_res5_A ht0 ht1
    have hB : |B| ≤ (1 / 5 : ℝ) * t ^ 5 := exampleNegCoeffWalk_res5_B ht0 ht1
    have hC : |C| ≤ (17 / 40 : ℝ) * t ^ 5 := exampleNegCoeffWalk_res5_C ht0 ht1
    linarith only [abs_sub (A + B) C, abs_add_le A B, hA, hB, hC, pow_pos ht0 5]
  have hmul := congrArg abs hid5
  rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * exQ5 t ^ 3)] at hmul
  have hle := le_mul_of_one_le_left
    (abs_nonneg (1 - t ^ 3 * exampleNegCoeffWalk.evalPReal u_approx5)) hq5_8
  linarith only [hle, hmul, hpoly5_bound]

/-- Taylor expansion check for `exampleNegCoeffWalk` (`ex:negcoef`, `rhbridge.tex:828`): for every
`t ∈ (0, 1/2)`, setting `z = t^3 ∈ (0, 1) = (0, ρ)`, the unique small real root `u₁ ∈ (0, 1)` of
`1 - z P(u) = 0` satisfies `0 < u₁ - u_approx < t^5 / 4`, and the 5th-order approximation
`u_approx5(t)` satisfies `|1 - t^3 P(u_approx5 t)| ≤ t^5`. -/
theorem exampleNegCoeffWalk_smallRoot_taylor :
    ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let u_approx := t / 2 + t ^ 2 / 9 - 4 * t ^ 4 / 2187
      let u_approx5 := u_approx + (37435 / 629856 : ℝ) * t ^ 5
      ∃! u₁ : ℝ, 0 < u₁ ∧ u₁ < exampleNegCoeffWalk.structuralConst ∧
        1 - t ^ 3 * exampleNegCoeffWalk.evalPReal u₁ = 0 ∧
        0 < u₁ - u_approx ∧ u₁ - u_approx < (1 / 4 : ℝ) * t ^ 5 ∧
        |1 - t ^ 3 * exampleNegCoeffWalk.evalPReal u_approx5| ≤ (1 : ℝ) * t ^ 5 := by
  intro t ht u_approx u_approx5
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hx0 : 0 < t ^ 3 := pow_pos ht0 3
  have ht3 : t ^ 3 < 1 / 8 := by nlinarith [show t ^ 2 < 1 / 4 by nlinarith]
  have hx_lt : t ^ 3 < exampleNegCoeffWalk.domSingularity := by
    rw [exampleNegCoeffWalk_domSingularity]; linarith
  rcases exampleNegCoeffWalk.existsUnique_domSmallRoot hx0 hx_lt with ⟨u₁, hu₁_spec, hu₁_uniq⟩
  let q_hi : ℝ := exQlo t + (1 / 4 : ℝ) * t ^ 4
  have hu_lo_eq : u_approx = t * exQlo t := by dsimp [u_approx]; unfold exQlo; ring
  have hu_hi_eq : u_approx + (1 / 4 : ℝ) * t ^ 5 = t * q_hi := by
    dsimp [u_approx, q_hi]; unfold exQlo; ring
  obtain ⟨hq_lo_gt, hq_lo_lt, _⟩ := exQlo_bounds ht0 ht1
  have hu_lo_pos : 0 < u_approx := by rw [hu_lo_eq]; positivity
  have hq_hi_lt : q_hi < 3 / 5 := by
    have h1 : t ^ 4 < 1 / 16 := by nlinarith
    dsimp [q_hi]; linarith
  have hu_hi_lt1 : t * q_hi < exampleNegCoeffWalk.structuralConst := by
    rw [exampleNegCoeffWalk_structuralConst]; nlinarith
  have hu_lo_lt1 : u_approx < exampleNegCoeffWalk.structuralConst := by
    have : u_approx < t * q_hi := by
      rw [← hu_hi_eq]; linarith [show 0 < (1 / 4 : ℝ) * t ^ 5 by positivity]
    exact lt_trans this hu_hi_lt1
  have hker_lo := (exampleNegCoeffWalk_lo_neg ht0 ht1).1
  rw [← hu_lo_eq] at hker_lo
  have hker_hi := exampleNegCoeffWalk_hi_pos ht0 ht1
  have hanti := exampleNegCoeffWalk.strictAntiOn_evalPReal
  have hu_lo_lt_u1 : u_approx < u₁ := by
    by_contra hle; push Not at hle
    have hP := hanti.antitoneOn ⟨hu₁_spec.1, le_of_lt hu₁_spec.2.1⟩
      ⟨hu_lo_pos, le_of_lt hu_lo_lt1⟩ hle
    linarith [mul_le_mul_of_nonneg_left hP (le_of_lt hx0), hu₁_spec.2.2]
  have hu1_lt_hi : u₁ < u_approx + (1 / 4 : ℝ) * t ^ 5 := by
    rw [hu_hi_eq]
    by_contra hle; push Not at hle
    have hP := hanti.antitoneOn ⟨by positivity, le_of_lt hu_hi_lt1⟩
      ⟨hu₁_spec.1, le_of_lt hu₁_spec.2.1⟩ hle
    linarith [mul_le_mul_of_nonneg_left hP (le_of_lt hx0), hu₁_spec.2.2]
  refine ⟨u₁, ⟨hu₁_spec.1, hu₁_spec.2.1, hu₁_spec.2.2, by linarith, by linarith,
    exampleNegCoeffWalk_res5_bound ht0 ht1⟩, ?_⟩
  rintro u' ⟨hu'0, hu'1, hu'eq, _⟩
  exact hu₁_uniq u' ⟨hu'0, hu'1, hu'eq⟩

private lemma motzkin_quarter_real_roots :
    let u₁ : ℝ := (3 - Real.sqrt 5) / 2
    let v₁ : ℝ := (3 + Real.sqrt 5) / 2
    0 < u₁ ∧ u₁ < motzkinWalk.structuralConst ∧ motzkinWalk.structuralConst < v₁ ∧
    u₁ * v₁ = 1 ∧ 1 - (1 / 4 : ℝ) * motzkinWalk.evalPReal u₁ = 0 ∧
    1 - (1 / 4 : ℝ) * motzkinWalk.evalPReal v₁ = 0 := by
  intro u₁ v₁
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5_gt2 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr5_lt3 : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hu₁v₁ : u₁ * v₁ = 1 := by dsimp [u₁, v₁]; linear_combination -(1 / 4 : ℝ) * hs5
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
  have hv₁_pos : 0 < v₁ := by dsimp [v₁]; linarith
  have hu₁_root : 1 - (1 / 4 : ℝ) * motzkinWalk.evalPReal u₁ = 0 := by
    rw [motzkinWalk_evalPReal]
    have hinv : u₁⁻¹ = v₁ := by field_simp [ne_of_gt hu₁_pos]; linear_combination hu₁v₁.symm
    rw [hinv]; dsimp [u₁, v₁]; ring
  have hv₁_root : 1 - (1 / 4 : ℝ) * motzkinWalk.evalPReal v₁ = 0 := by
    rw [motzkinWalk_evalPReal]
    have hinv : v₁⁻¹ = u₁ := by field_simp [ne_of_gt hv₁_pos]; linear_combination hu₁v₁.symm
    rw [hinv]; dsimp [u₁, v₁]; ring
  rw [motzkinWalk_structuralConst]
  exact ⟨hu₁_pos, by dsimp [u₁]; linarith, by dsimp [v₁]; linarith, hu₁v₁, hu₁_root, hv₁_root⟩

/-- Joint non-vacuity witness for `theorem_heightm` on `motzkinWalk`
(`z = 1/4`, `m = 0`, `R = 1`). -/
theorem theorem_heightm_nonvacuous :
    ∃ (z : ℂ) (m : ℤ) (R : ℝ) (u : Fin motzkinWalk.c → ℂ) (v : Fin motzkinWalk.d → ℂ)
      (u' : Fin motzkinWalk.c → ℂ),
      z ≠ 0 ∧ m < motzkinWalk.c ∧ 0 < R ∧
      motzkinWalk.kernelPoly z =
        Polynomial.C (-(motzkinWalk.weight motzkinWalk.d : ℂ) * z) *
          (∏ j : Fin motzkinWalk.c, (Polynomial.X - Polynomial.C (u j))) *
          (∏ k : Fin motzkinWalk.d, (Polynomial.X - Polynomial.C (v k))) ∧
      Function.Injective u ∧
      (∀ j, u j ≠ 0) ∧ (∀ j, ‖u j‖ < R) ∧ (∀ k, R < ‖v k‖) ∧
      (∀ j, 1 + z ^ 2 * motzkinWalk.derivP (u j) * u' j = 0) ∧
      (∀ w ∈ Metric.sphere (0 : ℂ) R, ‖z * motzkinWalk.evalP w‖ < 1) ∧
      (2 * Real.pi * Complex.I)⁻¹ *
          ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) / (1 - z * motzkinWalk.evalP w) =
        z * ∑ j : Fin motzkinWalk.c, u' j / (u j) ^ (m + 1 : ℤ) ∧
      motzkinWalk.altitudeGF m z = z * ∑ j : Fin motzkinWalk.c, u' j / (u j) ^ (m + 1 : ℤ) := by
  obtain ⟨hu_pos, hu_lt, hv_gt, huv, _, _⟩ := motzkin_quarter_real_roots
  let z : ℂ := 1 / 4
  let u₁ : ℂ := (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  let v₁ : ℂ := (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
  let u : Fin motzkinWalk.c → ℂ := fun _ => u₁
  let v : Fin motzkinWalk.d → ℂ := fun _ => v₁
  let u' : Fin motzkinWalk.c → ℂ := fun _ => u₁ / (z ^ 2 * (v₁ - u₁))
  have hz_ne : z ≠ 0 := by norm_num [z]
  have hu₁v₁ : u₁ * v₁ = 1 := by dsimp [u₁, v₁]; exact_mod_cast huv
  have hu₁_ne : u₁ ≠ 0 := fun h => by rw [h, zero_mul] at hu₁v₁; exact zero_ne_one hu₁v₁
  have hdiff_ne : v₁ - u₁ ≠ 0 := by
    have : (Real.sqrt 5 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hd : v₁ - u₁ = ((Real.sqrt 5 : ℝ) : ℂ) := by
      dsimp [u₁, v₁]; push_cast; ring
    rw [hd]; exact Complex.ofReal_ne_zero.mpr this
  have hu₁_norm : ‖u₁‖ < 1 := by
    dsimp [u₁]; rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu_pos)]
    simpa [motzkinWalk_structuralConst] using hu_lt
  have hv₁_norm : 1 < ‖v₁‖ := by
    dsimp [v₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simpa [motzkinWalk_structuralConst] using hv_gt
  have hwd : (motzkinWalk.weight motzkinWalk.d : ℂ) = 1 := by
    rw [motzkinWalk_d, motzkinWalk_weight]; norm_num
  have hu_prod : (∏ j : Fin motzkinWalk.c, (Polynomial.X - Polynomial.C (u j))) =
      Polynomial.X - Polynomial.C u₁ := by
    rw [← (finCongr motzkinWalk_c.symm).prod_comp, Fin.prod_univ_one]
  have hv_prod : (∏ k : Fin motzkinWalk.d, (Polynomial.X - Polynomial.C (v k))) =
      Polynomial.X - Polynomial.C v₁ := by
    rw [← (finCongr motzkinWalk_d.symm).prod_comp, Fin.prod_univ_one]
  have hfac : motzkinWalk.kernelPoly z =
      Polynomial.C (-(motzkinWalk.weight motzkinWalk.d : ℂ) * z) *
        (∏ j : Fin motzkinWalk.c, (Polynomial.X - Polynomial.C (u j))) *
        (∏ k : Fin motzkinWalk.d, (Polynomial.X - Polynomial.C (v k))) := by
    rw [hu_prod, hv_prod, motzkinWalk.kernelPoly_def, motzkinWalk_c, motzkinWalk_shiftedPoly, hwd]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow,
      pow_one]
    have hsum_uv : Polynomial.C u₁ + Polynomial.C v₁ = Polynomial.C (3 : ℂ) := by
      rw [← map_add, show u₁ + v₁ = 3 by dsimp [u₁, v₁]; push_cast; ring]
    have hmul_uv : Polynomial.C u₁ * Polynomial.C v₁ = 1 := by
      rw [← map_mul, hu₁v₁, map_one]
    have h4 : Polynomial.C (-(1 : ℂ) * z) = -Polynomial.C z := by rw [neg_one_mul, map_neg]
    have hz_eq : Polynomial.C z * Polynomial.C (3 : ℂ) + Polynomial.C z = 1 := by
      rw [← map_mul, ← map_add, show z * 3 + z = 1 by norm_num [z], map_one]
    rw [h4]
    linear_combination -Polynomial.C z * Polynomial.X * hsum_uv +
      Polynomial.C z * hmul_uv - Polynomial.X * hz_eq
  have hu_inj : Function.Injective u := fun a b _ => by
    have : Subsingleton (Fin motzkinWalk.c) := by rw [motzkinWalk_c]; infer_instance
    exact Subsingleton.elim a b
  have hu'eq : ∀ j : Fin motzkinWalk.c, 1 + z ^ 2 * motzkinWalk.derivP (u j) * u' j = 0 :=
    fun _ => by
    change 1 + z ^ 2 * motzkinWalk.derivP u₁ * (u₁ / (z ^ 2 * (v₁ - u₁))) = 0
    rw [motzkinWalk_derivP, show u₁ ^ (-2 : ℤ) = (u₁ ^ 2)⁻¹ by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]]
    field_simp [hz_ne, hu₁_ne, hdiff_ne]
    linear_combination hu₁v₁
  have hbound : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖z * motzkinWalk.evalP w‖ < 1 := by
    intro w hw
    have hwn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hzn : ‖z‖ = 1 / 4 := by norm_num [z]
    have hP : ‖motzkinWalk.evalP w‖ ≤ 3 := by
      rw [motzkinWalk_evalP]
      have h1 := norm_add_le (w⁻¹ + 1) w
      have h2 := norm_add_le w⁻¹ (1 : ℂ)
      simp only [norm_inv, norm_one, hwn] at h1 h2
      linarith
    rw [norm_mul, hzn]
    linarith
  have hm : (0 : ℤ) < motzkinWalk.c := by rw [motzkinWalk_c]; omega
  have hthm := theorem_heightm motzkinWalk hz_ne 0 hm zero_lt_one u v u' hfac hu_inj
    (fun _ => hu₁_ne) (fun _ => hu₁_norm) (fun _ => hv₁_norm) hu'eq
  exact ⟨z, 0, 1, u, v, u', hz_ne, hm, zero_lt_one, hfac, hu_inj,
    (fun _ => hu₁_ne), (fun _ => hu₁_norm), (fun _ => hv₁_norm), hu'eq, hbound,
    hthm.1, hthm.2 hbound⟩

/-- Joint non-vacuity witness for `lemma_domin_aperiodic` on `motzkinWalk` (`x = 1/4`). -/
theorem lemma_domin_aperiodic_nonvacuous :
    ∃ (x u₁ v₁ : ℝ) (w : ℂ),
      motzkinWalk.IsAperiodic ∧ 0 < x ∧ x < motzkinWalk.domSingularity ∧
      (0 < u₁ ∧ u₁ < motzkinWalk.structuralConst ∧ 1 - x * motzkinWalk.evalPReal u₁ = 0) ∧
      (motzkinWalk.structuralConst < v₁ ∧ 1 - x * motzkinWalk.evalPReal v₁ = 0) ∧
      w ≠ 0 ∧ 1 - (x : ℂ) * motzkinWalk.evalP w = 0 := by
  obtain ⟨hu_pos, hu_lt, hv_gt, _, hu_root, hv_root⟩ := motzkin_quarter_real_roots
  let u₁ : ℝ := (3 - Real.sqrt 5) / 2
  let v₁ : ℝ := (3 + Real.sqrt 5) / 2
  refine ⟨1 / 4, u₁, v₁, (u₁ : ℂ), motzkinWalk_standing_hypotheses.2.1, by norm_num,
    by rw [motzkinWalk_domSingularity]; norm_num, ⟨hu_pos, hu_lt, hu_root⟩, ⟨hv_gt, hv_root⟩,
    Complex.ofReal_ne_zero.mpr (ne_of_gt hu_pos), ?_⟩
  rw [motzkinWalk.evalP_ofReal]; exact_mod_cast hu_root

/-- Joint non-vacuity witness for `lemma_pdomin` on `dyckWalk` (`x = 1/4`, `τ = 1`). -/
theorem lemma_pdomin_nonvacuous :
    ∃ (τ x u₁ v₁ : ℝ),
      dyckWalk.IsReduced ∧ 0 < τ ∧ dyckWalk.derivPReal τ = 0 ∧ 0 < x ∧
      0 < u₁ ∧ u₁ < τ ∧ τ < v₁ ∧
      1 - x * dyckWalk.evalPReal u₁ = 0 ∧ 1 - x * dyckWalk.evalPReal v₁ = 0 := by
  let u₁ : ℝ := 2 - Real.sqrt 3
  let v₁ : ℝ := 2 + Real.sqrt 3
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr3_lt2 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hu₁v₁ : u₁ * v₁ = 1 := by dsimp [u₁, v₁]; linear_combination -hs3
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
  have hv₁_pos : 0 < v₁ := by dsimp [v₁]; linarith
  have hu₁_root : 1 - (1 / 4 : ℝ) * dyckWalk.evalPReal u₁ = 0 := by
    rw [dyckWalk_evalPReal]
    have hinv : u₁⁻¹ = v₁ := by field_simp [ne_of_gt hu₁_pos]; linear_combination hu₁v₁.symm
    rw [hinv]; dsimp [u₁, v₁]; ring
  have hv₁_root : 1 - (1 / 4 : ℝ) * dyckWalk.evalPReal v₁ = 0 := by
    rw [dyckWalk_evalPReal]
    have hinv : v₁⁻¹ = u₁ := by field_simp [ne_of_gt hv₁_pos]; linear_combination hu₁v₁.symm
    rw [hinv]; dsimp [u₁, v₁]; ring
  refine ⟨1, 1 / 4, u₁, v₁, dyckWalk_standing_hypotheses.2.2, zero_lt_one,
    by rw [dyckWalk_derivPReal]; norm_num, by norm_num, hu₁_pos, by dsimp [u₁]; linarith,
    by dsimp [v₁]; linarith, hu₁_root, hv₁_root⟩

end

end Papers.arxiv_2506_02982
