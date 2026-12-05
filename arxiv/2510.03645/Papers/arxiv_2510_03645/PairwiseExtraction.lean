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
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Papers.arxiv_2510_03645.Defs

import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Independent Extraction, Joffe's Generator, and Oracle-Circuit Forest Reduction

This module formalizes Section 5.1 (`HittingProof.tex:496-579`), Fact `fact:many distinct`
(`intro.tex:221-224`), and Fact `fact:connect-oracle-tree` (`Preliminaries.tex:85-89`) of
Blanc–Koch–Lange–Strassle–Tan (`arXiv:2510.03645`).

## Main results

* `Papers.arxiv_2510_03645.pairwise_indep_hits_expected_ge`,
  `Papers.arxiv_2510_03645.pairwise_indep_hits_exists`: Claim `claim:pairwise-hits-often`
  (`HittingProof.tex:506-554`), showing that `m` pairwise independent draws from a distribution
  `(1 - ε)`-close in TV distance to `Unif(H)` (`|H| ≥ m`) contain at least `m * ε / 2` distinct
  elements of `H` in expectation and with nonzero probability.
* `Papers.arxiv_2510_03645.iid_hits_expected_ge`: Fact `fact:many distinct` (`intro.tex:221-224`),
  the independent-draws corollary.
* `Papers.arxiv_2510_03645.exists_dWiseIndep_circuit`: Fact `fact:explicit prgs for rvs`
  (`HittingProof.tex:556-559`; Joffe 1974), proved unconditionally under standard Lean axioms via
  degree-`< d` polynomial evaluation over `Cslib.BinaryField` and Lagrange interpolation.
* `Papers.arxiv_2510_03645.oracleCircuitToTree`,
  `Papers.arxiv_2510_03645.eval_oracleCircuitToTree`,
  `Papers.arxiv_2510_03645.depth_oracleCircuitToTree_le`: Fact `fact:connect-oracle-tree`
  (`Preliminaries.tex:85-89`), compiling any size-`s` Boolean oracle circuit on a fixed input into
  an equivalent depth-`≤ s` `Cslib.DecisionTree`.
* `Papers.arxiv_2510_03645.exists_forestCollection_of_oracleCircuit`: Claim `claim:national park`
  (`HittingProof.tex:564-579`), extracting a collection of at most `2 ^ (2 * λ)` forests of `m`
  depth-`s` trees from any size-`s` Boolean oracle circuit `G : {0,1}^λ → {0,1}^N`.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### Claim `claim:pairwise-hits-often` and Fact `fact:many distinct` -/

section PairwiseHitting

/-- A family of `m` random variables `Y : Fin m → Ω → X` on `(Ω, μ)` is a *pairwise independent
sample* with marginal `D` if every coordinate has law `D` and every distinct pair `(Y i, Y j)` has
the product law `D × D`. -/
def IsPairwiseIndepSample {Ω X : Type*} {m : ℕ}
    (μ : PMF Ω) (Y : Fin m → Ω → X) (D : PMF X) : Prop :=
  (∀ i : Fin m, μ.map (Y i) = D) ∧
    ∀ i j : Fin m, i ≠ j → ∀ x₁ x₂ : X,
      (μ.map fun ω => (Y i ω, Y j ω)) (x₁, x₂) = D x₁ * D x₂

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun a _ => p.apply_ne_top a]

private theorem pmf_map_apply_toReal {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (μ : PMF Ω) (f : Ω → X) (x : X) :
    ((μ.map f) x).toReal = ∑ ω : Ω, if x = f ω then (μ ω).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  · intro ω _
    split_ifs
    · exact μ.apply_ne_top ω
    · simp

private theorem tvDist_uniformFinset_eq {X : Type*} [Fintype X]
    (H : Finset X) (hH : H.Nonempty) (D : PMF X) :
    tvDist (uniformFinsetPMF H hH) D =
      1 - ∑ x ∈ H, min ((H.card : ℝ)⁻¹) (D x).toReal := by
  classical
  have h1 : ENNReal.ofReal (tvDist (uniformFinsetPMF H hH) D) =
      ∑' x : X, (uniformFinsetPMF H hH x - D x) :=
    Cslib.Probability.PMF.ofReal_dist (uniformFinsetPMF H hH) D
  have h2 : tvDist (uniformFinsetPMF H hH) D =
      ∑ x : X, max 0 (((uniformFinsetPMF H hH x).toReal) - (D x).toReal) := by
    have hnn : 0 ≤ tvDist (uniformFinsetPMF H hH) D := dist_nonneg
    rw [← ENNReal.toReal_ofReal hnn, h1, tsum_fintype,
      ENNReal.toReal_sum fun x _ =>
        ne_top_of_le_ne_top ((uniformFinsetPMF H hH).apply_ne_top x) tsub_le_self]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases le_total (uniformFinsetPMF H hH x) (D x) with hle | hle
    · rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero]
      have hreal : (uniformFinsetPMF H hH x).toReal ≤ (D x).toReal :=
        ENNReal.toReal_mono (D.apply_ne_top x) hle
      rw [max_eq_left (sub_nonpos.mpr hreal)]
    · rw [ENNReal.toReal_sub_of_le hle ((uniformFinsetPMF H hH).apply_ne_top x)]
      have hreal : (D x).toReal ≤ (uniformFinsetPMF H hH x).toReal :=
        ENNReal.toReal_mono ((uniformFinsetPMF H hH).apply_ne_top x) hle
      rw [max_eq_right (sub_nonneg.mpr hreal)]
  rw [h2]
  have hsum_H : ∑ x : X, max 0 ((uniformFinsetPMF H hH x).toReal - (D x).toReal) =
      ∑ x ∈ H, ((H.card : ℝ)⁻¹ - min ((H.card : ℝ)⁻¹) (D x).toReal) := by
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hunif : (uniformFinsetPMF H hH x).toReal = (H.card : ℝ)⁻¹ := by
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx]
      rw [hunif]
      rcases le_total ((H.card : ℝ)⁻¹) (D x).toReal with hle | hle
      · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle, sub_self]
      · rw [max_eq_right (sub_nonneg.mpr hle), min_eq_right hle]
    · intro x _ hx
      have hunif : (uniformFinsetPMF H hH x).toReal = 0 := by
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx]
      rw [hunif, zero_sub, max_eq_left (neg_nonpos.mpr ENNReal.toReal_nonneg)]
  rw [hsum_H, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hHpos : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hH).ne'
  rw [mul_inv_cancel₀ hHpos]

/-- **Claim `claim:pairwise-hits-often`, expectation form** (`HittingProof.tex:506-554`):
for `m` pairwise independent draws `Y : Fin m → Ω → X` with marginal `D` satisfying
`tvDist D (Unif H) ≤ 1 - ε` and `m ≤ H.card`, the expected number of distinct elements of `H`
appearing among `Y 0, ..., Y (m - 1)` is at least `m * ε / 2`. -/
theorem pairwise_indep_hits_expected_ge
    {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] {m : ℕ}
    {μ : PMF Ω} {Y : Fin m → Ω → X} {D : PMF X}
    (hpi : IsPairwiseIndepSample μ Y D)
    (H : Finset X) (hH : H.Nonempty) (hm : m ≤ H.card)
    {ε : ℝ} (hclose : tvDist D (uniformFinsetPMF H hH) ≤ 1 - ε) :
    (m : ℝ) * ε / 2 ≤
      ∑ ω : Ω, (μ ω).toReal * (((Finset.univ.image fun i : Fin m => Y i ω) ∩ H).card : ℝ) := by
  -- Step 1: Lower bound `Pr[x ∈ {Y 0, ..., Y (m-1)}]` for every fixed `x : X`.
  have hhit_x : ∀ x : X,
      min (1 : ℝ) ((m : ℝ) * (D x).toReal) / 2 ≤
        ∑ ω : Ω, if x ∈ Finset.univ.image (fun i : Fin m => Y i ω) then (μ ω).toReal else 0 := by
    intro x
    set p : ℝ := (D x).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    by_cases hp : p = 0
    · rw [hp, mul_zero, min_eq_right zero_le_one, zero_div]
      exact Finset.sum_nonneg fun ω _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.cast_zero, zero_mul, min_eq_right zero_le_one, zero_div]
      exact Finset.sum_nonneg fun ω _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    -- Let `Z ω = #{i : Fin m | Y i ω = x}`.
    let Z : Ω → ℝ := fun ω => ((Finset.univ.filter fun i : Fin m => Y i ω = x).card : ℝ)
    have hZ_sum : ∀ ω, Z ω = ∑ i : Fin m, if Y i ω = x then (1 : ℝ) else 0 := fun ω => by
      simp [Z]
    have hEZ : ∑ ω : Ω, (μ ω).toReal * Z ω = (m : ℝ) * p := by
      simp_rw [hZ_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin m,
          ∑ ω : Ω, (μ ω).toReal * (if Y i ω = x then (1 : ℝ) else 0) = p := by
        intro i
        have hi := congrArg (fun q : PMF X => (q x).toReal) (hpi.1 i)
        rw [pmf_map_apply_toReal] at hi
        rw [show p = (D x).toReal from rfl, ← hi]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : Y i ω = x
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hEZ2 : ∑ ω : Ω, (μ ω).toReal * (Z ω) ^ 2 ≤
        ((m : ℝ) * p) ^ 2 + (m : ℝ) * p := by
      have hsq : ∀ ω, (Z ω) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            if Y i ω = x ∧ Y j ω = x then (1 : ℝ) else 0 := fun ω => by
        rw [sq, hZ_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : Y i ω = x <;> by_cases hj : Y j ω = x <;> simp [hi, hj]
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∀ i : Fin m,
          ∑ ω : Ω, ∑ j : Fin m,
            (μ ω).toReal * (if Y i ω = x ∧ Y j ω = x then (1 : ℝ) else 0) =
          ∑ j : Fin m, ∑ ω : Ω,
            (μ ω).toReal * (if Y i ω = x ∧ Y j ω = x then (1 : ℝ) else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      have hpair : ∀ i j : Fin m,
          ∑ ω : Ω, (μ ω).toReal * (if Y i ω = x ∧ Y j ω = x then (1 : ℝ) else 0) =
            if i = j then p else p ^ 2 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, and_self]
          have hi := congrArg (fun q : PMF X => (q x).toReal) (hpi.1 i)
          rw [pmf_map_apply_toReal] at hi
          rw [show p = (D x).toReal from rfl, ← hi]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : Y i ω = x
          · simp [h]
          · simp [h, Ne.symm h]
        · simp only [hij, ↓reduceIte]
          have h2 := congrArg ENNReal.toReal (hpi.2 i j hij x x)
          rw [pmf_map_apply_toReal, ENNReal.toReal_mul, ← sq] at h2
          rw [show p = (D x).toReal from rfl, ← h2]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : Y i ω = x ∧ Y j ω = x
          · simp [h]
          · have h' : ¬((x, x) = (Y i ω, Y j ω)) := fun heq => by
              rw [Prod.mk.injEq] at heq
              exact h ⟨heq.1.symm, heq.2.symm⟩
            simp [h, h']
      simp_rw [hpair]
      have hval : ∑ i : Fin m, ∑ j : Fin m, (if i = j then p else p ^ 2) =
          (m : ℝ) * p + ((m : ℝ) * (m : ℝ) - (m : ℝ)) * p ^ 2 := by
        have hinner : ∀ i : Fin m,
            ∑ j : Fin m, (if i = j then p else p ^ 2) =
              p + ((m : ℝ) - 1) * p ^ 2 := by
          intro i
          have h1 : ∑ j : Fin m, (if i = j then p else p ^ 2) =
              ∑ j : Fin m, (p ^ 2 + if i = j then p - p ^ 2 else 0) :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      rw [hval]
      nlinarith [sq_nonneg p]
    -- Second moment method via Cauchy-Schwarz on `S = {ω | x ∈ image Y ω}`.
    let S : Finset Ω := Finset.univ.filter fun ω =>
      x ∈ Finset.univ.image fun i : Fin m => Y i ω
    have hZ_zero : ∀ ω ∉ S, Z ω = 0 := by
      intro ω hω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        not_exists] at hω
      simp only [Z, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact hω i
    have hEZ_S : ∑ ω ∈ S, (μ ω).toReal * Z ω = (m : ℝ) * p := by
      rw [← hEZ]
      exact Finset.sum_subset (Finset.subset_univ S) fun ω _ hω => by simp [hZ_zero ω hω]
    have hCS : (∑ ω ∈ S, (μ ω).toReal * Z ω) ^ 2 ≤
        (∑ ω ∈ S, (μ ω).toReal) * (∑ ω ∈ S, (μ ω).toReal * (Z ω) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun ω => Real.sqrt (μ ω).toReal)
        (fun ω => Real.sqrt (μ ω).toReal * Z ω)
      have hL : (∑ ω ∈ S, Real.sqrt (μ ω).toReal * (Real.sqrt (μ ω).toReal * Z ω)) =
          ∑ ω ∈ S, (μ ω).toReal * Z ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hR1 : ∑ ω ∈ S, (Real.sqrt (μ ω).toReal) ^ 2 = ∑ ω ∈ S, (μ ω).toReal :=
        Finset.sum_congr rfl fun ω _ => Real.sq_sqrt ENNReal.toReal_nonneg
      have hR2 : ∑ ω ∈ S, (Real.sqrt (μ ω).toReal * Z ω) ^ 2 =
          ∑ ω ∈ S, (μ ω).toReal * (Z ω) ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rwa [hL, hR1, hR2] at h
    have hEZ2_S : ∑ ω ∈ S, (μ ω).toReal * (Z ω) ^ 2 ≤ ((m : ℝ) * p) ^ 2 + (m : ℝ) * p :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun ω _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).trans hEZ2
    have hS_eq : ∑ ω ∈ S, (μ ω).toReal =
        ∑ ω : Ω, if x ∈ Finset.univ.image (fun i : Fin m => Y i ω) then (μ ω).toReal else 0 := by
      rw [← Finset.sum_filter]
    rw [← hS_eq]
    have hS_nn : 0 ≤ ∑ ω ∈ S, (μ ω).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hcomb : ((m : ℝ) * p) ^ 2 ≤
        (∑ ω ∈ S, (μ ω).toReal) * (((m : ℝ) * p) ^ 2 + (m : ℝ) * p) := by
      calc ((m : ℝ) * p) ^ 2 = (∑ ω ∈ S, (μ ω).toReal * Z ω) ^ 2 := by rw [hEZ_S]
        _ ≤ (∑ ω ∈ S, (μ ω).toReal) * (∑ ω ∈ S, (μ ω).toReal * (Z ω) ^ 2) := hCS
        _ ≤ (∑ ω ∈ S, (μ ω).toReal) * (((m : ℝ) * p) ^ 2 + (m : ℝ) * p) :=
            mul_le_mul_of_nonneg_left hEZ2_S hS_nn
    have hmp_pos : 0 < (m : ℝ) * p := mul_pos hm_pos hp_pos
    have hratio : (m : ℝ) * p / ((m : ℝ) * p + 1) ≤ ∑ ω ∈ S, (μ ω).toReal := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hmin : min (1 : ℝ) ((m : ℝ) * p) / 2 ≤ (m : ℝ) * p / ((m : ℝ) * p + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      rcases le_total 1 ((m : ℝ) * p) with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    exact hmin.trans hratio
  -- Step 2: Sum over `x ∈ H` and use TV distance bound.
  have hsum_card :
      ∑ ω : Ω, (μ ω).toReal * (((Finset.univ.image fun i : Fin m => Y i ω) ∩ H).card : ℝ) =
        ∑ x ∈ H, ∑ ω : Ω,
          if x ∈ Finset.univ.image (fun i : Fin m => Y i ω) then (μ ω).toReal else 0 := by
    have hpt : ∀ ω : Ω,
        (μ ω).toReal * (((Finset.univ.image fun i : Fin m => Y i ω) ∩ H).card : ℝ) =
          ∑ x ∈ H, if x ∈ Finset.univ.image (fun i : Fin m => Y i ω) then (μ ω).toReal else 0 := by
      intro ω
      have hcard : (((Finset.univ.image fun i : Fin m => Y i ω) ∩ H).card : ℝ) =
          ∑ x ∈ H, if x ∈ Finset.univ.image (fun i : Fin m => Y i ω) then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext x
        simp [Finset.mem_inter, and_comm]
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hsum_card]
  have hclose' : tvDist (uniformFinsetPMF H hH) D ≤ 1 - ε := by
    simpa [dist_comm] using hclose
  rw [tvDist_uniformFinset_eq H hH D] at hclose'
  have hmass : ε ≤ ∑ x ∈ H, min ((H.card : ℝ)⁻¹) (D x).toReal := by linarith
  have hmH : (m : ℝ) * (H.card : ℝ)⁻¹ ≤ 1 := by
    have hHpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
    rw [mul_inv_le_iff₀ hHpos, one_mul]
    exact Nat.cast_le.mpr hm
  calc (m : ℝ) * ε / 2
      ≤ (m : ℝ) * (∑ x ∈ H, min ((H.card : ℝ)⁻¹) (D x).toReal) / 2 := by
        gcongr
    _ = ∑ x ∈ H, ((m : ℝ) * min ((H.card : ℝ)⁻¹) (D x).toReal) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
    _ = ∑ x ∈ H, min ((m : ℝ) * (H.card : ℝ)⁻¹) ((m : ℝ) * (D x).toReal) / 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg m)]
    _ ≤ ∑ x ∈ H, min (1 : ℝ) ((m : ℝ) * (D x).toReal) / 2 :=
        Finset.sum_le_sum fun x _ =>
          div_le_div_of_nonneg_right (min_le_min_right _ hmH) (by norm_num)
    _ ≤ ∑ x ∈ H, ∑ ω : Ω,
          if x ∈ Finset.univ.image (fun i : Fin m => Y i ω) then (μ ω).toReal else 0 :=
        Finset.sum_le_sum fun x _ => hhit_x x

/-- **Claim `claim:pairwise-hits-often`, existence form** (`HittingProof.tex:506-554`):
with nonzero probability, `m` pairwise independent draws from a distribution `(1 - ε)`-close to
`Unif(H)` (`|H| ≥ m`) contain at least `m * ε / 2` distinct elements of `H`. -/
theorem pairwise_indep_hits_exists
    {Ω X : Type*} [Finite Ω] [Fintype X] [DecidableEq X] {m : ℕ}
    {μ : PMF Ω} {Y : Fin m → Ω → X} {D : PMF X}
    (hpi : IsPairwiseIndepSample μ Y D)
    (H : Finset X) (hH : H.Nonempty) (hm : m ≤ H.card)
    {ε : ℝ} (hclose : tvDist D (uniformFinsetPMF H hH) ≤ 1 - ε) :
    ∃ ω ∈ μ.support,
      (m : ℝ) * ε / 2 ≤ (((Finset.univ.image fun i : Fin m => Y i ω) ∩ H).card : ℝ) := by
  have : Fintype Ω := Fintype.ofFinite Ω
  by_contra hcontra
  push Not at hcontra
  have hlt : ∑ ω : Ω, (μ ω).toReal *
      (((Finset.univ.image fun i : Fin m => Y i ω) ∩ H).card : ℝ) <
      ∑ ω : Ω, (μ ω).toReal * ((m : ℝ) * ε / 2) := by
    have hex : ∃ ω : Ω, (μ ω).toReal ≠ 0 := by
      obtain ⟨ω, hω⟩ := μ.support_nonempty
      exact ⟨ω, ENNReal.toReal_ne_zero.mpr ⟨(μ.mem_support_iff ω).mp hω, μ.apply_ne_top ω⟩⟩
    obtain ⟨ω₀, hω₀⟩ := hex
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
    · by_cases hsupp : ω ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hcontra ω hsupp).le ENNReal.toReal_nonneg
      · have hzero : μ ω = 0 := by
          simpa [PMF.mem_support_iff] using hsupp
        simp [hzero]
    · have hsupp₀ : ω₀ ∈ μ.support := by
        rw [PMF.mem_support_iff]
        intro h0
        exact hω₀ (by simp [h0])
      exact mul_lt_mul_of_pos_left (hcontra ω₀ hsupp₀)
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hω₀))
  rw [← Finset.sum_mul, pmf_sum_toReal, one_mul] at hlt
  linarith [pairwise_indep_hits_expected_ge hpi H hH hm hclose]

/-- **Fact `fact:many distinct`** (`intro.tex:221-224`): `m` independent draws from a distribution
`(1 - ε)`-close to `Unif(H)` (`|H| ≥ m`) contain at least `m * ε / 2` distinct elements of `H` in
expectation. -/
theorem iid_hits_expected_ge
    {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (D : PMF X) (H : Finset X) (hH : H.Nonempty) (hm : m ≤ H.card)
    {ε : ℝ} (hclose : tvDist D (uniformFinsetPMF H hH) ≤ 1 - ε) :
    (m : ℝ) * ε / 2 ≤
      ∑ v : Fin m → X, (Cslib.Probability.PMF.iid D m v).toReal *
        (((Finset.univ.image v) ∩ H).card : ℝ) := by
  have hpi : IsPairwiseIndepSample (Cslib.Probability.PMF.iid D m)
      (fun (i : Fin m) (v : Fin m → X) => v i) D := by
    refine ⟨fun i => ?_, fun i j hij x₁ x₂ => ?_⟩
    · rw [← Cslib.Probability.PMF.piFin_const]
      exact Cslib.Probability.PMF.piFin_map_eval (fun _ => D) i
    · rw [PMF.map_apply, tsum_fintype]
      have hfactor : ∑ v : Fin m → X,
          (if (x₁, x₂) = (v i, v j) then Cslib.Probability.PMF.iid D m v else 0) =
          D x₁ * D x₂ := by
        -- Sum over all coordinates except `i` and `j`.
        let S : Finset (Fin m) := {i, j}
        have hprod_rest : ∀ (f : Fin m → X),
            Cslib.Probability.PMF.iid D m f =
              D (f i) * D (f j) * ∏ k ∈ Finset.univ \ S, D (f k) := by
          intro f
          rw [← Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.piFin_apply]
          rw [← Finset.prod_sdiff (Finset.subset_univ S),
            Finset.prod_pair hij, mul_comm]
        have hsum_eq : ∑ v : Fin m → X,
            (if (x₁, x₂) = (v i, v j) then Cslib.Probability.PMF.iid D m v else 0) =
            (D x₁ * D x₂) *
              ∑ w : (k : {k : Fin m // k ∈ Finset.univ \ S}) → X,
                ∏ k : {k : Fin m // k ∈ Finset.univ \ S}, D (w k) := by
          rw [Finset.mul_sum]
          let e : ((k : {k : Fin m // k ∈ Finset.univ \ S}) → X) ↪ (Fin m → X) :=
            ⟨fun w k =>
                if hk : k ∈ Finset.univ \ S then w ⟨k, hk⟩
                else if k = i then x₁ else x₂,
             fun w₁ w₂ h => by
                funext ⟨k, hk⟩
                have hk' := congrFun h k
                simpa [hk] using hk'⟩
          rw [← Finset.sum_subset (s₁ := Finset.univ.map e) (Finset.subset_univ _)]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun w _ => ?_
            have he_i : e w i = x₁ := by simp [e, S]
            have he_j : e w j = x₂ := by simp [e, S, hij.symm]
            simp only [he_i, he_j, ↓reduceIte, hprod_rest]
            congr 1
            rw [← Finset.prod_coe_sort (Finset.univ \ S)]
            refine Finset.prod_congr rfl fun k _ => ?_
            have hk : (k : Fin m) ∉ S := (Finset.mem_sdiff.mp k.2).2
            simp [e, hk]
          · intro v _ hv
            simp only [ite_eq_right_iff, Prod.mk.injEq]
            rintro ⟨h1, h2⟩
            exfalso
            apply hv
            rw [Finset.mem_map]
            refine ⟨fun k => v k.1, Finset.mem_univ _, ?_⟩
            funext k
            by_cases hk : k ∈ Finset.univ \ S
            · have hkS : k ∉ S := (Finset.mem_sdiff.mp hk).2
              simp [e, hkS]
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, S,
                Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · simp [e, S, h1]
              · simp [e, S, hij.symm, h2]
        rw [hsum_eq]
        have htot : ∑ w : (k : {k : Fin m // k ∈ Finset.univ \ S}) → X,
            ∏ k : {k : Fin m // k ∈ Finset.univ \ S}, D (w k) = 1 := by
          rw [← Fintype.prod_sum]
          refine Finset.prod_eq_one fun _ _ => ?_
          simpa [tsum_fintype] using D.tsum_coe
        rw [htot, mul_one]
      convert hfactor using 1
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  simpa using pairwise_indep_hits_expected_ge hpi H hH hm hclose

end PairwiseHitting

/-! ### Fact `fact:explicit prgs for rvs` (Joffe 1974) -/

section JoffePRG

/-- Degree-`< d` polynomial evaluation hash over a finite field `F` of size `2 ^ n`, providing
Joffe's `d`-wise independent generator (`HittingProof.tex:556-559`). -/
private noncomputable def joffePolyMap {n : ℕ} (hn : n ≠ 0) (d m : ℕ) (hm : m ≤ 2 ^ n) :
    (Fin d → Cslib.BinaryField n) →+ (Fin m → Cslib.BinaryField n) where
  toFun c i :=
    ∑ j : Fin d, c j *
      ((Cslib.BinaryField.equivFin hn).symm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) ^ j.val
  map_zero' := by
    ext i
    simp
  map_add' c₁ c₂ := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]

private theorem joffePolyMap_surjective {n : ℕ} (hn : n ≠ 0) (d m : ℕ) (hm : m ≤ 2 ^ n)
    (T : Finset (Fin m)) (hT : T.card ≤ d) :
    Function.Surjective fun c : Fin d → Cslib.BinaryField n =>
      T.restrict (joffePolyMap hn d m hm c) := by
  classical
  intro y
  let pts : Fin m → Cslib.BinaryField n := fun i =>
    (Cslib.BinaryField.equivFin hn).symm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  have hpts_inj : Function.Injective pts := by
    intro i₁ i₂ h
    have hfin := (Cslib.BinaryField.equivFin hn).symm.injective h
    exact Fin.ext (Fin.mk.inj hfin)
  let r : Fin m → Cslib.BinaryField n := fun i => if hi : i ∈ T then y ⟨i, hi⟩ else 0
  let p : Polynomial (Cslib.BinaryField n) := Lagrange.interpolate T pts r
  have hp_deg : p.degree < (d : WithBot ℕ) := by
    by_cases hT0 : T = ∅
    · subst hT0
      have hp0 : p = 0 := by simp [p]
      rw [hp0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe d
    · have hlt : p.degree < (T.card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt r (hpts_inj.injOn)
      exact hlt.trans_le (WithBot.coe_le_coe.mpr hT)
  refine ⟨fun j : Fin d => p.coeff j.val, ?_⟩
  ext ⟨i, hi⟩
  change ∑ j : Fin d, p.coeff j.val * pts i ^ j.val = y ⟨i, hi⟩
  have heval : ∑ j : Fin d, p.coeff j.val * pts i ^ j.val = p.eval (pts i) := by
    rw [Polynomial.eval_eq_sum_range' (n := d)]
    · exact Fin.sum_univ_eq_sum_range (fun j => p.coeff j * pts i ^ j) d
    · by_cases hp0 : p = 0
      · rw [hp0, Polynomial.natDegree_zero]
        have : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp_deg
  rw [heval, Lagrange.eval_interpolate_at_node r (hpts_inj.injOn) hi]
  simp [r, hi]

/-- Explicit `d`-wise independent hash family `BitString (d * n) → Fin m → BitString n` for all
`d`, `n`, and `m ≤ 2 ^ n` (`HittingProof.tex:556-559`, Fact `fact:explicit prgs for rvs`). -/
theorem exists_dWiseIndep_hash (d n m : ℕ) (hm : m ≤ 2 ^ n) :
    ∃ h : BitString (d * n) → Fin m → BitString n,
      IsKWiseIndependentHash d h := by
  by_cases hn : n = 0
  · subst hn
    have hcard1 : Fintype.card (BitString 0) = 1 := by
      simp [BitString]
    refine ⟨fun _ _ => Fin.elim0, ⟨fun {T} _ y => ?_⟩⟩
    have hall : ({i : BitString (d * 0) | T.restrict (fun _ : Fin m => Fin.elim0) = y} :
        Finset (BitString (d * 0))) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      ext ⟨k, _⟩ j
      exact j.elim0
    rw [hall, Finset.dens_univ, hcard1]
    simp
  · let F := Cslib.BinaryField n
    have hkw_F : IsKWiseIndependentHash d (fun c => joffePolyMap hn d m hm c) :=
      isKWiseIndependentHash_of_surjective (joffePolyMap hn d m hm)
        (fun T hT => joffePolyMap_surjective hn d m hm T hT)
    let eBits : F ≃ BitString n := (Cslib.BinaryField.equivBits hn).toEquiv
    let eSeed : BitString (d * n) ≃ (Fin d → F) :=
      (BitString.blocksEquiv (m := d) (k := n) (α := Bool)).trans
        (Equiv.piCongrRight fun _ => eBits.symm)
    refine ⟨fun seed i => eBits (joffePolyMap hn d m hm (eSeed seed) i), ?_⟩
    exact (hkw_F.map_equiv eBits).comp_seedEquiv eSeed

/-- **Fact `fact:explicit prgs for rvs`** (`HittingProof.tex:556-559`, Joffe 1974):
for all `d`, `n`, and `m ≤ 2 ^ n`, there exists a Boolean circuit
`P : Circuit signature (d * n) (m * n)` whose output on a uniform `d * n`-bit seed is a tuple of
`m` marginally uniform `d`-wise independent random variables over `{0,1}^n`. -/
theorem exists_dWiseIndep_circuit (d n m : ℕ) (hm : m ≤ 2 ^ n) :
    ∃ P : Circuit signature (d * n) (m * n),
      IsKWiseIndependentHash d
        (fun seed : BitString (d * n) =>
          BitString.blocksEquiv (m := m) (k := n) (α := Bool) (P.eval interpretation seed)) := by
  obtain ⟨h, hh⟩ := exists_dWiseIndep_hash d n m hm
  let target : BitString (d * n) → BitString (m * n) := fun seed =>
    (BitString.blocksEquiv (m := m) (k := n) (α := Bool)).symm (h seed)
  obtain ⟨P, hP, _⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := target)
  refine ⟨P, ?_⟩
  have heq : (fun seed : BitString (d * n) =>
      BitString.blocksEquiv (m := m) (k := n) (α := Bool) (P.eval interpretation seed)) = h := by
    funext seed
    rw [hP seed]
    exact (BitString.blocksEquiv (m := m) (k := n) (α := Bool)).apply_symm_apply (h seed)
  rwa [heq]

/-- A pairwise independent hash family `h : ι → Fin m → BitString l` composed with any deterministic
function `g : BitString l → X` produces a pairwise independent sample with marginal
`(uniformOfFintype (BitString l)).map g`. -/
theorem isPairwiseIndepSample_of_hash_comp
    {ι X : Type*} [Fintype ι] [Nonempty ι] {l m : ℕ}
    {h : ι → Fin m → BitString l} (hh : IsPairwiseIndependentHash h)
    (g : BitString l → X) :
    IsPairwiseIndepSample
      (Cslib.Probability.PMF.uniformOfFintype ι)
      (fun (j : Fin m) (seed : ι) => g (h seed j))
      ((Cslib.Probability.PMF.uniformOfFintype (BitString l)).map g) := by
  classical
  have hcardι : (0 : ℝ≥0∞) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hcardl : (0 : ℝ≥0∞) < Fintype.card (BitString l) := by
    exact_mod_cast Fintype.card_pos (α := BitString l)
  have hcard_eq1 : ∀ (j : Fin m) (a : BitString l),
      ((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) =
        (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ := by
    intro j a
    have hd := hh.dens_filter_apply_eq j a
    rw [Finset.dens_eq_card_div_card] at hd
    have hq : ((Finset.univ.filter fun s : ι => h s j = a).card : ℚ≥0) *
        (Fintype.card (BitString l) : ℚ≥0) = (Fintype.card ι : ℚ≥0) := by
      have hι0 : (Fintype.card ι : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hl0 : (Fintype.card (BitString l) : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [div_eq_iff hι0] at hd
      have hmul := congrArg (· * (Fintype.card (BitString l) : ℚ≥0)) hd
      simpa [mul_assoc, inv_mul_cancel₀ hl0, mul_comm] using hmul
    have hnat : (Finset.univ.filter fun s : ι => h s j = a).card *
        Fintype.card (BitString l) = Fintype.card ι := by
      exact_mod_cast hq
    have hc_ne : ((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞) ≠ 0 := by
      intro h0
      have hnat0 : (Finset.univ.filter fun s : ι => h s j = a).card = 0 := by
        exact_mod_cast h0
      rw [hnat0, zero_mul] at hnat
      exact Fintype.card_ne_zero hnat.symm
    have hc_nt : ((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_inv_mul, ← hnat, Nat.cast_mul, ENNReal.mul_inv (Or.inl hc_ne)
      (Or.inl hc_nt)]
    calc ((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞)⁻¹ *
          (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞)
        = (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ *
          (((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun s : ι => h s j = a).card : ℝ≥0∞)) := by ring
      _ = (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hc_ne hc_nt, mul_one]
  have hcard_eq2 : ∀ (j₁ j₂ : Fin m), j₁ ≠ j₂ → ∀ (a₁ a₂ : BitString l),
      ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞) /
        (Fintype.card ι : ℝ≥0∞) =
        (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ * (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ := by
    intro j₁ j₂ hj a₁ a₂
    have hd := hh.dens_filter_apply_eq_and_apply_eq hj a₁ a₂
    rw [Finset.dens_eq_card_div_card] at hd
    have hq : ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℚ≥0) *
        ((Fintype.card (BitString l) : ℚ≥0) ^ 2) = (Fintype.card ι : ℚ≥0) := by
      have hι0 : (Fintype.card ι : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hl0 : (Fintype.card (BitString l) : ℚ≥0) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [div_eq_iff hι0] at hd
      have hmul := congrArg (· * (Fintype.card (BitString l) : ℚ≥0) ^ 2) hd
      simpa [mul_assoc, inv_mul_cancel₀ hl0, mul_comm] using hmul
    have hnat : (Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card *
        (Fintype.card (BitString l) ^ 2) = Fintype.card ι := by
      exact_mod_cast hq
    have hc_ne : ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞) ≠ 0 := by
      intro h0
      have hnat0 : (Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card = 0 := by
        exact_mod_cast h0
      rw [hnat0, zero_mul] at hnat
      exact Fintype.card_ne_zero hnat.symm
    have hc_nt : ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_inv_mul, ← hnat, Nat.cast_mul, Nat.cast_pow, sq,
      ENNReal.mul_inv (Or.inl hc_ne) (Or.inl hc_nt),
      ENNReal.mul_inv (Or.inl hcardl.ne') (Or.inl (ENNReal.natCast_ne_top _))]
    calc ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞)⁻¹ *
          ((Fintype.card (BitString l) : ℝ≥0∞)⁻¹ * (Fintype.card (BitString l) : ℝ≥0∞)⁻¹) *
          ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞)
        = ((Fintype.card (BitString l) : ℝ≥0∞)⁻¹ * (Fintype.card (BitString l) : ℝ≥0∞)⁻¹) *
          (((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂).card : ℝ≥0∞)) := by ring
      _ = (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ * (Fintype.card (BitString l) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hc_ne hc_nt, mul_one]
  refine ⟨fun j => ?_, fun j₁ j₂ hj x₁ x₂ => ?_⟩
  · have hmarg : (Cslib.Probability.PMF.uniformOfFintype ι).map (fun s => h s j) =
        Cslib.Probability.PMF.uniformOfFintype (BitString l) := by
      ext a
      rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have heq : Finset.univ.filter (fun s : ι => a = h s j) =
          Finset.univ.filter (fun s : ι => h s j = a) := by
        ext s; simp [eq_comm]
      rw [heq, mul_comm, ← ENNReal.div_eq_inv_mul]
      exact hcard_eq1 j a
    dsimp only
    rw [show (fun seed : ι => g (h seed j)) = g ∘ (fun seed : ι => h seed j) from rfl,
      ← PMF.map_comp, hmarg]
  · have hpair_a : (Cslib.Probability.PMF.uniformOfFintype ι).map
        (fun s => (h s j₁, h s j₂)) =
        Cslib.Probability.PMF.uniformOfFintype (BitString l × BitString l) := by
      ext ⟨a₁, a₂⟩
      rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl hcardl.ne') (Or.inl (ENNReal.natCast_ne_top _))]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have heq : Finset.univ.filter (fun s : ι => (a₁, a₂) = (h s j₁, h s j₂)) =
          Finset.univ.filter (fun s : ι => h s j₁ = a₁ ∧ h s j₂ = a₂) := by
        ext s; simp [Prod.mk.injEq, eq_comm]
      rw [heq, mul_comm, ← ENNReal.div_eq_inv_mul]
      exact hcard_eq2 j₁ j₂ hj a₁ a₂
    have hmap2 : (Cslib.Probability.PMF.uniformOfFintype ι).map
        (fun s => (g (h s j₁), g (h s j₂))) =
        (Cslib.Probability.PMF.uniformOfFintype (BitString l × BitString l)).map
          (fun p => (g p.1, g p.2)) := by
      rw [← hpair_a, PMF.map_comp]; rfl
    rw [hmap2, PMF.map_apply, tsum_fintype, PMF.map_apply, PMF.map_apply, tsum_fintype,
      tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hcardl.ne') (Or.inl (ENNReal.natCast_ne_top _)), Prod.mk.injEq]
    by_cases h1 : x₁ = g a₁ <;> by_cases h2 : x₂ = g a₂ <;> simp [h1, h2]

end JoffePRG

/-! ### Fact `fact:connect-oracle-tree` and Claim `claim:national park` -/

section OracleCircuitsToForests

/-- Fixed-input-length Boolean oracle interpretation of `Cslib.Circuits.Boolean.oracleSignature`:
an oracle gate of arity `r` queries `O : BitString r → Bool`, while oracle gates of other arities
return `false`. -/
def fixedOracleInterp (r : ℕ) (O : BitString r → Bool) : Interpretation oracleSignature Bool
  | .base op, x => interpretation op x
  | .query q, x => if h : q = r then O (x ∘ Fin.cast h.symm) else false

theorem fixedOracleInterp_base (r : ℕ) (O : BitString r → Bool) (op : Op)
    (x : Fin (signature.Arity op) → Bool) :
    fixedOracleInterp r O (.base op) x = interpretation op x := by rfl

theorem fixedOracleInterp_query (r : ℕ) (O : BitString r → Bool) (q : ℕ) (x : Fin q → Bool) :
    fixedOracleInterp r O (.query q) x =
      if h : q = r then O (x ∘ Fin.cast h.symm) else false := by rfl

/-- The language corresponding to a fixed-length Boolean oracle `O : BitString r → Bool`. -/
def fixedLenLanguage (r : ℕ) (O : BitString r → Bool) : Language Bool :=
  {w : List Bool | ∃ h : w.length = r, O (fun i => w[i.val]'(h ▸ i.isLt)) = true}

/-- `fixedOracleInterp r O` coincides with `Cslib.Circuits.Boolean.oracleInterpretation` on
`fixedLenLanguage r O`. -/
theorem fixedOracleInterp_eq_oracleInterpretation (r : ℕ) (O : BitString r → Bool) :
    fixedOracleInterp r O = oracleInterpretation (fixedLenLanguage r O) := by
  classical
  funext op x
  cases op with
  | base op => rfl
  | query q =>
    simp only [fixedOracleInterp, oracleInterpretation_query, Language.slice]
    by_cases h : q = r
    · subst h
      simp only [↓reduceDIte]
      have hmem : List.ofFn x ∈ fixedLenLanguage q O ↔ O x = true := by
        constructor
        · rintro ⟨_, ho⟩
          simpa [List.getElem_ofFn] using ho
        · intro ho
          exact ⟨List.length_ofFn, by simpa [List.getElem_ofFn] using ho⟩
      cases hOx : O x
      · have hnot : List.ofFn x ∉ fixedLenLanguage q O := by simp [hmem, hOx]
        simp [hnot, hOx]
      · have hyes : List.ofFn x ∈ fixedLenLanguage q O := hmem.mpr hOx
        simp [hyes, hOx]
    · simp only [h, ↓reduceDIte]
      have hnot : List.ofFn x ∉ fixedLenLanguage r O := by
        rintro ⟨hl, -⟩
        exact h (List.length_ofFn.symm.trans hl)
      simp [hnot]

/-- Compile a straight-line oracle program on fixed input `x : BitString l` into a decision tree
returning all gate values (`Preliminaries.tex:85-89`, Fact `fact:connect-oracle-tree`). -/
def programToTree (r : ℕ) {l : ℕ} :
    {g : ℕ} → Program oracleSignature l g → BitString l → DecisionTree (BitString r) (Fin g → Bool)
  | _, .empty, _ => .leaf Fin.elim0
  | _, .gate p line, x =>
    bindLeaves (programToTree r p x) fun prior =>
      match line.op, line.wires with
      | .base op, w =>
        .leaf (Fin.lastCases (interpretation op (Wire.elim x prior ∘ w)) prior)
      | .query q, w =>
        if h : q = r then
          .node (Wire.elim x prior ∘ w ∘ Fin.cast h.symm)
            (.leaf (Fin.lastCases false prior))
            (.leaf (Fin.lastCases true prior))
        else
          .leaf (Fin.lastCases false prior)

/-- `programToTree r p x` evaluates to `p.eval (fixedOracleInterp r O) x` for every oracle `O`. -/
theorem eval_programToTree (r : ℕ) {l g : ℕ} (p : Program oracleSignature l g)
    (x : BitString l) (O : BitString r → Bool) :
    (programToTree r p x).eval O = p.eval (fixedOracleInterp r O) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [programToTree, eval_bindLeaves, ih, Program.eval]
    rcases line with ⟨op, w⟩
    cases op with
    | base op => rfl
    | query q =>
      dsimp only
      split_ifs with h
      · simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, Line.eval, fixedOracleInterp,
          h, ↓reduceDIte]
        have hcomp : Wire.elim x (p.eval (fixedOracleInterp r O) x) ∘ w ∘ Fin.cast h.symm =
            (Wire.elim x (p.eval (fixedOracleInterp r O) x) ∘ w) ∘ Fin.cast h.symm := rfl
        rw [hcomp]
        cases O ((Wire.elim x (p.eval (fixedOracleInterp r O) x) ∘ w) ∘ Fin.cast h.symm) <;> rfl
      · simp only [DecisionTree.eval_leaf, Line.eval, fixedOracleInterp, h, ↓reduceDIte]

/-- The depth of `programToTree r p x` is at most the number of gates `g`. -/
theorem depth_programToTree_le (r : ℕ) {l g : ℕ} (p : Program oracleSignature l g)
    (x : BitString l) :
    (programToTree r p x).depth ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
    simp only [programToTree]
    refine (depth_bindLeaves_le _ _ (d := 1) fun prior => ?_).trans (Nat.add_le_add_right ih 1)
    rcases line with ⟨op, w⟩
    cases op with
    | base op => simp
    | query q =>
      dsimp only
      split_ifs <;> simp

/-- **Fact `fact:connect-oracle-tree`** (`Preliminaries.tex:85-89`): compile any size-`s` Boolean
oracle circuit `G` on fixed input `x` into a depth-`≤ s` decision tree computing `G^O(x)` for
every oracle `O : BitString r → Bool`. -/
def oracleCircuitToTree (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N) (x : BitString l) :
    DecisionTree (BitString r) (BitString N) :=
  (programToTree r G.program x).map fun gates => Wire.elim x gates ∘ G.outputs

/-- `oracleCircuitToTree r G x` agrees with `G` on every fixed-length oracle `O`. -/
theorem eval_oracleCircuitToTree (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N)
    (x : BitString l) (O : BitString r → Bool) :
    (oracleCircuitToTree r G x).eval O = G.eval (fixedOracleInterp r O) x := by
  simp only [oracleCircuitToTree, DecisionTree.eval_map, eval_programToTree, Circuit.eval,
    Program.trace]

/-- `oracleCircuitToTree r G x` has depth at most `G.size`. -/
theorem depth_oracleCircuitToTree_le (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N)
    (x : BitString l) :
    (oracleCircuitToTree r G x).depth ≤ G.size := by
  rw [oracleCircuitToTree, DecisionTree.depth_map]
  exact depth_programToTree_le r G.program x

/-- Extend a code oracle `O : κ₁ → Bool` along an injective encoding `enc : κ₁ → κ₂` using a
fixed background oracle `O_rest : κ₂ → Bool` outside the range of `enc`. -/
noncomputable def embedOracle {κ₁ κ₂ : Type*} (enc : κ₁ → κ₂)
    (O_rest : κ₂ → Bool) (O : κ₁ → Bool) (b : κ₂) : Bool := by
  classical
  exact if h : ∃ s : κ₁, enc s = b then O h.choose else O_rest b

theorem embedOracle_apply_enc {κ₁ κ₂ : Type*} {enc : κ₁ → κ₂} (henc : Function.Injective enc)
    (O_rest : κ₂ → Bool) (O : κ₁ → Bool) (s : κ₁) :
    embedOracle enc O_rest O (enc s) = O s := by
  classical
  unfold embedOracle
  have h : ∃ s' : κ₁, enc s' = enc s := ⟨s, rfl⟩
  simp only [h, ↓reduceDIte]
  exact congrArg O (henc h.choose_spec)

theorem embedOracle_apply_not_mem_range {κ₁ κ₂ : Type*} (enc : κ₁ → κ₂)
    (O_rest : κ₂ → Bool) (O : κ₁ → Bool) {b : κ₂} (hb : ¬∃ s : κ₁, enc s = b) :
    embedOracle enc O_rest O b = O_rest b := by
  classical
  unfold embedOracle
  simp only [hb, ↓reduceDIte]

/-- Restrict a decision tree querying `κ₂` to one querying `κ₁` along an injective encoding
`enc : κ₁ → κ₂`, hardcoding queries outside `Set.range enc` according to `O_rest`. -/
noncomputable def restrictQueries {κ₁ κ₂ β : Type*} (enc : κ₁ → κ₂) (O_rest : κ₂ → Bool) :
    DecisionTree κ₂ β → DecisionTree κ₁ β
  | .leaf y => .leaf y
  | .node b t₀ t₁ => by
    classical
    exact if h : ∃ s : κ₁, enc s = b then
      .node h.choose (restrictQueries enc O_rest t₀) (restrictQueries enc O_rest t₁)
    else
      if O_rest b then restrictQueries enc O_rest t₁ else restrictQueries enc O_rest t₀

theorem eval_restrictQueries {κ₁ κ₂ β : Type*} (enc : κ₁ → κ₂) (O_rest : κ₂ → Bool)
    (T : DecisionTree κ₂ β) (O : κ₁ → Bool) :
    (restrictQueries enc O_rest T).eval O = T.eval (embedOracle enc O_rest O) := by
  classical
  induction T with
  | leaf y => rfl
  | node b t₀ t₁ ih₀ ih₁ =>
    simp only [restrictQueries, DecisionTree.eval_node, embedOracle]
    by_cases h : ∃ s : κ₁, enc s = b
    · simp only [h, ↓reduceDIte, DecisionTree.eval_node]
      cases O h.choose <;> simpa using ‹_›
    · simp only [h, ↓reduceDIte]
      cases O_rest b <;> simpa using ‹_›

theorem depth_restrictQueries_le {κ₁ κ₂ β : Type*} (enc : κ₁ → κ₂) (O_rest : κ₂ → Bool)
    (T : DecisionTree κ₂ β) :
    (restrictQueries enc O_rest T).depth ≤ T.depth := by
  classical
  induction T with
  | leaf y => exact le_rfl
  | node b t₀ t₁ ih₀ ih₁ =>
    simp only [restrictQueries, DecisionTree.depth_node]
    by_cases h : ∃ s : κ₁, enc s = b
    · simp only [h, ↓reduceDIte, DecisionTree.depth_node]
      omega
    · simp only [h, ↓reduceDIte]
      cases O_rest b <;> simp <;> omega

/-- **Claim `claim:national park`** (`HittingProof.tex:564-579`): for every size-`s` Boolean oracle
circuit `G : Circuit oracleSignature l N`, injective oracle symbol encoding
`enc : Sigma α → BitString r`, background oracle `O_rest : BitString r → Bool`, and output decoder
`dec : BitString N → (i : ι) → α i`, there exists a collection of at most `2 ^ (2 * l)` forests,
each consisting of `m` decision trees over `Sigma α` of depth at most `G.size`, such that for every
code oracle `O : Sigma α → Bool` (with induced Boolean oracle `O_bool := embedOracle enc O_rest O`),
if `|C_O| ≥ m` and `dec(G^{O_bool}(Unif))` is `(1 - ε)`-close in TV distance to `Unif(C_O)`, then
at least one forest in the collection `k`-succeeds on `O` for every `k : ℕ` with
`(k : ℝ) ≤ m * ε / 2`. -/
theorem exists_forestCollection_of_oracleCircuit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [DecidableEq ((i : ι) → α i)]
    {r l N m : ℕ}
    (C : Finset ((i : ι) → α i))
    (enc : Sigma α → BitString r) (O_rest : BitString r → Bool)
    (dec : BitString N → (i : ι) → α i)
    (G : Circuit oracleSignature l N) :
    ∃ (u : ℕ) (ℱ : Fin u → Fin m → DecisionTree (Sigma α) ((i : ι) → α i)),
      u ≤ 2 ^ (2 * l) ∧
      (∀ a j, (ℱ a j).depth ≤ G.size) ∧
      ∀ (O : Sigma α → Bool) (hC : (nullCodewords C O).Nonempty) (ε : ℝ),
        m ≤ (nullCodewords C O).card →
        tvDist ((G.outputDist (fixedOracleInterp r (embedOracle enc O_rest O))).map dec)
          (uniformFinsetPMF (nullCodewords C O) hC) ≤ 1 - ε →
        ∃ a : Fin u, ∀ k : ℕ, (k : ℝ) ≤ (m : ℝ) * ε / 2 →
          ForestSucceeds C (ℱ a) k O := by
  classical
  by_cases hml : m ≤ 2 ^ l
  · -- Case 1: `m ≤ 2 ^ l`: use Joffe's pairwise independent hash with `2 * l` seed bits.
    obtain ⟨h, hh⟩ := exists_dWiseIndep_hash 2 l m hml
    have hpi_h : IsPairwiseIndependentHash h := hh.isPairwiseIndependentHash le_rfl
    let eSeed : Fin (2 ^ (2 * l)) ≃ BitString (2 * l) :=
      (finCongr (by simp [BitString])).trans (Fintype.equivFin (BitString (2 * l))).symm
    refine ⟨2 ^ (2 * l),
      fun a j => restrictQueries enc O_rest ((oracleCircuitToTree r G (h (eSeed a) j)).map dec),
      le_rfl, ?_, ?_⟩
    · intro a j
      exact (depth_restrictQueries_le enc O_rest _).trans
        (by rw [DecisionTree.depth_map]; exact depth_oracleCircuitToTree_le r G _)
    · intro O hC ε hcard hclose
      let O_bool := embedOracle enc O_rest O
      let g : BitString l → (i : ι) → α i := fun x => dec (G.eval (fixedOracleInterp r O_bool) x)
      have hdist : (G.outputDist (fixedOracleInterp r O_bool)).map dec =
          (Cslib.Probability.PMF.uniformOfFintype (BitString l)).map g := by
        rw [Circuit.outputDist, PMF.map_comp]; rfl
      rw [hdist] at hclose
      have hpi := isPairwiseIndepSample_of_hash_comp hpi_h g
      obtain ⟨seed, _, hhits⟩ :=
        pairwise_indep_hits_exists hpi (nullCodewords C O) hC hcard hclose
      refine ⟨eSeed.symm seed, fun k hk => ?_⟩
      rw [forestSucceeds_iff, forestHits_eq]
      have heq_img : (Finset.univ.image fun j : Fin m =>
            (restrictQueries enc O_rest
              ((oracleCircuitToTree r G (h (eSeed (eSeed.symm seed)) j)).map dec)).eval O) =
          Finset.univ.image fun j : Fin m => g (h seed j) := by
        ext c
        simp [eval_restrictQueries, DecisionTree.eval_map, eval_oracleCircuitToTree, g, O_bool]
      rw [heq_img]
      exact Nat.cast_le.mp (hk.trans hhits)
  · -- Case 2: `2 ^ l < m`: a single forest listing all `2 ^ l` inputs covers the entire support!
    have hlt : 2 ^ l < m := Nat.lt_of_not_ge hml
    let enum : Fin (2 ^ l) ≃ BitString l :=
      (finCongr (by simp [BitString])).trans (Fintype.equivFin (BitString l)).symm
    let pick : Fin m → BitString l := fun j =>
      if hj : j.val < 2 ^ l then enum ⟨j.val, hj⟩ else fun _ => false
    refine ⟨1,
      fun _ j => restrictQueries enc O_rest ((oracleCircuitToTree r G (pick j)).map dec),
      Nat.one_le_two_pow, ?_, ?_⟩
    · intro _ j
      exact (depth_restrictQueries_le enc O_rest _).trans
        (by rw [DecisionTree.depth_map]; exact depth_oracleCircuitToTree_le r G _)
    · intro O hC ε hcard hclose
      refine ⟨0, fun k hk => ?_⟩
      let O_bool := embedOracle enc O_rest O
      let H := nullCodewords C O
      let D := (G.outputDist (fixedOracleInterp r O_bool)).map dec
      let img := Finset.univ.image fun j : Fin m =>
        (restrictQueries enc O_rest ((oracleCircuitToTree r G (pick j)).map dec)).eval O
      have hsupp_sub : ∀ x : (i : ι) → α i, D x ≠ 0 → x ∈ img := by
        intro x hx
        simp only [D, Circuit.outputDist, PMF.map_comp, PMF.map_apply] at hx
        have hex : ∃ a : BitString l, x = dec (G.eval (fixedOracleInterp r O_bool) a) := by
          by_contra hno
          push Not at hno
          apply hx
          rw [tsum_fintype, Finset.sum_eq_zero]
          intro a _
          simp [hno a]
        obtain ⟨a, rfl⟩ := hex
        let idx : Fin m := ⟨(enum.symm a).val, lt_trans (enum.symm a).isLt hlt⟩
        refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, ?_⟩
        simp only [eval_restrictQueries, DecisionTree.eval_map, eval_oracleCircuitToTree,
          pick, idx, (enum.symm a).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply, O_bool]
      have hclose' : tvDist (uniformFinsetPMF H hC) D ≤ 1 - ε := by
        simpa [dist_comm] using hclose
      rw [tvDist_uniformFinset_eq H hC D] at hclose'
      have hmass : ε ≤ ∑ x ∈ H, min ((H.card : ℝ)⁻¹) (D x).toReal := by linarith
      have hsum_le : ∑ x ∈ H, min ((H.card : ℝ)⁻¹) (D x).toReal ≤
          ((img ∩ H).card : ℝ) * (H.card : ℝ)⁻¹ := by
        calc ∑ x ∈ H, min ((H.card : ℝ)⁻¹) (D x).toReal
            ≤ ∑ x ∈ H, if x ∈ img then (H.card : ℝ)⁻¹ else 0 := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hxi : x ∈ img
              · simp [hxi]
              · have hD0 : D x = 0 := by
                  by_contra hne
                  exact hxi (hsupp_sub x hne)
                simp [hxi, hD0]
          _ = ((img ∩ H).card : ℝ) * (H.card : ℝ)⁻¹ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hcard_eq : (H.filter fun x => x ∈ img) = img ∩ H := by
                ext x
                simp [Finset.mem_inter, and_comm]
              rw [hcard_eq]
      have hHpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
      have hhits_ge : (m : ℝ) * ε ≤ ((img ∩ H).card : ℝ) := by
        have h1 : ε * (H.card : ℝ) ≤ ((img ∩ H).card : ℝ) := by
          have := hmass.trans hsum_le
          rwa [← div_eq_mul_inv, le_div_iff₀ hHpos] at this
        by_cases hε : 0 ≤ ε
        · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε).trans (by linarith)
        · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (le_of_not_ge hε)).trans
            (Nat.cast_nonneg _)
      have hhalf : (m : ℝ) * ε / 2 ≤ ((img ∩ H).card : ℝ) := by
        by_cases hε : 0 ≤ ε
        · linarith [mul_nonneg (Nat.cast_nonneg m) hε]
        · exact (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (le_of_not_ge hε))
            (by norm_num)).trans (Nat.cast_nonneg _)
      rw [forestSucceeds_iff, forestHits_eq]
      exact Nat.cast_le.mp (hk.trans hhalf)

end OracleCircuitsToForests

end Papers.arxiv_2510_03645
