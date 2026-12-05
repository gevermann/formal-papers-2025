module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.InfoTheory
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Discrepancy Lemma

This module formalizes Section 3.2 (`main_proof.tex`, Lemma `lem:comb`, lines 290–352) of
*Lower Bounds for Linear Operators* (`arXiv:2509.02730`).

## Main results

* `Papers.arxiv_2509_02730.expect_abs_cond_hadamard_bias_le`: under high average min-entropy
  `H̃_∞(M | C) + H̃_∞(X | C) ≥ n + 2γ` and low conditional mutual information
  `I(M; X | C) ≤ 2^{-2γ}`, the expected conditional bias of `χ_M(X) · z_out(C)` is at most
  `3 · 2^{-γ}`.
* `Papers.arxiv_2509_02730.combinatorial_lemma` (`lem:comb`): no distribution on `(C, M, X)`
  with `z_out : C → {±1}` can simultaneously satisfy Equations (2)–(4) (`eq:condition1`,
  `eq:condition2`, `eq:condition3`) for any `γ : ℝ` (generalizing `γ ≥ 3`).
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF

variable {α Ω γ : Type*}

/-- Jensen's inequality for `Real.sqrt` on a finite PMF:
`E[√f] ≤ √(E[f])` for any nonnegative `f`. -/
private theorem sum_mul_sqrt_le_sqrt_sum [Fintype γ] (μ : PMF γ) (f : γ → ℝ)
    (hf : ∀ c, 0 ≤ f c) :
    ∑ c, (μ c).toReal * Real.sqrt (f c) ≤ Real.sqrt (∑ c, (μ c).toReal * f c) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun c ↦ Real.sqrt (μ c).toReal) (fun c ↦ Real.sqrt (μ c).toReal * Real.sqrt (f c))
  have hlhs :
      ∑ c, Real.sqrt (μ c).toReal * (Real.sqrt (μ c).toReal * Real.sqrt (f c)) =
        ∑ c, (μ c).toReal * Real.sqrt (f c) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hrhs1 : ∑ c, Real.sqrt (μ c).toReal ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, sum_toReal]
  have hrhs2 :
      ∑ c, (Real.sqrt (μ c).toReal * Real.sqrt (f c)) ^ 2 = ∑ c, (μ c).toReal * f c := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hf c)]
  rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Cauchy–Schwarz for weighted expectations on a finite PMF:
`E[√f · √g] ≤ √(E[f] · E[g])` for nonnegative `f, g`. -/
private theorem sum_mul_sqrt_mul_sqrt_le [Fintype γ] (μ : PMF γ) (f g : γ → ℝ)
    (hf : ∀ c, 0 ≤ f c) (hg : ∀ c, 0 ≤ g c) :
    ∑ c, (μ c).toReal * (Real.sqrt (f c) * Real.sqrt (g c)) ≤
      Real.sqrt ((∑ c, (μ c).toReal * f c) * ∑ c, (μ c).toReal * g c) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun c ↦ Real.sqrt (μ c).toReal * Real.sqrt (f c))
    (fun c ↦ Real.sqrt (μ c).toReal * Real.sqrt (g c))
  have hlhs :
      ∑ c, (Real.sqrt (μ c).toReal * Real.sqrt (f c)) *
          (Real.sqrt (μ c).toReal * Real.sqrt (g c)) =
        ∑ c, (μ c).toReal * (Real.sqrt (f c) * Real.sqrt (g c)) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsq : Real.sqrt (μ c).toReal * Real.sqrt (μ c).toReal = (μ c).toReal :=
      Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc (Real.sqrt (μ c).toReal * Real.sqrt (f c)) *
            (Real.sqrt (μ c).toReal * Real.sqrt (g c))
        = (Real.sqrt (μ c).toReal * Real.sqrt (μ c).toReal) *
            (Real.sqrt (f c) * Real.sqrt (g c)) := by ring
      _ = (μ c).toReal * (Real.sqrt (f c) * Real.sqrt (g c)) := by rw [hsq]
  have hrhs1 :
      ∑ c, (Real.sqrt (μ c).toReal * Real.sqrt (f c)) ^ 2 = ∑ c, (μ c).toReal * f c := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hf c)]
  have hrhs2 :
      ∑ c, (Real.sqrt (μ c).toReal * Real.sqrt (g c)) ^ 2 = ∑ c, (μ c).toReal * g c := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hg c)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Single-fiber bias bound: for any joint PMF `J` on `𝔽₂ⁿ × 𝔽₂ⁿ`,
`|E_J[χ(u, x)]| ≤ 2^{n/2} √(coll(P) · coll(Q)) + 2 √(I(P; Q))`. -/
private theorem abs_expect_chi_le_hadamard_add_mutualInfo {n : ℕ}
    (J : PMF ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    |∑ pair, (J pair).toReal * chi pair.1 pair.2| ≤
      Real.sqrt (collisionProbability (J.map Prod.fst)) *
        Real.sqrt (collisionProbability (J.map Prod.snd)) * (2 : ℝ) ^ ((n : ℝ) / 2) +
      2 * Real.sqrt (mutualInformation J) := by
  set P := J.map Prod.fst
  set Q := J.map Prod.snd
  set PQ := P.bind fun u ↦ Q.map (u, ·)
  have hprod_sum :
      ∑ pair, (PQ pair).toReal * chi pair.1 pair.2 =
        ∑ u, ∑ x, (P u).toReal * chi u x * (Q x).toReal := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show PQ (u, x) = P u * Q x from bind_map_prodMk_apply P (fun _ ↦ Q) (u, x),
      ENNReal.toReal_mul]
    ring
  have hdiff :
      |(∑ pair, (J pair).toReal * chi pair.1 pair.2) -
          ∑ pair, (PQ pair).toReal * chi pair.1 pair.2| ≤
        ∑ pair, |(J pair).toReal - (PQ pair).toReal| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pair _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_chi, mul_one]
  have htri :
      |∑ pair, (J pair).toReal * chi pair.1 pair.2| ≤
        |∑ pair, (PQ pair).toReal * chi pair.1 pair.2| +
          ∑ pair, |(J pair).toReal - (PQ pair).toReal| := by
    have h := abs_add_le
      ((∑ pair, (J pair).toReal * chi pair.1 pair.2) -
        ∑ pair, (PQ pair).toReal * chi pair.1 pair.2)
      (∑ pair, (PQ pair).toReal * chi pair.1 pair.2)
    rw [sub_add_cancel] at h
    linarith
  have hlindsey :
      |∑ pair, (PQ pair).toReal * chi pair.1 pair.2| ≤
        Real.sqrt (collisionProbability P) * Real.sqrt (collisionProbability Q) *
          (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [hprod_sum]
    exact lindsey_hadamard_pmf P Q
  have hpinsker :
      ∑ pair, |(J pair).toReal - (PQ pair).toReal| ≤ 2 * Real.sqrt (mutualInformation J) := by
    rw [mutualInformation_eq_klDivBits_prod J]
    exact l1_dist_le_two_sqrt_klDivBits (support_subset_bind_map_prodMk J)
  linarith

/-- Helper: mapping the second component of `conditionalSnd (ν.map (C, ·)) c` agrees with
`conditionalSnd (ν.map (C, F ·)) c` on supported `c`. -/
public theorem map_conditionalSnd_eq_conditionalSnd_map
    (ν : PMF Ω) (C : Ω → γ) (F : Ω → α) {c : γ} (hc : c ∈ (ν.map C).support) :
    (conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map F =
      conditionalSnd (ν.map fun ω ↦ (C ω, F ω)) c := by
  classical
  have hc2 : c ∈ ((ν.map fun ω ↦ (C ω, F ω)).map Prod.fst).support := by
    have : (ν.map fun ω ↦ (C ω, F ω)).map Prod.fst = ν.map C := by rw [PMF.map_comp]; rfl
    rwa [this]
  have hfst2 : (ν.map fun ω ↦ (C ω, F ω)).map Prod.fst = ν.map C := by rw [PMF.map_comp]; rfl
  ext a
  rw [PMF.map_apply, conditionalSnd_apply _ _ hc2 a, hfst2]
  have hne : (ν.map C) c ≠ 0 := (PMF.mem_support_iff _ _).mp hc
  rw [PMF.map_apply]
  have hcond_eq (ω : Ω) :
      conditionalSnd (ν.map fun ω' ↦ (C ω', ω')) c ω =
        (if C ω = c then ν ω else 0) / (ν.map C) c :=
    conditionalSnd_map_prodMk_apply ν C hne ω
  simp_rw [hcond_eq, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  by_cases hC : C ω = c <;> by_cases hF : a = F ω
  · simp [hC, hF]
  · simp [hF]
  · simp [hC, hF, Ne.symm hC]
  · simp [hF]

/-- Quantitative core of **Lemma (`lem:comb`)**: under large average min-entropy and low
conditional mutual information, the expected conditional Hadamard bias is at most `3 · 2^{-γ}`. -/
public theorem expect_abs_cond_hadamard_bias_le [Fintype Ω] [Fintype γ] {n : ℕ}
    (ν : PMF Ω) (C : Ω → γ) (M_var X_var : Ω → (Fin n → ZMod 2))
    (z_out : γ → ℝ) (hz : ∀ c, z_out c = 1 ∨ z_out c = -1)
    {gamma : ℝ}
    (hmin : (n : ℝ) + 2 * gamma ≤
      avgMinEntropy (ν.map fun ω ↦ (C ω, M_var ω)) +
        avgMinEntropy (ν.map fun ω ↦ (C ω, X_var ω)))
    (hcorr : condMutualInformation (ν.map fun ω ↦ (C ω, M_var ω, X_var ω)) ≤
      (2 : ℝ) ^ (-2 * gamma)) :
    ∑ c, ((ν.map C) c).toReal *
      |∑ ω, (conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c ω).toReal *
        (chi (M_var ω) (X_var ω) * z_out c)| ≤
      3 * (2 : ℝ) ^ (-gamma) := by
  set μC := ν.map C
  set condΩ : γ → PMF Ω := fun c ↦ conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c
  set J : γ → PMF ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    fun c ↦ (condΩ c).map fun ω ↦ (M_var ω, X_var ω)
  -- Step 1: Remove `z_out c ∈ {±1}` and apply the single-fiber Hadamard + Pinsker bound.
  have hfiber (c : γ) :
      |∑ ω, (condΩ c ω).toReal * (chi (M_var ω) (X_var ω) * z_out c)| ≤
        Real.sqrt (collisionProbability ((J c).map Prod.fst)) *
          Real.sqrt (collisionProbability ((J c).map Prod.snd)) * (2 : ℝ) ^ ((n : ℝ) / 2) +
        2 * Real.sqrt (mutualInformation (J c)) := by
    have hz_abs : |z_out c| = 1 := by rcases hz c with h | h <;> simp [h]
    have hpull :
        |∑ ω, (condΩ c ω).toReal * (chi (M_var ω) (X_var ω) * z_out c)| =
          |∑ ω, (condΩ c ω).toReal * chi (M_var ω) (X_var ω)| := by
      have : (∑ ω, (condΩ c ω).toReal * (chi (M_var ω) (X_var ω) * z_out c)) =
          (∑ ω, (condΩ c ω).toReal * chi (M_var ω) (X_var ω)) * z_out c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [this, abs_mul, hz_abs, mul_one]
    rw [hpull]
    have hmap :
        ∑ pair, (J c pair).toReal * chi pair.1 pair.2 =
          ∑ ω, (condΩ c ω).toReal * chi (M_var ω) (X_var ω) :=
      sum_map_mul (condΩ c) (fun ω ↦ (M_var ω, X_var ω)) (fun pair ↦ chi pair.1 pair.2)
    rw [← hmap]
    exact abs_expect_chi_le_hadamard_add_mutualInfo (J c)
  have hsplit :
      ∑ c, (μC c).toReal *
          |∑ ω, (condΩ c ω).toReal * (chi (M_var ω) (X_var ω) * z_out c)| ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) *
          (∑ c, (μC c).toReal *
            (Real.sqrt (collisionProbability ((J c).map Prod.fst)) *
              Real.sqrt (collisionProbability ((J c).map Prod.snd)))) +
        2 * ∑ c, (μC c).toReal * Real.sqrt (mutualInformation (J c)) := by
    calc ∑ c, (μC c).toReal *
            |∑ ω, (condΩ c ω).toReal * (chi (M_var ω) (X_var ω) * z_out c)|
        ≤ ∑ c, (μC c).toReal *
            (Real.sqrt (collisionProbability ((J c).map Prod.fst)) *
              Real.sqrt (collisionProbability ((J c).map Prod.snd)) * (2 : ℝ) ^ ((n : ℝ) / 2) +
              2 * Real.sqrt (mutualInformation (J c))) :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (hfiber c) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) *
            (∑ c, (μC c).toReal *
              (Real.sqrt (collisionProbability ((J c).map Prod.fst)) *
                Real.sqrt (collisionProbability ((J c).map Prod.snd)))) +
          2 * ∑ c, (μC c).toReal * Real.sqrt (mutualInformation (J c)) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun c _ ↦ by ring
  -- Step 2: Bound the Pinsker/correlation term using Jensen and `hcorr`.
  have hterm2 :
      2 * ∑ c, (μC c).toReal * Real.sqrt (mutualInformation (J c)) ≤ 2 * (2 : ℝ) ^ (-gamma) := by
    have hjensen := sum_mul_sqrt_le_sqrt_sum μC (fun c ↦ mutualInformation (J c))
      (fun c ↦ mutualInfo_nonneg (J c))
    have hmi_eq :
        ∑ c, (μC c).toReal * mutualInformation (J c) =
          condMutualInformation (ν.map fun ω ↦ (C ω, M_var ω, X_var ω)) :=
      (condMutualInformation_map_eq_sum_mutualInformation ν C M_var X_var).symm
    have hsqrt_le : Real.sqrt (∑ c, (μC c).toReal * mutualInformation (J c)) ≤
        (2 : ℝ) ^ (-gamma) := by
      rw [hmi_eq]
      refine (Real.sqrt_le_sqrt hcorr).trans_eq ?_
      rw [show (-2 * gamma : ℝ) = (-gamma) + (-gamma) by ring, Real.rpow_add two_pos,
        Real.sqrt_mul_self (by positivity)]
    linarith
  -- Step 3: Bound the Hadamard term using Cauchy–Schwarz, `prop:l-2-min`, and `hmin`.
  have hcoll_M :
      ∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.fst) ≤
        (2 : ℝ) ^ (-avgMinEntropy (ν.map fun ω ↦ (C ω, M_var ω))) := by
    have heq :
        ∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.fst) =
          ∑ c, (((ν.map fun ω ↦ (C ω, M_var ω)).map Prod.fst) c).toReal *
            collisionProbability (conditionalSnd (ν.map fun ω ↦ (C ω, M_var ω)) c) := by
      have hfst : (ν.map fun ω ↦ (C ω, M_var ω)).map Prod.fst = μC := by
        rw [PMF.map_comp]; rfl
      rw [hfst]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c ∈ μC.support
      · congr 2
        have hcomp : (J c).map Prod.fst = (condΩ c).map M_var := by
          simp only [J, PMF.map_comp]; rfl
        rw [hcomp]
        exact map_conditionalSnd_eq_conditionalSnd_map ν C M_var hc
      · simp [(PMF.apply_eq_zero_iff μC c).mpr hc]
    rw [heq]
    exact expect_collisionProbability_le_two_pow_neg_avgMinEntropy _
  have hcoll_X :
      ∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.snd) ≤
        (2 : ℝ) ^ (-avgMinEntropy (ν.map fun ω ↦ (C ω, X_var ω))) := by
    have heq :
        ∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.snd) =
          ∑ c, (((ν.map fun ω ↦ (C ω, X_var ω)).map Prod.fst) c).toReal *
            collisionProbability (conditionalSnd (ν.map fun ω ↦ (C ω, X_var ω)) c) := by
      have hfst : (ν.map fun ω ↦ (C ω, X_var ω)).map Prod.fst = μC := by
        rw [PMF.map_comp]; rfl
      rw [hfst]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c ∈ μC.support
      · congr 2
        have hcomp : (J c).map Prod.snd = (condΩ c).map X_var := by
          simp only [J, PMF.map_comp]; rfl
        rw [hcomp]
        exact map_conditionalSnd_eq_conditionalSnd_map ν C X_var hc
      · simp [(PMF.apply_eq_zero_iff μC c).mpr hc]
    rw [heq]
    exact expect_collisionProbability_le_two_pow_neg_avgMinEntropy _
  have hterm1 :
      (2 : ℝ) ^ ((n : ℝ) / 2) *
        (∑ c, (μC c).toReal *
          (Real.sqrt (collisionProbability ((J c).map Prod.fst)) *
            Real.sqrt (collisionProbability ((J c).map Prod.snd)))) ≤
        (2 : ℝ) ^ (-gamma) := by
    have hcs := sum_mul_sqrt_mul_sqrt_le μC
      (fun c ↦ collisionProbability ((J c).map Prod.fst))
      (fun c ↦ collisionProbability ((J c).map Prod.snd))
      (fun _ ↦ collisionProbability_nonneg _)
      (fun _ ↦ collisionProbability_nonneg _)
    have hprod_le :
        (∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.fst)) *
          (∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.snd)) ≤
          (2 : ℝ) ^ (-((n : ℝ) + 2 * gamma)) := by
      calc _ ≤ (2 : ℝ) ^ (-avgMinEntropy (ν.map fun ω ↦ (C ω, M_var ω))) *
              (2 : ℝ) ^ (-avgMinEntropy (ν.map fun ω ↦ (C ω, X_var ω))) :=
            mul_le_mul hcoll_M hcoll_X
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
                (collisionProbability_nonneg _))
              (by positivity)
        _ = (2 : ℝ) ^ (-(avgMinEntropy (ν.map fun ω ↦ (C ω, M_var ω)) +
              avgMinEntropy (ν.map fun ω ↦ (C ω, X_var ω)))) := by
            rw [← Real.rpow_add two_pos]; ring_nf
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) + 2 * gamma)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hmin)
    have hsqrt_prod :
        Real.sqrt ((∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.fst)) *
          (∑ c, (μC c).toReal * collisionProbability ((J c).map Prod.snd))) ≤
          (2 : ℝ) ^ (-((n : ℝ) / 2) + -gamma) := by
      refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
      rw [show -((n : ℝ) + 2 * gamma) = (-((n : ℝ) / 2) + -gamma) + (-((n : ℝ) / 2) + -gamma)
          by ring,
        Real.rpow_add two_pos, Real.sqrt_mul_self (by positivity)]
    calc (2 : ℝ) ^ ((n : ℝ) / 2) * _
        ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-((n : ℝ) / 2) + -gamma) :=
          mul_le_mul_of_nonneg_left (hcs.trans hsqrt_prod) (by positivity)
      _ = (2 : ℝ) ^ (-gamma) := by
          rw [← Real.rpow_add two_pos]; ring_nf
  linarith

/-- **Lemma (`lem:comb`, `main_proof.tex:290-352`)**: No distribution on `(C, M_i, X)` with
`z_out(C) ∈ {±1}` can simultaneously satisfy high advantage (`≥ 2^{-γ+2}`), high average
min-entropy (`≥ n + 2γ`), and low correlation (`≤ 2^{-2γ}`), for any `γ : ℝ` (in particular
any `γ ≥ 3`). -/
public theorem combinatorial_lemma [Fintype Ω] [Fintype γ] {n : ℕ}
    (ν : PMF Ω) (C : Ω → γ) (M_var X_var : Ω → (Fin n → ZMod 2))
    (z_out : γ → ℝ) (hz : ∀ c, z_out c = 1 ∨ z_out c = -1)
    {gamma : ℝ}
    (hadv : (2 : ℝ) ^ (-gamma + 2) ≤
      ∑ c, ((ν.map C) c).toReal *
        |∑ ω, (conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c ω).toReal *
          (chi (M_var ω) (X_var ω) * z_out c)|)
    (hmin : (n : ℝ) + 2 * gamma ≤
      avgMinEntropy (ν.map fun ω ↦ (C ω, M_var ω)) +
        avgMinEntropy (ν.map fun ω ↦ (C ω, X_var ω)))
    (hcorr : condMutualInformation (ν.map fun ω ↦ (C ω, M_var ω, X_var ω)) ≤
      (2 : ℝ) ^ (-2 * gamma)) :
    False := by
  have hub := expect_abs_cond_hadamard_bias_le ν C M_var X_var z_out hz hmin hcorr
  have h4 : (2 : ℝ) ^ (-gamma + 2) = 4 * (2 : ℝ) ^ (-gamma) := by
    rw [Real.rpow_add two_pos]
    norm_num
    ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-gamma) := by positivity
  linarith

end Papers.arxiv_2509_02730
