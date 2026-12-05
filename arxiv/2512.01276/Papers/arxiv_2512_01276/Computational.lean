module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.PRFF

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.Prelims
import Papers.arxiv_2512_01276.SpacVsPac
import Papers.arxiv_2512_01276.SpacVsSpacEvasive

/-!
# Computational Separations Between Samplable PAC and Standard PAC (`arXiv:2512.01276`)

This module formalizes Section 6 (`thm:computational-body`, `Hardness.tex:28-36`,
`Intro.tex:160-170`) and Section 6.4 (`thm:computational analogue of separations within samplable
PAC formal`, `Hardness.tex:337-351`) using `PRFF.lean` and `SpacVsSpacEvasive.lean`.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open Cslib.MachineLearning.PACLearning Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Theorem `thm:computational-body` (`Hardness.tex:28-36`, `Intro.tex:160-170`) -/

/-- **Theorem `thm:computational-body`** (`Hardness.tex:28-36`, `Intro.tex:160-170`): assuming
`ExplicitEvasiveConjecture` and the existence of a nonuniform one-way function, there exists a
concept class `C` of polynomial-size circuits such that:
1. Every concept in `C n` is computed by a circuit of size `≤ poly(n)`.
2. Easy in samplable PAC: for all polynomials `p_s, p_inv_eps`, there exists a `PolyTimePACLearner`
   learning `C n` to error `1 / (p_inv_eps n + 1)` over all size-`(p_s n)` distributions for all
   sufficiently large `n`.
3. Hard in standard PAC: there exists a distribution family `D` over which no `PolyTimePACLearner`
   learns `C n` to error `1 / 10` for all sufficiently large `n`. -/
theorem thm_computational_body (hConj : ExplicitEvasiveConjecture)
    (hOWF : ∃ f : List Bool → List Bool, NonuniformOneWay f) :
    ∃ (C : ∀ n, ConceptClass (BitString n) Bool) (p_C : Polynomial ℕ),
      (∀ n, ∀ f ∈ C n, complexity Boolean.interpretation (single f) ≤ p_C.eval n) ∧
      (∀ (p_s p_inv_eps : Polynomial ℕ),
        ∃ (L : PolyTimePACLearner) (N : ℕ), ∀ n ≥ N,
          PACLearnsSizeS (L.toRPACLearner n) (C n) (p_s.eval n)
            (1 / (((p_inv_eps.eval n : ℕ) : ℝ) + 1))) ∧
      (∃ D : ∀ n, PMF (BitString n),
        ∀ (L : PolyTimePACLearner),
          ¬ (∃ N : ℕ, ∀ n ≥ N, PACLearnsOver (L.toRPACLearner n) (C n) (D n) (1 / 10))) := by
  classical
  obtain ⟨H, c_ev, hExpl, hSuper, hEvade⟩ := hConj
  obtain ⟨p_H, hp_H⟩ := hExpl
  obtain ⟨f_owf, hf_owf⟩ := hOWF
  obtain ⟨family, hPRF⟩ := exists_nonuniformPRF_of_nonuniformOneWay hf_owf
  obtain ⟨p_prf, hp_prf⟩ := exists_poly_circuit_of_nonuniformPRF hPRF
  let C : ∀ n, ConceptClass (BitString n) Bool := fun n =>
    restrictClass (H n)
      {g : BooleanFunction n | ∃ s : BitString n, g = fun x =>
        (family (List.ofFn s) (List.ofFn x)).headD false}
  refine ⟨C, p_prf + p_H + Polynomial.C 1, ?_, ?_, ?_⟩
  · -- Part 1: every concept in `C n` has circuit size `≤ p_prf(n) + p_H(n) + 1`.
    intro n f hf
    obtain ⟨g, ⟨s, rfl⟩, rfl⟩ := mem_restrictClass.mp hf
    obtain ⟨c_H, hc_H_sz, hc_H_ev⟩ := hp_H n
    have hcomp_H : complexity Boolean.interpretation
        (single fun x : BitString n => decide (x ∈ H n)) ≤ p_H.eval n := by
      refine (complexity_le_of_computes c_H
        (Circuit.computes_single_iff.mpr hc_H_ev)).trans hc_H_sz
    have hrew : restrictFn (H n) (fun x => (family (List.ofFn s) (List.ofFn x)).headD false) =
        fun x => (family (List.ofFn s) (List.ofFn x)).headD false && decide (x ∈ H n) := by
      funext x
      by_cases hx : x ∈ H n <;> simp [hx]
    rw [hrew, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C]
    have hand_le : complexity Boolean.interpretation
        (single fun y : Fin 2 → Bool => y 0 && y 1) ≤ 1 := by
      have hsyn := (Synthesis.of_mem (I := Boolean.interpretation) (s := inputs 2)
        (f := fun y : BitString 2 => y 0) ⟨0, rfl⟩).and
        (Synthesis.of_mem (I := Boolean.interpretation) (s := inputs 2)
          (f := fun y : BitString 2 => y 1) ⟨1, rfl⟩)
      exact hsyn.complexity_le
    calc complexity Boolean.interpretation
          (single fun x => (family (List.ofFn s) (List.ofFn x)).headD false && decide (x ∈ H n))
        ≤ complexity Boolean.interpretation
            (single fun x => (family (List.ofFn s) (List.ofFn x)).headD false) +
          complexity Boolean.interpretation (single fun x => decide (x ∈ H n)) +
          complexity Boolean.interpretation (single fun y : Fin 2 → Bool => y 0 && y 1) :=
          complexity_single_binary_le (· && ·) _ _
      _ ≤ p_prf.eval n + p_H.eval n + 1 :=
        Nat.add_le_add (Nat.add_le_add (hp_prf n s) hcomp_H) hand_le
  · -- Part 2: easy in samplable PAC via `memorizePolyTimeLearner`.
    intro p_s p_inv_eps
    let p_big : Polynomial ℕ :=
      p_s + Polynomial.X + Polynomial.C 6 * (p_inv_eps + Polynomial.C 1) + Polynomial.C 1
    let mFn : ℕ → ℕ := fun n => 6 * (p_big.eval n) ^ c_ev * (p_inv_eps.eval n + 1) + 1
    have hm_pt : ComputableInPolyTime mFn encUnary encUnary := by
      have hpoly_pt : ∀ q : Polynomial ℕ, ComputableInPolyTime q.eval encUnary encUnary := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          simpa only [Polynomial.eval_add] using by fun_prop
        | monomial k a =>
          have heq : (fun n : ℕ => (Polynomial.monomial k a).eval n) = fun n => a * n ^ k := by
            funext n; simp [Polynomial.eval_monomial]
          rw [heq]
          fun_prop
      have h1 := hpoly_pt p_big
      have h2 := hpoly_pt p_inv_eps
      dsimp only [mFn]
      fun_prop
    obtain ⟨N, hN⟩ := hEvade p_big
    refine ⟨memorizePolyTimeLearner mFn hm_pt, N, fun n hn D hD => ?_⟩
    rw [memorizePolyTimeLearner_toRPACLearner]
    let sb := p_big.eval n
    have hsb_pos : max 1 n ≤ sb := by
      dsimp only [sb, p_big]; simp; omega
    have hs_le_sb : p_s.eval n ≤ sb := by
      dsimp only [sb, p_big]; simp; omega
    have hD_big : IsSizeSDistribution n sb D :=
      let ⟨ℓ, G, hGsz, hGD⟩ := hD; ⟨ℓ, G, hGsz.trans hs_le_sb, hGD⟩
    have hev := hN n hn sb hsb_pos le_rfl
    let ε : ℝ := 1 / (((p_inv_eps.eval n : ℕ) : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hmiss : EpsKMiss D (H n) (ε / 6) (sb ^ c_ev) := by
      have hmiss1 : EpsKMiss D (H n) (1 / (sb : ℝ)) (sb ^ c_ev) := hev D hD_big
      have hinv_le : 1 / (sb : ℝ) ≤ ε / 6 := by
        have hsb_r : (0 : ℝ) < (sb : ℝ) := by exact_mod_cast (show 0 < sb by omega)
        dsimp only [ε]
        rw [div_div, one_div_le_one_div hsb_r (by positivity)]
        dsimp only [sb, p_big]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        push_cast
        linarith
      exact let ⟨Hstar, hcard, hlt⟩ := hmiss1; ⟨Hstar, hcard, hlt.trans_le hinv_le⟩
    -- Apply `expectedError_memorizeLearner_le` and Markov's inequality.
    intro f hf
    obtain ⟨g, _, rfl⟩ := mem_restrictClass.mp hf
    have hexp := expectedError_memorizeLearner_le (hm := by dsimp only [mFn]; omega)
      (H := H n) (D := D) (m := mFn n) hmiss g
    have hkm : ((sb ^ c_ev : ℕ) : ℝ) / (Real.exp 1 * (mFn n : ℝ)) ≤ ε / 6 := by
      have hm_pos : (0 : ℝ) < (mFn n : ℝ) := by dsimp only [mFn]; positivity
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hden : (mFn n : ℝ) ≤ Real.exp 1 * (mFn n : ℝ) := by nlinarith
      have h1 : ((sb ^ c_ev : ℕ) : ℝ) / (Real.exp 1 * (mFn n : ℝ)) ≤
          ((sb ^ c_ev : ℕ) : ℝ) / (mFn n : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos hden
      refine h1.trans ?_
      rw [div_le_iff₀ hm_pos]
      dsimp only [ε, mFn, sb]
      have hp_pos : (0 : ℝ) < ((p_inv_eps.eval n : ℕ) : ℝ) + 1 := by positivity
      rw [div_div, mul_comm, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
      push_cast
      nlinarith
    have hexp_le : expectedError (detToRPACLearner (memorizeLearner n (mFn n))) D
        (restrictFn (H n) g) ≤ ε / 3 := by linarith
    -- Markov's inequality on `trueError`.
    let μ := (labeledSampleDist D (restrictFn (H n) g) (mFn n)).bind
      (detToRPACLearner (memorizeLearner n (mFn n)))
    let bad : Set (BooleanFunction n) := {h | ε < trueError D (restrictFn (H n) g) h}
    have hmarkov : ε * (μ.toOuterMeasure bad).toReal ≤
        expectedError (detToRPACLearner (memorizeLearner n (mFn n))) D (restrictFn (H n) g) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ =>
          ne_top_of_le_ne_top (PMF.apply_ne_top _ x) (Set.indicator_le_self _ _ x)),
        Finset.mul_sum]
      rw [expectedError_eq_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hh : h ∈ bad
      · simp only [Set.indicator_of_mem hh]
        have hlt : ε < trueError D (restrictFn (H n) g) h := hh
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg
      · simp only [Set.indicator_of_notMem hh, ENNReal.toReal_zero, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (trueError_nonneg _ _ _)
    have hbad_le : (μ.toOuterMeasure bad).toReal ≤ 1 / 3 := by
      have : ε * (μ.toOuterMeasure bad).toReal ≤ ε / 3 := hmarkov.trans hexp_le
      nlinarith
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {h | trueError D (restrictFn (H n) g) h ≤ ε}
    have hceq : ({h : BooleanFunction n | trueError D (restrictFn (H n) g) h ≤ ε})ᶜ = bad := by
      ext h; simp [bad]
    rw [hceq] at hcompl
    change 2 / 3 ≤ (μ.toOuterMeasure {h | trueError D (restrictFn (H n) g) h ≤ ε}).toReal
    linarith
  · -- Part 3: hard in standard PAC over `D n = Unif(H n)`.
    have hH_ne : ∀ n, ∃ x : BitString n, True := fun _ => ⟨fun _ => false, trivial⟩
    let D : ∀ n, PMF (BitString n) := fun n =>
      if h : (H n).Nonempty then PMF.uniformOfFinset (H n) h else PMF.uniformOfFintype (BitString n)
    refine ⟨D, fun L ⟨N₀, hN₀⟩ => ?_⟩
    -- Obtain `N₁` such that for all `n ≥ N₁`, `|H n| > 24 * L.sampleCount n + 1`.
    have hpb_m : PolynomiallyBounded L.sampleCount := by
      have hpb_id : PolyBounded id L.sampleCount := by
        convert L.sampleCount_polyTime.polyBounded_length using 1 <;>
          (funext a; simp [encUnary_apply])
      exact hpb_id.polynomiallyBounded
    obtain ⟨C_m, d_m, hC_m⟩ := polynomiallyBounded_iff_le.mp hpb_m
    let q_big : Polynomial ℝ :=
      Polynomial.C (24 * (C_m : ℝ) + 1) * (Polynomial.X + Polynomial.C 1) ^ d_m + Polynomial.C 1
    obtain ⟨N₁, hN₁⟩ := hSuper q_big
    let N := max (max N₀ N₁) 1
    -- For all `n ≥ N`, `expectedError ≤ 1/10 + 1/3 = 13/30` on all `f ∈ C n`, and `H n` is
    -- nonempty!
    have hlearn_all : ∀ n ≥ 1,
        (∑ s : BitString n,
          (PMF.uniformOfFintype (BitString n) s).toReal *
            expectedError (L.toRPACLearner n) (D n)
              (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)) ≤
          if n ≥ N then 13 / 30 else 1 := by
      intro n _
      split_ifs with hnN
      · have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
        have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
        have hHpos : 0 < (H n).card := by
          have hgt := hN₁ n hn1
          have hq : (0 : ℝ) < q_big.eval (n : ℝ) := by
            dsimp only [q_big]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            positivity
          exact Nat.cast_pos.mp (hq.trans hgt)
        have hHne : (H n).Nonempty := Finset.card_pos.mp hHpos
        have hDn : D n = PMF.uniformOfFinset (H n) hHne := by simp [D, hHne]
        calc ∑ s : BitString n,
              (PMF.uniformOfFintype (BitString n) s).toReal *
                expectedError (L.toRPACLearner n) (D n)
                  (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)
            ≤ ∑ s : BitString n,
                (PMF.uniformOfFintype (BitString n) s).toReal * (13 / 30 : ℝ) := by
              refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              -- On `D n = Unif(H n)`, `f_s` and `restrictFn (H n) f_s` agree everywhere in support!
              let fs : BooleanFunction n :=
                fun x => (family (List.ofFn s) (List.ofFn x)).headD false
              have hmem : restrictFn (H n) fs ∈ C n := mem_restrictClass.mpr ⟨fs, ⟨s, rfl⟩, rfl⟩
              have hexp_eq : expectedError (L.toRPACLearner n) (D n) fs =
                  expectedError (L.toRPACLearner n) (D n) (restrictFn (H n) fs) := by
                have hls : labeledSampleDist (D n) fs (L.sampleCount n) =
                    labeledSampleDist (D n) (restrictFn (H n) fs) (L.sampleCount n) := by
                  rw [labeledSampleDist_eq_map, labeledSampleDist_eq_map]
                  refine PMF.map_congr_on_support _ _ _ fun xs hxs => ?_
                  funext i
                  have hxi : xs i ∈ (D n).support := by
                    rw [PMF.mem_support_iff] at hxs ⊢
                    simp only [Cslib.Probability.PMF.iid_apply] at hxs
                    intro hzero
                    exact hxs (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
                  have hxiH : xs i ∈ H n := by
                    rw [hDn, PMF.mem_support_iff, PMF.uniformOfFinset_apply] at hxi
                    by_contra hnot; simp [hnot] at hxi
                  simp [hxiH]
                rw [expectedError_eq_sum, expectedError_eq_sum, hls]
                refine Finset.sum_congr rfl fun h _ => ?_
                congr 1
                rw [trueError_eq_sum, trueError_eq_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ H n
                · simp [hx]
                · rw [hDn, PMF.uniformOfFinset_apply]; simp [hx]
              rw [hexp_eq]
              have := expectedError_le_of_pacLearnsOver (hN₀ n hn0) hmem
              linarith
          _ = 13 / 30 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      · calc ∑ s : BitString n,
              (PMF.uniformOfFintype (BitString n) s).toReal *
                expectedError (L.toRPACLearner n) (D n)
                  (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)
            ≤ ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal * 1 := by
              refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              rw [expectedError_eq_sum]
              calc ∑ h : BooleanFunction n,
                    (((labeledSampleDist (D n) _ (L.sampleCount n)).bind
                      (L.toRPACLearner n)) h).toReal *
                      trueError (D n) _ h
                  ≤ ∑ h : BooleanFunction n,
                      (((labeledSampleDist (D n) _ (L.sampleCount n)).bind
                      (L.toRPACLearner n)) h).toReal * 1 :=
                    Finset.sum_le_sum fun h _ =>
                      mul_le_mul_of_nonneg_left (trueError_le_one _ _ _) ENNReal.toReal_nonneg
                _ = 1 := by simp_rw [mul_one]; exact Cslib.Probability.PMF.sum_toReal _
          _ = 1 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    obtain ⟨advice, hadvice, hadv_lb⟩ :=
      lem_PRFF_to_hardness_of_learning family L D (fun n => if n ≥ N then 13 / 30 else 1) hlearn_all
    have hneg := hPRF.secure (prffDistinguisher L) (isOraclePPT_prffDistinguisher L) advice hadvice
    have hconst : ¬ Negligible (fun _ : ℕ => (1 / 24 : ℝ≥0)) :=
      not_negligible_const (by norm_num)
    apply hconst
    refine negligible_of_eventually_le hneg ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hlb := hadv_lb n hn1
    simp only [hn, ↓reduceIte] at hlb
    have hbig : q_big.eval (n : ℝ) < ((H n).card : ℝ) := hN₁ n hnN₁
    have hHpos : 0 < (H n).card := by
      have hq : (0 : ℝ) < q_big.eval (n : ℝ) := by
        dsimp only [q_big]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X]
        positivity
      exact Nat.cast_pos.mp (hq.trans hbig)
    have hHne : (H n).Nonempty := Finset.card_pos.mp hHpos
    have hDn : D n = PMF.uniformOfFinset (H n) hHne := by simp [D, hHne]
    have hα_le : ((PMF.iid (D n) (L.sampleCount n + 1)).toOuterMeasure
        {xs | ∃ i : Fin (L.sampleCount n), xs i.castSucc = xs (Fin.last _)}).toReal ≤ 1 / 24 := by
      rw [hDn]
      refine (collisionProb_uniformOfFinset_le hHne).trans ?_
      rw [div_le_iff₀ (by exact_mod_cast hHpos)]
      have hm_le : (L.sampleCount n : ℝ) ≤ (C_m : ℝ) * ((n : ℝ) + 1) ^ d_m := by
        exact_mod_cast hC_m n
      have hq_ge : 24 * (L.sampleCount n : ℝ) < ((H n).card : ℝ) := by
        have h1 : 24 * (C_m : ℝ) * ((n : ℝ) + 1) ^ d_m < ((H n).card : ℝ) := by
          dsimp only [q_big] at hbig
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X] at hbig
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) d_m]
        linarith
      linarith
    rw [← NNReal.coe_le_coe]
    have h1 : (1 / 24 : ℝ) ≤
        (Game.advantage (prfRealGameWithAdvice family (prffDistinguisher L) advice n).eval
          (prfIdealGameWithAdvice (prffDistinguisher L) advice n).eval : ℝ) := by linarith
    exact le_trans (by norm_num) h1

/-! ### Explicit Rejection-Sampling Circuit and Section 6.4 (`Hardness.tex:340-351`) -/

/-- Recursive `R`-trial rejection sampler: given `R` independent `n`-bit blocks, return the first
block belonging to `H`, or fallback `xStar` if none does. -/
def rejectionSamplerFn (n : ℕ) (H : Finset (BitString n)) (xStar : BitString n) :
    ∀ R : ℕ, BitString (R * n) → BitString n
  | 0, _ => xStar
  | R + 1, y =>
    let x0 : BitString n := fun j => y ⟨j.1, by rw [Nat.succ_mul]; omega⟩
    let rest : BitString (R * n) := fun j => y ⟨n + j.1, by rw [Nat.succ_mul]; omega⟩
    if x0 ∈ H then x0 else rejectionSamplerFn n H xStar R rest

private theorem synthesis_of_program_comp {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n k : ℕ} {s : Set ((Fin n → U) → U)} (args : Fin k → (Fin n → U) → U)
    (hargs : ∀ i, args i ∈ s) :
    ∀ {g : ℕ} (p : Program σ k g),
      Synthesis I s (Set.range fun w : Wire k g => fun x => p.trace I (fun i => args i x) w) g
  | _, .empty => Synthesis.of_subset (by
      rintro _ ⟨w, rfl⟩
      rcases w with i | j
      · exact hargs i
      · exact Fin.elim0 j)
  | _, .gate p line => by
      have ih := synthesis_of_program_comp (I := I) args hargs p
      have hg : Synthesis I
          (s ∪ Set.range fun w : Wire k _ => fun x => p.trace I (fun i => args i x) w)
          {fun x => I line.op (fun i => p.trace I (fun j => args j x) (line.wires i))} 1 :=
        Synthesis.gate line.op (fun i x => p.trace I (fun j => args j x) (line.wires i))
          (fun i => Or.inr ⟨line.wires i, rfl⟩)
      refine (ih.comp hg).mono Set.Subset.rfl ?_ le_rfl
      rintro _ ⟨w, rfl⟩
      rcases w with i | j
      · exact Or.inl ⟨.input i, funext fun x =>
          (Program.trace_gate_castSucc p line I _ (.input i)).symm⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact Or.inr (Set.mem_singleton_iff.mpr (funext fun x => by
            simp [Program.trace, Program.eval_gate_last, Line.eval]; rfl))
        · exact Or.inl ⟨.gate j', funext fun x =>
            (Program.trace_gate_castSucc p line I _ (.gate j')).symm⟩

private theorem synthesis_of_circuit_comp {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n k m : ℕ} {s : Set ((Fin n → U) → U)} (c : Circuit σ k m)
    (args : Fin k → (Fin n → U) → U) (hargs : ∀ i, args i ∈ s) :
    Synthesis I s (Set.range fun j : Fin m => fun x => c.eval I (fun i => args i x) j) c.size :=
  (synthesis_of_program_comp args hargs c.program).mono Set.Subset.rfl
    (by rintro _ ⟨j, rfl⟩; exact ⟨c.outputs j, rfl⟩) le_rfl

private theorem synthesis_mux_comp {n : ℕ} {s : Set (BooleanFunction n)}
    {cond f g : BooleanFunction n} (hc : cond ∈ s) (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => if cond x then f x else g x} 4 := by
  have h1 := ((Synthesis.of_mem hc).and (Synthesis.of_mem hf)).or
    ((Synthesis.of_mem hc).not.and (Synthesis.of_mem hg))
  have heq : (fun x => (cond x && f x) || (!cond x && g x)) =
      (fun x => if cond x then f x else g x) := by
    funext x; cases cond x <;> simp
  exact heq ▸ h1.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Auxiliary block-indexed rejection sampler over `R` blocks of `n` bits. -/
private def rejectionMux (n : ℕ) (H : Finset (BitString n)) (xStar : BitString n) :
    ∀ {R : ℕ}, (Fin R → BitString n) → BitString n
  | 0, _ => xStar
  | _ + 1, xs => if xs 0 ∈ H then xs 0 else rejectionMux n H xStar (fun i => xs i.succ)

private theorem rejectionMux_eq_rejectionSamplerFn (n : ℕ) (H : Finset (BitString n))
    (xStar : BitString n) :
    ∀ (R : ℕ) (y : BitString (R * n)),
      rejectionMux n H xStar (fun i : Fin R => fun j : Fin n => y ⟨i.1 * n + j.1, by
        have hi : i.1 + 1 ≤ R := i.2
        have hmul : (i.1 + 1) * n ≤ R * n := Nat.mul_le_mul_right n hi
        have : i.1 * n + n = (i.1 + 1) * n := by ring
        omega⟩) = rejectionSamplerFn n H xStar R y
  | 0, _ => rfl
  | R + 1, y => by
    simp only [rejectionMux, rejectionSamplerFn, Fin.val_zero, zero_mul, zero_add]
    split_ifs with h
    · rfl
    · have hih := rejectionMux_eq_rejectionSamplerFn n H xStar R
        (fun j : Fin (R * n) => y ⟨n + j.1, by rw [Nat.succ_mul]; omega⟩)
      rw [← hih]
      congr 1
      funext i j
      congr 1
      ext
      simp only [Fin.val_succ]
      ring

/-- Circuit complexity of `rejectionSamplerFn`: at most `R * (S_H + 4 * n) + 2` De Morgan gates
when membership in `H` has a circuit of size `S_H`. -/
theorem complexity_rejectionSamplerFn_le (n : ℕ) (H : Finset (BitString n))
    (xStar : BitString n) (R : ℕ) :
    complexity Boolean.interpretation (rejectionSamplerFn n H xStar R) ≤
      R * (complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H)) +
        4 * n) + 2 := by
  let S_H := complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H))
  obtain ⟨c_H, hc_H, hc_H_sz⟩ :=
    exists_computes_size_eq_complexity (I := Boolean.interpretation)
      (f := single fun x : BitString n => decide (x ∈ H))
  have hgen : ∀ {W : ℕ} (r : ℕ) {s : Set (BooleanFunction W)}
      (hfalse : (fun _ => false) ∈ s) (htrue : (fun _ => true) ∈ s)
      (xs : Fin r → BitString W → BitString n)
      (hxs : ∀ i j, (fun y => xs i y j) ∈ s),
      Synthesis Boolean.interpretation s
        (Set.range fun j : Fin n => fun y : BitString W =>
          rejectionMux n H xStar (fun i => xs i y) j)
        (r * (S_H + 4 * n)) := by
    intro W r
    induction r with
    | zero =>
      intro s hfalse htrue _ _
      rw [zero_mul]
      refine Synthesis.of_subset ?_
      rintro _ ⟨j, rfl⟩
      simp only [rejectionMux]
      cases xStar j
      · exact hfalse
      · exact htrue
    | succ r ih =>
      intro s hfalse htrue xs hxs
      -- Step 1: synthesize `b0(y) = decide (xs 0 y ∈ H)` in `S_H` gates.
      have hb0 : Synthesis Boolean.interpretation s
          {fun y : BitString W => decide (xs 0 y ∈ H)} S_H := by
        have hsyn := synthesis_of_circuit_comp (I := Boolean.interpretation) (s := s) c_H
          (fun j y => xs 0 y j) (fun j => hxs 0 j)
        rw [hc_H_sz] at hsyn
        refine hsyn.mono Set.Subset.rfl ?_ le_rfl
        rintro _ rfl
        exact ⟨0, funext fun y => congrFun (hc_H (xs 0 y)) 0⟩
      set s1 := s ∪ {fun y : BitString W => decide (xs 0 y ∈ H)}
      -- Step 2: synthesize recursive call on `xs ∘ Fin.succ` in `r * (S_H + 4 * n)` gates.
      have hrec := ih (s := s1) (Or.inl hfalse) (Or.inl htrue) (fun i => xs i.succ)
        (fun i j => Or.inl (hxs i.succ j))
      set s2 := s1 ∪ Set.range fun j : Fin n => fun y : BitString W =>
        rejectionMux n H xStar (fun i => xs i.succ y) j
      -- Step 3: `n` muxes choosing `xs 0 y j` if `xs 0 y ∈ H` else `rec y j` (`4 * n` gates).
      have hmux : Synthesis Boolean.interpretation s2
          (Set.range fun j : Fin n => fun y : BitString W =>
            rejectionMux n H xStar (fun i => xs i y) j)
          (4 * n) := by
        simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
          (fun j : Fin n => fun y : BitString W => rejectionMux n H xStar (fun i => xs i y) j)
          (fun _ => 4) fun j => by
            have hm := synthesis_mux_comp (s := s2)
              (Or.inl (Or.inr rfl))
              (Or.inl (Or.inl (hxs 0 j)))
              (Or.inr ⟨j, rfl⟩)
            have heq : (fun y : BitString W =>
                if decide (xs 0 y ∈ H) then xs 0 y j
                else rejectionMux n H xStar (fun i => xs i.succ y) j) =
                (fun y : BitString W => rejectionMux n H xStar (fun i => xs i y) j) := by
              funext y; by_cases hx : xs 0 y ∈ H <;> simp [rejectionMux, hx]
            exact heq ▸ hm
      have h12 := hb0.comp hrec
      have h123 := h12.trans (hmux.mono
        (by rintro f hf; dsimp only [s2, s1] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
        Set.Subset.rfl le_rfl)
      exact h123.mono Set.Subset.rfl Set.Subset.rfl (le_of_eq (by ring))
  have hconst := (Synthesis.const (s := inputs (R * n)) false).union (Synthesis.const true)
  have hmain := hgen R (s := inputs (R * n) ∪ ({fun _ => false} ∪ {fun _ => true}))
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (fun i y j => y ⟨i.1 * n + j.1, by
      have hi : i.1 + 1 ≤ R := i.2
      have hmul : (i.1 + 1) * n ≤ R * n := Nat.mul_le_mul_right n hi
      have : i.1 * n + n = (i.1 + 1) * n := by ring
      omega⟩)
    (fun i j => Or.inl ⟨⟨i.1 * n + j.1, _⟩, rfl⟩)
  have hfull : Synthesis Boolean.interpretation (inputs (R * n))
      (Set.range fun j => fun y => rejectionSamplerFn n H xStar R y j) (R * (S_H + 4 * n) + 2) := by
    refine (hconst.trans hmain).mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨j, rfl⟩
    exact ⟨j, funext fun y => by dsimp only; rw [rejectionMux_eq_rejectionSamplerFn]⟩
  obtain ⟨c, hc, hsz⟩ := hfull.exists_circuit_outputs
  exact (complexity_le_of_computes c hc).trans hsz

/-- Exact output distribution of `rejectionSamplerFn` on uniform input bits:
`(1 - q^R) * Unif(H) + q^R * δ_{xStar}`, where `q = 1 - |H| / 2^n`. -/
theorem rejectionSamplerDist_apply {n : ℕ} {H : Finset (BitString n)} (hHne : H.Nonempty)
    {xStar : BitString n} (R : ℕ) (z : BitString n) :
    (((PMF.uniformOfFintype (BitString (R * n))).map (rejectionSamplerFn n H xStar R)) z).toReal =
      (1 - (1 - (H.card : ℝ) / (2 : ℝ) ^ n) ^ R) * (PMF.uniformOfFinset H hHne z).toReal +
        (1 - (H.card : ℝ) / (2 : ℝ) ^ n) ^ R * (PMF.pure xStar z).toReal := by
  classical
  let p : ℝ := (H.card : ℝ) / (2 : ℝ) ^ n
  let q : ℝ := 1 - p
  induction R with
  | zero =>
    have hmap : (PMF.uniformOfFintype (BitString (0 * n))).map
        (rejectionSamplerFn n H xStar 0) = PMF.pure xStar :=
      PMF.map_const (PMF.uniformOfFintype (BitString (0 * n))) xStar
    rw [hmap]
    simp
  | succ R ih =>
    -- Split `BitString ((R + 1) * n) ≃ BitString n × BitString (R * n)`.
    let split : BitString ((R + 1) * n) ≃ BitString n × BitString (R * n) :=
      { toFun := fun y =>
          (fun j => y ⟨j.1, by rw [Nat.succ_mul]; omega⟩,
           fun j => y ⟨n + j.1, by rw [Nat.succ_mul]; omega⟩)
        invFun := fun pair i =>
          if h : i.1 < n then pair.1 ⟨i.1, h⟩
          else pair.2 ⟨i.1 - n, by
            have hmul : (R + 1) * n = R * n + n := Nat.succ_mul R n
            have hi := i.2
            omega⟩
        left_inv := fun y => by
          funext i
          by_cases h : i.1 < n
          · simp [h]
          · simp [h, show n + (i.1 - n) = i.1 by omega]
        right_inv := fun ⟨x0, rest⟩ => by
          ext j
          · simp [j.2]
          · have hge : ¬ (n + j.1 < n) := by omega
            simp [hge] }
    have hcomp : rejectionSamplerFn n H xStar (R + 1) =
        (fun pair : BitString n × BitString (R * n) =>
          if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2) ∘ split := by
      funext y; rfl
    rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv split,
      ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    have hsplit_sum : ∑ x0 : BitString n,
        (PMF.uniformOfFintype (BitString n) x0 *
          ((PMF.uniformOfFintype (BitString (R * n))).map (x0, ·)).map
            (fun pair => if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2)
            z).toReal =
        p * (PMF.uniformOfFinset H hHne z).toReal +
          q * (((PMF.uniformOfFintype (BitString (R * n))).map
            (rejectionSamplerFn n H xStar R)) z).toReal := by
      rw [← Finset.sum_add_sum_compl H]
      have h1 : ∑ x0 ∈ H,
          (PMF.uniformOfFintype (BitString n) x0 *
            ((PMF.uniformOfFintype (BitString (R * n))).map (x0, ·)).map
              (fun pair => if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2)
              z).toReal = p * (PMF.uniformOfFinset H hHne z).toReal := by
        have hterm : ∀ x0 ∈ H,
            (PMF.uniformOfFintype (BitString n) x0 *
              ((PMF.uniformOfFintype (BitString (R * n))).map (x0, ·)).map
                (fun pair => if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2)
                z).toReal =
            (1 / (2 : ℝ) ^ n) * (if z = x0 then 1 else 0) := fun x0 hx0 => by
          rw [ENNReal.toReal_mul, PMF.map_comp]
          have hconst : ((fun pair : BitString n × BitString (R * n) =>
              if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2) ∘ (x0, ·)) =
              Function.const _ x0 := by
            funext rest; simp [hx0]
          rw [hconst, PMF.map_const, PMF.uniformOfFintype_apply, PMF.pure_apply]
          simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            ENNReal.toReal_inv, one_div]
          by_cases hzx : z = x0 <;> simp [hzx]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hsum_ind : ∑ x0 ∈ H, (if z = x0 then (1 : ℝ) else 0) = if z ∈ H then 1 else 0 := by
          by_cases hz : z ∈ H
          · rw [ite_eq_left hz, Finset.sum_eq_single z (fun y _ hy => ite_eq_right (Ne.symm hy))
              (fun h => (h hz).elim), ite_eq_left rfl]
          · rw [ite_eq_right hz]
            exact Finset.sum_eq_zero fun y hy => ite_eq_right (by rintro rfl; exact hz hy)
        rw [hsum_ind]
        dsimp only [p]
        by_cases hz : z ∈ H
        · simp only [hz, ↓reduceIte, PMF.uniformOfFinset_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
          have hHpos : (H.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hHne).ne'
          field_simp [hHpos]
        · simp [hz, PMF.uniformOfFinset_apply]
      have h2 : ∑ x0 ∈ Hᶜ,
          (PMF.uniformOfFintype (BitString n) x0 *
            ((PMF.uniformOfFintype (BitString (R * n))).map (x0, ·)).map
              (fun pair => if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2)
              z).toReal =
          q * (((PMF.uniformOfFintype (BitString (R * n))).map
            (rejectionSamplerFn n H xStar R)) z).toReal := by
        have hterm : ∀ x0 ∈ Hᶜ,
            (PMF.uniformOfFintype (BitString n) x0 *
              ((PMF.uniformOfFintype (BitString (R * n))).map (x0, ·)).map
                (fun pair => if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2)
                z).toReal =
            (1 / (2 : ℝ) ^ n) *
              (((PMF.uniformOfFintype (BitString (R * n))).map
                (rejectionSamplerFn n H xStar R)) z).toReal := fun x0 hx0 => by
          have hnot : x0 ∉ H := Finset.mem_compl.mp hx0
          rw [ENNReal.toReal_mul, PMF.map_comp]
          have hfn : ((fun pair : BitString n × BitString (R * n) =>
              if pair.1 ∈ H then pair.1 else rejectionSamplerFn n H xStar R pair.2) ∘ (x0, ·)) =
              rejectionSamplerFn n H xStar R := by
            funext rest; simp [hnot]
          rw [hfn, PMF.uniformOfFintype_apply]
          simp [BitString, one_div]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        congr 1
        have hcompl_card : (Hᶜ.card : ℝ) = (2 : ℝ) ^ n - (H.card : ℝ) := by
          have hadd := Finset.card_add_card_compl H
          have hcard_u : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
          rw [hcard_u] at hadd
          have : (H.card : ℝ) + (Hᶜ.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hadd
          linarith
        rw [hcompl_card]
        dsimp only [q, p]
        field_simp
      rw [h1, h2]
    rw [hsplit_sum, ih]
    dsimp only [q, p]
    ring

/-- Collision probability bound for the rejection-sampling distribution:
`Pr_{x_1,...,x_{m+1} ~ D}[x_{m+1} ∈ {x_1,...,x_m}] ≤ m / |H| + (1 - |H|/2^n)^R`. -/
theorem collisionProb_rejectionSampler_le {n m R : ℕ} {H : Finset (BitString n)}
    (hHne : H.Nonempty) (xStar : BitString n) :
    let D := (PMF.uniformOfFintype (BitString (R * n))).map (rejectionSamplerFn n H xStar R)
    ((PMF.iid D (m + 1)).toOuterMeasure
      {xs | ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)}).toReal ≤
      (m : ℝ) / (H.card : ℝ) + (1 - (H.card : ℝ) / (2 : ℝ) ^ n) ^ R := by
  classical
  intro D
  let q : ℝ := 1 - (H.card : ℝ) / (2 : ℝ) ^ n
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    have hle : (H.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have : H.card ≤ Fintype.card (BitString n) := Finset.card_le_univ H
      simpa [BitString] using (Nat.cast_le (α := ℝ)).mpr this
    have : (H.card : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr hle
    linarith
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    have : (0 : ℝ) ≤ (H.card : ℝ) / (2 : ℝ) ^ n := by positivity
    linarith
  have h1mq_le : 1 - q ^ R ≤ 1 := by linarith [pow_nonneg hq0 R]
  have h1mq_nn : 0 ≤ 1 - q ^ R := by linarith [pow_le_one₀ hq0 hq1 (n := R)]
  let e : (Fin (m + 1) → BitString n) ≃ BitString n × (Fin m → BitString n) :=
    { toFun := fun xs => (xs (Fin.last m), fun i => xs i.castSucc)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun xs => by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc]
      right_inv := fun p => Prod.ext (by simp [Fin.snoc]) (funext fun i => by simp [Fin.snoc]) }
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ =>
      ne_top_of_le_ne_top (PMF.apply_ne_top _ x) (Set.indicator_le_self _ _ x))]
  have hbij := Fintype.sum_equiv e
    (fun xs => ({ys : Fin (m + 1) → BitString n |
      ∃ i : Fin m, ys i.castSucc = ys (Fin.last m)}.indicator (PMF.iid D (m + 1)) xs).toReal)
    (fun p : BitString n × (Fin m → BitString n) =>
      (PMF.iid D m p.2).toReal *
        (if p.1 ∈ Finset.univ.image p.2 then (D p.1).toReal else 0))
    (fun xs => by
      have hcond : (∃ i : Fin m, xs i.castSucc = xs (Fin.last m)) ↔
          xs (Fin.last m) ∈ Finset.univ.image (fun i : Fin m => xs i.castSucc) := by
        simp [Finset.mem_image]
      have hmu : (PMF.iid D (m + 1) xs).toReal =
          (PMF.iid D m (fun i : Fin m => xs i.castSucc)).toReal * (D (xs (Fin.last m))).toReal := by
        simp only [Cslib.Probability.PMF.iid_apply, Fin.prod_univ_castSucc, ENNReal.toReal_mul]
      by_cases hc : ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)
      · have hc' := hcond.mp hc
        have hmem : xs ∈ {ys : Fin (m + 1) → BitString n |
            ∃ i : Fin m, ys i.castSucc = ys (Fin.last m)} := hc
        simp only [Set.indicator_of_mem hmem, e, Equiv.coe_fn_mk]
        rw [hmu, ite_eq_left hc']
      · have hc' : xs (Fin.last m) ∉ Finset.univ.image (fun i : Fin m => xs i.castSucc) :=
          fun h => hc (hcond.mpr h)
        have hnotmem : xs ∉ {ys : Fin (m + 1) → BitString n |
            ∃ i : Fin m, ys i.castSucc = ys (Fin.last m)} := hc
        simp only [Set.indicator_of_notMem hnotmem, ENNReal.toReal_zero, e, Equiv.coe_fn_mk,
          ite_eq_right hc', mul_zero])
  rw [hbij, Fintype.sum_prod_type_right]
  calc ∑ ys : Fin m → BitString n, ∑ x : BitString n,
        (PMF.iid D m ys).toReal * (if x ∈ Finset.univ.image ys then (D x).toReal else 0)
      ≤ ∑ ys : Fin m → BitString n,
          (PMF.iid D m ys).toReal * ((m : ℝ) / (H.card : ℝ) + q ^ R) := by
        refine Finset.sum_le_sum fun ys _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        dsimp only [D]
        simp_rw [rejectionSamplerDist_apply hHne R]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hU : ∑ x ∈ Finset.univ.image ys, (PMF.uniformOfFinset H hHne x).toReal ≤
            (m : ℝ) / (H.card : ℝ) := by
          calc ∑ x ∈ Finset.univ.image ys, (PMF.uniformOfFinset H hHne x).toReal
              ≤ ∑ _x ∈ Finset.univ.image ys, (1 / (H.card : ℝ)) := by
                refine Finset.sum_le_sum fun x _ => ?_
                by_cases hx : x ∈ H
                · simp [PMF.uniformOfFinset_apply, hx]
                · simp only [PMF.uniformOfFinset_apply, hx, ↓reduceIte, ENNReal.toReal_zero]
                  positivity
            _ = ((Finset.univ.image ys).card : ℝ) * (1 / (H.card : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * (1 / (H.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_image_le.trans (by simp) :
                  (Finset.univ.image ys).card ≤ m)
            _ = (m : ℝ) / (H.card : ℝ) := by ring
        have hP : ∑ x ∈ Finset.univ.image ys, (PMF.pure xStar x).toReal ≤ 1 := by
          calc ∑ x ∈ Finset.univ.image ys, (PMF.pure xStar x).toReal
              ≤ ∑ x : BitString n, (PMF.pure xStar x).toReal :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
            _ = 1 := Cslib.Probability.PMF.sum_toReal _
        have h1 : (1 - q ^ R) * ∑ x ∈ Finset.univ.image ys, (PMF.uniformOfFinset H hHne x).toReal ≤
            (m : ℝ) / (H.card : ℝ) := by
          calc (1 - q ^ R) * ∑ x ∈ Finset.univ.image ys, (PMF.uniformOfFinset H hHne x).toReal
              ≤ 1 * ((m : ℝ) / (H.card : ℝ)) :=
                mul_le_mul h1mq_le hU
                  (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) zero_le_one
            _ = (m : ℝ) / (H.card : ℝ) := one_mul _
        have h2 : q ^ R * ∑ x ∈ Finset.univ.image ys, (PMF.pure xStar x).toReal ≤ q ^ R := by
          calc q ^ R * ∑ x ∈ Finset.univ.image ys, (PMF.pure xStar x).toReal
              ≤ q ^ R * 1 := mul_le_mul_of_nonneg_left hP (pow_nonneg hq0 R)
            _ = q ^ R := mul_one _
        linarith
    _ = (m : ℝ) / (H.card : ℝ) + q ^ R := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Theorem `thm:computational analogue of separations within samplable PAC formal`**
(`Hardness.tex:340-351`): assuming nonuniform one-way functions exist, for any polynomially bounded
size schedule `t(n) ≥ n` and inverse-polynomial density schedule `δ(n) ∈ [2^{-n}, 1/4]`, there
exists a concept class `C` of polynomial-size circuits and a universal constant `C_rej` such that:
1. There is a size-`O(t(n) * n * log^2(t(n) + 2) / δ(n))` distribution family `D` over which no
   `PolyTimePACLearner` learns `C n` to PAC error `≤ 1 / 10` for all sufficiently large `n`.
2. For every `n ≥ 1`, every `n ≤ s ≤ t n`, and every `ε ≥ 4 * δ n`, the memorization learner
   learns `C n` to error `ε` over every size-`s` distribution using
   `O(t(n) * log(t(n) + 2) / ε^2)` samples (and circuit size polynomial in `t(n)` and `1 / ε`). -/
theorem thm_computational_analogue_separations_within_samplable_PAC_formal
    (hOWF : ∃ f : List Bool → List Bool, NonuniformOneWay f)
    {t : ℕ → ℕ} (ht_ge : ∀ n, n ≤ t n) (ht_poly : PolynomiallyBounded t)
    {δ : ℕ → ℝ} (hδ_lo : ∀ (n : ℕ), 1 ≤ n → 6 * (2 : ℝ) ^ (-(n : ℤ)) ≤ δ n)
    (hδ_hi : ∀ (n : ℕ), 1 ≤ n → δ n ≤ 1 / 4)
    (hδ_inv_poly : PolynomiallyBounded fun n => ⌈(δ n)⁻¹⌉₊) :
    ∃ (C : ∀ n, ConceptClass (BitString n) Bool) (p_C : Polynomial ℕ) (C_rej : ℕ),
      (∀ n ≥ 1, ∀ f ∈ C n, complexity Boolean.interpretation (single f) ≤ p_C.eval n) ∧
      (∃ D : ∀ n, PMF (BitString n),
        (∀ n ≥ 1, IsSizeSDistribution n
          (C_rej * ⌈24 / δ n⌉₊ * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2 + n) + 2) (D n)) ∧
        ∀ (L : PolyTimePACLearner),
          ¬ (∃ N : ℕ, ∀ n ≥ N, PACLearnsOver (L.toRPACLearner n) (C n) (D n) (1 / 10))) ∧
      (∀ n ≥ 1, ∀ s : ℕ, n ≤ s → s ≤ t n → ∀ ε : ℝ, 4 * δ n ≤ ε →
        let k := ⌈1400 * (s : ℝ) * Real.log ((s : ℝ) + 2) / (ε / 6)⌉₊
        let m := max 1 ⌈(k : ℝ) / (ε / 6)⌉₊
        PACLearnsSizeS (detToRPACLearner (memorizeLearner n m)) (C n) s ε) := by
  classical
  obtain ⟨f_owf, hf_owf⟩ := hOWF
  obtain ⟨family, hPRF⟩ := exists_nonuniformPRF_of_nonuniformOneWay hf_owf
  obtain ⟨p_prf, hp_prf⟩ := exists_poly_circuit_of_nonuniformPRF hPRF
  obtain ⟨C_circ, hC_circ_pos, hPRG⟩ := lem_PRG_evasive_formal
  let δ' : ℕ → ℝ := fun n => δ n / 6
  have hδ'_lo : ∀ (n : ℕ), 1 ≤ n → (2 : ℝ) ^ (-(n : ℤ)) ≤ δ' n := fun n hn => by
    dsimp only [δ']; linarith [hδ_lo n hn]
  have hδ'_hi : ∀ (n : ℕ), 1 ≤ n → δ' n ≤ 1 := fun n hn => by
    dsimp only [δ']; linarith [hδ_hi n hn]
  -- Choose `H n` for `n ≥ 1` via `lem_PRG_evasive_formal` with `(t n, δ' n)`.
  let H : ∀ n, Finset (BitString n) := fun n =>
    if h : 1 ≤ n then
      Classical.choose (hPRG h (ht_ge n) (hδ'_lo n h) (hδ'_hi n h))
    else ∅
  have hH_spec : ∀ n (hn : 1 ≤ n),
      IsDeltaDense n (δ' n) (H n) ∧
      (complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H n)) : ℝ) ≤
        (C_circ : ℝ) * (t n : ℝ) * (n : ℝ) * (Real.log ((t n : ℝ) + 2)) ^ 2 ∧
      ∀ s : ℕ, n ≤ s → s ≤ t n → ∀ ε : ℝ, 4 * δ' n ≤ ε →
        EpsKEvades n (H n) ε ⌈1400 * (s : ℝ) * Real.log ((s : ℝ) + 2) / ε⌉₊ s := by
    intro n hn
    simpa [H, hn] using Classical.choose_spec (hPRG hn (ht_ge n) (hδ'_lo n hn) (hδ'_hi n hn))
  let C : ∀ n, ConceptClass (BitString n) Bool := fun n =>
    restrictClass (H n)
      {g : BooleanFunction n | ∃ s : BitString n, g = fun x =>
        (family (List.ofFn s) (List.ofFn x)).headD false}
  -- Polynomial bound on circuit size of `C n`.
  obtain ⟨C_t, d_t, hC_t⟩ := polynomiallyBounded_iff_le.mp ht_poly
  let p_H_bound : Polynomial ℕ :=
    Polynomial.C (16 * C_circ * (C_t + 1) ^ 3 + 4) * (Polynomial.X + Polynomial.C 2) ^ (3 * d_t + 4)
  have hcomp_H_nat : ∀ n ≥ 1,
      complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H n)) ≤
        C_circ * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2) := by
    intro n hn
    have hle := (hH_spec n hn).2.1
    have hlog_le : Real.log ((t n : ℝ) + 2) ≤ (Nat.clog 2 (t n + 2) : ℝ) + 1 := by
      have h2pow : ((t n : ℝ) + 2) ≤ (2 : ℝ) ^ Nat.clog 2 (t n + 2) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) (t n + 2)
      calc Real.log ((t n : ℝ) + 2)
          ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (t n + 2)) :=
            Real.log_le_log (by positivity) h2pow
        _ = (Nat.clog 2 (t n + 2) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ (Nat.clog 2 (t n + 2) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left
              (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
              (Nat.cast_nonneg _)
        _ ≤ (Nat.clog 2 (t n + 2) : ℝ) + 1 := by linarith
    have hlog_nn : 0 ≤ Real.log ((t n : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast hn.trans (ht_ge n)
      exact Real.log_nonneg (by linarith)
    have hsq : (Real.log ((t n : ℝ) + 2)) ^ 2 ≤ ((Nat.clog 2 (t n + 2) + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    have hbound : (complexity Boolean.interpretation
        (single fun x : BitString n => decide (x ∈ H n)) : ℝ) ≤
        ((C_circ * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2) : ℕ) : ℝ) := by
      refine hle.trans ?_
      push_cast
      have h1 : (C_circ : ℝ) * (t n : ℝ) * (n : ℝ) * (Real.log ((t n : ℝ) + 2)) ^ 2 ≤
          (C_circ : ℝ) * (t n : ℝ) * (n : ℝ) * ((Nat.clog 2 (t n + 2) : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by simpa using hsq) (by positivity)
      linarith
    exact_mod_cast hbound
  have hcomp_H_poly : ∀ n ≥ 1,
      complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H n)) ≤
        p_H_bound.eval n := by
    intro n hn
    refine (hcomp_H_nat n hn).trans ?_
    have htn : t n ≤ (C_t + 1) * (n + 2) ^ d_t :=
      (hC_t n).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) _))
    have hclog_le : Nat.clog 2 (t n + 2) + 1 ≤ (C_t + 1) * (n + 2) ^ d_t + 3 := by
      have h1 : Nat.clog 2 (t n + 2) ≤ t n + 2 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
      omega
    have hclog_le2 : Nat.clog 2 (t n + 2) + 1 ≤ 4 * (C_t + 1) * (n + 2) ^ d_t := by
      have hpow : 1 ≤ (n + 2) ^ d_t := Nat.one_le_pow _ _ (by omega)
      have hprod : 1 ≤ (C_t + 1) * (n + 2) ^ d_t := by nlinarith
      have hassoc : 4 * (C_t + 1) * (n + 2) ^ d_t = 4 * ((C_t + 1) * (n + 2) ^ d_t) := by ring
      omega
    have hn_le : n ≤ (n + 2) ^ 1 := by simp
    calc C_circ * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2)
        ≤ C_circ * (((C_t + 1) * (n + 2) ^ d_t) * (n + 2) ^ 1 *
            (4 * (C_t + 1) * (n + 2) ^ d_t) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul htn hn_le)
            (Nat.pow_le_pow_left hclog_le2 2))
      _ = 16 * C_circ * (C_t + 1) ^ 3 * (n + 2) ^ (3 * d_t + 1) := by ring
      _ ≤ (16 * C_circ * (C_t + 1) ^ 3 + 4) * (n + 2) ^ (3 * d_t + 4) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
      _ = p_H_bound.eval n := by
          simp [p_H_bound]
  refine ⟨C, p_prf + p_H_bound + Polynomial.C 1, C_circ + 4, ?_, ?_, ?_⟩
  · -- Part 0: circuit size bound for `C n`.
    intro n hn f hf
    obtain ⟨g, ⟨s, rfl⟩, rfl⟩ := mem_restrictClass.mp hf
    have hrew : restrictFn (H n) (fun x => (family (List.ofFn s) (List.ofFn x)).headD false) =
        fun x => (family (List.ofFn s) (List.ofFn x)).headD false && decide (x ∈ H n) := by
      funext x; by_cases hx : x ∈ H n <;> simp [hx]
    rw [hrew, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C]
    have hand_le : complexity Boolean.interpretation
        (single fun y : Fin 2 → Bool => y 0 && y 1) ≤ 1 :=
      ((Synthesis.of_mem (I := Boolean.interpretation) (s := inputs 2)
        (f := fun y : BitString 2 => y 0) ⟨0, rfl⟩).and
        (Synthesis.of_mem (I := Boolean.interpretation) (s := inputs 2)
          (f := fun y : BitString 2 => y 1) ⟨1, rfl⟩)).complexity_le
    calc complexity Boolean.interpretation
          (single fun x => (family (List.ofFn s) (List.ofFn x)).headD false && decide (x ∈ H n))
        ≤ complexity Boolean.interpretation
            (single fun x => (family (List.ofFn s) (List.ofFn x)).headD false) +
          complexity Boolean.interpretation (single fun x => decide (x ∈ H n)) +
          complexity Boolean.interpretation (single fun y : Fin 2 → Bool => y 0 && y 1) :=
          complexity_single_binary_le (· && ·) _ _
      _ ≤ p_prf.eval n + p_H_bound.eval n + 1 :=
          Nat.add_le_add (Nat.add_le_add (hp_prf n s) (hcomp_H_poly n hn)) hand_le
  · -- Part 1: rejection-sampling distribution `D n` of size `O(t n log^2 t / δ)` is hard for
    -- polytime.
    have hHne_all : ∀ n ≥ 1, (H n).Nonempty := fun n hn => by
      have hd := (isDeltaDense_iff.mp (hH_spec n hn).1)
      have hpos : (0 : ℝ) < δ' n * (2 : ℝ) ^ n := by
        have : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
        have : 0 < δ' n := this.trans_le (hδ'_lo n hn)
        positivity
      exact Finset.card_pos.mp (Nat.cast_pos.mp (hpos.trans_le hd))
    let R_n : ℕ → ℕ := fun n => ⌈24 / δ n⌉₊
    let xStar_n : ∀ n, BitString n := fun n =>
      if h : 1 ≤ n then Classical.choose (hHne_all n h) else fun _ => false
    have hxStar_mem : ∀ n (hn : 1 ≤ n), xStar_n n ∈ H n := fun n hn => by
      simpa [xStar_n, hn] using Classical.choose_spec (hHne_all n hn)
    let D : ∀ n, PMF (BitString n) := fun n =>
      (PMF.uniformOfFintype (BitString (R_n n * n))).map
        (rejectionSamplerFn n (H n) (xStar_n n) (R_n n))
    refine ⟨D, ?_, ?_⟩
    · -- Size bound of `D n`.
      intro n hn
      obtain ⟨G, hG_comp, hG_sz⟩ := exists_computes_size_eq_complexity
        (I := Boolean.interpretation) (f := rejectionSamplerFn n (H n) (xStar_n n) (R_n n))
      refine ⟨R_n n * n, G, ?_, ?_⟩
      · rw [hG_sz]
        refine (complexity_rejectionSamplerFn_le n (H n) (xStar_n n) (R_n n)).trans ?_
        have hch := hcomp_H_nat n hn
        have h1 : complexity Boolean.interpretation
            (single fun x : BitString n => decide (x ∈ H n)) + 4 * n ≤
            (C_circ + 4) * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2 + n) := by
          have hexp : (C_circ + 4) * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2 + n) =
              C_circ * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2) + 4 * n +
                (4 * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2) + C_circ * n) := by ring
          omega
        have h2 := Nat.mul_le_mul_left (R_n n) h1
        have : R_n n * ((C_circ + 4) * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2 + n)) =
            (C_circ + 4) * R_n n * (t n * n * (Nat.clog 2 (t n + 2) + 1) ^ 2 + n) := by ring
        exact (Nat.add_le_add_right h2 2).trans (by rw [this])
      · rw [circuitDistribution_eq_map]
        congr 1
        funext y
        exact hG_comp y
    · -- Hardness of learning `C n` over `D n` for any `PolyTimePACLearner L`.
      intro L ⟨N₀, hN₀⟩
      have hpb_m : PolynomiallyBounded L.sampleCount := by
        have hpb_id : PolyBounded id L.sampleCount := by
          convert L.sampleCount_polyTime.polyBounded_length using 1 <;>
            (funext a; simp [encUnary_apply])
        exact hpb_id.polynomiallyBounded
      obtain ⟨C_m, d_m, hC_m⟩ := polynomiallyBounded_iff_le.mp hpb_m
      obtain ⟨C_d, d_d, hC_d⟩ := polynomiallyBounded_iff_le.mp hδ_inv_poly
      -- Since `|H n| ≥ (δ n / 6) * 2^n ≥ 2^n / poly(n)` while `L.sampleCount n ≤ poly(n)`,
      -- eventually `L.sampleCount n / |H n| ≤ 1 / 50`.
      have hev_small : ∃ N₁ : ℕ, ∀ n ≥ N₁,
          (L.sampleCount n : ℝ) / ((H n).card : ℝ) ≤ 1 / 50 := by
        have hlim : Filter.Tendsto
            (fun n : ℕ => ((300 * (C_m + 1) * (C_d + 1) : ℝ) * ((n : ℝ) + 1) ^ (d_m + d_d)) /
              (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
          have h1 := tendsto_pow_const_div_const_pow_of_one_lt (d_m +
            d_d) (by norm_num : (1 : ℝ) < 2)
          have hshift := h1.comp (Filter.tendsto_add_atTop_nat 1)
          have hmul := hshift.const_mul (300 * (C_m + 1) * (C_d + 1) * 2 : ℝ)
          rw [mul_zero] at hmul
          refine hmul.congr fun n => ?_
          simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ]
          field_simp
        rw [Metric.tendsto_atTop] at hlim
        obtain ⟨N₁, hN₁⟩ := hlim (1 / 2) (by norm_num)
        refine ⟨max N₁ 1, fun n hn => ?_⟩
        have hn1 : 1 ≤ n := le_of_max_le_right hn
        have hdist := hN₁ n (le_of_max_le_left hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        have hδ_pos : 0 < δ n :=
          (by positivity : (0 : ℝ) < 6 * (2 : ℝ) ^ (-(n : ℤ))).trans_le (hδ_lo n hn1)
        have hδ_inv_le : (δ n)⁻¹ ≤ (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d := by
          have hc1 : (δ n)⁻¹ ≤ (⌈(δ n)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
          have hc2 : (⌈(δ n)⁻¹⌉₊ : ℝ) ≤ (C_d : ℝ) * ((n : ℝ) + 1) ^ d_d := by
            exact_mod_cast hC_d n
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) d_d]
        have hH_ge : (2 : ℝ) ^ n / (6 * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) ≤
          ((H n).card : ℝ) := by
          have hd := isDeltaDense_iff.mp (hH_spec n hn1).1
          have hinv_ge : 1 / (6 * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) ≤ δ' n := by
            dsimp only [δ']
            have h1 : 1 / ((C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) ≤ δ n := by
              rw [one_div]
              exact (inv_le_comm₀ hδ_pos (by positivity)).mp hδ_inv_le
            have h2 : 1 / (6 * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) =
                (1 / ((C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d)) / 6 := by
              rw [div_div, mul_comm _ (6 : ℝ), mul_assoc]
            linarith
          have := mul_le_mul_of_nonneg_right hinv_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          rw [one_div_mul_eq_div] at this
          exact this.trans hd
        have hHpos : (0 : ℝ) < ((H n).card : ℝ) :=
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ n /
            (6 * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d)).trans_le hH_ge
        rw [div_le_iff₀ hHpos]
        have hm_le : (L.sampleCount n : ℝ) ≤ (C_m + 1 : ℝ) * ((n : ℝ) + 1) ^ d_m := by
          have := (Nat.cast_le (α := ℝ)).mpr (hC_m n)
          push_cast at this
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) d_m]
        have hbd : 300 * ((C_m + 1 : ℝ) * ((n : ℝ) + 1) ^ d_m) *
            ((C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) ≤ (2 : ℝ) ^ n := by
          have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hdist.le
          have heq : 300 * ((C_m + 1 : ℝ) * ((n : ℝ) + 1) ^ d_m) *
              ((C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) =
              300 * (C_m + 1 : ℝ) * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ (d_m + d_d) := by
            rw [pow_add]; ring
          linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
        have hdiv : 50 * (L.sampleCount n : ℝ) ≤
            (2 : ℝ) ^ n / (6 * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) := by
          rw [le_div_iff₀ (by positivity)]
          calc 50 * (L.sampleCount n : ℝ) * (6 * (C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d)
              = 300 * (L.sampleCount n : ℝ) * ((C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) := by ring
            _ ≤ 300 * ((C_m + 1 : ℝ) * ((n : ℝ) + 1) ^ d_m) *
                  ((C_d + 1 : ℝ) * ((n : ℝ) + 1) ^ d_d) := by gcongr
            _ ≤ (2 : ℝ) ^ n := hbd
        linarith
      obtain ⟨N₁, hN₁⟩ := hev_small
      let N := max (max N₀ N₁) 1
      -- Show `D n` is supported inside `H n`, so `f_s` and `restrictFn (H n) f_s` agree on `D n`.
      have hD_supp : ∀ n (hn : 1 ≤ n) (x : BitString n), x ∉ H n → D n x = 0 := by
        intro n hn x hx
        have htr := rejectionSamplerDist_apply (hHne_all n hn) (xStar := xStar_n n) (R_n n) x
        have hzero : (D n x).toReal = 0 := by
          dsimp only [D]
          rw [htr]
          have hU0 : (PMF.uniformOfFinset (H n) (hHne_all n hn) x).toReal = 0 := by
            simp [PMF.uniformOfFinset_apply, hx]
          have hP0 : (PMF.pure (xStar_n n) x).toReal = 0 := by
            have hne : x ≠ xStar_n n := fun heq => hx (heq.symm ▸ hxStar_mem n hn)
            simp [PMF.pure_apply, hne]
          rw [hU0, hP0]; ring
        exact (ENNReal.toReal_eq_zero_iff (D n x)).mp hzero |>.resolve_right (PMF.apply_ne_top _ _)
      have hlearn_all : ∀ n ≥ 1,
          (∑ s : BitString n,
            (PMF.uniformOfFintype (BitString n) s).toReal *
              expectedError (L.toRPACLearner n) (D n)
                (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)) ≤
            if n ≥ N then 13 / 30 else 1 := by
        intro n hn1
        split_ifs with hnN
        · have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
          calc ∑ s : BitString n,
                (PMF.uniformOfFintype (BitString n) s).toReal *
                  expectedError (L.toRPACLearner n) (D n)
                    (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)
              ≤ ∑ s : BitString n,
                  (PMF.uniformOfFintype (BitString n) s).toReal * (13 / 30 : ℝ) := by
                refine Finset.sum_le_sum fun s _ =>
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                let fs : BooleanFunction n :=
                  fun x => (family (List.ofFn s) (List.ofFn x)).headD false
                have hmem : restrictFn (H n) fs ∈ C n := mem_restrictClass.mpr ⟨fs, ⟨s, rfl⟩, rfl⟩
                have hexp_eq : expectedError (L.toRPACLearner n) (D n) fs =
                    expectedError (L.toRPACLearner n) (D n) (restrictFn (H n) fs) := by
                  have hls : labeledSampleDist (D n) fs (L.sampleCount n) =
                      labeledSampleDist (D n) (restrictFn (H n) fs) (L.sampleCount n) := by
                    rw [labeledSampleDist_eq_map, labeledSampleDist_eq_map]
                    refine PMF.map_congr_on_support _ _ _ fun xs hxs => ?_
                    funext i
                    have hxi : xs i ∈ H n := by
                      by_contra hnot
                      rw [PMF.mem_support_iff] at hxs
                      simp only [Cslib.Probability.PMF.iid_apply] at hxs
                      exact hxs (Finset.prod_eq_zero (Finset.mem_univ i) (hD_supp n hn1 _ hnot))
                    simp [hxi]
                  rw [expectedError_eq_sum, expectedError_eq_sum, hls]
                  refine Finset.sum_congr rfl fun h _ => ?_
                  congr 1
                  rw [trueError_eq_sum, trueError_eq_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hx : x ∈ H n
                  · simp [hx]
                  · simp [hD_supp n hn1 x hx]
                rw [hexp_eq]
                linarith [expectedError_le_of_pacLearnsOver (hN₀ n hn0) hmem]
            _ = 13 / 30 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        · calc ∑ s : BitString n,
                (PMF.uniformOfFintype (BitString n) s).toReal *
                  expectedError (L.toRPACLearner n) (D n)
                    (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)
              ≤ ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal * 1 := by
                refine Finset.sum_le_sum fun s _ =>
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                rw [expectedError_eq_sum]
                calc ∑ h : BooleanFunction n,
                      (((labeledSampleDist (D n) _ (L.sampleCount n)).bind
                        (L.toRPACLearner n)) h).toReal * trueError (D n) _ h
                    ≤ ∑ h : BooleanFunction n,
                        (((labeledSampleDist (D n) _ (L.sampleCount n)).bind
                          (L.toRPACLearner n)) h).toReal * 1 :=
                      Finset.sum_le_sum fun h _ =>
                        mul_le_mul_of_nonneg_left (trueError_le_one _ _ _) ENNReal.toReal_nonneg
                  _ = 1 := by simp_rw [mul_one]; exact Cslib.Probability.PMF.sum_toReal _
            _ = 1 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      obtain ⟨advice, hadvice, hadv_lb⟩ :=
        lem_PRFF_to_hardness_of_learning family L D (fun n => if n ≥
          N then 13 / 30 else 1) hlearn_all
      have hneg := hPRF.secure (prffDistinguisher L)
        (isOraclePPT_prffDistinguisher L) advice hadvice
      apply not_negligible_const (c := (1 / 30 : ℝ≥0)) (by norm_num)
      refine negligible_of_eventually_le hneg ?_
      rw [Filter.EventuallyLE, Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hlb := hadv_lb n hn1
      simp only [hn, ↓reduceIte] at hlb
      -- Bound `(1 - |H n|/2^n)^{R_n n} ≤ exp(-4) ≤ 1 / 50`.
      have hqR_le : (1 - ((H n).card : ℝ) / (2 : ℝ) ^ n) ^ R_n n ≤ 1 / 50 := by
        have hδ'_pos : 0 < δ' n :=
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))).trans_le (hδ'_lo n hn1)
        have hdens : δ' n ≤ ((H n).card : ℝ) / (2 : ℝ) ^ n := by
          rw [le_div_iff₀ (by positivity)]
          exact isDeltaDense_iff.mp (hH_spec n hn1).1
        have hq_nn : 0 ≤ 1 - ((H n).card : ℝ) / (2 : ℝ) ^ n := by
          have hle : ((H n).card : ℝ) ≤ (2 : ℝ) ^ n := by
            have : (H n).card ≤ Fintype.card (BitString n) := Finset.card_le_univ _
            simpa [BitString] using (Nat.cast_le (α := ℝ)).mpr this
          linarith [(div_le_one (by positivity)).mpr hle]
        have h1me : 1 - ((H n).card : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(δ' n)) :=
          (by linarith : 1 - ((H n).card : ℝ) / (2 : ℝ) ^ n ≤ -(δ' n) + 1).trans
            (Real.add_one_le_exp (-(δ' n)))
        calc (1 - ((H n).card : ℝ) / (2 : ℝ) ^ n) ^ R_n n
            ≤ (Real.exp (-(δ' n))) ^ R_n n := pow_le_pow_left₀ hq_nn h1me _
          _ = Real.exp (-(δ' n * (R_n n : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-4) := by
              refine Real.exp_le_exp.mpr ?_
              have hR : 24 / δ n ≤ (R_n n : ℝ) := Nat.le_ceil _
              have hδ_pos : 0 < δ n := by dsimp only [δ'] at hδ'_pos; linarith
              have := (div_le_iff₀ hδ_pos).mp hR
              dsimp only [δ']
              linarith
          _ ≤ 1 / 50 := by
              rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos 4) (by norm_num)]
              have he : (2.7 : ℝ) ≤ Real.exp 1 := by
                have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
                norm_num [Finset.sum_range_succ, Nat.factorial] at h
                linarith
              have h4 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
              rw [← Real.exp_nat_mul] at h4
              norm_num at h4 ⊢
              linarith
      have hα_le : ((PMF.iid (D n) (L.sampleCount n + 1)).toOuterMeasure
          {xs | ∃ i : Fin (L.sampleCount n), xs i.castSucc = xs (Fin.last _)}).toReal ≤ 1 / 25 := by
        refine (collisionProb_rejectionSampler_le (hHne_all n hn1) (xStar_n n)).trans ?_
        linarith [hN₁ n hnN₁]
      rw [← NNReal.coe_le_coe]
      have h1 : (1 / 30 : ℝ) ≤
          (Game.advantage (prfRealGameWithAdvice family (prffDistinguisher L) advice n).eval
            (prfIdealGameWithAdvice (prffDistinguisher L) advice n).eval : ℝ) := by linarith
      exact le_trans (by norm_num) h1
  · -- Part 2: learnability over all size-`s` distributions (`n ≤ s ≤ t n`, `ε ≥ 4 * δ n`).
    intro n hn s hns hst ε hε
    have hδ_pos : 0 < δ n :=
      (by positivity : (0 : ℝ) < 6 * (2 : ℝ) ^ (-(n : ℤ))).trans_le (hδ_lo n hn)
    have hε6_pos : 0 < ε / 6 := by linarith
    have h4δ' : 4 * δ' n ≤ ε / 6 := by dsimp only [δ']; linarith
    have hev := (hH_spec n hn).2.2 s hns hst (ε / 6) h4δ'
    have hlearn := lem_evasiveness_implies_learnability
      {g : BooleanFunction n | ∃ seed : BitString n, g = fun x =>
        (family (List.ofFn seed) (List.ofFn x)).headD false} hε6_pos hev
    simpa only [show 6 * (ε / 6) = ε by ring] using hlearn.1

end Papers.arxiv_2512_01276
