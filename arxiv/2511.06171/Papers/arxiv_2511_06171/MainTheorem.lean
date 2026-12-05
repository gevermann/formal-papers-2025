module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
public import Papers.arxiv_2511_06171.NoDistFar
public import Papers.arxiv_2511_06171.SampleBasics
import Papers.arxiv_2511_06171.Params
import Papers.arxiv_2511_06171.QueryHardness
import Papers.arxiv_2511_06171.SampleCoupling
import Papers.arxiv_2511_06171.SampleIndist
import Papers.arxiv_2511_06171.TypicalTuples
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bounds for Relative-Error Halfspace Testing

Formalization of Section 3.3 (`sections/Boolean-lower-bound.tex:737-858`) and Theorem 1
(`thm:Boolean-lower`, `sections/intro.tex:142-146`) of `arXiv:2511.06171`, together with the
adaptive-tester corollary and unconditional non-degenerate non-vacuity witnesses.

## Main results

* `Papers.arxiv_2511_06171.detNonAdaptive_indistinguishable`: any deterministic
  `sampleParam n`-sample, `queryParam n`-query non-adaptive tester has distinguishing advantage
  `o_n(1)` between `yesDist` and `noDist` (`sections/Boolean-lower-bound.tex:737-858`).
* `Papers.arxiv_2511_06171.theorem_boolean_ltf_lower_bound`: **Theorem 1 (`thm:Boolean-lower`)**:
  there exists `ε₀ > 0` (explicitly `farEpsilon = 1 / 6400`) such that for all sufficiently large
  `n`, any relative-error `ε₀`-tester for halfspaces on `{0, 1}^n` with success probability `9/10`
  must either take at least `0.05 log₂ n / log₂ log₂ n` samples or make at least `n^{0.01}`
  non-adaptive queries (`sections/intro.tex:142-144`).
* `Papers.arxiv_2511_06171.corollary_boolean_ltf_adaptive_lower_bound`: adaptive corollary,
  requiring either `0.05 log₂ n / log₂ log₂ n` samples or `0.01 log₂ n` adaptive queries
  (`sections/intro.tex:146`).
* `Papers.arxiv_2511_06171.nonvacuity_good_and_violating_four_tuple`,
  `Papers.arxiv_2511_06171.nonvacuity_relative_error_tester`: unconditional non-degenerate
  witnesses establishing non-vacuity of the main definitions and theorem hypotheses.
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology Cslib.Probability.PMF

/-! ### Rademacher Inner-Product Lipschitzness and Sign Preservation -/

/-- Coordinatewise Lipschitz bound `|ζ · x - ζ · y| ≤ ham(x, y)`. -/
theorem abs_rademacherDot_sub_le_hammingDist {n : ℕ} (ζ x y : BitString n) :
    |(rademacherDot ζ x : ℝ) - (rademacherDot ζ y : ℝ)| ≤ (hammingDist x y : ℝ) := by
  have hsub : (rademacherDot ζ x : ℝ) - (rademacherDot ζ y : ℝ) =
      ∑ i : Fin n, ((if x i then (if ζ i then (1 : ℝ) else -1) else 0) -
                    (if y i then (if ζ i then (1 : ℝ) else -1) else 0)) := by
    simp only [rademacherDot_eq_sum, Int.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> cases ζ i <;> simp
  rw [hsub]
  calc |∑ i : Fin n, ((if x i then (if ζ i then (1 : ℝ) else -1) else 0) -
            (if y i then (if ζ i then (1 : ℝ) else -1) else 0))|
      ≤ ∑ i : Fin n, |(if x i then (if ζ i then (1 : ℝ) else -1) else 0) -
            (if y i then (if ζ i then (1 : ℝ) else -1) else 0)| := abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, if x i ≠ y i then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        cases x i <;> cases y i <;> cases ζ i <;> norm_num
    _ = (hammingDist x y : ℝ) := by
        simp [hammingDist, card_filter]

/-- If `u` is well-separated from all `t` hyperplanes and `ham(y, u i) < n^{0.4} ≤ n^{0.49}`,
then `noFunction z ζs a r y = yesFunction z r y` (`sections/Boolean-lower-bound.tex:828-843`). -/
theorem noFunction_eq_yesFunction_of_close {n t s : ℕ} {z : BitString n}
    {ζs : Fin t → BitString n} {a : BitString t → Bool} {r : ℕ} {w : Fin s → BitString n}
    {y : BitString n}
    (hsep : IsWellSeparatedSample z r w ζs)
    (hmem : ∀ i : Fin s, w i ∈ satisfyingSet (noFunction z ζs a r))
    (hn49 : (n : ℝ) ^ (0.4 : ℝ) ≤ (n : ℝ) ^ (0.49 : ℝ))
    (hclose : ∃ i : Fin s, (hammingDist y (w i) : ℝ) < (n : ℝ) ^ (0.4 : ℝ)) :
    noFunction z ζs a r y = yesFunction z r y := by
  by_cases hlt : hammingDist y z < r
  · rw [noFunction_of_lt hlt, yesFunction_apply, decide_eq_true (le_of_lt hlt)]
  · by_cases hgt : r < hammingDist y z
    · rw [noFunction_of_gt hgt, yesFunction_apply, decide_eq_false (not_le.2 hgt)]
    · have heq : hammingDist y z = r := by omega
      rcases hclose with ⟨i, hi⟩
      have hpart : partitionIndex z ζs y = partitionIndex z ζs (w i) := by
        funext j
        rw [partitionIndex_apply, partitionIndex_apply]
        have hdot := abs_rademacherDot_sub_le_hammingDist (ζs j) (xorBitString y z)
          (xorBitString (w i) z)
        rw [hammingDist_xorBitString_right] at hdot
        have hbig : (n : ℝ) ^ (0.49 : ℝ) ≤ |(rademacherDot (ζs j) (xorBitString (w i) z) : ℝ)| :=
          hsep.abs_rademacherDot_ge i j
        have hstrict : |(rademacherDot (ζs j) (xorBitString y z) : ℝ) -
            (rademacherDot (ζs j) (xorBitString (w i) z) : ℝ)| <
            |(rademacherDot (ζs j) (xorBitString (w i) z) : ℝ)| := by linarith
        rcases le_or_gt (0 : ℤ) (rademacherDot (ζs j) (xorBitString (w i) z)) with hpos | hneg
        · have hposR : (0 : ℝ) ≤ (rademacherDot (ζs j) (xorBitString (w i) z) : ℝ) := by
            exact_mod_cast hpos
          rw [abs_of_nonneg hposR] at hstrict
          have hy_pos : (0 : ℝ) < (rademacherDot (ζs j) (xorBitString y z) : ℝ) := by
            linarith [(abs_le.1 hstrict.le).1, (abs_lt.1 hstrict).1]
          have hy_nn : (0 : ℤ) ≤ rademacherDot (ζs j) (xorBitString y z) := by
            have : (0 : ℝ) ≤ (rademacherDot (ζs j) (xorBitString y z) : ℝ) := hy_pos.le
            exact_mod_cast this
          simp [hpos, hy_nn]
        · have hnegR : (rademacherDot (ζs j) (xorBitString (w i) z) : ℝ) < 0 := by
            exact_mod_cast hneg
          rw [abs_of_neg hnegR] at hstrict
          have hy_neg : (rademacherDot (ζs j) (xorBitString y z) : ℝ) < 0 := by
            linarith [(abs_lt.1 hstrict).2]
          have hy_n : ¬ (0 : ℤ) ≤ rademacherDot (ζs j) (xorBitString y z) := by
            intro hc
            have : (0 : ℝ) ≤ (rademacherDot (ζs j) (xorBitString y z) : ℝ) := by exact_mod_cast hc
            linarith
          simp [not_le.2 hneg, hy_n]
      have hwi_eq : hammingDist (w i) z = r := mem_hammingSphere.1 (hsep.mem_sphere i)
      have hwi_true : noFunction z ζs a r (w i) = true := mem_satisfyingSet.1 (hmem i)
      have hwi_val := noFunction_of_eq (z := z) (ζs := ζs) (a := a) hwi_eq
      rw [noFunction_of_eq heq, hpart, ← hwi_val, hwi_true, yesFunction_apply,
        decide_eq_true heq.le]

/-! ### Coupling Lemma and Section 3.3 Indistinguishability -/

/-- Exact identity `(∑' a, (μ a - ν a)).toReal = dist μ ν` for PMFs on a finite type. -/
private theorem tsum_tsub_toReal_eq_dist {α : Type*} [Fintype α] (μ ν : PMF α) :
    (∑' a : α, (μ a - ν a)).toReal = dist μ ν := by
  classical
  rw [tsum_fintype, ENNReal.toReal_sum (fun a _ => ENNReal.sub_ne_top (PMF.apply_ne_top μ a)),
    Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  have hterm : ∀ a : α, (μ a - ν a).toReal =
      if (ν a).toReal < (μ a).toReal then (μ a).toReal - (ν a).toReal else 0 := by
    intro a
    by_cases hlt : (ν a).toReal < (μ a).toReal
    · have hle : ν a ≤ μ a := by
        rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top ν a) (PMF.apply_ne_top μ a)]
        exact hlt.le
      simp only [hlt, ↓reduceIte, ENNReal.toReal_sub_of_le hle (PMF.apply_ne_top μ a)]
    · have hle : μ a ≤ ν a := by
        rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top μ a) (PMF.apply_ne_top ν a)]
        exact not_lt.1 hlt
      simp only [hlt, ↓reduceIte, tsub_eq_zero_of_le hle, ENNReal.toReal_zero]
  simp_rw [hterm, ← sum_filter]

/-- Average acceptance probability of a deterministic non-adaptive tester on a function
distribution. -/
noncomputable def distAcceptProb {n s q : ℕ} (μ : PMF (BitString n → Bool))
    (A : DetNonAdaptiveTester n s q) : ℝ :=
  ∑ f : BitString n → Bool, (μ f).toReal *
    if hf : (satisfyingSet f).Nonempty then A.acceptProb f hf else 0

/-- **Section 3.3 Indistinguishability**: for any `ε > 0`, eventually every deterministic
`sampleParam n`-sample, `queryParam n`-query non-adaptive tester has distinguishing advantage
`< ε` between `yesDist` and `noDist` (`sections/Boolean-lower-bound.tex:737-858`). -/
theorem detNonAdaptive_indistinguishable (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ A : DetNonAdaptiveTester n (sampleParam n) (queryParam n),
        |distAcceptProb (yesDist n (radiusParam n)) A -
          distAcceptProb (noDist n (radiusParam n) (hyperplaneParam n)) A| < ε := by
  classical
  have h1 := lemma_samp_distribution_similar.1 (ε / 6) (by positivity)
  have h2 := lemma_samp_distribution_similar.2 (ε / 6) (by positivity)
  -- Show the well-separated error bound from Claim 6 tends to 0.
  have hwell_lim : Tendsto (fun n : ℕ =>
      2 * (sampleGoodEventError n + Real.exp (-(sampleParam n : ℝ) / 6)) +
      3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)) +
      3 * (sampleParam n : ℝ) * (hyperplaneParam n : ℝ) *
        (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((radiusParam n : ℝ) + 1))) atTop (𝓝 0) := by
    have ha := tendsto_sampleGoodEventError_zero
    have hb : Tendsto (fun n : ℕ => Real.exp (-(sampleParam n : ℝ) / 6)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ => -(sampleParam n : ℝ) / 6) atTop atBot := by
        have hd : Tendsto (fun n : ℕ => (sampleParam n : ℝ) / 6) atTop atTop :=
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            tendsto_sampleParam_atTop).atTop_div_const (by norm_num)
        refine (tendsto_neg_atTop_atBot.comp hd).congr fun n => ?_
        dsimp only [Function.comp_apply]; ring
      exact Real.tendsto_exp_atBot.comp hneg
    have hc : Tendsto (fun n : ℕ =>
        3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h6 := (tendsto_deltaParam_mul_sampleParam_zero).const_mul (6 : ℝ)
      refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using h6)
      · filter_upwards [eventually_radiusParam_bounds] with n hrb
        have hr : (radiusParam n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show radiusParam n ≤ n by omega)
        have : (0 : ℝ) < (n : ℝ) - (radiusParam n : ℝ) + 1 := by linarith
        positivity
      · filter_upwards [eventually_radiusParam_bounds, eventually_ge_atTop 2] with n hrb _
        have hr_le := radiusParam_le_deltaParam_mul n
        have hnr : (n : ℝ) / 2 ≤ (n : ℝ) - (radiusParam n : ℝ) + 1 := by
          have : (10 : ℝ) * (radiusParam n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrb.2
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hδ_nn : 0 ≤ deltaParam n := (deltaParam_pos (by omega)).le
        calc 3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1))
            ≤ 3 * (sampleParam n : ℝ) * ((deltaParam n * (n : ℝ)) / ((n : ℝ) / 2)) := by gcongr
          _ = 6 * (deltaParam n * (sampleParam n : ℝ)) := by field_simp; ring
    have hd := tendsto_rademacher_anticonc_zero
    simpa using (((ha.add hb).const_mul 2).add hc).add hd
  -- Show `q * (20 / n^{0.05} + 2 * typicalThreshold n) → 0`.
  have hquery_lim : Tendsto (fun n : ℕ =>
      (queryParam n : ℝ) * (20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n)) atTop (𝓝 0) := by
    have hq1 : Tendsto (fun n : ℕ => (20 : ℝ) / (n : ℝ) ^ (0.04 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.04)).comp
          tendsto_natCast_atTop_atTop)).const_mul 20
    have hq2 : Tendsto (fun n : ℕ => 2 * (Real.exp (-(n : ℝ) ^ (0.01 : ℝ)) * (n : ℝ) ^ (0.01 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_rpow_mul_rpow_zero (a :=
        (0.01 : ℝ)) (by norm_num) (0.01 : ℝ)).const_mul 2
    refine squeeze_zero'
      (Eventually.of_forall fun n => by have := typicalThreshold_pos n; positivity) ?_
      (by simpa using hq1.add hq2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hq_le : (queryParam n : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := queryParam_le_rpow n
    have hdiv : (n : ℝ) ^ (0.01 : ℝ) * (20 / (n : ℝ) ^ (0.05 : ℝ)) = 20 / (n : ℝ) ^ (0.04 : ℝ) := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      have : (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (0.04 : ℝ) = (n : ℝ) ^ (0.05 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    have hnn : 0 ≤ 20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n := by
      have := typicalThreshold_pos n; positivity
    calc (queryParam n : ℝ) * (20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n)
        ≤ (n : ℝ) ^ (0.01 : ℝ) * (20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n) :=
          mul_le_mul_of_nonneg_right hq_le hnn
      _ = 20 / (n : ℝ) ^ (0.04 : ℝ) +
        2 * (Real.exp (-(n : ℝ) ^ (0.01 : ℝ)) * (n : ℝ) ^ (0.01 : ℝ)) := by
          rw [mul_add, hdiv, typicalThreshold_eq_exp]; ring
  filter_upwards [h1, h2, claim_hehe2_wellSeparated, lemma_maintechlower,
    hwell_lim.eventually (gt_mem_nhds (show 0 < ε / 6 by positivity)),
    hquery_lim.eventually (gt_mem_nhds (show 0 < ε / 6 by positivity)),
    eventually_radiusParam_bounds, eventually_ge_atTop 1]
    with n huv hvw hwell hmain hwell_lt hq_lt hrb hn1
  set r := radiusParam n
  set s := sampleParam n
  set t := hyperplaneParam n
  set q := queryParam n
  intro A
  have hr_le : r ≤ n := by omega
  have hr_pos : 1 ≤ r := by omega
  have hn49 : (n : ℝ) ^ (0.4 : ℝ) ≤ (n : ℝ) ^ (0.49 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
  let Pz := Cslib.Probability.PMF.uniformOfFintype (BitString n)
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  -- Express `distAcceptProb (yesDist n r) A` and `distAcceptProb (noDist n r t) A` as sums over
  -- `z`.
  have hyes_eq : distAcceptProb (yesDist n r) A =
      ∑ z : BitString n, (Pz z).toReal *
        ((vDist z r s).map (A.eval (yesFunction z r)) true).toReal := by
    dsimp only [distAcceptProb]
    rw [yesDist_eq_map]
    have hscore := Cslib.Probability.PMF.sum_map_mul Pz (fun z => yesFunction z r)
      (fun f => if hf : (satisfyingSet f).Nonempty then A.acceptProb f hf else 0)
    rw [hscore]
    refine sum_congr rfl fun z _ => ?_
    simp [yesFunction_satisfyingSet_nonempty, DetNonAdaptiveTester.acceptProb_eq,
      vDist_eq_sampleDist]
  have hno_eq : distAcceptProb (noDist n r t) A =
      ∑ z : BitString n, (Pz z).toReal *
        ∑ p : (Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool)),
          (wJointDist z r t s hr_pos p).toReal *
            if A.eval (noFunction z p.2.1 p.2.2 r) p.1 = true then (1 : ℝ) else 0 := by
    dsimp only [distAcceptProb]
    rw [noDist_eq_bind]
    have hbind1 := Cslib.Probability.PMF.sum_bind_mul Pz
      (fun z => Pζ.bind fun ζs => Pa.map fun a => noFunction z ζs a r)
      (fun f => if hf : (satisfyingSet f).Nonempty then A.acceptProb f hf else 0)
    rw [hbind1]
    refine sum_congr rfl fun z _ => ?_
    congr 1
    have hbind2 := Cslib.Probability.PMF.sum_bind_mul Pζ
      (fun ζs => Pa.map fun a => noFunction z ζs a r)
      (fun f => if hf : (satisfyingSet f).Nonempty then A.acceptProb f hf else 0)
    rw [hbind2]
    have hrhs_expand :
        (∑ p : (Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool)),
          (wJointDist z r t s hr_pos p).toReal *
            if A.eval (noFunction z p.2.1 p.2.2 r) p.1 = true then (1 : ℝ) else 0) =
        ∑ ζs : Fin t → BitString n, (Pζ ζs).toReal *
          ∑ a : BitString t → Bool, (Pa a).toReal *
            ((sampleDist (noFunction z ζs a r)
              (noFunction_satisfyingSet_nonempty z ζs a hr_pos) s).map
              (A.eval (noFunction z ζs a r)) true).toReal := by
      rw [wJointDist_eq_bind, Cslib.Probability.PMF.sum_bind_mul Pζ]
      refine sum_congr rfl fun ζs _ => ?_
      congr 1
      rw [Cslib.Probability.PMF.sum_bind_mul Pa]
      refine sum_congr rfl fun a _ => ?_
      congr 1
      rw [Cslib.Probability.PMF.sum_map_mul]
      dsimp only
      have h1 : (∑ w, ((sampleDist (noFunction z ζs a r)
            (noFunction_satisfyingSet_nonempty z ζs a hr_pos) s) w).toReal *
            if A.eval (noFunction z ζs a r) w = true then (1 : ℝ) else 0) =
          ((sampleDist (noFunction z ζs a r)
            (noFunction_satisfyingSet_nonempty z ζs a hr_pos) s).toOuterMeasure
            ((A.eval (noFunction z ζs a r)) ⁻¹' {true})).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [h1, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
    rw [hrhs_expand]
    refine sum_congr rfl fun ζs _ => ?_
    congr 1
    rw [Cslib.Probability.PMF.sum_map_mul Pa]
    refine sum_congr rfl fun a _ => ?_
    have hne := noFunction_satisfyingSet_nonempty z ζs a hr_pos
    simp only [hne, ↓reduceDIte, DetNonAdaptiveTester.acceptProb_eq]
  -- Compare `yesDist` against `uDist` (Step A).
  let yesU : ℝ := ∑ z : BitString n, (Pz z).toReal *
    ((uDist z r s hr_le).map (A.eval (yesFunction z r)) true).toReal
  have hstepA : |distAcceptProb (yesDist n r) A - yesU| ≤ ε / 6 := by
    rw [hyes_eq, ← sum_sub_distrib]
    calc |∑ z : BitString n,
      ((Pz z).toReal * ((vDist z r s).map (A.eval (yesFunction z r)) true).toReal -
            (Pz z).toReal * ((uDist z r s hr_le).map (A.eval (yesFunction z r)) true).toReal)|
        ≤ ∑ z : BitString n,
          |(Pz z).toReal * ((vDist z r s).map (A.eval (yesFunction z r)) true).toReal -
            (Pz z).toReal * ((uDist z r s hr_le).map (A.eval (yesFunction z r)) true).toReal| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : BitString n, (Pz z).toReal * (ε / 6) := by
          refine sum_le_sum fun z _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
            ((uDist z r s hr_le).map (A.eval (yesFunction z r)))
            ((vDist z r s).map (A.eval (yesFunction z r))) {true}
          simp only [PMF.toOuterMeasure_apply_singleton] at h1
          rw [abs_sub_comm] at h1
          have h2 := Cslib.Probability.PMF.dist_map_le (uDist z r s hr_le) (vDist z r s)
            (A.eval (yesFunction z r))
          exact (h1.trans h2).trans (huv hr_le z).le
      _ = ε / 6 := by rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  -- Step B: For each `z`, construct the coupling `Ω_z` of `uDist z` and `wJointDist z`!
  let queryBad (z : BitString n) (u : Fin s → BitString n) : Prop :=
    ∃ k : Fin q, A.query k u ∈ hammingSphere z r ∧
      ∀ i : Fin s, (n : ℝ) ^ (0.4 : ℝ) ≤ (hammingDist (A.query k u) (u i) : ℝ)
  have hstepB : ∀ z : BitString n,
      |((uDist z r s hr_le).map (A.eval (yesFunction z r)) true).toReal -
        (∑ p : (Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool)),
          (wJointDist z r t s hr_pos p).toReal *
            if A.eval (noFunction z p.2.1 p.2.2 r) p.1 = true then (1 : ℝ) else 0)| ≤
      dist (uDist z r s hr_le) (wDist z r t s hr_pos) +
      ((wJointDist z r t s hr_pos).toOuterMeasure
        {p | ¬ IsWellSeparatedSample z r p.1 p.2.1}).toReal +
      ((uDist z r s hr_le).toOuterMeasure {u | queryBad z u}).toReal := by
    intro z
    obtain ⟨ω, hω1, hω2, hω_err⟩ :=
      Cslib.Probability.PMF.exists_coupling_toOuterMeasure_eq_tsum_tsub
      (uDist z r s hr_le) (wDist z r t s hr_pos)
    let Ω := ω.bind fun uw =>
      (Cslib.Probability.PMF.conditionalSnd (wJointDist z r t s hr_pos) uw.2).map fun ζa => (uw.1,
        (uw.2, ζa))
    -- Verify marginals of `Ω`.
    have hΩ1 : Ω.map Prod.fst = uDist z r s hr_le := by
      have : Ω.map Prod.fst = ω.map Prod.fst := by
        simp only [Ω, PMF.map_bind, PMF.map_comp, Function.comp_def]
        trans ω.bind (fun uw => PMF.pure uw.1)
        · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun uw _ =>
            PMF.map_const _ uw.1
        · rfl
      rw [this, hω1]
    have hΩ2 : Ω.map Prod.snd = wJointDist z r t s hr_pos := by
      have : Ω.map Prod.snd = (ω.map Prod.snd).bind (fun w =>
          (Cslib.Probability.PMF.conditionalSnd (wJointDist z r t s hr_pos) w).map (w, ·)) := by
        simp only [Ω, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [this, hω2, wDist_eq_map_fst]
      exact Cslib.Probability.PMF.bind_conditionalSnd (wJointDist z r t s hr_pos)
    have hL : ((uDist z r s hr_le).map (A.eval (yesFunction z r)) true).toReal =
        ∑ x, (Ω x).toReal * if A.eval (yesFunction z r) x.1 = true then (1 : ℝ) else 0 := by
      rw [← hΩ1, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
    have hR : (∑ p, (wJointDist z r t s hr_pos p).toReal *
          if A.eval (noFunction z p.2.1 p.2.2 r) p.1 = true then (1 : ℝ) else 0) =
        ∑ x, (Ω x).toReal * if A.eval (noFunction z x.2.2.1 x.2.2.2 r) x.2.1 =
          true then (1 : ℝ) else 0 := by
      rw [← hΩ2, Cslib.Probability.PMF.sum_map_mul]
    rw [hL, hR, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ x : (Fin s → BitString n) × ((Fin s → BitString n) × ((Fin t →
      BitString n) × (BitString t → Bool))),
        |(Ω x).toReal * (if A.eval (yesFunction z r) x.1 = true then (1 : ℝ) else 0) -
          (Ω x).toReal * (if A.eval (noFunction z x.2.2.1 x.2.2.2 r) x.2.1 =
            true then (1 : ℝ) else 0)| ≤
        (Ω x).toReal * ((if x.1 ≠ x.2.1 then (1 : ℝ) else 0) +
          (if ¬ IsWellSeparatedSample z r x.2.1 x.2.2.1 then 1 else 0) +
          (if queryBad z x.1 then 1 else 0)) := by
      intro ⟨u, ⟨w, ⟨ζs, a⟩⟩⟩
      by_cases hx : (u, (w, (ζs, a))) ∈ Ω.support
      swap
      · have h0 : (Ω (u, (w, (ζs, a)))).toReal = 0 := by
          rw [(Ω.apply_eq_zero_iff _).2 hx, ENNReal.toReal_zero]
        simp [h0]
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hdiff : A.eval (yesFunction z r) u = A.eval (noFunction z ζs a r) w
      · rw [hdiff, sub_self, abs_zero]; positivity
      · have hle1 : |(if A.eval (yesFunction z r) u = true then (1 : ℝ) else 0) -
            (if A.eval (noFunction z ζs a r) w = true then 1 else 0)| ≤ 1 := by
          cases A.eval (yesFunction z r) u <;> cases A.eval (noFunction z ζs a r) w <;> norm_num
        refine hle1.trans ?_
        by_cases huw : u ≠ w
        · split_ifs <;> first | contradiction | linarith
        · push Not at huw; subst huw
          by_cases hsep : IsWellSeparatedSample z r u ζs
          · have hmem : ∀ i : Fin s, u i ∈ satisfyingSet (noFunction z ζs a r) := by
              have hsupp2 : (u, (ζs, a)) ∈ (wJointDist z r t s hr_pos).support := by
                rw [← hΩ2, PMF.mem_support_map_iff]
                exact ⟨(u, (u, (ζs, a))), hx, rfl⟩
              exact mem_support_wJointDist_satisfyingSet hsupp2
            have hqbad : queryBad z u := by
              by_contra hnbad
              apply hdiff
              simp only [DetNonAdaptiveTester.eval_eq]
              congr 1; funext k
              by_cases hclose : ∃ i : Fin s,
                (hammingDist (A.query k u) (u i) : ℝ) < (n : ℝ) ^ (0.4 : ℝ)
              · exact (noFunction_eq_yesFunction_of_close hsep hmem hn49 hclose).symm
              · push Not at hclose
                have hnot_sph : A.query k u ∉ hammingSphere z r := fun hs => hnbad ⟨k, hs, hclose⟩
                have hne_r : hammingDist (A.query k u) z ≠ r :=
                  fun heq => hnot_sph (mem_hammingSphere.2 heq)
                rcases lt_or_gt_of_ne hne_r with hlt | hgt
                · rw [noFunction_of_lt hlt, yesFunction_apply, decide_eq_true (le_of_lt hlt)]
                · rw [noFunction_of_gt hgt, yesFunction_apply, decide_eq_false (not_le.2 hgt)]
            split_ifs <;> first | contradiction | linarith
          · split_ifs <;> first | contradiction | linarith
    refine (sum_le_sum fun x _ => hpt x).trans ?_
    have hsplit_sum :
        (∑ x, (Ω x).toReal * ((if x.1 ≠ x.2.1 then (1 : ℝ) else 0) +
          (if ¬ IsWellSeparatedSample z r x.2.1 x.2.2.1 then 1 else 0) +
          (if queryBad z x.1 then 1 else 0))) =
        (Ω.toOuterMeasure {x | x.1 ≠ x.2.1}).toReal +
        (Ω.toOuterMeasure {x | ¬ IsWellSeparatedSample z r x.2.1 x.2.2.1}).toReal +
        (Ω.toOuterMeasure {x | queryBad z x.1}).toReal := by
      simp_rw [mul_add, sum_add_distrib, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
        Set.mem_ofPred_eq]
    rw [hsplit_sum]
    have hm1 : (Ω.toOuterMeasure {x | x.1 ≠ x.2.1}).toReal =
      dist (uDist z r s hr_le) (wDist z r t s hr_pos) := by
      have hω_map : Ω.map (fun x => (x.1, x.2.1)) = ω := by
        simp only [Ω, PMF.map_bind, PMF.map_comp, Function.comp_def]
        trans ω.bind PMF.pure
        · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun uw _ => PMF.map_const _ uw
        · exact PMF.bind_pure ω
      have h1 : (Ω.toOuterMeasure {x | x.1 ≠ x.2.1}).toReal =
        (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal := by
        rw [← hω_map, PMF.toOuterMeasure_map_apply]; rfl
      rw [h1, hω_err, tsum_tsub_toReal_eq_dist]
    have hm2 : (Ω.toOuterMeasure {x | ¬ IsWellSeparatedSample z r x.2.1 x.2.2.1}).toReal =
        ((wJointDist z r t s hr_pos).toOuterMeasure
          {p | ¬ IsWellSeparatedSample z r p.1 p.2.1}).toReal := by
      rw [← hΩ2, PMF.toOuterMeasure_map_apply]; rfl
    have hm3 : (Ω.toOuterMeasure {x | queryBad z x.1}).toReal =
        ((uDist z r s hr_le).toOuterMeasure {u | queryBad z u}).toReal := by
      rw [← hΩ1, PMF.toOuterMeasure_map_apply]; rfl
    rw [hm1, hm2, hm3]
  -- Combine Step A and Step B, averaging over `z` and using Lemma 8 (`lemma_maintechlower`).
  have hstepBC : |yesU - distAcceptProb (noDist n r t) A| ≤ 4 * (ε / 6) := by
    rw [hno_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le : ∑ z : BitString n,
        |(Pz z).toReal * ((uDist z r s hr_le).map (A.eval (yesFunction z r)) true).toReal -
          (Pz z).toReal * ∑ p, (wJointDist z r t s hr_pos p).toReal *
            if A.eval (noFunction z p.2.1 p.2.2 r) p.1 = true then (1 : ℝ) else 0| ≤
        ∑ z : BitString n, (Pz z).toReal * (3 * (ε / 6) +
          ((uDist z r s hr_le).toOuterMeasure {u | queryBad z u}).toReal) := by
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hB := hstepB z
      have htri : dist (uDist z r s hr_le) (wDist z r t s hr_pos) ≤
          dist (uDist z r s hr_le) (vDist z r s) + dist (vDist z r s) (wDist z r t s hr_pos) :=
        dist_triangle _ (vDist z r s) _
      have hu1 := (huv hr_le z).le
      have hv1 := (hvw hr_pos z).le
      have hw1 := (hwell hr_pos z).trans hwell_lt.le
      linarith
    refine hsum_le.trans ?_
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hq_bound : ∑ z : BitString n, (Pz z).toReal *
        ((uDist z r s hr_le).toOuterMeasure {u | queryBad z u}).toReal ≤
        (q : ℝ) * (20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n) := by
      have hjoint_eq : ∑ z : BitString n, (Pz z).toReal *
          ((uDist z r s hr_le).toOuterMeasure {u | queryBad z u}).toReal =
          ((jointSphereDist n r s hr_le).toOuterMeasure {p | queryBad p.1 p.2}).toReal := by
        rw [jointSphereDist_eq_bind, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
        refine sum_congr rfl fun z _ => ?_
        rw [PMF.toOuterMeasure_map_apply, uDist_eq_iid]; rfl
      rw [hjoint_eq]
      have hcov : {p : BitString n × (Fin s → BitString n) | queryBad p.1 p.2} ⊆
          ⋃ k ∈ (univ : Finset (Fin q)),
            {p | A.query k p.2 ∈ hammingSphere p.1 r ∧
              ∀ i : Fin s, (n : ℝ) ^ (0.4 : ℝ) ≤ (hammingDist (A.query k p.2) (p.2 i) : ℝ)} := by
        intro p ⟨k, hk⟩; exact Set.mem_iUnion₂.2 ⟨k, mem_univ k, hk⟩
      have henn := (MeasureTheory.measure_mono hcov).trans
        (MeasureTheory.measure_biUnion_finset_le (μ :=
          (jointSphereDist n r s hr_le).toOuterMeasure) _ _)
      have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ =>
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
      rw [ENNReal.toReal_sum (fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htr
      refine htr.trans ?_
      calc ∑ k : Fin q, ((jointSphereDist n r s hr_le).toOuterMeasure
              {p | A.query k p.2 ∈ hammingSphere p.1 r ∧
                ∀ i : Fin s, (n : ℝ) ^ (0.4 : ℝ) ≤
                  (hammingDist (A.query k p.2) (p.2 i) : ℝ)}).toReal
          ≤ ∑ _k : Fin q, (20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n) :=
            sum_le_sum fun k _ => hmain hr_le (A.query k)
        _ = (q : ℝ) * (20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have htri_final :=
    abs_sub_le (distAcceptProb (yesDist n r) A) yesU (distAcceptProb (noDist n r t) A)
  linarith

/-! ### Tester Padding and Theorem 1 (`thm:Boolean-lower`) -/

/-- Pad a deterministic `(s₀, q₀)`-tester to an `(s, q)`-tester (`s₀ ≤ s`, `q₀ ≤ q`) by ignoring
unused samples and padding queries with `0^n`, preserving exact acceptance probabilities. -/
def DetNonAdaptiveTester.pad {n s₀ q₀ s q : ℕ} (A : DetNonAdaptiveTester n s₀ q₀)
    (hs : s₀ ≤ s) (hq : q₀ ≤ q) : DetNonAdaptiveTester n s q where
  query i u :=
    if h : i.val < q₀ then A.query ⟨i.val, h⟩ (fun j => u (Fin.castLE hs j)) else zeroBitString n
  decide u ans :=
    A.decide (fun j => u (Fin.castLE hs j)) (fun i => ans (Fin.castLE hq i))

theorem DetNonAdaptiveTester.acceptProb_pad {n s₀ q₀ s q : ℕ} (A : DetNonAdaptiveTester n s₀ q₀)
    (hs : s₀ ≤ s) (hq : q₀ ≤ q) (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) :
    (A.pad hs hq).acceptProb f hf = A.acceptProb f hf := by
  classical
  rw [DetNonAdaptiveTester.acceptProb_eq, DetNonAdaptiveTester.acceptProb_eq,
    sampleDist_eq_iid, sampleDist_eq_iid]
  let emb : Fin s₀ ↪ Fin s := ⟨Fin.castLE hs, Fin.castLE_injective hs⟩
  have heval : (A.pad hs hq).eval f = (A.eval f) ∘ (fun u j => u (emb j)) := by
    funext u
    simp only [DetNonAdaptiveTester.eval_eq, DetNonAdaptiveTester.pad, Function.comp_apply, emb,
      Function.Embedding.coeFn_mk]
    congr 1; funext i
    simp [i.isLt]
  rw [heval, ← PMF.map_comp, iid_map_comp_embedding _ emb]

/-- **Theorem 1 (`thm:Boolean-lower`)**: there exists an absolute constant `ε₀ > 0` (explicitly
`farEpsilon = 1 / 6400`) such that for all sufficiently large `n`, any randomized relative-error
`ε₀`-tester for halfspaces over `{0, 1}^n` with success probability at least `9 / 10` must either
take at least `0.05 log₂ n / log₂ log₂ n` samples or make at least `n^{0.01}` non-adaptive
queries (`sections/intro.tex:142-144`). -/
theorem theorem_boolean_ltf_lower_bound :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (s q : ℕ) (T : PMF (DetNonAdaptiveTester n s q)),
          IsRelativeErrorTester T IsHalfspace ε₀ (9 / 10) →
            (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (s : ℝ) ∨
            (n : ℝ) ^ (0.01 : ℝ) ≤ (q : ℝ) := by
  classical
  refine ⟨farEpsilon, farEpsilon_pos, ?_⟩
  filter_upwards [detNonAdaptive_indistinguishable (0.004 : ℝ) (by norm_num),
    prob_noDist_far_from_halfspace, eventually_radiusParam_bounds, eventually_ge_atTop 4]
    with n hindist hfar hrb hn4 s q T hT
  by_contra hlt
  push Not at hlt
  rcases hlt with ⟨hs_lt, hq_lt⟩
  have hs_le : s ≤ sampleParam n := by
    have h1 : s < sampleParam n + 1 := by
      have hR : (s : ℝ) < ((sampleParam n + 1 : ℕ) : ℝ) := by
        push_cast; exact hs_lt.trans (sampleParam_lt_add_one n)
      exact_mod_cast hR
    omega
  have hq_le : q ≤ queryParam n := by
    have h1 : q < queryParam n + 1 := by
      have hR : (q : ℝ) < ((queryParam n + 1 : ℕ) : ℝ) := by
        push_cast; exact hq_lt.trans (queryParam_lt_add_one n)
      exact_mod_cast hR
    omega
  let T' : PMF (DetNonAdaptiveTester n (sampleParam n) (queryParam n)) :=
    T.map (·.pad hs_le hq_le)
  have hT' : IsRelativeErrorTester T' IsHalfspace farEpsilon (9 / 10) := by
    have hacc_eq : ∀ f (hf : (satisfyingSet f).Nonempty),
        nonAdaptiveAcceptProb T' f hf = nonAdaptiveAcceptProb T f hf := by
      intro f hf
      rw [nonAdaptiveAcceptProb_map_eq T (·.pad hs_le hq_le) f hf
        (fun A => A.acceptProb_pad hs_le hq_le f hf)]
    exact ⟨fun f hf hCf => (hacc_eq f hf).symm ▸ hT.accept f hf hCf,
           fun f hf hfar_f => (hacc_eq f hf).symm ▸ hT.reject f hf hfar_f⟩
  set r := radiusParam n
  set t := hyperplaneParam n
  have havg_eq : ∀ μ : PMF (BitString n → Bool),
      (∀ f ∈ μ.support, (satisfyingSet f).Nonempty) →
      ∑ A, (T' A).toReal * distAcceptProb μ A =
        ∑ f, (μ f).toReal *
          (if hf : (satisfyingSet f).Nonempty then nonAdaptiveAcceptProb T' f hf else 0) := by
    intro μ _
    simp only [distAcceptProb, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rw [nonAdaptiveAcceptProb_eq_sum T' f hf, mul_sum]
      refine sum_congr rfl fun A _ => by ring
    · simp
  have hsupp_yes : ∀ f ∈ (yesDist n r).support, (satisfyingSet f).Nonempty := by
    intro f hf
    obtain ⟨z, rfl⟩ := mem_support_yesDist_iff.1 hf
    exact yesFunction_satisfyingSet_nonempty z r
  have hsupp_no : ∀ f ∈ (noDist n r t).support, (satisfyingSet f).Nonempty := by
    intro f hf
    obtain ⟨z, ζs, a, rfl⟩ := mem_support_noDist_iff.1 hf
    exact noFunction_satisfyingSet_nonempty z ζs a (by omega)
  have hyes_ge : (9 / 10 : ℝ) ≤ ∑ A, (T' A).toReal * distAcceptProb (yesDist n r) A := by
    rw [havg_eq _ hsupp_yes]
    calc (9 / 10 : ℝ) = ∑ f, ((yesDist n r) f).toReal * (9 / 10 : ℝ) := by
            rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ ∑ f, ((yesDist n r) f).toReal *
            (if hf : (satisfyingSet f).Nonempty then nonAdaptiveAcceptProb T' f hf else 0) := by
            refine sum_le_sum fun f _ => ?_
            by_cases hmem : f ∈ (yesDist n r).support
            · have hf := hsupp_yes f hmem
              simp only [hf, ↓reduceDIte]
              have hltf : IsHalfspace f := by
                obtain ⟨z, rfl⟩ := mem_support_yesDist_iff.1 hmem
                exact isHalfspace_yesFunction z r
              exact mul_le_mul_of_nonneg_left (hT'.accept f hf hltf) ENNReal.toReal_nonneg
            · have h0 : ((yesDist n r) f).toReal = 0 := by
                rw [((yesDist n r).apply_eq_zero_iff f).2 hmem, ENNReal.toReal_zero]
              simp [h0]
  have hno_le : ∑ A, (T' A).toReal * distAcceptProb (noDist n r t) A ≤ 0.892 := by
    rw [havg_eq _ hsupp_no]
    let FarSet : Set (BitString n → Bool) := {g | farEpsilon ≤ relDistToClass g IsHalfspace}
    calc ∑ f, ((noDist n r t) f).toReal *
            (if hf : (satisfyingSet f).Nonempty then nonAdaptiveAcceptProb T' f hf else 0)
        ≤ ∑ f, ((noDist n r t) f).toReal * (if f ∈ FarSet then (1 / 10 : ℝ) else 1) := by
          refine sum_le_sum fun f _ => ?_
          by_cases hmem : f ∈ (noDist n r t).support
          · have hf := hsupp_no f hmem
            simp only [hf, ↓reduceDIte]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with hfar_f
            · have := hT'.reject f hf hfar_f; linarith
            · rw [nonAdaptiveAcceptProb_eq_sum]
              calc ∑ A, (T' A).toReal * A.acceptProb f hf
                  ≤ ∑ A, (T' A).toReal * 1 := sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
                      (by rw [DetNonAdaptiveTester.acceptProb_eq]
                          exact Cslib.Probability.PMF.toReal_apply_le_one _ _)
                      ENNReal.toReal_nonneg
                _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
          · have h0 : ((noDist n r t) f).toReal = 0 := by
              rw [((noDist n r t).apply_eq_zero_iff f).2 hmem, ENNReal.toReal_zero]
            simp [h0]
      _ = ((noDist n r t).toOuterMeasure FarSet).toReal * (1 / 10) +
          (1 - ((noDist n r t).toOuterMeasure FarSet).toReal) * 1 := by
          have hcompl : ((noDist n r t).toOuterMeasure FarSetᶜ).toReal =
              1 - ((noDist n r t).toOuterMeasure FarSet).toReal := by
            linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (noDist n r t) FarSet]
          rw [← hcompl, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
            Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul, sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun f _ => ?_
          by_cases hf : f ∈ FarSet
          · have hnot : f ∉ FarSetᶜ := fun h => h hf
            simp [hf, hnot]
          · have hmem : f ∈ FarSetᶜ := hf
            simp [hf, hmem]
      _ ≤ 0.12 * (1 / 10) + (1 - 0.12) * 1 := by linarith
      _ = 0.892 := by norm_num
  have hdiff_ge : (0.008 : ℝ) ≤ ∑ A, (T' A).toReal *
      (distAcceptProb (yesDist n r) A - distAcceptProb (noDist n r t) A) := by
    simp_rw [mul_sub, sum_sub_distrib]; linarith
  have hdiff_lt : ∑ A, (T' A).toReal *
      (distAcceptProb (yesDist n r) A - distAcceptProb (noDist n r t) A) ≤ 0.004 := by
    calc ∑ A, (T' A).toReal *
            (distAcceptProb (yesDist n r) A - distAcceptProb (noDist n r t) A)
        ≤ ∑ A, (T' A).toReal * (0.004 : ℝ) :=
          sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
            ((abs_le.1 (hindist A).le).2) ENNReal.toReal_nonneg
      _ = 0.004 := by rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  linarith

/-- **Adaptive Corollary** (`sections/intro.tex:146`): any randomized adaptive relative-error
`ε₀`-tester for halfspaces on `{0, 1}^n` with success probability `9/10` must either take at
least `0.05 log₂ n / log₂ log₂ n` samples or make at least `0.01 log₂ n` adaptive queries. -/
theorem corollary_boolean_ltf_adaptive_lower_bound :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (s q : ℕ) (T : PMF (DetAdaptiveTester n s q)),
          IsAdaptiveRelativeErrorTester T IsHalfspace ε₀ (9 / 10) →
            (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (s : ℝ) ∨
            (0.01 : ℝ) * Real.logb 2 (n : ℝ) ≤ (q : ℝ) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := theorem_boolean_ltf_lower_bound
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [hmain, eventually_ge_atTop 2] with n hn hn2 s q T hT
  have hna := hn s (2 ^ q - 1) (T.map DetAdaptiveTester.toNonAdaptive) hT.toNonAdaptive
  rcases hna with hs | hq
  · exact Or.inl hs
  · right
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2q : (n : ℝ) ^ (0.01 : ℝ) ≤ (2 : ℝ) ^ q := by
      have h1 : ((2 ^ q - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by
        have : 2 ^ q - 1 ≤ 2 ^ q := Nat.sub_le _ _
        exact_mod_cast this
      exact hq.trans h1
    rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hn_pos _)
      (by positivity)] at h2q
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h2q
    exact h2q

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness 1: on the non-degenerate hypercube `{0, 1}^4` (`r = 2`), there exist a
good 4-tuple `w`, a nontrivial halfspace `f`, and a non-halfspace `g` with a violating 4-tuple
and strictly positive relative distance to `IsHalfspace`. -/
theorem nonvacuity_good_and_violating_four_tuple :
    ∃ (w : Fin 4 → BitString 4) (f g : BitString 4 → Bool),
      IsGoodFourTuple 2 w ∧
      IsHalfspace f ∧ (satisfyingSet f).Nonempty ∧
      ¬ IsHalfspace g ∧ (satisfyingSet g).Nonempty ∧
      IsViolatingFourTuple 2 g w ∧
      0 < relDistToClass g IsHalfspace := by
  let J₁ : Finset (Fin 4) := {0}
  let J₂ : Finset (Fin 4) := {1}
  let J₃ : Finset (Fin 4) := {2}
  let J₄ : Finset (Fin 4) := {3}
  let w : Fin 4 → BitString 4 := ![
    fun j => decide (j ∈ J₁ ∪ J₃),
    fun j => decide (j ∈ J₁ ∪ J₄),
    fun j => decide (j ∈ J₂ ∪ J₃),
    fun j => decide (j ∈ J₂ ∪ J₄)]
  let f : BitString 4 → Bool := yesFunction (zeroBitString 4) 2
  let g : BitString 4 → Bool := fun x =>
    if x = w 0 ∨ x = w 3 then true else false
  have hw : IsGoodFourTuple 2 w :=
    isGoodFourTuple_iff.2
      ⟨J₁, J₂, J₃, J₄, by decide, by decide, by decide, by decide,
       by decide, by decide, by decide, by decide, by decide, by decide,
       fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hviol : IsViolatingFourTuple 2 g w := by
    refine isViolatingFourTuple_iff.2 ⟨hw, ?_, ?_, ?_⟩ <;> decide
  have hnotLTF : ¬ IsHalfspace g := fun hh => not_isViolatingFourTuple_of_isHalfspace hh hviol
  have hne_g : (satisfyingSet g).Nonempty := ⟨w 0, mem_satisfyingSet.2 (by simp [g])⟩
  have hdist_pos : 0 < relDistToClass g IsHalfspace := by
    have hneC : ∃ h : BitString 4 → Bool, IsHalfspace h :=
      ⟨f, isHalfspace_yesFunction (zeroBitString 4) 2⟩
    obtain ⟨h, hh, hmin⟩ := exists_relDist_eq_relDistToClass g hneC
    rw [← hmin, relDist_eq_div]
    have hham_pos : 0 < hammingDist g h := by
      have := card_disjoint_violating_le_hammingDist hh ({w} : Finset _)
        (fun a ha b hb hne => by
          simp only [mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne)
        (fun a ha => by simp only [mem_singleton] at ha; exact ha ▸ hviol)
      have h1 : 1 ≤ hammingDist g h := by simpa using this
      omega
    exact div_pos (by exact_mod_cast hham_pos) (by exact_mod_cast card_pos.2 hne_g)
  exact ⟨w, f, g, hw, isHalfspace_yesFunction (zeroBitString 4) 2,
    yesFunction_satisfyingSet_nonempty (zeroBitString 4) 2, hnotLTF, hne_g, hviol, hdist_pos⟩

/-- Non-vacuity witness 2: on `{0, 1}^4`, there exists a genuine relative-error `farEpsilon`-tester
(with `s = 0` samples and `q = 16` non-adaptive queries) for `IsHalfspace` with success
probability `9 / 10` (in fact `1`), demonstrating non-vacuity of `IsRelativeErrorTester`. -/
theorem nonvacuity_relative_error_tester :
    ∃ T : PMF (DetNonAdaptiveTester 4 0 16),
      IsRelativeErrorTester T IsHalfspace farEpsilon (9 / 10) := by
  classical
  let e : Fin 16 ≃ BitString 4 := (Fintype.equivFin (BitString 4)).symm
  let A : DetNonAdaptiveTester 4 0 16 :=
    { query := fun i _ => e i
      decide := fun _ ans => decide (IsHalfspace (fun x => ans (e.symm x))) }
  refine ⟨PMF.pure A, ?_, ?_⟩
  · intro f hf hCf
    have heval : A.eval f = fun _ => true := by
      funext u
      simp only [DetNonAdaptiveTester.eval_eq, A, Equiv.apply_symm_apply, decide_eq_true_eq]
      exact hCf
    have h1 : nonAdaptiveAcceptProb (PMF.pure A) f hf = 1 := by
      rw [nonAdaptiveAcceptProb_pure, DetNonAdaptiveTester.acceptProb_eq, heval,
        show PMF.map (fun _ => true) (sampleDist f hf 0) = PMF.pure true from PMF.map_const _ true]
      simp
    rw [h1]; norm_num
  · intro f hf hfar
    have hnot : ¬ IsHalfspace f := fun hCf => by
      have h0 := relDistToClass_eq_zero_of_mem hCf
      linarith [farEpsilon_pos]
    have heval : A.eval f = fun _ => false := by
      funext u
      simp only [DetNonAdaptiveTester.eval_eq, A, Equiv.apply_symm_apply, decide_eq_false_iff_not]
      exact hnot
    have h0 : nonAdaptiveAcceptProb (PMF.pure A) f hf = 0 := by
      rw [nonAdaptiveAcceptProb_pure, DetNonAdaptiveTester.acceptProb_eq, heval,
        show PMF.map (fun _ => false) (sampleDist f hf 0) = PMF.pure false from
          PMF.map_const _ false]
      simp
    rw [h0]; norm_num

end Papers.arxiv_2511_06171
