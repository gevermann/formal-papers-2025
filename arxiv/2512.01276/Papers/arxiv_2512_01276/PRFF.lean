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
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Papers.arxiv_2512_01276.Defs

import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Computational.GGM.Evaluation
import CslibFrontier.Crypto.Computational.GGM.Reduction
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Crypto.Computational.Nonuniform.Advice
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.PseudorandomFunction.TruthTable
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

This module formalizes Section 2.4 (`def:prff`, `Prelims.tex:161-182`), Section 6
(`thm:computational-body`,
`Hardness.tex:28-36`), Section 6.3 (`lem:PRFF-to-hardnes-of-learning`, `Hardness.tex:277-318`), and
Section 6.4 (`thm:computational analogue of separations within samplable PAC formal`,
`Hardness.tex:337-351`):

- `NonuniformPRF` & `exists_nonuniformPRF_of_nonuniformOneWay`: GGM construction of pseudorandom
  functions secure against nonuniform (polynomially advised) adaptive oracle PPT adversaries from
  any `NonuniformOneWay` function.
- `PolyTimePACLearner` & `memorizePolyTimeLearner`: genuine strict-PPT PAC learners backed by
  `CslibFrontier` multi-tape Turing machine certificates.
- `lem_PRFF_to_hardness_of_learning`: Valiant's PRFF-to-learning reduction with nonuniform advice
  for arbitrary distributions `D` (`Hardness.tex:287-316`).
- `thm_computational_body`: conditional computational separation between samplable PAC and standard
  PAC assuming `ExplicitEvasiveConjecture` and nonuniform one-way functions (`Hardness.tex:28-36`,
  `Intro.tex:160-170`).
- `thm_computational_analogue_separations_within_samplable_PAC_formal`: computational hierarchy
  within samplable PAC using `lem_PRG_evasive_formal` and an explicit rejection-sampling circuit
  (`Hardness.tex:340-351`).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open Cslib.MachineLearning.PACLearning Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Nonuniform Pseudorandom Functions (`Prelims.tex:161-182`) -/

/-- The real PRF experiment against an adaptive oracle adversary with advice `advice n`. -/
noncomputable def prfRealGameWithAdvice (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (advice : ℕ → List Bool) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList n
  (adversary n (advice n)).run fun request => pure (prfOracle family n key request.2)

/-- The ideal PRF experiment against an adaptive oracle adversary with advice `advice n`. -/
noncomputable def prfIdealGameWithAdvice (adversary : OracleDistinguisher)
    (advice : ℕ → List Bool) (n : ℕ) : ProbComp Bool := do
  let table ← ProbComp.uniform (BitString n → BitString n)
  (adversary n (advice n)).run fun request => pure (randomFunctionOracle n table request.2)

/-- A length-preserving **nonuniform pseudorandom function family** (`Prelims.tex:161-180`):
deterministically computable in polynomial time, length-preserving, and
indistinguishable from a uniformly random function against every strict oracle PPT adversary
equipped with polynomially bounded advice. Taking the first bit `fun x => (family s x).headD false`
gives a Boolean PRFF `f_s : {0, 1}^n → {0, 1}`. -/
structure NonuniformPRF (family : List Bool → List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time evaluation from key and query. -/
  polyTime : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
    (encPair encBits encBits) encBits
  /-- Valid queries receive `n`-bit answers. -/
  length_eq : ∀ key query, query.length = key.length → (family key query).length = key.length
  /-- Security against all uniform oracle PPT adversaries with polynomially bounded advice. -/
  secure : ∀ (adversary : OracleDistinguisher), IsOraclePPT encBool adversary →
    ∀ (advice : ℕ → List Bool), PolynomiallyBounded (fun n => (advice n).length) →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (prfRealGameWithAdvice family adversary advice n))
        (ProbComp.eval (prfIdealGameWithAdvice adversary advice n)))

/-- Advised version of `GGM.sampleGame`, passing an advice word `adv` to `adversary n adv`. -/
private def advisedSampleGame (generator : List Bool → List Bool) (adversary : OracleDistinguisher)
    (n : ℕ) (adv : List Bool) (depth : ℕ) (values : List (List Bool)) : ProbComp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (OracleComp.withSampleList [] (fun expansion request =>
        GGM.expansionOracle generator (pure expansion) n depth request.2)))
    (adversary n adv)).run ([], values)

private theorem isPPTOn_advisedSampleGame {Caller : Type} {input : Caller ↪ List Bool}
    {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {width depth : Caller → ℕ} {adv : Caller → List Bool} {values : Caller → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hadv : ComputableInPolyTime adv input encBits)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hvalues : ComputableInPolyTime values input (encList encBits))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsPPTOn input encBool
      (fun a => advisedSampleGame generator adversary (width a) (adv a) (depth a) (values a)) := by
  refine (hadversary.run_interpret_withSampleList (operationEncoding := encFinEnum Unit)
    (stateEncoding := GGM.cacheEncoding) []
    (prepare := fun a => (width a, adv a)) (by fun_prop) (by fun_prop) (by fun_prop) hvalues
    (fun a cache => ∀ entry ∈ cache, entry.2.length ≤ 2 * width a) (by simp)
    (resources := fun a query => 4 * query.length + 4 * width a + 3) (by fun_prop) ?_).map
    (ComputableInPolyTime.fst _ _)
  intro a expansion request cache hcache result hresult
  obtain ⟨hcache', hreply, hgrowth⟩ := GGM.expansionOracle_bounds generator
    (pure expansion) (width a) (depth a) request.2 cache hcache result hresult
  exact ⟨hcache', by omega, by omega⟩

private noncomputable def advisedLevelTest (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) (adv : List Bool) (depth count : ℕ)
    (challenge : List Bool) : ProbComp Bool :=
  sequenceTest (BitString.sampleList (2 * n)) (generator <$> BitString.sampleList n) count
    (advisedSampleGame generator adversary n adv depth) challenge

private theorem isPPTOn_advisedLevelTest {Caller : Type} {input : Caller ↪ List Bool}
    {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {width depth count : Caller → ℕ} {adv challenge : Caller → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hadv : ComputableInPolyTime adv input encBits)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcount : ComputableInPolyTime count input encUnary)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsPPTOn input encBool (fun a =>
      advisedLevelTest generator adversary (width a) (adv a) (depth a) (count a)
        (challenge a)) := by
  have htest : IsPPTOn (encPair input (encList encBits)) encBool
      (fun pair => advisedSampleGame generator adversary (width pair.1) (adv pair.1)
        (depth pair.1) pair.2) :=
    isPPTOn_advisedSampleGame hgenerator (by polytime) (by polytime) (by polytime) (by polytime)
      hadversary
  unfold advisedLevelTest
  ppt

private noncomputable def advisedReduction (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (count : ℕ → ℕ) :
    (ℕ × List Bool) × List Bool → ProbComp Bool := fun ⟨⟨n, adv⟩, challenge⟩ => do
  let depth ← ProbComp.sampleDyadicIndex n
  if depth < n then advisedLevelTest generator adversary n adv depth (count n) challenge
  else pure false

private theorem isPPTOn_advisedReduction {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    IsPPTOn encAdvisedInput encBool (advisedReduction generator adversary count) := by
  have hlevel : IsPPTOn (encPair encAdvisedInput encUnary) encBool
      (fun pair => advisedLevelTest generator adversary pair.1.1.1 pair.1.1.2 pair.2
        (count pair.1.1.1) pair.1.2) :=
    isPPTOn_advisedLevelTest hgenerator (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) hadversary
  unfold advisedReduction
  ppt

/-- **GGM86 against nonuniform adversaries** (`Prelims.tex:182`): any `NonuniformOneWay` function
yields a length-preserving `NonuniformPRF`. -/
theorem exists_nonuniformPRF_of_nonuniformOneWay {f : List Bool → List Bool}
    (hf : NonuniformOneWay f) :
    ∃ family : List Bool → List Bool → List Bool, NonuniformPRF family := by
  obtain ⟨gen, hgen⟩ := hf.exists_nonuniformPRG_three_mul
  let gen2 : List Bool → List Bool := fun seed => (gen seed).take (2 * seed.length)
  have hgen2_pt : ComputableInPolyTime gen2 encBits encBits := by
    dsimp only [gen2]
    have hpoly := hgen.polyTime
    polytime
  have hgen2_len : ∀ seed, (gen2 seed).length = 2 * seed.length := fun seed => by
    simp [gen2, hgen.length_eq, Nat.min_eq_left (by omega : 2 * seed.length ≤ 3 * seed.length + 1)]
  have hgen2_sec : NonuniformlyIndistinguishable (generatorEnsemble gen2)
      (fun n => BitString.uniformList (2 * n)) := by
    intro advice hadvice
    have hmap := (hgen.secure advice hadvice).map (f := fun n word => word.take (2 * n))
      (by polytime)
    have hleft : (fun n => (generatorEnsemble gen n).map (fun word => word.take (2 * n))) =
        generatorEnsemble gen2 := by
      funext n
      simpa [gen2] using
        (generatorEnsemble_postprocess gen (fun n word => word.take (2 * n)) n).symm
    have hright : (fun n => (BitString.uniformList (3 * n + 1)).map
        (fun word => word.take (2 * n))) = fun n => BitString.uniformList (2 * n) := by
      funext n
      exact BitString.uniformList_take (by omega)
    rwa [hleft, hright] at hmap
  refine ⟨GGM.eval gen2, GGM.computableInPolyTime_eval hgen2_pt, fun key query _ =>
    GGM.length_eval (fun seed => by rw [hgen2_len]) key query, ?_⟩
  intro adversary hadversary advice hadvice
  obtain ⟨c_q, d_q, hqb⟩ := hadversary.query_bounds
  obtain ⟨c_a, d_a, hca⟩ := polynomiallyBounded_iff_le.mp hadvice
  let count : ℕ → ℕ := fun n => c_q * (n + c_a * (n + 1) ^ d_a + 2) ^ d_q
  have hcount_pt : ComputableInPolyTime count encUnary encUnary := by
    dsimp only [count]
    fun_prop
  have hred_ppt := isPPTOn_advisedReduction hgen2_pt hadversary hcount_pt
  have hneg_red := hgen2_sec advice hadvice (advisedReduction gen2 adversary count) hred_ppt
  have hpb_loss : PolynomiallyBounded fun n => dyadicSize n * dyadicSize (count n) := by
    dsimp only [count]
    fun_prop
  have hneg_mul := hneg_red.polynomiallyBounded_mul hpb_loss
  refine negligible_of_eventually_le hneg_mul (Filter.Eventually.of_forall fun n => ?_)
  let advFixed : OracleDistinguisher := fun m _ => adversary m (advice m)
  have hq_n : (advFixed n []).IsQueryBounded (count n) :=
    (hqb n (advice n)).1.mono (Nat.mul_le_mul_left c_q
      (Nat.pow_le_pow_left (by have := hca n; omega) d_q))
  have hadv_eq := GGM.reduction_advantage gen2 advFixed count n hq_n
  -- `prfRealGameWithAdvice`, `prfIdealGameWithAdvice`, and `advisedReduction` agree definitionally
  -- with the `advFixed` games.
  change Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval gen2) advFixed n))
      (ProbComp.eval (prfIdealGame id id advFixed n)) ≤ _
  dsimp only
  rw [hadv_eq, Nat.cast_mul]
  have hred_eq : GGM.reduction gen2 advFixed count n =
      fun word => advisedReduction gen2 adversary count ((n, advice n), word) := rfl
  have h1 : ProbComp.eval ((gen2 <$> BitString.sampleList n) >>=
      GGM.reduction gen2 advFixed count n) =
      distinguishingGame (generatorEnsemble gen2 n)
        (fun word => advisedReduction gen2 adversary count ((n, advice n), word)) := by
    rw [hred_eq, distinguishingGame_eq_bind, ProbComp.eval_bind, ProbComp.eval_map,
      BitString.eval_sampleList]
    rfl
  have h2 : ProbComp.eval (BitString.sampleList (2 * n) >>=
      GGM.reduction gen2 advFixed count n) =
      distinguishingGame (BitString.uniformList (2 * n))
        (fun word => advisedReduction gen2 adversary count ((n, advice n), word)) := by
    rw [hred_eq, distinguishingGame_eq_bind, ProbComp.eval_bind, BitString.eval_sampleList]
    rfl
  rw [h1, h2]

/-! ### Polynomial-Time PAC Learners (`Hardness.tex:33-35`) -/

/-- A polynomial-time randomized PAC learner backed by strict PPT (`IsPPTOn`) and polynomial-time
hypothesis evaluation (`ComputableInPolyTime`) certificates. -/
structure PolyTimePACLearner where
  /-- Hypothesis representation type. -/
  Hyp : Type
  /-- Binary encoding of hypotheses. -/
  encHyp : Hyp ↪ List Bool
  /-- Sample complexity schedule `m(n)` (computed in unary in polynomial time). -/
  sampleCount : ℕ → ℕ
  /-- Sample count is computable in unary in polynomial time. -/
  sampleCount_polyTime : ComputableInPolyTime sampleCount encUnary encUnary
  /-- Strict PPT learning algorithm mapping `(n, sample)` to a hypothesis. -/
  learn : ℕ → List (List Bool × Bool) → ProbComp Hyp
  /-- Strict PPT certificate for `learn`. -/
  learn_ppt : IsPPTOn (encPair encUnary (encList (encPair encBits encBool))) encHyp
    (Function.uncurry learn)
  /-- Deterministic hypothesis evaluator. -/
  eval : Hyp → List Bool → Bool
  /-- Polynomial-time certificate for `eval`. -/
  eval_polyTime : ComputableInPolyTime (fun p : Hyp × List Bool => eval p.1 p.2)
    (encPair encHyp encBits) encBool

/-- View a `PolyTimePACLearner` at input dimension `n` as an `RPACLearner n (L.sampleCount n)`. -/
noncomputable def PolyTimePACLearner.toRPACLearner (L : PolyTimePACLearner) (n : ℕ) :
    RPACLearner n (L.sampleCount n) :=
  fun S =>
    (ProbComp.eval (L.learn n (List.ofFn fun i => (List.ofFn (S i).1, (S i).2)))).map
      fun h x => L.eval h (List.ofFn x)

/-- Pointwise evaluation of `PolyTimePACLearner.toRPACLearner`. -/
theorem PolyTimePACLearner.toRPACLearner_apply (L : PolyTimePACLearner) (n : ℕ)
    (S : Fin (L.sampleCount n) → BitString n × Bool) :
    L.toRPACLearner n S =
      (ProbComp.eval (L.learn n (List.ofFn fun i => (List.ofFn (S i).1, (S i).2)))).map
        fun h x => L.eval h (List.ofFn x) := by rfl

/-- The memorization / default-zero learner as a genuine `PolyTimePACLearner`. -/
@[expose] def memorizePolyTimeLearner (m : ℕ → ℕ) (hm : ComputableInPolyTime m encUnary encUnary) :
    PolyTimePACLearner where
  Hyp := List (List Bool × Bool)
  encHyp := encList (encPair encBits encBool)
  sampleCount := m
  sampleCount_polyTime := hm
  learn := fun _ S => pure S
  learn_ppt := (ComputableInPolyTime.snd encUnary (encList (encPair encBits encBool))).isPPTOn
  eval := fun S x => S.any fun p => (p.1 == x) && p.2
  eval_polyTime := by
    have hS := ComputableInPolyTime.fst (encList (encPair encBits encBool)) encBits
    have hx := ComputableInPolyTime.snd (encList (encPair encBits encBool)) encBits
    exact ComputableInPolyTime.anyWithInput hS (by fun_prop)

/-- `memorizePolyTimeLearner` realizes `detToRPACLearner (memorizeLearner n (m n))` identically. -/
theorem memorizePolyTimeLearner_toRPACLearner (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) (n : ℕ) :
    (memorizePolyTimeLearner m hm).toRPACLearner n =
      detToRPACLearner (memorizeLearner n (m n)) := by
  refine funext fun (S : Fin (m n) → BitString n × Bool) => ?_
  rw [detToRPACLearner_apply]
  dsimp only [PolyTimePACLearner.toRPACLearner, memorizePolyTimeLearner]
  simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_apply]
  congr 1
  funext x
  rw [memorizeLearner_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true, List.mem_ofFn,
    exists_exists_eq_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hxi, hyi⟩
    refine ⟨i, ?_, hyi⟩
    funext j
    have := congrArg (fun l : List Bool => l[j.1]?) hxi
    simpa using this
  · rintro ⟨i, hxi, hyi⟩
    exact ⟨i, by rw [hxi], hyi⟩

/-- Standard PAC learning to error `ε` (with confidence `2/3`) implies expected error at most
`ε + 1/3`. -/
theorem expectedError_le_of_pacLearnsOver {n m : ℕ} {A : RPACLearner n m}
    {C : ConceptClass (BitString n) Bool} {D : PMF (BitString n)} {ε : ℝ}
    (hPAC : PACLearnsOver A C D ε) {f : BooleanFunction n} (hf : f ∈ C) :
    expectedError A D f ≤ ε + 1 / 3 := by
  classical
  let μ := (labeledSampleDist D f m).bind A
  let good : Finset (BooleanFunction n) := Finset.univ.filter fun h => trueError D f h ≤ ε
  have hgood_prob : (2 / 3 : ℝ) ≤ ∑ h ∈ good, (μ h).toReal := by
    have h1 := hPAC f hf
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ =>
        ne_top_of_le_ne_top (PMF.apply_ne_top _ x) (Set.indicator_le_self _ _ x))] at h1
    have hsum : ∑ h : BooleanFunction n,
        ({h | trueError D f h ≤ ε}.indicator μ h).toReal = ∑ h ∈ good, (μ h).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : trueError D f h ≤ ε <;> simp [Set.indicator, hh]
    linarith
  have htot : ∑ h : BooleanFunction n, (μ h).toReal = 1 := Cslib.Probability.PMF.sum_toReal μ
  have hbad_prob : ∑ h ∈ goodᶜ, (μ h).toReal ≤ 1 / 3 := by
    have hadd := Finset.sum_add_sum_compl good (fun h => (μ h).toReal)
    linarith
  rw [expectedError_eq_sum]
  rw [← Finset.sum_add_sum_compl good]
  have h1 : ∑ h ∈ good, (μ h).toReal * trueError D f h ≤ ε := by
    calc ∑ h ∈ good, (μ h).toReal * trueError D f h
        ≤ ∑ h ∈ good, (μ h).toReal * ε := Finset.sum_le_sum fun h hh =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hh).2 ENNReal.toReal_nonneg
      _ = (∑ h ∈ good, (μ h).toReal) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ε := by
          have hle1 : ∑ h ∈ good, (μ h).toReal ≤ 1 := by
            rw [← htot]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          have hε0 : 0 ≤ ε := by
            by_cases hne : good.Nonempty
            · obtain ⟨h, hh⟩ := hne
              exact (trueError_nonneg D f h).trans (Finset.mem_filter.mp hh).2
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hgood_prob
              linarith
          exact mul_le_mul_of_nonneg_right hle1 hε0
      _ = ε := one_mul ε
  have h2 : ∑ h ∈ goodᶜ, (μ h).toReal * trueError D f h ≤ 1 / 3 := by
    calc ∑ h ∈ goodᶜ, (μ h).toReal * trueError D f h
        ≤ ∑ h ∈ goodᶜ, (μ h).toReal * 1 := Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (trueError_le_one D f h) ENNReal.toReal_nonneg
      _ = ∑ h ∈ goodᶜ, (μ h).toReal := by simp
      _ ≤ 1 / 3 := hbad_prob
  linarith

/-! ### Lemma `lem:PRFF-to-hardnes-of-learning` (`Hardness.tex:287-316`) -/

/-- The uniform oracle PPT distinguisher built from a `PolyTimePACLearner`: given `(n, aux)`, it
slices `aux` into `m(n) + 1` query points `x_0, ..., x_m ∈ {0, 1}^n`, queries the oracle on all
`m + 1` points, runs `L.learn` on the first `m` labeled pairs, and checks whether the learned
hypothesis predicts the `(m + 1)`-th label. -/
def prffDistinguisher (L : PolyTimePACLearner) : OracleDistinguisher := fun n aux => do
  let m := L.sampleCount n
  let words : List (List Bool) :=
    (List.range (m + 1)).map fun i => (aux.drop (i * n)).take n
  let labels ← KabanetsCai.queryTable words
  let train : List (List Bool × Bool) := (words.take m).zip (labels.take m)
  (fun h => L.eval h (words.getD m []) == labels.getD m false) <$>
    ProbOracleComp.sample (L.learn n train)

/-- `prffDistinguisher L` is strict oracle PPT. -/
theorem isOraclePPT_prffDistinguisher (L : PolyTimePACLearner) :
    IsOraclePPT encBool (prffDistinguisher L) := by
  have hm := L.sampleCount_polyTime
  have hwords : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (L.sampleCount p.1 + 1)).map fun i => (p.2.drop (i * p.1)).take p.1)
      (encPair encUnary encBits) (encList encBits) := by
    have hrange : ComputableInPolyTime
        (fun p : ℕ × List Bool => List.range (L.sampleCount p.1 + 1))
        (encPair encUnary encBits) (encList encUnary) := by fun_prop
    exact ComputableInPolyTime.mapWithInput hrange (by fun_prop)
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        KabanetsCai.queryTable
          ((List.range (L.sampleCount p.1 + 1)).map fun i => (p.2.drop (i * p.1)).take p.1)) :=
    KabanetsCai.isOraclePPTOn_queryTable.preprocess hwords
  have htrain : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (q.1.1,
          (((List.range (L.sampleCount q.1.1 + 1)).map fun i =>
            (q.1.2.drop (i * q.1.1)).take q.1.1).take (L.sampleCount q.1.1)).zip
            (q.2.take (L.sampleCount q.1.1))))
      (encPair (encPair encUnary encBits) encBits)
      (encPair encUnary (encList (encPair encBits encBool))) := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hq2 := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hq1
    have hms := hm.comp hn
    have hw := hwords.comp hq1
    have hwt := ComputableInPolyTime.listTakeWithInput hw hms
    have hlt := ComputableInPolyTime.bitsToList.comp
      (ComputableInPolyTime.bitsTakeWithInput hq2 hms)
    exact hn.prod ((ComputableInPolyTime.zip encBits encBool).comp (hwt.prod hlt))
  have hlearn_oracle : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair encUnary encBits) encBits) L.encHyp
      (fun q => ProbOracleComp.sample (L.learn q.1.1
        ((((List.range (L.sampleCount q.1.1 + 1)).map fun i =>
            (q.1.2.drop (i * q.1.1)).take q.1.1).take (L.sampleCount q.1.1)).zip
          (q.2.take (L.sampleCount q.1.1))))) :=
    (L.learn_ppt.preprocess htrain).isOraclePPTOn (Operation := Unit)
  have hstep2 : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair encUnary encBits) encBits) encBool
      (fun q =>
        (fun h => L.eval h
          (((List.range (L.sampleCount q.1.1 + 1)).map fun i =>
            (q.1.2.drop (i * q.1.1)).take q.1.1).getD (L.sampleCount q.1.1) []) ==
          q.2.getD (L.sampleCount q.1.1) false) <$>
        ProbOracleComp.sample (L.learn q.1.1
          ((((List.range (L.sampleCount q.1.1 + 1)).map fun i =>
              (q.1.2.drop (i * q.1.1)).take q.1.1).take (L.sampleCount q.1.1)).zip
            (q.2.take (L.sampleCount q.1.1))))) := by
    refine hlearn_oracle.map_with (f := fun q h =>
      L.eval h
        (((List.range (L.sampleCount q.1.1 + 1)).map fun i =>
          (q.1.2.drop (i * q.1.1)).take q.1.1).getD (L.sampleCount q.1.1) []) ==
        q.2.getD (L.sampleCount q.1.1) false) ?_
    have hq := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) L.encHyp
    have hh := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBits) L.encHyp
    have hq1 := (ComputableInPolyTime.fst (encPair encUnary encBits) encBits).comp hq
    have hq2 := (ComputableInPolyTime.snd (encPair encUnary encBits) encBits).comp hq
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hq1
    have hms := hm.comp hn
    have hw := hwords.comp hq1
    have hxtest := (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hw.prod hms)
    have hytest := ComputableInPolyTime.bitsGetDWithInput hq2 hms false
    have hev := L.eval_polyTime.comp (hh.prod hxtest)
    fun_prop
  exact (hq.bind_with hstep2).isOraclePPT

/-- Encode a tuple `xs : Fin (m + 1) → BitString n` as a flat raw bitstring of length
`(m + 1) * n`. -/
private def encodePoints {n m : ℕ} (xs : Fin (m + 1) → BitString n) : List Bool :=
  (List.ofFn fun i : Fin (m + 1) => List.ofFn (xs i)).flatten

private theorem length_encodePoints {n m : ℕ} (xs : Fin (m + 1) → BitString n) :
    (encodePoints xs).length = (m + 1) * n := by
  simp only [encodePoints, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn]
  have hconst : (List.ofFn fun _ : Fin (m + 1) => n) = List.replicate (m + 1) n :=
    List.ext_getElem (by simp) fun j _ _ => by simp only [List.getElem_ofFn, List.getElem_replicate]
  rw [hconst, List.sum_replicate, smul_eq_mul]

private theorem decode_encodePoints {n m : ℕ} (xs : Fin (m + 1) → BitString n) :
    ((List.range (m + 1)).map fun i => ((encodePoints xs).drop (i * n)).take n) =
      List.ofFn (fun i : Fin (m + 1) => List.ofFn (xs i)) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let L := List.ofFn fun j : Fin (m + 1) => List.ofFn (xs j)
  have hsplit : encodePoints xs =
      (L.take i).flatten ++ List.ofFn (xs ⟨i, hi1⟩) ++ (L.drop (i + 1)).flatten := by
    have h1 : L = L.take i ++ L[i]'(by simp [L, hi1]) :: L.drop (i + 1) := by
      have := List.take_append_drop i L
      rw [List.drop_eq_getElem_cons (by simp [L, hi1])] at this
      exact this.symm
    have hget : L[i]'(by simp [L, hi1]) = List.ofFn (xs ⟨i, hi1⟩) := by
      simp only [L, List.getElem_ofFn]
    change L.flatten = _
    conv_lhs => rw [h1]
    rw [hget, List.flatten_append, List.flatten_cons, ← List.append_assoc]
  have hpref_len : (L.take i).flatten.length = i * n := by
    rw [List.length_flatten, List.map_take]
    simp only [L, List.map_ofFn, Function.comp_def, List.length_ofFn]
    have hconst : (List.ofFn fun _ : Fin (m + 1) => n) = List.replicate (m + 1) n :=
      List.ext_getElem (by simp) fun j _ _ => by
        simp only [List.getElem_ofFn, List.getElem_replicate]
    rw [hconst, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hi1),
      List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.append_assoc, ← hpref_len, List.drop_left, List.take_left' (by simp)]

/-- Evaluating `prffDistinguisher L` on a deterministic oracle `oracle` and encoded points
`encodePoints xs` runs `L.toRPACLearner` on the labeled first `m` points and checks agreement on
the `(m + 1)`-th point. -/
private theorem eval_prffDistinguisher_deterministic (L : PolyTimePACLearner) {n : ℕ}
    (xs : Fin (L.sampleCount n + 1) → BitString n) (oracle : List Bool → List Bool) :
    ProbComp.eval ((prffDistinguisher L n (encodePoints xs)).run
        fun req => pure (oracle req.2)) =
      (L.toRPACLearner n (fun i => (xs i.castSucc,
        (oracle (List.ofFn (xs i.castSucc))).headD false))).map
        fun h => (h (xs (Fin.last _)) == (oracle (List.ofFn (xs (Fin.last _)))).headD false) := by
  let m := L.sampleCount n
  have hwords := decode_encodePoints xs
  unfold prffDistinguisher
  simp only [ProbOracleComp.run, OracleComp.interpret_bind, OracleComp.interpret_map,
    KabanetsCai.interpret_queryTable, ProbOracleComp.interpret_sample, ProbComp.interpret_unifFin,
    hwords, pure_bind]
  rw [ProbComp.eval_map]
  simp only [PolyTimePACLearner.toRPACLearner, PMF.map_comp, Function.comp_def]
  have htrain :
      ((List.ofFn fun i : Fin (m + 1) => List.ofFn (xs i)).take m).zip
        (((List.ofFn fun i : Fin (m + 1) => List.ofFn (xs i)).map
          fun word => (oracle word).headD false).take m) =
      List.ofFn fun i : Fin m =>
        (List.ofFn (xs i.castSucc), (oracle (List.ofFn (xs i.castSucc))).headD false) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_zip, List.getElem_take, List.getElem_map, List.getElem_ofFn]
    rfl
  have hxlast : (List.ofFn fun i : Fin (m + 1) => List.ofFn (xs i)).getD m [] =
      List.ofFn (xs (Fin.last m)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
    simp only [List.getElem_ofFn, Fin.last]
  have hylast : ((List.ofFn fun i : Fin (m + 1) => List.ofFn (xs i)).map
      fun word => (oracle word).headD false).getD m false =
      (oracle (List.ofFn (xs (Fin.last m)))).headD false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
    simp only [List.getElem_map, List.getElem_ofFn, Fin.last]
  rw [htrain, hxlast, hylast]

/-- **Lemma `lem:PRFF-to-hardnes-of-learning`** (`Hardness.tex:287-316`): if a polynomial-time
PAC learner `L` learns the Boolean PRFF `{f_s(x) = (family s x).headD false}` over `D n` with
average expected error at most `ε n`, then there exists polynomially bounded advice `advice` for
the uniform oracle PPT distinguisher `prffDistinguisher L` achieving advantage at least
`1 / 2 - ε n - α n / 2` at every `n ≥ 1`, where `α n` is the collision probability
`Pr_{x_1,...,x_{m+1} ~ D n}[x_{m+1} ∈ {x_1,...,x_m}]`. -/
theorem lem_PRFF_to_hardness_of_learning
    (family : List Bool → List Bool → List Bool)
    (L : PolyTimePACLearner) (D : ∀ n, PMF (BitString n)) (ε : ℕ → ℝ)
    (hlearn : ∀ n ≥ 1,
      (∑ s : BitString n,
        (PMF.uniformOfFintype (BitString n) s).toReal *
          expectedError (L.toRPACLearner n) (D n)
            (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)) ≤ ε n) :
    ∃ advice : ℕ → List Bool,
      PolynomiallyBounded (fun n => (advice n).length) ∧
      ∀ n ≥ 1,
        let α : ℝ := ((PMF.iid (D n) (L.sampleCount n + 1)).toOuterMeasure
          {xs | ∃ i : Fin (L.sampleCount n), xs i.castSucc = xs (Fin.last _)}).toReal
        1 / 2 - ε n - α / 2 ≤
          (Game.advantage
            (ProbComp.eval (prfRealGameWithAdvice family (prffDistinguisher L) advice n))
            (ProbComp.eval (prfIdealGameWithAdvice (prffDistinguisher L) advice n)) : ℝ) := by
  classical
  -- Helper: for fixed `n ≥ 1`, average signed advantage over `xs ~ D^{m+1}` is `≥ 1/2 - ε n - α/2`.
  have hexists_n : ∀ n : ℕ, 1 ≤ n →
      ∃ xs : Fin (L.sampleCount n + 1) → BitString n,
        let adv := fun _ : ℕ => encodePoints xs
        let α : ℝ := ((PMF.iid (D n) (L.sampleCount n + 1)).toOuterMeasure
          {ys | ∃ i : Fin (L.sampleCount n), ys i.castSucc = ys (Fin.last _)}).toReal
        1 / 2 - ε n - α / 2 ≤
          (Game.succProbability
            (ProbComp.eval (prfRealGameWithAdvice family (prffDistinguisher L) adv n)) : ℝ) -
          (Game.succProbability
            (ProbComp.eval (prfIdealGameWithAdvice (prffDistinguisher L) adv n)) : ℝ) := by
    intro n hn
    let m := L.sampleCount n
    let μ := PMF.iid (D n) (m + 1)
    let pReal (xs : Fin (m + 1) → BitString n) : ℝ :=
      (Game.succProbability (ProbComp.eval
        (prfRealGameWithAdvice family (prffDistinguisher L) (fun _ => encodePoints xs) n)) : ℝ)
    let pIdeal (xs : Fin (m + 1) → BitString n) : ℝ :=
      (Game.succProbability (ProbComp.eval
        (prfIdealGameWithAdvice (prffDistinguisher L) (fun _ => encodePoints xs) n)) : ℝ)
    -- Step 1: `∑ xs, μ(xs) * pReal(xs) = 1 - E_s[expectedError] ≥ 1 - ε n`.
    have hreal_avg : 1 - ε n ≤ ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal * pReal xs := by
      have hreal_pt : ∀ xs : Fin (m + 1) → BitString n,
          pReal xs = ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal *
            ∑ h : BooleanFunction n,
              ((L.toRPACLearner n (fun i =>
                (xs i.castSucc, (family (List.ofFn s) (List.ofFn (xs i.castSucc))).headD false)))
                h).toReal *
              if h (xs (Fin.last m)) =
                (family (List.ofFn s) (List.ofFn (xs (Fin.last m)))).headD false
              then (1 : ℝ) else 0 := by
        intro xs
        dsimp only [pReal]
        rw [Game.coe_succProbability]
        dsimp only [prfRealGameWithAdvice]
        rw [ProbComp.eval_bind, BitString.eval_sampleList]
        have hunif_eq : BitString.uniformList n =
            (PMF.uniformOfFintype (BitString n)).map List.ofFn := rfl
        rw [hunif_eq, PMF.bind_map, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ENNReal.toReal_mul]
        congr 1
        dsimp only [Function.comp_apply]
        rw [eval_prffDistinguisher_deterministic]
        have horac : ∀ y : BitString n,
            (prfOracle family n (List.ofFn s) (List.ofFn y)).headD false =
              (family (List.ofFn s) (List.ofFn y)).headD false := fun y => by
          simp [prfOracle]
        simp_rw [horac]
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases heq : h (xs (Fin.last (L.sampleCount n))) =
            (family (List.ofFn s) (List.ofFn (xs (Fin.last (L.sampleCount n))))).headD false
        · have heq' : (true = (h (xs (Fin.last (L.sampleCount n))) ==
              (family (List.ofFn s) (List.ofFn (xs (Fin.last (L.sampleCount n))))).headD false)) :=
            (beq_iff_eq.mpr heq).symm
          rw [ite_eq_left heq', ite_eq_left heq, mul_one]
        · have heq' : ¬ (true = (h (xs (Fin.last (L.sampleCount n))) ==
              (family (List.ofFn s) (List.ofFn (xs (Fin.last (L.sampleCount n))))).headD false)) :=
            fun hc => heq (beq_iff_eq.mp hc.symm)
          rw [ite_eq_right heq', ite_eq_right heq, ENNReal.toReal_zero, mul_zero]
      simp_rw [hreal_pt]
      have hswap : ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal *
            ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal *
              ∑ h : BooleanFunction n,
                ((L.toRPACLearner n (fun i =>
                  (xs i.castSucc, (family (List.ofFn s) (List.ofFn (xs i.castSucc))).headD false)))
                  h).toReal *
                (if h (xs (Fin.last m)) =
                  (family (List.ofFn s) (List.ofFn (xs (Fin.last m)))).headD false
                then (1 : ℝ) else 0) =
          ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal *
            (1 - expectedError (L.toRPACLearner n) (D n)
              (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)) := by
        have hdist : ∀ xs : Fin (m + 1) → BitString n,
            (μ xs).toReal *
              ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i =>
                    (xs i.castSucc,
                      (family (List.ofFn s) (List.ofFn (xs i.castSucc))).headD false))) h).toReal *
                  (if h (xs (Fin.last m)) =
                    (family (List.ofFn s) (List.ofFn (xs (Fin.last m)))).headD false
                  then (1 : ℝ) else 0) =
            ∑ s : BitString n,
              (μ xs).toReal * ((PMF.uniformOfFintype (BitString n) s).toReal *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i =>
                    (xs i.castSucc,
                      (family (List.ofFn s) (List.ofFn (xs i.castSucc))).headD false))) h).toReal *
                  (if h (xs (Fin.last m)) =
                    (family (List.ofFn s) (List.ofFn (xs (Fin.last m)))).headD false
                  then (1 : ℝ) else 0)) := fun _ => Finset.mul_sum ..
        simp_rw [hdist]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hreord :
            ∑ xs : Fin (m + 1) → BitString n,
              (μ xs).toReal * ((PMF.uniformOfFintype (BitString n) s).toReal *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i =>
                    (xs i.castSucc,
                      (family (List.ofFn s) (List.ofFn (xs i.castSucc))).headD false))) h).toReal *
                  if h (xs (Fin.last m)) =
                    (family (List.ofFn s) (List.ofFn (xs (Fin.last m)))).headD false
                  then (1 : ℝ) else 0) =
            (PMF.uniformOfFintype (BitString n) s).toReal *
              ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i =>
                    (xs i.castSucc,
                      (family (List.ofFn s) (List.ofFn (xs i.castSucc))).headD false))) h).toReal *
                  if h (xs (Fin.last m)) =
                    (family (List.ofFn s) (List.ofFn (xs (Fin.last m)))).headD false
                  then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xs _ => by ring
        rw [hreord]
        congr 1
        let f_s : BooleanFunction n := fun x => (family (List.ofFn s) (List.ofFn x)).headD false
        let e : (Fin (m + 1) → BitString n) ≃ BitString n × (Fin m → BitString n) :=
          { toFun := fun xs => (xs (Fin.last m), fun i => xs i.castSucc)
            invFun := fun p => Fin.snoc p.2 p.1
            left_inv := fun xs => by
              funext j
              refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc]
            right_inv := fun p =>
              Prod.ext (by simp [Fin.snoc]) (funext fun i => by simp [Fin.snoc]) }
        have hmu_split : ∀ xs : Fin (m + 1) → BitString n,
            (μ xs).toReal =
              (D n (xs (Fin.last m))).toReal *
                (PMF.iid (D n) m (fun i : Fin m => xs i.castSucc)).toReal := fun xs => by
          simp only [μ, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_castSucc,
            ENNReal.toReal_mul, mul_comm]
        have hsum_eq : ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal *
            ∑ h : BooleanFunction n,
              ((L.toRPACLearner n (fun i => (xs i.castSucc, f_s (xs i.castSucc)))) h).toReal *
              (if h (xs (Fin.last m)) = f_s (xs (Fin.last m)) then (1 : ℝ) else 0) =
            1 - expectedError (L.toRPACLearner n) (D n) f_s := by
          -- Reindex via `e : (Fin (m+1) → BitString n) ≃ BitString n × (Fin m → BitString n)`.
          have hbij := Fintype.sum_equiv e
            (fun xs => (μ xs).toReal *
              ∑ h : BooleanFunction n,
                ((L.toRPACLearner n (fun i => (xs i.castSucc, f_s (xs i.castSucc)))) h).toReal *
                (if h (xs (Fin.last m)) = f_s (xs (Fin.last m)) then (1 : ℝ) else 0))
            (fun p => ((D n p.1).toReal * (PMF.iid (D n) m p.2).toReal) *
              ∑ h : BooleanFunction n,
                ((L.toRPACLearner n (fun i => (p.2 i, f_s (p.2 i)))) h).toReal *
                (if h p.1 = f_s p.1 then (1 : ℝ) else 0))
            (fun xs => by
              rw [hmu_split xs]
              rfl)
          rw [hbij, Fintype.sum_prod_type]
          -- Swap `x` inside `h` and `ys`.
          have hrew : ∑ x : BitString n, ∑ ys : Fin m → BitString n,
              ((D n x).toReal * (PMF.iid (D n) m ys).toReal) *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i => (ys i, f_s (ys i)))) h).toReal *
                  (if h x = f_s x then (1 : ℝ) else 0) =
              ∑ ys : Fin m → BitString n, (PMF.iid (D n) m ys).toReal *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i => (ys i, f_s (ys i)))) h).toReal *
                  (1 - trueError (D n) f_s h) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ys _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            have h1sub : 1 - trueError (D n) f_s h =
                ∑ x : BitString n, (D n x).toReal * (if h x = f_s x then 1 else 0) := by
              rw [trueError_eq_sum]
              conv_lhs => rw [← probOfSet_univ (D n), probOfSet_eq_sum]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hfx : h x = f_s x
              · rw [ite_eq_left hfx, ite_eq_right (not_not.mpr hfx.symm)]; ring
              · rw [ite_eq_right hfx, ite_eq_left (Ne.symm hfx)]; ring
            rw [h1sub, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew]
          -- Expand `1 - trueError` and match `expectedError`.
          have hE : expectedError (L.toRPACLearner n) (D n) f_s =
              ∑ ys : Fin m → BitString n, (PMF.iid (D n) m ys).toReal *
                ∑ h : BooleanFunction n,
                  ((L.toRPACLearner n (fun i => (ys i, f_s (ys i)))) h).toReal *
                  trueError (D n) f_s h := by
            rw [expectedError_eq_sum, labeledSampleDist_eq_map]
            simp_rw [PMF.bind_map, PMF.bind_apply, Function.comp_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
                (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ys _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          rw [hE]
          have h1 : ∑ ys : Fin m → BitString n, (PMF.iid (D n) m ys).toReal *
              ∑ h : BooleanFunction n,
                ((L.toRPACLearner n (fun i => (ys i, f_s (ys i)))) h).toReal * 1 = 1 := by
            simp_rw [mul_one, Cslib.Probability.PMF.sum_toReal, mul_one]
            exact Cslib.Probability.PMF.sum_toReal _
          conv_rhs => rw [← h1]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ys _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun h _ => by ring
        simpa [f_s] using hsum_eq
      rw [hswap]
      have hsum_unif : ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal = 1 :=
        Cslib.Probability.PMF.sum_toReal _
      have hsplit : ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal *
          (1 - expectedError (L.toRPACLearner n) (D n)
            (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)) =
          1 - ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal *
            expectedError (L.toRPACLearner n) (D n)
              (fun x => (family (List.ofFn s) (List.ofFn x)).headD false) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_unif]
      rw [hsplit]
      linarith [hlearn n hn]
    -- Step 2: `pIdeal(xs) = 1/2` whenever `xs (Fin.last m) ∉ {xs i.castSucc | i}`, else `≤ 1`.
    have hideal_fresh : ∀ xs : Fin (m + 1) → BitString n,
        (∀ i : Fin m, xs i.castSucc ≠ xs (Fin.last m)) → pIdeal xs = 1 / 2 := by
      intro xs hfresh
      dsimp only [pIdeal]
      rw [Game.coe_succProbability]
      dsimp only [prfIdealGameWithAdvice]
      rw [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      -- Project `table : BitString n → BitString n` to its 0-th bit `g : BitString n → Bool`.
      let h0 : Fin n := ⟨0, hn⟩
      let proj : (BitString n → BitString n) → (BitString n → Bool) := fun tbl x => tbl x h0
      have horac_ideal : ∀ (tbl : BitString n → BitString n) (y : BitString n),
          (randomFunctionOracle n tbl (List.ofFn y)).headD false = proj tbl y := fun tbl y => by
        simp only [randomFunctionOracle, List.length_ofFn, ↓reduceIte, proj]
        have hof : BitString.ofList n (List.ofFn y) = y := by funext j; simp [BitString.ofList]
        rw [hof, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn]
        simp [show 0 < n by omega, h0]
      have hpt : ∀ tbl : BitString n → BitString n,
          ((PMF.uniformOfFintype (BitString n → BitString n) tbl) *
            ProbComp.eval ((prffDistinguisher L n (encodePoints xs)).run
              fun req => pure (randomFunctionOracle n tbl req.2)) true).toReal =
          (PMF.uniformOfFintype (BitString n → BitString n) tbl).toReal *
            ∑ h : BooleanFunction n,
              ((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal *
              (if h (xs (Fin.last m)) = proj tbl (xs (Fin.last m)) then (1 : ℝ) else 0) := by
        intro tbl
        rw [ENNReal.toReal_mul, eval_prffDistinguisher_deterministic]
        simp_rw [horac_ideal]
        congr 1
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases heq : h (xs (Fin.last m)) = proj tbl (xs (Fin.last m))
        · simp [heq, m]
        · simp [heq, m]
      simp_rw [hpt]
      -- Flip bit `h0` at `x_last = xs (Fin.last m)` via an involution on `BitString n → BitString
      -- n`.
      let xlast := xs (Fin.last m)
      let flipTbl (tbl : BitString n → BitString n) : BitString n → BitString n :=
        fun x j => if x = xlast ∧ j = h0 then !(tbl x j) else tbl x j
      have hflip_inv : Function.Involutive flipTbl := fun tbl => by
        funext x j; dsimp only [flipTbl]; split_ifs <;> simp
      have hflip_eq_prev : ∀ (tbl : BitString n → BitString n) (i : Fin m),
          proj (flipTbl tbl) (xs i.castSucc) = proj tbl (xs i.castSucc) := fun tbl i => by
        simp [proj, flipTbl, xlast, hfresh i]
      have hflip_ne_last : ∀ tbl : BitString n → BitString n,
          proj (flipTbl tbl) xlast = !(proj tbl xlast) := fun tbl => by
        simp [proj, flipTbl]
      let term (tbl : BitString n → BitString n) : ℝ :=
        (PMF.uniformOfFintype (BitString n → BitString n) tbl).toReal *
          ∑ h : BooleanFunction n,
            ((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal *
            (if h xlast = proj tbl xlast then (1 : ℝ) else 0)
      have hpair : ∀ tbl, term tbl + term (flipTbl tbl) =
          (PMF.uniformOfFintype (BitString n → BitString n) tbl).toReal := fun tbl => by
        dsimp only [term]
        have hunif_same : PMF.uniformOfFintype (BitString n → BitString n) (flipTbl tbl) =
            PMF.uniformOfFintype (BitString n → BitString n) tbl := by
          simp [PMF.uniformOfFintype_apply]
        rw [hunif_same, ← mul_add]
        simp_rw [hflip_eq_prev, hflip_ne_last]
        rw [← Finset.sum_add_distrib]
        have h1 : ∑ h : BooleanFunction n,
            (((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal *
              (if h xlast = proj tbl xlast then (1 : ℝ) else 0) +
            ((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal *
              (if h xlast = !(proj tbl xlast) then (1 : ℝ) else 0)) = 1 := by
          have : ∀ h : BooleanFunction n,
              ((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal *
                (if h xlast = proj tbl xlast then (1 : ℝ) else 0) +
              ((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal *
                (if h xlast = !(proj tbl xlast) then (1 : ℝ) else 0) =
              ((L.toRPACLearner n (fun i => (xs i.castSucc, proj tbl (xs i.castSucc)))) h).toReal :=
            fun h => by cases h xlast <;> cases proj tbl xlast <;> simp
          simp_rw [this]
          exact Cslib.Probability.PMF.sum_toReal _
        rw [h1, mul_one]
      have h2sum : (∑ tbl, term tbl) + (∑ tbl, term tbl) = 1 := by
        have hbij : ∑ tbl, term (flipTbl tbl) = ∑ tbl, term tbl :=
          Fintype.sum_equiv hflip_inv.toPerm _ _ fun _ => rfl
        conv_lhs => rhs; rw [← hbij]
        rw [← Finset.sum_add_distrib]
        simp_rw [hpair]
        exact Cslib.Probability.PMF.sum_toReal _
      change ∑ tbl, term tbl = 1 / 2
      linarith
    have hideal_le_one : ∀ xs, pIdeal xs ≤ 1 := fun xs => by
      dsimp only [pIdeal]
      rw [Game.coe_succProbability]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ true)
    let α : ℝ := (μ.toOuterMeasure
      {ys | ∃ i : Fin m, ys i.castSucc = ys (Fin.last m)}).toReal
    have hideal_avg : ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal * pIdeal xs ≤
        1 / 2 + α / 2 := by
      let coll : Finset (Fin (m + 1) → BitString n) :=
        Finset.univ.filter fun xs => ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)
      have hα_eq : α = ∑ xs ∈ coll, (μ xs).toReal := by
        dsimp only [α, coll]
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum (fun x _ =>
            ne_top_of_le_ne_top (PMF.apply_ne_top _ x) (Set.indicator_le_self _ _ x)),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun xs _ => ?_
        by_cases h : ∃ i : Fin m, xs i.castSucc = xs (Fin.last m) <;> simp [Set.indicator, h]
      have htot : ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal = 1 :=
        Cslib.Probability.PMF.sum_toReal μ
      have hcompl : ∑ xs ∈ collᶜ, (μ xs).toReal = 1 - α := by
        have := Finset.sum_add_sum_compl coll (fun xs => (μ xs).toReal)
        linarith
      rw [← Finset.sum_add_sum_compl coll]
      have h1 : ∑ xs ∈ coll, (μ xs).toReal * pIdeal xs ≤ α := by
        rw [hα_eq]
        exact Finset.sum_le_sum fun xs _ =>
          (mul_le_mul_of_nonneg_left (hideal_le_one xs) ENNReal.toReal_nonneg).trans (by simp)
      have h2 : ∑ xs ∈ collᶜ, (μ xs).toReal * pIdeal xs = (1 - α) * (1 / 2) := by
        rw [← hcompl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xs hxs => ?_
        have hfresh : ∀ i : Fin m, xs i.castSucc ≠ xs (Fin.last m) := by
          have hnc : xs ∉ coll := Finset.mem_compl.mp hxs
          simp only [coll, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnc
          exact hnc
        rw [hideal_fresh xs hfresh]
      linarith
    -- Step 3: averaging picks a deterministic tuple `xs*` with signed advantage `≥ 1/2 - ε n -
    -- α/2`.
    have hdiff_avg : 1 / 2 - ε n - α / 2 ≤
        ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal * (pReal xs - pIdeal xs) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    change ∃ xs : Fin (m + 1) → BitString n, 1 / 2 - ε n - α / 2 ≤ pReal xs - pIdeal xs
    by_contra hall
    push Not at hall
    have hlt : ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal * (pReal xs - pIdeal xs) <
        ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal * (1 / 2 - ε n - α / 2) := by
      have hne : (Finset.univ.filter fun xs : Fin (m + 1) →
        BitString n => 0 < (μ xs).toReal).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : ∑ xs : Fin (m + 1) → BitString n, (μ xs).toReal = 0 :=
          Finset.sum_eq_zero fun xs _ => by
            have hnot : ¬ 0 < (μ xs).toReal := by
              intro hp
              have hmem : xs ∈ Finset.univ.filter fun y => 0 < (μ y).toReal :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
              rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
            linarith [ENNReal.toReal_nonneg (a := μ xs)]
        linarith [Cslib.Probability.PMF.sum_toReal μ]
      obtain ⟨xs0, hxs0⟩ := hne
      have hpos0 : 0 < (μ xs0).toReal := (Finset.mem_filter.mp hxs0).2
      exact Finset.sum_lt_sum
        (fun xs _ => mul_le_mul_of_nonneg_left (hall xs).le ENNReal.toReal_nonneg)
        ⟨xs0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall xs0) hpos0⟩
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt
    linarith
  -- Package the chosen advice words across all `n : ℕ`.
  let advice : ℕ → List Bool := fun n =>
    if h : 1 ≤ n then encodePoints (Classical.choose (hexists_n n h)) else []
  refine ⟨advice, ?_, fun n hn => ?_⟩
  · have hpb_m : PolynomiallyBounded L.sampleCount := by
      have hpb_id : PolyBounded id L.sampleCount := by
        convert L.sampleCount_polyTime.polyBounded_length using 1 <;>
          (funext a; simp [encUnary_apply])
      exact hpb_id.polynomiallyBounded
    have hpb_prod : PolynomiallyBounded fun n => (L.sampleCount n + 1) * n := by fun_prop
    refine hpb_prod.mono_of_le fun n => ?_
    dsimp only [advice]
    split_ifs with h
    · rw [length_encodePoints]
    · simp
  · have hspec := Classical.choose_spec (hexists_n n hn)
    have hadv_eq : advice n = encodePoints (Classical.choose (hexists_n n hn)) := by
      simp [advice, hn]
    have hreal_eq : prfRealGameWithAdvice family (prffDistinguisher L) advice n =
        prfRealGameWithAdvice family (prffDistinguisher L)
          (fun _ => encodePoints (Classical.choose (hexists_n n hn))) n := by
      simp [prfRealGameWithAdvice, hadv_eq]
    have hideal_eq : prfIdealGameWithAdvice (prffDistinguisher L) advice n =
        prfIdealGameWithAdvice (prffDistinguisher L)
          (fun _ => encodePoints (Classical.choose (hexists_n n hn))) n := by
      simp [prfIdealGameWithAdvice, hadv_eq]
    rw [hreal_eq, hideal_eq, Game.coe_advantage]
    exact hspec.trans (le_abs_self _)

/-- Collision probability bound for `Unif(H)`: for `m + 1` i.i.d. draws from `Unif(H)`,
`Pr[x_{m+1} ∈ {x_1, ..., x_m}] ≤ m / |H|`. -/
theorem collisionProb_uniformOfFinset_le {n m : ℕ} {H : Finset (BitString n)} (hHne : H.Nonempty) :
    ((PMF.iid (PMF.uniformOfFinset H hHne) (m + 1)).toOuterMeasure
      {xs | ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)}).toReal ≤
      (m : ℝ) / (H.card : ℝ) := by
  classical
  let D := PMF.uniformOfFinset H hHne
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
      ≤ ∑ ys : Fin m → BitString n, (PMF.iid D m ys).toReal * ((m : ℝ) / (H.card : ℝ)) := by
        refine Finset.sum_le_sum fun ys _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        calc ∑ x ∈ Finset.univ.image ys, (D x).toReal
            ≤ ∑ _x ∈ Finset.univ.image ys, (1 / (H.card : ℝ)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              dsimp only [D]
              by_cases hx : x ∈ H
              · simp [PMF.uniformOfFinset_apply, hx]
              · simp [PMF.uniformOfFinset_apply, hx]
          _ = ((Finset.univ.image ys).card : ℝ) * (1 / (H.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (1 / (H.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : (Finset.univ.image ys).card ≤ m :=
                Finset.card_image_le.trans (by simp)
              exact_mod_cast hle
          _ = (m : ℝ) / (H.card : ℝ) := by ring
    _ = (m : ℝ) / (H.card : ℝ) := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-! ### Helper: Polynomial-Size Circuits for a `NonuniformPRF` -/

/-- Every key of a `NonuniformPRF` defines a Boolean function of polynomial circuit complexity. -/
theorem exists_poly_circuit_of_nonuniformPRF
    {family : List Bool → List Bool → List Bool} (hPRF : NonuniformPRF family) :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (s : BitString n),
      complexity Boolean.interpretation
        (single fun x : BitString n => (family (List.ofFn s) (List.ofFn x)).headD false) ≤
          p.eval n := by
  have hbit : ComputableInPolyTime
      (fun p : List Bool × List Bool => (family p.1 p.2).headD false)
      (encPair encBits encBits) encBool :=
    (ComputableInPolyTime.headD false).comp hPRF.polyTime
  obtain ⟨L_lang, hL_ppoly, hL_iff⟩ := PPoly.exists_of_polyTime hbit
  rw [mem_PPoly] at hL_ppoly
  obtain ⟨C_L, d_L, hC_L⟩ := polynomiallyBounded_iff_le.mp hL_ppoly
  refine ⟨Polynomial.C C_L * (Polynomial.C 3 * Polynomial.X + Polynomial.C 2) ^ d_L +
    Polynomial.C 2,
    fun n s => ?_⟩
  let N := 2 * n + 1 + n
  let ρ : Fin N → Fin n ⊕ Bool := fun j =>
    if h : j.1 < 2 * n then
      if j.1 % 2 = 0 then Sum.inr true else Sum.inr (s ⟨j.1 / 2, by omega⟩)
    else if h' : j.1 = 2 * n then Sum.inr false
    else Sum.inl ⟨j.1 - (2 * n + 1), by omega⟩
  have hsub_eq : ∀ x : BitString n,
      List.ofFn (substitute ρ x) = frame (List.ofFn s) ++ List.ofFn x := by
    intro x
    have hfw := ofFn_substitute_frameWiring s x
    refine List.ext_getElem (by simp [length_frame, N]) fun j hj1 hj2 => ?_
    have hget := congrArg (fun l : List Bool => l[j]?) hfw
    simp only [List.getElem?_ofFn, List.getElem_ofFn] at hget ⊢
    have hjN : j < 2 * n + 1 + n := by simpa [N] using hj1
    simp only [hjN, ↓reduceDIte] at hget
    rw [List.getElem?_eq_getElem hj2] at hget
    have hval := Option.some.inj hget
    rw [← hval]
    simp only [substitute, ρ, frameWiring]
    by_cases h1 : j < 2 * n
    · simp only [h1, ↓reduceDIte]
      split_ifs with hev
      · rfl
      · simp [Fin.append, Fin.addCases, show j / 2 < n by omega]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j = 2 * n
      · simp [h2]
      · simp only [h2, ↓reduceDIte]
        have hge : ¬ (j - (2 * n + 1) + n < n) := by omega
        have hsub : j - (2 * n + 1) + n - n = j - (2 * n + 1) := by omega
        simp [Fin.append, Fin.addCases, hge, hsub]
  have hfeq : (fun x : BitString n => (family (List.ofFn s) (List.ofFn x)).headD false) =
      fun x => L_lang.slice N (substitute ρ x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff, hsub_eq x]
    exact (hL_iff (List.ofFn s, List.ofFn x)).trans (by simp [encPair_apply, encBits_apply])
  rw [hfeq]
  calc complexity Boolean.interpretation (single fun x => L_lang.slice N (substitute ρ x))
      ≤ complexity Boolean.interpretation (single (L_lang.slice N)) + 2 :=
        complexity_substitute_le ρ (L_lang.slice N)
    _ ≤ C_L * (N + 1) ^ d_L + 2 := Nat.add_le_add_right (hC_L N) 2
    _ = _ := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X, N]
        ring


end Papers.arxiv_2512_01276
