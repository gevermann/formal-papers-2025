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
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Papers.arxiv_2512_01276.Defs

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.FastPRG
import Papers.arxiv_2512_01276.Prelims
import Papers.arxiv_2512_01276.QueryAlg
import Papers.arxiv_2512_01276.RandomOracle

/-!
# Relating Online and Offline Evasive-Set Conjectures (`arXiv:2512.01276`, §7.4)

This module formalizes Section 7.4 (`online.tex:339-509`) together with non-degenerate joint
non-vacuity witnesses for the main definitions:

- `lem_online_random_oracle` (`online.tex:354-385`): `OnlineEvasiveConjecture` holds relative to a
  uniform random oracle with probability `1 - o(1)`.
- `prop_hitting_to_expected_pairwise` (`online.tex:427-462`): pairwise-independent draws from an
  `(ε, k)`-hitting distribution hit at least `k / 4` distinct elements of `H` in expectation.
- `prop_imp2` (`online.tex:464-490`): an `(ε, k)`-hitting size-`s` distribution yields a size-
  `O(s + n + log m)` circuit adversary hitting `≥ k / 4` distinct elements of `H` in `m = ⌈2k/ε⌉₊`
  rounds via the LFSR pairwise-independent generator (`exists_lfsr_pairwise_independent`).
- `lem_relate_2` (`online.tex:422-425, 491-508`): `OnlineEvasiveConjecture` implies
  `ExplicitEvasiveConjecture`.
- Non-vacuity witness theorems for `IsDeltaDense`, `EpsKMiss`, `EpsKHit`, `IsSizeSDistribution`,
  `IsExplicitSetFamily`, and `CircuitAdversary`.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability
open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound
open scoped BigOperators ENNReal

/-! ### Lemma `lem:online-random-oracle` (`online.tex:354-385`) -/

private theorem outerMeasure_biUnion_finset_le_oc {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (f : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
       Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩)
      (MeasureTheory.measure_union_le _ _)).trans ?_
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    linarith

private theorem sum_map_mul_oc {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b, ((μ.map f) b).toReal * g b = ∑ a, (μ a).toReal * g (f a) := by
  classical
  simp_rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem synthesis_of_program_oc {σ : Signature} {U : Type*} {I : Interpretation σ U}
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
      have ih := synthesis_of_program_oc (I := I) args hargs p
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

private theorem synthesis_of_circuit_oc {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n k m : ℕ} {s : Set ((Fin n → U) → U)} (c : Circuit σ k m)
    (args : Fin k → (Fin n → U) → U) (hargs : ∀ i, args i ∈ s) :
    Synthesis I s (Set.range fun j : Fin m => fun x => c.eval I (fun i => args i x) j) c.size :=
  (synthesis_of_program_oc args hargs c.program).mono Set.Subset.rfl
    (by rintro _ ⟨j, rfl⟩; exact ⟨c.outputs j, rfl⟩) le_rfl

private theorem synthesis_mux_oc {n : ℕ} {s : Set (BooleanFunction n)}
    {cond f g : BooleanFunction n} (hc : cond ∈ s) (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => if cond x then f x else g x} 4 := by
  have h1 := ((Synthesis.of_mem hc).and (Synthesis.of_mem hf)).or
    ((Synthesis.of_mem hc).not.and (Synthesis.of_mem hg))
  have heq : (fun x => (cond x && f x) || (!cond x && g x)) =
      fun x => if cond x then f x else g x := by
    funext x; cases cond x <;> cases f x <;> cases g x <;> rfl
  rw [heq] at h1
  exact h1.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Simulate `T` rounds of an `OracleCircuitAdversary w n` against an online learner `A` as a
deterministic `QueryAlg` making `(T + 1) * oracleQueryCount adv.circuit` oracle queries. -/
private def simulateOracleAdversary {w n : ℕ} (adv : OracleCircuitAdversary w n)
    (A : OnlineLearner (BitString n) Bool) :
    ∀ T : ℕ, QueryAlg (BitString w) Bool
      (BitString adv.stateBits × BitString n × List (BitString n × Bool))
      ((T + 1) * oracleQueryCount adv.circuit)
  | 0 =>
    (show oracleQueryCount adv.circuit = (0 + 1) * oracleQueryCount adv.circuit by ring) ▸
      (QueryAlg.ofCircuit adv.circuit (fun _ => false)).map
        fun out : BitString (adv.stateBits + 1 + n) =>
          ((fun i : Fin adv.stateBits => out ⟨i.1, by omega⟩),
           (fun j : Fin n => out ⟨adv.stateBits + 1 + j.1, by omega⟩),
           ([] : List (BitString n × Bool)))
  | T + 1 =>
    let prev := simulateOracleAdversary adv A T
    let step : (BitString adv.stateBits × BitString n × List (BitString n × Bool)) →
        QueryAlg (BitString w) Bool
          (BitString adv.stateBits × BitString n × List (BitString n × Bool))
          (oracleQueryCount adv.circuit) := fun ⟨st, x, hist⟩ =>
      let y := A hist x
      let inp : BitString (adv.stateBits + 1) :=
        fun i => if h : i.1 < adv.stateBits then st ⟨i.1, h⟩ else y
      (QueryAlg.ofCircuit adv.circuit inp).map fun out : BitString (adv.stateBits + 1 + n) =>
        ((fun i : Fin adv.stateBits => out ⟨i.1, by omega⟩),
         (fun j : Fin n => out ⟨adv.stateBits + 1 + j.1, by omega⟩),
         hist ++ [(x, out ⟨adv.stateBits, by omega⟩)])
    (show (T + 1) * oracleQueryCount adv.circuit + oracleQueryCount adv.circuit =
        (T + 1 + 1) * oracleQueryCount adv.circuit by ring) ▸ prev.bind step

private theorem eval_simulateOracleAdversary {w n : ℕ} (adv : OracleCircuitAdversary w n)
    (A : OnlineLearner (BitString n) Bool) (O : BitString w → Bool) :
    ∀ T : ℕ, (simulateOracleAdversary adv A T).eval O = adv.run O A T := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (Q : QueryAlg (BitString w) Bool
      (BitString adv.stateBits × BitString n × List (BitString n × Bool)) a),
      (h ▸ Q).eval O = Q.eval O := by
    intro a b h Q; subst h; rfl
  intro T
  induction T with
  | zero =>
    dsimp only [simulateOracleAdversary]
    rw [hcast, QueryAlg.eval_map, QueryAlg.eval_ofCircuit, OracleCircuitAdversary.run_zero]
  | succ T ih =>
    dsimp only [simulateOracleAdversary]
    rw [hcast, QueryAlg.eval_bind, ih]
    simp [QueryAlg.eval_map, QueryAlg.eval_ofCircuit, OracleCircuitAdversary.run_succ]

/-- Evaluate oracle circuit `C` on every instance in a list of length `T`, collecting the
accepted instances in `T * oracleQueryCount C` queries. -/
private def filterAcceptedAlg {w n : ℕ} (C : Circuit (oracleSignature w) n 1) :
    ∀ (xs : List (BitString n)),
      QueryAlg (BitString w) Bool (List (BitString n)) (xs.length * oracleQueryCount C)
  | [] => (show 0 = [].length * oracleQueryCount C by simp) ▸ QueryAlg.done []
  | x :: xs =>
    let q1 := QueryAlg.ofCircuit C x
    let rest := filterAcceptedAlg C xs
    (show oracleQueryCount C + xs.length * oracleQueryCount C =
        (x :: xs).length * oracleQueryCount C by simp only [List.length_cons]; ring) ▸
      q1.bind fun out => rest.map fun acc => if out 0 = true then x :: acc else acc

private theorem eval_filterAcceptedAlg {w n : ℕ} (C : Circuit (oracleSignature w) n 1)
    (O : BitString w → Bool) (xs : List (BitString n)) :
    (filterAcceptedAlg C xs).eval O =
      xs.filter (fun x => C.eval (oracleInterpretation O) x 0) := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (Q : QueryAlg (BitString w) Bool (List (BitString n)) a),
      (h ▸ Q).eval O = Q.eval O := by intro a b h Q; subst h; rfl
  induction xs with
  | nil =>
    dsimp only [filterAcceptedAlg]
    rw [hcast, QueryAlg.eval_done]
    rfl
  | cons x xs ih =>
    dsimp only [filterAcceptedAlg]
    rw [hcast, QueryAlg.eval_bind, QueryAlg.eval_ofCircuit, QueryAlg.eval_map, ih]
    cases h : C.eval (oracleInterpretation O) x 0 <;> simp [h]

/-- Pure extraction of `k` distinct elements from a list `acc` (returning a dummy tuple if fewer
than `k` distinct elements exist). -/
private noncomputable def extractKFromList {n k : ℕ} (acc : List (BitString n)) :
    Fin k → BitString n := by
  classical
  let S : Finset (BitString n) := acc.toFinset
  exact if h : k ≤ S.card then
    fun j : Fin k => (S.equivFin.symm ⟨j.1, j.2.trans_le h⟩).1
  else fun _ => fun _ => false

private theorem extractKFromList_spec {n k : ℕ} {acc : List (BitString n)}
    (hk : k ≤ acc.toFinset.card) :
    Function.Injective (extractKFromList (k := k) acc) ∧
    ∀ j : Fin k, extractKFromList (k := k) acc j ∈ acc := by
  classical
  have heq : extractKFromList (k := k) acc =
      fun j : Fin k => (acc.toFinset.equivFin.symm ⟨j.1, j.2.trans_le hk⟩).1 := dite_eq_left hk
  rw [heq]
  refine ⟨fun a b hab => ?_, fun j => List.mem_toFinset.mp (acc.toFinset.equivFin.symm _).2⟩
  have hsub : acc.toFinset.equivFin.symm ⟨a.1, a.2.trans_le hk⟩ =
      acc.toFinset.equivFin.symm ⟨b.1, b.2.trans_le hk⟩ := Subtype.ext hab
  have hfin := acc.toFinset.equivFin.symm.injective hsub
  exact Fin.ext (Fin.mk.inj hfin)

/-- **Lemma `lem:online-random-oracle`** (`online.tex:354-385`): relative to a uniform random
oracle `O`, with probability `1 - o(1)` as `n → ∞`, there exists an explicit size-`O(n^2)` oracle
circuit `C^O` deciding a set `H_O ⊆ {0, 1}^n` with `|H_O| ≥ 2^{n/2}` such that for EVERY
`n ≤ s ≤ 2^{n / 10}` and every size-`s` `OracleCircuitAdversary`, the first `⌈s^{2.01}⌉₊` rounds
against `defaultZeroLearner n ⌈s^{1.01}⌉₊` contain at most `⌈s^{1.01}⌉₊` distinct elements of
`H_O`. -/
theorem lem_online_random_oracle :
    ∃ (C_sz N₀ : ℕ) (η : ℕ → ℝ),
      Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (w : ℕ) (C : Circuit (oracleSignature w) n 1),
          oracleWireSize C ≤ C_sz * n ^ 2 ∧
          1 - η n ≤
            ((PMF.uniformOfFintype (BitString w → Bool)).toOuterMeasure
              {O | let H := Finset.univ.filter fun x : BitString n =>
                      C.eval (oracleInterpretation O) x 0 = true
                   ((2 : ℝ) ^ (-(n / 2 : ℤ)) * (2 : ℝ) ^ n ≤ (H.card : ℝ)) ∧
                   ∀ s : ℕ, n ≤ s → s ≤ 2 ^ (n / 10) →
                     let k := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
                     let T := ⌈(s : ℝ) ^ ((201 : ℝ) / 100)⌉₊
                     ∀ adv : OracleCircuitAdversary w n, adv.size ≤ s →
                       (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card ≤
                         k}).toReal := by
  classical
  -- Choose `N₀ ≥ 200` so that for all `s ≥ N₀`, `6 * (5 * s + 5) * log(2 * s + 2) ≤ s^{1.01}`.
  have hN₀_ex : ∃ N₁ : ℕ, ∀ s : ℕ, N₁ ≤ s →
      6 * ((5 : ℝ) * (s : ℝ) + 5) * Real.log (2 * (s : ℝ) + 2) ≤ (s : ℝ) ^ ((101 : ℝ) / 100) := by
    have hlim : Filter.Tendsto
        (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 100)) Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 100) |>.tendsto_div_nhds_zero
    have hcomp := hlim.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ)
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have hnat := hcomp.comp tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop] at hnat
    obtain ⟨N₁, hN₁⟩ := hnat (1 / 200) (by norm_num)
    refine ⟨max N₁ 200, fun s hs => ?_⟩
    have hs200 : 200 ≤ s := le_of_max_le_right hs
    have hs_r : (200 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs200
    have hdist := hN₁ s (le_of_max_le_left hs)
    simp only [Function.comp_apply, id_eq, Real.dist_eq, sub_zero] at hdist
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))] at hdist
    have hpow_le : (2 * (s : ℝ) + 2) ^ ((1 : ℝ) / 100) ≤ 2 * (s : ℝ) ^ ((1 : ℝ) / 100) := by
      have h3 : 2 * (s : ℝ) + 2 ≤ 3 * (s : ℝ) := by linarith
      calc (2 * (s : ℝ) + 2) ^ ((1 : ℝ) / 100)
          ≤ (3 * (s : ℝ)) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) h3 (by norm_num)
        _ = (3 : ℝ) ^ ((1 : ℝ) / 100) * (s : ℝ) ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (s : ℝ) ^ ((1 : ℝ) / 100) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (3 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
            have h2 : (3 : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) :=
              Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
            norm_num at h2
            exact h2
    have hlog_le : Real.log (2 * (s : ℝ) + 2) ≤ (1 / 100 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (s : ℝ) +
        2) ^ ((1 : ℝ) / 100))).mp hdist.le
      nlinarith
    have hs_split : (s : ℝ) ^ ((101 : ℝ) / 100) = (s : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1 : (s : ℝ) ^ ((101 : ℝ) / 100) = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rwa [Real.rpow_one] at h1
    rw [hs_split]
    have h5s : 6 * (5 * (s : ℝ) + 5) ≤ 31 * (s : ℝ) := by linarith
    have hrp_nn : 0 ≤ (s : ℝ) ^ ((1 : ℝ) / 100) := by positivity
    nlinarith
  obtain ⟨N₁, hN₁⟩ := hN₀_ex
  let N₀ := max N₁ 200
  -- Use `lem_oracle_LB` with `δ_n = 2^{-(n/2)}` (valid for `n ≥ N₀ ≥ 200`).
  let η (n : ℕ) : ℝ :=
    Real.exp (-((2 : ℝ) ^ (n - n / 2) / 4)) + (2 : ℝ) / (n : ℝ)
  have hη_tendsto : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-((2 : ℝ) ^ (n - n / 2) / 4)))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (Real.log (1 / ε) + 4)
      refine ⟨2 * M + 4, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
      have hge : (2 : ℝ) ^ (n - n / 2) / 4 > Real.log (1 / ε) := by
        have hnm : M + 2 ≤ n - n / 2 := by omega
        have hpow : 4 * (M + 1) ≤ 2 ^ (n - n / 2) := by
          have h1 : M + 1 ≤ 2 ^ (n - n / 2 - 2) :=
            le_trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := M)))
              (Nat.pow_le_pow_right two_pos (by omega))
          have h2 : 4 * 2 ^ (n - n / 2 - 2) = 2 ^ (n - n / 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add,
              show 2 + (n - n / 2 - 2) = n - n / 2 by omega]
          omega
        have hpow_r : 4 * ((M : ℝ) + 1) ≤ (2 : ℝ) ^ (n - n / 2) := by exact_mod_cast hpow
        linarith
      calc Real.exp (-((2 : ℝ) ^ (n - n / 2) / 4))
          < Real.exp (-Real.log (1 / ε)) := Real.exp_lt_exp.mpr (by linarith)
        _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa [η] using h1.add h2
  refine ⟨100, N₀, η, hη_tendsto, fun n hn0 => ?_⟩
  have hn : 200 ≤ n := le_trans (le_max_right _ _) hn0
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn0
  let δ : ℝ := (2 : ℝ) ^ (-(n / 2 : ℤ))
  have hδ_eq : δ = ((2 : ℝ) ^ (n / 2))⁻¹ := by
    dsimp only [δ]
    rw [show ((n : ℤ) / 2) = ((n / 2 : ℕ) : ℤ) from (Int.natCast_ediv n 2).symm,
      zpow_neg, zpow_natCast]
  have hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ := by
    rw [hδ_eq, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hδ_hi : δ ≤ 1 / 16 := by
    rw [hδ_eq, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast le_trans (by decide : 16 ≤
        2 ^ 4) (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨hr_le, hℓ_le, C, hC_wire, hC_q, hC_lb, hC_large⟩ :=
    lem_oracle_LB (by omega : 1 ≤ n) hδ_lo hδ_hi
  let ℓ : ℕ := Nat.log 2 ⌊δ⁻¹⌋₊ - 1
  let r : ℕ := Nat.clog 2 ℓ
  refine ⟨n + r, C, ?_, ?_⟩
  · -- Wire size `≤ 100 * n ^ 2`.
    have h1 : 4 * n * ℓ + 3 ≤ 4 * n * n + 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (4 * n) hℓ_le) 3
    have h2 : 4 * n * n + 3 ≤ 100 * n ^ 2 := by nlinarith
    exact hC_wire.trans (h1.trans h2)
  · -- Union bound over `badLarge` and `badAt s` (`s ∈ [n, 2^{n/10}]`).
    let μ := PMF.uniformOfFintype (BitString (n + r) → Bool)
    let badLarge : Set (BitString (n + r) → Bool) :=
      {O | ((Finset.univ.filter fun x : BitString n =>
        C.eval (oracleInterpretation O) x 0 = true).card : ℝ) < δ * (2 : ℝ) ^ n}
    let badAt (s : ℕ) : Set (BitString (n + r) → Bool) :=
      {O | let H := Finset.univ.filter fun x : BitString n =>
              C.eval (oracleInterpretation O) x 0 = true
           let k := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
           let T := ⌈(s : ℝ) ^ ((201 : ℝ) / 100)⌉₊
           ∃ adv : OracleCircuitAdversary (n + r) n, adv.size ≤ s ∧
             k < (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card}
    have hbadLarge_le : (μ.toOuterMeasure badLarge).toReal ≤
        Real.exp (-((2 : ℝ) ^ (n - n / 2) / 4)) := by
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
        {O | δ * (2 : ℝ) ^ n ≤ ((Finset.univ.filter fun x : BitString n =>
          C.eval (oracleInterpretation O) x 0 = true).card : ℝ)}
      have hceq : ({O : BitString (n + r) → Bool | δ * (2 : ℝ) ^ n ≤
          ((Finset.univ.filter fun x : BitString n =>
            C.eval (oracleInterpretation O) x 0 = true).card : ℝ)})ᶜ = badLarge := by
        ext O; simp [badLarge]
      rw [hceq] at hcomp
      have hδ2n : δ * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - n / 2) := by
        rw [hδ_eq, inv_mul_eq_div, pow_sub₀ (2 : ℝ) (by norm_num) (Nat.div_le_self n 2),
          div_eq_mul_inv]
      rw [hδ2n] at hC_large hcomp
      linarith
    have hbadS_le : ∀ s ∈ Finset.Icc n (2 ^ (n / 10)),
        (μ.toOuterMeasure (badAt s)).toReal ≤ (2 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)) := by
      intro s hs
      have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
      have hs_hi : s ≤ 2 ^ (n / 10) := (Finset.mem_Icc.mp hs).2
      have hs200 : 200 ≤ s := hn.trans hns
      let k := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
      let T := ⌈(s : ℝ) ^ ((201 : ℝ) / 100)⌉₊
      obtain ⟨F, hFcard, hFsize, hFcov⟩ := exists_finset_oracleCircuitAdversary_le (n + r) n s
      have hsub : badAt s ⊆ ⋃ adv ∈ F,
          {O | let H := Finset.univ.filter fun x : BitString n =>
                 C.eval (oracleInterpretation O) x 0 = true
               k < (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card} := by
        intro O ⟨adv, hadv_sz, hadv_gt⟩
        exact Set.mem_biUnion (hFcov adv hadv_sz) hadv_gt
      refine ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans
        (outerMeasure_biUnion_finset_le_oc μ F _)).trans ?_
      have heach : ∀ adv ∈ F,
          (μ.toOuterMeasure {O |
            let H := Finset.univ.filter fun x : BitString n =>
              C.eval (oracleInterpretation O) x 0 = true;
            k < (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card}).toReal ≤
          Real.exp (-(k : ℝ) / 6) := by
        intro adv hadv
        -- Build the deterministic query algorithm simulating `adv` for `T` rounds + checking `C^O`.
        let sim := simulateOracleAdversary adv (defaultZeroLearner n k) T
        let qAdv := (T + 1) * oracleQueryCount adv.circuit
        let qChk := T * oracleQueryCount C
        -- Note `sim.eval O` produces a transcript of exact length `T`!
        let fullAlg : QueryAlg (BitString (n + r)) Bool (Fin k → BitString n) (qAdv + qChk) :=
          sim.bind fun ⟨_, _, tr⟩ =>
            let xs := tr.map Prod.fst
            if hlen : xs.length = T then
              (show xs.length * oracleQueryCount C = qChk by simp [qChk, hlen]) ▸
                (filterAcceptedAlg C xs).map (extractKFromList (k := k))
            else
              -- Unreachable branch (pad with dummy queries).
              let dummy : ∀ m : ℕ, QueryAlg (BitString (n + r)) Bool (Fin k → BitString n) m :=
                fun m => Nat.rec (QueryAlg.done fun _ _ => false)
                  (fun _ ih => QueryAlg.query (fun _ => false) fun _ => ih) m
              dummy qChk
        have hfull_eval : ∀ O : BitString (n + r) → Bool,
            let H := Finset.univ.filter fun x : BitString n =>
              C.eval (oracleInterpretation O) x 0 = true
            k < (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card →
            Function.Injective (fullAlg.eval O) ∧
              ∀ j : Fin k, C.eval (oracleInterpretation O) (fullAlg.eval O j) 0 = true := by
          intro O H hgt
          dsimp only [fullAlg]
          rw [QueryAlg.eval_bind, eval_simulateOracleAdversary]
          have hlen_tr : ((adv.run O (defaultZeroLearner n k) T).2.2.map Prod.fst).length = T := by
            rw [List.length_map, ← OracleCircuitAdversary.transcript_eq,
              adv.length_transcript O (defaultZeroLearner n k) T]
          simp only [hlen_tr, ↓reduceDIte]
          have hcast : ∀ {a b : ℕ} (h : a = b) (Q : QueryAlg (BitString (n + r)) Bool
              (Fin k → BitString n) a), (h ▸ Q).eval O = Q.eval O := by
            intro a b h Q; subst h; rfl
          rw [hcast, QueryAlg.eval_map, eval_filterAcceptedAlg]
          have hset_eq : (((adv.run O (defaultZeroLearner n k) T).2.2.map Prod.fst).filter
              fun x => C.eval (oracleInterpretation O) x 0).toFinset =
              distinctInSet H (adv.transcript O (defaultZeroLearner n k) T) := by
            ext x; simp [distinctInSet_eq_inter, H, OracleCircuitAdversary.transcript_eq]
          have hk_le : k ≤ (((adv.run O (defaultZeroLearner n k) T).2.2.map Prod.fst).filter
              fun x => C.eval (oracleInterpretation O) x 0).toFinset.card := by
            rw [hset_eq]; omega
          obtain ⟨hinj, hmem⟩ := extractKFromList_spec hk_le
          exact ⟨hinj, fun j => (List.mem_filter.mp (hmem j)).2⟩
        -- Verify query budget `16 * δ * (qAdv + qChk) ≤ k`.
        have hq_le : 16 * δ * ((qAdv + qChk : ℕ) : ℝ) ≤ (k : ℝ) := by
          have hq1 : oracleQueryCount adv.circuit ≤ s := by
            have := oracleQueryCount_le_oracleWireSize adv.circuit
            have hsz := hFsize adv hadv
            rw [OracleCircuitAdversary.size_eq] at hsz
            omega
          have hq2 : oracleQueryCount C ≤ 100 * n ^ 2 := by
            have hle : oracleQueryCount C ≤ n := hC_q.trans hℓ_le
            nlinarith
          have hs_r : (200 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs200
          have hT_le : (T : ℝ) ≤ (s : ℝ) ^ ((201 : ℝ) / 100) + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hk_ge : (s : ℝ) ^ ((101 : ℝ) / 100) ≤ (k : ℝ) := Nat.le_ceil _
          have hs_pow_le : (s : ℝ) ≤ (2 : ℝ) ^ (n / 10) := by exact_mod_cast hs_hi
          have hq_nat : qAdv + qChk ≤ (T + 1) * s + T * (100 * n ^ 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hq1) (Nat.mul_le_mul_left _ hq2)
          have hn_le_s : (n : ℝ) ≤ (s : ℝ) := by exact_mod_cast hns
          have h100 : ((qAdv + qChk : ℕ) : ℝ) ≤ 202 * (s : ℝ) ^ (2 : ℕ) * ((T : ℝ) + 1) := by
            have hq_r : ((qAdv + qChk : ℕ) : ℝ) ≤
              ((T : ℝ) + 1) * (s : ℝ) + (T : ℝ) * (100 * (n : ℝ) ^ 2) := by
              exact_mod_cast hq_nat
            have hns2 : (n : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith only [hn_le_s, hs_r]
            have hs_s2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs_r]
            have hT_nn : (0 : ℝ) ≤ (T : ℝ) := by positivity
            have hT1_nn : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
            nlinarith only [hq_r, hns2, hs_s2, hT_nn, hT1_nn]
          have hT1_le : (T : ℝ) + 1 ≤ 2 * (s : ℝ) ^ ((201 : ℝ) / 100) := by
            have hge2 : (2 : ℝ) ≤ (s : ℝ) ^ ((201 : ℝ) / 100) := by
              have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hs_r] : (1 : ℝ) ≤ (s : ℝ))
                (by norm_num : (1 : ℝ) ≤ (201 : ℝ) / 100)
              rw [Real.rpow_one] at this
              linarith only [this, hs_r]
            linarith only [hT_le, hge2]
          have hq_s : ((qAdv + qChk : ℕ) : ℝ) ≤ 404 * (s : ℝ) ^ ((401 : ℝ) / 100) := by
            have hmul : (s : ℝ) ^ (2 : ℕ) * (s : ℝ) ^ ((201 : ℝ) / 100) =
              (s : ℝ) ^ ((401 : ℝ) / 100) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
            have hs2_nn : (0 : ℝ) ≤ (s : ℝ) ^ (2 : ℕ) := by positivity
            nlinarith only [h100, hT1_le, hmul, hs2_nn]
          have hsr3 : (s : ℝ) ^ ((401 : ℝ) / 100) =
              (s : ℝ) ^ ((101 : ℝ) / 100) * (s : ℝ) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
          have h404 : 404 * 16 * (s : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (n / 2) := by
            have h3 : (s : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 * (n / 10)) := by
              calc (s : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ (n / 10)) ^ 3 :=
                    pow_le_pow_left₀ (by positivity) hs_pow_le 3
                _ = (2 : ℝ) ^ (3 * (n / 10)) := by rw [← pow_mul]; ring_nf
            have hdiff : 13 ≤ n / 2 - 3 * (n / 10) := by omega
            have h2_13 : (6464 : ℝ) ≤ (2 : ℝ) ^ (n / 2 - 3 * (n / 10)) := by
              have : 6464 ≤ 2 ^ (n / 2 - 3 * (n / 10)) :=
                le_trans (by decide : 6464 ≤ 2 ^ 13) (Nat.pow_le_pow_right two_pos hdiff)
              exact_mod_cast this
            have hsplit : (2 : ℝ) ^ (n / 2) =
                (2 : ℝ) ^ (n / 2 - 3 * (n / 10)) * (2 : ℝ) ^ (3 * (n / 10)) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hsplit]
            have hpnn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * (n / 10)) := by positivity
            nlinarith only [h3, h2_13, hpnn]
          have hmul_δ : (404 * (s : ℝ) ^ ((401 : ℝ) / 100)) * (16 * δ) ≤
            (s : ℝ) ^ ((101 : ℝ) / 100) := by
            rw [hsr3]
            have hδ_pos : (0 : ℝ) < δ := by rw [hδ_eq]; positivity
            have h1 : 404 * 16 * (s : ℝ) ^ (3 : ℕ) * δ ≤ 1 := by
              have hinv : δ * (2 : ℝ) ^ (n / 2) = 1 := by
                rw [hδ_eq, inv_mul_cancel₀ (by positivity)]
              nlinarith only [h404, hinv, hδ_pos]
            have hpos := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (s : ℝ)) ((101 : ℝ) / 100)
            nlinarith only [h1, hpos]
          have h16δ_pos : (0 : ℝ) < 16 * δ := by rw [hδ_eq]; positivity
          nlinarith only [hq_s, hmul_δ, hk_ge, h16δ_pos]
        have hsub_ev : {O : BitString (n + r) → Bool |
            let H := Finset.univ.filter fun x : BitString n =>
              C.eval (oracleInterpretation O) x 0 = true;
            k < (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card} ⊆
            {O | Function.Injective (fullAlg.eval O) ∧
              ∀ j : Fin k, C.eval (oracleInterpretation O) (fullAlg.eval O j) 0 = true} :=
          fun O hO => hfull_eval O hO
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_ev).trans ?_
        have hlb := hC_lb fullAlg hq_le
        simpa [μ, neg_div] using hlb
      refine (Finset.sum_le_sum heach).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      -- Bound `F.card * exp(-k / 6) ≤ 2 / (s * (s + 1))` using `k ≥ s^{1.01}` and `s ≥ 200`!
      have hs_r : (200 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs200
      have hcard_exp : (F.card : ℝ) * ((s : ℝ) * ((s : ℝ) + 1)) ≤
          Real.exp ((k : ℝ) / 6) := by
        -- Show `log(F.card * s * (s + 1)) ≤ 10 * s * log(2 * s + 2) ≤ s^{1.01} / 6 ≤ k / 6`!
        have hcard_le : (F.card : ℝ) ≤
            ((2 * s + 2 : ℕ) : ℝ) ^ (4 * s + n + 3) := by
          have h1 : (s + 1) ^ 2 ≤ (2 * s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2 : 6 ^ s ≤ (2 * s + 2) ^ s := Nat.pow_le_pow_left (by omega) s
          have hnat : F.card ≤ (2 * s + 2) ^ (4 * s + n + 3) := by
            calc F.card
                ≤ (s + 1) ^ 2 * 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) := hFcard
              _ ≤ (2 * s + 2) ^ 2 * (2 * s + 2) ^ s * (2 * s + 2) ^ (3 * s + n + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
              _ = (2 * s + 2) ^ (4 * s + n + 3) := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
          exact_mod_cast hnat
        have hss : (s : ℝ) * ((s : ℝ) + 1) ≤ ((2 * s + 2 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        have htot : (F.card : ℝ) * ((s : ℝ) * ((s : ℝ) + 1)) ≤
            ((2 * s + 2 : ℕ) : ℝ) ^ (5 * s + 5) := by
          have hle_exp : 4 * s + n + 5 ≤ 5 * s + 5 := by omega
          calc (F.card : ℝ) * ((s : ℝ) * ((s : ℝ) + 1))
              ≤ ((2 * s + 2 : ℕ) : ℝ) ^ (4 * s + n + 3) * ((2 * s + 2 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul hcard_le hss (by positivity) (by positivity)
            _ = ((2 * s + 2 : ℕ) : ℝ) ^ (4 * s + n + 5) := by rw [← pow_add]
            _ ≤ ((2 * s + 2 : ℕ) : ℝ) ^ (5 * s + 5) :=
                pow_le_pow_right₀ (by push_cast; linarith) hle_exp
        have hexp_eq : ((2 * s + 2 : ℕ) : ℝ) ^ (5 * s + 5) =
            Real.exp (((5 * s + 5 : ℕ) : ℝ) * Real.log (2 * (s : ℝ) + 2)) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 * s + 2 : ℕ) : ℝ) ^ (5 * s + 5)),
            Real.log_pow]
          push_cast; rfl
        rw [hexp_eq] at htot
        refine htot.trans (Real.exp_le_exp.mpr ?_)
        have hk_ge : (s : ℝ) ^ ((101 : ℝ) / 100) ≤ (k : ℝ) := Nat.le_ceil _
        have hN1_s := hN₁ s (hnN₁.trans hns)
        push_cast
        linarith
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith [Real.exp_pos ((k : ℝ) / 6)]
    -- Sum `badAt s` over `s ∈ [n, 2^{n/10}]` and combine with `badLarge`.
    let badAll : Set (BitString (n + r) → Bool) :=
      badLarge ∪ ⋃ s ∈ Finset.Icc n (2 ^ (n / 10)), badAt s
    have hbadUnion : (μ.toOuterMeasure (⋃ s ∈ Finset.Icc n (2 ^ (n / 10)), badAt s)).toReal ≤
        (2 : ℝ) / (n : ℝ) := by
      refine ((outerMeasure_biUnion_finset_le_oc μ
        (Finset.Icc n (2 ^ (n / 10))) badAt).trans (Finset.sum_le_sum hbadS_le)).trans ?_
      have htele : ∀ s ∈ Finset.Icc n (2 ^ (n / 10)),
          (2 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)) = 2 * (1 / (s : ℝ) - 1 / ((s : ℝ) + 1)) := by
        intro s hs
        have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
        have hsp : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
        field_simp [hsp.ne']
        ring
      rw [Finset.sum_congr rfl htele, ← Finset.mul_sum]
      by_cases hle : n ≤ 2 ^ (n / 10)
      · have hrec : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
            ∑ s ∈ Finset.Icc a b, (1 / (s : ℝ) - 1 / ((s : ℝ) + 1)) =
              1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := by
          intro a b ha hab
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ b hab ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
        rw [hrec n (2 ^ (n / 10)) (by omega) hle]
        have hpos : (0 : ℝ) ≤ 1 / (((2 ^ (n / 10) : ℕ) : ℝ) + 1) := by positivity
        have : 2 * (1 / (n : ℝ)) = (2 : ℝ) / (n : ℝ) := by ring
        linarith
      · have hemp : Finset.Icc n (2 ^ (n / 10)) = ∅ := Finset.Icc_eq_empty hle
        rw [hemp, Finset.sum_empty, mul_zero]
        positivity
    have hbadAll : (μ.toOuterMeasure badAll).toReal ≤ η n := by
      have hu := ENNReal.toReal_le_add
        (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) badLarge
          (⋃ s ∈ Finset.Icc n (2 ^ (n / 10)), badAt s))
        (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      dsimp only [η]
      linarith
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {O | let H := Finset.univ.filter fun x : BitString n =>
              C.eval (oracleInterpretation O) x 0 = true
           ((2 : ℝ) ^ (-(n / 2 : ℤ)) * (2 : ℝ) ^ n ≤ (H.card : ℝ)) ∧
           ∀ s : ℕ, n ≤ s → s ≤ 2 ^ (n / 10) →
             let k := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
             let T := ⌈(s : ℝ) ^ ((201 : ℝ) / 100)⌉₊
             ∀ adv : OracleCircuitAdversary (n + r) n, adv.size ≤ s →
               (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card ≤ k}
    have hsub_compl : ({O : BitString (n + r) → Bool |
        let H := Finset.univ.filter fun x : BitString n =>
          C.eval (oracleInterpretation O) x 0 = true;
        ((2 : ℝ) ^ (-(n / 2 : ℤ)) * (2 : ℝ) ^ n ≤ (H.card : ℝ)) ∧
        ∀ s : ℕ, n ≤ s → s ≤ 2 ^ (n / 10) →
          let k := ⌈(s : ℝ) ^ ((101 : ℝ) / 100)⌉₊
          let T := ⌈(s : ℝ) ^ ((201 : ℝ) / 100)⌉₊
          ∀ adv : OracleCircuitAdversary (n + r) n, adv.size ≤ s →
            (distinctInSet H (adv.transcript O (defaultZeroLearner n k) T)).card ≤
              k})ᶜ ⊆ badAll := by
      intro O hO
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, not_forall] at hO
      rcases hO with h1 | ⟨s, hns, hshi, adv, hadv_sz, hgt⟩
      · exact Or.inl h1
      · exact Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hns, hshi⟩) ⟨adv, hadv_sz, hgt⟩)
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_compl
    linarith

/-! ### Proposition `prop:hitting-to-expected-pairwise` (`online.tex:427-462`) -/

/-- **Proposition `prop:hitting-to-expected-pairwise`** (`online.tex:427-462`): if `D` `(ε, k)`-hits
`H` (`0 < ε`), `2 * k ≤ m * ε`, and `μ` is a pairwise-independent distribution on
`Fin m → BitString n`
with every marginal equal to `D`, then the expected number of distinct elements of `H` appearing in
a draw from `μ` is at least `k / 4`. -/
theorem prop_hitting_to_expected_pairwise {n k m : ℕ} {H : Finset (BitString n)}
    {D : PMF (BitString n)} {ε : ℝ} (hε : 0 < ε) (hkm : 2 * (k : ℝ) ≤ (m : ℝ) * ε)
    (hhit : EpsKHit D H ε k) {μ : PMF (Fin m → BitString n)}
    (hpair : IsDWiseIndependent 2 μ) (hmarg : ∀ i : Fin m, μ.map (fun xs => xs i) = D) :
    (k : ℝ) / 4 ≤
      ∑ xs : Fin m → BitString n, (μ xs).toReal * (((Finset.univ.image xs) ∩ H).card : ℝ) := by
  classical
  -- Step 1: For every `x : BitString n`, compare `Pr_μ[x ∈ image xs]` vs `Pr_{D^m}[x ∈ image ys]`.
  have hpointwise : ∀ x : BitString n,
      (1 / 2 : ℝ) * ((PMF.iid D m).toOuterMeasure {ys | x ∈ Finset.univ.image ys}).toReal ≤
        (μ.toOuterMeasure {xs | x ∈ Finset.univ.image xs}).toReal := by
    intro x
    let p : ℝ := (D x).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one D x)
    -- Bound the i.i.d. hitting probability: `Pr_{D^m}[x ∈ image ys] = 1 - (1 - p)^m ≤ min 1 (m *
    -- p)`.
    have hiid_le_one : ((PMF.iid D m).toOuterMeasure {ys | x ∈ Finset.univ.image ys}).toReal ≤
      1 :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_le_one (PMF.iid D m) _
    have hiid_le_mp : ((PMF.iid D m).toOuterMeasure {ys | x ∈ Finset.univ.image ys}).toReal ≤
        (m : ℝ) * p := by
      have hsub : {ys : Fin m → BitString n | x ∈ Finset.univ.image ys} ⊆
          ⋃ i : Fin m, {ys | ys i = x} := by
        intro ys hys
        change x ∈ Finset.univ.image ys at hys
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hys
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (PMF.iid D m) hsub).trans ?_
      have hub := outerMeasure_biUnion_finset_le_oc (PMF.iid D m) Finset.univ
        (fun i : Fin m => {ys : Fin m → BitString n | ys i = x})
      have hbi : (⋃ i ∈ (Finset.univ : Finset (Fin m)), {ys : Fin m → BitString n | ys i = x}) =
          ⋃ i : Fin m, {ys | ys i = x} := by ext ys; simp
      rw [hbi] at hub
      refine hub.trans ?_
      have heach : ∀ i : Fin m, ((PMF.iid D m).toOuterMeasure {ys | ys i = x}).toReal = p :=
        fun i => by
        have hpre : {ys : Fin m → BitString n | ys i = x} = (fun ys => ys i) ⁻¹' {x} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
          Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.pi_map_eval]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl
    -- Second-moment (Paley–Zygmund) lower bound on `Z(xs) = ∑ i : Fin m, 1[xs i = x]`.
    let Z (xs : Fin m → BitString n) : ℝ := ∑ i : Fin m, if xs i = x then 1 else 0
    have hZ_nonneg : ∀ xs, 0 ≤ Z xs := fun xs =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hEZ : ∑ xs : Fin m → BitString n, (μ xs).toReal * Z xs = (m : ℝ) * p := by
      simp_rw [Z, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin m,
          ∑ xs : Fin m → BitString n, (μ xs).toReal * (if xs i = x then (1 : ℝ) else 0) = p := by
        intro i
        have h1 := congrArg (fun ν : PMF (BitString n) => (ν x).toReal) (hmarg i)
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])] at h1
        dsimp only [p]
        rw [← h1]
        refine Finset.sum_congr rfl fun xs _ => ?_
        by_cases h : xs i = x
        · simp [h]
        · have hne : x ≠ xs i := fun hc => h hc.symm
          simp [h, hne]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hEZ2 : ∑ xs : Fin m → BitString n, (μ xs).toReal * (Z xs) ^ 2 ≤
        ((m : ℝ) * p) ^ 2 + (m : ℝ) * p := by
      have hsq : ∀ xs, (Z xs) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            (if xs i = x then (1 : ℝ) else 0) * (if xs j = x then 1 else 0) := fun xs => by
        rw [sq, Finset.sum_mul_sum]
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap2 : ∑ i : Fin m, ∑ xs : Fin m → BitString n,
            ∑ j : Fin m, (μ xs).toReal *
              ((if xs i = x then (1 : ℝ) else 0) * (if xs j = x then 1 else 0)) =
          ∑ i : Fin m, ∑ j : Fin m,
            ∑ xs : Fin m → BitString n, (μ xs).toReal *
              ((if xs i = x then (1 : ℝ) else 0) * (if xs j = x then 1 else 0)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap2]
      have hpair_term : ∀ i j : Fin m,
          ∑ xs : Fin m → BitString n, (μ xs).toReal *
            ((if xs i = x then (1 : ℝ) else 0) * (if xs j = x then 1 else 0)) =
          if i = j then p else p * p := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          have h1 := congrArg (fun ν : PMF (BitString n) => (ν x).toReal) (hmarg i)
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])] at h1
          dsimp only [p]
          rw [← h1]
          refine Finset.sum_congr rfl fun xs _ => ?_
          by_cases h : xs i = x
          · simp [h]
          · have hne : x ≠ xs i := fun hc => h hc.symm
            simp [h, hne]
        · rw [ite_eq_right hij]
          let S : Finset (Fin m) := {i, j}
          have hScard : S.card ≤ 2 := by
            rw [Finset.card_pair hij]
          have hindS := hpair S hScard
          have hprob := congrArg (fun ν : PMF (S → BitString n) => (ν (fun _ => x)).toReal) hindS
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod] at hprob
          have hprod_eq : ∏ k : S, ((μ.map fun ω => ω k.1) x).toReal = p * p := by
            have hk : ∀ k : S, ((μ.map fun ω => ω k.1) x).toReal = p := fun k => by
              rw [hmarg k.1]
            simp_rw [hk]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair hij, sq]
          rw [hprod_eq, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])] at hprob
          rw [← hprob]
          refine Finset.sum_congr rfl fun xs _ => ?_
          have hiff : (fun _ : S => x) = S.restrict xs ↔ xs i = x ∧ xs j = x := by
            constructor
            · intro h
              exact ⟨(congrFun h ⟨i, by simp [S]⟩).symm, (congrFun h ⟨j, by simp [S]⟩).symm⟩
            · rintro ⟨hi, hj⟩
              funext ⟨k, hk⟩
              rcases Finset.mem_insert.mp hk with rfl | hk2
              · exact hi.symm
              · obtain rfl := Finset.mem_singleton.mp hk2
                exact hj.symm
          by_cases hc : xs i = x ∧ xs j = x
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc.1, ite_eq_left hc.2]; ring
          · rw [ite_eq_right (fun h => hc (hiff.mp h))]
            by_cases hi : xs i = x
            · have hj : xs j ≠ x := fun h => hc ⟨hi, h⟩
              simp [hi, hj]
            · simp [hi]
      simp_rw [hpair_term]
      have hle : ∑ i : Fin m, ∑ j : Fin m, (if i = j then p else p * p) ≤
          ∑ i : Fin m, (p + ∑ _j : Fin m, p * p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsplit : ∑ j : Fin m, (if i = j then p else p * p) ≤
            ∑ j : Fin m, ((if i = j then p else 0) + p * p) :=
          Finset.sum_le_sum fun j _ => by split_ifs <;> nlinarith
        refine hsplit.trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i (fun _ => p),
          ite_eq_left (Finset.mem_univ i)]
      refine hle.trans (le_of_eq ?_)
      simp
      ring
    -- Apply Cauchy–Schwarz: `(E[Z])^2 ≤ E[Z^2] * Pr[Z > 0]`.
    let q : ℝ := (μ.toOuterMeasure {xs | x ∈ Finset.univ.image xs}).toReal
    have hq_eq : q = ∑ xs : Fin m → BitString n,
        (μ xs).toReal * (if x ∈ Finset.univ.image xs then (1 : ℝ) else 0) := by
      dsimp only [q]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun xs _ => ?_
      simp only [Set.mem_ofPred_eq]
      by_cases h : x ∈ Finset.univ.image xs <;> simp [h]
    have hCS : ((m : ℝ) * p) ^ 2 ≤ (((m : ℝ) * p) ^ 2 + (m : ℝ) * p) * q := by
      have h1 : (m : ℝ) * p = ∑ xs : Fin m → BitString n,
          (Real.sqrt (μ xs).toReal * Z xs) *
          (Real.sqrt (μ xs).toReal * if x ∈ Finset.univ.image xs then 1 else 0) := by
        rw [← hEZ]
        refine Finset.sum_congr rfl fun xs _ => ?_
        have hsq : Real.sqrt (μ xs).toReal * Real.sqrt (μ xs).toReal = (μ xs).toReal :=
          Real.mul_self_sqrt ENNReal.toReal_nonneg
        by_cases hx : x ∈ Finset.univ.image xs
        · simp only [hx, ↓reduceIte, mul_one]
          calc (μ xs).toReal * Z xs
              = (Real.sqrt (μ xs).toReal * Real.sqrt (μ xs).toReal) * Z xs := by rw [hsq]
            _ = Real.sqrt (μ xs).toReal * Z xs * Real.sqrt (μ xs).toReal := by ring
        · have hZ0 : Z xs = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : xs i ≠ x := fun heq => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
            simp [hne]
          simp [hx, hZ0]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun xs : Fin m → BitString n => Real.sqrt (μ xs).toReal * Z xs)
        (fun xs : Fin m → BitString n =>
          Real.sqrt (μ xs).toReal * if x ∈ Finset.univ.image xs then 1 else 0)
      rw [← h1] at hcs
      have hleft_eq : ∑ xs : Fin m → BitString n, (Real.sqrt (μ xs).toReal * Z xs) ^ 2 =
          ∑ xs : Fin m → BitString n, (μ xs).toReal * (Z xs) ^ 2 :=
        Finset.sum_congr rfl fun xs _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hright_eq : ∑ xs : Fin m → BitString n,
            (Real.sqrt (μ xs).toReal * if x ∈ Finset.univ.image xs then 1 else 0) ^ 2 = q := by
        rw [hq_eq]
        refine Finset.sum_congr rfl fun xs _ => ?_
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        split_ifs <;> simp
      rw [hleft_eq, hright_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hEZ2 ENNReal.toReal_nonneg)
    -- Deduce `(1/2) * min 1 (m * p) ≤ q`.
    by_cases hmp0 : (m : ℝ) * p = 0
    · have hiid0 : ((PMF.iid D m).toOuterMeasure {ys | x ∈ Finset.univ.image ys}).toReal ≤ 0 :=
        hmp0 ▸ hiid_le_mp
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      linarith
    · have hmp_pos : 0 < (m : ℝ) * p := lt_of_le_of_ne (by positivity) (Ne.symm hmp0)
      have hq_ge : (m : ℝ) * p / ((m : ℝ) * p + 1) ≤ q := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      by_cases hmp1 : (m : ℝ) * p ≤ 1
      · have h2 : (m : ℝ) * p / 2 ≤ (m : ℝ) * p / ((m : ℝ) * p + 1) :=
          div_le_div_of_nonneg_left hmp_pos.le (by linarith) (by linarith)
        linarith
      · have h2 : (1 / 2 : ℝ) ≤ (m : ℝ) * p / ((m : ℝ) * p + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        linarith
  -- Step 2: sum over `x ∈ H` and apply `prop_hitting_to_many`!
  have hsum_eq : ∀ ν : PMF (Fin m → BitString n),
      ∑ xs : Fin m → BitString n, (ν xs).toReal * (((Finset.univ.image xs) ∩ H).card : ℝ) =
      ∑ x ∈ H, (ν.toOuterMeasure {xs | x ∈ Finset.univ.image xs}).toReal := by
    intro ν
    have hcard : ∀ xs : Fin m → BitString n,
        (((Finset.univ.image xs) ∩ H).card : ℝ) =
        ∑ x ∈ H, if x ∈ Finset.univ.image xs then (1 : ℝ) else 0 := fun xs => by
      rw [Finset.inter_comm, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have hfilt : H.filter (fun x => x ∈ Finset.univ.image xs) = H ∩ Finset.univ.image xs := by
        ext x; simp
      rw [hfilt, Nat.cast_sum]
      simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun xs _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases h : x ∈ Finset.univ.image xs <;> simp [h]
  rw [hsum_eq μ]
  have hhalf : (1 / 2 : ℝ) *
      ∑ ys : Fin m → BitString n,
        (PMF.iid D m ys).toReal * (((Finset.univ.image ys) ∩ H).card : ℝ) ≤
      ∑ x ∈ H, (μ.toOuterMeasure {xs | x ∈ Finset.univ.image xs}).toReal := by
    rw [hsum_eq (PMF.iid D m), Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hpointwise x
  have hiid_exp : (k : ℝ) / 2 ≤
      ∑ ys : Fin m → BitString n,
        (PMF.iid D m ys).toReal * (((Finset.univ.image ys) ∩ H).card : ℝ) := by
    have hm_prob := prop_hitting_to_many hε hkm hhit
    have hmarkov : (k : ℝ) * ((PMF.iid D m).toOuterMeasure
        {ys | k ≤ ((Finset.univ.image ys) ∩ H).card}).toReal ≤
        ∑ ys : Fin m → BitString n,
          (PMF.iid D m ys).toReal * (((Finset.univ.image ys) ∩ H).card : ℝ) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun ys _ => ?_
      simp only [Set.mem_ofPred_eq]
      by_cases hy : k ≤ ((Finset.univ.image ys) ∩ H).card
      · rw [ite_eq_left hy, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy) ENNReal.toReal_nonneg
      · rw [ite_eq_right hy, mul_zero]
        positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

/-! ### Proposition `prop:imp2` and Lemma `lem:relate-2` (`online.tex:464-508`) -/

/-- **Proposition `prop:imp2`** (`online.tex:464-490`): if `H ⊆ {0, 1}^n` (`n ≥ 1`) is
`(ε, k)`-hit (`0 < ε`) by a size-`s` distribution `D` (`s ≥ 1`), then letting `m = ⌈2 * k / ε⌉₊`
and `N = max (2 * s + n) (Nat.clog 2 (m + 2) + 1)`, there exists a `CircuitAdversary n` of size
at most `14 * N + s + 12` (`= O(s + n + log m)`) that ignores learner predictions and produces at
least `k / 4` distinct elements of `H` in the first `m` rounds against EVERY online learner `A`. -/
theorem prop_imp2 {n s k : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) {H : Finset (BitString n)}
    {D : PMF (BitString n)} {ε : ℝ} (hε : 0 < ε) (hDs : IsSizeSDistribution n s D)
    (hhit : EpsKHit D H ε k) :
    let m := ⌈2 * (k : ℝ) / ε⌉₊
    let N := max (2 * s + n) (Nat.clog 2 (m + 2) + 1)
    ∃ adv : CircuitAdversary n,
      adv.size ≤ 14 * N + s + 12 ∧
      ∀ A : OnlineLearner (BitString n) Bool,
        (k : ℝ) / 4 ≤ ((distinctInSet H (adv.transcript A m)).card : ℝ) := by
  classical
  intro m N
  have hpos : 1 ≤ 2 * s + n := by omega
  obtain ⟨C, hC_sz, hC_dist⟩ := exists_circuit_fixedInput_of_isSizeSDistribution hpos hDs
  have hN_ge : 2 * s + n ≤ N := le_max_left _ _
  have hN_pos : 1 ≤ N := by omega
  have hm_lt : m ≤ 2 ^ N - 1 := by
    have hclog : Nat.clog 2 (m + 2) + 1 ≤ N := le_max_right _ _
    have hpow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by norm_num) (m + 2)
    have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ N := Nat.pow_le_pow_right two_pos (by omega)
    omega
  obtain ⟨step, hstep_comp, hpair_lfsr, hunif_lfsr⟩ :=
    exists_lfsr_pairwise_independent hN_pos hm_lt
  -- Map `BitString N → BitString n` via `C` on the first `2 * s + n` bits.
  let genFromN (v : BitString N) : BitString n :=
    C.eval Boolean.interpretation (fun i : Fin (2 * s + n) => v ⟨i.1, i.2.trans_le hN_ge⟩)
  let μ0 : PMF (Fin m → BitString N) :=
    (PMF.uniformOfFintype (BitString N × BitString N)).map
      (fun ab t i => (step^[t.1] ab.1) i ^^ ab.2 i)
  let μ : PMF (Fin m → BitString n) := μ0.map (fun f t => genFromN (f t))
  -- Pairwise independence and marginal `D` for `μ`.
  have hpair_μ : IsDWiseIndependent 2 μ := by
    intro S hScard
    -- Post-composition preserves `d`-wise independence (same 10-line argument as `FastPRG`).
    ext z
    have hcomp : S.restrict ∘ (fun (f : Fin m → BitString N) t => genFromN (f t)) =
        (fun (g : S → BitString N) i => genFromN (g i)) ∘ S.restrict := rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, hpair_lfsr S hScard, PMF.map_apply, tsum_fintype]
    have hfactor : ∀ i : S, (μ.map fun ω => ω i.1) (z i) =
        ∑ a : BitString N, if z i = genFromN a then (μ0.map fun ω => ω i.1) a else 0 := by
      intro i
      rw [PMF.map_comp]
      have : (fun (ω : Fin m → BitString n) => ω i.1) ∘
          (fun (f : Fin m → BitString N) t => genFromN (f t)) =
          genFromN ∘ (fun f : Fin m → BitString N => f i.1) := rfl
      rw [this, ← PMF.map_comp, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ => by by_cases h : z i = genFromN a <;> simp [h]
    rw [Cslib.Probability.PMF.pi_apply]
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Cslib.Probability.PMF.pi_apply]
    by_cases hzy : z = fun i : S => genFromN (y i)
    · rw [ite_eq_left hzy]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (congrFun hzy i)]
    · rw [ite_eq_right hzy]
      have ⟨i, hi⟩ : ∃ i : S, z i ≠ genFromN (y i) := by
        by_contra hall; push Not at hall; exact hzy (funext hall)
      symm
      refine Finset.prod_eq_zero (M₀ := ℝ≥0∞) (Finset.mem_univ i) ?_
      simp [hi]
  have hmarg_μ : ∀ t : Fin m, μ.map (fun xs => xs t) = D := by
    intro t
    rw [← hC_dist, circuitDistribution_eq_map]
    have h1 : μ.map (fun xs => xs t) = (μ0.map (fun f => f t)).map genFromN := by
      change (μ0.map (fun f t => genFromN (f t))).map (fun xs => xs t) = _
      rw [PMF.map_comp]
      symm
      rw [PMF.map_comp]
      rfl
    rw [h1, hunif_lfsr t]
    -- Projecting `Unif(BitString N)` to the first `2 * s + n` bits gives `Unif(BitString (2*s+n))`.
    let proj : BitString N → BitString (2 * s + n) := fun v i => v ⟨i.1, i.2.trans_le hN_ge⟩
    have hproj_unif : (PMF.uniformOfFintype (BitString N)).map proj =
        PMF.uniformOfFintype (BitString (2 * s + n)) := by
      let e : BitString N ≃ BitString (2 * s + n) × BitString (N - (2 * s + n)) :=
        { toFun := fun v => (proj v, fun j => v ⟨2 * s + n + j.1, by omega⟩)
          invFun := fun p i =>
            if h : i.1 < 2 * s + n then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - (2 * s + n), by omega⟩
          left_inv := fun v => by
            funext i; by_cases h : i.1 < 2 * s + n
            · simp [h, proj]
            · simp [h, show 2 * s + n + (i.1 - (2 * s + n)) = i.1 by omega]
          right_inv := fun ⟨a, b⟩ => by
            ext j
            · simp [proj, j.2]
            · have hge : ¬ (2 * s + n + j.1 < 2 * s + n) := by omega
              simp [hge] }
      have hcomp : proj = Prod.fst ∘ e := rfl
      rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e,
        ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
      have hc : (fun a : BitString (2 * s + n) =>
          ((PMF.uniformOfFintype (BitString (N - (2 * s + n)))).map (a, ·)).map Prod.fst) =
          fun a => PMF.pure a := by
        funext a; rw [PMF.map_comp]
        change (PMF.uniformOfFintype _).map (Function.const _ a) = PMF.pure a
        exact PMF.map_const _ _
      rw [hc, PMF.bind_pure]
    change (PMF.uniformOfFintype (BitString N)).map (C.eval Boolean.interpretation ∘ proj) = _
    rw [← PMF.map_comp, hproj_unif]
  -- By `prop_hitting_to_expected_pairwise` + averaging, pick a good seed `(a, b)`.
  have hkm : 2 * (k : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hexp := prop_hitting_to_expected_pairwise hε hkm hhit hpair_μ hmarg_μ
  have havg : ∃ ab : BitString N × BitString N,
      (k : ℝ) / 4 ≤
        (((Finset.univ.image fun t : Fin m =>
          genFromN (fun i => (step^[t.1] ab.1) i ^^ ab.2 i)) ∩ H).card : ℝ) := by
    have hsum_eq :
        ∑ xs : Fin m → BitString n, (μ xs).toReal * (((Finset.univ.image xs) ∩ H).card : ℝ) =
        ∑ ab : BitString N × BitString N,
          (PMF.uniformOfFintype (BitString N × BitString N) ab).toReal *
            (((Finset.univ.image fun t : Fin m =>
              genFromN (fun i => (step^[t.1] ab.1) i ^^ ab.2 i)) ∩ H).card : ℝ) := by
      dsimp only [μ, μ0]
      rw [PMF.map_comp, sum_map_mul_oc]
      rfl
    rw [hsum_eq] at hexp
    by_contra hall
    push Not at hall
    have hlt : ∑ ab : BitString N × BitString N,
        (PMF.uniformOfFintype (BitString N × BitString N) ab).toReal *
          (((Finset.univ.image fun t : Fin m =>
            genFromN (fun i => (step^[t.1] ab.1) i ^^ ab.2 i)) ∩ H).card : ℝ) <
        ∑ ab : BitString N × BitString N,
          (PMF.uniformOfFintype (BitString N × BitString N) ab).toReal * ((k : ℝ) / 4) := by
      refine Finset.sum_lt_sum (fun ab _ => mul_le_mul_of_nonneg_left (hall ab).le
        ENNReal.toReal_nonneg) ⟨(fun _ => false, fun _ => false), Finset.mem_univ _,
        mul_lt_mul_of_pos_left (hall _) ?_⟩
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      positivity
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt
    linarith
  obtain ⟨⟨a, b⟩, hab⟩ := havg
  -- Build the `CircuitAdversary n` with `stateBits = N + 1` (`(v : BitString N, init : Bool)`):
  -- At step 0 (`init = false`): outputs `nextState = (a, true)`, `lbl = false`, `nextX = genFromN
  -- (a ^^ b)`.
  -- At step `t + 1` (`init = true`): outputs `nextState = (step v, true)`, `lbl = false`,
  -- `nextX = genFromN ((step v) ^^ b)`.
  let W := (N + 1) + 1
  let advFn : BitString W → BitString ((N + 1) + 1 + n) := fun inp =>
    let v : BitString N := fun i => inp ⟨i.1, by omega⟩
    let init : Bool := inp ⟨N, by omega⟩
    let nextV : BitString N := fun i => if init then step v i else a i
    let masked : BitString N := fun i => nextV i ^^ b i
    let nextX : BitString n := genFromN masked
    fun outIdx =>
      if h1 : outIdx.1 < N then nextV ⟨outIdx.1, h1⟩
      else if outIdx.1 = N then true
      else if outIdx.1 = N + 1 then false
      else nextX ⟨outIdx.1 - (N + 2), by omega⟩
  have hcomp_adv : complexity Boolean.interpretation advFn ≤ 13 * N + s + 10 := by
    obtain ⟨cStep, hcStep, hcStep_sz⟩ := exists_computes_size_eq_complexity
      (I := Boolean.interpretation) (f := step)
    let s0 : Set (BooleanFunction W) := inputs W ∪ ({fun _ => false} ∪ {fun _ => true})
    have h0 : Synthesis Boolean.interpretation (inputs W) ({fun _ => false} ∪ {fun _ => true}) 2 :=
      (Synthesis.const false).union (Synthesis.const true)
    have hstep_syn : Synthesis Boolean.interpretation s0
        (Set.range fun i : Fin N => fun inp : BitString W => step (fun j => inp ⟨j.1, by omega⟩) i)
        (4 * N + 1) := by
      have hs1 := synthesis_of_circuit_oc (I := Boolean.interpretation) (s := s0) cStep
        (fun (j : Fin N) (inp : BitString W) => inp ⟨j.1, by dsimp only [W]; omega⟩)
        (fun j => Or.inl ⟨⟨j.1, by dsimp only [W]; omega⟩, rfl⟩)
      refine hs1.mono Set.Subset.rfl ?_ (hcStep_sz.le.trans hstep_comp)
      rintro _ ⟨i, rfl⟩
      exact ⟨i, funext fun inp => congrFun (hcStep _) i⟩
    let s1 := s0 ∪ Set.range fun i : Fin N => fun inp : BitString W =>
      step (fun j => inp ⟨j.1, by omega⟩) i
    -- `nextV` via `N` muxes (`4 * N` gates).
    have hnextV : Synthesis Boolean.interpretation s1
        (Set.range fun i : Fin N => fun inp : BitString W =>
          if inp ⟨N, by omega⟩ then step (fun j => inp ⟨j.1, by omega⟩) i else a i) (4 * N) := by
      simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
        (fun i : Fin N => fun inp : BitString W =>
          if inp ⟨N, by omega⟩ then step (fun j => inp ⟨j.1, by omega⟩) i else a i)
        (fun _ => 4) fun i => by
          refine synthesis_mux_oc (Or.inl (Or.inl ⟨⟨N, by omega⟩, rfl⟩)) (Or.inr ⟨i, rfl⟩) ?_
          cases a i
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
    let s2 := s1 ∪ Set.range fun i : Fin N => fun inp : BitString W =>
      if inp ⟨N, by omega⟩ then step (fun j => inp ⟨j.1, by omega⟩) i else a i
    -- `masked i = nextV i ^^ b i` (`4 * N` gates via `Synthesis.xor`).
    have hmasked : Synthesis Boolean.interpretation s2
        (Set.range fun i : Fin N => fun inp : BitString W =>
          (if inp ⟨N, by omega⟩ then step (fun j => inp ⟨j.1, by omega⟩) i else a i) ^^ b i)
        (4 * N) := by
      simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
        (fun i : Fin N => fun inp : BitString W =>
          (if inp ⟨N, by omega⟩ then step (fun j => inp ⟨j.1, by omega⟩) i else a i) ^^ b i)
        (fun _ => 4) fun i => by
          refine (Synthesis.of_mem (s := s2) (Or.inr ⟨i, rfl⟩)).xor (Synthesis.of_mem ?_)
          cases b i
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    let s3 := s2 ∪ Set.range fun i : Fin N => fun inp : BitString W =>
      (if inp ⟨N, by omega⟩ then step (fun j => inp ⟨j.1, by omega⟩) i else a i) ^^ b i
    -- `nextX = C.eval (first 2*s+n bits of masked)` (`≤ s` gates).
    have hnextX : Synthesis Boolean.interpretation s3
        (Set.range fun j : Fin n => fun inp : BitString W =>
          genFromN (fun i =>
            (if inp ⟨N, by omega⟩ then step (fun k => inp ⟨k.1, by omega⟩) i else a i) ^^ b i) j)
        s := by
      have hsC := synthesis_of_circuit_oc (I := Boolean.interpretation) (s := s3) C
        (fun (i : Fin (2 * s + n)) (inp : BitString W) =>
          (if inp ⟨N, by dsimp only [W]; omega⟩ then
              step (fun k : Fin N => inp ⟨k.1, by dsimp only [W]; omega⟩) ⟨i.1, i.2.trans_le hN_ge⟩
            else a ⟨i.1, i.2.trans_le hN_ge⟩) ^^ b ⟨i.1, i.2.trans_le hN_ge⟩)
        (fun i => Or.inr ⟨⟨i.1, i.2.trans_le hN_ge⟩, rfl⟩)
      exact hsC.mono Set.Subset.rfl Set.Subset.rfl hC_sz
    have h01 := h0.comp hstep_syn
    have h02 := h01.comp (hnextV.mono
      (by rintro f hf; dsimp only [s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
      Set.Subset.rfl le_rfl)
    have h03 := h02.comp (hmasked.mono
      (by rintro f hf; dsimp only [s2, s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
      Set.Subset.rfl le_rfl)
    have hall := h03.comp (hnextX.mono
      (by rintro f hf; dsimp only [s3, s2, s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
      Set.Subset.rfl le_rfl)
    have hall_range : Synthesis Boolean.interpretation (inputs W)
        (Set.range fun outIdx : Fin ((N + 1) + 1 + n) => fun inp : BitString W => advFn inp outIdx)
        (13 * N + s + 10) := by
      refine hall.mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨outIdx, rfl⟩
      dsimp only [advFn]
      by_cases h1 : outIdx.1 < N
      · simp only [h1, ↓reduceDIte]
        exact Or.inl (Or.inl (Or.inr ⟨⟨outIdx.1, h1⟩, rfl⟩))
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : outIdx.1 = N
        · simp only [h2, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
        · simp only [h2, ↓reduceIte]
          by_cases h3 : outIdx.1 = N + 1
          · simp only [h3, ↓reduceIte]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
          · simp only [h3, ↓reduceIte]
            exact Or.inr ⟨⟨outIdx.1 - (N + 2), by omega⟩, rfl⟩
    obtain ⟨c, hc, hcsz⟩ := hall_range.exists_circuit_outputs
    exact (complexity_le_of_computes c hc).trans hcsz
  obtain ⟨cAdv, hcAdv, hcAdv_sz⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := advFn)
  have hcAdv_eq : ∀ x, cAdv.eval Boolean.interpretation x = advFn x := hcAdv
  let adv : CircuitAdversary n := { stateBits := N + 1, circuit := cAdv }
  refine ⟨adv, ?_, fun A => ?_⟩
  · rw [CircuitAdversary.size_eq]
    dsimp only [adv]
    omega
  · -- Track `adv.run A t`: for every `t`, state is `(step^[t] a, true)` and current `x` is
    -- `genFromN ((step^[t] a) ^^ b)`, so all `t < m` appear in `adv.transcript A m`!
    have hinv : ∀ t : ℕ,
        let (st, x, hist) := adv.run A t
        (∀ i : Fin N, st ⟨i.1, by dsimp only [adv]; omega⟩ = step^[t] a i) ∧
        st ⟨N, by dsimp only [adv]; omega⟩ = true ∧
        x = genFromN (fun i => step^[t] a i ^^ b i) ∧
        ∀ u < t, genFromN (fun i => step^[u] a i ^^ b i) ∈ hist.map Prod.fst := by
      intro t
      induction t with
      | zero =>
        simp only [CircuitAdversary.run_zero, CircuitAdversary.step_eq, adv, hcAdv_eq, advFn]
        refine ⟨fun i => by simp [i.2], by simp, funext fun j => ?_, fun u hu => (by omega)⟩
        simp [show ¬ (N + 1 + 1 + j.1 < N) by omega, show N + 1 + 1 + j.1 ≠ N by omega,
          show N + 1 + 1 + j.1 ≠ N + 1 by omega, show N + 1 + 1 + j.1 - (N + 2) = j.1 by omega]
      | succ t ih =>
        rcases hrun_eq : adv.run A t with ⟨st, x, hist⟩
        rw [hrun_eq] at ih
        obtain ⟨hst_eq, hinit_t, hx_eq, hhist_mem⟩ := ih
        simp only [CircuitAdversary.run_succ, hrun_eq, CircuitAdversary.step_eq, adv, hcAdv_eq,
          advFn]
        have hst_fun : (fun j : Fin N => st ⟨j.1, by dsimp only [adv]; omega⟩) = step^[t] a :=
          funext hst_eq
        refine ⟨fun i => ?_, by simp, funext fun j => ?_, fun u hu => ?_⟩
        · simp [i.2, hinit_t, hst_fun, Function.iterate_succ_apply']
        · simp [show ¬ (N + 1 + 1 + j.1 < N) by omega, show N + 1 + 1 + j.1 ≠ N by omega,
            show N + 1 + 1 + j.1 ≠ N + 1 by omega, show N + 1 + 1 + j.1 - (N + 2) = j.1 by omega,
            hinit_t, hst_fun, Function.iterate_succ_apply']
        · rw [List.map_append, List.mem_append]
          by_cases hut : u < t
          · exact Or.inl (hhist_mem u hut)
          · have heq : u = t := by omega
            subst heq
            exact Or.inr (by simp [hx_eq])
    have hsub : (Finset.univ.image fun t : Fin m =>
        genFromN (fun i => (step^[t.1] a) i ^^ b i)) ∩ H ⊆
        distinctInSet H (adv.transcript A m) := by
      intro x hx
      obtain ⟨hxIm, hxH⟩ := Finset.mem_inter.mp hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxIm
      rw [distinctInSet_eq_inter, CircuitAdversary.transcript_eq]
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hinv m).2.2.2 t.1 t.2), hxH⟩
    exact hab.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **Lemma `lem:relate-2`** (`online.tex:422-425, 491-508`): `OnlineEvasiveConjecture` implies
`ExplicitEvasiveConjecture`. -/
theorem lem_relate_2 : OnlineEvasiveConjecture → ExplicitEvasiveConjecture := by
  intro ⟨H, c₀, hExpl, hSuper, hOnline⟩
  let c : ℕ := 2 * c₀ + 1
  refine ⟨H, c, hExpl, hSuper, fun p => ?_⟩
  let p_adv : Polynomial ℕ := Polynomial.C 2 * p ^ 2 + Polynomial.X + Polynomial.C 1
  obtain ⟨N₀, hN₀⟩ := hOnline p_adv
  -- Choose `N` large enough that for all `s ≥ n ≥ N`:
  -- (1) `14 * max (2 * s + n) (clog 2 (2 * s^(c+1) + 2) + 1) + s + 12 ≤ 2 * s^2`,
  -- (2) `2 * s^(c+1) ≤ (2 * s^2)^(c₀ + 1)`,
  -- (3) `(2 * s^2)^c₀ < s^c / 4`.
  let N : ℕ := max N₀ (max (100 * (c + 2)) (4 * 2 ^ c₀ + 4))
  refine ⟨N, fun n hn s hns hs_le D hDs => ?_⟩
  by_contra hmiss
  have hhit : EpsKHit D (H n) (1 / (s : ℝ)) (s ^ c) := epsKHit_iff_not_epsKMiss.mpr hmiss
  have hn1 : 1 ≤ n := by
    have : 4 ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    omega
  have hs_ge_n : n ≤ s := by omega
  have hs_ge4 : 4 * 2 ^ c₀ + 4 ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hn.trans hs_ge_n))
  have hs_geC : 100 * (c + 2) ≤ s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hn.trans hs_ge_n))
  have hs_pos : 1 ≤ s := by omega
  have hε_pos : (0 : ℝ) < 1 / (s : ℝ) := by positivity
  obtain ⟨adv, hadv_sz, hadv_hit⟩ := prop_imp2 hn1 hs_pos hε_pos hDs hhit
  let m := ⌈2 * ((s ^ c : ℕ) : ℝ) / (1 / (s : ℝ))⌉₊
  have hm_eq : m = 2 * s ^ (c + 1) := by
    dsimp only [m]
    have h1 : 2 * ((s ^ c : ℕ) : ℝ) / (1 / (s : ℝ)) = ((2 * s ^ (c + 1) : ℕ) : ℝ) := by
      rw [one_div, div_inv_eq_mul, pow_succ]; push_cast; ring
    rw [h1, Nat.ceil_natCast]
  let s' := 2 * s ^ 2
  have hs'_ge_n : max 1 n ≤ s' := by
    dsimp only [s']
    have : s ≤ s ^ 2 := Nat.le_self_pow (by omega) s
    omega
  have hs'_le_p : s' ≤ p_adv.eval n := by
    dsimp only [s', p_adv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    have : s ^ 2 ≤ (p.eval n) ^ 2 := Nat.pow_le_pow_left hs_le 2
    omega
  have hadv_le_s' : adv.size ≤ s' := by
    refine hadv_sz.trans ?_
    have hclog_le : Nat.clog 2 (m + 2) + 1 ≤ (c + 2) * s + 4 := by
      have hm2 : m + 2 ≤ 2 ^ ((c + 2) * s + 2) := by
        rw [hm_eq]
        have hs2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
        calc 2 * s ^ (c + 1) + 2
            ≤ 2 * (2 ^ s) ^ (c + 1) + 2 * (2 ^ s) ^ (c + 1) := by
              have hpow : 1 ≤ (2 ^ s) ^ (c + 1) := Nat.one_le_pow _ _ (by positivity)
              have h1 : s ^ (c + 1) ≤ (2 ^ s) ^ (c + 1) := Nat.pow_le_pow_left hs2 _
              omega
          _ = 4 * 2 ^ (s * (c + 1)) := by rw [← pow_mul]; ring
          _ = 2 ^ (s * (c + 1) + 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ ((c + 2) * s + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
      have hclog := Nat.clog_le_of_le_pow hm2
      omega
    have hN_le : max (2 * s + n) (Nat.clog 2 (m + 2) + 1) ≤ (c + 2) * s + 4 := by
      refine max_le ?_ hclog_le
      have hc1 : 1 ≤ c := by dsimp only [c]; omega
      nlinarith
    dsimp only [m] at hN_le
    dsimp only [s']
    have h1 : 14 * ((c + 2) * s + 4) + s + 12 ≤ 2 * s ^ 2 := by nlinarith
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hN_le) s) 12).trans h1
  have hm_le_rounds : m ≤ s' ^ (c₀ + 1) := by
    rw [hm_eq]
    dsimp only [s', c]
    calc 2 * s ^ (2 * c₀ + 1 + 1)
        = 2 * (s ^ 2) ^ (c₀ + 1) := by
          rw [← pow_mul, show 2 * (c₀ + 1) = 2 * c₀ + 1 + 1 by omega]
      _ ≤ 2 ^ (c₀ + 1) * (s ^ 2) ^ (c₀ + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ = (2 * s ^ 2) ^ (c₀ + 1) := (mul_pow 2 (s ^ 2) (c₀ + 1)).symm
  -- Apply `hOnline` at `s'`: in `s'^(c₀+1)` rounds against `defaultZeroLearner n (s'^c₀)`, at most
  -- `s'^c₀` distinct elements of `H n` appear.
  have hon := hN₀ n (le_trans (le_max_left _ _) hn) s' hs'_ge_n hs'_le_p adv hadv_le_s'
  have hhit_m := hadv_hit (defaultZeroLearner n (s' ^ c₀))
  -- Since `m ≤ s'^(c₀+1)`, `distinctInSet (transcript m) ⊆ distinctInSet (transcript (s'^(c₀+1)))`.
  have hsub : distinctInSet (H n) (adv.transcript (defaultZeroLearner n (s' ^ c₀)) m) ⊆
      distinctInSet (H n) (adv.transcript (defaultZeroLearner n (s' ^ c₀)) (s' ^ (c₀ + 1))) := by
    intro x hx
    rw [distinctInSet_eq_inter] at hx ⊢
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    have hpref : ∀ t₁ t₂, t₁ ≤ t₂ →
        ∀ p ∈ adv.transcript (defaultZeroLearner n (s' ^ c₀)) t₁,
          p ∈ adv.transcript (defaultZeroLearner n (s' ^ c₀)) t₂ := by
      intro t₁ t₂ hle p hp
      induction t₂, hle using Nat.le_induction with
      | base => exact hp
      | succ t₂ _ iht => rw [CircuitAdversary.transcript_succ]; exact List.mem_append_left _ iht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx1)
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p, hpref m (s' ^ (c₀ + 1)) hm_le_rounds p hp, rfl⟩), hx2⟩
  have hcard_le : (distinctInSet (H n) (adv.transcript (defaultZeroLearner n (s' ^ c₀)) m)).card ≤
      s' ^ c₀ := (Finset.card_le_card hsub).trans hon
  have hcard_le_r :
      ((distinctInSet (H n) (adv.transcript (defaultZeroLearner n (s' ^ c₀)) m)).card : ℝ) ≤
      (s' ^ c₀ : ℕ) := by exact_mod_cast hcard_le
  -- Yet `s'^c₀ < s^c / 4`, contradiction!
  have hstrict : 4 * (s' ^ c₀) < s ^ c := by
    dsimp only [s', c]
    rw [mul_pow, ← pow_mul, show s ^ (2 * c₀ + 1) = s * s ^ (2 * c₀) by rw [pow_succ']]
    have hpow_pos : 0 < s ^ (2 * c₀) := Nat.pos_of_ne_zero (by positivity)
    have hlt : 4 * 2 ^ c₀ < s := by omega
    calc 4 * (2 ^ c₀ * s ^ (2 * c₀)) = (4 * 2 ^ c₀) * s ^ (2 * c₀) := by ring
      _ < s * s ^ (2 * c₀) := Nat.mul_lt_mul_of_pos_right hlt hpow_pos
  have hstrict_r : 4 * ((s' ^ c₀ : ℕ) : ℝ) < ((s ^ c : ℕ) : ℝ) := by exact_mod_cast hstrict
  dsimp only [m] at hcard_le_r
  linarith

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses (`docs/CHECKLIST.md`) -/

/-- Non-degenerate witness showing `IsDeltaDense`, `EpsKMiss`, `EpsKHit`, `IsSizeSDistribution`,
and `IsExplicitSetFamily` are jointly satisfiable on genuine non-trivial Boolean domains (`n = 2`,
proper nonempty subset `H` with `|H| = 2`, `0 < |H| < 2^n`). -/
theorem nonvacuity_evasive_and_samplable :
    ∃ (H : Finset (BitString 2)) (D : PMF (BitString 2)),
      0 < H.card ∧ H.card < 2 ^ 2 ∧
      IsDeltaDense 2 (1 / 2) H ∧
      IsSizeSDistribution 2 1 D ∧
      EpsKHit D H (1 / 4) 1 ∧
      EpsKMiss D H (1 / 4) 2 ∧
      IsExplicitSetFamily (fun n => Finset.univ.filter fun x : BitString n =>
        if h : 0 < n then x ⟨0, h⟩ = true else False) := by
  let H : Finset (BitString 2) := Finset.univ.filter fun x : BitString 2 => x 0 = true
  let D : PMF (BitString 2) := PMF.uniformOfFintype (BitString 2)
  have hcard : H.card = 2 := by decide
  refine ⟨H, D, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDeltaDense_iff, hcard]; norm_num
  · refine ⟨2, Circuit.wiring Boolean.signature id, by simp, ?_⟩
    rw [circuitDistribution_eq_map]
    have hid : (Circuit.wiring Boolean.signature (id : Fin 2 → Fin 2)).eval Boolean.interpretation =
        id := by funext x i; simp [Circuit.eval_wiring]
    rw [hid, PMF.map_id]
  · intro Hstar hHstar
    have hdiff : 1 ≤ (H \ Hstar).card := by
      have := Finset.card_sdiff_add_card_inter H Hstar
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H) (s₂ := Hstar))
      omega
    rw [probOfSet_eq_sum]
    have hterm : ∀ x ∈ H \ Hstar, (D x).toReal = 1 / 4 := fun x _ => by
      simp [D, PMF.uniformOfFintype_apply, BitString]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hdiff_r : (1 : ℝ) ≤ ((H \ Hstar).card : ℝ) := by exact_mod_cast hdiff
    linarith
  · refine ⟨H, by omega, ?_⟩
    simp [probOfSet_empty]
  · refine ⟨Polynomial.C 2, fun n => ?_⟩
    by_cases h0 : 0 < n
    · refine ⟨Circuit.wiring Boolean.signature (fun _ : Fin 1 => ⟨0, h0⟩), by simp, fun x => ?_⟩
      simp [Circuit.eval_wiring, h0]
    · obtain ⟨c, hc, hcsz⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
        (f := single fun _ : BitString n => false)
      have h1 : complexity Boolean.interpretation (single fun _ : BitString n => false) ≤ 1 :=
        (Synthesis.const false).complexity_le
      refine ⟨c, by simp; omega, fun x => ?_⟩
      have := congrFun (hc x) 0
      simpa [h0] using this

end Papers.arxiv_2512_01276
