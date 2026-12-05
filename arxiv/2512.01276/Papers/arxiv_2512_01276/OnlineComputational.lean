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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import CslibFrontier.Probability.UniformNat
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.PRFF

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.OnlineStatistical

/-!
# Online Computational Separations and Online-to-Batch Reduction (`arXiv:2512.01276`, §7.3)

This module formalizes Section 7.3 (`online.tex:205-338`):

- `PolyTimeOnlineLearner`: uniform polynomial-time deterministic online learners backed by
  `ComputableInPolyTime`.
- `fact_littlestone` (`online.tex:285-289`, online-to-batch for mistake rate): any
  `PolyTimeOnlineLearner` achieving mistake rate `≤ ε` at convergence time `k(n)` yields a
  `PolyTimePACLearner` with sample complexity `dyadicSize (k n) ≤ 2 * (k n + 1)` and expected
  error at most `ε` (hence `≤ 3 / 8 + 5 * ε`).
- `resettingDefaultZeroLearner`: block-resetting default-zero online learner (`online.tex:319-336`)
  together with the block-start hardcoded circuit adversary reduction.
- `thm_online_computational` (`online.tex:268-337`): conditional computational separation between
  online learning against efficient vs. unbounded adversaries assuming `OnlineEvasiveConjecture`
  and nonuniform one-way functions.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Crypto Cslib.Probability
open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

private theorem sum_map_mul_oc {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((μ.map f) b).toReal * g b = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have hpt (b : β) : ((μ.map f) b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp_rw [hpt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Polynomial-Time Online Learners and Fact `fact:littlestone` (`online.tex:285-289`) -/

/-- A deterministic polynomial-time online learner (`online.tex:36-44`): given `(n, hist, x)` it
predicts a Boolean label in polynomial time. -/
structure PolyTimeOnlineLearner where
  /-- Deterministic prediction function taking `(n, history, instance)`. -/
  predict : ℕ → List (List Bool × Bool) → List Bool → Bool
  /-- Uniform polynomial-time certificate. -/
  polyTime : ComputableInPolyTime (fun p : (ℕ × List (List Bool × Bool)) × List Bool =>
    predict p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList (encPair encBits encBool))) encBits) encBool

/-- View a `PolyTimeOnlineLearner` at input length `n` as an `OnlineLearner (BitString n) Bool`. -/
def PolyTimeOnlineLearner.toOnlineLearner (A : PolyTimeOnlineLearner) (n : ℕ) :
    OnlineLearner (BitString n) Bool :=
  fun hist x => A.predict n (hist.map fun p => (List.ofFn p.1, p.2)) (List.ofFn x)

/-- Random-prefix online-to-batch `PolyTimePACLearner` built from a `PolyTimeOnlineLearner` `A`
and a polynomial-time convergence schedule `k : ℕ → ℕ`: draws `m = dyadicSize (k n)` examples,
samples `t ~ Unif({0, ..., m - 1})` via `sampleDyadicIndex (k n)`, and returns the prefix
`(n, S.take t)` as the hypothesis evaluated by `A.predict`. -/
@[expose] noncomputable def onlineToBatchLearner (A : PolyTimeOnlineLearner) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) : PolyTimePACLearner where
  Hyp := ℕ × List (List Bool × Bool)
  encHyp := encPair encUnary (encList (encPair encBits encBool))
  sampleCount := fun n => dyadicSize (k n)
  sampleCount_polyTime := by exact ComputableInPolyTime.unary_dyadicSize.comp hk
  learn := fun n S => (fun t => (n, S.take t)) <$> ProbComp.sampleDyadicIndex (k n)
  learn_ppt := by
    have hidx : IsPPTOn (encPair encUnary (encList (encPair encBits encBool))) encUnary
        (fun p : ℕ × List (List Bool × Bool) => ProbComp.sampleDyadicIndex (k p.1)) :=
      isPPTOn_sampleDyadicIndex (hk.comp (ComputableInPolyTime.fst _ _))
    have hpost : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool × Bool)) × ℕ => (q.1.1, q.1.2.take q.2))
        (encPair (encPair encUnary (encList (encPair encBits encBool))) encUnary)
        (encPair encUnary (encList (encPair encBits encBool))) := by
      have hq1 := ComputableInPolyTime.fst (encPair encUnary (encList (encPair encBits encBool)))
        encUnary
      have hq2 := ComputableInPolyTime.snd (encPair encUnary (encList (encPair encBits encBool)))
        encUnary
      have hn := (ComputableInPolyTime.fst encUnary (encList (encPair encBits encBool))).comp hq1
      have hS := (ComputableInPolyTime.snd encUnary (encList (encPair encBits encBool))).comp hq1
      exact hn.prod (ComputableInPolyTime.listTakeWithInput hS hq2)
    exact hidx.map_with hpost
  eval := fun h x => A.predict h.1 h.2 x
  eval_polyTime := A.polyTime

/-- Exact online-to-batch expectation identity: on `m = dyadicSize (k n)` i.i.d. examples from `D`
labeled by `f`, `expectedError (onlineToBatchLearner A k hk) D f` equals the expected mistake
rate `(1 / m) * E_{xs ~ D^m}[mistakes (A.toOnlineLearner n) (labeled xs)]`. -/
theorem expectedError_onlineToBatchLearner_eq (A : PolyTimeOnlineLearner) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) {n : ℕ} (D : PMF (BitString n))
    (f : BooleanFunction n) :
    let m := dyadicSize (k n)
    expectedError ((onlineToBatchLearner A k hk).toRPACLearner n) D f =
      (1 / (m : ℝ)) *
        ∑ xs : Fin m → BitString n, (PMF.iid D m xs).toReal *
          (mistakes (A.toOnlineLearner n) (List.ofFn fun i : Fin m => (xs i, f (xs i))) : ℝ) := by
  classical
  intro m
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize (k n))
  have hlearn_eq : (onlineToBatchLearner A k hk).toRPACLearner n =
      fun S : Fin ((onlineToBatchLearner A k hk).sampleCount n) → BitString n × Bool =>
        (PMF.uniformOfFintype (Fin m)).map
          (fun t : Fin m => A.toOnlineLearner n ((List.ofFn S).take t.1)) := by
    funext S
    rw [PolyTimePACLearner.toRPACLearner_apply]
    dsimp only [onlineToBatchLearner] at S ⊢
    rw [ProbComp.eval_map, ProbComp.eval_sampleDyadicIndex, PMF.map_comp, PMF.map_comp]
    congr 1
    funext t x
    simp only [Function.comp_apply, PolyTimeOnlineLearner.toOnlineLearner, List.map_take]
    rw [List.map_ofFn]
    rfl
  -- Expand `expectedError` as an expectation over `(xs, t)`.
  have hexp_expand :
      expectedError ((onlineToBatchLearner A k hk).toRPACLearner n) D f =
      (1 / (m : ℝ)) * ∑ t : Fin m, ∑ xs : Fin m → BitString n, (PMF.iid D m xs).toReal *
        trueError D f (A.toOnlineLearner n ((List.ofFn fun i : Fin m => (xs i,
          f (xs i))).take t.1)) := by
    rw [expectedError_eq_sum, labeledSampleDist_eq_map, hlearn_eq]
    change ∑ h : BooleanFunction n,
        ((((PMF.iid D m).map fun xs : Fin m → BitString n => fun i => (xs i, f (xs i))).bind
          fun S => (PMF.uniformOfFintype (Fin m)).map
            fun t : Fin m => A.toOnlineLearner n ((List.ofFn S).take t.1)) h).toReal *
          trueError D f h = _
    simp_rw [PMF.bind_map, PMF.bind_apply, tsum_fintype, Function.comp_apply,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ xs : Fin m → BitString n,
        ∑ h : BooleanFunction n,
          (PMF.iid D m xs).toReal *
            (((PMF.uniformOfFintype (Fin m)).map
              (fun t : Fin m => A.toOnlineLearner n
                ((List.ofFn fun i : Fin m => (xs i, f (xs i))).take t.1))) h).toReal *
            trueError D f h =
        (1 / (m : ℝ)) * ∑ t : Fin m, (PMF.iid D m xs).toReal *
          trueError D f (A.toOnlineLearner n
            ((List.ofFn fun i : Fin m => (xs i, f (xs i))).take t.1)) := fun xs => by
      have hfactor : ∀ h : BooleanFunction n,
          (PMF.iid D m xs).toReal *
            (((PMF.uniformOfFintype (Fin m)).map
              (fun t : Fin m => A.toOnlineLearner n
                ((List.ofFn fun i : Fin m => (xs i, f (xs i))).take t.1))) h).toReal *
            trueError D f h =
          (PMF.iid D m xs).toReal *
            ((((PMF.uniformOfFintype (Fin m)).map
              (fun t : Fin m => A.toOnlineLearner n
                ((List.ofFn fun i : Fin m => (xs i, f (xs i))).take t.1))) h).toReal *
              trueError D f h) := fun h => by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [sum_map_mul_oc]
      simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hexp_expand]
  congr 1
  -- For each `t : Fin m`, the fresh draw `x ~ D` has the same law as `xs t` given `xs` on
  -- `{0..t-1}`!
  have hfresh : ∀ (m₀ : ℕ), 0 < m₀ → ∀ t : Fin m₀,
      ∑ xs : Fin m₀ → BitString n, (PMF.iid D m₀ xs).toReal *
        trueError D f (A.toOnlineLearner n
          ((List.ofFn fun i : Fin m₀ => (xs i, f (xs i))).take t.1)) =
      ∑ xs : Fin m₀ → BitString n, (PMF.iid D m₀ xs).toReal *
        (if A.toOnlineLearner n ((List.ofFn fun i : Fin m₀ => (xs i, f (xs i))).take t.1) (xs t) ≠
            f (xs t) then (1 : ℝ) else 0) := by
    intro m₀ hm₀_pos t
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
    let e : (Fin (m' + 1) → BitString n) ≃ BitString n × (Fin m' → BitString n) :=
      { toFun := fun xs => (xs t, t.removeNth xs)
        invFun := fun p => t.insertNth p.1 p.2
        left_inv := fun xs => Fin.insertNth_self_removeNth t xs
        right_inv := fun ⟨x, rest⟩ => Prod.ext (by simp) (by simp) }
    have hpref_indep : ∀ (xs ys : Fin (m' + 1) → BitString n),
        t.removeNth xs = t.removeNth ys →
        (List.ofFn fun i : Fin (m' + 1) => (xs i, f (xs i))).take t.1 =
        (List.ofFn fun i : Fin (m' + 1) => (ys i, f (ys i))).take t.1 := by
      intro xs ys hrem
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.length_take, List.length_ofFn] at hj1
      have hjt : j < t.1 := by omega
      have hjm : j < m' := by omega
      have hsucc : t.succAbove ⟨j, hjm⟩ = ⟨j, by omega⟩ := by
        simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hjt]
      have hxeq : xs ⟨j, by omega⟩ = ys ⟨j, by omega⟩ := by
        have := congrFun hrem ⟨j, hjm⟩
        simpa [Fin.removeNth, hsucc] using this
      rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      exact Prod.ext hxeq (congrArg f hxeq)
    -- Define `prefOf rest := prefix` using `e.symm (default, rest)`.
    let prefOf (rest : Fin m' → BitString n) : List (BitString n × Bool) :=
      (List.ofFn fun i : Fin (m' + 1) =>
        (e.symm (fun _ => false, rest) i, f (e.symm (fun _ => false, rest) i))).take t.1
    have hpref_eq : ∀ xs : Fin (m' + 1) → BitString n,
        (List.ofFn fun i : Fin (m' + 1) => (xs i, f (xs i))).take t.1 =
          prefOf (t.removeNth xs) := by
      intro xs
      apply hpref_indep
      simp [e, Equiv.coe_fn_mk]
    have hiid_split : ∀ xs : Fin (m' + 1) → BitString n,
        (PMF.iid D (m' + 1) xs).toReal =
          (D (xs t)).toReal * (PMF.iid D m' (t.removeNth xs)).toReal := fun xs => by
      simp only [Cslib.Probability.PMF.iid_apply, Fin.prod_univ_succAbove _ t, ENNReal.toReal_mul]
      rfl
    -- Rewrite both sides through `e`.
    have hlhs : ∑ xs : Fin (m' + 1) → BitString n, (PMF.iid D (m' + 1) xs).toReal *
          trueError D f (A.toOnlineLearner n
            ((List.ofFn fun i => (xs i, f (xs i))).take t.1)) =
        ∑ rest : Fin m' → BitString n, (PMF.iid D m' rest).toReal *
          trueError D f (A.toOnlineLearner n (prefOf rest)) := by
      have hbij := Fintype.sum_equiv e
        (fun xs => (PMF.iid D (m' + 1) xs).toReal *
          trueError D f (A.toOnlineLearner n ((List.ofFn fun i => (xs i, f (xs i))).take t.1)))
        (fun p : BitString n × (Fin m' → BitString n) =>
          (D p.1).toReal * (PMF.iid D m' p.2).toReal *
            trueError D f (A.toOnlineLearner n (prefOf p.2)))
        (fun xs => by rw [hiid_split xs, hpref_eq xs]; rfl)
      rw [hbij, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ => ?_
      simp_rw [mul_assoc, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hrhs : ∑ xs : Fin (m' + 1) → BitString n, (PMF.iid D (m' + 1) xs).toReal *
          (if A.toOnlineLearner n ((List.ofFn fun i => (xs i, f (xs i))).take t.1) (xs t) ≠
              f (xs t) then (1 : ℝ) else 0) =
        ∑ rest : Fin m' → BitString n, (PMF.iid D m' rest).toReal *
          trueError D f (A.toOnlineLearner n (prefOf rest)) := by
      have hbij := Fintype.sum_equiv e
        (fun xs => (PMF.iid D (m' + 1) xs).toReal *
          (if A.toOnlineLearner n ((List.ofFn fun i => (xs i, f (xs i))).take t.1) (xs t) ≠
              f (xs t) then (1 : ℝ) else 0))
        (fun p : BitString n × (Fin m' → BitString n) =>
          (D p.1).toReal * (PMF.iid D m' p.2).toReal *
            (if A.toOnlineLearner n (prefOf p.2) p.1 ≠ f p.1 then (1 : ℝ) else 0))
        (fun xs => by rw [hiid_split xs, hpref_eq xs]; rfl)
      rw [hbij, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ => ?_
      rw [trueError_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hne : f x ≠ A.toOnlineLearner n (prefOf rest) x
      · simp [hne, Ne.symm hne]; ring
      · have heq : A.toOnlineLearner n (prefOf rest) x = f x := (not_ne_iff.mp hne).symm
        simp [heq]
    rw [hlhs, hrhs]
  simp_rw [hfresh m hm_pos]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  -- `mistakes A (List.ofFn S) = ∑ t : Fin m, if A ((List.ofFn S).take t) (S t).1 ≠ (S t).2 then 1
  -- else 0`.
  have hmist_sum : ∀ S : Fin m → BitString n × Bool,
      (mistakes (A.toOnlineLearner n) (List.ofFn S) : ℝ) =
      ∑ t : Fin m,
        if A.toOnlineLearner n ((List.ofFn S).take t.1) (S t).1 ≠ (S t).2 then (1 : ℝ) else 0 := by
    intro S
    rw [mistakes_eq_card]
    have hcard : (Finset.univ.filter fun t : Fin (List.ofFn S).length =>
        A.toOnlineLearner n ((List.ofFn S).take t.1) ((List.ofFn S)[t].1) ≠
          (List.ofFn S)[t].2).card =
        (Finset.univ.filter fun t : Fin m =>
          A.toOnlineLearner n ((List.ofFn S).take t.1) (S t).1 ≠ (S t).2).card := by
      refine Finset.card_bij
        (fun t _ => (⟨t.1, by simpa only [List.length_ofFn] using t.2⟩ : Fin m))
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin,
            List.getElem_ofFn] at ht ⊢
          exact ht)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun t ht => ⟨⟨t.1, by simpa only [List.length_ofFn] using t.2⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin,
            List.getElem_ofFn] at ht ⊢
          exact ht, rfl⟩)
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  exact (hmist_sum fun i => (xs i, f (xs i))).symm

/-- **Fact `fact:littlestone`** (`online.tex:285-289`): if a polynomial-time online learner `A`
has mistake rate at most `ε` at convergence time `k(n)` on every realizable sequence of `C n`,
then `onlineToBatchLearner A k hk` is a `PolyTimePACLearner` with sample complexity
`dyadicSize (k n) ≤ 2 * (k n + 1)` achieving expected error at most `ε` (hence `≤ 3 / 8 + 5 * ε`)
on every distribution `D` and every `f ∈ C n`. -/
theorem fact_littlestone (A : PolyTimeOnlineLearner) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) {n : ℕ} {C : ConceptClass (BitString n) Bool}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrate : ∀ S : List (BitString n × Bool), Realizable C S → k n ≤ S.length → 0 < S.length →
      (mistakes (A.toOnlineLearner n) S : ℝ) / (S.length : ℝ) ≤ ε)
    (D : PMF (BitString n)) {f : BooleanFunction n} (hf : f ∈ C) :
    expectedError ((onlineToBatchLearner A k hk).toRPACLearner n) D f ≤ ε ∧
    expectedError ((onlineToBatchLearner A k hk).toRPACLearner n) D f ≤ 3 / 8 + 5 * ε := by
  have hm_gt : k n < dyadicSize (k n) := lt_dyadicSize (k n)
  have hm_pos : (0 : ℝ) < (dyadicSize (k n) : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm_gt
  have hbound : expectedError ((onlineToBatchLearner A k hk).toRPACLearner n) D f ≤ ε := by
    rw [expectedError_onlineToBatchLearner_eq]
    calc (1 / (dyadicSize (k n) : ℝ)) *
          ∑ xs : Fin (dyadicSize (k n)) → BitString n, (PMF.iid D (dyadicSize (k n)) xs).toReal *
            (mistakes (A.toOnlineLearner n) (List.ofFn fun i => (xs i, f (xs i))) : ℝ)
        ≤ (1 / (dyadicSize (k n) : ℝ)) *
          ∑ xs : Fin (dyadicSize (k n)) → BitString n, (PMF.iid D (dyadicSize (k n)) xs).toReal *
            (ε * (dyadicSize (k n) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ =>
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) (by positivity)
          have hreal : Realizable C (List.ofFn fun i : Fin (dyadicSize (k n)) => (xs i,
            f (xs i))) :=
            ⟨f, hf, fun p hp => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; rfl⟩
          have hlen : (List.ofFn fun i : Fin (dyadicSize (k n)) => (xs i, f (xs i))).length =
              dyadicSize (k n) := List.length_ofFn
          have hr := hrate _ hreal (by omega) (by omega)
          rw [hlen, div_le_iff₀ hm_pos] at hr
          exact hr
      _ = ε := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          field_simp [hm_pos.ne']
  exact ⟨hbound, by linarith⟩

/-! ### Block-Resetting Default-Zero Learner and Theorem `thm:online-computational` -/

/-- Block-resetting default-zero online learner (`online.tex:321-323`): clears its `cap`-element
queue at the start of every block of length `blockLen` (when `blockLen > 0`). -/
def resettingDefaultZeroLearner (n blockLen cap : ℕ) : OnlineLearner (BitString n) Bool :=
  fun hist x =>
    if blockLen = 0 then defaultZeroLearner n cap hist x
    else defaultZeroLearner n cap (hist.drop ((hist.length / blockLen) * blockLen)) x

/-- Single queue-update step on raw bitstring lists matching `defaultZeroUpdate`. -/
private def rawQueueStep (cap : ℕ) (acc : List (List Bool)) (p : List Bool × Bool) :
    List (List Bool) :=
  if p.2 && !acc.any (fun u => u == p.1) then
    if cap == 0 then []
    else if acc.length < cap then acc ++ [p.1]
    else acc.tail ++ [p.1]
  else acc

private theorem length_encList_rawQueueStep_le (cap : ℕ) (acc : List (List Bool))
    (p : List Bool × Bool) :
    (encList encBits (rawQueueStep cap acc p)).length ≤
      (encList encBits acc).length + (encPair encBits encBool p).length := by
  dsimp only [rawQueueStep]
  have hp_le : (frame p.1).length ≤ (encPair encBits encBool p).length := by
    rw [length_encPair, length_frame, encBits_apply]; omega
  split_ifs with h1 h2 h3
  · simp
  · simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
      encBits_apply]
    omega
  · simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
      encBits_apply]
    have htail : (encList encBits acc.tail).length ≤ (encList encBits acc).length :=
      ((List.tail_sublist acc).flatMap (frame ∘ encBits)).length_le
    omega
  · omega

private theorem length_encList_foldl_rawQueueStep_le (cap : ℕ) (L : List (List Bool × Bool)) :
    (encList encBits (L.foldl (rawQueueStep cap) [])).length ≤
      (encList (encPair encBits encBool) L).length := by
  suffices ∀ acc : List (List Bool),
      (encList encBits (L.foldl (rawQueueStep cap) acc)).length ≤
        (encList encBits acc).length + (encList (encPair encBits encBool) L).length by
    simpa using this []
  induction L with
  | nil => intro acc; simp
  | cons p ps ih =>
    intro acc
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    have h1 := ih (rawQueueStep cap acc p)
    have h2 := length_encList_rawQueueStep_le cap acc p
    omega

/-- The block-resetting default-zero learner with polynomial-time schedules `blockLen` and `cap`
is a genuine `PolyTimeOnlineLearner`. -/
def resettingDefaultZeroPolyTime (blockLen cap : ℕ → ℕ)
    (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary) : PolyTimeOnlineLearner where
  predict := fun n hist x =>
    let b := blockLen n
    let c := cap n
    let slice := if b == 0 then hist else hist.drop ((hist.length / b) * b)
    (slice.foldl (rawQueueStep c) []).any (fun u => u == x)
  polyTime := by
    let encIn := encPair (encPair encUnary (encList (encPair encBits encBool))) encBits
    have hpair := ComputableInPolyTime.fst (encPair encUnary (encList (encPair encBits encBool)))
      encBits
    have hx := ComputableInPolyTime.snd (encPair encUnary (encList (encPair encBits encBool)))
      encBits
    have hn := (ComputableInPolyTime.fst encUnary (encList (encPair encBits encBool))).comp hpair
    have hhist := (ComputableInPolyTime.snd encUnary (encList (encPair encBits encBool))).comp hpair
    have hb := hblock.comp hn
    have hc := hcap.comp hn
    have hhlen : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool × Bool)) × List Bool => p.1.2.length) encIn encUnary :=
      (ComputableInPolyTime.length_list (encPair encBits encBool)).comp hhist
    have hdiv_bin : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool × Bool)) × List Bool => p.1.2.length / blockLen p.1.1)
        encIn encNat :=
      ComputableInPolyTime.binary_div'
        (ComputableInPolyTime.unary_to_binary.comp hhlen)
        (ComputableInPolyTime.unary_to_binary.comp hb)
    have hdiv : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool × Bool)) × List Bool => p.1.2.length / blockLen p.1.1)
        encIn encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hdiv_bin hhlen
        (fun p => Nat.div_le_self _ _)
    have hdrop : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool × Bool)) × List Bool =>
          p.1.2.drop ((p.1.2.length / blockLen p.1.1) * blockLen p.1.1))
        encIn (encList (encPair encBits encBool)) :=
      ComputableInPolyTime.listDropWithInput hhist (by fun_prop)
    have hslice : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool × Bool)) × List Bool =>
          if blockLen p.1.1 == 0 then p.1.2
          else p.1.2.drop ((p.1.2.length / blockLen p.1.1) * blockLen p.1.1))
        encIn (encList (encPair encBits encBool)) := by
      refine ComputableInPolyTime.ite (by fun_prop) hhist hdrop
    have hstep_pt : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool)) × (List Bool × Bool) =>
          rawQueueStep q.1.1 q.1.2 q.2)
        (encPair (encPair encUnary (encList encBits)) (encPair encBits encBool))
        (encList encBits) := by
      unfold rawQueueStep
      have hq1 := ComputableInPolyTime.fst (encPair encUnary (encList encBits))
        (encPair encBits encBool)
      have hq2 := ComputableInPolyTime.snd (encPair encUnary (encList encBits))
        (encPair encBits encBool)
      have hcap' := (ComputableInPolyTime.fst encUnary (encList encBits)).comp hq1
      have hacc' := (ComputableInPolyTime.snd encUnary (encList encBits)).comp hq1
      have hp1 := (ComputableInPolyTime.fst encBits encBool).comp hq2
      have hp2 := (ComputableInPolyTime.snd encBits encBool).comp hq2
      have hany : ComputableInPolyTime
          (fun q : (ℕ × List (List Bool)) × (List Bool × Bool) =>
            q.1.2.any fun u => u == q.2.1)
          (encPair (encPair encUnary (encList encBits)) (encPair encBits encBool)) encBool :=
        ComputableInPolyTime.anyWithInput hacc' (by fun_prop)
      have hsing : ComputableInPolyTime
          (fun q : (ℕ × List (List Bool)) × (List Bool × Bool) => [q.2.1])
          (encPair (encPair encUnary (encList encBits)) (encPair encBits encBool))
          (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp (hp1.prod (ComputableInPolyTime.const []))
      have happ1 : ComputableInPolyTime
          (fun q : (ℕ × List (List Bool)) × (List Bool × Bool) => q.1.2 ++ [q.2.1])
          (encPair (encPair encUnary (encList encBits)) (encPair encBits encBool))
          (encList encBits) :=
        (ComputableInPolyTime.listAppend encBits).comp (hacc'.prod hsing)
      have happ2 : ComputableInPolyTime
          (fun q : (ℕ × List (List Bool)) × (List Bool × Bool) => q.1.2.tail ++ [q.2.1])
          (encPair (encPair encUnary (encList encBits)) (encPair encBits encBool))
          (encList encBits) :=
        (ComputableInPolyTime.listAppend encBits).comp
          (((ComputableInPolyTime.listTail encBits).comp hacc').prod hsing)
      refine ComputableInPolyTime.ite (by fun_prop)
        (ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const [])
          (ComputableInPolyTime.ite_decide
            (ComputableInPolyTime.unary_lt'
              ((ComputableInPolyTime.length_list encBits).comp hacc') hcap')
            happ1 happ2))
        hacc'
    have hfold : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool × Bool)) × List Bool =>
          (if blockLen p.1.1 == 0 then p.1.2
            else p.1.2.drop ((p.1.2.length / blockLen p.1.1) * blockLen p.1.1)).foldl
            (rawQueueStep (cap p.1.1)) [])
        encIn (encList encBits) := by
      refine ComputableInPolyTime.foldlWith (encA := encPair encBits encBool)
        (encL := encList (encPair encBits encBool)) (encP := encUnary) (encB := encList encBits)
        (par := fun p => cap p.1.1)
        (list := fun p => if blockLen p.1.1 == 0 then p.1.2
          else p.1.2.drop ((p.1.2.length / blockLen p.1.1) * blockLen p.1.1))
        (init := fun _ => [])
        (step := fun c acc item => rawQueueStep c acc item)
        hc hslice (ComputableInPolyTime.const []) hstep_pt
        (B := fun p => (encIn p).length)
        PolyBounded.self ?_
      intro p i _
      refine (length_encList_foldl_rawQueueStep_le _ _).trans ?_
      have hsub1 : ((if blockLen p.1.1 == 0 then p.1.2
          else p.1.2.drop ((p.1.2.length / blockLen p.1.1) * blockLen p.1.1)).take i).Sublist
          p.1.2 := by
        split_ifs
        · exact List.take_sublist i p.1.2
        · exact (List.take_sublist i _).trans (List.drop_sublist _ p.1.2)
      have hlen_sub : (encList (encPair encBits encBool)
          ((if blockLen p.1.1 == 0 then p.1.2
            else p.1.2.drop ((p.1.2.length / blockLen p.1.1) * blockLen p.1.1)).take i)).length ≤
          (encList (encPair encBits encBool) p.1.2).length :=
        (hsub1.flatMap (frame ∘ encPair encBits encBool)).length_le
      refine hlen_sub.trans ?_
      simp only [encIn, length_encPair]
      omega
    exact ComputableInPolyTime.anyWithInput hfold (by fun_prop)

/-- `resettingDefaultZeroPolyTime` realizes `resettingDefaultZeroLearner` identically. -/
theorem resettingDefaultZeroPolyTime_toOnlineLearner (blockLen cap : ℕ → ℕ)
    (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary) (n : ℕ) :
    (resettingDefaultZeroPolyTime blockLen cap hblock hcap).toOnlineLearner n =
      resettingDefaultZeroLearner n (blockLen n) (cap n) := by
  funext hist x
  have hofFn_inj : Function.Injective (List.ofFn : BitString n → List Bool) := fun a b h => by
    funext j; have := congrArg (fun l : List Bool => l[j.1]?) h; simpa using this
  have hfold_eq : ∀ (L : List (BitString n × Bool)) (acc : List (BitString n)),
      (L.map fun p => (List.ofFn p.1, p.2)).foldl (rawQueueStep (cap n)) (acc.map List.ofFn) =
        (L.foldl (defaultZeroUpdate (cap n)) acc).map List.ofFn := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hstep : rawQueueStep (cap n) (acc.map List.ofFn) (List.ofFn p.1, p.2) =
          (defaultZeroUpdate (cap n) acc p).map List.ofFn := by
        unfold rawQueueStep
        rw [defaultZeroUpdate_eq]
        have hany : (acc.map List.ofFn).any (fun u => u == List.ofFn p.1) = decide (p.1 ∈ acc) := by
          apply Bool.eq_iff_iff.mpr
          simp [List.any_eq_true, hofFn_inj.eq_iff]
        rw [hany]
        cases hp2 : p.2 <;> by_cases hmem : p.1 ∈ acc
        · simp [hmem]
        · simp [hmem]
        · simp [hmem]
        · simp only [hmem, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte,
            not_false_eq_true, and_self, beq_iff_eq, List.length_map]
          by_cases hc0 : cap n = 0
          · simp [hc0]
          · simp only [hc0, ↓reduceIte]
            by_cases hlt : acc.length < cap n
            · simp [hlt]
            · simp [hlt, List.map_tail]
      rw [hstep, ih]
  unfold PolyTimeOnlineLearner.toOnlineLearner resettingDefaultZeroPolyTime
    resettingDefaultZeroLearner
  dsimp only
  simp only [defaultZeroLearner_apply, defaultZeroQueue_eq_foldl]
  by_cases hb0 : blockLen n = 0
  · simp only [hb0, beq_self_eq_true, ↓reduceIte]
    have hq := hfold_eq hist []
    simp only [List.map_nil] at hq
    rw [hq]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, hofFn_inj.eq_iff]
  · simp only [hb0, beq_iff_eq, ↓reduceIte, List.length_map, ← List.map_drop]
    have hq := hfold_eq (hist.drop ((hist.length / blockLen n) * blockLen n)) []
    simp only [List.map_nil] at hq
    rw [hq]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, hofFn_inj.eq_iff]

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
      (fun x => if cond x then f x else g x) := by
    funext x; cases cond x <;> simp
  exact heq ▸ h1.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Hardcoding a block-start state `(st₀, x₀)` into a `CircuitAdversary n` `adv` yields a
`CircuitAdversary n` `adv'` of size at most `5 * adv.size + 4 * n + 10` whose first `L` rounds
against `defaultZeroLearner n cap` match rounds `[b * L, (b + 1) * L)` of `adv` against
`resettingDefaultZeroLearner n L cap` (`online.tex:324-325`). -/
private theorem exists_blockStartAdversary {n : ℕ} (adv : CircuitAdversary n)
    (st₀ : BitString adv.stateBits) (x₀ : BitString n) :
    ∃ adv' : CircuitAdversary n,
      adv'.size ≤ 5 * adv.size + 4 * n + 10 ∧
      ∀ (L cap : ℕ), 0 < L → ∀ (b : ℕ) (hist₀ : List (BitString n × Bool)),
        hist₀.length = b * L →
        adv.run (resettingDefaultZeroLearner n L cap) (b * L) = (st₀, x₀, hist₀) →
        ∀ r ≤ L,
          (adv.run (resettingDefaultZeroLearner n L cap) (b * L + r)).2.2 =
            hist₀ ++ adv'.transcript (defaultZeroLearner n cap) r := by
  let S := adv.stateBits
  let W := (S + 1) + 1
  let stepFn : BitString W → BitString ((S + 1) + 1 + n) := fun inp =>
    let st : BitString S := fun i => inp ⟨i.1, by omega⟩
    let init : Bool := inp ⟨S, by omega⟩
    let yPrev : Bool := inp ⟨S + 1, by omega⟩
    let subInp : BitString (S + 1) :=
      fun i => if h : i.1 < S then st ⟨i.1, h⟩ else yPrev
    let subOut := adv.circuit.eval Boolean.interpretation subInp
    fun outIdx =>
      if h1 : outIdx.1 < S then
        if init then subOut ⟨outIdx.1, by omega⟩ else st₀ ⟨outIdx.1, h1⟩
      else if h2 : outIdx.1 = S then true
      else if h3 : outIdx.1 = S + 1 then
        if init then subOut ⟨S, by omega⟩ else false
      else
        if init then subOut ⟨S + 1 + (outIdx.1 - (S + 2)), by have := outIdx.2; omega⟩
        else x₀ ⟨outIdx.1 - (S + 2), by have := outIdx.2; omega⟩
  have hcomp : complexity Boolean.interpretation stepFn ≤ adv.circuit.size + 4 * S + 4 * n + 8 := by
    let s0 : Set (BooleanFunction W) := inputs W ∪ ({fun _ => false} ∪ {fun _ => true})
    have h0 : Synthesis Boolean.interpretation (inputs W) ({fun _ => false} ∪ {fun _ => true}) 2 :=
      (Synthesis.const false).union (Synthesis.const true)
    let subInpFn (inp : BitString W) : BitString (S + 1) :=
      fun i => if h : i.1 < S then inp ⟨i.1, by omega⟩ else inp ⟨S + 1, by omega⟩
    have hsub : Synthesis Boolean.interpretation s0
        (Set.range fun j : Fin (S + 1 + n) => fun inp : BitString W =>
          adv.circuit.eval Boolean.interpretation (subInpFn inp) j)
        adv.circuit.size :=
      synthesis_of_circuit_oc (I := Boolean.interpretation) (s := s0) adv.circuit
        (fun i inp => subInpFn inp i) (fun i => by
          dsimp only [subInpFn]
          by_cases h : i.1 < S
          · simp only [h, ↓reduceDIte]; exact Or.inl ⟨⟨i.1, by omega⟩, rfl⟩
          · simp only [h, ↓reduceDIte]; exact Or.inl ⟨⟨S + 1, by omega⟩, rfl⟩)
    let s1 := s0 ∪ Set.range fun j : Fin (S + 1 + n) => fun inp : BitString W =>
      adv.circuit.eval Boolean.interpretation (subInpFn inp) j
    -- `S` muxes for next state (`4 * S` gates).
    have hm1 : Synthesis Boolean.interpretation s1
        (Set.range fun i : Fin S => fun inp : BitString W =>
          if inp ⟨S, by omega⟩ then adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨i.1,
            by omega⟩
          else st₀ i) (4 * S) := by
      simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
        (fun i : Fin S => fun inp : BitString W =>
          if inp ⟨S, by omega⟩ then adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨i.1,
            by omega⟩
          else st₀ i)
        (fun _ => 4) fun i => by
          refine synthesis_mux_oc (s := s1) (Or.inl (Or.inl ⟨⟨S, by omega⟩, rfl⟩))
            (Or.inr ⟨⟨i.1, by omega⟩, rfl⟩) ?_
          cases st₀ i
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
    let s2 := s1 ∪ Set.range fun i : Fin S => fun inp : BitString W =>
      if inp ⟨S, by omega⟩ then adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨i.1,
        by omega⟩
      else st₀ i
    -- `1` AND gate for `lbl = init && subOut S`.
    let lblFn : BooleanFunction W := fun inp =>
      if inp ⟨S, by omega⟩ then adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨S, by omega⟩
      else false
    have hlbl : Synthesis Boolean.interpretation s2 {lblFn} 1 := by
      have ha := (Synthesis.of_mem (I := Boolean.interpretation) (s := s2)
        (Or.inl (Or.inl (Or.inl ⟨⟨S, by omega⟩, rfl⟩)))).and
        (Synthesis.of_mem (I := Boolean.interpretation) (s := s2)
          (Or.inl (Or.inr ⟨⟨S, by omega⟩, rfl⟩)))
      have heq : (fun inp : BitString W =>
          inp ⟨S, by omega⟩ && adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨S,
            by omega⟩) = lblFn := by
        funext inp; dsimp only [lblFn]; cases inp ⟨S, by omega⟩ <;> rfl
      exact heq ▸ ha
    let s3 := s2 ∪ {lblFn}
    -- `n` muxes for `nextX` (`4 * n` gates).
    have hm2 : Synthesis Boolean.interpretation s3
        (Set.range fun j : Fin n => fun inp : BitString W =>
          if inp ⟨S, by omega⟩ then
            adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨S + 1 + j.1, by omega⟩
          else x₀ j) (4 * n) := by
      simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
        (fun j : Fin n => fun inp : BitString W =>
          if inp ⟨S, by omega⟩ then
            adv.circuit.eval Boolean.interpretation (subInpFn inp) ⟨S + 1 + j.1, by omega⟩
          else x₀ j)
        (fun _ => 4) fun j => by
          refine synthesis_mux_oc (s := s3) (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨S, by omega⟩, rfl⟩))))
            (Or.inl (Or.inl (Or.inr ⟨⟨S + 1 + j.1, by omega⟩, rfl⟩))) ?_
          cases x₀ j
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
    have h01 := h0.comp hsub
    have h02 := h01.comp (hm1.mono
      (by rintro f hf; dsimp only [s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
      Set.Subset.rfl le_rfl)
    have h03 := h02.comp (hlbl.mono
      (by rintro f hf; dsimp only [s2, s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
      Set.Subset.rfl le_rfl)
    have hall := h03.comp (hm2.mono
      (by rintro f hf; dsimp only [s3, s2, s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
      Set.Subset.rfl le_rfl)
    have hsyn : Synthesis Boolean.interpretation (inputs W)
        (Set.range fun outIdx => fun inp => stepFn inp outIdx)
        (adv.circuit.size + 4 * S + 4 * n + 8) := by
      refine hall.mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨outIdx, rfl⟩
      dsimp only [stepFn]
      by_cases h1 : outIdx.1 < S
      · simp only [h1, ↓reduceDIte, Set.mem_union]
        exact Or.inl (Or.inl (Or.inr ⟨⟨outIdx.1, h1⟩, rfl⟩))
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : outIdx.1 = S
        · simp only [h2, ↓reduceDIte, Set.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : outIdx.1 = S + 1
          · simp only [h3, ↓reduceDIte, Set.mem_union]
            exact Or.inl (Or.inr rfl)
          · simp only [h3, ↓reduceDIte, Set.mem_union]
            exact Or.inr ⟨⟨outIdx.1 - (S + 2), by have := outIdx.2; omega⟩, rfl⟩
    obtain ⟨c, hc, hsz⟩ := hsyn.exists_circuit_outputs
    exact (complexity_le_of_computes c hc).trans hsz
  obtain ⟨c, hc, hcsz⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := stepFn)
  have hceval : ∀ x, c.eval Boolean.interpretation x = stepFn x := hc
  let adv' : CircuitAdversary n := { stateBits := S + 1, circuit := c }
  refine ⟨adv', ?_, ?_⟩
  · rw [CircuitAdversary.size_eq]
    have hsz : adv.stateBits + adv.circuit.size = adv.size := (CircuitAdversary.size_eq adv).symm
    dsimp only [adv', S]
    omega
  · intro L cap hL b hist₀ hlen₀ hrun₀ r hr
    -- Stronger induction tracking state `(st, true)` and instance `x` alongside transcript!
    suffices ∀ r ≤ L,
        let (st, x, hist) := adv.run (resettingDefaultZeroLearner n L cap) (b * L + r)
        let (st', x', hist') := adv'.run (defaultZeroLearner n cap) r
        (∀ i : Fin S, st' ⟨i.1, by change i.1 < S + 1; omega⟩ = st i) ∧
        st' ⟨S, by change S < S + 1; omega⟩ = true ∧
        x' = x ∧ hist = hist₀ ++ hist' by
      rw [CircuitAdversary.transcript_eq]
      exact (this r hr).2.2.2
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.add_zero, hrun₀, CircuitAdversary.run_zero, CircuitAdversary.step_eq, adv',
        hceval, stepFn, List.append_nil]
      refine ⟨fun i => by simp [i.2], by simp, funext fun j => ?_, trivial⟩
      simp [show ¬ (S + 1 + 1 + j.1 < S) by omega, show S + 1 + 1 + j.1 ≠ S by omega,
        show S + 1 + 1 + j.1 ≠ S + 1 by omega, show S + 1 + 1 + j.1 - (S + 2) = j.1 by omega]
    | succ r ih =>
      intro hr
      obtain ⟨hst_eq, hinit_t, hx_eq, hhist_eq⟩ := ih (by omega)
      have hlen_hist' : (adv'.run (defaultZeroLearner n cap) r).2.2.length = r := by
        rw [← CircuitAdversary.transcript_eq]; exact adv'.length_transcript _ r
      -- On round `b * L + r` (`r < L`), `resettingDefaultZeroLearner n L cap` drops `b * L`
      -- entries!
      have hdrop_eq : (hist₀ ++ (adv'.run (defaultZeroLearner n cap) r).2.2).drop
          (((hist₀ ++ (adv'.run (defaultZeroLearner n cap) r).2.2).length / L) * L) =
          (adv'.run (defaultZeroLearner n cap) r).2.2 := by
        have hlen_tot : (hist₀ ++ (adv'.run (defaultZeroLearner n cap) r).2.2).length =
          b * L + r := by
          rw [List.length_append, hlen₀, hlen_hist']
        have hdiv : (b * L + r) / L = b := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hlen_tot, hdiv, ← hlen₀, List.drop_left]
      have hpred_eq :
          resettingDefaultZeroLearner n L cap
            (adv.run (resettingDefaultZeroLearner n L cap) (b * L + r)).2.2
            (adv.run (resettingDefaultZeroLearner n L cap) (b * L + r)).2.1 =
          defaultZeroLearner n cap
            (adv'.run (defaultZeroLearner n cap) r).2.2
            (adv'.run (defaultZeroLearner n cap) r).2.1 := by
        rw [resettingDefaultZeroLearner, ite_eq_right (by omega), hhist_eq, hdrop_eq, hx_eq]
      -- Now unfold one step of `run` on both sides.
      rw [show b * L + (r + 1) = (b * L + r) + 1 by omega]
      simp only [CircuitAdversary.run_succ, hpred_eq]
      simp only [CircuitAdversary.step_eq, adv', hceval, stepFn, Nat.lt_succ_self, lt_irrefl,
        ↓reduceDIte]
      have hinit_t' : ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
          (defaultZeroLearner n cap) r).1 ⟨S, Nat.lt_succ_self S⟩ = true := hinit_t
      have hsub_eq : (fun i : Fin (S + 1) =>
          if h : i.1 < S then
            if h' : i.1 < S + 1 then
              ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                (defaultZeroLearner n cap) r).1 ⟨i.1, h'⟩
            else
              defaultZeroLearner n cap
                ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                  (defaultZeroLearner n cap) r).2.2
                ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                  (defaultZeroLearner n cap) r).2.1
          else
            defaultZeroLearner n cap
              ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                (defaultZeroLearner n cap) r).2.2
              ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                (defaultZeroLearner n cap) r).2.1) =
          (fun i : Fin (S + 1) =>
            if h : i.1 < S then
              (adv.run (resettingDefaultZeroLearner n L cap) (b * L + r)).1 ⟨i.1, h⟩
            else
              defaultZeroLearner n cap
                ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                  (defaultZeroLearner n cap) r).2.2
                ({ stateBits := S + 1, circuit := c : CircuitAdversary n}.run
                  (defaultZeroLearner n cap) r).2.1) := by
        funext i
        by_cases hi : i.1 < S
        · have hi' : i.1 < S + 1 := by omega
          simp only [hi, hi', ↓reduceDIte]
          exact hst_eq ⟨i.1, hi⟩
        · simp only [hi, ↓reduceDIte]
      refine ⟨fun i => ?_, ?_, funext fun j => ?_, ?_⟩
      · simp only [i.2, ↓reduceDIte, hinit_t', ↓reduceIte, hsub_eq]; rfl
      · trivial
      · simp only [show ¬ (S + 1 + 1 + j.1 < S) by omega, show S + 1 + 1 + j.1 ≠ S by omega,
          show S + 1 + 1 + j.1 ≠ S + 1 by omega, show S + 1 + 1 + j.1 - (S + 2) = j.1 by omega,
          ↓reduceDIte, hinit_t', ↓reduceIte, hsub_eq]; rfl
      · rw [hhist_eq, List.append_assoc]
        congr 2
        refine congrArg (fun p => [p]) (Prod.ext hx_eq.symm ?_)
        simp only [show ¬ (S + 1 < S) by omega, show S + 1 ≠ S by omega, ↓reduceDIte,
          hinit_t', ↓reduceIte, hsub_eq]
        rfl

/-- **Theorem `thm:online-computational`** (`online.tex:268-337`): assuming
`OnlineEvasiveConjecture` and the existence of a nonuniform one-way function, there exists a
concept class `C` of polynomial-size circuits such that:
1. Every concept in `C n` is computed by a Boolean circuit of size `≤ poly(n)`.
2. Hardness against polynomial-time online learners: NO `PolyTimeOnlineLearner A` and polynomial
   schedule `q : Polynomial ℕ` achieves mistake rate `< 1 / 100` at convergence time `q(n)` on
   all realizable sequences of `C n` for all sufficiently large `n`.
3. Learnability against efficient circuit adversaries: for every polynomials `p_s, p_inv_eps`,
   there exist a `PolyTimeOnlineLearner A_s`, a polynomial convergence time `k : Polynomial ℕ`,
   and `N` such that for all `n ≥ N` and every valid `CircuitAdversary` of size `≤ p_s.eval n`,
   `mistakeRate (A_s.toOnlineLearner n) (adv.transcript (A_s.toOnlineLearner n)) (k.eval n) ≤
   1 / (p_inv_eps.eval n + 1)`. -/
theorem thm_online_computational (hConj : OnlineEvasiveConjecture)
    (hOWF : ∃ f : List Bool → List Bool, NonuniformOneWay f) :
    ∃ (C : ∀ n, ConceptClass (BitString n) Bool) (p_C : Polynomial ℕ),
      (∀ n, ∀ f ∈ C n, complexity Boolean.interpretation (single f) ≤ p_C.eval n) ∧
      (∀ (A : PolyTimeOnlineLearner) (q : Polynomial ℕ),
        ¬ (∃ N : ℕ, ∀ n ≥ N, ∀ S : List (BitString n × Bool),
            Realizable (C n) S → q.eval n ≤ S.length → 0 < S.length →
              (mistakes (A.toOnlineLearner n) S : ℝ) / (S.length : ℝ) ≤ 1 / 100)) ∧
      (∀ (p_s p_inv_eps : Polynomial ℕ),
        ∃ (A_s : PolyTimeOnlineLearner) (k_conv : Polynomial ℕ) (N : ℕ),
          ∀ n ≥ N, ∀ adv : CircuitAdversary n, adv.size ≤ p_s.eval n →
            adv.ValidFor (C n) (A_s.toOnlineLearner n) →
            mistakeRate (A_s.toOnlineLearner n) (adv.transcript (A_s.toOnlineLearner n))
              (k_conv.eval n) ≤ 1 / (((p_inv_eps.eval n : ℕ) : ℝ) + 1)) := by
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
  have hpoly_pt : ∀ q : Polynomial ℕ, ComputableInPolyTime q.eval encUnary encUnary := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simpa only [Polynomial.eval_add] using by fun_prop
    | monomial k a =>
      have heq : (fun n : ℕ => (Polynomial.monomial k a).eval n) = fun n => a * n ^ k := by
        funext n; simp [Polynomial.eval_monomial]
      rw [heq]; fun_prop
  refine ⟨C, p_prf + p_H + Polynomial.C 1, ?_, ?_, ?_⟩
  · -- Part 1: polynomial circuit size.
    intro n f hf
    obtain ⟨g, ⟨s, rfl⟩, rfl⟩ := mem_restrictClass.mp hf
    obtain ⟨c_H, hc_H_sz, hc_H_ev⟩ := hp_H n
    have hcomp_H : complexity Boolean.interpretation
        (single fun x : BitString n => decide (x ∈ H n)) ≤ p_H.eval n :=
      (complexity_le_of_computes c_H
        (Circuit.computes_single_iff.mpr hc_H_ev)).trans hc_H_sz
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
      _ ≤ p_prf.eval n + p_H.eval n + 1 :=
        Nat.add_le_add (Nat.add_le_add (hp_prf n s) hcomp_H) hand_le
  · -- Part 2: hardness via `fact_littlestone` + `lem_PRFF_to_hardness_of_learning`.
    intro A q ⟨N₀, hN₀⟩
    let L := onlineToBatchLearner A q.eval (hpoly_pt q)
    let D : ∀ n, PMF (BitString n) := fun n =>
      if h : (H n).Nonempty then PMF.uniformOfFinset (H n) h else PMF.uniformOfFintype (BitString n)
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
    have hlearn_all : ∀ n ≥ 1,
        (∑ s : BitString n,
          (PMF.uniformOfFintype (BitString n) s).toReal *
            expectedError (L.toRPACLearner n) (D n)
              (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)) ≤
          if n ≥ N then 1 / 100 else 1 := by
      intro n _
      split_ifs with hnN
      · have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
        have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
        have hHpos : 0 < (H n).card := by
          have hgt := hN₁ n hn1
          have hq : (0 : ℝ) < q_big.eval (n : ℝ) := by
            dsimp only [q_big]
            simp only [map_add, map_mul, map_natCast, map_one, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_one,
              Polynomial.eval_pow, Polynomial.eval_X]
            positivity
          exact Nat.cast_pos.mp (hq.trans hgt)
        have hHne : (H n).Nonempty := Finset.card_pos.mp hHpos
        have hDn : D n = PMF.uniformOfFinset (H n) hHne := by simp [D, hHne]
        calc ∑ s : BitString n,
              (PMF.uniformOfFintype (BitString n) s).toReal *
                expectedError (L.toRPACLearner n) (D n)
                  (fun x => (family (List.ofFn s) (List.ofFn x)).headD false)
            ≤ ∑ s : BitString n, (PMF.uniformOfFintype (BitString n) s).toReal * (1 / 100 : ℝ) := by
              refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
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
                    have hzero : D n (xs i) = 0 := by
                      rw [hDn, PMF.uniformOfFinset_apply]; simp [hnot]
                    exact hxs (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
                  simp [hxi]
                rw [expectedError_eq_sum, expectedError_eq_sum, hls]
                refine Finset.sum_congr rfl fun h _ => ?_
                congr 1; rw [trueError_eq_sum, trueError_eq_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ H n
                · simp [hx]
                · rw [hDn, PMF.uniformOfFinset_apply]; simp [hx]
              rw [hexp_eq]
              exact (fact_littlestone A q.eval (hpoly_pt q) (by norm_num) (hN₀ n hn0) (D n) hmem).1
          _ = 1 / 100 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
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
      lem_PRFF_to_hardness_of_learning family L D (fun n => if n ≥ N then 1 / 100 else 1) hlearn_all
    have hneg := hPRF.secure (prffDistinguisher L) (isOraclePPT_prffDistinguisher L) advice hadvice
    apply not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num)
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
        simp only [map_add, map_mul, map_natCast, map_one, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_X]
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
      dsimp only [q_big] at hbig
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hbig
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) d_m]
    rw [← NNReal.coe_le_coe]
    have h1 : (1 / 4 : ℝ) ≤
        (Game.advantage (prfRealGameWithAdvice family (prffDistinguisher L) advice n).eval
          (prfIdealGameWithAdvice (prffDistinguisher L) advice n).eval : ℝ) := by linarith
    exact le_trans (by norm_num) h1
  · -- Part 3: block-resetting default-zero learner against size-`p_s` circuit adversaries.
    intro p_s p_inv_eps
    let p_big : Polynomial ℕ :=
      Polynomial.C 5 * p_s + Polynomial.C 4 * Polynomial.X +
        Polynomial.C 2 * (p_inv_eps + Polynomial.C 1) + Polynomial.C 10
    let capPoly : Polynomial ℕ := p_big ^ c_ev
    let blockPoly : Polynomial ℕ := p_big ^ (c_ev + 1)
    let A_s := resettingDefaultZeroPolyTime blockPoly.eval capPoly.eval
      (hpoly_pt blockPoly) (hpoly_pt capPoly)
    obtain ⟨N, hN⟩ := hEvade p_big
    refine ⟨A_s, blockPoly, N, fun n hn adv hadv_sz hvalid => ?_⟩
    rw [mistakeRate_le_iff (fun T => adv.length_transcript _ T)]
    intro T hT hTpos
    have hA_eq := resettingDefaultZeroPolyTime_toOnlineLearner blockPoly.eval capPoly.eval
      (hpoly_pt blockPoly) (hpoly_pt capPoly) n
    rw [hA_eq] at hvalid ⊢
    let sb := p_big.eval n
    let L := sb ^ (c_ev + 1)
    let cap := sb ^ c_ev
    have hsb_pos : 1 ≤ sb := by dsimp only [sb, p_big]; simp
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hblock_eq : blockPoly.eval n = L := by simp [blockPoly, L, sb]
    have hcap_eq : capPoly.eval n = cap := by simp [capPoly, cap, sb]
    rw [hblock_eq, hcap_eq] at hvalid ⊢
    -- Bound mistakes in EVERY block `[b * L, b * L + r]` (`r ≤ L`) by `cap`.
    have hblock_mist : ∀ (b r : ℕ), r ≤ L →
        mistakes (resettingDefaultZeroLearner n L cap)
          (adv.transcript (resettingDefaultZeroLearner n L cap) (b * L + r)) ≤
        mistakes (resettingDefaultZeroLearner n L cap)
          (adv.transcript (resettingDefaultZeroLearner n L cap) (b * L)) + cap := by
      intro b r hr
      let st₀ := (adv.run (resettingDefaultZeroLearner n L cap) (b * L)).1
      let x₀ := (adv.run (resettingDefaultZeroLearner n L cap) (b * L)).2.1
      let hist₀ := (adv.run (resettingDefaultZeroLearner n L cap) (b * L)).2.2
      have hhist₀_eq : adv.transcript (resettingDefaultZeroLearner n L cap) (b * L) = hist₀ :=
        CircuitAdversary.transcript_eq adv _ _
      have hlen₀ : hist₀.length = b * L := by
        rw [← hhist₀_eq]; exact adv.length_transcript _ (b * L)
      obtain ⟨adv', hadv'_sz, hadv'_eq⟩ := exists_blockStartAdversary adv st₀ x₀
      have hadv'_le : adv'.size ≤ sb := by
        refine hadv'_sz.trans ?_
        dsimp only [sb, p_big]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have heq_r : adv.transcript (resettingDefaultZeroLearner n L cap) (b * L + r) =
          hist₀ ++ adv'.transcript (defaultZeroLearner n cap) r := by
        rw [CircuitAdversary.transcript_eq]
        exact hadv'_eq L cap hL_pos b hist₀ hlen₀ rfl r hr
      -- Decompose `mistakes (hist₀ ++ tail) = mistakes hist₀ + mistakes (defaultZeroLearner n cap)
      -- tail`!
      have hsplit_mist : ∀ (m : ℕ), m ≤ L →
          mistakes (resettingDefaultZeroLearner n L cap)
            (hist₀ ++ adv'.transcript (defaultZeroLearner n cap) m) =
          mistakes (resettingDefaultZeroLearner n L cap) hist₀ +
            mistakes (defaultZeroLearner n cap) (adv'.transcript (defaultZeroLearner n cap) m) := by
        intro m
        induction m with
        | zero => intro _; simp [CircuitAdversary.transcript_zero, mistakes]
        | succ m ihm =>
          intro hm
          have hstep_tr : adv'.transcript (defaultZeroLearner n cap) (m + 1) =
              adv'.transcript (defaultZeroLearner n cap) m ++
                [((adv'.run (defaultZeroLearner n cap) m).2.1,
                  (adv'.step (adv'.run (defaultZeroLearner n cap) m).1
                    (defaultZeroLearner n cap (adv'.transcript (defaultZeroLearner n cap) m)
                      (adv'.run (defaultZeroLearner n cap) m).2.1)).2.1)] :=
            CircuitAdversary.transcript_succ adv' (defaultZeroLearner n cap) m
          rw [hstep_tr, ← List.append_assoc, mistakes_append_singleton, mistakes_append_singleton,
            ihm (by omega)]
          have hlen_m : (adv'.transcript (defaultZeroLearner n cap) m).length = m :=
            adv'.length_transcript _ m
          have hdrop_m : (hist₀ ++ adv'.transcript (defaultZeroLearner n cap) m).drop
              (((hist₀ ++ adv'.transcript (defaultZeroLearner n cap) m).length / L) * L) =
              adv'.transcript (defaultZeroLearner n cap) m := by
            rw [List.length_append, hlen₀, hlen_m, Nat.add_comm (b * L) m,
              Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt (by omega), zero_add,
              ← hlen₀, List.drop_left]
          have hpred_m : resettingDefaultZeroLearner n L cap
              (hist₀ ++ adv'.transcript (defaultZeroLearner n cap) m)
              (adv'.run (defaultZeroLearner n cap) m).2.1 =
              defaultZeroLearner n cap (adv'.transcript (defaultZeroLearner n cap) m)
                (adv'.run (defaultZeroLearner n cap) m).2.1 := by
            rw [resettingDefaultZeroLearner, ite_eq_right (by omega), hdrop_m]
          dsimp only
          rw [hpred_m]
          omega
      rw [heq_r, hhist₀_eq, hsplit_mist r hr]
      -- Now bound `mistakes (defaultZeroLearner n cap) (adv'.transcript ... r) ≤ cap` via `hEvade`!
      have hev_L := hN n hn sb (by dsimp only [sb, p_big]; simp; omega) le_rfl adv' hadv'_le
      -- Wait: `adv'.transcript ... r` is a prefix of `adv'.transcript ... L`, so its positive
      -- examples lie in `distinctInSet (H n) (adv'.transcript ... L)` of size `≤ cap`!
      obtain ⟨c_real, hc_mem, hc_real⟩ := hvalid (b * L + r)
      obtain ⟨g_real, _, rfl⟩ := mem_restrictClass.mp hc_mem
      rw [heq_r] at hc_real
      have hc_tail : ∀ p ∈ adv'.transcript (defaultZeroLearner n cap) r,
          restrictFn (H n) g_real p.1 = p.2 := fun p hp => hc_real p (List.mem_append_right _ hp)
      have hsub_pos : (Finset.univ.filter fun x : BitString n =>
          (x, true) ∈ adv'.transcript (defaultZeroLearner n cap) r) ⊆
          distinctInSet (H n) (adv'.transcript (defaultZeroLearner n cap) L) := by
        intro x hx
        have hmem_r : (x, true) ∈ adv'.transcript (defaultZeroLearner n cap) r :=
          (Finset.mem_filter.mp hx).2
        have hxH : x ∈ H n := by
          have := hc_tail (x, true) hmem_r
          by_contra hnot; simp [hnot] at this
        have hpref : ∀ t₁ t₂, t₁ ≤ t₂ →
            ∀ p ∈ adv'.transcript (defaultZeroLearner n cap) t₁,
              p ∈ adv'.transcript (defaultZeroLearner n cap) t₂ := by
          intro t₁ t₂ hle p hp
          induction t₂, hle using Nat.le_induction with
          | base => exact hp
          | succ t₂ _ iht =>
            rw [CircuitAdversary.transcript_succ]
            exact List.mem_append_left _ iht
        have hmem_L := hpref r L hr (x, true) hmem_r
        rw [distinctInSet_eq_inter]
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨(x, true), hmem_L, rfl⟩), hxH⟩
      have hcap_r : (Finset.univ.filter fun x : BitString n =>
          (x, true) ∈ adv'.transcript (defaultZeroLearner n cap) r).card ≤ cap :=
        (Finset.card_le_card hsub_pos).trans hev_L
      have hmist_r := (mistakes_defaultZeroLearner_of_consistent hc_tail hcap_r).trans hcap_r
      omega
    -- Induct on `q = T / L` to get `mistakes (T) ≤ (T / L + 1) * cap`.
    have hfull_blocks : ∀ q : ℕ,
        mistakes (resettingDefaultZeroLearner n L cap)
          (adv.transcript (resettingDefaultZeroLearner n L cap) (q * L)) ≤ q * cap := by
      intro q
      induction q with
      | zero => simp [CircuitAdversary.transcript_zero, mistakes]
      | succ q ih =>
        rw [Nat.succ_mul]
        have := hblock_mist q L le_rfl
        linarith
    have hdiv_mod : T = (T / L) * L + (T % L) := by
      have := Nat.div_add_mod T L; linarith
    have hmist_T : mistakes (resettingDefaultZeroLearner n L cap)
        (adv.transcript (resettingDefaultZeroLearner n L cap) T) ≤ (T / L + 1) * cap := by
      conv_lhs => rw [hdiv_mod]
      have h1 := hblock_mist (T / L) (T % L) (Nat.mod_lt T hL_pos).le
      have h2 := hfull_blocks (T / L)
      linarith
    rw [hblock_eq] at hT
    have hq_ge1 : 1 ≤ T / L := (Nat.le_div_iff_mul_le hL_pos).mpr (by simpa using hT)
    have hT_ge : (T / L) * L ≤ T := Nat.div_mul_le_self T L
    rw [div_le_div_iff₀ (by exact_mod_cast hTpos) (by positivity)]
    have h1 : (mistakes (resettingDefaultZeroLearner n L cap)
        (adv.transcript (resettingDefaultZeroLearner n L cap) T) : ℝ) ≤
        (((T / L : ℕ) : ℝ) + 1) * (cap : ℝ) := by exact_mod_cast hmist_T
    have h2 : (((T / L : ℕ) : ℝ) + 1) ≤ 2 * ((T / L : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((T / L : ℕ) : ℝ) := by exact_mod_cast hq_ge1
      linarith
    have h3 : 2 * (((p_inv_eps.eval n : ℕ) : ℝ) + 1) ≤ (sb : ℝ) := by
      have : 2 * (p_inv_eps.eval n + 1) ≤ sb := by dsimp only [sb, p_big]; simp; omega
      exact_mod_cast this
    have hL_eq : (L : ℝ) = (sb : ℝ) * (cap : ℝ) := by
      dsimp only [L, cap]; rw [pow_succ']; push_cast; rfl
    have hT_ge_r : ((T / L : ℕ) : ℝ) * (L : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge
    nlinarith [Nat.cast_nonneg (α := ℝ) cap, Nat.cast_nonneg (α := ℝ) (T / L),
      show (0 : ℝ) < ((p_inv_eps.eval n : ℕ) : ℝ) + 1 by positivity]

end Papers.arxiv_2512_01276
