module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import CslibFrontier.MachineLearning.PACLearning.FiniteClass
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import Papers.arxiv_2507_13222.Complexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Computational PAC Learning, Sparsity, VC Bounds, and Oracle Enumerability

This module formalizes the learning-theoretic preliminaries from `preliminaries.tex` of
`arXiv:2507.13222` on top of `Cslib.MachineLearning.PACLearning`,
`Cslib.MachineLearning.UniformLearning`, and `Turing.MultiTapeTM`:

* Concept families over `{0, 1}^{dim(n)}` (`ConceptFamily`) and `k`-sparsity (`IsSparse`,
  `IsClassSparse`).
* Preliminary facts `fact_vc_upper` (`fact:vc-upper`: `2 ^ vcDim C ≤ |C|`, hence
  `vcDim C ≤ log₂ |C|`) and `fact_consistent` (`fact:consistent`: consistent / ERM learners over
  finite classes).
* Computational PAC learners (`CompPACLearner`), their runtime specification (`RunsInTime`),
  error semantics (`conceptError`, `failProb`, `LearnsOverDistAt`, `LearnsPAC`, `LearnsUniform`),
  and exact bridges to upstream `PACLearning.error` and `UniformLearning.uniformError`.
* Circuit-based oracle enumerability (`IsOracleEnumerableInSize`, `IsOracleEnumerable`,
  `IsNPEnumerable`, `IsNTIMEEnumerable`) and the total polynomial-time decoder
  `circuitCodeDecoder` for `Cslib.Circuits.Boolean.encCode`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.Complexity Cslib.Circuits Cslib.MachineLearning
open Cslib.MachineLearning.PACLearning Cslib.Probability
open Turing.MultiTapeTM MeasureTheory Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Concept families, sparsity, and preliminary VC / ERM facts -/

/-- A family of Boolean concept classes indexed by security/size parameter `n`, where the `n`-th
class consists of concepts `(Fin (dim n) → Bool) → Bool`. -/
abbrev ConceptFamily (dim : ℕ → ℕ) : Type :=
  ∀ n : ℕ, ConceptClass (Fin (dim n) → Bool) Bool

/-- A Boolean function on `{0, 1}^d` is `k`-sparse if it has at most `k` inputs mapping to `true`
(`preliminaries.tex:3`). -/
@[expose] def IsSparse {d : ℕ} (k : ℕ) (f : (Fin d → Bool) → Bool) : Prop :=
  (Finset.univ.filter fun x : Fin d → Bool => f x = true).card ≤ k

theorem isSparse_iff {d : ℕ} {k : ℕ} {f : (Fin d → Bool) → Bool} :
    IsSparse k f ↔ (Finset.univ.filter fun x : Fin d → Bool => f x = true).card ≤ k :=
  Iff.rfl

/-- A concept family `C` is `k`-sparse if every concept in `C n` is `k n`-sparse. -/
@[expose] def IsClassSparse {dim : ℕ → ℕ} (C : ConceptFamily dim) (k : ℕ → ℕ) : Prop :=
  ∀ n, ∀ f ∈ C n, IsSparse (k n) f

/-- Every finite nonempty concept class has finite VC dimension and satisfies `2 ^ vcDim C ≤ |C|`
(`fact:vc-upper`, integer form). -/
theorem two_pow_vcDim_le_card {α : Type*} {C : ConceptClass α Bool} (hfin : C.Finite)
    (hneC : C.Nonempty) :
    HasFiniteVCDim C ∧ 2 ^ vcDim C ≤ hfin.toFinset.card := by
  classical
  have hshat : ∀ W : Finset α, SetShatters C ↑W → 2 ^ W.card ≤ hfin.toFinset.card := by
    intro W hW
    let pick : Finset W → α → Bool := fun S =>
      (hW (Subtype.val '' (S : Set W)) (fun _ ⟨a, _, ha⟩ => ha ▸ a.2)).choose
    have hmem : ∀ S : Finset W, pick S ∈ hfin.toFinset := fun S =>
      hfin.mem_toFinset.mpr
        (hW (Subtype.val '' (S : Set W)) (fun _ ⟨a, _, ha⟩ => ha ▸ a.2)).choose_spec.1
    have hinj : Function.Injective pick := by
      intro S₁ S₂ heq
      have h1 := (hW (Subtype.val '' (S₁ : Set W))
        (fun _ ⟨a, _, ha⟩ => ha ▸ a.2)).choose_spec.2
      have h2 := (hW (Subtype.val '' (S₂ : Set W))
        (fun _ ⟨a, _, ha⟩ => ha ▸ a.2)).choose_spec.2
      change pick S₁ ⁻¹' {true} ∩ (↑W : Set α) = Subtype.val '' (S₁ : Set W) at h1
      change pick S₂ ⁻¹' {true} ∩ (↑W : Set α) = Subtype.val '' (S₂ : Set W) at h2
      rw [heq] at h1
      have hset : Subtype.val '' (S₁ : Set W) = Subtype.val '' (S₂ : Set W) := h1.symm.trans h2
      ext a
      have ha := congrArg (a.val ∈ ·) hset
      simp only [Set.mem_image, Finset.mem_coe, Subtype.coe_inj, exists_eq_right, eq_iff_iff] at ha
      exact ha
    have hle : Fintype.card (Finset W) ≤ hfin.toFinset.card := by
      have hcard := Finset.card_le_card (s := Finset.univ.image pick) (t := hfin.toFinset)
        (fun c hc => by
          obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hc
          exact hmem S)
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hcard
    simpa only [Fintype.card_finset, Fintype.card_coe] using hle
  have hfinVC : HasFiniteVCDim C := by
    rw [hasFiniteVCDim_iff]
    refine ⟨hfin.toFinset.card, fun W hW => ?_⟩
    have h1 := hshat W hW
    have h2 : W.card < 2 ^ W.card := Nat.lt_two_pow_self
    omega
  refine ⟨hfinVC, ?_⟩
  rcases Set.eq_empty_or_nonempty
      {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters C ↑W} with hemp | hne
  · exfalso
    obtain ⟨c, hc⟩ := hneC
    exact Set.eq_empty_iff_forall_notMem.mp hemp 0 ⟨∅, rfl, fun W' hW' => by
      rw [Finset.coe_empty, Set.subset_empty_iff] at hW'
      subst hW'
      exact ⟨c, hc, by simp⟩⟩
  · have hmem : vcDim C ∈ {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters C ↑W} :=
      Nat.sSup_mem hne hfinVC
    obtain ⟨W, hWc, hW⟩ := hmem
    rw [← hWc]
    exact hshat W hW

/-- **Fact `fact:vc-upper`** (`preliminaries.tex:20-23`): for every finite nonempty concept class
`C`, `vcDim C ≤ log₂ |C|`. -/
theorem fact_vc_upper {α : Type*} {C : ConceptClass α Bool} (hfin : C.Finite)
    (hne : C.Nonempty) :
    (vcDim C : ℝ) ≤ Real.logb 2 (hfin.toFinset.card : ℝ) := by
  have hpow : (2 : ℝ) ^ vcDim C ≤ (hfin.toFinset.card : ℝ) := by
    exact_mod_cast (two_pow_vcDim_le_card hfin hne).2
  have hpos : (0 : ℝ) < (hfin.toFinset.card : ℝ) := by
    obtain ⟨c, hc⟩ := hne
    exact_mod_cast Finset.card_pos.mpr ⟨c, hfin.mem_toFinset.mpr hc⟩
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos, Real.rpow_natCast]
  exact hpow

/-- **Fact `fact:consistent`** (`preliminaries.tex:28-31`): any consistent learner (in particular
any empirical risk minimizer on realizable samples) over a finite concept class `H` achieves error
at most `ε` with failure probability at most `δ` from `m ≥ (log |H| + log (1 / δ)) / ε` samples. -/
theorem fact_consistent {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {H : Finset (α → Bool)} {m : ℕ} {A : Learner α Bool m}
    (hA : IsConsistent A (H : Set (α → Bool))) {D : Measure (α × Bool)}
    [IsProbabilityMeasure D] (hD : IsRealizableBy D (H : Set (α → Bool)))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hm : Real.log H.card + Real.log δ⁻¹ ≤ ε * m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < PACLearning.error D (A S)} ≤
      ENNReal.ofReal δ :=
  hA.measure_pi_lt_error_le_of_log_card_add_log_inv_le
    (fun _ _ => (Set.to_countable _).measurableSet) hD hε hδ hm

/-! ### 2. Computational PAC learners and semantics -/

/-- Encoding of a single labeled Boolean example `(x, y)`. -/
abbrev encExample : (List Bool × Bool) ↪ List Bool :=
  encPair encBits encBool

theorem encExample_eq_frame_append (p : List Bool × Bool) :
    encExample p = frame p.1 ++ [p.2] := by
  simp only [encExample, encPair_apply, encBits_apply, encBool_apply]

theorem length_encExample (p : List Bool × Bool) :
    (encExample p).length = 2 * p.1.length + 2 := by
  rw [encExample_eq_frame_append, List.length_append, length_frame, List.length_singleton]

/-- Encoding of a labeled sample list. -/
abbrev encSample : List (List Bool × Bool) ↪ List Bool :=
  encList encExample

theorem encSample_nil : encSample [] = [] := by
  simp only [encSample, encList_nil]

theorem encSample_cons (e : List Bool × Bool) (S : List (List Bool × Bool)) :
    encSample (e :: S) = frame (encExample e) ++ encSample S := by
  simp only [encSample, encList_cons]

theorem frames_encSample (S : List (List Bool × Bool)) :
    frames (encSample S) = S.map encExample := by
  simp only [encSample, frames_encList]

theorem encSample_eq_encList (S : List (List Bool × Bool)) :
    encSample S = encList encExample S := rfl

/-- Encoding of learner input `((n, S), r)` with unary security parameter `n`, labeled sample `S`,
and random coin tape `r`. -/
abbrev encLearnIn : ((ℕ × List (List Bool × Bool)) × List Bool) ↪ List Bool :=
  encPair (encPair encUnary encSample) encBits

theorem length_encLearnIn (p : (ℕ × List (List Bool × Bool)) × List Bool) :
    (encLearnIn p).length =
      2 * (2 * p.1.1 + 1 + (encSample p.1.2).length) + 1 + p.2.length := by
  simp only [encLearnIn, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]

/-- Encoding of hypothesis-evaluator input `((n, h), x)` with unary `n`, hypothesis description `h`,
and query point `x`. -/
abbrev encEvalIn : ((ℕ × List Bool) × List Bool) ↪ List Bool :=
  encPair (encPair encUnary encBits) encBits

theorem length_encEvalIn (p : (ℕ × List Bool) × List Bool) :
    (encEvalIn p).length = 2 * (2 * p.1.1 + 1 + p.1.2.length) + 1 + p.2.length := by
  simp only [encEvalIn, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]

theorem encEvalIn_eq_pair (p : (ℕ × List Bool) × List Bool) :
    encEvalIn p = encPair (encPair encUnary encBits) encBits p := rfl

/-- A computational PAC learner for a concept family over `{0, 1}^{dim(n)}`: it specifies sample
complexity `samples n`, random coin length `coins n`, a learning algorithm `learn` outputting a
hypothesis bitstring `h`, and a hypothesis evaluator `evalHyp`. -/
structure CompPACLearner (dim : ℕ → ℕ) where
  /-- Number of labeled training examples requested at input parameter `n`. -/
  samples : ℕ → ℕ
  /-- Number of uniform internal random coin bits used at input parameter `n`. -/
  coins : ℕ → ℕ
  /-- Training algorithm mapping `(n, sample, coins)` to an encoded hypothesis bitstring. -/
  learn : (ℕ × List (List Bool × Bool)) × List Bool → List Bool
  /-- Hypothesis evaluator mapping `((n, hypothesis), queryPoint)` to a Boolean prediction. -/
  evalHyp : (ℕ × List Bool) × List Bool → Bool

/-- Runtime specification for a computational PAC learner running in time `O(T(n))`:
* `coins`, `learn`, and `evalHyp` are natively computable by multi-tape Turing machines
  (`ComputableInO`).
* `samples n`, `coins n`, the runtime/space of `coins` and `learn` on valid samples/coins, and the
  output hypothesis length are all `O(T(n))`.
* Evaluating the hypothesis `h = L.learn ((n, S), r)` output on any valid `(n, S, r)` at any query
  point `x` of length `dim n` takes time and space `O((T(n) + 1) * (log₂(T(n) + 1) + 1))`, matching
  universal simulation of time-`T(n)` machines (`NP-hardness.tex:30`). -/
@[expose] def CompPACLearner.RunsInTime {dim : ℕ → ℕ} (L : CompPACLearner dim) (T : ℕ → ℕ) : Prop :=
  ∃ (c : ℕ) (Tc Sc : ℕ → ℕ)
    (Tl Sl : ((ℕ × List (List Bool × Bool)) × List Bool) → ℕ)
    (Te Se : ((ℕ × List Bool) × List Bool) → ℕ),
    ComputableInO L.coins encUnary encUnary Tc Sc ∧
    ComputableInO L.learn encLearnIn encBits Tl Sl ∧
    ComputableInO L.evalHyp encEvalIn encBool Te Se ∧
    (∀ n, L.samples n ≤ c * T n + c) ∧
    (∀ n, L.coins n ≤ c * T n + c) ∧
    (∀ n, Tc n ≤ c * T n + c ∧ Sc n ≤ c * T n + c) ∧
    (∀ n (S : List (List Bool × Bool)) (r : List Bool),
      S.length = L.samples n → (∀ e ∈ S, e.1.length = dim n) → r.length = L.coins n →
      Tl ((n, S), r) ≤ c * T n + c ∧ Sl ((n, S), r) ≤ c * T n + c ∧
        (L.learn ((n, S), r)).length ≤ c * T n + c) ∧
    (∀ n (S : List (List Bool × Bool)) (r x : List Bool),
      S.length = L.samples n → (∀ e ∈ S, e.1.length = dim n) → r.length = L.coins n →
      x.length = dim n →
      let h := L.learn ((n, S), r)
      Te ((n, h), x) ≤ c * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + c ∧
        Se ((n, h), x) ≤ c * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + c)

/-- A learner runs in polynomial time if it runs in time `O(q(n))` for some polynomial `q`. -/
@[expose] def CompPACLearner.RunsInPolyTime {dim : ℕ → ℕ} (L : CompPACLearner dim) : Prop :=
  ∃ q : Polynomial ℕ, L.RunsInTime (fun n => q.eval n)

/-- Monotonicity of `CompPACLearner.RunsInTime` under linear domination `T₁ n ≤ k * T₂ n + k`. -/
theorem CompPACLearner.RunsInTime.mono {dim : ℕ → ℕ} {L : CompPACLearner dim} {T₁ T₂ : ℕ → ℕ}
    (hL : L.RunsInTime T₁) (k : ℕ) (hdom : ∀ n, T₁ n ≤ k * T₂ n + k) :
    L.RunsInTime T₂ := by
  obtain ⟨c, Tc, Sc, Tl, Sl, Te, Se, hc, hl, he, hsamp, hcoin, hTc, hTl, hTe⟩ := hL
  set M := (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) * 4 + 4
  have hlog_dom : ∀ n,
      c * ((T₁ n + 1) * (Nat.log 2 (T₁ n + 1) + 1)) + c ≤
        M * ((T₂ n + 1) * (Nat.log 2 (T₂ n + 1) + 1)) + M := by
    intro n
    have h1 : T₁ n + 1 ≤ (k + 1) * (T₂ n + 1) := by have := hdom n; nlinarith
    have hlog : Nat.log 2 (T₁ n + 1) ≤ Nat.log 2 (k + 1) + Nat.log 2 (T₂ n + 1) + 1 := by
      have hle := Nat.log_mono_right (b := 2) h1
      have hmul : (k + 1) * (T₂ n + 1) <
          2 ^ (Nat.log 2 (k + 1) + 1) * 2 ^ (Nat.log 2 (T₂ n + 1) + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
          (Nat.lt_pow_succ_log_self (by decide) _)
      rw [← pow_add] at hmul
      have hlt : Nat.log 2 ((k + 1) * (T₂ n + 1)) <
          (Nat.log 2 (k + 1) + 1) + (Nat.log 2 (T₂ n + 1) + 1) :=
        Nat.log_lt_of_lt_pow (by positivity) hmul
      omega
    have hlog2 : Nat.log 2 (k + 1) ≤ Nat.log 2 (k + 2) := Nat.log_mono_right (by omega)
    have hprod : (T₁ n + 1) * (Nat.log 2 (T₁ n + 1) + 1) ≤
        (k + 1) * (Nat.log 2 (k + 2) + 2) * ((T₂ n + 1) * (Nat.log 2 (T₂ n + 1) + 1)) := by
      calc (T₁ n + 1) * (Nat.log 2 (T₁ n + 1) + 1)
          ≤ ((k + 1) * (T₂ n + 1)) * ((Nat.log 2 (k + 2) + 2) * (Nat.log 2 (T₂ n + 1) + 1)) :=
            Nat.mul_le_mul h1 (by nlinarith)
        _ = (k + 1) * (Nat.log 2 (k + 2) + 2) * ((T₂ n + 1) * (Nat.log 2 (T₂ n + 1) + 1)) := by
            ring
    have hM1 : c * ((k + 1) * (Nat.log 2 (k + 2) + 2)) ≤ M := by
      have h1 : c * ((k + 1) * (Nat.log 2 (k + 2) + 2)) ≤
          (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_succ c)
      have h2 : (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) ≤
          (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) * 4 :=
        Nat.le_mul_of_pos_right _ (by decide)
      dsimp only [M]; omega
    have hM2 : c ≤ M := by
      have h1 : c + 1 ≤ (c + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h2 : (c + 1) * (k + 1) ≤ (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3 : (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) ≤
          (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) * 4 :=
        Nat.le_mul_of_pos_right _ (by decide)
      dsimp only [M]; omega
    calc c * ((T₁ n + 1) * (Nat.log 2 (T₁ n + 1) + 1)) + c
        ≤ c * ((k + 1) * (Nat.log 2 (k + 2) + 2) *
            ((T₂ n + 1) * (Nat.log 2 (T₂ n + 1) + 1))) + c := by gcongr
      _ = c * ((k + 1) * (Nat.log 2 (k + 2) + 2)) *
            ((T₂ n + 1) * (Nat.log 2 (T₂ n + 1) + 1)) + c := by ring
      _ ≤ M * ((T₂ n + 1) * (Nat.log 2 (T₂ n + 1) + 1)) + M := by gcongr
  have hlin : ∀ n, c * T₁ n + c ≤ M * T₂ n + M := by
    intro n
    have := hdom n
    have hbase : (c + 1) * (k + 1) ≤ (c + 1) * (k + 1) * (Nat.log 2 (k + 2) + 2) * 4 := by
      have h1 := Nat.le_mul_of_pos_right ((c + 1) * (k + 1)) (Nat.succ_pos (Nat.log 2 (k + 2) + 1))
      exact h1.trans (Nat.le_mul_of_pos_right _ (by decide))
    have hck : c * k ≤ M := by dsimp only [M]; nlinarith
    have hcc : c * k + c ≤ M := by dsimp only [M]; nlinarith
    nlinarith
  refine ⟨M, Tc, Sc, Tl, Sl, Te, Se, hc, hl, he,
    fun n => (hsamp n).trans (hlin n),
    fun n => (hcoin n).trans (hlin n),
    fun n => ⟨(hTc n).1.trans (hlin n), (hTc n).2.trans (hlin n)⟩,
    fun n S r hS hdim hr =>
      let ⟨h1, h2, h3⟩ := hTl n S r hS hdim hr
      ⟨h1.trans (hlin n), h2.trans (hlin n), h3.trans (hlin n)⟩,
    fun n S r x hS hdim hr hx =>
      let ⟨h1, h2⟩ := hTe n S r x hS hdim hr hx
      ⟨h1.trans (hlog_dom n), h2.trans (hlog_dom n)⟩⟩

/-- Convert a finite sample of unlabeled points `xs` and target `f` into the bitstring sample list
passed to `L.learn`. -/
@[expose] def CompPACLearner.sampleList {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool) :
    List (List Bool × Bool) :=
  List.ofFn fun i => (List.ofFn (xs i), f (xs i))

theorem CompPACLearner.sampleList_eq_ofFn {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool) :
    L.sampleList n f xs = List.ofFn fun i => (List.ofFn (xs i), f (xs i)) := rfl

theorem CompPACLearner.mem_sampleList_iff {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool)
    (e : List Bool × Bool) :
    e ∈ L.sampleList n f xs ↔ ∃ i, (List.ofFn (xs i), f (xs i)) = e := by
  simp only [sampleList, List.mem_ofFn]

theorem CompPACLearner.length_sampleList {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool) :
    (L.sampleList n f xs).length = L.samples n := by
  simp [sampleList]

theorem CompPACLearner.sampleList_mem_length {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool)
    {e : List Bool × Bool} (he : e ∈ L.sampleList n f xs) :
    e.1.length = dim n := by
  simp only [sampleList, List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  simp

/-- The Boolean hypothesis returned by `L` on sample points `xs` labeled by `f` and coins `r`. -/
@[expose] def CompPACLearner.hyp {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool)
    (r : Fin (L.coins n) → Bool) : (Fin (dim n) → Bool) → Bool :=
  let h := L.learn ((n, L.sampleList n f xs), List.ofFn r)
  fun x => L.evalHyp ((n, h), List.ofFn x)

theorem CompPACLearner.hyp_eq_eval {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (f : (Fin (dim n) → Bool) → Bool) (xs : Fin (L.samples n) → Fin (dim n) → Bool)
    (r : Fin (L.coins n) → Bool) (x : Fin (dim n) → Bool) :
    L.hyp n f xs r x =
      L.evalHyp ((n, L.learn ((n, L.sampleList n f xs), List.ofFn r)), List.ofFn x) := rfl

/-- Disagreement probability `Pr_{x ∼ D}[h(x) ≠ f(x)]` of hypothesis `h` against target `f` under
distribution `D` (`preliminaries.tex:3`). -/
@[expose] noncomputable def conceptError {d : ℕ} (D : PMF (Fin d → Bool))
    (f h : (Fin d → Bool) → Bool) : ℝ≥0∞ :=
  D.toOuterMeasure {x | h x ≠ f x}

theorem conceptError_eq_outerMeasure {d : ℕ} (D : PMF (Fin d → Bool))
    (f h : (Fin d → Bool) → Bool) :
    conceptError D f h = D.toOuterMeasure {x | h x ≠ f x} := rfl

theorem conceptError_self {d : ℕ} (D : PMF (Fin d → Bool)) (f : (Fin d → Bool) → Bool) :
    conceptError D f f = 0 := by
  simp [conceptError]

/-- Bridge between `conceptError` and upstream `PACLearning.error` on the graph pushforward. -/
theorem conceptError_eq_pacError {d : ℕ} (D : PMF (Fin d → Bool))
    (f h : (Fin d → Bool) → Bool) :
    conceptError D f h = PACLearning.error (D.map fun x => (x, f x)).toMeasure h := by
  rw [conceptError]
  change D.toOuterMeasure {x | h x ≠ f x} =
    (D.map fun x => (x, f x)).toMeasure {p | h p.1 ≠ p.2}
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- Under the uniform distribution on `{0, 1}^d`, `conceptError` equals upstream
`UniformLearning.uniformError`. -/
theorem conceptError_uniform_eq {d : ℕ} (f h : (Fin d → Bool) → Bool) :
    conceptError (PMF.uniformOfFintype (Fin d → Bool)) f h =
      ENNReal.ofReal (UniformLearning.uniformError f h) :=
  UniformLearning.toOuterMeasure_uniformOfFintype_ne f h

/-- Explicit finite-sum formula for `conceptError`. -/
theorem conceptError_eq_sum {d : ℕ} (D : PMF (Fin d → Bool))
    (f h : (Fin d → Bool) → Bool) :
    conceptError D f h = ∑ x : Fin d → Bool, if h x ≠ f x then D x else 0 := by
  classical
  rw [conceptError, PMF.toOuterMeasure_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Failure probability of computational PAC learner `L` at parameter `n`, distribution `D`,
target `f`, and error tolerance `ε`: probability over i.i.d. `xs ∼ D^{L.samples n}` and uniform
coins `r ∼ {0, 1}^{L.coins n}` that `conceptError D f (L.hyp n f xs r) > ε`. -/
@[expose] noncomputable def CompPACLearner.failProb {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (D : PMF (Fin (dim n) → Bool)) (f : (Fin (dim n) → Bool) → Bool) (ε : ℝ) : ℝ≥0∞ :=
  ((PMF.pi (fun _ : Fin (L.samples n) => D)).bind fun xs =>
    (PMF.uniformOfFintype (Fin (L.coins n) → Bool)).map fun r => (xs, r)).toOuterMeasure
      {p | ENNReal.ofReal ε < conceptError D f (L.hyp n f p.1 p.2)}

/-- Explicit product-sum formula for `CompPACLearner.failProb`. -/
theorem CompPACLearner.failProb_eq_sum {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (D : PMF (Fin (dim n) → Bool)) (f : (Fin (dim n) → Bool) → Bool) (ε : ℝ) :
    L.failProb n D f ε =
      ∑ r : Fin (L.coins n) → Bool,
        ((2 : ℝ≥0∞) ^ L.coins n)⁻¹ *
          (PMF.pi (fun _ : Fin (L.samples n) => D)).toOuterMeasure
            {xs | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} := by
  classical
  rw [CompPACLearner.failProb, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  set μ := PMF.pi (fun _ : Fin (L.samples n) => D)
  set ν := PMF.uniformOfFintype (Fin (L.coins n) → Bool)
  have hterm : ∀ xs : Fin (L.samples n) → Fin (dim n) → Bool,
      μ xs * (ν.map fun r => (xs, r)).toOuterMeasure
          {p | ENNReal.ofReal ε < conceptError D f (L.hyp n f p.1 p.2)} =
        ∑ r : Fin (L.coins n) → Bool,
          ((2 : ℝ≥0∞) ^ L.coins n)⁻¹ *
            if ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r) then μ xs else 0 := by
    intro xs
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      ν, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, PMF.toOuterMeasure_apply, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Set.indicator_apply]
  rfl

/-- Sample-outer form of `CompPACLearner.failProb`: average over samples `xs` of the coin-failure
probability. -/
theorem CompPACLearner.failProb_eq_sum_samples {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (D : PMF (Fin (dim n) → Bool)) (f : (Fin (dim n) → Bool) → Bool) (ε : ℝ) :
    L.failProb n D f ε =
      ∑ xs : Fin (L.samples n) → Fin (dim n) → Bool,
        (PMF.pi (fun _ : Fin (L.samples n) => D)) xs *
          (PMF.uniformOfFintype (Fin (L.coins n) → Bool)).toOuterMeasure
            {r | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} := by
  classical
  rw [CompPACLearner.failProb, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- Deterministic / uniform-in-coins bound on `failProb`: if for every coin string `r` the sample
failure probability is at most `δ`, then `failProb ≤ δ`. -/
theorem CompPACLearner.failProb_le_of_forall_coins {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (D : PMF (Fin (dim n) → Bool)) (f : (Fin (dim n) → Bool) → Bool) (ε : ℝ) {δ : ℝ≥0∞}
    (h : ∀ r : Fin (L.coins n) → Bool,
      (PMF.pi (fun _ : Fin (L.samples n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} ≤ δ) :
    L.failProb n D f ε ≤ δ := by
  rw [CompPACLearner.failProb_eq_sum]
  calc ∑ r : Fin (L.coins n) → Bool,
        ((2 : ℝ≥0∞) ^ L.coins n)⁻¹ *
          (PMF.pi (fun _ : Fin (L.samples n) => D)).toOuterMeasure
            {xs | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)}
      ≤ ∑ _r : Fin (L.coins n) → Bool, ((2 : ℝ≥0∞) ^ L.coins n)⁻¹ * δ :=
        Finset.sum_le_sum fun r _ => by gcongr; exact h r
    _ = ((2 : ℝ≥0∞) ^ L.coins n) * (((2 : ℝ≥0∞) ^ L.coins n)⁻¹ * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = δ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- Union bound on `failProb` separating a bad sample event `BadS` from a per-sample bad coin event
`BadR xs`. -/
theorem CompPACLearner.failProb_le_of_events {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    (D : PMF (Fin (dim n) → Bool)) (f : (Fin (dim n) → Bool) → Bool) (ε : ℝ)
    (BadS : Set (Fin (L.samples n) → Fin (dim n) → Bool))
    (BadR : (Fin (L.samples n) → Fin (dim n) → Bool) → Set (Fin (L.coins n) → Bool))
    {δ₁ δ₂ : ℝ≥0∞}
    (hS : (PMF.pi (fun _ : Fin (L.samples n) => D)).toOuterMeasure BadS ≤ δ₁)
    (hR : ∀ xs, xs ∉ BadS →
      (PMF.uniformOfFintype (Fin (L.coins n) → Bool)).toOuterMeasure (BadR xs) ≤ δ₂)
    (hgood : ∀ xs r, xs ∉ BadS → r ∉ BadR xs →
      conceptError D f (L.hyp n f xs r) ≤ ENNReal.ofReal ε) :
    L.failProb n D f ε ≤ δ₁ + δ₂ := by
  classical
  set μ := PMF.pi (fun _ : Fin (L.samples n) => D)
  set ν := PMF.uniformOfFintype (Fin (L.coins n) → Bool)
  rw [CompPACLearner.failProb_eq_sum_samples]
  have hpoint : ∀ xs : Fin (L.samples n) → Fin (dim n) → Bool,
      μ xs * ν.toOuterMeasure {r | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} ≤
        (if xs ∈ BadS then μ xs else 0) + μ xs * δ₂ := by
    intro xs
    by_cases hxs : xs ∈ BadS
    · rw [ite_eq_left hxs]
      have hle1 : ν.toOuterMeasure {r | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} ≤
          1 := by
        calc ν.toOuterMeasure _ ≤ ν.toOuterMeasure Set.univ :=
              ν.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      calc μ xs * ν.toOuterMeasure {r | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)}
          ≤ μ xs * 1 := by gcongr
        _ = μ xs := mul_one _
        _ ≤ μ xs + μ xs * δ₂ := le_self_add
    · rw [ite_eq_right hxs, zero_add]
      gcongr
      refine (ν.toOuterMeasure.mono fun r hr => ?_).trans (hR xs hxs)
      by_contra hnot
      exact not_lt_of_ge (hgood xs r hxs hnot) hr
  calc ∑ xs, μ xs * ν.toOuterMeasure {r | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)}
      ≤ ∑ xs, ((if xs ∈ BadS then μ xs else 0) + μ xs * δ₂) :=
        Finset.sum_le_sum fun xs _ => hpoint xs
    _ = (∑ xs, if xs ∈ BadS then μ xs else 0) + (∑ xs, μ xs) * δ₂ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = μ.toOuterMeasure BadS + 1 * δ₂ := by
        congr 1
        · rw [PMF.toOuterMeasure_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun xs _ => ?_
          rw [Set.indicator_apply]
        · rw [← PMF.tsum_coe μ, tsum_fintype]
    _ ≤ δ₁ + δ₂ := by rw [one_mul]; gcongr

/-- **Definition `def:PAC-learning`** (`preliminaries.tex:8-13`), at fixed parameter `n` and
distribution `D`: for every `f ∈ C n`, `L` fails to output an `ε`-accurate hypothesis with
probability at most `δ`. -/
@[expose] def CompPACLearner.LearnsOverDistAt {dim : ℕ → ℕ} (L : CompPACLearner dim)
    (C : ConceptFamily dim) (n : ℕ) (D : PMF (Fin (dim n) → Bool)) (ε δ : ℝ) : Prop :=
  ∀ f ∈ C n, L.failProb n D f ε ≤ ENNReal.ofReal δ

/-- Distribution-free PAC learning of `C` to error `ε` with failure probability at most `δ`
(`def:PAC-learning`; the paper's default confidence `2/3` is `δ = 1/3`). -/
@[expose] def CompPACLearner.LearnsPAC {dim : ℕ → ℕ} (L : CompPACLearner dim)
    (C : ConceptFamily dim) (ε δ : ℝ) : Prop :=
  ∀ n (D : PMF (Fin (dim n) → Bool)), L.LearnsOverDistAt C n D ε δ

/-- Uniform-distribution PAC learning of `C` to error `ε` with failure probability at most `δ`. -/
@[expose] def CompPACLearner.LearnsUniform {dim : ℕ → ℕ} (L : CompPACLearner dim)
    (C : ConceptFamily dim) (ε δ : ℝ) : Prop :=
  ∀ n, L.LearnsOverDistAt C n (PMF.uniformOfFintype (Fin (dim n) → Bool)) ε δ

theorem CompPACLearner.LearnsPAC.toLearnsUniform {dim : ℕ → ℕ} {L : CompPACLearner dim}
    {C : ConceptFamily dim} {ε δ : ℝ} (h : L.LearnsPAC C ε δ) :
    L.LearnsUniform C ε δ :=
  fun n => h n (PMF.uniformOfFintype (Fin (dim n) → Bool))

theorem CompPACLearner.LearnsOverDistAt.mono {dim : ℕ → ℕ} {L : CompPACLearner dim}
    {C : ConceptFamily dim} {n : ℕ} {D : PMF (Fin (dim n) → Bool)} {ε ε' δ δ' : ℝ}
    (h : L.LearnsOverDistAt C n D ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    L.LearnsOverDistAt C n D ε' δ' := by
  intro f hf
  refine (OuterMeasure.mono _ fun p hp => ?_).trans
    ((h f hf).trans (ENNReal.ofReal_le_ofReal hδ))
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hε) hp

/-! ### 3. Circuit-based oracle enumerability and `CircuitCode` decoder -/

/-- The Boolean function on `{0, 1}^d` computed by a De Morgan circuit code `code : CircuitCode`
(evaluating its first output wire, defaulting to `false` if no output wire is listed). -/
@[expose] def circuitConcept (d : ℕ) (code : CircuitCode) : (Fin d → Bool) → Bool :=
  fun x => (evalCircuitOutputs code (List.ofFn x)).headD false

theorem circuitConcept_eq_eval (d : ℕ) (code : CircuitCode) (x : Fin d → Bool) :
    circuitConcept d code x = (evalCircuitOutputs code (List.ofFn x)).headD false := rfl

/-- **Definition `def:enumerable-general`** (`preliminaries.tex:124-131`), parameterized by an
explicit unary size budget `budget : ℕ → ℕ` (so `NTIME(t(n), p(n))`-enumerability allows seed
length and oracle-machine runtime polynomial in `p(n)`, while standard `NP`-enumerability sets
`budget = id`). -/
@[expose] def IsOracleEnumerableInSize {dim : ℕ → ℕ} (budget : ℕ → ℕ)
    (O : Set (List Bool)) (C : ConceptFamily dim) : Prop :=
  ∃ (sPoly : Polynomial ℕ) (enum : (ℕ × ℕ) × List Bool → CircuitCode),
    ComputableInPolyTimeWithOracle O enum
      (encPair (encPair encUnary encUnary) encBits) Boolean.encCode ∧
    (∀ n (s : List Bool), s.length = sPoly.eval (budget n) →
      circuitConcept (dim n) (enum ((n, budget n), s)) ∈ C n) ∧
    (∀ n, ∀ f ∈ C n, ∃ s : List Bool, s.length = sPoly.eval (budget n) ∧
      circuitConcept (dim n) (enum ((n, budget n), s)) = f)

/-- Standard `O`-enumerability (`budget = id`, seed length and runtime `poly(n)`). -/
@[expose] def IsOracleEnumerable {dim : ℕ → ℕ} (O : Set (List Bool))
    (C : ConceptFamily dim) : Prop :=
  IsOracleEnumerableInSize id O C

/-- **Definition `def:enumerable-specific`** (`preliminaries.tex:133-136`): `NP`-enumerability. -/
@[expose] def IsNPEnumerable {dim : ℕ → ℕ} (C : ConceptFamily dim) : Prop :=
  ∃ O ∈ NP encBits, IsOracleEnumerable O C

/-- **Definition `def:enumerable-specific`** (`preliminaries.tex:133-136`):
`NTIME(t(n), p(n))`-enumerability. -/
@[expose] def IsNTIMEEnumerable {dim : ℕ → ℕ} (t p : ℕ → ℕ) (C : ConceptFamily dim) : Prop :=
  ∃ O ∈ NTIMEWithCert encBits t p, IsOracleEnumerableInSize p O C

/-- Every `NTIME(t(n), p(n))`-enumerable concept class with polynomially bounded `t` and
polynomial-time unary `p` is `NP`-enumerable. -/
theorem IsNTIMEEnumerable.toIsNPEnumerable {dim : ℕ → ℕ} {t p : ℕ → ℕ} {C : ConceptFamily dim}
    (h : IsNTIMEEnumerable t p C) (ht : ∃ q : Polynomial ℕ, ∀ n, t n ≤ q.eval n)
    (hp_pt : ComputableInPolyTime p encUnary encUnary)
    (hp_poly : ∃ q : Polynomial ℕ, ∀ n, p n ≤ q.eval n) :
    IsNPEnumerable C := by
  obtain ⟨O, hO, sPoly, enum, hcomp, hsound, hsurj⟩ := h
  obtain ⟨qt, hqt⟩ := ht
  have hO_NP : O ∈ NP encBits := by
    let d := max qt.natDegree (∑ i ∈ Finset.range (qt.natDegree + 1), qt.coeff i)
    refine NTIMEWithCert_poly_subset_NP (d := d) (fun n => ?_) hO
    refine (hqt n).trans ?_
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (qt.natDegree + 1), qt.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (qt.natDegree + 1), qt.coeff i * (n + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (le_max_left ..)
          exact Nat.mul_le_mul_left _
            ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) hle))
      _ = (∑ i ∈ Finset.range (qt.natDegree + 1), qt.coeff i) * (n + 1) ^ d :=
          (Finset.sum_mul ..).symm
      _ ≤ d * (n + 1) ^ d := Nat.mul_le_mul_right _ (le_max_right ..)
      _ ≤ d * (n + 1) ^ d + d := Nat.le_add_right ..
  obtain ⟨qP, hqP⟩ := hp_poly
  let sPoly' : Polynomial ℕ := sPoly.comp qP
  let enum' : (ℕ × ℕ) × List Bool → CircuitCode := fun a =>
    enum ((a.1.1, p a.1.1), a.2.take (sPoly.eval (p a.1.1)))
  have hprep : ComputableInPolyTime
      (fun a : (ℕ × ℕ) × List Bool => ((a.1.1, p a.1.1), a.2.take (sPoly.eval (p a.1.1))))
      (encPair (encPair encUnary encUnary) encBits)
      (encPair (encPair encUnary encUnary) encBits) := by
    have hn : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => a.1.1)
        (encPair (encPair encUnary encUnary) encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
    have hp : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => p a.1.1)
        (encPair (encPair encUnary encUnary) encBits) encUnary := hp_pt.comp hn
    have hslen : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => sPoly.eval (p a.1.1))
        (encPair (encPair encUnary encUnary) encBits) encUnary :=
      (ComputableInPolyTime.unary_eval sPoly).comp hp
    have htake : ComputableInPolyTime
        (fun a : (ℕ × ℕ) × List Bool => a.2.take (sPoly.eval (p a.1.1)))
        (encPair (encPair encUnary encUnary) encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hslen
    exact (hn.prod hp).prod htake
  obtain ⟨prog, hcert, hprog⟩ := hcomp
  have hcomp' : ComputableInPolyTimeWithOracle O enum'
      (encPair (encPair encUnary encUnary) encBits) Boolean.encCode :=
    ⟨fun a => prog ((a.1.1, p a.1.1), a.2.take (sPoly.eval (p a.1.1))),
      hcert.preprocess hprep, fun a => hprog _⟩
  have hle : ∀ n, sPoly.eval (p n) ≤ sPoly'.eval n := fun n => by
    change sPoly.eval (p n) ≤ (sPoly.comp qP).eval n
    rw [Polynomial.eval_comp, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hqP n) i)
  refine ⟨O, hO_NP, sPoly', enum', hcomp', ?_, ?_⟩
  · intro n s hs
    simp only [id_eq] at hs
    have htake_len : (s.take (sPoly.eval (p n))).length = sPoly.eval (p n) := by
      rw [List.length_take, hs, Nat.min_eq_left (hle n)]
    exact hsound n _ htake_len
  · intro n f hf
    obtain ⟨s, hs, hcf⟩ := hsurj n f hf
    refine ⟨s ++ List.replicate (sPoly'.eval n - sPoly.eval (p n)) false, ?_, ?_⟩
    · simp only [id_eq]
      rw [List.length_append, List.length_replicate, hs]
      have := hle n; omega
    · simp only [enum', List.take_append_of_le_length (by omega : sPoly.eval (p n) ≤ s.length),
        hs ▸ List.take_length]
      exact hcf

/-- Total map from `ℕ` to De Morgan operations inverting `Boolean.Op.toNat`. -/
@[expose] def opOfNat : ℕ → Boolean.Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

theorem opOfNat_toNat (op : Boolean.Op) : opOfNat op.toNat = op := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

/-- Total polynomial-time decoder for De Morgan operations (`Boolean.encOp`). -/
def opDecoder : Decoder Boolean.encOp where
  decode w := opOfNat w.length
  decode_enc op := by
    change opOfNat (encUnary op.toNat).length = op
    simp only [encUnary_apply, List.length_replicate, opOfNat_toNat]
  computable := by
    have hpt : ComputableInPolyTime (fun w : List Bool => opOfNat w.length)
        encBits Boolean.encOp := by
      have hlen : ComputableInPolyTime (fun w : List Bool => min w.length 4)
          encBits encUnary :=
        ComputableInPolyTime.unary_min.comp
          ((ComputableInPolyTime.encoding_length encBits).prod (ComputableInPolyTime.const 4))
      refine hlen.of_enc_eq fun w => ?_
      change encUnary (opOfNat w.length).toNat = encUnary (min w.length 4)
      congr 1
      match h : w.length with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | k + 4 => simp [opOfNat, Boolean.Op.toNat]
    exact hpt.exists_degree

/-- Total polynomial-time decoder for raw De Morgan circuit codes (`Boolean.encCode`). -/
def circuitCodeDecoder : Decoder Boolean.encCode :=
  .pair (.list (.pair opDecoder (.list .nat))) (.list .nat)

end Papers.arxiv_2507_13222
