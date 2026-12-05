module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Mingzhe Chen, Shuangyang Li,
   Giuseppe Caire, "On Secrecy Capacity of Binary Beampointing Channels with Block Memory and
   Feedback", arXiv:2508.20980 (v1), https://arxiv.org/abs/2508.20980. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Beampointing Channel with In-Block Memory and Feedback: Core Definitions

Core definitions for the binary beampointing (BBP) wiretap channel with in-block memory (iBM),
per-symbol beam-count cost constraint $b(\underline{x}) \le B$, and unit-delayed noiseless
feedback from both the legitimate receiver and the passive eavesdropper, formalizing Section II
(`sec:system`, `def:Re`, `def:Cs`) and the closed-form expressions in Section III
(`thm:upper`, `thm:lower`) of `arXiv:2508.20980v1`.

## Main declarations

- `BBPInput`, `bbpOutput`, `bbpCost`, `AllowedInput`, `bbpBlockIdx`, `bbpStepIdx`.
- `BBPFeedbackCode`, `BBPSample`, `codeJointPMF`, `codeErrorProb`, `equivocationRate`.
- `IsAchievableSecrecyRate`, `secrecyCapacity` (`def:Re`, `def:Cs`).
- `BBPMainCode`, `mainErrorProb`, `IsAchievableMainRate`, `mainChannelCapacity`.
- `CausalJointInput`, `CausalLegitInput`, `embedLegit`, `DetLegitStrategy`, `detEval`,
  `blockJointPMF`, `bbpBlockDMC`, `blockLegitEntropy`, `equivocationUpperBound`,
  `mainInfoCapacity`.
- `beamRem`, `beamCount`, `outerBoundTerm`, `outerBound`, `claimedEveTerm`, `innerBoundTerm`,
  `innerBound`.
- `exists_bbpSystem_nonvacuous`: standing-hypothesis non-vacuity witness.

## Source correspondence

In `main.tex` (`arXiv:2508.20980v1`):
- `\label{eq:channel-model}`, `\label{eq:input-cost}`: `BBPInput`, `bbpOutput`, `bbpCost`,
  `AllowedInput`.
- `\label{def:Re}`: `IsAchievableSecrecyRate`.
- `\label{def:Cs}`, `\label{eq:Cs}`: `secrecyCapacity`.
- `\label{lemma:Ce}`, `\label{eq:Ce}`: `CausalJointInput`, `blockLegitEntropy`,
  `equivocationUpperBound`.
- `\label{lemma:BBP-peak-capacity}`, `\label{eq:BBP-capacity}`: `BBPMainCode`,
  `IsAchievableMainRate`, `mainChannelCapacity`, `CausalLegitInput`, `mainInfoCapacity`.
- `\label{thm:upper}`, `\label{eq:b0s-peak}`: `beamRem`, `beamCount`, `outerBoundTerm`,
  `outerBound`.
- `\label{thm:lower}`, `\label{eq:peak-each-rate}`: `innerBoundTerm`, `innerBound`.

## Formalization Notes

- `main.tex:179` leaves the cost function $b : \mathcal{X} \to \mathbb{R}_+$ unspecified in prose;
  per `\cite{BBP:TIT2023}` and `thm:upper`/`alg:JSAC-peak`, `bbpCost` is the Hamming weight
  $\sum_{m} x_m$.
- `main.tex:164` writes per-block feedback conditioning whereas `main.tex:175` defines global
  causal feedback across all prior channel uses; `BBPFeedbackCode` formalizes `main.tex:175`.
- `main.tex:397` omits the lower bound $j \ge 2$ on the $c_{j-1}$ term of `thm:lower`;
  `innerBoundTerm` takes that term to be $0$ at the first step (`j = 0`), matching `main.tex:480`
  and `fig:example`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2508_20980

public section

/-! ### Channel Model, Cost Constraint, and Block Indexing -/

/-- Binary beampointing input alphabet $\mathcal{X} = \{0, 1\}^K$. -/
abbrev BBPInput (K : ℕ) : Type := Fin K → Bool

/-- One-hot representation of beam direction `s : Fin K` in `{0, 1}^K`. -/
@[expose] def oneHotBeam {K : ℕ} (s : Fin K) : BBPInput K :=
  fun m ↦ decide (m = s)

/-- Unfolding of `oneHotBeam`. -/
lemma oneHotBeam_def {K : ℕ} (s : Fin K) :
    oneHotBeam s = fun m ↦ decide (m = s) := rfl

/-- Evaluation of `oneHotBeam s` at index `m`. -/
@[simp, grind =]
theorem oneHotBeam_apply {K : ℕ} (s m : Fin K) :
    oneHotBeam s m = decide (m = s) := rfl

/-- Binary beampointing channel output $Y = \underline{S}^T \underline{X} \in \{0, 1\}$. -/
@[expose] def bbpOutput {K : ℕ} (s : Fin K) (x : BBPInput K) : Bool := x s

/-- Unfolding of `bbpOutput`. -/
lemma bbpOutput_def {K : ℕ} (s : Fin K) (x : BBPInput K) : bbpOutput s x = x s := rfl

/-- `bbpOutput s x` agrees with the inner product `(oneHotBeam s)^T x`. -/
theorem bbpOutput_eq_sum_oneHot {K : ℕ} (s : Fin K) (x : BBPInput K) :
    (if bbpOutput s x then (1 : ℕ) else 0) =
      ∑ m : Fin K, (if oneHotBeam s m then 1 else 0) * (if x m then 1 else 0) := by
  rw [Finset.sum_eq_single s]
  · cases hx : x s <;> simp [bbpOutput_def, hx]
  · intro m _ hm; simp [hm]
  · intro hs; exact False.elim (hs (Finset.mem_univ s))

/-- Integer Hamming-weight cost (number of active beams) of `x : BBPInput K`. -/
@[expose] def bbpCostNat {K : ℕ} (x : BBPInput K) : ℕ :=
  (Finset.univ.filter fun m : Fin K ↦ x m = true).card

/-- Unfolding of `bbpCostNat`. -/
lemma bbpCostNat_def {K : ℕ} (x : BBPInput K) :
    bbpCostNat x = (Finset.univ.filter fun m : Fin K ↦ x m = true).card := rfl

/-- Per-symbol input cost $b(\underline{x}) = \sum_{m=1}^K x_m \in \mathbb{R}_+$. -/
@[expose] def bbpCost {K : ℕ} (x : BBPInput K) : ℝ := (bbpCostNat x : ℝ)

/-- Unfolding of `bbpCost`. -/
lemma bbpCost_def {K : ℕ} (x : BBPInput K) : bbpCost x = (bbpCostNat x : ℝ) := rfl

/-- `bbpCost` is always nonnegative. -/
theorem bbpCost_nonneg {K : ℕ} (x : BBPInput K) : 0 ≤ bbpCost x := by
  simp [bbpCost_def]

/-- `bbpCost` of the all-false vector vanishes. -/
@[simp, grind =]
theorem bbpCost_zeroInput (K : ℕ) : bbpCost (fun _ : Fin K ↦ false) = 0 := by
  simp [bbpCost_def, bbpCostNat_def]

/-- `bbpCostNat` of a one-hot beam equals `1`. -/
@[simp]
theorem bbpCostNat_oneHotBeam {K : ℕ} (s : Fin K) : bbpCostNat (oneHotBeam s) = 1 := by
  rw [bbpCostNat_def]
  have hset : (Finset.univ.filter fun m : Fin K ↦ oneHotBeam s m = true) = {s} := by
    ext m; simp
  rw [hset, Finset.card_singleton]

/-- `bbpCost` of a one-hot beam equals `1`. -/
@[simp]
theorem bbpCost_oneHotBeam {K : ℕ} (s : Fin K) : bbpCost (oneHotBeam s) = 1 := by
  simp [bbpCost_def]

/-- `bbpCost` of the all-true vector equals `K`. -/
@[simp]
theorem bbpCost_const_true (K : ℕ) : bbpCost (fun _ : Fin K ↦ true) = (K : ℝ) := by
  simp [bbpCost_def, bbpCostNat_def]

/-- Sum formula for `bbpCost`. -/
theorem bbpCost_eq_sum {K : ℕ} (x : BBPInput K) :
    bbpCost x = ∑ m : Fin K, (if x m then (1 : ℝ) else 0) := by
  rw [bbpCost_def, bbpCostNat_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦ by cases x m <;> simp

/-- Cost-constrained input symbols
$\{ \underline{x} \in \{0, 1\}^K \mid b(\underline{x}) \le B \}$. -/
abbrev AllowedInput (K : ℕ) (B : ℝ) : Type :=
  {x : BBPInput K // bbpCost x ≤ B}

/-- The all-false input vector satisfies `bbpCost ≤ B` whenever `0 ≤ B`. -/
@[expose] def zeroAllowedInput (K : ℕ) {B : ℝ} (hB : 0 ≤ B) : AllowedInput K B :=
  ⟨fun _ ↦ false, by simpa using hB⟩

/-- Unfolding of `zeroAllowedInput`. -/
lemma zeroAllowedInput_def (K : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    zeroAllowedInput K hB = ⟨fun _ ↦ false, by simpa using hB⟩ := rfl

/-- `AllowedInput K B` is nonempty whenever `0 ≤ B`. -/
theorem nonempty_allowedInput (K : ℕ) {B : ℝ} (hB : 0 ≤ B) : Nonempty (AllowedInput K B) :=
  ⟨zeroAllowedInput K hB⟩

/-- Block index $i \in [\ell]$ of global channel-use index $t \in [\ell L]$ when `0 < L`. -/
@[expose] def bbpBlockIdx {ℓ L : ℕ} (_hL : 0 < L) (t : Fin (ℓ * L)) : Fin ℓ :=
  ⟨t.val / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm ℓ L))⟩

/-- Unfolding of `bbpBlockIdx`. -/
lemma bbpBlockIdx_def {ℓ L : ℕ} (hL : 0 < L) (t : Fin (ℓ * L)) :
    (bbpBlockIdx hL t).val = t.val / L := rfl

/-- In-block step index $j \in [L]$ of global channel-use index $t \in [\ell L]$ when `0 < L`. -/
@[expose] def bbpStepIdx {ℓ L : ℕ} (hL : 0 < L) (t : Fin (ℓ * L)) : Fin L :=
  ⟨t.val % L, Nat.mod_lt t.val hL⟩

/-- Unfolding of `bbpStepIdx`. -/
lemma bbpStepIdx_def {ℓ L : ℕ} (hL : 0 < L) (t : Fin (ℓ * L)) :
    (bbpStepIdx hL t).val = t.val % L := rfl

/-- Global channel-use index corresponding to block `i : Fin ℓ` and step `j : Fin L`. -/
@[expose] def bbpFlatIdx {ℓ L : ℕ} (i : Fin ℓ) (j : Fin L) : Fin (ℓ * L) :=
  finProdFinEquiv (i, j)

/-- Unfolding of `bbpFlatIdx`. -/
lemma bbpFlatIdx_def {ℓ L : ℕ} (i : Fin ℓ) (j : Fin L) :
    bbpFlatIdx i j = finProdFinEquiv (i, j) := rfl

@[simp]
theorem bbpBlockIdx_flatIdx {ℓ L : ℕ} (hL : 0 < L) (i : Fin ℓ) (j : Fin L) :
    bbpBlockIdx hL (bbpFlatIdx i j) = i := by
  ext
  rw [bbpBlockIdx_def, bbpFlatIdx_def]
  change (j.val + L * i.val) / L = i.val
  rw [add_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt j.isLt, add_zero]

@[simp]
theorem bbpStepIdx_flatIdx {ℓ L : ℕ} (hL : 0 < L) (i : Fin ℓ) (j : Fin L) :
    bbpStepIdx hL (bbpFlatIdx i j) = j := by
  ext
  rw [bbpStepIdx_def, bbpFlatIdx_def]
  change (j.val + L * i.val) % L = j.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-! ### Base-2 Discrete Entropy Helpers -/

/-- Base-2 Shannon entropy (in bits) of a discrete random variable `U` under `P`. -/
@[expose] def bitEntropyRV {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Unfolding of `bitEntropyRV`. -/
lemma bitEntropyRV_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    bitEntropyRV U P = shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Base-2 conditional Shannon entropy $H(U \mid V)$ (in bits) under `P`. -/
@[expose] def bitCondEntropyRV {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Unfolding of `bitCondEntropyRV`. -/
lemma bitCondEntropyRV_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    bitCondEntropyRV U V P = condEntropyRVReal U V P / Real.log 2 := rfl

/-- Base-2 mutual information $I(U; V)$ (in bits) under `P`. -/
@[expose] def bitMutualInfoRV {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log 2

/-- Unfolding of `bitMutualInfoRV`. -/
lemma bitMutualInfoRV_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    bitMutualInfoRV U V P = (mutualInfoRV U V P).toReal / Real.log 2 := rfl

theorem bitEntropyRV_nonneg {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    0 ≤ bitEntropyRV U P := by
  rw [bitEntropyRV_def]
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  exact div_nonneg (shannonEntropyReal_nonneg _) (Real.log_pos (by norm_num)).le

theorem bitEntropyRV_le_logb_card {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (U : Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    bitEntropyRV U P ≤ Real.logb 2 (Fintype.card X) := by
  rw [bitEntropyRV_def, Real.logb]
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (P.map U))
    (Real.log_pos (by norm_num)).le

theorem bitCondEntropyRV_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ bitCondEntropyRV U V P := by
  rw [bitCondEntropyRV_def]
  exact div_nonneg (condEntropyRVReal_nonneg U V P) (Real.log_pos (by norm_num)).le

theorem bitCondEntropyRV_le_bitEntropyRV {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitCondEntropyRV U V P ≤ bitEntropyRV U P := by
  rw [bitCondEntropyRV_def, bitEntropyRV_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (Real.log_pos (by norm_num)).le

theorem bitCondEntropyRV_le_comp_right {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : Y → Z} (hh : Measurable h) :
    bitCondEntropyRV U V P ≤ bitCondEntropyRV U (h ∘ V) P := by
  rw [bitCondEntropyRV_def, bitCondEntropyRV_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh)
    (Real.log_pos (by norm_num)).le

/-! ### Causal Feedback Secrecy Codes and Secrecy Capacity -/

/-- Causal stochastic secrecy code for the BBP channel with `M` messages, `ℓ` blocks of length `L`,
`K` beams, and per-symbol cost bound `B`. At channel use `t`, the encoder maps message `w` and the
past history `(x^{<t}, y^{(l),<t}, y^{(e),<t})` to a distribution over `AllowedInput K B`. -/
@[ext]
structure BBPFeedbackCode (M K ℓ L : ℕ) (B : ℝ) where
  /-- Causal stochastic encoder at channel use `t`. -/
  encoder : ∀ t : Fin (ℓ * L),
    Fin M → (Fin t.val → AllowedInput K B × Bool × Bool) → PMF (AllowedInput K B)
  /-- Legitimate decoder mapping channel state sequence and received outputs to `Fin M`. -/
  decoder : (Fin ℓ → Fin K) → (Fin (ℓ * L) → Bool) → Fin M

/-- Sample space for an `(M, K, ℓ, L, B)` BBP secrecy code: `(W, S^{(l)}, S^{(e)}, X^n)`. -/
@[ext]
structure BBPSample (M K ℓ L : ℕ) (B : ℝ) where
  /-- Transmitted message $W \in \{1, \dots, M\}$. -/
  w : Fin M
  /-- Legitimate receiver block channel states ${\underline S}^{(l),\ell}$. -/
  sL : Fin ℓ → Fin K
  /-- Eavesdropper block channel states ${\underline S}^{(e),\ell}$. -/
  sE : Fin ℓ → Fin K
  /-- Transmitted channel input sequence $\underline{X}^n$. -/
  x : Fin (ℓ * L) → AllowedInput K B

/-- Discrete measurable space on `BBPSample M K ℓ L B`. -/
instance instMeasurableSpaceBBPSample (M K ℓ L : ℕ) (B : ℝ) :
    MeasurableSpace (BBPSample M K ℓ L B) := ⊤

/-- Singleton measurability on `BBPSample M K ℓ L B`. -/
instance instDiscreteMeasurableSpaceBBPSample (M K ℓ L : ℕ) (B : ℝ) :
    DiscreteMeasurableSpace (BBPSample M K ℓ L B) := ⟨fun _ ↦ trivial⟩

/-- Equivalence between `BBPSample` and its product tuple representation. -/
@[expose] def bbpSampleEquiv (M K ℓ L : ℕ) (B : ℝ) :
    BBPSample M K ℓ L B ≃
      Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin (ℓ * L) → AllowedInput K B) where
  toFun ω := (ω.w, ω.sL, ω.sE, ω.x)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of `BBPSample M K ℓ L B`. -/
instance instFiniteBBPSample (M K ℓ L : ℕ) (B : ℝ) : Finite (BBPSample M K ℓ L B) :=
  Finite.of_equiv _ (bbpSampleEquiv M K ℓ L B).symm

/-- Legitimate output sequence $Y^{(l), n}$ determined by a sample `ω`. -/
@[expose] def sampleYL {M K ℓ L : ℕ} {B : ℝ} (hL : 0 < L) (ω : BBPSample M K ℓ L B) :
    Fin (ℓ * L) → Bool :=
  fun t ↦ bbpOutput (ω.sL (bbpBlockIdx hL t)) (ω.x t).1

/-- Unfolding of `sampleYL`. -/
lemma sampleYL_def {M K ℓ L : ℕ} {B : ℝ} (hL : 0 < L) (ω : BBPSample M K ℓ L B) :
    sampleYL hL ω = fun t ↦ bbpOutput (ω.sL (bbpBlockIdx hL t)) (ω.x t).1 := rfl

/-- Eavesdropper output sequence $Y^{(e), n}$ determined by a sample `ω`. -/
@[expose] def sampleYE {M K ℓ L : ℕ} {B : ℝ} (hL : 0 < L) (ω : BBPSample M K ℓ L B) :
    Fin (ℓ * L) → Bool :=
  fun t ↦ bbpOutput (ω.sE (bbpBlockIdx hL t)) (ω.x t).1

/-- Unfolding of `sampleYE`. -/
lemma sampleYE_def {M K ℓ L : ℕ} {B : ℝ} (hL : 0 < L) (ω : BBPSample M K ℓ L B) :
    sampleYE hL ω = fun t ↦ bbpOutput (ω.sE (bbpBlockIdx hL t)) (ω.x t).1 := rfl

/-- Prefix feedback/input history seen by `C.encoder t`. -/
@[expose] def codeHistory {M K ℓ L : ℕ} {B : ℝ} (hL : 0 < L) (ω : BBPSample M K ℓ L B)
    (t : Fin (ℓ * L)) : Fin t.val → AllowedInput K B × Bool × Bool :=
  fun u ↦
    let t' : Fin (ℓ * L) := ⟨u.val, u.isLt.trans t.isLt⟩
    (ω.x t', bbpOutput (ω.sL (bbpBlockIdx hL t')) (ω.x t').1,
      bbpOutput (ω.sE (bbpBlockIdx hL t')) (ω.x t').1)

/-- Prefix transcript up to time `k` for causal encoder sampling. -/
private def codePrefixHistory {K ℓ L : ℕ} {B : ℝ} (hL : 0 < L) (k : ℕ)
    (hk : k ≤ ℓ * L) (sL sE : Fin ℓ → Fin K) (xPrev : Fin k → AllowedInput K B) :
    Fin k → AllowedInput K B × Bool × Bool :=
  fun u ↦
    let t : Fin (ℓ * L) := ⟨u.val, u.isLt.trans_le hk⟩
    (xPrev u, bbpOutput (sL (bbpBlockIdx hL t)) (xPrev u).1,
      bbpOutput (sE (bbpBlockIdx hL t)) (xPrev u).1)

/-- Prefix joint `PMF` over `(w, sL, sE, x^{<k})` constructed recursively over `k ≤ ℓ * L`. -/
private def codePrefixPMF {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    ∀ (k : ℕ), k ≤ ℓ * L →
      PMF (Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin k → AllowedInput K B))
  | 0, _ =>
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      (PMF.uniformFintype (Fin M)).bind fun w ↦
      (PMF.uniformFintype (Fin ℓ → Fin K)).bind fun sL ↦
      (PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦
        (w, sL, sE, Fin.elim0)
  | k + 1, hk =>
      (codePrefixPMF hM hK hL C k (Nat.le_of_lt hk)).bind fun st ↦
      (C.encoder ⟨k, hk⟩ st.1
        (codePrefixHistory hL k (Nat.le_of_lt hk) st.2.1 st.2.2.1 st.2.2.2)).map fun xNext ↦
          (st.1, st.2.1, st.2.2.1, Fin.snoc st.2.2.2 xNext)

/-- Joint probability mass function induced by `C : BBPFeedbackCode M K ℓ L B`. -/
def codeJointPMF {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) : PMF (BBPSample M K ℓ L B) :=
  (codePrefixPMF hM hK hL C (ℓ * L) le_rfl).map fun st ↦
    ⟨st.1, st.2.1, st.2.2.1, st.2.2.2⟩

private lemma codePrefixPMF_apply {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) (w : Fin M) (sL sE : Fin ℓ → Fin K) :
    ∀ (k : ℕ) (hk : k ≤ ℓ * L) (x : Fin k → AllowedInput K B),
      codePrefixPMF hM hK hL C k hk (w, sL, sE, x) =
        (M : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ *
          ∏ u : Fin k,
            C.encoder ⟨u.val, u.isLt.trans_le hk⟩ w
              (codePrefixHistory hL u.val (Nat.le_of_lt (u.isLt.trans_le hk)) sL sE
                (fun r ↦ x ⟨r.val, r.isLt.trans u.isLt⟩))
              (x u)
  | 0, _, x => by
      classical
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx
      simp only [codePrefixPMF, PMF.bind_apply, PMF.map_apply,
        PMF.uniformFintype_apply, Fintype.card_fin, Fintype.card_fun, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
      rw [tsum_eq_single w]
      · rw [tsum_eq_single sL]
        · rw [tsum_eq_single sE]
          · simp [mul_assoc]
          · intro sE' hsE'
            split_ifs with h
            · exact False.elim (hsE' (congrArg (fun z ↦ z.2.2.1) h).symm)
            · rfl
        · intro sL' hsL'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sE' ↦ ?_)
          split_ifs with h
          · exact False.elim (hsL' (congrArg (fun z ↦ z.2.1) h).symm)
          · rfl
      · intro w' hw'
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sL' ↦
          mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sE' ↦ ?_))
        split_ifs with h
        · exact False.elim (hw' (congrArg (fun z ↦ z.1) h).symm)
        · rfl
  | k + 1, hk, x => by
      classical
      let xPrev : Fin k → AllowedInput K B := Fin.init x
      let xLast : AllowedInput K B := x (Fin.last k)
      have hx : Fin.snoc xPrev xLast = x := Fin.snoc_init_self x
      rw [codePrefixPMF, PMF.bind_apply, tsum_eq_single (w, sL, sE, xPrev)]
      · rw [PMF.map_apply, tsum_eq_single xLast]
        · simp only [hx, ite_true]
          rw [codePrefixPMF_apply hM hK hL C w sL sE k (Nat.le_of_lt hk) xPrev, mul_assoc,
            Fin.prod_univ_castSucc]
          rfl
        · intro xNext hxNext
          have hne : (w, sL, sE, x) ≠ (w, sL, sE, Fin.snoc xPrev xNext) := by
            intro h
            apply hxNext
            have h4 : x = Fin.snoc xPrev xNext := congrArg (fun z ↦ z.2.2.2) h
            have hlast := congrFun h4 (Fin.last k)
            simpa [xLast] using hlast.symm
          simp [hne]
      · intro st hst
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr ?_, mul_zero]
        intro xNext
        have hne : (w, sL, sE, x) ≠ (st.1, st.2.1, st.2.2.1, Fin.snoc st.2.2.2 xNext) := by
          intro h
          apply hst
          have h1 : w = st.1 := congrArg (fun z ↦ z.1) h
          have h2 : sL = st.2.1 := congrArg (fun z ↦ z.2.1) h
          have h3 : sE = st.2.2.1 := congrArg (fun z ↦ z.2.2.1) h
          have h4 : x = Fin.snoc st.2.2.2 xNext := congrArg (fun z ↦ z.2.2.2) h
          have h4' : xPrev = st.2.2.2 := by
            funext u
            simpa [xPrev, Fin.init, Fin.snoc_castSucc] using congrFun h4 u.castSucc
          exact Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext h3.symm h4'.symm))
        simp [hne]

/-- Pointwise evaluation of `codeJointPMF`. -/
theorem codeJointPMF_apply {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) (ω : BBPSample M K ℓ L B) :
    codeJointPMF hM hK hL C ω =
      (M : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ *
        ∏ t : Fin (ℓ * L), C.encoder t ω.w (codeHistory hL ω t) (ω.x t) := by
  classical
  rw [codeJointPMF, PMF.map_apply, tsum_eq_single (ω.w, ω.sL, ω.sE, ω.x)]
  · split_ifs with h
    · rw [codePrefixPMF_apply hM hK hL C ω.w ω.sL ω.sE (ℓ * L) le_rfl ω.x]
      rfl
    · exact False.elim (h rfl)
  · intro st hst
    have hne : ω ≠ ⟨st.1, st.2.1, st.2.2.1, st.2.2.2⟩ := by
      intro h; apply hst; cases ω; cases h; rfl
    simp [hne]

private lemma codePrefixPMF_map_init {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) (k : ℕ) (hk : k + 1 ≤ ℓ * L) :
    (codePrefixPMF hM hK hL C (k + 1) hk).map
        (fun st ↦ (st.1, st.2.1, st.2.2.1, Fin.init st.2.2.2)) =
      codePrefixPMF hM hK hL C k (Nat.le_of_lt hk) := by
  rw [codePrefixPMF, PMF.map_bind]
  refine Eq.trans ?_ (PMF.bind_pure _)
  congr 1
  funext st
  rw [PMF.map_comp]
  have hconst :
      ((fun st' : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ×
            (Fin (k + 1) → AllowedInput K B) ↦
          (st'.1, st'.2.1, st'.2.2.1, Fin.init st'.2.2.2)) ∘
        fun xNext ↦ (st.1, st.2.1, st.2.2.1, Fin.snoc st.2.2.2 xNext)) =
        Function.const (AllowedInput K B) st := by
    funext xNext
    simp [Fin.init_snoc]
  rw [hconst, PMF.map_const]

private lemma codePrefixPMF_map_prefix {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) (k : ℕ) :
    ∀ (d m : ℕ) (hm : m ≤ ℓ * L) (hmk : k ≤ m), m = k + d →
      (codePrefixPMF hM hK hL C m hm).map
          (fun st ↦ (st.1, st.2.1, st.2.2.1,
            fun u : Fin k ↦ st.2.2.2 ⟨u.val, u.isLt.trans_le hmk⟩)) =
        codePrefixPMF hM hK hL C k (hmk.trans hm)
  | 0, m, hm, hmk, hd => by
      obtain rfl : m = k := hd
      have hid : (fun st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ×
            (Fin m → AllowedInput K B) ↦
          (st.1, st.2.1, st.2.2.1, fun u : Fin m ↦ st.2.2.2 ⟨u.val, u.isLt⟩)) = id := by
        funext st; rfl
      rw [hid, PMF.map_id]
  | d + 1, m, hm, hmk, hd => by
      obtain rfl : m = (k + d) + 1 := hd
      have hcomp :
          (fun st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ×
                (Fin ((k + d) + 1) → AllowedInput K B) ↦
              (st.1, st.2.1, st.2.2.1, fun u : Fin k ↦ st.2.2.2 ⟨u.val, u.isLt.trans_le hmk⟩)) =
            (fun st' : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ×
                  (Fin (k + d) → AllowedInput K B) ↦
                (st'.1, st'.2.1, st'.2.2.1, fun u : Fin k ↦
                  st'.2.2.2 ⟨u.val, u.isLt.trans_le (Nat.le_add_right k d)⟩)) ∘
              (fun st ↦ (st.1, st.2.1, st.2.2.1, Fin.init st.2.2.2)) := rfl
      rw [hcomp, ← PMF.map_comp, codePrefixPMF_map_init hM hK hL C (k + d) hm]
      exact codePrefixPMF_map_prefix hM hK hL C k d (k + d) (Nat.le_of_lt hm)
        (Nat.le_add_right k d) rfl

/-- Prefix marginal of `codeJointPMF` up to time `k ≤ ℓ * L`. -/
theorem map_prefix_codeJointPMF {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) (k : ℕ) (hk : k ≤ ℓ * L)
    (w : Fin M) (sL sE : Fin ℓ → Fin K) (x : Fin k → AllowedInput K B) :
    ((codeJointPMF hM hK hL C).map fun ω ↦
      (ω.w, ω.sL, ω.sE, fun u : Fin k ↦ ω.x ⟨u.val, u.isLt.trans_le hk⟩))
      (w, sL, sE, x) =
      (M : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ *
        ∏ u : Fin k,
          C.encoder ⟨u.val, u.isLt.trans_le hk⟩ w
            (fun r : Fin u.val ↦
              let t' : Fin (ℓ * L) := ⟨r.val, r.isLt.trans (u.isLt.trans_le hk)⟩
              let r' : Fin k := ⟨r.val, r.isLt.trans u.isLt⟩
              (x r', bbpOutput (sL (bbpBlockIdx hL t')) (x r').1,
                bbpOutput (sE (bbpBlockIdx hL t')) (x r').1))
            (x u) := by
  have hmap :
      (codeJointPMF hM hK hL C).map (fun ω ↦
        (ω.w, ω.sL, ω.sE, fun u : Fin k ↦ ω.x ⟨u.val, u.isLt.trans_le hk⟩)) =
        codePrefixPMF hM hK hL C k hk := by
    rw [codeJointPMF, PMF.map_comp]
    exact codePrefixPMF_map_prefix hM hK hL C k (ℓ * L - k) (ℓ * L) le_rfl hk
      (Nat.add_sub_cancel' hk).symm
  rw [hmap, codePrefixPMF_apply hM hK hL C w sL sE k hk x]
  rfl

/-- `(W, S^{(l)}, S^{(e)})` marginal of `codeJointPMF` is uniform and independent. -/
theorem map_wSLSE_codeJointPMF {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    (codeJointPMF hM hK hL C).map (fun ω ↦ (ω.w, ω.sL, ω.sE)) =
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      (PMF.uniformFintype (Fin M)).bind fun w ↦
      (PMF.uniformFintype (Fin ℓ → Fin K)).bind fun sL ↦
      (PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE) := by
  have h0 :
      (codeJointPMF hM hK hL C).map (fun ω ↦ (ω.w, ω.sL, ω.sE, Fin.elim0)) =
        codePrefixPMF hM hK hL C 0 (Nat.zero_le _) := by
    rw [codeJointPMF, PMF.map_comp]
    have hpre := codePrefixPMF_map_prefix hM hK hL C 0 (ℓ * L) (ℓ * L) le_rfl (Nat.zero_le _)
      (Nat.zero_add (ℓ * L)).symm
    have hfun :
        ((fun st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin (ℓ * L) → AllowedInput K B) ↦
          (st.1, st.2.1, st.2.2.1, Fin.elim0)) : _ →
            Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin 0 → AllowedInput K B)) =
          (fun st ↦ (st.1, st.2.1, st.2.2.1,
            fun u : Fin 0 ↦ st.2.2.2 ⟨u.val, u.isLt.trans_le (Nat.zero_le _)⟩)) := by
      funext st
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
    simpa only [Function.comp_def] using by rw [← hpre]; congr 1
  rw [show (fun ω : BBPSample M K ℓ L B ↦ (ω.w, ω.sL, ω.sE)) =
      (fun st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin 0 → AllowedInput K B) ↦
        (st.1, st.2.1, st.2.2.1)) ∘ (fun ω ↦ (ω.w, ω.sL, ω.sE, Fin.elim0)) from rfl,
    ← PMF.map_comp, h0, codePrefixPMF]
  rw [PMF.map_bind]; congr 1; funext w
  rw [PMF.map_bind]; congr 1; funext sL
  rw [PMF.map_comp]; rfl

/-- Pointwise probability of `(w, sL, sE)` under `codeJointPMF`. -/
theorem map_wSLSE_codeJointPMF_apply {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) (w : Fin M) (sL sE : Fin ℓ → Fin K) :
    ((codeJointPMF hM hK hL C).map fun ω ↦ (ω.w, ω.sL, ω.sE)) (w, sL, sE) =
      (M : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [map_wSLSE_codeJointPMF, PMF.bind_apply, tsum_eq_single w]
  · rw [PMF.bind_apply, tsum_eq_single sL]
    · rw [PMF.map_apply, tsum_eq_single sE]
      · simp [mul_assoc]
      · intro sE' hsE'
        split_ifs with h
        · exact False.elim (hsE' (congrArg (fun z ↦ z.2.2) h).symm)
        · rfl
    · intro sL' hsL'
      simp only [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sE' ↦ ?_)
      split_ifs with h
      · exact False.elim (hsL' (congrArg (fun z ↦ z.2.1) h).symm)
      · rfl
  · intro w' hw'
    simp only [PMF.bind_apply, PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sL' ↦
      mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sE' ↦ ?_))
    split_ifs with h
    · exact False.elim (hw' (congrArg (fun z ↦ z.1) h).symm)
    · rfl

/-- Probability measure on `BBPSample M K ℓ L B` induced by `C`. -/
def codeMeasure {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) : Measure (BBPSample M K ℓ L B) :=
  (codeJointPMF hM hK hL C).toMeasure

/-- Unfolding of `codeMeasure`. -/
lemma codeMeasure_def {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    codeMeasure hM hK hL C = (codeJointPMF hM hK hL C).toMeasure := (rfl)

/-- `codeMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_codeMeasure {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) :
    IsProbabilityMeasure (codeMeasure hM hK hL C) := by
  rw [codeMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Average decoding error probability $P_e^{(n)}$ of `C` at the legitimate receiver. -/
def codeErrorProb {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) : ℝ :=
  (codeMeasure hM hK hL C).real {ω | C.decoder ω.sL (sampleYL hL ω) ≠ ω.w}

/-- Unfolding of `codeErrorProb`. -/
lemma codeErrorProb_def {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    codeErrorProb hM hK hL C =
      (codeMeasure hM hK hL C).real {ω | C.decoder ω.sL (sampleYL hL ω) ≠ ω.w} := (rfl)

/-- Equivocation rate $R_e = \frac{1}{n} H(W \mid Y^{(e)n}, \underline{S}^{(e)\ell})$
at the eavesdropper (in bits per channel use). -/
def equivocationRate {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) : ℝ :=
  let _ : Fintype (BBPSample M K ℓ L B) := Fintype.ofFinite _
  bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) (codeMeasure hM hK hL C) /
    ((ℓ * L : ℕ) : ℝ)

/-- Unfolding of `equivocationRate`. -/
lemma equivocationRate_def {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    equivocationRate hM hK hL C =
      let _ : Fintype (BBPSample M K ℓ L B) := Fintype.ofFinite _
      bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) (codeMeasure hM hK hL C) /
        ((ℓ * L : ℕ) : ℝ) := (rfl)

/-- Definition 1: a secrecy rate $R_s \ge 0$ is achievable over the BBP channel
with feedback and block memory $L$ under per-symbol cost bound $B$. -/
def IsAchievableSecrecyRate (K L : ℕ) (B R : ℝ) : Prop :=
  0 ≤ R ∧ 0 < K ∧ 0 < L ∧ 0 ≤ B ∧
    ∀ (hK : 0 < K) (hL : 0 < L), ∀ ε > 0, ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
      ∃ (M : ℕ) (hM : 0 < M) (C : BBPFeedbackCode M K ℓ L B),
        R ≤ Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) ∧
        codeErrorProb hM hK hL C ≤ ε ∧
        R - ε ≤ equivocationRate hM hK hL C

/-- Unfolding of `IsAchievableSecrecyRate`. -/
lemma isAchievableSecrecyRate_def (K L : ℕ) (B R : ℝ) :
    IsAchievableSecrecyRate K L B R =
      (0 ≤ R ∧ 0 < K ∧ 0 < L ∧ 0 ≤ B ∧
        ∀ (hK : 0 < K) (hL : 0 < L), ∀ ε > 0, ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
          ∃ (M : ℕ) (hM : 0 < M) (C : BBPFeedbackCode M K ℓ L B),
            R ≤ Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) ∧
            codeErrorProb hM hK hL C ≤ ε ∧
            R - ε ≤ equivocationRate hM hK hL C) := (rfl)

/-- Definition 2: secrecy capacity with feedback
$C_s = \sup \{ R_s \mid R_s \text{ is achievable} \}$. -/
def secrecyCapacity (K L : ℕ) (B : ℝ) : ℝ :=
  sSup {R : ℝ | IsAchievableSecrecyRate K L B R}

/-- Unfolding of `secrecyCapacity`. -/
lemma secrecyCapacity_def (K L : ℕ) (B : ℝ) :
    secrecyCapacity K L B = sSup {R : ℝ | IsAchievableSecrecyRate K L B R} := (rfl)

/-! ### Main-Channel Codes (Without Eavesdropper) -/

/-- Main-channel causal feedback code (`\cite{BBP:TIT2023}`), where the encoder depends only on
the message and legitimate feedback `Y^{(l), <t}`. -/
@[ext]
structure BBPMainCode (M K ℓ L : ℕ) (B : ℝ) where
  /-- Causal stochastic encoder using legitimate feedback only. -/
  encoder : ∀ t : Fin (ℓ * L),
    Fin M → (Fin t.val → AllowedInput K B × Bool) → PMF (AllowedInput K B)
  /-- Legitimate decoder. -/
  decoder : (Fin ℓ → Fin K) → (Fin (ℓ * L) → Bool) → Fin M

/-- Embed a legitimate-only main-channel code as a joint-feedback secrecy code that ignores
eavesdropper feedback. -/
@[expose] def BBPMainCode.toFeedbackCode {M K ℓ L : ℕ} {B : ℝ} (C : BBPMainCode M K ℓ L B) :
    BBPFeedbackCode M K ℓ L B where
  encoder t w hist := C.encoder t w (fun u ↦ ((hist u).1, (hist u).2.1))
  decoder := C.decoder

/-- Decoding error probability of a main-channel code `C`. -/
def mainErrorProb {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPMainCode M K ℓ L B) : ℝ :=
  codeErrorProb hM hK hL C.toFeedbackCode

/-- Unfolding of `mainErrorProb`. -/
lemma mainErrorProb_def {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPMainCode M K ℓ L B) :
    mainErrorProb hM hK hL C = codeErrorProb hM hK hL C.toFeedbackCode := (rfl)

/-- Achievable rate over the main BBP channel with legitimate feedback (`\cite{BBP:TIT2023}`). -/
def IsAchievableMainRate (K L : ℕ) (B R : ℝ) : Prop :=
  0 ≤ R ∧ 0 < K ∧ 0 < L ∧ 0 ≤ B ∧
    ∀ (hK : 0 < K) (hL : 0 < L), ∀ ε > 0, ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
      ∃ (M : ℕ) (hM : 0 < M) (C : BBPMainCode M K ℓ L B),
        R ≤ Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) ∧
        mainErrorProb hM hK hL C ≤ ε

/-- Unfolding of `IsAchievableMainRate`. -/
lemma isAchievableMainRate_def (K L : ℕ) (B R : ℝ) :
    IsAchievableMainRate K L B R =
      (0 ≤ R ∧ 0 < K ∧ 0 < L ∧ 0 ≤ B ∧
        ∀ (hK : 0 < K) (hL : 0 < L), ∀ ε > 0, ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
          ∃ (M : ℕ) (hM : 0 < M) (C : BBPMainCode M K ℓ L B),
            R ≤ Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) ∧
            mainErrorProb hM hK hL C ≤ ε) := (rfl)

/-- Operational capacity $C$ of the main BBP channel with iBM and feedback. -/
def mainChannelCapacity (K L : ℕ) (B : ℝ) : ℝ :=
  sSup {R : ℝ | IsAchievableMainRate K L B R}

/-- Unfolding of `mainChannelCapacity`. -/
lemma mainChannelCapacity_def (K L : ℕ) (B : ℝ) :
    mainChannelCapacity K L B = sSup {R : ℝ | IsAchievableMainRate K L B R} := (rfl)

/-! ### Single-Block Causal Input Distributions and Capacity Bounds -/

/-- Causal joint-feedback single-block input distribution
$P_{\underline{X}^L \| \underline{Y}^{L-1}} \in \mathcal{P}_B$. -/
abbrev CausalJointInput (K L : ℕ) (B : ℝ) : Type :=
  ∀ j : Fin L, (Fin j.val → AllowedInput K B × Bool × Bool) → PMF (AllowedInput K B)

/-- Causal legitimate-feedback single-block input distribution
$P_{\underline{X}^L \| Y^{(l), L-1}} \in \mathcal{P}_{B'}$. -/
abbrev CausalLegitInput (K L : ℕ) (B : ℝ) : Type :=
  ∀ j : Fin L, (Fin j.val → AllowedInput K B × Bool) → PMF (AllowedInput K B)

/-- Inclusion $\mathcal{P}_{B'} \subseteq \mathcal{P}_B$ (`main.tex:300`). -/
@[expose] def embedLegit {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    CausalJointInput K L B :=
  fun j hist ↦ P j (fun u ↦ ((hist u).1, (hist u).2.1))

/-- Deterministic causal legitimate-feedback block strategy (Shannon strategy over one block). -/
abbrev DetLegitStrategy (K L : ℕ) (B : ℝ) : Type :=
  ∀ j : Fin L, (Fin j.val → Bool) → AllowedInput K B

/-- Deterministic trajectory of a `DetLegitStrategy` on channel state `s` up to step `j ≤ L`. -/
@[expose] def detEval {K L : ℕ} {B : ℝ} (φ : DetLegitStrategy K L B) (s : Fin K) :
    ∀ j : ℕ, j ≤ L → (Fin j → Bool)
  | 0, _ => Fin.elim0
  | j + 1, hj =>
      let prev := detEval φ s j (Nat.le_of_lt hj)
      Fin.snoc prev (bbpOutput s (φ ⟨j, hj⟩ prev).1)

@[simp]
theorem detEval_zero {K L : ℕ} {B : ℝ} (φ : DetLegitStrategy K L B) (s : Fin K) (h0 : 0 ≤ L) :
    detEval φ s 0 h0 = Fin.elim0 := rfl

@[simp]
theorem detEval_succ {K L : ℕ} {B : ℝ} (φ : DetLegitStrategy K L B) (s : Fin K) (j : ℕ)
    (hj : j + 1 ≤ L) :
    detEval φ s (j + 1) hj =
      Fin.snoc (detEval φ s j (Nat.le_of_lt hj))
        (bbpOutput s (φ ⟨j, hj⟩ (detEval φ s j (Nat.le_of_lt hj))).1) := rfl

/-- Single-block causal prefix history up to step `j`. -/
@[expose] def blockHistory {K L : ℕ} {B : ℝ}
    (sL sE : Fin K) (x : Fin L → AllowedInput K B) (j : Fin L) :
    Fin j.val → AllowedInput K B × Bool × Bool :=
  fun u ↦
    let u' : Fin L := ⟨u.val, u.isLt.trans j.isLt⟩
    (x u', bbpOutput sL (x u').1, bbpOutput sE (x u').1)

/-- Prefix sampling for a single-block `CausalJointInput`. -/
private def blockPrefixPMF {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalJointInput K L B) :
    ∀ (k : ℕ), k ≤ L → PMF (Fin K × Fin K × (Fin k → AllowedInput K B))
  | 0, _ =>
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      (PMF.uniformFintype (Fin K)).bind fun sL ↦
      (PMF.uniformFintype (Fin K)).map fun sE ↦ (sL, sE, Fin.elim0)
  | k + 1, hk =>
      (blockPrefixPMF hK P k (Nat.le_of_lt hk)).bind fun st ↦
      (P ⟨k, hk⟩ (fun u ↦
        (st.2.2 u, bbpOutput st.1 (st.2.2 u).1, bbpOutput st.2.1 (st.2.2 u).1))).map
          fun xNext ↦ (st.1, st.2.1, Fin.snoc st.2.2 xNext)

/-- Single-block joint `PMF` over `(S^{(l)}, S^{(e)}, X^L)` induced by `P : CausalJointInput`. -/
def blockJointPMF {K L : ℕ} {B : ℝ} (hK : 0 < K) (P : CausalJointInput K L B) :
    PMF (Fin K × Fin K × (Fin L → AllowedInput K B)) :=
  blockPrefixPMF hK P L le_rfl

private lemma blockPrefixPMF_apply {K L : ℕ} {B : ℝ} (hK : 0 < K) (P : CausalJointInput K L B)
    (sL sE : Fin K) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B),
      blockPrefixPMF hK P k hk (sL, sE, x) =
        (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ *
          ∏ u : Fin k,
            P ⟨u.val, u.isLt.trans_le hk⟩
              (fun r ↦
                let r' : Fin k := ⟨r.val, r.isLt.trans u.isLt⟩
                (x r', bbpOutput sL (x r').1, bbpOutput sE (x r').1))
              (x u)
  | 0, _, x => by
      classical
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx
      simp only [blockPrefixPMF, PMF.bind_apply, PMF.map_apply,
        PMF.uniformFintype_apply, Fintype.card_fin, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one]
      rw [tsum_eq_single sL]
      · rw [tsum_eq_single sE]
        · simp
        · intro sE' hsE'
          split_ifs with h
          · exact False.elim (hsE' (congrArg (fun z ↦ z.2.1) h).symm)
          · rfl
      · intro sL' hsL'
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sE' ↦ ?_)
        split_ifs with h
        · exact False.elim (hsL' (congrArg (fun z ↦ z.1) h).symm)
        · rfl
  | k + 1, hk, x => by
      classical
      let xPrev : Fin k → AllowedInput K B := Fin.init x
      let xLast : AllowedInput K B := x (Fin.last k)
      have hx : Fin.snoc xPrev xLast = x := Fin.snoc_init_self x
      rw [blockPrefixPMF, PMF.bind_apply, tsum_eq_single (sL, sE, xPrev)]
      · rw [PMF.map_apply, tsum_eq_single xLast]
        · simp only [hx, ite_true]
          rw [blockPrefixPMF_apply hK P sL sE k (Nat.le_of_lt hk) xPrev, mul_assoc,
            Fin.prod_univ_castSucc]
          rfl
        · intro xNext hxNext
          have hne : (sL, sE, x) ≠ (sL, sE, Fin.snoc xPrev xNext) := by
            intro h
            apply hxNext
            have h4 : x = Fin.snoc xPrev xNext := congrArg (fun z ↦ z.2.2) h
            have hlast := congrFun h4 (Fin.last k)
            simpa [xLast] using hlast.symm
          simp [hne]
      · intro st hst
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr ?_, mul_zero]
        intro xNext
        have hne : (sL, sE, x) ≠ (st.1, st.2.1, Fin.snoc st.2.2 xNext) := by
          intro h
          apply hst
          have h1 : sL = st.1 := congrArg (fun z ↦ z.1) h
          have h2 : sE = st.2.1 := congrArg (fun z ↦ z.2.1) h
          have h3 : x = Fin.snoc st.2.2 xNext := congrArg (fun z ↦ z.2.2) h
          have h3' : xPrev = st.2.2 := by
            funext u
            simpa [xPrev, Fin.init, Fin.snoc_castSucc] using congrFun h3 u.castSucc
          exact Prod.ext h1.symm (Prod.ext h2.symm h3'.symm)
        simp [hne]

/-- Pointwise evaluation of `blockJointPMF`. -/
theorem blockJointPMF_apply {K L : ℕ} {B : ℝ} (hK : 0 < K) (P : CausalJointInput K L B)
    (sL sE : Fin K) (x : Fin L → AllowedInput K B) :
    blockJointPMF hK P (sL, sE, x) =
      (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ *
        ∏ j : Fin L, P j (blockHistory sL sE x j) (x j) := by
  rw [blockJointPMF, blockPrefixPMF_apply hK P sL sE L le_rfl x]
  rfl

/-- Discrete memoryless super-channel `bbpBlockDMC K L B` over one block of length `L`, taking a
deterministic causal strategy to `(S^{(l)}, Y^{(l), L})`. -/
def bbpBlockDMC (K L : ℕ) (B : ℝ) (hK : 0 < K) :
    DiscreteChannel (DetLegitStrategy K L B) (Fin K × (Fin L → Bool)) :=
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  fun φ ↦ (PMF.uniformFintype (Fin K)).map fun s ↦ (s, detEval φ s L le_rfl)

/-- Unfolding of `bbpBlockDMC` at `(s, y)`. -/
@[simp]
theorem bbpBlockDMC_apply {K L : ℕ} {B : ℝ} (hK : 0 < K) (φ : DetLegitStrategy K L B)
    (s : Fin K) (y : Fin L → Bool) :
    bbpBlockDMC K L B hK φ (s, y) =
      if detEval φ s L le_rfl = y then (K : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [bbpBlockDMC, PMF.map_apply, tsum_eq_single s]
  · simp only [PMF.uniformFintype_apply, Fintype.card_fin]
    split_ifs <;> simp_all
  · intro s' hs'
    split_ifs with h'
    · exact False.elim (hs' (congrArg Prod.fst h').symm)
    · rfl

/-- Single-block conditional output entropy
$\sum_{j=1}^L H(Y_j^{(l)} \mid Y^{(l), j-1}, \underline{S}^{(l)})$ (in bits) under `P`. -/
@[irreducible] def blockLegitEntropy {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalJointInput K L B) : ℝ :=
  let _ : Fintype (Fin K × Fin K × (Fin L → AllowedInput K B)) := Fintype.ofFinite _
  let μ := (blockJointPMF hK P).toMeasure
  ∑ j : Fin L, bitCondEntropyRV
    (fun st ↦ bbpOutput st.1 (st.2.2 j).1)
    (fun st ↦ (st.1, fun u : Fin j.val ↦
      bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
    μ

/-- Unfolding of `blockLegitEntropy`. -/
lemma blockLegitEntropy_def {K L : ℕ} {B : ℝ} (hK : 0 < K) (P : CausalJointInput K L B) :
    blockLegitEntropy hK P =
      let _ : Fintype (Fin K × Fin K × (Fin L → AllowedInput K B)) := Fintype.ofFinite _
      let μ := (blockJointPMF hK P).toMeasure
      ∑ j : Fin L, bitCondEntropyRV
        (fun st ↦ bbpOutput st.1 (st.2.2 j).1)
        (fun st ↦ (st.1, fun u : Fin j.val ↦
          bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
        μ := by
  rw [blockLegitEntropy]

/-- Equivocation upper bound $C_e$ in Lemma 1. -/
def equivocationUpperBound (K L : ℕ) (B : ℝ) (hK : 0 < K) : ℝ :=
  sSup (Set.range fun P : CausalJointInput K L B ↦ blockLegitEntropy hK P / (L : ℝ))

/-- Unfolding of `equivocationUpperBound`. -/
lemma equivocationUpperBound_def (K L : ℕ) (B : ℝ) (hK : 0 < K) :
    equivocationUpperBound K L B hK =
      sSup (Set.range fun P : CausalJointInput K L B ↦ blockLegitEntropy hK P / (L : ℝ)) := (rfl)

/-- Main-channel single-block mutual-information supremum over $\mathcal{P}_{B'}$ in Lemma 2. -/
def mainInfoCapacity (K L : ℕ) (B : ℝ) (hK : 0 < K) : ℝ :=
  sSup (Set.range fun P : CausalLegitInput K L B ↦
    blockLegitEntropy hK (embedLegit P) / (L : ℝ))

/-- Unfolding of `mainInfoCapacity`. -/
lemma mainInfoCapacity_def (K L : ℕ) (B : ℝ) (hK : 0 < K) :
    mainInfoCapacity K L B hK =
      sSup (Set.range fun P : CausalLegitInput K L B ↦
        blockLegitEntropy hK (embedLegit P) / (L : ℝ)) := (rfl)

/-! ### Closed-Form Outer and Inner Bound Sequences -/

/-- Remaining unexplored beam count $K - \sum_{k=1}^{j} c_k$ before 0-indexed step `j`. -/
@[expose] def beamRem (K : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => (K : ℝ)
  | j + 1 => beamRem K B j - min (beamRem K B j / 2) B

/-- Unfolding of `beamRem`. -/
@[simp] lemma beamRem_zero (K : ℕ) (B : ℝ) : beamRem K B 0 = (K : ℝ) := rfl

/-- Step recurrence for `beamRem`. -/
@[simp] lemma beamRem_succ (K : ℕ) (B : ℝ) (j : ℕ) :
    beamRem K B (j + 1) = beamRem K B j - min (beamRem K B j / 2) B := rfl

/-- Greedy beam-count parameter $c_{j+1} = \min((K - \sum_{k=1}^j c_k)/2, B)$. -/
@[expose] def beamCount (K : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  min (beamRem K B j / 2) B

/-- Unfolding of `beamCount`. -/
lemma beamCount_def (K : ℕ) (B : ℝ) (j : ℕ) :
    beamCount K B j = min (beamRem K B j / 2) B := rfl

/-- Telescoping sum identity `beamRem K B j = K - ∑ k ∈ Finset.range j, beamCount K B k`. -/
@[simp]
theorem beamRem_eq_sub_sum (K : ℕ) (B : ℝ) (j : ℕ) :
    beamRem K B j = (K : ℝ) - ∑ k ∈ Finset.range j, beamCount K B k := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [beamRem_succ, Finset.sum_range_succ, ← beamCount_def, ih]; ring

/-- Lower bound `K * (1 / 2) ^ j ≤ beamRem K B j`. -/
theorem pow_half_mul_le_beamRem (K : ℕ) (B : ℝ) (j : ℕ) :
    (K : ℝ) * (1 / 2 : ℝ) ^ j ≤ beamRem K B j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [beamRem_succ, pow_succ]
      have hmin : min (beamRem K B j / 2) B ≤ beamRem K B j / 2 := min_le_left _ _
      linarith

/-- Strict positivity of `beamRem K B j` when `0 < K`. -/
theorem beamRem_pos {K : ℕ} (hK : 0 < K) (B : ℝ) (j : ℕ) :
    0 < beamRem K B j := by
  have hpow : 0 < (K : ℝ) * (1 / 2 : ℝ) ^ j := by positivity
  exact hpow.trans_le (pow_half_mul_le_beamRem K B j)

/-- `beamRem K B j ≤ K` whenever `0 ≤ B`. -/
theorem beamRem_le_natCast (K : ℕ) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    beamRem K B j ≤ (K : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [beamRem_succ]
      have hnn : 0 ≤ min (beamRem K B j / 2) B := by
        apply le_min
        · have : 0 ≤ (K : ℝ) * (1 / 2 : ℝ) ^ j := by positivity
          linarith [this.trans (pow_half_mul_le_beamRem K B j)]
        · exact hB
      linarith

/-- `0 ≤ beamCount K B j` when `0 < K` and `0 ≤ B`. -/
theorem beamCount_nonneg {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    0 ≤ beamCount K B j := by
  rw [beamCount_def]
  exact le_min (div_nonneg (beamRem_pos hK B j).le (by norm_num)) hB

theorem beamCount_le_half_beamRem (K : ℕ) (B : ℝ) (j : ℕ) :
    beamCount K B j ≤ beamRem K B j / 2 :=
  min_le_left _ _

/-- Summand $j$ of the Theorem 1 outer bound. -/
@[expose] def outerBoundTerm (K : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  (beamRem K B j / (K : ℝ)) * Real.qaryEntropyBase 2 (beamCount K B j / beamRem K B j) +
    ((K : ℝ) - beamRem K B j) / (K : ℝ)

/-- Unfolding of `outerBoundTerm`. -/
lemma outerBoundTerm_def (K : ℕ) (B : ℝ) (j : ℕ) :
    outerBoundTerm K B j =
      (beamRem K B j / (K : ℝ)) * Real.qaryEntropyBase 2 (beamCount K B j / beamRem K B j) +
        ((K : ℝ) - beamRem K B j) / (K : ℝ) := rfl

/-- Closed-form secrecy capacity outer bound in Theorem 1. -/
@[expose] def outerBound (K L : ℕ) (B : ℝ) : ℝ :=
  (∑ j ∈ Finset.range L, outerBoundTerm K B j) / (L : ℝ)

/-- Unfolding of `outerBound`. -/
lemma outerBound_def (K L : ℕ) (B : ℝ) :
    outerBound K L B = (∑ j ∈ Finset.range L, outerBoundTerm K B j) / (L : ℝ) := rfl

/-- Claimed eavesdropper leakage summand at 0-indexed step `j` in Theorem 2
(`\label{thm:lower}`, `main.tex:396-398`). Note that at `j = 0` (`j' = 1`), the $c_{j'-1}$ term
is taken to be $0$, matching `main.tex:480` and `fig:example`. -/
@[expose] def claimedEveTerm (K : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  (beamRem K B j / (K : ℝ)) * Real.qaryEntropyBase 2 (beamCount K B j / (K : ℝ)) +
    (if j = 0 then 0 else
      (beamCount K B (j - 1) * beamRem K B (j - 1) / ((K : ℝ) ^ 2)) *
        Real.qaryEntropyBase 2 ((1 / 2 : ℝ) * (beamCount K B (j - 1) / beamRem K B (j - 1)))) +
    ∑ k ∈ Finset.Ico 1 (j - 1),
      (1 / (K : ℝ)) * (beamCount K B k ^ 2 / (K : ℝ) ^ 2) *
        (1 / 2 : ℝ) ^ (2 * (j - k - 1) - 1)

/-- Unfolding of `claimedEveTerm`. -/
lemma claimedEveTerm_def (K : ℕ) (B : ℝ) (j : ℕ) :
    claimedEveTerm K B j =
      (beamRem K B j / (K : ℝ)) * Real.qaryEntropyBase 2 (beamCount K B j / (K : ℝ)) +
        (if j = 0 then 0 else
          (beamCount K B (j - 1) * beamRem K B (j - 1) / ((K : ℝ) ^ 2)) *
            Real.qaryEntropyBase 2
              ((1 / 2 : ℝ) * (beamCount K B (j - 1) / beamRem K B (j - 1)))) +
        ∑ k ∈ Finset.Ico 1 (j - 1),
          (1 / (K : ℝ)) * (beamCount K B k ^ 2 / (K : ℝ) ^ 2) *
            (1 / 2 : ℝ) ^ (2 * (j - k - 1) - 1) := rfl

/-- Summand $j$ of the Theorem 2 inner bound. -/
@[expose] def innerBoundTerm (K : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  outerBoundTerm K B j - claimedEveTerm K B j

/-- Unfolding of `innerBoundTerm`. -/
lemma innerBoundTerm_def (K : ℕ) (B : ℝ) (j : ℕ) :
    innerBoundTerm K B j = outerBoundTerm K B j - claimedEveTerm K B j := rfl

/-- Claimed secrecy capacity lower bound in Theorem 2. -/
@[expose] def innerBound (K L : ℕ) (B : ℝ) : ℝ :=
  (∑ j ∈ Finset.range L, innerBoundTerm K B j) / (L : ℝ)

/-- Unfolding of `innerBound`. -/
lemma innerBound_def (K L : ℕ) (B : ℝ) :
    innerBound K L B = (∑ j ∈ Finset.range L, innerBoundTerm K B j) / (L : ℝ) := rfl

/-! ### Basic API and Standing-Hypothesis Non-Vacuity -/

/-- Zero secrecy rate is always achievable whenever `0 < K`, `0 < L`, and `0 ≤ B`. -/
theorem isAchievableSecrecyRate_zero {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ}
    (hB : 0 ≤ B) : IsAchievableSecrecyRate K L B 0 := by
  refine ⟨le_rfl, hK, hL, hB, fun hK' hL' ε hε ↦ ⟨1, le_rfl, fun ℓ _ ↦ ?_⟩⟩
  let C0 : BBPFeedbackCode 1 K ℓ L B :=
    { encoder := fun _ _ _ ↦ PMF.pure (zeroAllowedInput K hB),
      decoder := fun _ _ ↦ 0 }
  refine ⟨1, Nat.one_pos, C0, ?_, ?_, ?_⟩
  · simp
  · rw [codeErrorProb_def]
    have hset : {ω : BBPSample 1 K ℓ L B | C0.decoder ω.sL (sampleYL hL' ω) ≠ ω.w} = ∅ := by
      ext ω; simp [C0, Subsingleton.elim ω.w 0]
    rw [hset]
    simp [hε.le]
  · rw [equivocationRate_def]
    have hnonneg : 0 ≤
        let _ : Fintype (BBPSample 1 K ℓ L B) := Fintype.ofFinite _
        bitCondEntropyRV (fun ω : BBPSample 1 K ℓ L B ↦ ω.w)
          (fun ω ↦ (sampleYE hL' ω, ω.sE)) (codeMeasure Nat.one_pos hK' hL' C0) :=
      bitCondEntropyRV_nonneg _ _ _
    have hden : 0 ≤ ((ℓ * L : ℕ) : ℝ) := by positivity
    have hdiv := div_nonneg hnonneg hden
    linarith

/-- Zero main-channel rate is always achievable whenever `0 < K`, `0 < L`, and `0 ≤ B`. -/
theorem isAchievableMainRate_zero {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ}
    (hB : 0 ≤ B) : IsAchievableMainRate K L B 0 := by
  refine ⟨le_rfl, hK, hL, hB, fun hK' hL' ε hε ↦ ⟨1, le_rfl, fun ℓ _ ↦ ?_⟩⟩
  let C0 : BBPMainCode 1 K ℓ L B :=
    { encoder := fun _ _ _ ↦ PMF.pure (zeroAllowedInput K hB),
      decoder := fun _ _ ↦ 0 }
  refine ⟨1, Nat.one_pos, C0, by simp, ?_⟩
  rw [mainErrorProb_def, codeErrorProb_def]
  have hset :
      {ω : BBPSample 1 K ℓ L B |
        C0.toFeedbackCode.decoder ω.sL (sampleYL hL' ω) ≠ ω.w} = ∅ := by
    ext ω; simp [C0, BBPMainCode.toFeedbackCode, Subsingleton.elim ω.w 0]
  rw [hset]
  simp [hε.le]

/-- Each `outerBoundTerm` is nonnegative when `0 < K` and `0 ≤ B`. -/
theorem outerBoundTerm_nonneg {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    0 ≤ outerBoundTerm K B j := by
  rw [outerBoundTerm_def]
  have hrem_pos := beamRem_pos hK B j
  have hrem_le := beamRem_le_natCast K hB j
  have hc_nonneg := beamCount_nonneg hK hB j
  have hc_le := beamCount_le_half_beamRem K B j
  have hratio0 : 0 ≤ beamCount K B j / beamRem K B j := div_nonneg hc_nonneg hrem_pos.le
  have hratio1 : beamCount K B j / beamRem K B j ≤ 1 :=
    (div_le_one hrem_pos).2 (by linarith)
  exact add_nonneg
    (mul_nonneg (div_nonneg hrem_pos.le (by positivity))
      (Real.qaryEntropyBase_nonneg 2 hratio0 hratio1))
    (div_nonneg (sub_nonneg.2 hrem_le) (by positivity))

/-- Each `outerBoundTerm` is at most `1`. -/
theorem outerBoundTerm_le_one {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    outerBoundTerm K B j ≤ 1 := by
  rw [outerBoundTerm_def]
  have hrem_pos := beamRem_pos hK B j
  have hK_pos : (0 : ℝ) < K := by positivity
  have hc_nonneg := beamCount_nonneg hK hB j
  have hc_le := beamCount_le_half_beamRem K B j
  have hq : Real.qaryEntropyBase 2 (beamCount K B j / beamRem K B j) ≤ 1 :=
    Real.qaryEntropyBase_le_one (by decide) (div_nonneg hc_nonneg hrem_pos.le)
      ((div_le_one hrem_pos).2 (by linarith))
  have hmul : (beamRem K B j / (K : ℝ)) *
      Real.qaryEntropyBase 2 (beamCount K B j / beamRem K B j) ≤ beamRem K B j / (K : ℝ) :=
    mul_le_of_le_one_right (div_nonneg hrem_pos.le hK_pos.le) hq
  calc
    (beamRem K B j / (K : ℝ)) * Real.qaryEntropyBase 2 (beamCount K B j / beamRem K B j) +
        ((K : ℝ) - beamRem K B j) / (K : ℝ)
      ≤ beamRem K B j / (K : ℝ) + ((K : ℝ) - beamRem K B j) / (K : ℝ) := by linarith
    _ = 1 := by field_simp; ring

/-- `0 ≤ outerBound K L B ≤ 1` under standing hypotheses `0 < K`, `0 < L`, `0 ≤ B`. -/
theorem outerBound_nonneg {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ outerBound K L B := by
  rw [outerBound_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ outerBoundTerm_nonneg hK hB j) (by positivity)

theorem outerBound_le_one {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ} (hB : 0 ≤ B) :
    outerBound K L B ≤ 1 := by
  rw [outerBound_def, div_le_one (by positivity)]
  calc
    ∑ j ∈ Finset.range L, outerBoundTerm K B j
      ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ outerBoundTerm_le_one hK hB j
    _ = (L : ℝ) := by simp

/-- **Standing-hypothesis non-vacuity witness**: for the paper's benchmark regime
`K = 32`, `L = 5`, `B = 10`, `AllowedInput` is inhabited with strictly positive admissible
weights, achievable secrecy rates exist (`R = 0`), and `0 < outerBound 32 5 10 ≤ 1`. -/
theorem exists_bbpSystem_nonvacuous :
    ∃ (K L : ℕ) (B : ℝ) (x₀ x₁ : AllowedInput K B),
      0 < K ∧ 2 ≤ L ∧ 0 < B ∧ bbpCost x₀.1 = 0 ∧ bbpCost x₁.1 = 1 ∧
        IsAchievableSecrecyRate K L B 0 ∧
        0 < outerBound K L B ∧ outerBound K L B ≤ 1 := by
  refine ⟨32, 5, 10, zeroAllowedInput 32 (by norm_num),
    ⟨oneHotBeam (0 : Fin 32), by simp⟩,
    by omega, by omega, by norm_num, by simp [zeroAllowedInput_def], by simp,
    isAchievableSecrecyRate_zero (by omega) (by omega) (by norm_num), ?_,
    outerBound_le_one (by omega) (by omega) (by norm_num)⟩
  rw [outerBound_def]
  refine div_pos ?_ (by positivity)
  have hsum : 0 < outerBoundTerm 32 10 0 +
      ∑ j ∈ Finset.Ico 1 5, outerBoundTerm 32 10 j := by
    have h0 : 0 < outerBoundTerm 32 10 0 := by
      rw [outerBoundTerm_def, beamRem_zero, beamCount_def, beamRem_zero]
      have hq : 0 < Real.qaryEntropyBase 2 (min ((32 : ℝ) / 2) 10 / 32) :=
        Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
      nlinarith
    have hrest : 0 ≤ ∑ j ∈ Finset.Ico 1 5, outerBoundTerm 32 10 j :=
      Finset.sum_nonneg fun j _ ↦ outerBoundTerm_nonneg (by omega) (by norm_num) j
    linarith
  have hsplit : Finset.range 5 = insert 0 (Finset.Ico 1 5) := by decide
  rw [hsplit, Finset.sum_insert (by decide)]
  exact hsum

end

end Papers.arxiv_2508_20980

end
