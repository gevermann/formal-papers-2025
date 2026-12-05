module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Song, Ziyuan Luo, Xiufeng Huang, Sheng
   Li, Renjie Wan, "Unified Steganography via Implicit Neural Representation", arXiv:2505.01749,
   https://arxiv.org/abs/2505.01749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Unified Steganography via Implicit Neural Representation (U-INR)

This module formalizes the mathematical objects introduced in Qi Song, Ziyuan Luo, Xiufeng Huang,
Sheng Li, and Renjie Wan, *"Unified Steganography via Implicit Neural Representation"*
(`arXiv:2505.01749`, Sections 3–5 and Appendix 7.1):

- **Binary stega masks** (`StegaMask`, Section 4.2, `main.tex:291-297`): binary indicators
  `M_e ∈ {0, 1}^N`, their complements `M̄_e`, elementwise parameter masking `W ⊙ M_e` (`applyMask`),
  and disjoint-support composition `W_fix ⊙ M_e + W_cover ⊙ M̄_e` (`composeWeights`, Eq. (8)).
- **Implicit Neural Representations** (`ImplicitNeuralRep`, Eq. (6), `main.tex:262-265`) and
  concrete multi-layer **SIREN networks** (`sirenParamCount`, `sirenForward`, Appendix 7.1,
  `main.tex:613`) parameterized by flat real weight vectors `Fin n → ℝ`.
- **Implicit consensus mechanism** (`Algorithm 1`, `main.tex:302-333`): descending magnitude
  sorting via `Tuple.sortDesc`, threshold order statistics (`magnitudeThreshold`,
  `signedThreshold`), the repaired non-strict mask (`consensusMask`), the literal
  strict-inequality mask (`consensusMaskStrict`), and the literal signed-value variant
  (`consensusMaskSignedStrict`).
- **MSE training loss, evaluation metrics, and magnitude-based pruning**:
  `mseLoss` (Eq. (9), `main.tex:363-366`, built directly on `Cslib.MachineLearning.empiricalRisk`),
  `vecMseLoss`, `rmse`, `psnr` (Section 5.1, `main.tex:464`), and `magnitudePrune` (Section 5.3,
  `main.tex:554-579`).
-/

public section

namespace Papers.arxiv_2505_01749

/-! ### Binary Stega Masks and Parameter Composition -/

/-- A binary stega mask `M_e ∈ {0, 1}^n` (`main.tex:294`) partitioning the `n` network weights
into secret-allocated indices (`bit i = true`) and cover-allocated indices (`bit i = false`). -/
@[ext]
structure StegaMask (n : ℕ) where
  /-- Indicator bit: `true` marks a parameter slot allocated to the secret representation. -/
  bit : Fin n → Bool
  deriving DecidableEq

/-- Canonical equivalence between `StegaMask n` and `Fin n → Bool`. -/
def StegaMask.equivFun (n : ℕ) : StegaMask n ≃ (Fin n → Bool) where
  toFun m := m.bit
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeStegaMask (n : ℕ) : Fintype (StegaMask n) :=
  Fintype.ofEquiv (Fin n → Bool) (StegaMask.equivFun n).symm

/-- Real `{0, 1}` indicator associated with a binary stega mask (`main.tex:323-325`). -/
def StegaMask.indicator {n : ℕ} (m : StegaMask n) (i : Fin n) : ℝ :=
  if m.bit i then 1 else 0

/-- Complement binary mask `M̄_e` (`main.tex:357-360`), flipping every coordinate bit. -/
def StegaMask.complement {n : ℕ} (m : StegaMask n) : StegaMask n :=
  ⟨fun i ↦ !(m.bit i)⟩

/-- Empty mask selecting no weights (`0` everywhere). -/
def StegaMask.empty (n : ℕ) : StegaMask n :=
  ⟨fun _ ↦ false⟩

/-- Full mask selecting all weights (`1` everywhere). -/
def StegaMask.full (n : ℕ) : StegaMask n :=
  ⟨fun _ ↦ true⟩

/-- Support of a stega mask as the finite set of secret-allocated parameter indices. -/
def StegaMask.support {n : ℕ} (m : StegaMask n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ m.bit i = true

/-- Canonical equivalence between `StegaMask n` and subsets `Finset (Fin n)` via `support`. -/
def StegaMask.equivFinset (n : ℕ) : StegaMask n ≃ Finset (Fin n) where
  toFun m := m.support
  invFun s := ⟨fun i ↦ decide (i ∈ s)⟩
  left_inv m := by
    ext i
    simp [StegaMask.support]
  right_inv s := by
    ext i
    simp [StegaMask.support]

/-- Fraction of total network weights allocated to the secret representation (`|M_e| / n`). -/
noncomputable def StegaMask.density {n : ℕ} (m : StegaMask n) : ℝ :=
  (m.support.card : ℝ) / (n : ℝ)

@[simp]
theorem StegaMask.equivFinset_apply {n : ℕ} (m : StegaMask n) :
    StegaMask.equivFinset n m = m.support := by rfl

@[simp]
theorem StegaMask.complement_bit {n : ℕ} (m : StegaMask n) (i : Fin n) :
    m.complement.bit i = !(m.bit i) := by rfl

@[simp]
theorem StegaMask.complement_complement {n : ℕ} (m : StegaMask n) :
    m.complement.complement = m := by
  ext i
  simp [StegaMask.complement]

@[simp]
theorem StegaMask.empty_bit {n : ℕ} (i : Fin n) : (StegaMask.empty n).bit i = false := by rfl

@[simp]
theorem StegaMask.full_bit {n : ℕ} (i : Fin n) : (StegaMask.full n).bit i = true := by rfl

@[simp]
theorem StegaMask.support_empty (n : ℕ) : (StegaMask.empty n).support = ∅ := by
  ext i
  simp [StegaMask.support]

@[simp]
theorem StegaMask.support_full (n : ℕ) : (StegaMask.full n).support = Finset.univ := by
  ext i
  simp [StegaMask.support]

/-- Membership in `m.support` holds iff `m.bit i = true`. -/
theorem StegaMask.mem_support_iff {n : ℕ} (m : StegaMask n) (i : Fin n) :
    i ∈ m.support ↔ m.bit i = true := by
  simp [StegaMask.support]

/-- Filter characterization of `m.support`. -/
theorem StegaMask.support_eq_filter {n : ℕ} (m : StegaMask n) :
    m.support = Finset.univ.filter fun i ↦ m.bit i = true := by rfl

/-- Support of the complement mask equals the `Finset` complement of `m.support`. -/
theorem StegaMask.support_complement {n : ℕ} (m : StegaMask n) :
    m.complement.support = m.supportᶜ := by
  ext i
  simp [StegaMask.support]

/-- Support sizes of a mask and its complement sum to the total weight count `n`. -/
theorem StegaMask.card_support_add_complement {n : ℕ} (m : StegaMask n) :
    m.support.card + m.complement.support.card = n := by
  rw [StegaMask.support_complement, Finset.card_add_card_compl, Fintype.card_fin]

/-- Value of `m.indicator i` when `m.bit i = true`. -/
theorem StegaMask.indicator_of_true {n : ℕ} {m : StegaMask n} {i : Fin n} (h : m.bit i = true) :
    m.indicator i = 1 := by
  simp [StegaMask.indicator, h]

/-- Value of `m.indicator i` when `m.bit i = false`. -/
theorem StegaMask.indicator_of_false {n : ℕ} {m : StegaMask n} {i : Fin n} (h : m.bit i = false) :
    m.indicator i = 0 := by
  simp [StegaMask.indicator, h]

/-- The indicator and complement indicator form a partition of unity. -/
theorem StegaMask.indicator_add_complement {n : ℕ} (m : StegaMask n) (i : Fin n) :
    m.indicator i + m.complement.indicator i = 1 := by
  cases h : m.bit i <;> simp [StegaMask.indicator, h]

/-- Indicator values are idempotent under multiplication. -/
theorem StegaMask.indicator_mul_self {n : ℕ} (m : StegaMask n) (i : Fin n) :
    m.indicator i * m.indicator i = m.indicator i := by
  cases h : m.bit i <;> simp [StegaMask.indicator, h]

/-- Indicator and complement indicator are pointwise orthogonal. -/
theorem StegaMask.indicator_mul_complement {n : ℕ} (m : StegaMask n) (i : Fin n) :
    m.indicator i * m.complement.indicator i = 0 := by
  cases h : m.bit i <;> simp [StegaMask.indicator, h]

/-- Elementwise Hadamard masking `W ⊙ M_e` (`main.tex:297, 347, 380`). -/
def applyMask {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) : Fin n → ℝ :=
  fun i ↦ w i * m.indicator i

/-- Disjoint-support stega weight composition `W_fix ⊙ M_e + W_cover ⊙ M̄_e` (Eq. (8),
`main.tex:357`), combining frozen secret weights on `M_e` with cover weights on `M̄_e`. -/
def composeWeights {n : ℕ} (wFix wCover : Fin n → ℝ) (m : StegaMask n) : Fin n → ℝ :=
  fun i ↦ applyMask wFix m i + applyMask wCover m.complement i

/-- Coordinate formula for `applyMask`. -/
theorem applyMask_eq_mul_indicator {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) (i : Fin n) :
    applyMask w m i = w i * m.indicator i := by rfl

/-- Coordinate formula for `composeWeights`. -/
theorem composeWeights_eq_add {n : ℕ} (wFix wCover : Fin n → ℝ) (m : StegaMask n) (i : Fin n) :
    composeWeights wFix wCover m i =
      applyMask wFix m i + applyMask wCover m.complement i := by rfl

/-- Evaluation of `applyMask` on an active secret coordinate. -/
theorem applyMask_of_true {n : ℕ} (w : Fin n → ℝ) {m : StegaMask n} {i : Fin n}
    (h : m.bit i = true) : applyMask w m i = w i := by
  simp [applyMask, StegaMask.indicator_of_true h]

/-- Evaluation of `applyMask` on an inactive coordinate. -/
theorem applyMask_of_false {n : ℕ} (w : Fin n → ℝ) {m : StegaMask n} {i : Fin n}
    (h : m.bit i = false) : applyMask w m i = 0 := by
  simp [applyMask, StegaMask.indicator_of_false h]

/-- Evaluation of `composeWeights` on a secret-mask coordinate recovers `wFix i`. -/
theorem composeWeights_of_true {n : ℕ} (wFix wCover : Fin n → ℝ) {m : StegaMask n} {i : Fin n}
    (h : m.bit i = true) : composeWeights wFix wCover m i = wFix i := by
  have hc : m.complement.bit i = false := by simp [h]
  simp [composeWeights, applyMask_of_true wFix h, applyMask_of_false wCover hc]

/-- Evaluation of `composeWeights` on a cover-mask coordinate recovers `wCover i`. -/
theorem composeWeights_of_false {n : ℕ} (wFix wCover : Fin n → ℝ) {m : StegaMask n} {i : Fin n}
    (h : m.bit i = false) : composeWeights wFix wCover m i = wCover i := by
  have hc : m.complement.bit i = true := by simp [h]
  simp [composeWeights, applyMask_of_false wFix h, applyMask_of_true wCover hc]

/-! ### Implicit Neural Representations and Concrete SIREN Networks -/

/-- General Implicit Neural Representation `N[W](u)` mapping a weight vector `W ∈ ℝ^n` and
input coordinate `u ∈ U` to a signal value `y ∈ Y` (Eq. (6), `main.tex:262-265`). -/
abbrev ImplicitNeuralRep (n : ℕ) (U Y : Type*) := (Fin n → ℝ) → U → Y

/-- Number of scalar parameters in a single affine layer `ℝ^{dIn} → ℝ^{dOut}` (matrix + bias). -/
@[expose]
def layerParamCount (dIn dOut : ℕ) : ℕ :=
  dOut * dIn + dOut

/-- Total number of scalar weights in a multi-layer SIREN / MLP architecture with input dimension
`dIn`, output dimension `dOut`, and hidden layer widths `widths` (`main.tex:613`). -/
@[expose]
def sirenParamCount (dIn dOut : ℕ) : List ℕ → ℕ
  | [] => layerParamCount dIn dOut
  | h :: hs => layerParamCount dIn h + sirenParamCount h dOut hs

/-- Weight-matrix entry index inside a flat layer parameter vector. -/
def layerWeightIndex {dIn dOut : ℕ} (j : Fin dOut) (k : Fin dIn) :
    Fin (layerParamCount dIn dOut) :=
  ⟨j.1 * dIn + k.1, by
    have h1 : j.1 * dIn + k.1 < (j.1 + 1) * dIn := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left k.2 _
    have h2 : (j.1 + 1) * dIn ≤ dOut * dIn := Nat.mul_le_mul_right dIn j.2
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ _)⟩

/-- Bias entry index inside a flat layer parameter vector. -/
def layerBiasIndex (dIn : ℕ) {dOut : ℕ} (j : Fin dOut) :
    Fin (layerParamCount dIn dOut) :=
  ⟨dOut * dIn + j.1, Nat.add_lt_add_left j.2 _⟩

/-- Numeric index of `layerWeightIndex j k`. -/
@[simp]
theorem layerWeightIndex_val {dIn dOut : ℕ} (j : Fin dOut) (k : Fin dIn) :
    (layerWeightIndex j k).1 = j.1 * dIn + k.1 := by rfl

/-- Numeric index of `layerBiasIndex dIn j`. -/
@[simp]
theorem layerBiasIndex_val (dIn : ℕ) {dOut : ℕ} (j : Fin dOut) :
    (layerBiasIndex dIn j).1 = dOut * dIn + j.1 := by rfl

/-- Affine map `x ↦ W x + b` evaluated from a flat parameter vector `w`. -/
def affineLayer (dIn dOut : ℕ) (w : Fin (layerParamCount dIn dOut) → ℝ)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun j ↦ (∑ k : Fin dIn, w (layerWeightIndex j k) * x k) + w (layerBiasIndex dIn j)

/-- Sinusoidal SIREN hidden layer `x ↦ sin(ω · (W x + b))` (`main.tex:613`, Sitzmann et al.
2020). -/
noncomputable def sirenLayer (dIn dOut : ℕ) (ω : ℝ) (w : Fin (layerParamCount dIn dOut) → ℝ)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun j ↦ Real.sin (ω * affineLayer dIn dOut w x j)

/-- Multi-layer SIREN implicit neural representation (`main.tex:266, 613`): first hidden layer
uses frequency `ω₀`, subsequent hidden layers use frequency `ω`, and the final output layer is
linear. -/
noncomputable def sirenForward (dIn dOut : ℕ) (ω₀ ω : ℝ) :
    (widths : List ℕ) → ImplicitNeuralRep (sirenParamCount dIn dOut widths)
      (Fin dIn → ℝ) (Fin dOut → ℝ)
  | [] => fun w x ↦ affineLayer dIn dOut w x
  | h :: hs => fun w x ↦
      let wHead : Fin (layerParamCount dIn h) → ℝ :=
        fun i ↦ w (Fin.castAdd (sirenParamCount h dOut hs) i)
      let wTail : Fin (sirenParamCount h dOut hs) → ℝ :=
        fun i ↦ w (Fin.natAdd (layerParamCount dIn h) i)
      sirenForward h dOut ω ω hs wTail (sirenLayer dIn h ω₀ wHead x)

/-- Evaluation of a zero-hidden-layer SIREN network reduces to a single affine layer. -/
@[simp]
theorem sirenForward_nil (dIn dOut : ℕ) (ω₀ ω : ℝ)
    (w : Fin (layerParamCount dIn dOut) → ℝ) (x : Fin dIn → ℝ) :
    sirenForward dIn dOut ω₀ ω [] w x = affineLayer dIn dOut w x := by rfl

/-- Evaluation of a multi-layer SIREN network composes the head sinusoidal layer with the tail
network. -/
theorem sirenForward_cons (dIn dOut h : ℕ) (ω₀ ω : ℝ) (hs : List ℕ)
    (w : Fin (sirenParamCount dIn dOut (h :: hs)) → ℝ) (x : Fin dIn → ℝ) :
    sirenForward dIn dOut ω₀ ω (h :: hs) w x =
      sirenForward h dOut ω ω hs
        (fun i ↦ w (Fin.natAdd (layerParamCount dIn h) i))
        (sirenLayer dIn h ω₀ (fun i ↦ w (Fin.castAdd (sirenParamCount h dOut hs) i)) x) := by rfl

/-- Coordinate formula for `affineLayer`. -/
theorem affineLayer_eq_sum_add_bias (dIn dOut : ℕ) (w : Fin (layerParamCount dIn dOut) → ℝ)
    (x : Fin dIn → ℝ) (j : Fin dOut) :
    affineLayer dIn dOut w x j =
      (∑ k : Fin dIn, w (layerWeightIndex j k) * x k) + w (layerBiasIndex dIn j) := by rfl

/-- Coordinate formula for `sirenLayer`. -/
theorem sirenLayer_eq_sin (dIn dOut : ℕ) (ω : ℝ) (w : Fin (layerParamCount dIn dOut) → ℝ)
    (x : Fin dIn → ℝ) (j : Fin dOut) :
    sirenLayer dIn dOut ω w x j = Real.sin (ω * affineLayer dIn dOut w x j) := by rfl

/-! ### Implicit Consensus Mechanism (Algorithm 1, `main.tex:302-333`) -/

/-- Target secret weight count `p = ⌊S · N⌋` (Algorithm 1, line 317). -/
noncomputable def stegaCount (ratio : ℝ) (n : ℕ) : ℕ :=
  ⌊ratio * (n : ℝ)⌋₊

/-- Entrywise absolute weight magnitude `i ↦ |w i|` (`main.tex:314`). -/
def absWeight {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ |w i|

/-- Weights sorted in descending order of absolute value (`main.tex:314`) via `Tuple.sortDesc`. -/
noncomputable def sortedAbsWeights {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  absWeight w ∘ Tuple.sortDesc (absWeight w)

/-- Magnitude threshold `t_S` given by the `p`-th largest absolute weight value (`1 ≤ p ≤ n`,
1-indexed; Algorithm 1, line 318). -/
noncomputable def magnitudeThreshold {n : ℕ} (w : Fin n → ℝ) (p : ℕ)
    (hp : 1 ≤ p) (hpn : p ≤ n) : ℝ :=
  sortedAbsWeights w ⟨p - 1, by omega⟩

/-- Literal signed weight value of the `p`-th largest-magnitude weight (`main.tex:318`), retained
to formalize the sign-sensitivity discrepancy noted in `README.md`. -/
noncomputable def signedThreshold {n : ℕ} (w : Fin n → ℝ) (p : ℕ)
    (hp : 1 ≤ p) (hpn : p ≤ n) : ℝ :=
  w (Tuple.sortDesc (absWeight w) ⟨p - 1, by omega⟩)

/-- Repaired non-strict implicit-consensus mask for explicit count `p`: marks weight `i` iff
`|w i| ≥ magnitudeThreshold w p` when `1 ≤ p ≤ n`, empty when `p = 0`, and full when `n < p`. -/
noncomputable def consensusMaskOfCount {n : ℕ} (w : Fin n → ℝ) (p : ℕ) : StegaMask n :=
  if h : 1 ≤ p ∧ p ≤ n then
    ⟨fun i ↦ decide (magnitudeThreshold w p h.1 h.2 ≤ |w i|)⟩
  else if n < p then
    StegaMask.full n
  else
    StegaMask.empty n

/-- Repaired non-strict Algorithm 1 stega mask `M_e` for stega ratio `S`. -/
noncomputable def consensusMask {n : ℕ} (w : Fin n → ℝ) (ratio : ℝ) : StegaMask n :=
  consensusMaskOfCount w (stegaCount ratio n)

/-- Literal strict-inequality (`|w i| > t_S`) Algorithm 1 mask for explicit count `p`
(`main.tex:322`), using absolute-value threshold `magnitudeThreshold`. -/
noncomputable def consensusMaskStrictOfCount {n : ℕ} (w : Fin n → ℝ) (p : ℕ) : StegaMask n :=
  if h : 1 ≤ p ∧ p ≤ n then
    ⟨fun i ↦ decide (magnitudeThreshold w p h.1 h.2 < |w i|)⟩
  else if n < p then
    StegaMask.full n
  else
    StegaMask.empty n

/-- Literal strict-inequality Algorithm 1 stega mask for stega ratio `S` (`main.tex:322`). -/
noncomputable def consensusMaskStrict {n : ℕ} (w : Fin n → ℝ) (ratio : ℝ) : StegaMask n :=
  consensusMaskStrictOfCount w (stegaCount ratio n)

/-- Literal signed-threshold strict-inequality variant of Algorithm 1 (`main.tex:318, 322`),
comparing `|w i| > w_{π(p-1)}`. -/
noncomputable def consensusMaskSignedStrictOfCount {n : ℕ} (w : Fin n → ℝ) (p : ℕ) :
    StegaMask n :=
  if h : 1 ≤ p ∧ p ≤ n then
    ⟨fun i ↦ decide (signedThreshold w p h.1 h.2 < |w i|)⟩
  else if n < p then
    StegaMask.full n
  else
    StegaMask.empty n

/-- Literal signed-threshold strict-inequality Algorithm 1 mask for stega ratio `S`. -/
noncomputable def consensusMaskSignedStrict {n : ℕ} (w : Fin n → ℝ) (ratio : ℝ) : StegaMask n :=
  consensusMaskSignedStrictOfCount w (stegaCount ratio n)

/-- Key-driven implicit consensus mask `M_e = Alg1(I(N, k_e), S)` (`main.tex:307-330`). -/
noncomputable def keyConsensusMask {Key : Type*} {n : ℕ}
    (init : Key → Fin n → ℝ) (key : Key) (ratio : ℝ) : StegaMask n :=
  consensusMask (init key) ratio

/-- Key-driven literal strict-inequality implicit consensus mask (`main.tex:307-330`). -/
noncomputable def keyConsensusMaskStrict {Key : Type*} {n : ℕ}
    (init : Key → Fin n → ℝ) (key : Key) (ratio : ℝ) : StegaMask n :=
  consensusMaskStrict (init key) ratio

/-- Formula for `stegaCount`. -/
theorem stegaCount_eq_floor (ratio : ℝ) (n : ℕ) :
    stegaCount ratio n = ⌊ratio * (n : ℝ)⌋₊ := by rfl

/-- Evaluation of `absWeight`. -/
theorem absWeight_eq_abs {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    absWeight w i = |w i| := by rfl

/-- Sorting identity for `sortedAbsWeights`. -/
theorem sortedAbsWeights_eq_comp {n : ℕ} (w : Fin n → ℝ) :
    sortedAbsWeights w = absWeight w ∘ Tuple.sortDesc (absWeight w) := by rfl

/-- Evaluation of `magnitudeThreshold`. -/
theorem magnitudeThreshold_eq_sorted {n : ℕ} (w : Fin n → ℝ) (p : ℕ)
    (hp : 1 ≤ p) (hpn : p ≤ n) :
    magnitudeThreshold w p hp hpn = sortedAbsWeights w ⟨p - 1, by omega⟩ := by rfl

/-- Evaluation of `signedThreshold`. -/
theorem signedThreshold_eq_apply {n : ℕ} (w : Fin n → ℝ) (p : ℕ)
    (hp : 1 ≤ p) (hpn : p ≤ n) :
    signedThreshold w p hp hpn = w (Tuple.sortDesc (absWeight w) ⟨p - 1, by omega⟩) := by rfl

/-- Reduction of `consensusMask` to `consensusMaskOfCount`. -/
theorem consensusMask_eq_ofCount {n : ℕ} (w : Fin n → ℝ) (ratio : ℝ) :
    consensusMask w ratio = consensusMaskOfCount w (stegaCount ratio n) := by rfl

/-- Reduction of `consensusMaskStrict` to `consensusMaskStrictOfCount`. -/
theorem consensusMaskStrict_eq_ofCount {n : ℕ} (w : Fin n → ℝ) (ratio : ℝ) :
    consensusMaskStrict w ratio = consensusMaskStrictOfCount w (stegaCount ratio n) := by rfl

/-- Reduction of `consensusMaskSignedStrict` to `consensusMaskSignedStrictOfCount`. -/
theorem consensusMaskSignedStrict_eq_ofCount {n : ℕ} (w : Fin n → ℝ) (ratio : ℝ) :
    consensusMaskSignedStrict w ratio =
      consensusMaskSignedStrictOfCount w (stegaCount ratio n) := by rfl

/-- Reduction of `keyConsensusMask` to `consensusMask`. -/
theorem keyConsensusMask_eq_consensusMask {Key : Type*} {n : ℕ}
    (init : Key → Fin n → ℝ) (key : Key) (ratio : ℝ) :
    keyConsensusMask init key ratio = consensusMask (init key) ratio := by rfl

/-- `consensusMaskOfCount` at `p = 0` is the empty mask. -/
@[simp]
theorem consensusMaskOfCount_zero {n : ℕ} (w : Fin n → ℝ) :
    consensusMaskOfCount w 0 = StegaMask.empty n := by
  simp [consensusMaskOfCount]

/-- `consensusMaskOfCount` for `n < p` is the full mask. -/
theorem consensusMaskOfCount_of_gt {n : ℕ} (w : Fin n → ℝ) {p : ℕ} (h : n < p) :
    consensusMaskOfCount w p = StegaMask.full n := by
  have hnot : ¬ (1 ≤ p ∧ p ≤ n) := by omega
  simp [consensusMaskOfCount, hnot, h]

/-- `consensusMaskStrictOfCount` at `p = 0` is the empty mask. -/
@[simp]
theorem consensusMaskStrictOfCount_zero {n : ℕ} (w : Fin n → ℝ) :
    consensusMaskStrictOfCount w 0 = StegaMask.empty n := by
  simp [consensusMaskStrictOfCount]

/-- Bit characterization of `consensusMaskOfCount` for `1 ≤ p ≤ n`. -/
theorem consensusMaskOfCount_bit_eq_true_iff {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin n) :
    (consensusMaskOfCount w p).bit i = true ↔ magnitudeThreshold w p hp hpn ≤ |w i| := by
  have h : 1 ≤ p ∧ p ≤ n := ⟨hp, hpn⟩
  simp [consensusMaskOfCount, h]

/-- Bit characterization of `consensusMaskStrictOfCount` for `1 ≤ p ≤ n`. -/
theorem consensusMaskStrictOfCount_bit_eq_true_iff {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin n) :
    (consensusMaskStrictOfCount w p).bit i = true ↔ magnitudeThreshold w p hp hpn < |w i| := by
  have h : 1 ≤ p ∧ p ≤ n := ⟨hp, hpn⟩
  simp [consensusMaskStrictOfCount, h]

/-- Bit characterization of `consensusMaskSignedStrictOfCount` for `1 ≤ p ≤ n`. -/
theorem consensusMaskSignedStrictOfCount_bit_eq_true_iff {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin n) :
    (consensusMaskSignedStrictOfCount w p).bit i = true ↔ signedThreshold w p hp hpn < |w i| := by
  have h : 1 ≤ p ∧ p ≤ n := ⟨hp, hpn⟩
  simp [consensusMaskSignedStrictOfCount, h]

/-- Bounds on `stegaCount` when `ratio ≤ 1`: `stegaCount ratio n ≤ n`. -/
theorem stegaCount_le {ratio : ℝ} {n : ℕ} (h1 : ratio ≤ 1) :
    stegaCount ratio n ≤ n := by
  unfold stegaCount
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- Monotonicity of `stegaCount` in the stega ratio. -/
@[gcongr]
theorem stegaCount_mono {r₁ r₂ : ℝ} {n : ℕ} (h : r₁ ≤ r₂) :
    stegaCount r₁ n ≤ stegaCount r₂ n := by
  unfold stegaCount
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

/-! ### U-INR Secret/Stega Evaluation, MSE Loss, Metrics, and Magnitude Pruning -/

/-- Secret representation evaluation `N[W ⊙ M_e](u)` (Eqs. (7) and (11), `main.tex:347, 380`). -/
def secretEval {n : ℕ} {U Y : Type*} (net : ImplicitNeuralRep n U Y)
    (w : Fin n → ℝ) (m : StegaMask n) (u : U) : Y :=
  net (applyMask w m) u

/-- Stega representation evaluation `N[W_fix ⊙ M_e + W_cover ⊙ M̄_e](u)` (Eqs. (8) and (10),
`main.tex:357, 374`). -/
def stegaEval {n : ℕ} {U Y : Type*} (net : ImplicitNeuralRep n U Y)
    (wFix wCover : Fin n → ℝ) (m : StegaMask n) (u : U) : Y :=
  net (composeWeights wFix wCover m) u

/-- Evaluation identity for `secretEval`. -/
theorem secretEval_eq {n : ℕ} {U Y : Type*} (net : ImplicitNeuralRep n U Y)
    (w : Fin n → ℝ) (m : StegaMask n) (u : U) :
    secretEval net w m u = net (applyMask w m) u := by rfl

/-- Evaluation identity for `stegaEval`. -/
theorem stegaEval_eq {n : ℕ} {U Y : Type*} (net : ImplicitNeuralRep n U Y)
    (wFix wCover : Fin n → ℝ) (m : StegaMask n) (u : U) :
    stegaEval net wFix wCover m u = net (composeWeights wFix wCover m) u := by rfl

/-- Scalar Mean Squared Error loss `L = (1 / m) ∑_i (y_gt^(i) - N[W](u^(i)))^2` (Eq. (9),
`main.tex:363-366`), defined directly via upstream `Cslib.MachineLearning.empiricalRisk`. -/
noncomputable def mseLoss {n m : ℕ} {U : Type*} (net : ImplicitNeuralRep n U ℝ)
    (samples : Fin m → U × ℝ) (w : Fin n → ℝ) : ℝ :=
  Cslib.MachineLearning.empiricalRisk (fun w s ↦ (s.2 - net w s.1) ^ 2) samples w

/-- Multi-channel Mean Squared Error loss for vector-valued INRs (`Fin d → ℝ`, e.g., RGB images
or videos, `main.tex:266, 364`). -/
noncomputable def vecMseLoss {n m d : ℕ} {U : Type*} (net : ImplicitNeuralRep n U (Fin d → ℝ))
    (samples : Fin m → U × (Fin d → ℝ)) (w : Fin n → ℝ) : ℝ :=
  Cslib.MachineLearning.empiricalRisk
    (fun w s ↦ (∑ j : Fin d, (s.2 j - net w s.1 j) ^ 2) / (d : ℝ)) samples w

/-- Empirical-risk expansion for `mseLoss`. -/
theorem mseLoss_eq_empiricalRisk {n m : ℕ} {U : Type*} (net : ImplicitNeuralRep n U ℝ)
    (samples : Fin m → U × ℝ) (w : Fin n → ℝ) :
    mseLoss net samples w =
      Cslib.MachineLearning.empiricalRisk (fun w s ↦ (s.2 - net w s.1) ^ 2) samples w := by rfl

/-- Empirical-risk expansion for `vecMseLoss`. -/
theorem vecMseLoss_eq_empiricalRisk {n m d : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U (Fin d → ℝ))
    (samples : Fin m → U × (Fin d → ℝ)) (w : Fin n → ℝ) :
    vecMseLoss net samples w =
      Cslib.MachineLearning.empiricalRisk
        (fun w s ↦ (∑ j : Fin d, (s.2 j - net w s.1 j) ^ 2) / (d : ℝ)) samples w := by rfl

/-- Root Mean Squared Error `RMSE = √MSE` (`main.tex:464`). -/
noncomputable def rmse (mse : ℝ) : ℝ :=
  Real.sqrt mse

/-- Peak Signal-to-Noise Ratio `PSNR = 10 log₁₀(peak² / MSE)` in dB (`main.tex:464`). -/
noncomputable def psnr (peak mse : ℝ) : ℝ :=
  10 * Real.logb 10 (peak ^ 2 / mse)

/-- Formula for `rmse`. -/
theorem rmse_eq_sqrt (mse : ℝ) : rmse mse = Real.sqrt mse := by rfl

/-- Formula for `psnr`. -/
theorem psnr_eq_logb (peak mse : ℝ) : psnr peak mse = 10 * Real.logb 10 (peak ^ 2 / mse) := by
  rfl

/-- Weights sorted in ascending order of absolute value for bottom-`q` magnitude pruning
(Section 5.3, `main.tex:555-579`). -/
noncomputable def sortedAscAbsWeights {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  absWeight w ∘ Tuple.sort (absWeight w)

/-- Number of weights targeted by a pruning ratio `ρ`: `q = ⌊ρ · n⌋` (`main.tex:555`). -/
noncomputable def pruneCount (ρ : ℝ) (n : ℕ) : ℕ :=
  ⌊ρ * (n : ℝ)⌋₊

/-- Magnitude pruning threshold given by the `q`-th smallest weight magnitude (`1 ≤ q ≤ n`). -/
noncomputable def pruningThreshold {n : ℕ} (w : Fin n → ℝ) (q : ℕ)
    (hq : 1 ≤ q) (hqn : q ≤ n) : ℝ :=
  sortedAscAbsWeights w ⟨q - 1, by omega⟩

/-- Magnitude-based pruning operator zeroing all weights with `|w i| ≤ pruningThreshold w q`
(`1 ≤ q ≤ n`), leaving `w` unchanged when `q = 0`, and zeroing all weights when `n < q`
(Section 5.3, `main.tex:555-579`). -/
noncomputable def magnitudePruneOfCount {n : ℕ} (w : Fin n → ℝ) (q : ℕ) : Fin n → ℝ :=
  if h : 1 ≤ q ∧ q ≤ n then
    fun i ↦ if |w i| ≤ pruningThreshold w q h.1 h.2 then 0 else w i
  else if n < q then
    fun _ ↦ 0
  else
    w

/-- Ratio-parameterized magnitude-based pruning operator (`main.tex:555-579`). -/
noncomputable def magnitudePrune {n : ℕ} (w : Fin n → ℝ) (ρ : ℝ) : Fin n → ℝ :=
  magnitudePruneOfCount w (pruneCount ρ n)

/-- Formula for `sortedAscAbsWeights`. -/
theorem sortedAscAbsWeights_eq_comp {n : ℕ} (w : Fin n → ℝ) :
    sortedAscAbsWeights w = absWeight w ∘ Tuple.sort (absWeight w) := by rfl

/-- Formula for `pruneCount`. -/
theorem pruneCount_eq_floor (ρ : ℝ) (n : ℕ) : pruneCount ρ n = ⌊ρ * (n : ℝ)⌋₊ := by rfl

/-- Formula for `pruningThreshold`. -/
theorem pruningThreshold_eq_sorted {n : ℕ} (w : Fin n → ℝ) (q : ℕ)
    (hq : 1 ≤ q) (hqn : q ≤ n) :
    pruningThreshold w q hq hqn = sortedAscAbsWeights w ⟨q - 1, by omega⟩ := by rfl

/-- Reduction of `magnitudePrune` to `magnitudePruneOfCount`. -/
theorem magnitudePrune_eq_ofCount {n : ℕ} (w : Fin n → ℝ) (ρ : ℝ) :
    magnitudePrune w ρ = magnitudePruneOfCount w (pruneCount ρ n) := by rfl

/-- Zero-count magnitude pruning is the identity. -/
@[simp]
theorem magnitudePruneOfCount_zero {n : ℕ} (w : Fin n → ℝ) :
    magnitudePruneOfCount w 0 = w := by
  simp [magnitudePruneOfCount]

/-- Evaluation of `magnitudePruneOfCount` on a weight strictly exceeding the pruning threshold. -/
theorem magnitudePruneOfCount_of_gt {n : ℕ} (w : Fin n → ℝ) {q : ℕ}
    (hq : 1 ≤ q) (hqn : q ≤ n) {i : Fin n} (hgt : pruningThreshold w q hq hqn < |w i|) :
    magnitudePruneOfCount w q i = w i := by
  have h : 1 ≤ q ∧ q ≤ n := ⟨hq, hqn⟩
  have hnot : ¬ |w i| ≤ pruningThreshold w q hq hqn := not_le_of_gt hgt
  simp [magnitudePruneOfCount, h, hnot]

/-- Evaluation of `magnitudePruneOfCount` on a weight at or below the pruning threshold. -/
theorem magnitudePruneOfCount_of_le {n : ℕ} (w : Fin n → ℝ) {q : ℕ}
    (hq : 1 ≤ q) (hqn : q ≤ n) {i : Fin n} (hle : |w i| ≤ pruningThreshold w q hq hqn) :
    magnitudePruneOfCount w q i = 0 := by
  have h : 1 ≤ q ∧ q ≤ n := ⟨hq, hqn⟩
  simp [magnitudePruneOfCount, h, hle]

end Papers.arxiv_2505_01749
