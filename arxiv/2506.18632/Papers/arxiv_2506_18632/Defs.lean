module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.PiSystem

/-!
# Core Definitions for the Hard-Core PCA and Envelope PCA

Foundational alphabets, local transition rules, Markov kernels, weak-convergence ergodicity,
graphical processes, spatial shifts, mirror symmetry, and modified boundary offsets for the
hard-core PCA $H_n$ and its envelope $\tilde{H}_n$. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ### Alphabets, Embeddings, and Knowledge Order -/

section Alphabets

/-- Three-valued alphabet `{0, 1, ?}` for the envelope PCA $\tilde{H}_n$. -/
inductive EnvelopeState : Type | zero | one | unknown deriving DecidableEq

instance instFintypeEnvelopeState : Fintype EnvelopeState where
  elems := {.zero, .one, .unknown}
  complete x := by cases x <;> simp
instance instInhabitedEnvelopeState : Inhabited EnvelopeState := ⟨.unknown⟩
instance instTopologicalSpaceEnvelopeState : TopologicalSpace EnvelopeState := ⊥
instance instDiscreteTopologyEnvelopeState : DiscreteTopology EnvelopeState := ⟨rfl⟩
instance instMeasurableSpaceEnvelopeState : MeasurableSpace EnvelopeState := ⊤
instance instMeasurableSingletonClassEnvelopeState : MeasurableSingletonClass EnvelopeState :=
  ⟨fun _ ↦ trivial⟩
instance instBorelSpaceEnvelopeState : BorelSpace EnvelopeState := ⟨borel_eq_top_of_discrete.symm⟩

/-- Discrete metric `0` vs `1` on `EnvelopeState`. -/
def envelopeDist (a b : EnvelopeState) : ℝ := if a = b then 0 else 1

instance instMetricSpaceEnvelopeState : MetricSpace EnvelopeState :=
  MetricSpace.ofDistTopology envelopeDist
    (fun a ↦ by simp [envelopeDist])
    (fun a b ↦ by by_cases h : a = b <;> simp [envelopeDist, h, eq_comm])
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num [envelopeDist])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        by_cases hxy : x = y
        · exact hxy ▸ hx
        · exfalso; have hdist : envelopeDist x y = 1 := ite_eq_right hxy; linarith⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun a b ↦ by by_cases h : a = b <;> simp [envelopeDist, h])

/-- Canonical embedding `Bool → EnvelopeState` for the binary hard-core PCA $H_n$ (`{0, 1}`). -/
def toEnvelope : Bool → EnvelopeState
  | false => .zero
  | true => .one

@[simp, grind =] theorem toEnvelope_false : toEnvelope false = .zero := by exact rfl
@[simp, grind =] theorem toEnvelope_true : toEnvelope true = .one := by exact rfl

/-- `toEnvelope` is injective. -/
theorem toEnvelope_injective : Function.Injective toEnvelope := by
  intro a b h; cases a <;> cases b <;> simp_all [toEnvelope]

@[simp] theorem toEnvelope_ne_unknown (b : Bool) : toEnvelope b ≠ .unknown := by
  cases b <;> simp

@[fun_prop] theorem measurable_toEnvelope : Measurable toEnvelope := measurable_of_countable _

/-- Local noise alphabet `{forceZero, forceOne, openSite}` driving the graphical coupling. -/
inductive LocalNoise : Type | forceZero | forceOne | openSite deriving DecidableEq

instance instTopologicalSpaceLocalNoise : TopologicalSpace LocalNoise := ⊥
instance instDiscreteTopologyLocalNoise : DiscreteTopology LocalNoise := ⟨rfl⟩
instance instFintypeLocalNoise : Fintype LocalNoise where
  elems := {.forceZero, .forceOne, .openSite}
  complete x := by cases x <;> simp
instance instInhabitedLocalNoise : Inhabited LocalNoise := ⟨.openSite⟩
instance instMeasurableSpaceLocalNoise : MeasurableSpace LocalNoise := ⊤
instance instMeasurableSingletonClassLocalNoise : MeasurableSingletonClass LocalNoise :=
  ⟨fun _ ↦ trivial⟩
instance instBorelSpaceLocalNoise : BorelSpace LocalNoise := ⟨borel_eq_top_of_discrete.symm⟩

/-- Site state on the $\mathbb{Z}^2$ percolation game board (`trap`, `target`, `openCell`). -/
inductive BoardCell : Type | trap | target | openCell deriving DecidableEq

instance instTopologicalSpaceBoardCell : TopologicalSpace BoardCell := ⊥
instance instDiscreteTopologyBoardCell : DiscreteTopology BoardCell := ⟨rfl⟩
instance instFintypeBoardCell : Fintype BoardCell where
  elems := {.trap, .target, .openCell}
  complete x := by cases x <;> simp
instance instInhabitedBoardCell : Inhabited BoardCell := ⟨.openCell⟩
instance instMeasurableSpaceBoardCell : MeasurableSpace BoardCell := ⊤
instance instMeasurableSingletonClassBoardCell : MeasurableSingletonClass BoardCell :=
  ⟨fun _ ↦ trivial⟩
instance instBorelSpaceBoardCell : BorelSpace BoardCell := ⟨borel_eq_top_of_discrete.symm⟩

/-- Knowledge partial order `a ≼ b` on `EnvelopeState`: `a = b` or `b = .unknown`. -/
def EnvelopeLe (a b : EnvelopeState) : Prop := a = b ∨ b = .unknown

/-- Scoped infix notation `≼` for `EnvelopeLe`. -/
scoped infix:50 " ≼ " => EnvelopeLe

@[simp, grind =] theorem envelopeLe_iff (a b : EnvelopeState) :
    EnvelopeLe a b ↔ a = b ∨ b = .unknown := Iff.rfl
theorem envelopeLe_refl (a : EnvelopeState) : a ≼ a := Or.inl rfl
theorem envelopeLe_top (a : EnvelopeState) : a ≼ .unknown := Or.inr rfl

/-- Transitivity of `EnvelopeLe`. -/
theorem envelopeLe_trans {a b c : EnvelopeState} (hab : a ≼ b) (hbc : b ≼ c) : a ≼ c := by
  rcases hbc with rfl | hc
  · exact hab
  · exact Or.inr hc

/-- Antisymmetry of `EnvelopeLe`. -/
theorem envelopeLe_antisymm {a b : EnvelopeState} (hab : a ≼ b) (hba : b ≼ a) : a = b := by
  rcases hab with rfl | hb
  · rfl
  · rcases hba with rfl | ha
    · rfl
    · exact ha.trans hb.symm

/-- If `a ≼ b` and `b ≠ .unknown`, then `a = b`. -/
theorem envelopeLe_ne_unknown_eq {a b : EnvelopeState} (hab : a ≼ b) (hb : b ≠ .unknown) :
    a = b := hab.resolve_right hb

theorem envelopeLe_zero_iff (a : EnvelopeState) : a ≼ .zero ↔ a = .zero := by
  simp [EnvelopeLe]
theorem envelopeLe_one_iff (a : EnvelopeState) : a ≼ .one ↔ a = .one := by
  simp [EnvelopeLe]

instance instPartialOrderEnvelopeState : PartialOrder EnvelopeState where
  le := EnvelopeLe
  le_refl := envelopeLe_refl
  le_trans _ _ _ := envelopeLe_trans
  le_antisymm _ _ := envelopeLe_antisymm

@[simp] theorem envelopeState_le_iff (a b : EnvelopeState) : a ≤ b ↔ a ≼ b := Iff.rfl

end Alphabets

/-! ### Noise Parameters and Local Transition Rules -/

section LocalRules

/-- Valid PCA noise parameters: `0 ≤ ε₀`, `0 ≤ ε₁`, and `ε₀ + ε₁ ≤ 1`. -/
def ValidNoiseParams (ε₀ ε₁ : ℝ) : Prop := 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ 1

@[simp, grind =] theorem validNoiseParams_iff (ε₀ ε₁ : ℝ) :
    ValidNoiseParams ε₀ ε₁ ↔ 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ 1 := Iff.rfl

/-- Open-site probability `r = 1 - ε₀ - ε₁`. -/
def rParam (ε₀ ε₁ : ℝ) : ℝ := 1 - ε₀ - ε₁

theorem rParam_def : rParam = fun ε₀ ε₁ : ℝ ↦ 1 - ε₀ - ε₁ := by exact rfl
theorem rParam_eq (ε₀ ε₁ : ℝ) : rParam ε₀ ε₁ = 1 - ε₀ - ε₁ := by exact rfl
theorem rParam_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) : 0 ≤ rParam ε₀ ε₁ := by
  rw [rParam_eq]; linarith [h.2.2]
theorem rParam_le_one {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) : rParam ε₀ ε₁ ≤ 1 := by
  rw [rParam_eq]; linarith [h.1, h.2.1]
theorem add_rParam (ε₀ ε₁ : ℝ) : ε₀ + ε₁ + rParam ε₀ ε₁ = 1 := by rw [rParam_eq]; ring

private def noiseWeight (ε₀ ε₁ : ℝ) : LocalNoise → ℝ≥0∞
  | .forceZero => ENNReal.ofReal ε₀
  | .forceOne => ENNReal.ofReal ε₁
  | .openSite => ENNReal.ofReal (rParam ε₀ ε₁)

private lemma sum_noiseWeight {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    ∑ u : LocalNoise, noiseWeight ε₀ ε₁ u = 1 := by
  have huniv : (Finset.univ : Finset LocalNoise) = {.forceZero, .forceOne, .openSite} := by
    ext u; cases u <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [noiseWeight]
  rw [← add_assoc, ← ENNReal.ofReal_add h.1 h.2.1,
    ← ENNReal.ofReal_add (add_nonneg h.1 h.2.1) (rParam_nonneg h)]
  simp [add_rParam]

/-- Single-site noise PMF with weights `ε₀`, `ε₁`, `rParam ε₀ ε₁`. -/
noncomputable def noisePMF (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) : PMF LocalNoise :=
  PMF.ofFintype (noiseWeight ε₀ ε₁) (sum_noiseWeight h)

theorem noisePMF_apply (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (u : LocalNoise) :
    noisePMF ε₀ ε₁ h u = match u with
      | .forceZero => ENNReal.ofReal ε₀
      | .forceOne => ENNReal.ofReal ε₁
      | .openSite => ENNReal.ofReal (rParam ε₀ ε₁) := by
  simp only [noisePMF, PMF.ofFintype_apply]; cases u <;> rfl

@[simp] theorem noisePMF_forceZero (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    noisePMF ε₀ ε₁ h .forceZero = ENNReal.ofReal ε₀ := noisePMF_apply ε₀ ε₁ h .forceZero
@[simp] theorem noisePMF_forceOne (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    noisePMF ε₀ ε₁ h .forceOne = ENNReal.ofReal ε₁ := noisePMF_apply ε₀ ε₁ h .forceOne
@[simp] theorem noisePMF_openSite (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    noisePMF ε₀ ε₁ h .openSite = ENNReal.ofReal (rParam ε₀ ε₁) := noisePMF_apply ε₀ ε₁ h .openSite

/-- Local update function for the envelope PCA $\tilde{H}_n$. -/
def envelopeLocalFn (n : ℕ) (w : Fin n → EnvelopeState) : LocalNoise → EnvelopeState
  | .forceZero => .zero
  | .forceOne => .one
  | .openSite =>
      if ∀ k, w k = .zero then .one else if ∃ k, w k = .one then .zero else .unknown

@[simp] theorem envelopeLocalFn_forceZero (n : ℕ) (w : Fin n → EnvelopeState) :
    envelopeLocalFn n w .forceZero = .zero := by exact rfl
@[simp] theorem envelopeLocalFn_forceOne (n : ℕ) (w : Fin n → EnvelopeState) :
    envelopeLocalFn n w .forceOne = .one := by exact rfl
@[simp] theorem envelopeLocalFn_openSite (n : ℕ) (w : Fin n → EnvelopeState) :
    envelopeLocalFn n w .openSite =
      if ∀ k, w k = .zero then .one else if ∃ k, w k = .one then .zero else .unknown := by
  exact rfl

/-- Monotonicity of `envelopeLocalFn` with respect to `≼`. -/
theorem envelopeLocalFn_mono {n : ℕ} {w₁ w₂ : Fin n → EnvelopeState}
    (hw : ∀ k, w₁ k ≼ w₂ k) (u : LocalNoise) :
    envelopeLocalFn n w₁ u ≼ envelopeLocalFn n w₂ u := by
  cases u with
  | forceZero => simp
  | forceOne => simp
  | openSite =>
    simp only [envelopeLocalFn_openSite]
    by_cases h0 : ∀ k, w₂ k = .zero
    · have hw1 : ∀ k, w₁ k = .zero := fun k ↦
        envelopeLe_ne_unknown_eq (h0 k ▸ hw k) (by simp)
      simp [h0, hw1]
    · by_cases h1 : ∃ k, w₂ k = .one
      · obtain ⟨k₀, hk₀⟩ := h1
        have hw1k₀ : w₁ k₀ = .one := envelopeLe_ne_unknown_eq (hk₀ ▸ hw k₀) (by simp)
        have hnot0 : ¬ ∀ k, w₁ k = .zero := fun hz ↦ by
          have := hz k₀; rw [hw1k₀] at this; simp at this
        have hex1 : ∃ k, w₁ k = .one := ⟨k₀, hw1k₀⟩
        have hex2 : ∃ k, w₂ k = .one := ⟨k₀, hk₀⟩
        simp [h0, hnot0, hex1, hex2]
      · simp [h0, h1]

/-- Permutation invariance of `envelopeLocalFn` under `Fin.rev`. -/
theorem envelopeLocalFn_comp_rev (n : ℕ) (w : Fin n → EnvelopeState) (u : LocalNoise) :
    envelopeLocalFn n (w ∘ Fin.rev) u = envelopeLocalFn n w u := by
  cases u with
  | forceZero => rfl
  | forceOne => rfl
  | openSite =>
    simp only [envelopeLocalFn_openSite, Function.comp_apply]
    have h0 : (∀ k, w (Fin.rev k) = .zero) ↔ (∀ k, w k = .zero) :=
      ⟨fun h k ↦ by simpa using h (Fin.rev k), fun h k ↦ h _⟩
    have h1 : (∃ k, w (Fin.rev k) = .one) ↔ (∃ k, w k = .one) :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.rev k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨Fin.rev k, by simpa using hk⟩⟩
    simp only [h0, h1]

/-- Local update function for the hard-core PCA $H_n$. -/
def hardCoreLocalFn (n : ℕ) (w : Fin n → Bool) : LocalNoise → Bool
  | .forceZero => false
  | .forceOne => true
  | .openSite => if ∃ k, w k = true then false else true

@[simp] theorem hardCoreLocalFn_forceZero (n : ℕ) (w : Fin n → Bool) :
    hardCoreLocalFn n w .forceZero = false := by exact rfl
@[simp] theorem hardCoreLocalFn_forceOne (n : ℕ) (w : Fin n → Bool) :
    hardCoreLocalFn n w .forceOne = true := by exact rfl
@[simp] theorem hardCoreLocalFn_openSite (n : ℕ) (w : Fin n → Bool) :
    hardCoreLocalFn n w .openSite = if ∃ k, w k = true then false else true := by exact rfl

/-- Embedding `hardCoreLocalFn` via `toEnvelope` equals `envelopeLocalFn` on `toEnvelope ∘ w`. -/
theorem toEnvelope_hardCoreLocalFn (n : ℕ) (w : Fin n → Bool) (u : LocalNoise) :
    toEnvelope (hardCoreLocalFn n w u) = envelopeLocalFn n (toEnvelope ∘ w) u := by
  cases u with
  | forceZero => rfl
  | forceOne => rfl
  | openSite =>
    simp only [hardCoreLocalFn_openSite, envelopeLocalFn_openSite, Function.comp_apply]
    by_cases h1 : ∃ k, w k = true
    · obtain ⟨k₀, hk₀⟩ := h1
      have hex : ∃ k, toEnvelope (w k) = .one := ⟨k₀, by simp [hk₀]⟩
      have hnot0 : ¬ ∀ k, toEnvelope (w k) = .zero := fun hz ↦ by
        have := hz k₀; simp [hk₀] at this
      have hex' : ∃ k, w k = true := ⟨k₀, hk₀⟩
      simp [hex', hex, hnot0]
    · have h0 : ∀ k, toEnvelope (w k) = .zero := fun k ↦ by
        cases hwk : w k
        · rfl
        · exfalso; exact h1 ⟨k, hwk⟩
      simp [h1, h0]

/-- Reversal invariance of `hardCoreLocalFn`. -/
theorem hardCoreLocalFn_comp_rev (n : ℕ) (w : Fin n → Bool) (u : LocalNoise) :
    hardCoreLocalFn n (w ∘ Fin.rev) u = hardCoreLocalFn n w u :=
  toEnvelope_injective <| by
    simpa only [toEnvelope_hardCoreLocalFn, Function.comp_assoc] using
      envelopeLocalFn_comp_rev n (toEnvelope ∘ w) u

/-- Single-site transition PMF for the envelope PCA $\tilde{H}_n$. -/
noncomputable def envelopeLocalPMF (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (w : Fin n → EnvelopeState) : PMF EnvelopeState :=
  PMF.map (envelopeLocalFn n w) (noisePMF ε₀ ε₁ h)

theorem envelopeLocalPMF_def (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    envelopeLocalPMF n ε₀ ε₁ h = fun w ↦ PMF.map (envelopeLocalFn n w) (noisePMF ε₀ ε₁ h) := by
  exact rfl

theorem envelopeLocalPMF_apply (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (w : Fin n → EnvelopeState) (a : EnvelopeState) :
    envelopeLocalPMF n ε₀ ε₁ h w a =
      ∑ u : LocalNoise, if a = envelopeLocalFn n w u then noisePMF ε₀ ε₁ h u else 0 := by
  rw [envelopeLocalPMF, PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) fun u hu ↦ absurd (Finset.mem_univ u) hu]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> rfl

private lemma sum_localNoise_ite (f : LocalNoise → ℝ≥0∞) :
    ∑ u : LocalNoise, f u = f .forceZero + f .forceOne + f .openSite := by
  have huniv : (Finset.univ : Finset LocalNoise) = {.forceZero, .forceOne, .openSite} := by
    ext u; cases u <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Envelope transition probabilities when all neighborhood cells equal `0`. -/
theorem envelopeLocal_all_zero {n : ℕ} {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {w : Fin n → EnvelopeState} (hw : ∀ k, w k = .zero) (a : EnvelopeState) :
    envelopeLocalPMF n ε₀ ε₁ h w a = match a with
      | .zero => ENNReal.ofReal ε₀ | .one => ENNReal.ofReal (1 - ε₀) | .unknown => 0 := by
  rw [envelopeLocalPMF_apply, sum_localNoise_ite]
  have hop : envelopeLocalFn n w .openSite = .one := by
    rw [envelopeLocalFn_openSite]; exact ite_eq_left hw
  have hr : ε₁ + rParam ε₀ ε₁ = 1 - ε₀ := by rw [rParam_eq]; ring
  cases a <;> simp only [envelopeLocalFn_forceZero, envelopeLocalFn_forceOne, hop, ↓reduceIte,
    noisePMF_forceZero, noisePMF_forceOne, noisePMF_openSite, reduceCtorEq, zero_add, add_zero]
  rw [← ENNReal.ofReal_add h.2.1 (rParam_nonneg h), hr]

/-- Envelope transition probabilities when at least one neighborhood cell equals `1`. -/
theorem envelopeLocal_exists_one {n : ℕ} {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {w : Fin n → EnvelopeState} (hw : ∃ k, w k = .one) (a : EnvelopeState) :
    envelopeLocalPMF n ε₀ ε₁ h w a = match a with
      | .zero => ENNReal.ofReal (1 - ε₁) | .one => ENNReal.ofReal ε₁ | .unknown => 0 := by
  obtain ⟨k₀, hk₀⟩ := hw
  have hnot0 : ¬ ∀ k, w k = .zero := fun hz ↦ by
    have := hz k₀; rw [hk₀] at this; simp at this
  have hop : envelopeLocalFn n w .openSite = .zero := by
    rw [envelopeLocalFn_openSite, ite_eq_right hnot0]; exact ite_eq_left ⟨k₀, hk₀⟩
  have hr : ε₀ + rParam ε₀ ε₁ = 1 - ε₁ := by rw [rParam_eq]; ring
  rw [envelopeLocalPMF_apply, sum_localNoise_ite]
  cases a <;> simp only [envelopeLocalFn_forceZero, envelopeLocalFn_forceOne, hop, ↓reduceIte,
    noisePMF_forceZero, noisePMF_forceOne, noisePMF_openSite, reduceCtorEq, zero_add, add_zero]
  rw [← ENNReal.ofReal_add h.1 (rParam_nonneg h), hr]

/-- Envelope transition probabilities when `w ∈ {0, ?}^n \ {(0, ..., 0)}`. -/
theorem envelopeLocal_unknown {n : ℕ} {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {w : Fin n → EnvelopeState} (hnot0 : ¬ ∀ k, w k = .zero) (hnot1 : ¬ ∃ k, w k = .one)
    (a : EnvelopeState) :
    envelopeLocalPMF n ε₀ ε₁ h w a = match a with
      | .zero => ENNReal.ofReal ε₀ | .one => ENNReal.ofReal ε₁
      | .unknown => ENNReal.ofReal (rParam ε₀ ε₁) := by
  have hop : envelopeLocalFn n w .openSite = .unknown := by
    simp only [envelopeLocalFn_openSite, hnot0, hnot1, ↓reduceIte]
  rw [envelopeLocalPMF_apply, sum_localNoise_ite]
  cases a <;> simp only [envelopeLocalFn_forceZero, envelopeLocalFn_forceOne, hop, ↓reduceIte,
    noisePMF_forceZero, noisePMF_forceOne, noisePMF_openSite, reduceCtorEq, zero_add, add_zero]

/-- Single-site transition PMF for the hard-core PCA $H_n$. -/
noncomputable def hardCoreLocalPMF (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (w : Fin n → Bool) : PMF Bool :=
  PMF.map (hardCoreLocalFn n w) (noisePMF ε₀ ε₁ h)

theorem hardCoreLocalPMF_def (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    hardCoreLocalPMF n ε₀ ε₁ h = fun w ↦ PMF.map (hardCoreLocalFn n w) (noisePMF ε₀ ε₁ h) := by
  exact rfl

theorem hardCoreLocalPMF_apply (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (w : Fin n → Bool) (a : Bool) :
    hardCoreLocalPMF n ε₀ ε₁ h w a =
      ∑ u : LocalNoise, if a = hardCoreLocalFn n w u then noisePMF ε₀ ε₁ h u else 0 := by
  rw [hardCoreLocalPMF, PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) fun u hu ↦ absurd (Finset.mem_univ u) hu]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> rfl

/-- Pushing forward `hardCoreLocalPMF` along `toEnvelope` yields `envelopeLocalPMF`. -/
theorem hardCoreLocalPMF_map_toEnvelope (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (w : Fin n → Bool) :
    PMF.map toEnvelope (hardCoreLocalPMF n ε₀ ε₁ h w) =
      envelopeLocalPMF n ε₀ ε₁ h (toEnvelope ∘ w) := by
  rw [hardCoreLocalPMF, envelopeLocalPMF, PMF.map_comp]
  exact congrArg (fun f ↦ PMF.map f (noisePMF ε₀ ε₁ h)) (funext (toEnvelope_hardCoreLocalFn n w))

/-- Hard-core transition probabilities when all neighborhood cells equal `false` (`0`). -/
theorem hardCoreLocal_all_false {n : ℕ} {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {w : Fin n → Bool} (hw : ∀ k, w k = false) (a : Bool) :
    hardCoreLocalPMF n ε₀ ε₁ h w a = match a with
      | false => ENNReal.ofReal ε₀ | true => ENNReal.ofReal (1 - ε₀) := by
  have hnot1 : ¬ ∃ k, w k = true := fun ⟨k, hk⟩ ↦ by
    have := hw k; rw [hk] at this; simp at this
  have hop : hardCoreLocalFn n w .openSite = true := by
    simp only [hardCoreLocalFn_openSite, hnot1, ↓reduceIte]
  have hr : ε₁ + rParam ε₀ ε₁ = 1 - ε₀ := by rw [rParam_eq]; ring
  rw [hardCoreLocalPMF_apply, sum_localNoise_ite]
  cases a <;> simp only [hardCoreLocalFn_forceZero, hardCoreLocalFn_forceOne, hop, ↓reduceIte,
    noisePMF_forceZero, noisePMF_forceOne, noisePMF_openSite, Bool.false_eq_true,
    Bool.true_eq_false, zero_add, add_zero]
  rw [← ENNReal.ofReal_add h.2.1 (rParam_nonneg h), hr]

/-- Hard-core transition probabilities when at least one neighborhood cell equals `true` (`1`). -/
theorem hardCoreLocal_exists_true {n : ℕ} {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {w : Fin n → Bool} (hw : ∃ k, w k = true) (a : Bool) :
    hardCoreLocalPMF n ε₀ ε₁ h w a = match a with
      | false => ENNReal.ofReal (1 - ε₁) | true => ENNReal.ofReal ε₁ := by
  have hop : hardCoreLocalFn n w .openSite = false := by
    simp only [hardCoreLocalFn_openSite, hw, ↓reduceIte]
  have hr : ε₀ + rParam ε₀ ε₁ = 1 - ε₁ := by rw [rParam_eq]; ring
  rw [hardCoreLocalPMF_apply, sum_localNoise_ite]
  cases a <;> simp only [hardCoreLocalFn_forceZero, hardCoreLocalFn_forceOne, hop, ↓reduceIte,
    noisePMF_forceZero, noisePMF_forceOne, noisePMF_openSite, Bool.false_eq_true,
    Bool.true_eq_false, zero_add, add_zero]
  rw [← ENNReal.ofReal_add h.1 (rParam_nonneg h), hr]

end LocalRules

/-! ### PCA Kernels and Ergodicity -/

section Kernels

/-- Forward neighborhood window `(x i, ..., x (i + n - 1))` of length `n` at site `i`. -/
def windowAt {A : Type*} (n : ℕ) (x : ℤ → A) (i : ℤ) : Fin n → A := fun k ↦ x (i + (k.1 : ℤ))

theorem windowAt_def {A : Type*} (n : ℕ) (x : ℤ → A) (i : ℤ) :
    windowAt n x i = fun k ↦ x (i + (k.1 : ℤ)) := by exact rfl
@[simp, grind =] theorem windowAt_apply {A : Type*} (n : ℕ) (x : ℤ → A) (i : ℤ) (k : Fin n) :
    windowAt n x i k = x (i + (k.1 : ℤ)) := by exact rfl

theorem windowAt_twoSidedShift {A : Type*} [TopologicalSpace A] (n : ℕ) (x : ℤ → A) (i : ℤ) :
    windowAt n (Dynamics.twoSidedShift A x) i = windowAt n x (i + 1) := by
  funext k; simp only [windowAt_apply, Dynamics.twoSidedShift_apply]; exact congrArg x (by omega)

theorem windowAt_twoSidedShift_zpow {A : Type*} [TopologicalSpace A] (n : ℕ) (c : ℤ)
    (x : ℤ → A) (i : ℤ) :
    windowAt n ((Dynamics.twoSidedShift A ^ c) x) i = windowAt n x (i + c) := by
  funext k; simp only [windowAt_apply, Dynamics.twoSidedShift_zpow_apply]
  exact congrArg x (by omega)

@[fun_prop] theorem measurable_windowAt {A : Type*} [MeasurableSpace A] (n : ℕ) (i : ℤ) :
    Measurable (fun x : ℤ → A ↦ windowAt n x i) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (i + (k.1 : ℤ))

@[fun_prop] theorem continuous_windowAt {A : Type*} [TopologicalSpace A] (n : ℕ) (i : ℤ) :
    Continuous (fun x : ℤ → A ↦ windowAt n x i) :=
  continuous_pi fun k ↦ continuous_apply (i + (k.1 : ℤ))

private theorem measurable_infinitePi_family {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (κ : ι → Ω₁ → Measure Ω₂) [∀ i ω₁, IsProbabilityMeasure (κ i ω₁)]
    (hκ : ∀ i (s : Set Ω₂), MeasurableSet s → Measurable (fun ω₁ ↦ κ i ω₁ s)) :
    Measurable (fun ω₁ ↦ Measure.infinitePi fun i ↦ κ i ω₁) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  have heq : (fun ω₁ ↦ Measure.infinitePi (fun i ↦ κ i ω₁) ((s : Set ι).pi t)) =
      fun ω₁ ↦ ∏ i ∈ s, κ i ω₁ (t i) := by
    ext ω₁; exact Measure.infinitePi_pi (fun i ↦ κ i ω₁) (fun i _ ↦ ht i)
  rw [heq]
  exact Finset.measurable_prod s fun i _ ↦ hκ i (t i) (ht i)

/-- One-step Markov kernel of the envelope PCA $\tilde{H}_n$ on `ℤ → EnvelopeState`. -/
noncomputable def envelopeKernel (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState) where
  toFun x := Measure.infinitePi fun i ↦ (envelopeLocalPMF n ε₀ ε₁ h (windowAt n x i)).toMeasure
  measurable' := measurable_infinitePi_family _ fun i s _ ↦
    (measurable_of_finite fun w ↦ (envelopeLocalPMF n ε₀ ε₁ h w).toMeasure s).comp
      (measurable_windowAt n i)

theorem envelopeKernel_apply (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x : ℤ → EnvelopeState) :
    envelopeKernel n ε₀ ε₁ h x =
      Measure.infinitePi fun i ↦ (envelopeLocalPMF n ε₀ ε₁ h (windowAt n x i)).toMeasure := by
  exact rfl

instance instIsMarkovKernelEnvelopeKernel (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    IsMarkovKernel (envelopeKernel n ε₀ ε₁ h) :=
  ⟨fun x ↦ by rw [envelopeKernel_apply]; infer_instance⟩

/-- One-step Markov kernel of the hard-core PCA $H_n$ on `ℤ → Bool`. -/
noncomputable def hardCoreKernel (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    Kernel (ℤ → Bool) (ℤ → Bool) where
  toFun x := Measure.infinitePi fun i ↦ (hardCoreLocalPMF n ε₀ ε₁ h (windowAt n x i)).toMeasure
  measurable' := measurable_infinitePi_family _ fun i s _ ↦
    (measurable_of_finite fun w ↦ (hardCoreLocalPMF n ε₀ ε₁ h w).toMeasure s).comp
      (measurable_windowAt n i)

theorem hardCoreKernel_apply (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x : ℤ → Bool) :
    hardCoreKernel n ε₀ ε₁ h x =
      Measure.infinitePi fun i ↦ (hardCoreLocalPMF n ε₀ ε₁ h (windowAt n x i)).toMeasure := by
  exact rfl

instance instIsMarkovKernelHardCoreKernel (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    IsMarkovKernel (hardCoreKernel n ε₀ ε₁ h) :=
  ⟨fun x ↦ by rw [hardCoreKernel_apply]; infer_instance⟩

/-- Pushing forward `hardCoreKernel` coordinatewise along `toEnvelope` yields `envelopeKernel`. -/
theorem hardCoreKernel_map_toEnvelope (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x : ℤ → Bool) :
    (hardCoreKernel n ε₀ ε₁ h x).map (fun y i ↦ toEnvelope (y i)) =
      envelopeKernel n ε₀ ε₁ h (fun i ↦ toEnvelope (x i)) := by
  rw [hardCoreKernel_apply, envelopeKernel_apply,
    Measure.infinitePi_map_pi
      (μ := fun i : ℤ ↦ (hardCoreLocalPMF n ε₀ ε₁ h (windowAt n x i)).toMeasure)
      (fun _ ↦ measurable_toEnvelope)]
  congr 1; funext i
  rw [PMF.toMeasure_map _ (hardCoreLocalPMF n ε₀ ε₁ h (windowAt n x i)) measurable_toEnvelope,
    hardCoreLocalPMF_map_toEnvelope]
  rfl

/-- Weak-convergence ergodicity of a PCA Markov kernel `κ` on `ℤ → A`. -/
def IsErgodicPCA {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℤ → A)] (κ : Kernel (ℤ → A) (ℤ → A)) [IsMarkovKernel κ] : Prop :=
  ∃! μ_inf : ProbabilityMeasure (ℤ → A), ∀ μ₀ : ProbabilityMeasure (ℤ → A),
    Tendsto (fun t : ℕ ↦
      ((κ ^ t : Kernel (ℤ → A) (ℤ → A)) ∘ₘ (μ₀ : Measure (ℤ → A))).toProbabilityMeasure)
      atTop (𝓝 μ_inf)

@[simp] theorem isErgodicPCA_iff {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℤ → A)] (κ : Kernel (ℤ → A) (ℤ → A)) [IsMarkovKernel κ] :
    IsErgodicPCA κ ↔
      ∃! μ_inf : ProbabilityMeasure (ℤ → A), ∀ μ₀ : ProbabilityMeasure (ℤ → A),
        Tendsto (fun t : ℕ ↦
          ((κ ^ t : Kernel (ℤ → A) (ℤ → A)) ∘ₘ (μ₀ : Measure (ℤ → A))).toProbabilityMeasure)
          atTop (𝓝 μ_inf) := Iff.rfl

/-- Uniform weak convergence to `μ_inf` on a Hausdorff space implies `IsErgodicPCA κ`. -/
theorem isErgodicPCA_of_limit_eq {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℤ → A)] [T2Space (ProbabilityMeasure (ℤ → A))]
    {κ : Kernel (ℤ → A) (ℤ → A)} [IsMarkovKernel κ] {μ_inf : ProbabilityMeasure (ℤ → A)}
    (hlim : ∀ μ₀ : ProbabilityMeasure (ℤ → A), Tendsto (fun t : ℕ ↦
      ((κ ^ t : Kernel (ℤ → A) (ℤ → A)) ∘ₘ (μ₀ : Measure (ℤ → A))).toProbabilityMeasure)
      atTop (𝓝 μ_inf)) :
    IsErgodicPCA κ :=
  ⟨μ_inf, hlim, fun _ hν ↦ tendsto_nhds_unique (hν μ_inf) (hlim μ_inf)⟩

/-- Any weak limit `μ_inf` of a continuous (Feller) PCA kernel `κ` is `κ`-invariant. -/
theorem isErgodicPCA_invariant_of_continuous {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℤ → A)] [T2Space (ProbabilityMeasure (ℤ → A))]
    {κ : Kernel (ℤ → A) (ℤ → A)} [IsMarkovKernel κ]
    (hcont : Continuous fun μ : ProbabilityMeasure (ℤ → A) ↦
      (κ ∘ₘ (μ : Measure (ℤ → A))).toProbabilityMeasure)
    {μ_inf : ProbabilityMeasure (ℤ → A)}
    (hlim : ∀ μ₀ : ProbabilityMeasure (ℤ → A), Tendsto (fun t : ℕ ↦
      ((κ ^ t : Kernel (ℤ → A) (ℤ → A)) ∘ₘ (μ₀ : Measure (ℤ → A))).toProbabilityMeasure)
      atTop (𝓝 μ_inf)) :
    κ ∘ₘ (μ_inf : Measure (ℤ → A)) = (μ_inf : Measure (ℤ → A)) := by
  let seq : ℕ → ProbabilityMeasure (ℤ → A) := fun t ↦
    ((κ ^ t : Kernel (ℤ → A) (ℤ → A)) ∘ₘ (μ_inf : Measure (ℤ → A))).toProbabilityMeasure
  have h1 : Tendsto (fun t ↦ seq (t + 1)) atTop (𝓝 μ_inf) :=
    (tendsto_add_atTop_iff_nat 1).2 (hlim μ_inf)
  have h2 : Tendsto (fun t ↦ (κ ∘ₘ (seq t : Measure (ℤ → A))).toProbabilityMeasure) atTop
      (𝓝 (κ ∘ₘ (μ_inf : Measure (ℤ → A))).toProbabilityMeasure) :=
    (hcont.tendsto μ_inf).comp (hlim μ_inf)
  have hstep : ∀ t : ℕ, (κ ∘ₘ (seq t : Measure (ℤ → A))).toProbabilityMeasure = seq (t + 1) := by
    intro t; apply Subtype.ext
    change κ ∘ₘ (((κ ^ t : Kernel (ℤ → A) (ℤ → A)) ∘ₘ
        (μ_inf : Measure (ℤ → A))).toProbabilityMeasure : Measure (ℤ → A)) =
      (κ ^ (t + 1) : Kernel (ℤ → A) (ℤ → A)) ∘ₘ (μ_inf : Measure (ℤ → A))
    rw [Measure.coe_toProbabilityMeasure]
    have hpow : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by
      have h1 : t + 1 = 1 + t := Nat.add_comm t 1
      rw [h1, Kernel.pow_add, pow_one]
    rw [hpow, Measure.comp_assoc]
  have heq : (κ ∘ₘ (μ_inf : Measure (ℤ → A))).toProbabilityMeasure = μ_inf :=
    tendsto_nhds_unique h2 (h1.congr fun t ↦ (hstep t).symm)
  exact congrArg (fun ν : ProbabilityMeasure (ℤ → A) ↦ (ν : Measure (ℤ → A))) heq

end Kernels

/-! ### Graphical Process, Spatial Shift, and Mirror Symmetry -/

section Graphical

/-- Single time slice of local noise variables indexed by `ℤ`. -/
abbrev NoiseLayer : Type := ℤ → LocalNoise

/-- Space-time noise grid indexed by discrete time `ℕ` and spatial site `ℤ`. -/
abbrev NoiseGrid : Type := ℕ → NoiseLayer

/-- Deterministic one-step update of the graphical envelope process given noise layer `u`. -/
def graphicalStep (n : ℕ) (x : ℤ → EnvelopeState) (u : NoiseLayer) : ℤ → EnvelopeState :=
  fun i ↦ envelopeLocalFn n (windowAt n x i) (u i)

theorem graphicalStep_def (n : ℕ) (x : ℤ → EnvelopeState) (u : NoiseLayer) :
    graphicalStep n x u = fun i ↦ envelopeLocalFn n (windowAt n x i) (u i) := by exact rfl
@[simp, grind =] theorem graphicalStep_apply (n : ℕ) (x : ℤ → EnvelopeState) (u : NoiseLayer)
    (i : ℤ) : graphicalStep n x u i = envelopeLocalFn n (windowAt n x i) (u i) := by exact rfl

/-- Monotonicity of `graphicalStep` in `x` for the knowledge order `≼`. -/
theorem graphicalStep_mono {n : ℕ} {x₁ x₂ : ℤ → EnvelopeState} (hx : ∀ i, x₁ i ≼ x₂ i)
    (u : NoiseLayer) (i : ℤ) : graphicalStep n x₁ u i ≼ graphicalStep n x₂ u i :=
  envelopeLocalFn_mono (fun _ ↦ hx _) (u i)

@[fun_prop] theorem measurable_graphicalStep (n : ℕ) :
    Measurable (fun p : (ℤ → EnvelopeState) × NoiseLayer ↦ graphicalStep n p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact (measurable_of_finite fun q : (Fin n → EnvelopeState) × LocalNoise ↦
    envelopeLocalFn n q.1 q.2).comp (((measurable_windowAt n i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- Graphical coupling trajectory of $\tilde{H}_n$ from `x₀` under noise grid `ω`. -/
def graphicalEnv (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) : ℕ → ℤ → EnvelopeState
  | 0 => x₀
  | t + 1 => graphicalStep n (graphicalEnv n x₀ ω t) (ω t)

theorem graphicalEnv_def (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) :
    graphicalEnv n x₀ ω = fun t ↦ Nat.rec x₀ (fun s acc ↦ graphicalStep n acc (ω s)) t := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [graphicalEnv, ih]
@[simp] theorem graphicalEnv_zero (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) :
    graphicalEnv n x₀ ω 0 = x₀ := by exact rfl
@[simp] theorem graphicalEnv_succ (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) (t : ℕ) :
    graphicalEnv n x₀ ω (t + 1) = graphicalStep n (graphicalEnv n x₀ ω t) (ω t) := by exact rfl

/-- Monotonicity of `graphicalEnv` in the initial configuration with respect to `≼`. -/
theorem graphicalEnv_mono {n : ℕ} {x₀ y₀ : ℤ → EnvelopeState} (hxy : ∀ i, x₀ i ≼ y₀ i)
    (ω : NoiseGrid) (t : ℕ) (i : ℤ) :
    graphicalEnv n x₀ ω t i ≼ graphicalEnv n y₀ ω t i := by
  induction t generalizing i with
  | zero => exact hxy i
  | succ t ih => exact graphicalStep_mono ih (ω t) i

/-- Every trajectory of `graphicalEnv` is bounded above in `≼` by the `?^ℤ` trajectory. -/
theorem graphicalEnv_le_allUnknown (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid)
    (t : ℕ) (i : ℤ) :
    graphicalEnv n x₀ ω t i ≼ graphicalEnv n (fun _ ↦ .unknown) ω t i :=
  graphicalEnv_mono (fun _ ↦ envelopeLe_top _) ω t i

@[fun_prop] theorem measurable_graphicalEnv (n : ℕ) (x₀ : ℤ → EnvelopeState) (t : ℕ) :
    Measurable (fun ω : NoiseGrid ↦ graphicalEnv n x₀ ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (measurable_graphicalStep n).comp (ih.prodMk (measurable_pi_apply t))

/-- Deterministic one-step update of the graphical hard-core PCA $H_n$. -/
def graphicalHardCoreStep (n : ℕ) (x : ℤ → Bool) (u : NoiseLayer) :
    ℤ → Bool := fun i ↦ hardCoreLocalFn n (windowAt n x i) (u i)

@[simp, grind =] theorem graphicalHardCoreStep_apply (n : ℕ) (x : ℤ → Bool)
    (u : NoiseLayer) (i : ℤ) :
    graphicalHardCoreStep n x u i = hardCoreLocalFn n (windowAt n x i) (u i) := by exact rfl

/-- Graphical coupling trajectory of $H_n$ from initial binary configuration `x₀`. -/
def graphicalHardCore (n : ℕ) (x₀ : ℤ → Bool) (ω : NoiseGrid) : ℕ → ℤ → Bool
  | 0 => x₀
  | t + 1 => graphicalHardCoreStep n (graphicalHardCore n x₀ ω t) (ω t)

@[simp] theorem graphicalHardCore_zero (n : ℕ) (x₀ : ℤ → Bool) (ω : NoiseGrid) :
    graphicalHardCore n x₀ ω 0 = x₀ := by exact rfl
@[simp] theorem graphicalHardCore_succ (n : ℕ) (x₀ : ℤ → Bool) (ω : NoiseGrid) (t : ℕ) :
    graphicalHardCore n x₀ ω (t + 1) =
      graphicalHardCoreStep n (graphicalHardCore n x₀ ω t) (ω t) := by exact rfl

/-- Embedding `graphicalHardCore` via `toEnvelope` yields `graphicalEnv`. -/
theorem toEnvelope_graphicalHardCore (n : ℕ) (x₀ : ℤ → Bool) (ω : NoiseGrid) (t : ℕ) :
    (fun i ↦ toEnvelope (graphicalHardCore n x₀ ω t i)) =
      graphicalEnv n (fun i ↦ toEnvelope (x₀ i)) ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [graphicalHardCore_succ, graphicalHardCoreStep_apply, graphicalEnv_succ,
      graphicalStep_apply, toEnvelope_hardCoreLocalFn]
    rw [← ih]; rfl

/-- Spatial translation of a noise grid by `c : ℤ`. -/
def shiftNoise (c : ℤ) (ω : NoiseGrid) : NoiseGrid := fun t i ↦ ω t (i + c)

theorem shiftNoise_def (c : ℤ) (ω : NoiseGrid) : shiftNoise c ω = fun t i ↦ ω t (i + c) := by
  exact rfl
@[simp, grind =] theorem shiftNoise_apply (c : ℤ) (ω : NoiseGrid) (t : ℕ) (i : ℤ) :
    shiftNoise c ω t i = ω t (i + c) := by exact rfl

/-- Spatial translation equivariance of `graphicalEnv`. -/
theorem graphicalEnv_shiftNoise (n : ℕ) (c : ℤ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid)
    (t : ℕ) (i : ℤ) :
    graphicalEnv n (fun j ↦ x₀ (j + c)) (shiftNoise c ω) t i =
      graphicalEnv n x₀ ω t (i + c) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [graphicalEnv_succ, graphicalStep_apply, shiftNoise_apply]
    congr 1; funext k; simp only [windowAt_apply]
    simpa only [add_assoc, add_comm (k.1 : ℤ) c] using ih (i + (k.1 : ℤ))

/-- Equivariance of `graphicalEnv` under integer powers of `Dynamics.twoSidedShift`. -/
theorem graphicalEnv_twoSidedShift_zpow (n : ℕ) (c : ℤ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid)
    (t : ℕ) :
    graphicalEnv n ((Dynamics.twoSidedShift EnvelopeState ^ c) x₀)
        (fun s ↦ (Dynamics.twoSidedShift LocalNoise ^ c) (ω s)) t =
      (Dynamics.twoSidedShift EnvelopeState ^ c) (graphicalEnv n x₀ ω t) := by
  have hx : (Dynamics.twoSidedShift EnvelopeState ^ c) x₀ = fun j ↦ x₀ (j + c) :=
    funext fun j ↦ Dynamics.twoSidedShift_zpow_apply c x₀ j
  have hω : (fun s ↦ (Dynamics.twoSidedShift LocalNoise ^ c) (ω s)) = shiftNoise c ω :=
    funext fun s ↦ funext fun j ↦ Dynamics.twoSidedShift_zpow_apply c (ω s) j
  rw [hx, hω]; funext i; rw [Dynamics.twoSidedShift_zpow_apply]
  exact graphicalEnv_shiftNoise n c x₀ ω t i

/-- Equivariance of `graphicalEnv` under `Dynamics.twoSidedShift`. -/
theorem graphicalEnv_twoSidedShift (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) (t : ℕ) :
    graphicalEnv n (Dynamics.twoSidedShift EnvelopeState x₀)
        (fun s ↦ Dynamics.twoSidedShift LocalNoise (ω s)) t =
      Dynamics.twoSidedShift EnvelopeState (graphicalEnv n x₀ ω t) := by
  simpa only [zpow_one] using graphicalEnv_twoSidedShift_zpow n 1 x₀ ω t

/-- Spatial mirror index `-i - (n - 1) * t` compensating the uncentered window `[i, i + n - 1]`. -/
def mirrorIdx (n t : ℕ) (i : ℤ) : ℤ := -i - ((n : ℤ) - 1) * (t : ℤ)

theorem mirrorIdx_def (n t : ℕ) : mirrorIdx n t = fun i : ℤ ↦ -i - ((n : ℤ) - 1) * (t : ℤ) := by
  exact rfl
@[simp, grind =] theorem mirrorIdx_apply (n t : ℕ) (i : ℤ) :
    mirrorIdx n t i = -i - ((n : ℤ) - 1) * (t : ℤ) := by exact rfl
theorem mirrorIdx_mirrorIdx (n t : ℕ) (i : ℤ) : mirrorIdx n t (mirrorIdx n t i) = i := by
  simp only [mirrorIdx_apply]; ring

/-- Reindexing equivalence on `ℤ` given by `mirrorIdx n t`. -/
def mirrorEquiv (n t : ℕ) : ℤ ≃ ℤ where
  toFun := mirrorIdx n t
  invFun := mirrorIdx n t
  left_inv := mirrorIdx_mirrorIdx n t
  right_inv := mirrorIdx_mirrorIdx n t

@[simp] theorem mirrorEquiv_apply (n t : ℕ) (i : ℤ) : mirrorEquiv n t i = mirrorIdx n t i := by
  exact rfl

/-- Time-`t` spatial mirror reflection of a bi-infinite configuration `x : ℤ → A`. -/
def mirrorConfig {A : Type*} (n t : ℕ) (x : ℤ → A) : ℤ → A := fun i ↦ x (mirrorIdx n t i)

theorem mirrorConfig_def {A : Type*} (n t : ℕ) (x : ℤ → A) :
    mirrorConfig n t x = fun i ↦ x (mirrorIdx n t i) := by exact rfl
@[simp, grind =] theorem mirrorConfig_apply {A : Type*} (n t : ℕ) (x : ℤ → A) (i : ℤ) :
    mirrorConfig n t x i = x (mirrorIdx n t i) := by exact rfl
@[simp] theorem mirrorConfig_involutive {A : Type*} (n t : ℕ) (x : ℤ → A) :
    mirrorConfig n t (mirrorConfig n t x) = x := by funext i; simp
@[simp] theorem mirrorConfig_const {A : Type*} (n t : ℕ) (a : A) :
    mirrorConfig n t (fun _ : ℤ ↦ a) = fun _ ↦ a := by exact rfl

@[fun_prop] theorem measurable_mirrorConfig {A : Type*} [MeasurableSpace A] (n t : ℕ) :
    Measurable (fun x : ℤ → A ↦ mirrorConfig n t x) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (mirrorIdx n t i)

/-- Time-indexed mirror reflection of a space-time noise grid `ω : NoiseGrid`. -/
def mirrorNoise (n : ℕ) (ω : NoiseGrid) : NoiseGrid := fun t ↦ mirrorConfig n (t + 1) (ω t)

theorem mirrorNoise_def (n : ℕ) (ω : NoiseGrid) :
    mirrorNoise n ω = fun t ↦ mirrorConfig n (t + 1) (ω t) := by exact rfl
@[simp, grind =] theorem mirrorNoise_apply (n : ℕ) (ω : NoiseGrid) (t : ℕ) (i : ℤ) :
    mirrorNoise n ω t i = ω t (mirrorIdx n (t + 1) i) := by exact rfl
@[simp] theorem mirrorNoise_involutive (n : ℕ) (ω : NoiseGrid) :
    mirrorNoise n (mirrorNoise n ω) = ω := by funext t i; simp

@[fun_prop] theorem measurable_mirrorNoise (n : ℕ) :
    Measurable (fun ω : NoiseGrid ↦ mirrorNoise n ω) :=
  measurable_pi_iff.mpr fun t ↦ (measurable_mirrorConfig n (t + 1)).comp (measurable_pi_apply t)

/-- One-step equivariance of `graphicalStep` under `mirrorConfig`. -/
theorem mirrorConfig_graphicalStep (n t : ℕ) (x : ℤ → EnvelopeState) (u : NoiseLayer) :
    mirrorConfig n (t + 1) (graphicalStep n x u) =
      graphicalStep n (mirrorConfig n t x) (mirrorConfig n (t + 1) u) := by
  funext i
  simp only [mirrorConfig_apply, graphicalStep_apply]
  rw [← envelopeLocalFn_comp_rev n (windowAt n (mirrorConfig n t x) i)]
  congr 1; funext k
  simp only [Function.comp_apply, windowAt_apply, mirrorConfig_apply, mirrorIdx_apply]
  have hrev : ((Fin.rev k : ℕ) : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by
    rw [Fin.val_rev]; have hk : k.1 < n := k.2; omega
  rw [hrev]; exact congrArg x (by push_cast; ring)

/-- Space-time equivariance of `graphicalEnv` under `mirrorConfig` and `mirrorNoise`. -/
theorem mirrorConfig_graphicalEnv (n : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) (t : ℕ) :
    mirrorConfig n t (graphicalEnv n x₀ ω t) =
      graphicalEnv n (mirrorConfig n 0 x₀) (mirrorNoise n ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [graphicalEnv_succ]; rw [mirrorConfig_graphicalStep, ih]; rfl

/-- Mirror symmetry of `graphicalEnv` starting from `fun _ ↦ .unknown`. -/
theorem mirrorConfig_graphicalEnv_allUnknown (n : ℕ) (ω : NoiseGrid) (t : ℕ) :
    mirrorConfig n t (graphicalEnv n (fun _ ↦ .unknown) ω t) =
      graphicalEnv n (fun _ ↦ .unknown) (mirrorNoise n ω) t := by
  simpa only [mirrorConfig_const] using mirrorConfig_graphicalEnv n (fun _ ↦ .unknown) ω t

end Graphical

/-! ### Modified Boundary Offsets and the Boundary Set `S₁` -/

section BoundaryOffsets

/-- Modified right-boundary offset $\tilde{j}_t - j_t$ for $n = 2$ given `(x_{-1}, x_0)`. -/
noncomputable def modOffset2 : EnvelopeState → EnvelopeState → ℝ
  | _, .one => 0
  | .zero, .zero => -(1 / 2 : ℝ)
  | _, _ => -1

@[simp] theorem modOffset2_one_right (x₁ : EnvelopeState) : modOffset2 x₁ .one = 0 := by
  cases x₁ <;> rfl
@[simp] theorem modOffset2_zero_zero : modOffset2 .zero .zero = -(1 / 2 : ℝ) := by exact rfl
@[simp] theorem modOffset2_one_zero : modOffset2 .one .zero = -1 := by exact rfl

theorem modOffset2_ge_neg_one (x₁ x₀ : EnvelopeState) : -1 ≤ modOffset2 x₁ x₀ := by
  cases x₁ <;> cases x₀ <;> norm_num [modOffset2]

theorem modOffset2_le_zero (x₁ x₀ : EnvelopeState) : modOffset2 x₁ x₀ ≤ 0 := by
  cases x₁ <;> cases x₀ <;> norm_num [modOffset2]

/-- Modified right-boundary offset $\tilde{j}_t - j_t$ for $n = 3$ given `(x_{-2}, x_{-1}, x_0)`. -/
def modOffset3 : EnvelopeState → EnvelopeState → EnvelopeState → ℤ
  | _, _, .one => 0
  | .one, .zero, .zero => -2
  | _, _, _ => -1

@[simp] theorem modOffset3_one_right (x₂ x₁ : EnvelopeState) : modOffset3 x₂ x₁ .one = 0 := by
  cases x₂ <;> cases x₁ <;> rfl
@[simp] theorem modOffset3_one_zero_zero : modOffset3 .one .zero .zero = -2 := by exact rfl
@[simp] theorem modOffset3_zero_zero_zero : modOffset3 .zero .zero .zero = -1 := by exact rfl
@[simp] theorem modOffset3_one_zero (x₂ : EnvelopeState) : modOffset3 x₂ .one .zero = -1 := by
  cases x₂ <;> rfl

theorem modOffset3_ge_neg_two (x₂ x₁ x₀ : EnvelopeState) : -2 ≤ modOffset3 x₂ x₁ x₀ := by
  cases x₂ <;> cases x₁ <;> cases x₀ <;> decide

theorem modOffset3_le_zero (x₂ x₁ x₀ : EnvelopeState) : modOffset3 x₂ x₁ x₀ ≤ 0 := by
  cases x₂ <;> cases x₁ <;> cases x₀ <;> decide

/-- Predicate defining the 14-element boundary class $S_1 \subseteq \{0, 1\}^4$ for $n = 3$. -/
def isInS1 (a : Fin 4 → Bool) : Prop := a 1 = true ∨ a 2 = true ∨ a 3 = true

instance instDecidablePredIsInS1 : DecidablePred isInS1 :=
  fun a ↦ inferInstanceAs (Decidable (a 1 = true ∨ a 2 = true ∨ a 3 = true))

@[simp, grind =] theorem isInS1_iff (a : Fin 4 → Bool) :
    isInS1 a ↔ a 1 = true ∨ a 2 = true ∨ a 3 = true := Iff.rfl

/-- Existential characterization of `isInS1` over nonzero indices of `Fin 4`. -/
theorem isInS1_iff_exists (a : Fin 4 → Bool) : isInS1 a ↔ ∃ k : Fin 4, k ≠ 0 ∧ a k = true := by
  rw [isInS1_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
  · rintro ⟨k, hk0, hk⟩; fin_cases k
    · exact absurd rfl hk0
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)

/-- The subset $S_1 \subseteq \{0, 1\}^4$ of right boundaries containing a `1` among their three
rightmost entries. -/
def S1Set : Set (Fin 4 → Bool) := {a | isInS1 a}

@[simp] theorem mem_S1Set (a : Fin 4 → Bool) : a ∈ S1Set ↔ isInS1 a := Iff.rfl

/-- Complement characterization for `S1Set`: outside `S1Set`, `a` is `(0,0,0,0)` or `(1,0,0,0)`. -/
theorem not_mem_S1Set_iff (a : Fin 4 → Bool) :
    a ∉ S1Set ↔ a = (fun _ ↦ false) ∨ a = ![true, false, false, false] := by
  rw [mem_S1Set, isInS1_iff]
  constructor
  · intro h; push Not at h; rcases h with ⟨h1, h2, h3⟩
    have ha1 : a 1 = false := Bool.eq_false_iff.mpr h1
    have ha2 : a 2 = false := Bool.eq_false_iff.mpr h2
    have ha3 : a 3 = false := Bool.eq_false_iff.mpr h3
    cases ha0 : a 0
    · left; funext k; fin_cases k <;> assumption
    · right; funext k; fin_cases k <;> simp [ha0, ha1, ha2, ha3]
  · rintro (rfl | rfl) <;> simp

/-- The boundary class $S_1$ has cardinality `14`. -/
theorem card_S1 : Fintype.card {a : Fin 4 → Bool // isInS1 a} = 14 := by decide

end BoundaryOffsets

end Papers.arxiv_2506_18632
