module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Memristive Neural Networks: Feedforward ANNs, Memristors, and Crossbar Arrays

This module formalizes the standing notation, feedforward artificial neural network (ANN)
equations, flux-controlled memristor models, and memristive crossbar array dynamics of Heidema,
van Waarde, and Besselink (`arXiv:2507.15324v1`, Sections I and II.A--II.C).

## Main declarations

- `Papers.arxiv_2507_15324.IsEvenOnInterval`,
  `Papers.arxiv_2507_15324.IsOddOnIntervalClosed`,
  `Papers.arxiv_2507_15324.IsOddOnInterval`,
  `Papers.arxiv_2507_15324.strictMono_iff_mul_sub_pos`,
  `Papers.arxiv_2507_15324.strictMonoOn_iff_mul_sub_pos`: interval reflection symmetry
  predicates on `[a, b]` and strict monotonicity characterizations.
- `Papers.arxiv_2507_15324.IsActivationFunction`,
  `Papers.arxiv_2507_15324.applyActivation`,
  `Papers.arxiv_2507_15324.annActivity`,
  `Papers.arxiv_2507_15324.annEval`: feedforward ANN architecture and standing activation
  hypothesis.
- `Papers.arxiv_2507_15324.annMLPSpec`,
  `Papers.arxiv_2507_15324.annMLPSpec_width`,
  `Papers.arxiv_2507_15324.annMLPSpec_activation`,
  `Papers.arxiv_2507_15324.annActivity_eq_mlpSpec_evalPrefix_of_lt`,
  `Papers.arxiv_2507_15324.annActivity_castSucc_eq_mlpSpec_evalPrefix`,
  `Papers.arxiv_2507_15324.annEval_eq_applyActivation_mlpSpec_realizeWeights`:
  canonical `TauCeti.Neuromanifold.MLPSpec` bridge and prefix/evaluation equivalence theorems.
- `Papers.arxiv_2507_15324.IsFluxControlledMemristor`,
  `Papers.arxiv_2507_15324.memductance`,
  `Papers.arxiv_2507_15324.IsFluxControlledMemristor.continuous_memductance`,
  `Papers.arxiv_2507_15324.IsBoundedMonotoneMemductance`: flux-controlled memristors,
  continuous memductance, and regularity hypotheses.
- `Papers.arxiv_2507_15324.memductanceMatrix`,
  `Papers.arxiv_2507_15324.IsSwitchMatrix`,
  `Papers.arxiv_2507_15324.crossbarFluxTrajectory`,
  `Papers.arxiv_2507_15324.crossbarRowCurrent`: memristive crossbar arrays with switches and
  Kirchhoff laws.

## Source correspondence

- `Introduction/introduction.tex` (Notation, lines 52--66): interval even/odd predicates, strict
  monotonicity characterization, and Lipschitz continuity.
- `ANNs/Feed-forward.tex` (`\label{eqn: neuron eqns}`, lines 5--17): feedforward ANN evaluation
  and activation hypothesis.
- `Memristors/Memristors.tex` (`\label{eqn:flux controlled}`, lines 9--46):
  flux-controlled memristor model and memductance bounds.
- `Memristors/crossbar_arrays.tex` (`\label{eqn: crossbar array}`, lines 42--115): crossbar
  array equations.

## Formalization notes

See `Papers/arxiv_2507_15324/Inference.lean` and `Papers/arxiv_2507_15324/README.md`
(`## Formalization Notes`) regarding closed-midpoint (`IsOddOnIntervalClosed`) versus
open-midpoint (`IsOddOnInterval`) oddness of the block signal at its jump discontinuities.
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix NNReal Topology

/-! ### Section I: Notation and Interval Symmetry Predicates -/

section Notation

/-- Even symmetry of a function `f : ℝ → α` on `[a, b]` around the midpoint `(a + b) / 2`:
`f x = f (a + b - x)` for all `x ∈ [a, (a + b) / 2]`. -/
def IsEvenOnInterval {α : Type*} (f : ℝ → α) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a ((a + b) / 2), f x = f (a + b - x)

theorem isEvenOnInterval_def {α : Type*} (f : ℝ → α) (a b : ℝ) :
    IsEvenOnInterval f a b = ∀ x ∈ Icc a ((a + b) / 2), f x = f (a + b - x) := by rfl

@[simp]
theorem isEvenOnInterval_iff {α : Type*} {f : ℝ → α} {a b : ℝ} :
    IsEvenOnInterval f a b ↔ ∀ x ∈ Icc a ((a + b) / 2), f x = f (a + b - x) := by rfl

theorem IsEvenOnInterval.eq_of_mem_Icc {α : Type*} {f : ℝ → α} {a b : ℝ}
    (hf : IsEvenOnInterval f a b) {x : ℝ} (hx : x ∈ Icc a b) :
    f (a + b - x) = f x := by
  rcases le_total x ((a + b) / 2) with hle | hge
  · exact (hf x ⟨hx.1, hle⟩).symm
  · have hsymm : a + b - x ∈ Icc a ((a + b) / 2) := ⟨by linarith [hx.2], by linarith⟩
    have h := hf (a + b - x) hsymm
    have hsub : a + b - (a + b - x) = x := by ring
    rwa [hsub] at h

theorem IsEvenOnInterval.left_eq_right {α : Type*} {f : ℝ → α} {a b : ℝ}
    (hf : IsEvenOnInterval f a b) (hab : a ≤ b) :
    f a = f b := by
  have h := hf a ⟨le_rfl, by linarith⟩
  have hsub : a + b - a = b := by ring
  rwa [hsub] at h

/-- Closed-midpoint odd symmetry of `f : ℝ → α` on `[a, b]`:
`f x = -f (a + b - x)` for all `x ∈ [a, (a + b) / 2]`. -/
def IsOddOnIntervalClosed {α : Type*} [Neg α] (f : ℝ → α) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a ((a + b) / 2), f x = -f (a + b - x)

theorem isOddOnIntervalClosed_def {α : Type*} [Neg α] (f : ℝ → α) (a b : ℝ) :
    IsOddOnIntervalClosed f a b = ∀ x ∈ Icc a ((a + b) / 2), f x = -f (a + b - x) := by rfl

@[simp]
theorem isOddOnIntervalClosed_iff {α : Type*} [Neg α] {f : ℝ → α} {a b : ℝ} :
    IsOddOnIntervalClosed f a b ↔ ∀ x ∈ Icc a ((a + b) / 2), f x = -f (a + b - x) := by rfl

/-- Open-midpoint odd symmetry of `f : ℝ → α` on `[a, b]`:
`f x = -f (a + b - x)` for all `x ∈ [a, (a + b) / 2)`, allowing jump discontinuities at the
self-paired midpoint `(a + b) / 2`. -/
def IsOddOnInterval {α : Type*} [Neg α] (f : ℝ → α) (a b : ℝ) : Prop :=
  ∀ x ∈ Ico a ((a + b) / 2), f x = -f (a + b - x)

theorem isOddOnInterval_def {α : Type*} [Neg α] (f : ℝ → α) (a b : ℝ) :
    IsOddOnInterval f a b = ∀ x ∈ Ico a ((a + b) / 2), f x = -f (a + b - x) := by rfl

@[simp]
theorem isOddOnInterval_iff {α : Type*} [Neg α] {f : ℝ → α} {a b : ℝ} :
    IsOddOnInterval f a b ↔ ∀ x ∈ Ico a ((a + b) / 2), f x = -f (a + b - x) := by rfl

theorem IsOddOnIntervalClosed.isOddOnInterval {α : Type*} [Neg α] {f : ℝ → α} {a b : ℝ}
    (hf : IsOddOnIntervalClosed f a b) : IsOddOnInterval f a b :=
  fun x hx ↦ hf x ⟨hx.1, hx.2.le⟩

theorem IsOddOnIntervalClosed.midpoint_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsOddOnIntervalClosed f a b) : f ((a + b) / 2) = 0 := by
  have h := hf ((a + b) / 2) ⟨by linarith, le_rfl⟩
  have hsub : a + b - (a + b) / 2 = (a + b) / 2 := by ring
  rw [hsub] at h
  linarith

/-- Equivalence between the strict monotonicity condition `(g x - g y) * (x - y) > 0` for distinct
`x, y ∈ ℝ` and `StrictMono g`. -/
theorem strictMono_iff_mul_sub_pos {g : ℝ → ℝ} :
    (∀ x y : ℝ, x ≠ y → 0 < (g x - g y) * (x - y)) ↔ StrictMono g := by
  refine ⟨fun h x y hxy ↦ ?_, fun hg x y hne ↦ ?_⟩
  · have hpos := h y x hxy.ne'
    have hdx : 0 < y - x := sub_pos.mpr hxy
    have hdy : 0 < g y - g x := pos_of_mul_pos_left hpos hdx.le
    exact sub_pos.mp hdy
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hg hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (hg hgt)) (sub_pos.mpr hgt)

/-- Equivalence between the strict monotonicity condition `(g x - g y) * (x - y) > 0` for distinct
`x, y ∈ s` and `StrictMonoOn g s`. -/
theorem strictMonoOn_iff_mul_sub_pos {g : ℝ → ℝ} {s : Set ℝ} :
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (g x - g y) * (x - y)) ↔ StrictMonoOn g s := by
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun hg x hx y hy hne ↦ ?_⟩
  · have hpos := h y hy x hx hxy.ne'
    have hdx : 0 < y - x := sub_pos.mpr hxy
    have hdy : 0 < g y - g x := pos_of_mul_pos_left hpos hdx.le
    exact sub_pos.mp hdy
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hg hx hy hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (hg hy hx hgt)) (sub_pos.mpr hgt)

/-- Non-degenerate positive witness for `IsEvenOnInterval`: `x ↦ x ^ 2` is even on `[-1, 1]`. -/
theorem isEvenOnInterval_sq_neg_one_one : IsEvenOnInterval (fun x : ℝ ↦ x ^ 2) (-1) 1 :=
  isEvenOnInterval_iff.mpr fun x _ ↦ by ring

/-- Non-degenerate negative witness for `IsEvenOnInterval`: `x ↦ x` is not even on `[-1, 1]`. -/
theorem not_isEvenOnInterval_id_neg_one_one : ¬ IsEvenOnInterval (fun x : ℝ ↦ x) (-1) 1 := by
  intro hev
  have h := hev.left_eq_right (by norm_num)
  norm_num at h

end Notation

/-! ### Section II-A: Feedforward Artificial Neural Networks -/

section FeedForwardANN

/-- Standing activation hypothesis: `σ : ℝ → ℝ` is `C¹`, odd, strictly increasing, and
`η`-Lipschitz continuous with `0 < η`. -/
def IsActivationFunction (σ : ℝ → ℝ) (η : ℝ) : Prop :=
  ContDiff ℝ 1 σ ∧ Function.Odd σ ∧ StrictMono σ ∧ 0 < η ∧
    ∀ x y : ℝ, |σ x - σ y| ≤ η * |x - y|

theorem isActivationFunction_def (σ : ℝ → ℝ) (η : ℝ) :
    IsActivationFunction σ η =
      (ContDiff ℝ 1 σ ∧ Function.Odd σ ∧ StrictMono σ ∧ 0 < η ∧
        ∀ x y : ℝ, |σ x - σ y| ≤ η * |x - y|) := by rfl

@[simp]
theorem isActivationFunction_iff {σ : ℝ → ℝ} {η : ℝ} :
    IsActivationFunction σ η ↔
      ContDiff ℝ 1 σ ∧ Function.Odd σ ∧ StrictMono σ ∧ 0 < η ∧
        ∀ x y : ℝ, |σ x - σ y| ≤ η * |x - y| := by rfl

namespace IsActivationFunction

variable {σ : ℝ → ℝ} {η : ℝ}

theorem contDiff (h : IsActivationFunction σ η) : ContDiff ℝ 1 σ := h.1

theorem continuous (h : IsActivationFunction σ η) : Continuous σ := h.1.continuous

theorem odd (h : IsActivationFunction σ η) : Function.Odd σ := h.2.1

theorem strictMono (h : IsActivationFunction σ η) : StrictMono σ := h.2.2.1

theorem monotone (h : IsActivationFunction σ η) : Monotone σ := h.strictMono.monotone

theorem eta_pos (h : IsActivationFunction σ η) : 0 < η := h.2.2.2.1

theorem abs_sub_le (h : IsActivationFunction σ η) (x y : ℝ) :
    |σ x - σ y| ≤ η * |x - y| := h.2.2.2.2 x y

theorem lipschitzWith (h : IsActivationFunction σ η) : LipschitzWith η.toNNReal σ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal η h.eta_pos.le, Real.dist_eq, Real.dist_eq]
  exact h.abs_sub_le x y

theorem map_zero (h : IsActivationFunction σ η) : σ 0 = 0 := by
  have h0 := h.odd 0
  simp only [neg_zero] at h0
  linarith

theorem pos_iff (h : IsActivationFunction σ η) {x : ℝ} : 0 < σ x ↔ 0 < x := by
  nth_rw 1 [← h.map_zero]
  exact h.strictMono.lt_iff_lt

theorem neg_iff (h : IsActivationFunction σ η) {x : ℝ} : σ x < 0 ↔ x < 0 := by
  nth_rw 1 [← h.map_zero]
  exact h.strictMono.lt_iff_lt

theorem nonneg_iff (h : IsActivationFunction σ η) {x : ℝ} : 0 ≤ σ x ↔ 0 ≤ x := by
  nth_rw 1 [← h.map_zero]
  exact h.strictMono.le_iff_le

theorem eq_zero_iff (h : IsActivationFunction σ η) {x : ℝ} : σ x = 0 ↔ x = 0 := by
  nth_rw 1 [← h.map_zero]
  exact h.strictMono.injective.eq_iff

theorem sign_eq (h : IsActivationFunction σ η) (x : ℝ) : Real.sign (σ x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (h.neg_iff.mpr hx)]
  · rw [h.map_zero]
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (h.pos_iff.mpr hx)]

theorem abs_apply (h : IsActivationFunction σ η) (x : ℝ) : |σ x| = σ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (h.nonneg_iff.mpr hx)]
  · have hneg : σ x ≤ 0 := by
      rw [← h.map_zero]
      exact h.monotone hx
    rw [abs_of_nonpos hneg, abs_of_nonpos hx, h.odd x]

theorem abs_le (h : IsActivationFunction σ η) (x : ℝ) : |σ x| ≤ η * |x| := by
  simpa [h.map_zero] using h.abs_sub_le x 0

end IsActivationFunction

/-- Element-wise application `σ^ℓ : ℝ^m → ℝ^m` of a scalar activation function `σ : ℝ → ℝ`. -/
abbrev applyActivation (σ : ℝ → ℝ) {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  NeuralNetwork.multidimAct σ v

theorem applyActivation_def (σ : ℝ → ℝ) {m : ℕ} (v : Fin m → ℝ) :
    applyActivation σ v = fun i ↦ σ (v i) := by rfl

@[simp]
theorem applyActivation_apply (σ : ℝ → ℝ) {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    applyActivation σ v i = σ (v i) := by rfl

@[simp]
theorem applyActivation_zero {σ : ℝ → ℝ} (h0 : σ 0 = 0) {m : ℕ} :
    applyActivation σ (0 : Fin m → ℝ) = 0 := by
  ext i
  simp [h0]

/-- Neuron layer activities `a^0, …, a^L` of a `(L + 1)`-layer feedforward ANN with layer widths
`n : Fin (L + 1) → ℕ`, weight matrices `M`, and input `u_hat : Fin (n 0) → ℝ`. -/
def annActivity {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) : ∀ κ : Fin (L + 1), Fin (n κ) → ℝ :=
  Fin.induction u_hat fun ℓ prev ↦ applyActivation σ ((M ℓ) *ᵥ prev)

@[simp]
theorem annActivity_zero {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) :
    annActivity σ M u_hat 0 = u_hat := by
  exact Fin.induction_zero _ _

@[simp]
theorem annActivity_succ {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) (ℓ : Fin L) :
    annActivity σ M u_hat ℓ.succ =
      applyActivation σ ((M ℓ) *ᵥ annActivity σ M u_hat ℓ.castSucc) := by
  exact Fin.induction_succ _ _ ℓ

/-- Input-output map `h(u_hat) = a^L` of a feedforward ANN. -/
def annEval {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) : Fin (n (Fin.last L)) → ℝ :=
  annActivity σ M u_hat (Fin.last L)

theorem annEval_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) :
    annEval σ M u_hat = annActivity σ M u_hat (Fin.last L) := by rfl

@[simp]
theorem annEval_apply {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) (k : Fin (n (Fin.last L))) :
    annEval σ M u_hat k = annActivity σ M u_hat (Fin.last L) k := by rfl

/-- Canonical `TauCeti.Neuromanifold.MLPSpec` with layer widths `n` and constant hidden
activation `σ`; note `MLPSpec` leaves the output layer linear while `annEval` applies `σ`. -/
@[expose] def annMLPSpec {L : ℕ} (n : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := n
  activation := fun _ ↦ σ

theorem annMLPSpec_width {L : ℕ} (n : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    (annMLPSpec n σ).width = n := by rfl

theorem annMLPSpec_activation {L : ℕ} (n : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (j : Fin (L - 1)) :
    (annMLPSpec n σ).activation j = σ := by rfl

/-- On all layers strictly below the output layer (`κ.val < L`), `annActivity` agrees with the
zero-bias prefix evaluation of `annMLPSpec n σ`. -/
theorem annActivity_eq_mlpSpec_evalPrefix_of_lt {L : ℕ} {n : Fin (L + 1) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) (κ : Fin (L + 1)) (hκ : κ.val < L) :
    annActivity σ M u_hat κ =
      (annMLPSpec n σ).evalPrefix ((annMLPSpec n σ).zeroBias M) u_hat κ := by
  induction κ using Fin.induction with
  | zero =>
    rw [annActivity_zero]
    exact (TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero
      (annMLPSpec n σ) ((annMLPSpec n σ).zeroBias M) u_hat).symm
  | succ ℓ ih =>
    have hℓ : (ℓ.castSucc : Fin (L + 1)).val < L := by
      simp only [Fin.val_castSucc]
      simp only [Fin.val_succ] at hκ
      omega
    have ih' := ih hℓ
    have hact := TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt (annMLPSpec n σ) ℓ
      (by simpa [Fin.val_succ] using hκ)
    have hzb := TauCeti.Neuromanifold.MLPSpec.zeroBias_apply (annMLPSpec n σ) M ℓ
    rw [annActivity_succ]
    refine Eq.trans ?_ (TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
      (annMLPSpec n σ) ((annMLPSpec n σ).zeroBias M) u_hat ℓ).symm
    ext j
    dsimp only [annMLPSpec] at ih' hact hzb ⊢
    rw [applyActivation_apply, ih', hact, hzb]
    dsimp only
    exact congrArg σ (add_zero _).symm

/-- On every layer `i.castSucc` before the output layer of a positive-depth `(L + 1)`-layer ANN,
`annActivity` coincides with `(annMLPSpec n σ).evalPrefix`. -/
theorem annActivity_castSucc_eq_mlpSpec_evalPrefix {L : ℕ} {n : Fin (L + 2) → ℕ} (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin (L + 1), Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) (i : Fin (L + 1)) :
    annActivity σ M u_hat i.castSucc =
      (annMLPSpec n σ).evalPrefix ((annMLPSpec n σ).zeroBias M) u_hat i.castSucc :=
  annActivity_eq_mlpSpec_evalPrefix_of_lt σ M u_hat i.castSucc i.isLt

/-- For a positive-depth ANN, `annEval` equals `applyActivation σ` composed with the bias-free
realization `(annMLPSpec n σ).realizeWeights` (which leaves the final layer linear). -/
theorem annEval_eq_applyActivation_mlpSpec_realizeWeights {L : ℕ} {n : Fin (L + 2) → ℕ}
    (σ : ℝ → ℝ)
    (M : ∀ ℓ : Fin (L + 1), Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u_hat : Fin (n 0) → ℝ) :
    annEval σ M u_hat = applyActivation σ ((annMLPSpec n σ).realizeWeights M u_hat) := by
  rw [annEval_def]
  change annActivity σ M u_hat (Fin.last L).succ = _
  rw [annActivity_succ, annActivity_castSucc_eq_mlpSpec_evalPrefix]
  exact congrArg (applyActivation σ)
    (TauCeti.Neuromanifold.MLPSpec.realizeWeights_succ (annMLPSpec n σ) M u_hat).symm

end FeedForwardANN

/-! ### Section II-B: Flux-Controlled Memristors -/

section Memristors

/-- Memductance `W(φ) = dg(φ)/dφ` of a flux-controlled memristor `q = g(φ)`. -/
noncomputable def memductance (g : ℝ → ℝ) (φ : ℝ) : ℝ :=
  deriv g φ

theorem memductance_def (g : ℝ → ℝ) (φ : ℝ) :
    memductance g φ = deriv g φ := by rfl

@[simp]
theorem memductance_eq_deriv (g : ℝ → ℝ) (φ : ℝ) :
    memductance g φ = deriv g φ := by rfl

/-- Standing hypothesis on the flux-charge constitutive relation `q = g(φ)`: `g` is continuously
differentiable and has strictly positive derivative `W(φ) = g'(φ) > 0` everywhere. -/
def IsFluxControlledMemristor (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ∀ φ : ℝ, 0 < deriv g φ

theorem isFluxControlledMemristor_def (g : ℝ → ℝ) :
    IsFluxControlledMemristor g = (ContDiff ℝ 1 g ∧ ∀ φ : ℝ, 0 < deriv g φ) := by rfl

@[simp]
theorem isFluxControlledMemristor_iff {g : ℝ → ℝ} :
    IsFluxControlledMemristor g ↔ ContDiff ℝ 1 g ∧ ∀ φ : ℝ, 0 < deriv g φ := by rfl

namespace IsFluxControlledMemristor

variable {g : ℝ → ℝ}

theorem contDiff (hg : IsFluxControlledMemristor g) : ContDiff ℝ 1 g := hg.1

theorem differentiable (hg : IsFluxControlledMemristor g) :
    Differentiable ℝ g := hg.1.differentiable one_ne_zero

theorem hasDerivAt (hg : IsFluxControlledMemristor g) (φ : ℝ) :
    HasDerivAt g (memductance g φ) φ := by
  exact (hg.differentiable φ).hasDerivAt

/-- Continuity of the memductance `W = dg/dφ` for a `C¹` flux-controlled memristor. -/
theorem continuous_memductance (hg : IsFluxControlledMemristor g) :
    Continuous (memductance g) :=
  hg.contDiff.continuous_deriv le_rfl

theorem memductance_pos (hg : IsFluxControlledMemristor g) (φ : ℝ) :
    0 < memductance g φ := by
  exact hg.2 φ

theorem strictMono (hg : IsFluxControlledMemristor g) : StrictMono g :=
  strictMono_of_deriv_pos hg.2

/-- Instantaneous passivity `V * I = V * (W(φ) * V) ≥ 0` of a flux-controlled memristor with
positive memductance. -/
theorem passive (hg : IsFluxControlledMemristor g) (φ V : ℝ) :
    0 ≤ V * (memductance g φ * V) := by
  have hW : 0 ≤ memductance g φ := (hg.memductance_pos φ).le
  have hV : 0 ≤ V * V := mul_self_nonneg V
  nlinarith

/-- Chain-rule derivation of the flux-controlled memristor state-output equations `dφ/dt = V` and
`dq/dt = W(φ) V` from `q(t) = g(φ(t))`. -/
theorem hasDerivAt_charge (hg : IsFluxControlledMemristor g) {φ : ℝ → ℝ} {V t : ℝ}
    (hφ : HasDerivAt φ V t) :
    HasDerivAt (fun s ↦ g (φ s)) (memductance g (φ t) * V) t :=
  (hg.hasDerivAt (φ t)).comp t hφ

end IsFluxControlledMemristor

/-- Standing memductance regularity hypothesis: `W : ℝ → ℝ` is strictly increasing, `β`-Lipschitz
continuous (`0 < β`), and uniformly bounded inside `[W_min, W_max]` with `0 < W_min ≤ W_max`. -/
def IsBoundedMonotoneMemductance (W : ℝ → ℝ) (β W_min W_max : ℝ) : Prop :=
  StrictMono W ∧ 0 < β ∧ (∀ x y : ℝ, |W x - W y| ≤ β * |x - y|) ∧
    0 < W_min ∧ W_min ≤ W_max ∧ ∀ x : ℝ, W_min ≤ W x ∧ W x ≤ W_max

theorem isBoundedMonotoneMemductance_def (W : ℝ → ℝ) (β W_min W_max : ℝ) :
    IsBoundedMonotoneMemductance W β W_min W_max =
      (StrictMono W ∧ 0 < β ∧ (∀ x y : ℝ, |W x - W y| ≤ β * |x - y|) ∧
        0 < W_min ∧ W_min ≤ W_max ∧ ∀ x : ℝ, W_min ≤ W x ∧ W x ≤ W_max) := by rfl

@[simp]
theorem isBoundedMonotoneMemductance_iff {W : ℝ → ℝ} {β W_min W_max : ℝ} :
    IsBoundedMonotoneMemductance W β W_min W_max ↔
      StrictMono W ∧ 0 < β ∧ (∀ x y : ℝ, |W x - W y| ≤ β * |x - y|) ∧
        0 < W_min ∧ W_min ≤ W_max ∧ ∀ x : ℝ, W_min ≤ W x ∧ W x ≤ W_max := by rfl

namespace IsBoundedMonotoneMemductance

variable {W : ℝ → ℝ} {β W_min W_max : ℝ}

theorem strictMono (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    StrictMono W := hW.1

theorem monotone (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    Monotone W := hW.1.monotone

theorem beta_pos (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    0 < β := hW.2.1

theorem abs_sub_le (hW : IsBoundedMonotoneMemductance W β W_min W_max) (x y : ℝ) :
    |W x - W y| ≤ β * |x - y| := hW.2.2.1 x y

theorem lipschitzWith (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    LipschitzWith β.toNNReal W := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal β hW.beta_pos.le, Real.dist_eq, Real.dist_eq]
  exact hW.abs_sub_le x y

theorem continuous (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    Continuous W := hW.lipschitzWith.continuous

theorem wMin_pos (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    0 < W_min := hW.2.2.2.1

theorem wMin_le_wMax (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    W_min ≤ W_max := hW.2.2.2.2.1

theorem wMax_pos (hW : IsBoundedMonotoneMemductance W β W_min W_max) :
    0 < W_max := lt_of_lt_of_le hW.wMin_pos hW.wMin_le_wMax

theorem wMin_le (hW : IsBoundedMonotoneMemductance W β W_min W_max) (x : ℝ) :
    W_min ≤ W x := (hW.2.2.2.2.2 x).1

theorem le_wMax (hW : IsBoundedMonotoneMemductance W β W_min W_max) (x : ℝ) :
    W x ≤ W_max := (hW.2.2.2.2.2 x).2

theorem pos (hW : IsBoundedMonotoneMemductance W β W_min W_max) (x : ℝ) :
    0 < W x := lt_of_lt_of_le hW.wMin_pos (hW.wMin_le x)

theorem abs_eq (hW : IsBoundedMonotoneMemductance W β W_min W_max) (x : ℝ) :
    |W x| = W x := abs_of_pos (hW.pos x)

end IsBoundedMonotoneMemductance

end Memristors

/-! ### Section II-C: Memristive Crossbar Arrays -/

section CrossbarArrays

/-- Element-wise memductance matrix `W(φ)` associated with a flux matrix `φ`. -/
def memductanceMatrix (W : ℝ → ℝ) {m k : Type*} (φ : Matrix m k ℝ) : Matrix m k ℝ :=
  φ.map W

theorem memductanceMatrix_def (W : ℝ → ℝ) {m k : Type*} (φ : Matrix m k ℝ) :
    memductanceMatrix W φ = φ.map W := by rfl

@[simp]
theorem memductanceMatrix_apply (W : ℝ → ℝ) {m k : Type*} (φ : Matrix m k ℝ) (i : m) (j : k) :
    memductanceMatrix W φ i j = W (φ i j) := by rfl

/-- Binary `{0, 1}` switch matrix predicate for a crossbar array. -/
def IsSwitchMatrix {m k : Type*} (S : Matrix m k ℝ) : Prop :=
  ∀ i j, S i j = 0 ∨ S i j = 1

theorem isSwitchMatrix_def {m k : Type*} (S : Matrix m k ℝ) :
    IsSwitchMatrix S = ∀ i j, S i j = 0 ∨ S i j = 1 := by rfl

@[simp]
theorem isSwitchMatrix_iff {m k : Type*} {S : Matrix m k ℝ} :
    IsSwitchMatrix S ↔ ∀ i j, S i j = 0 ∨ S i j = 1 := by rfl

theorem isSwitchMatrix_zero {m k : Type*} : IsSwitchMatrix (0 : Matrix m k ℝ) :=
  fun _ _ ↦ Or.inl rfl

theorem isSwitchMatrix_ones {m k : Type*} :
    IsSwitchMatrix (Matrix.of fun (_ : m) (_ : k) ↦ (1 : ℝ)) :=
  fun _ _ ↦ Or.inr rfl

theorem IsSwitchMatrix.hadamard_self {m k : Type*} {S : Matrix m k ℝ} (hS : IsSwitchMatrix S) :
    S ⊙ S = S := by
  ext i j
  rcases hS i j with h | h <;> simp [h]

theorem IsSwitchMatrix.nonneg {m k : Type*} {S : Matrix m k ℝ} (hS : IsSwitchMatrix S)
    (i : m) (j : k) : 0 ≤ S i j := by
  rcases hS i j with h | h <;> simp [h]

theorem IsSwitchMatrix.le_one {m k : Type*} {S : Matrix m k ℝ} (hS : IsSwitchMatrix S)
    (i : m) (j : k) : S i j ≤ 1 := by
  rcases hS i j with h | h <;> simp [h]

theorem IsSwitchMatrix.abs_le_one {m k : Type*} {S : Matrix m k ℝ} (hS : IsSwitchMatrix S)
    (i : m) (j : k) : |S i j| ≤ 1 := by
  rcases hS i j with h | h <;> simp [h]

/-- Vector of all ones `𝟙_m`. -/
def onesVec (m : Type*) : m → ℝ :=
  fun _ ↦ 1

@[simp]
theorem onesVec_apply (m : Type*) (i : m) : onesVec m i = 1 := by rfl

/-- Outer potential-difference matrix `𝟙_n Pᵀ - P_bar 𝟙_mᵀ` across crossbar rows and columns. -/
def onesOuterSub {m k : Type*} (P : k → ℝ) (P_bar : m → ℝ) : Matrix m k ℝ :=
  Matrix.of fun i j ↦ P j - P_bar i

@[simp]
theorem onesOuterSub_apply {m k : Type*} (P : k → ℝ) (P_bar : m → ℝ) (i : m) (j : k) :
    onesOuterSub P P_bar i j = P j - P_bar i := by rfl

/-- Grounded outer voltage matrix `𝟙_n Pᵀ` when row potentials satisfy `P_bar = 0`. -/
def onesOuter (m : Type*) {k : Type*} (P : k → ℝ) : Matrix m k ℝ :=
  Matrix.of fun _ j ↦ P j

@[simp]
theorem onesOuter_apply (m : Type*) {k : Type*} (P : k → ℝ) (i : m) (j : k) :
    onesOuter m P i j = P j := by rfl

@[simp]
theorem onesOuterSub_zero_right {m k : Type*} (P : k → ℝ) :
    onesOuterSub P (0 : m → ℝ) = onesOuter m P := by
  ext i j
  simp

/-- Kirchhoff voltage law `V = S ⊙ (𝟙_n Pᵀ - P_bar 𝟙_mᵀ)` across the memristors of a crossbar
array. -/
def crossbarVoltage {m k : Type*} (S : Matrix m k ℝ) (P : k → ℝ) (P_bar : m → ℝ) : Matrix m k ℝ :=
  S ⊙ onesOuterSub P P_bar

@[simp]
theorem crossbarVoltage_apply {m k : Type*} (S : Matrix m k ℝ) (P : k → ℝ) (P_bar : m → ℝ)
    (i : m) (j : k) :
    crossbarVoltage S P P_bar i j = S i j * (P j - P_bar i) := by rfl

/-- Kirchhoff current law at the column terminals `J = (S ⊙ I)ᵀ 𝟙_n` of an `n × m` crossbar
array. -/
def crossbarColTerminalCurrent {n m : ℕ} (S I : Matrix (Fin n) (Fin m) ℝ) : Fin m → ℝ :=
  (S ⊙ I)ᵀ *ᵥ onesVec (Fin n)

theorem crossbarColTerminalCurrent_def {n m : ℕ} (S I : Matrix (Fin n) (Fin m) ℝ) :
    crossbarColTerminalCurrent S I = (S ⊙ I)ᵀ *ᵥ onesVec (Fin n) := by rfl

@[simp]
theorem crossbarColTerminalCurrent_apply {n m : ℕ} (S I : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m) :
    crossbarColTerminalCurrent S I b = ∑ a : Fin n, S a b * I a b := by
  simp [crossbarColTerminalCurrent, Matrix.mulVec, dotProduct]

/-- Kirchhoff current law at the row terminals `J_bar = (S ⊙ I) 𝟙_m` of an `n × m` crossbar
array. -/
def crossbarRowTerminalCurrent {n m : ℕ} (S I : Matrix (Fin n) (Fin m) ℝ) : Fin n → ℝ :=
  (S ⊙ I) *ᵥ onesVec (Fin m)

theorem crossbarRowTerminalCurrent_def {n m : ℕ} (S I : Matrix (Fin n) (Fin m) ℝ) :
    crossbarRowTerminalCurrent S I = (S ⊙ I) *ᵥ onesVec (Fin m) := by rfl

@[simp]
theorem crossbarRowTerminalCurrent_apply {n m : ℕ} (S I : Matrix (Fin n) (Fin m) ℝ)
    (a : Fin n) :
    crossbarRowTerminalCurrent S I a = ∑ b : Fin m, S a b * I a b := by
  simp [crossbarRowTerminalCurrent, Matrix.mulVec, dotProduct]

/-- Derivation of the general crossbar terminal-current equations from `I = W(φ) ⊙ V`,
`V = S ⊙ (𝟙_n Pᵀ - P_bar 𝟙_mᵀ)`, and switch idempotence `S ⊙ S = S`. -/
theorem crossbarTerminalCurrent_eq_of_isSwitchMatrix {n m : ℕ} (W : ℝ → ℝ)
    (φ S : Matrix (Fin n) (Fin m) ℝ) (hS : IsSwitchMatrix S)
    (P : Fin m → ℝ) (P_bar : Fin n → ℝ) :
    let V := crossbarVoltage S P P_bar
    let I := memductanceMatrix W φ ⊙ V
    crossbarColTerminalCurrent S I =
      (memductanceMatrix W φ ⊙ S ⊙ onesOuterSub P P_bar)ᵀ *ᵥ onesVec (Fin n) ∧
    crossbarRowTerminalCurrent S I =
      (memductanceMatrix W φ ⊙ S ⊙ onesOuterSub P P_bar) *ᵥ onesVec (Fin m) := by
  intro V I
  have hSI : S ⊙ I = memductanceMatrix W φ ⊙ S ⊙ onesOuterSub P P_bar := by
    ext a b
    have hss : S a b * S a b = S a b := congrArg (fun M ↦ M a b) hS.hadamard_self
    dsimp [I, V]
    rw [crossbarVoltage_apply]
    calc
      S a b * (W (φ a b) * (S a b * (P b - P_bar a)))
          = W (φ a b) * (S a b * S a b) * (P b - P_bar a) := by ring
      _ = W (φ a b) * S a b * (P b - P_bar a) := by rw [hss]
  exact ⟨by simp [crossbarColTerminalCurrent, hSI], by simp [crossbarRowTerminalCurrent, hSI]⟩

/-- Grounded crossbar array implements matrix-vector multiplication:
`(W(φ) ⊙ S ⊙ (𝟙_n Pᵀ)) 𝟙_m = (W(φ) ⊙ S) P`. -/
theorem crossbarGroundedRowCurrent_eq_mulVec {n m : ℕ} (W : ℝ → ℝ)
    (φ S : Matrix (Fin n) (Fin m) ℝ) (P : Fin m → ℝ) :
    (memductanceMatrix W φ ⊙ S ⊙ onesOuter (Fin n) P) *ᵥ onesVec (Fin m) =
      (memductanceMatrix W φ ⊙ S) *ᵥ P := by
  ext a
  simp [Matrix.mulVec, dotProduct]

/-- State trajectory `φ(t; φ₀, P)` of a grounded memristive crossbar array solving
`dφ/dt = S(t) ⊙ (𝟙_n P(t)ᵀ)` with initial flux `φ(0) = φ₀`. -/
noncomputable def crossbarFluxTrajectory {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun a b ↦ φ₀ a b + ∫ r in (0 : ℝ)..t, S r a b * P r b

theorem crossbarFluxTrajectory_def {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) :
    crossbarFluxTrajectory φ₀ S P t =
      Matrix.of fun a b ↦ φ₀ a b + ∫ r in (0 : ℝ)..t, S r a b * P r b := by rfl

@[simp]
theorem crossbarFluxTrajectory_apply {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) (a : Fin n) (b : Fin m) :
    crossbarFluxTrajectory φ₀ S P t a b = φ₀ a b + ∫ r in (0 : ℝ)..t, S r a b * P r b := by rfl

@[simp]
theorem crossbarFluxTrajectory_zero {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) :
    crossbarFluxTrajectory φ₀ S P 0 = φ₀ := by
  ext a b
  simp

/-- Output row-terminal current `J_bar(t; φ₀, P) = (W(φ(t)) ⊙ S(t)) P(t)` of a grounded crossbar
array. -/
noncomputable def crossbarRowCurrent (W : ℝ → ℝ) {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  (memductanceMatrix W (crossbarFluxTrajectory φ₀ S P t) ⊙ S t) *ᵥ P t

theorem crossbarRowCurrent_def (W : ℝ → ℝ) {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) :
    crossbarRowCurrent W φ₀ S P t =
      (memductanceMatrix W (crossbarFluxTrajectory φ₀ S P t) ⊙ S t) *ᵥ P t := by rfl

@[simp]
theorem crossbarRowCurrent_apply (W : ℝ → ℝ) {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) (a : Fin n) :
    crossbarRowCurrent W φ₀ S P t a =
      ∑ b : Fin m, W (crossbarFluxTrajectory φ₀ S P t a b) * S t a b * P t b := by
  simp [crossbarRowCurrent, Matrix.mulVec, dotProduct]

/-- At any continuity point of a measurable integrand `r ↦ S r a b * P r b`,
`crossbarFluxTrajectory` satisfies the classical differential equation
`d/dt φ_{ab}(t) = S_{ab}(t) P_b(t)`. -/
theorem hasDerivAt_crossbarFluxTrajectory {n m : ℕ} (φ₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) {t : ℝ} (a : Fin n) (b : Fin m)
    (hint : IntervalIntegrable (fun r ↦ S r a b * P r b) volume 0 t)
    (hmeas : Measurable (fun r ↦ S r a b * P r b))
    (hcont : ContinuousAt (fun r ↦ S r a b * P r b) t) :
    HasDerivAt (fun τ ↦ crossbarFluxTrajectory φ₀ S P τ a b) (S t a b * P t b) t := by
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).const_add (φ₀ a b)
  exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp)

/-- Every differentiable matrix trajectory solving `d/dt φ_{ab}(r) = S_{ab}(r) P_b(r)` with
integrable right-hand side and `φ(0) = φ₀` coincides with `crossbarFluxTrajectory φ₀ S P`. -/
theorem eq_crossbarFluxTrajectory_of_hasDerivAt {n m : ℕ} {φ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → Matrix (Fin n) (Fin m) ℝ} {P : ℝ → Fin m → ℝ}
    (h0 : φ 0 = φ₀) {t : ℝ}
    (hderiv : ∀ a b, ∀ r ∈ uIcc 0 t, HasDerivAt (fun τ ↦ φ τ a b) (S r a b * P r b) r)
    (hint : ∀ a b, IntervalIntegrable (fun r ↦ S r a b * P r b) volume 0 t) :
    φ t = crossbarFluxTrajectory φ₀ S P t := by
  ext a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv a b) (hint a b)
  rw [crossbarFluxTrajectory_apply, hftc, ← h0]
  ring

end CrossbarArrays

end Papers.arxiv_2507_15324
