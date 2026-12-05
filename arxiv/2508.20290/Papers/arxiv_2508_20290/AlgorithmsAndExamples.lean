module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengcheng Xie, Zihao Zhou, Zijian Zhou,
   "Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network
   Approximation", arXiv:2508.20290 (v1), https://arxiv.org/abs/2508.20290v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20290.IVCDistance
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Reduced-Order VC, VCP Pre-Processing Algorithms, FCNN Loss, and Non-Vacuity Witnesses

This module formalizes the remaining mathematical constructions and theorems from Sections 2,
4.1.2, 5.3, and 6.1 of Xie–Zhou–Zhou (`arXiv:2508.20290v1`):

1. **Reduced-order spatial Value Change** (`ex_article.tex:529`):
   `reducedOrderValueChange` on `Fin (d + 1) → ℝ` (spatial slice at fixed time `t`) and its
   exact equivalence with `anisoValueChange` using zero temporal window scale.
2. **Algorithm 1 (`\label{Alg1}`, `ex_article.tex:766-809`) — `VCP-NN` and `VCP-obj`**:
   - `expandFirstHiddenLayer`: inserts `extra` zero-weight inactive neurons into the first hidden
     layer of a feedforward neural network `NeuralNetwork.ANN`, strictly increasing hidden width
     `dimAt 1` while preserving exact network realization `ψ_0(x) = ψ_pre(x)` and `Dist_IVC`
     for every activation function.
   - `vcpObjModel`: surrogate residual composition `φ + f_appr` satisfying
     `Dist_IVC(φ + f_appr, f) = Dist_IVC(φ, f - f_appr)`, together with the Section 6.1
     comparison (`ex_article.tex:827-829`) between `g_n` and `g_n / 2`.
3. **FCNN MSE objective (`\eqref{MSE}`, `ex_article.tex:120-131`) & non-vacuity witnesses**:
   - Exact connection to `NeuralNetwork.dataLoss` on `Fin N → (Fin d → ℝ)`.
   - Concrete intended-domain inhabitation checks for `BoxContinuous`, `ivcQuotMetricSpace`,
     `expandFirstHiddenLayer` with `Real.tanh` activation on `[-1, 1]^3`, and `HasVCDensity` for
     a non-degenerate linear-slope distribution.

## Source correspondence

- `ex_article.tex:120-131` (`\eqref{MSE}`): `fcnnMSELoss_eq`.
- `ex_article.tex:529` (reduced-order VC): `reducedOrderValueChange`,
  `reducedOrderValueChange_eq_anisoValueChange`.
- `ex_article.tex:766-809`: `expandFirstHiddenLayer`,
  `dimAt_one_expandFirstHiddenLayer`, `realize_expandFirstHiddenLayer`,
  `ivcDist_expandFirstHiddenLayer`, `vcpObjModel`, `ivcDist_vcpObjModel_eq`,
  `ivcDist_vcpObjModel_zero_left`.
- `ex_article.tex:826-829` (Section 6.1 comparison): `ivcDist_vcpObj_sec6_comparison`,
  `ivcDist_threeDimLinear_vcpObj_exact`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_20290

open MeasureTheory Metric NeuralNetwork Set
open scoped Pointwise

section ReducedOrderVC

/-- Reduced-order spatial Value Change (`ex_article.tex:529`): evaluates the isotropic spatial
`valueChange` of a space-time function `f : (Fin (d + 1) → ℝ) → ℝ` at spatial point `x` and
frozen time coordinate `t` (`Fin.snoc x t`). -/
noncomputable def reducedOrderValueChange {d : ℕ} (a_x b_x : Fin d → ℝ) (L : ℝ)
    (f : (Fin (d + 1) → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  valueChange a_x b_x L (fun y ↦ f (Fin.snoc y t)) x

/-- Definitional unfolding of `reducedOrderValueChange`. -/
lemma reducedOrderValueChange_def {d : ℕ} (a_x b_x : Fin d → ℝ) (L : ℝ)
    (f : (Fin (d + 1) → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    reducedOrderValueChange a_x b_x L f x t =
      valueChange a_x b_x L (fun y ↦ f (Fin.snoc y t)) x := by rfl

/-- Reduced-order spatial `VC` coincides with full-dimensional `anisoValueChange` on the
space-time box `closedBox (Fin.snoc a_x a_t) (Fin.snoc b_x b_t)` with zero temporal scale
`Fin.snoc (fun _ ↦ L) 0` whenever `a_t ≤ t ≤ b_t`. -/
theorem reducedOrderValueChange_eq_anisoValueChange {d : ℕ} (a_x b_x : Fin d → ℝ)
    {a_t b_t t : ℝ} (hat : a_t ≤ t) (hbt : t ≤ b_t) (L : ℝ)
    (f : (Fin (d + 1) → ℝ) → ℝ) (x : Fin d → ℝ) :
    reducedOrderValueChange a_x b_x L f x t =
      anisoValueChange (Fin.snoc a_x a_t) (Fin.snoc b_x b_t)
        (Fin.snoc (fun _ ↦ L) 0) f (Fin.snoc x t) := by
  rw [reducedOrderValueChange_def, valueChange_eq_diam, anisoValueChange_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_inter_iff, mem_closedBox, mem_localBox]
  constructor
  · rintro ⟨y, ⟨hyb, hyl⟩, rfl⟩
    refine ⟨Fin.snoc y t, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last, Set.mem_Icc] using ⟨hat, hbt⟩
      · simpa only [Fin.snoc_castSucc] using hyb j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, zero_div, sub_zero, add_zero, Set.mem_Icc, le_refl, and_self]
      · simpa only [Fin.snoc_castSucc] using hyl j
  · rintro ⟨z, ⟨hzb, hzl⟩, rfl⟩
    have hzt : z (Fin.last d) = t := by
      have hl := hzl (Fin.last d)
      simp only [Fin.snoc_last, zero_div, sub_zero, add_zero, Set.mem_Icc] at hl
      exact le_antisymm hl.2 hl.1
    refine ⟨Fin.init z, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · simpa only [Fin.init_def, Fin.snoc_castSucc] using hzb j.castSucc
    · simpa only [Fin.init_def, Fin.snoc_castSucc] using hzl j.castSucc
    · congr 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, hzt]
      · simp only [Fin.snoc_castSucc, Fin.init_def]

end ReducedOrderVC

section VCPAlgorithms

/-- Pad an `AffineLayer m k` with `extra` inactive output neurons (zero weight row and zero
bias). -/
def padAffineLayerOut {m k : ℕ} (L : AffineLayer m k) (extra : ℕ) : AffineLayer m (k + extra) where
  weight i j := Fin.addCases (fun i₁ ↦ L.weight i₁ j) (fun _ ↦ 0) i
  bias i := Fin.addCases (fun i₁ ↦ L.bias i₁) (fun _ ↦ 0) i

/-- Pad an `AffineLayer k n` with `extra` zero-weight input columns so extra hidden neurons
contribute zero to the next layer regardless of activation value at zero. -/
def padAffineLayerIn {k n : ℕ} (L : AffineLayer k n) (extra : ℕ) : AffineLayer (k + extra) n where
  weight i j := Fin.addCases (fun j₁ ↦ L.weight i j₁) (fun _ ↦ 0) j
  bias := L.bias

private lemma eval_padAffineLayerIn_padAffineLayerOut {m k n : ℕ}
    (L₁ : AffineLayer m k) (L₂ : AffineLayer k n) (extra : ℕ) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (padAffineLayerIn L₂ extra).eval
        (multidimAct a ((padAffineLayerOut L₁ extra).eval x)) =
      L₂.eval (multidimAct a (L₁.eval x)) := by
  ext i
  simp only [AffineLayer.eval_apply, multidimAct_apply, Matrix.mulVec, dotProduct,
    padAffineLayerIn, padAffineLayerOut, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]

/-- Pad the input dimension of an `ANNChain k n` by `extra` zero-weighted input coordinates. -/
def padANNChainIn {k n : ℕ} : ANNChain k n → (extra : ℕ) → ANNChain (k + extra) n
  | .single L, extra => .single (padAffineLayerIn L extra)
  | .cons head tail, extra => .cons (padAffineLayerIn head extra) tail

/-- Algorithm 1 (`\label{Alg1}`, `ex_article.tex:781`, `VCP-NN`): expands a feedforward neural
network `Φ` into a wider network `ψ_0` by inserting `extra` inactive neurons in the first hidden
layer (when `Φ` has at least one hidden layer; leaves 1-layer networks unchanged). -/
def expandFirstHiddenLayer (Φ : ANN) (extra : ℕ) : ANN :=
  match Φ.chain with
  | .single _ => Φ
  | .cons head tail =>
    ANN.mk Φ.inDim Φ.outDim (.cons (padAffineLayerOut head extra) (padANNChainIn tail extra))

/-- Input dimension is preserved by `expandFirstHiddenLayer`. -/
@[simp, grind =]
lemma inDim_expandFirstHiddenLayer (Φ : ANN) (extra : ℕ) :
    (expandFirstHiddenLayer Φ extra).inDim = Φ.inDim := by
  unfold expandFirstHiddenLayer
  cases Φ.chain <;> rfl

/-- Output dimension is preserved by `expandFirstHiddenLayer`. -/
@[simp, grind =]
lemma outDim_expandFirstHiddenLayer (Φ : ANN) (extra : ℕ) :
    (expandFirstHiddenLayer Φ extra).outDim = Φ.outDim := by
  unfold expandFirstHiddenLayer
  cases Φ.chain <;> rfl

/-- Network depth is preserved by `expandFirstHiddenLayer`. -/
@[simp, grind =]
lemma length_expandFirstHiddenLayer (Φ : ANN) (extra : ℕ) :
    (expandFirstHiddenLayer Φ extra).length = Φ.length := by
  rcases Φ with ⟨m, n, c⟩
  unfold expandFirstHiddenLayer
  cases c with
  | single L => rfl
  | cons head tail =>
    cases tail <;> simp [ANN.length_mk, ANNChain.length_cons, padANNChainIn]

/-- When `Φ` has at least one hidden layer (`2 ≤ Φ.length`), `expandFirstHiddenLayer Φ extra`
increases the first hidden layer width `dimAt 1` from `Φ.dimAt 1` to `Φ.dimAt 1 + extra`. -/
theorem dimAt_one_expandFirstHiddenLayer {Φ : ANN} (h : 2 ≤ Φ.length) (extra : ℕ) :
    (expandFirstHiddenLayer Φ extra).dimAt 1 = Φ.dimAt 1 + extra := by
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single L =>
    simp [ANN.length_mk, ANNChain.length_single] at h
  | cons head tail =>
    cases tail with
    | single L₂ =>
      simp [expandFirstHiddenLayer, ANN.dimAt_mk, ANNChain.dimAt_cons_succ,
        ANNChain.dimAt_zero, padANNChainIn]
    | cons head₂ tail₂ =>
      simp [expandFirstHiddenLayer, ANN.dimAt_mk, ANNChain.dimAt_cons_succ,
        ANNChain.dimAt_zero, padANNChainIn]

/-- Exact functional preservation for `VCP-NN` (`ex_article.tex:781`): for every activation
function `a : ℝ → ℝ` and every input `x`, `(expandFirstHiddenLayer Φ extra).realize a x` agrees
with `Φ.realize a x`. -/
theorem realize_expandFirstHiddenLayer (Φ : ANN) (extra : ℕ) (a : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    (expandFirstHiddenLayer Φ extra).realize a
      (castVec (inDim_expandFirstHiddenLayer Φ extra) x) =
      castVec (outDim_expandFirstHiddenLayer Φ extra) (Φ.realize a x) := by
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single L =>
    simp [expandFirstHiddenLayer]
  | cons head tail =>
    cases tail with
    | single L₂ =>
      simp [expandFirstHiddenLayer, ANN.realize_mk, ANNChain.realize_cons,
        ANNChain.realize_single, padANNChainIn, eval_padAffineLayerIn_padAffineLayerOut]
    | cons head₂ tail₂ =>
      simp [expandFirstHiddenLayer, ANN.realize_mk, ANNChain.realize_cons,
        padANNChainIn, eval_padAffineLayerIn_padAffineLayerOut]

/-- Dimension-indexed realization preservation for `expandFirstHiddenLayer`. -/
theorem realizeAt_expandFirstHiddenLayer (Φ : ANN) (extra : ℕ) (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    (expandFirstHiddenLayer Φ extra).realizeAt a
      ((inDim_expandFirstHiddenLayer Φ extra).trans hin)
      ((outDim_expandFirstHiddenLayer Φ extra).trans hout) x =
      Φ.realizeAt a hin hout x := by
  ext i
  rw [ANN.realizeAt_apply, ANN.realizeAt_apply]
  have hreal := realize_expandFirstHiddenLayer Φ extra a (castVec hin x)
  have harg : castVec (inDim_expandFirstHiddenLayer Φ extra) (castVec hin x) =
      castVec ((inDim_expandFirstHiddenLayer Φ extra).trans hin) x :=
    castVec_castVec _ _ _
  rw [harg] at hreal
  have hi := congrFun hreal (i.cast ((outDim_expandFirstHiddenLayer Φ extra).trans hout).symm)
  simpa only [castVec_apply, Fin.cast_cast] using hi

/-- `IVC` distance invariance under `VCP-NN` inactive-neuron expansion (`ex_article.tex:779-782`):
if `Dist_IVC(ψ_pre, f) ≤ ε`, then the expanded network `ψ_0` satisfies `Dist_IVC(ψ_0, f) ≤ ε`. -/
theorem ivcDist_expandFirstHiddenLayer {d : ℕ} (a_box b_box : Fin d → ℝ) (L_min L_max : ℝ)
    (Φ : ANN) (extra : ℕ) (a : ℝ → ℝ) {k : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = k)
    (idx : Fin k) (f : (Fin d → ℝ) → ℝ) :
    ivcDist a_box b_box L_min L_max
      (fun x ↦ (expandFirstHiddenLayer Φ extra).realizeAt a
        ((inDim_expandFirstHiddenLayer Φ extra).trans hin)
        ((outDim_expandFirstHiddenLayer Φ extra).trans hout) x idx) f =
      ivcDist a_box b_box L_min L_max (fun x ↦ Φ.realizeAt a hin hout x idx) f := by
  have heq : (fun x ↦ (expandFirstHiddenLayer Φ extra).realizeAt a
        ((inDim_expandFirstHiddenLayer Φ extra).trans hin)
        ((outDim_expandFirstHiddenLayer Φ extra).trans hout) x idx) =
      fun x ↦ Φ.realizeAt a hin hout x idx := by
    ext x
    rw [realizeAt_expandFirstHiddenLayer]
  rw [heq]

/-- Surrogate-assisted model `ψ(x) = φ(x) + f_appr(x)` from Algorithm 1 (`\label{Alg1}`,
`ex_article.tex:793`, `VCP-obj`). -/
def vcpObjModel {n : ℕ} (φ f_appr : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  φ x + f_appr x

/-- Definitional unfolding of `vcpObjModel`. -/
lemma vcpObjModel_def {n : ℕ} (φ f_appr : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    vcpObjModel φ f_appr x = φ x + f_appr x := by rfl

/-- Exact residual-shift identity for `VCP-obj` (`ex_article.tex:792-793`):
`Dist_IVC(φ + f_appr, f) = Dist_IVC(φ, f - f_appr)`. -/
theorem ivcDist_vcpObjModel_eq {n : ℕ} (a b : Fin n → ℝ) (L_min L_max : ℝ)
    (φ f_appr f : (Fin n → ℝ) → ℝ) :
    ivcDist a b L_min L_max (vcpObjModel φ f_appr) f =
      ivcDist a b L_min L_max φ (fun x ↦ f x - f_appr x) := by
  rw [ivcDist_def, ivcDist_def]
  congr 1 with x
  have hdiff : (fun y ↦ vcpObjModel φ f_appr y - f y) =
      fun y ↦ φ y - (f y - f_appr y) := by
    ext y
    simp only [vcpObjModel_def]
    ring
  rw [hdiff]

/-- At zero residual network `φ = 0`, `Dist_IVC(0 + f_appr, f) = Dist_IVC(f_appr, f)`
(`ex_article.tex:789-793`). -/
theorem ivcDist_vcpObjModel_zero_left {n : ℕ} (a b : Fin n → ℝ) (L_min L_max : ℝ)
    (f_appr f : (Fin n → ℝ) → ℝ) :
    ivcDist a b L_min L_max (vcpObjModel (fun _ ↦ 0) f_appr) f =
      ivcDist a b L_min L_max f_appr f := by
  rw [ivcDist_def, ivcDist_def]
  congr 1 with x
  have hdiff : (fun y ↦ vcpObjModel (fun _ ↦ 0) f_appr y - f y) =
      fun y ↦ f_appr y - f y := by
    ext y
    simp only [vcpObjModel_def, zero_add]
  rw [hdiff]

/-- Section 6.1 comparison (`ex_article.tex:829`): method C (`f_nn + g_n`) has smaller or equal
`IVC` distance to `f` than method D (`f_nn + g_n / 2`) iff `f_nn` has smaller or equal `IVC`
distance to `f - g_n` than to `f - g_n / 2`. -/
theorem ivcDist_vcpObj_sec6_comparison {n : ℕ} (a b : Fin n → ℝ) (L_min L_max : ℝ)
    (f_nn g_n f : (Fin n → ℝ) → ℝ) :
    ivcDist a b L_min L_max (vcpObjModel f_nn g_n) f ≤
      ivcDist a b L_min L_max (vcpObjModel f_nn (fun x ↦ g_n x / 2)) f ↔
    ivcDist a b L_min L_max f_nn (fun x ↦ f x - g_n x) ≤
      ivcDist a b L_min L_max f_nn (fun x ↦ f x - g_n x / 2) := by
  rw [ivcDist_vcpObjModel_eq, ivcDist_vcpObjModel_eq]

/-- Exact 3D linear verification of Section 6.1 (`ex_article.tex:826-829`): for
`f(x, y, z) = 10(x + y + z)` on `[-1, 1]^3` and exact surrogate `g_n = f`,
`Dist_IVC(0 + g_n, f) = 0 < Dist_IVC(0 + g_n / 2, f)`. -/
theorem ivcDist_threeDimLinear_vcpObj_exact {L_min L_max : ℝ}
    (hLmin : 0 ≤ L_min) (hL_lt : L_min < L_max) :
    let a : Fin 3 → ℝ := fun _ ↦ -1
    let b : Fin 3 → ℝ := fun _ ↦ 1
    let f := threeDimLinear 10
    ivcDist a b L_min L_max (vcpObjModel (fun _ ↦ 0) f) f = 0 ∧
    ivcDist a b L_min L_max (vcpObjModel (fun _ ↦ 0) f) f <
      ivcDist a b L_min L_max (vcpObjModel (fun _ ↦ 0) (fun x ↦ f x / 2)) f := by
  intro a b f
  have hzero : ivcDist a b L_min L_max (vcpObjModel (fun _ ↦ 0) f) f = 0 := by
    rw [ivcDist_vcpObjModel_zero_left, ivcDist_self]
  refine ⟨hzero, ?_⟩
  rw [hzero, ivcDist_vcpObjModel_zero_left]
  have hnn : 0 ≤ ivcDist a b L_min L_max (fun x ↦ f x / 2) f :=
    ivcDist_nonneg a b hL_lt.le _ _
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hc1 : ContinuousOn (fun x ↦ f x / 2) (closedBox a b) := by
    simp only [f, threeDimLinear_apply]
    fun_prop
  have hc2 : ContinuousOn f (closedBox a b) := by
    change ContinuousOn (fun x ↦ threeDimLinear 10 x) (closedBox a b)
    simp only [threeDimLinear_apply]
    fun_prop
  have hab : ∀ i : Fin 3, a i < b i := fun _ ↦ by dsimp [a, b]; norm_num
  obtain ⟨C, hC⟩ := (ivcDist_eq_zero_iff_exists_add_const hab hLmin hL_lt hc1 hc2).mp h0.symm
  have h_neg1 : (fun _ : Fin 3 ↦ (-1 : ℝ)) ∈ closedBox a b :=
    mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num
  have h_pos1 : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ closedBox a b :=
    mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num
  have e1 := hC _ h_neg1
  have e2 := hC _ h_pos1
  simp only [f, threeDimLinear_apply] at e1 e2
  norm_num at e1 e2
  linarith

end VCPAlgorithms

section LossAndNonVacuity

/-- Mean Squared Error (MSE) objective `\eqref{MSE}` (`ex_article.tex:120-122`) instantiated
via `NeuralNetwork.dataLoss` on a scalar-output feedforward neural network `Φ`. -/
theorem fcnnMSELoss_eq {N d : ℕ} (Φ : ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (obs_x : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    dataLoss obs_x (fun i ↦ f (obs_x i)) (fun x ↦ Φ.realizeAt act hin hout x 0) =
      (∑ i : Fin N, (Φ.realizeAt act hin hout (obs_x i) 0 - f (obs_x i)) ^ 2) / (N : ℝ) := by
  rw [dataLoss_def]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.card_fin]

/-- Intended-domain non-vacuity witness: constructs a non-degenerate 2-layer `Real.tanh`
neural network (`inDim = 3`, hidden width `2`, `outDim = 1`) on the 3D cube `[-1, 1]^3`, verifies
its `VCP-NN` width expansion to hidden width `4` with identical `IVC` distance to
`threeDimLinear 10`, and exhibits a nontrivial positive-distance pair in
`Quotient (ivcConstSetoid a b)`. -/
theorem exists_nondegenerate_ann_and_box_witness :
    ∃ (Φ : ANN) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      Φ.dimAt 1 = 2 ∧
      (expandFirstHiddenLayer Φ 2).dimAt 1 = 4 ∧
      ivcDist (fun _ : Fin 3 ↦ -1) (fun _ : Fin 3 ↦ 1) 0 1
        (fun x ↦ (expandFirstHiddenLayer Φ 2).realizeAt Real.tanh
          ((inDim_expandFirstHiddenLayer Φ 2).trans hin)
          ((outDim_expandFirstHiddenLayer Φ 2).trans hout) x 0) (threeDimLinear 10) =
        ivcDist (fun _ : Fin 3 ↦ -1) (fun _ : Fin 3 ↦ 1) 0 1
          (fun x ↦ Φ.realizeAt Real.tanh hin hout x 0) (threeDimLinear 10) ∧
      0 < ivcDist (fun _ : Fin 3 ↦ -1) (fun _ : Fin 3 ↦ 1) 0 1
        (fun x ↦ Φ.realizeAt Real.tanh hin hout x 0) (threeDimLinear 10) := by
  let L₁ : AffineLayer 3 2 := ⟨Matrix.of fun _ _ ↦ 0, fun _ ↦ 0⟩
  let L₂ : AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 0, fun _ ↦ 0⟩
  let Φ : ANN := ANN.mk 3 1 (.cons L₁ (.single L₂))
  refine ⟨Φ, rfl, rfl, rfl, rfl, rfl,
    ivcDist_expandFirstHiddenLayer (fun _ ↦ -1) (fun _ ↦ 1) 0 1 Φ 2 Real.tanh rfl rfl 0
      (threeDimLinear 10), ?_⟩
  let a : Fin 3 → ℝ := fun _ ↦ -1
  let b : Fin 3 → ℝ := fun _ ↦ 1
  have hreal0 : (fun x : Fin 3 → ℝ ↦ Φ.realizeAt Real.tanh rfl rfl x 0) = fun _ ↦ 0 := by
    ext x
    simp [Φ, ANN.realizeAt_apply, ANN.realize_mk, ANNChain.realize_cons,
      ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, L₁, L₂]
  rw [hreal0]
  have hnn : 0 ≤ ivcDist a b 0 1 (fun _ ↦ 0) (threeDimLinear 10) :=
    ivcDist_nonneg a b zero_le_one _ _
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hab : ∀ i : Fin 3, a i < b i := fun _ ↦ by dsimp [a, b]; norm_num
  have hc1 : ContinuousOn (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) (closedBox a b) := continuousOn_const
  have hc2 : ContinuousOn (threeDimLinear 10) (closedBox a b) := by
    change ContinuousOn (fun x ↦ threeDimLinear 10 x) (closedBox a b)
    simp only [threeDimLinear_apply]
    fun_prop
  obtain ⟨C, hC⟩ := (ivcDist_eq_zero_iff_exists_add_const hab le_rfl zero_lt_one hc1 hc2).mp h0.symm
  have e1 := hC (fun _ ↦ -1) (mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num)
  have e2 := hC (fun _ ↦ 1) (mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num)
  simp only [threeDimLinear_apply] at e1 e2
  norm_num at e1 e2
  linarith

/-- Intended-domain non-vacuity witness for `HasVCDensity`: for any `L > 0`,
under the uniform probability measure `P = volume.restrict (Set.Icc (0 : ℝ) 1)`, the random
variable `vc(ω) = L * ω` admits the explicit nonnegative integrable Lebesgue density
`F(t) = if t ∈ Set.Icc 0 L then L⁻¹ else 0`. -/
theorem exists_genuine_hasVCDensity_witness {L : ℝ} (hL : 0 < L) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let vc : ℝ → ℝ := fun ω ↦ L * ω
    let F : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc 0 L then L⁻¹ else 0
    IsProbabilityMeasure P ∧ HasVCDensity P vc F := by
  intro P vc F
  have hP_univ : P Set.univ = 1 := by
    simp only [P, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hF_meas : Measurable F :=
    measurable_const.piecewise measurableSet_Icc measurable_const
  have hF_int : Integrable F volume :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ L⁻¹) (Set.Icc 0 L) volume).integrable_indicator
      measurableSet_Icc).congr (ae_of_all _ fun t ↦ by simp [F, Set.indicator])
  have hF_nn : ∀ t, 0 ≤ F t := fun t ↦ by
    dsimp [F]
    split_ifs
    · exact inv_nonneg.mpr hL.le
    · exact le_rfl
  have hF_neg : ∀ t < 0, F t = 0 := fun t ht ↦ by
    dsimp [F]
    split_ifs with hmem
    · linarith [hmem.1]
    · rfl
  have hvc_meas : Measurable vc := measurable_const.mul measurable_id
  have hmap_eq : P.map vc = volume.withDensity fun t ↦ ENNReal.ofReal (F t) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hvc_meas hs, withDensity_apply _ hs]
    have hpre : vc ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 = L⁻¹ • (s ∩ Set.Icc 0 L) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_smul_set,
        smul_eq_mul, vc]
      constructor
      · rintro ⟨hωs, h0, h1⟩
        refine ⟨L * ω, ⟨hωs, mul_nonneg hL.le h0, by nlinarith⟩, ?_⟩
        field_simp [hL.ne']
      · rintro ⟨t, ⟨hts, ht0, htL⟩, rfl⟩
        have hmul : L * (L⁻¹ * t) = t := by field_simp [hL.ne']
        rw [hmul]
        refine ⟨hts, mul_nonneg (inv_nonneg.mpr hL.le) ht0, ?_⟩
        rw [inv_mul_le_iff₀ hL]
        linarith
    dsimp [P]
    rw [Measure.restrict_apply (hvc_meas hs), hpre,
      _root_.MeasureTheory.Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hL.le),
      Module.finrank_self, pow_one]
    have hlint : ∫⁻ t in s, ENNReal.ofReal (F t) =
        ENNReal.ofReal L⁻¹ * volume (s ∩ Set.Icc 0 L) := by
      have heq_ind : (fun t ↦ ENNReal.ofReal (F t)) =
          (Set.Icc 0 L).indicator (fun _ ↦ ENNReal.ofReal L⁻¹) := by
        ext t
        dsimp [F, Set.indicator]
        split_ifs <;> simp
      rw [heq_ind, setLIntegral_indicator measurableSet_Icc, setLIntegral_const,
        Set.inter_comm, mul_comm]
    rw [hlint]
  exact ⟨hprob, (hasVCDensity_iff P vc F).mpr
    ⟨hvc_meas.aemeasurable, hF_int, hF_nn, hF_neg, hmap_eq⟩⟩

end LossAndNonVacuity

end Papers.arxiv_2508_20290
