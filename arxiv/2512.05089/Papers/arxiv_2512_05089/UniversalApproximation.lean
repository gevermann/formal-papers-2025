module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Di Santi, "The Blueprints of
   Intelligence: A Functional-Topological Foundation for Perception and Representation",
   arXiv:2512.05089 (v7), https://arxiv.org/abs/2512.05089. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05089.PerceptualSet
public import PaperLib.Analysis.SigmoidalNetwork
public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Function.CurveAction.Polygonal
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Perceptual Functionals, Grid Discretization, and Universal Approximation

Formalization of Section 4, Appendix A.3, and Appendix A.4 of Eduardo Di Santi,
*"The Blueprints of Intelligence: A Functional–Topological Foundation for Perception and
Representation"*, `arXiv:2512.05089v7`.

## Main declarations

- `Papers.arxiv_2512_05089.uniformContinuousOn_of_isCompact`: Proposition 4.1 (Heine–Cantor
  uniform continuity of continuous perceptual functionals `Φ` on compact `𝓜`).
- `Papers.arxiv_2512_05089.uniformGridNode`, `Papers.arxiv_2512_05089.uniformGridEval`,
  `Papers.arxiv_2512_05089.polygonalReconstruct`: uniform `N`-grid discretization
  `π_N : C([0, T], ℝ) → EuclideanSpace ℝ (Fin (N + 1))` and continuous piecewise-affine
  reconstruction `R_N : EuclideanSpace ℝ (Fin (N + 1)) → C([0, T], ℝ)`.
- `Papers.arxiv_2512_05089.exists_uniformGrid_polygonalReconstruct_dist_lt`: compactness +
  Arzelà–Ascoli uniform discretization bound showing that `‖x - R_N(π_N(x))‖_∞ < δ` uniformly over
  `x ∈ 𝓜` for large `N` (making rigorous the non-injective `Φ_N = Φ ∘ π_N⁻¹` step in Appendix A.4
  via Tietze extension + polygonal reconstruction).
- `Papers.arxiv_2512_05089.shallowFeedforwardEval`: shallow feedforward neural network evaluation
  `z ↦ ∑ j : Fin K, a_j * σ(⟪w_j, z⟫ + θ_j)` on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2512_05089.shallowFeedforwardANN`: canonical realization of any shallow
  feedforward network as a depth-2 `NeuralNetwork.ANN`.
- `Papers.arxiv_2512_05089.exists_universal_approx_sigmoidal_on_perceptualSet`: Theorem 4.2
  for arbitrary continuous sigmoidal activations `σ : ℝ → ℝ` (Cybenko 1989 / Hornik 1991),
  yielding both point-wise `< ε` and supremum `< ε` bounds over `𝓜`.
- `Papers.arxiv_2512_05089.exists_universal_approx_ann_on_perceptualSet`: Theorem 4.2 formulated
  directly with `NeuralNetwork.ANN.realizeEuclidScalar` for any continuous sigmoidal activation
  (including `Real.logisticSigmoid`).
- `Papers.arxiv_2512_05089.exists_universal_approx_relu_on_perceptualSet`: Theorem 4.2 for
  ReLU ridge networks (`Real.reluRidgeNet`).

## Source correspondence

- Section 4.1 & Appendix A.3 (Proposition 4.1):
  `uniformContinuousOn_of_isCompact`, `exists_modulus_of_continuousOn_isCompact`.
- Section 4.2 & Appendix A.4 (Theorem 4.2):
  `uniformGridNode`, `uniformGridEval`, `polygonalReconstruct`,
  `exists_uniformGrid_polygonalReconstruct_dist_lt`, `shallowFeedforwardEval`,
  `shallowFeedforwardANN`, `exists_shallowFeedforward_approx_of_isCompact_sigmoidal`,
  `exists_universal_approx_sigmoidal_on_perceptualSet`,
  `exists_universal_approx_ann_on_perceptualSet`,
  `exists_universal_approx_logistic_ann_on_perceptualSet`,
  `exists_universal_approx_relu_on_perceptualSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_05089

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Proposition 4.1: Uniform continuity of perceptual functionals -/

/-- **Uniform Continuity on a Compact Perceptual Manifold**:
if `𝓜` is a compact subset of a pseudometric space `E` (in particular `E = C([0, T], ℝ)`) and
`Φ : E → ℝ` is continuous on `𝓜`, then `Φ` is uniformly continuous on `𝓜`. -/
theorem uniformContinuousOn_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {M : Set E} (hM : IsCompact M) {Φ : E → ℝ} (hΦ : ContinuousOn Φ M) :
    UniformContinuousOn Φ M :=
  hM.uniformContinuousOn_of_continuous hΦ

/-- Explicit `ε`–`δ` modulus form of Heine–Cantor uniform continuity on a compact set `M`:
for every `ε > 0` there exists `δ > 0` such that `‖x - y‖ < δ` implies `|Φ x - Φ y| < ε`
for all `x, y ∈ M`. -/
theorem exists_modulus_of_continuousOn_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} (hM : IsCompact M) {Φ : E → ℝ} (hΦ : ContinuousOn Φ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ < δ → |Φ x - Φ y| < ε := by
  have hunif := Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_of_isCompact hM hΦ) ε hε
  rcases hunif with ⟨δ, hδ, hmod⟩
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  simpa [Real.dist_eq, dist_eq_norm] using hmod x hx y hy (by simpa [dist_eq_norm] using hxy)

/-! ### 2. Uniform grid discretization `π_N` and polygonal reconstruction `R_N` -/

/-- The `k`-th uniform grid node `k * T / N ∈ [0, T]` for `k : Fin (N + 1)` (at `N = 0`,
`0 / 0 = 0`, which belongs to `[0, T]` whenever `0 ≤ T`). -/
def uniformGridNode {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (k : Fin (N + 1)) : SignalTime T :=
  ⟨(k : ℝ) * (T / (N : ℝ)), by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hT]
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      refine ⟨by positivity, ?_⟩
      calc
        (k : ℝ) * (T / (N : ℝ)) = T * ((k : ℝ) / (N : ℝ)) := by ring
        _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one hNpos).mpr hk_le) hT
        _ = T := mul_one T⟩

@[simp]
theorem coe_uniformGridNode {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (k : Fin (N + 1)) :
    (uniformGridNode hT N k : ℝ) = (k : ℝ) * (T / (N : ℝ)) := by
  rfl

/-- Uniform grid sampling map `π_N : C([0, T], ℝ) → EuclideanSpace ℝ (Fin (N + 1))` evaluating a
continuous signal at the `N + 1` uniform nodes in `[0, T]`. -/
def uniformGridEval {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (x : SignalSpace T) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (fun k : Fin (N + 1) ↦ x (uniformGridNode hT N k))

@[simp]
theorem uniformGridEval_apply {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (x : SignalSpace T) (k : Fin (N + 1)) :
    uniformGridEval hT N x k = x (uniformGridNode hT N k) := by
  rfl

/-- Continuity of the uniform grid sampling map `π_N`. -/
theorem continuous_uniformGridEval {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    Continuous (uniformGridEval hT N) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  exact continuous_eval_const (uniformGridNode hT N k)

/-- Explicit Euclidean Lipschitz bound `‖π_N(x) - π_N(y)‖₂ ≤ √(N + 1) ‖x - y‖_∞`. -/
theorem norm_uniformGridEval_sub_le {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (x y : SignalSpace T) :
    ‖uniformGridEval hT N x - uniformGridEval hT N y‖ ≤
      Real.sqrt ((N + 1 : ℕ) : ℝ) * ‖x - y‖ := by
  have hsq : ‖uniformGridEval hT N x - uniformGridEval hT N y‖ ^ 2 ≤
      ((N + 1 : ℕ) : ℝ) * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ k : Fin (N + 1), ‖(uniformGridEval hT N x - uniformGridEval hT N y) k‖ ^ 2)
          ≤ ∑ _k : Fin (N + 1), ‖x - y‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk : ‖(x - y) (uniformGridNode hT N k)‖ ≤ ‖x - y‖ :=
              ContinuousMap.norm_coe_le_norm (x - y) (uniformGridNode hT N k)
            exact pow_le_pow_left₀ (norm_nonneg _) hk 2
      _ = ((N + 1 : ℕ) : ℝ) * ‖x - y‖ ^ 2 := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Extend a finite sample vector `z : EuclideanSpace ℝ (Fin (N + 1))` to `ℕ → ℝ`. -/
private def extendSamples {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) (k : ℕ) : ℝ :=
  if hk : k < N + 1 then z ⟨k, hk⟩ else 0

private lemma continuous_extendSamples (N : ℕ) :
    Continuous (extendSamples (N := N)) := by
  refine continuous_pi fun k ↦ ?_
  dsimp [extendSamples]
  split_ifs with hk
  · exact (continuous_apply (⟨k, hk⟩ : Fin (N + 1))).comp (PiLp.continuous_ofLp 2 _)
  · exact continuous_const

/-- Piecewise-affine (polygonal) signal reconstruction `R_N : ℝ^{N+1} → C([0, T], ℝ)` from uniform
grid samples: for `T ≤ 0` or `N = 0` it reconstructs the constant signal `z 0`, and for `T > 0`,
`N ≥ 1` it applies `TauCeti.polygonalInterpolation` on grid step `T / N`. -/
def polygonalReconstruct (T : ℝ) (N : ℕ) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    SignalSpace T :=
  if T ≤ 0 ∨ N = 0 then
    ContinuousMap.const (SignalTime T) (z 0)
  else
    ContinuousMap.mk
      (fun t : SignalTime T ↦
        TauCeti.polygonalInterpolation (E := ℝ) 0 (T / (N : ℝ)) N (extendSamples z) t.1)
      (by
        have h1 : Continuous (fun t : SignalTime T ↦ (extendSamples z, (t : ℝ))) :=
          continuous_const.prodMk continuous_subtype_val
        exact (TauCeti.continuous_polygonalInterpolation (E := ℝ) 0 (T / (N : ℝ)) N).comp h1)

/-- Continuity of `polygonalReconstruct T N : EuclideanSpace ℝ (Fin (N + 1)) → C([0, T], ℝ)` with
respect to the supremum norm. -/
theorem continuous_polygonalReconstruct (T : ℝ) (N : ℕ) :
    Continuous (polygonalReconstruct T N) := by
  by_cases hcond : T ≤ 0 ∨ N = 0
  · have heq : polygonalReconstruct T N =
        fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ ContinuousMap.const (SignalTime T) (z 0) := by
      ext z t
      simp [polygonalReconstruct, hcond]
    rw [heq]
    exact ContinuousMap.continuous_const'.comp
      ((continuous_apply (0 : Fin (N + 1))).comp (PiLp.continuous_ofLp 2 _))
  · have hjoint : Continuous (fun q : EuclideanSpace ℝ (Fin (N + 1)) × SignalTime T ↦
        TauCeti.polygonalInterpolation (E := ℝ) 0 (T / (N : ℝ)) N
          (extendSamples q.1) (q.2 : ℝ)) := by
      have harg : Continuous (fun q : EuclideanSpace ℝ (Fin (N + 1)) × SignalTime T ↦
          (extendSamples q.1, (q.2 : ℝ))) :=
        ((continuous_extendSamples N).comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      exact (TauCeti.continuous_polygonalInterpolation (E := ℝ) 0 (T / (N : ℝ)) N).comp harg
    let F : C(EuclideanSpace ℝ (Fin (N + 1)) × SignalTime T, ℝ) := ContinuousMap.mk _ hjoint
    have heq : polygonalReconstruct T N = ContinuousMap.curry F := by
      ext z t
      simp [polygonalReconstruct, hcond, F]
    rw [heq]
    exact (ContinuousMap.curry F).continuous

/-- Pointwise approximation error bound for polygonal reconstruction on `[0, T]` when `T > 0` and
adjacent grid oscillations are `< δ / 2`. -/
private lemma norm_sub_polygonalReconstruct_lt_of_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {x : SignalSpace T} {δ : ℝ} (hδ : 0 < δ)
    (hosc : ∀ t₁ t₂ : SignalTime T, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ T / (N : ℝ) → |x t₁ - x t₂| < δ / 2) :
    ‖x - polygonalReconstruct T N (uniformGridEval hT.le N x)‖ < δ := by
  have hcond : ¬ (T ≤ 0 ∨ N = 0) := by
    push Not
    exact ⟨hT, hN.ne'⟩
  rw [ContinuousMap.norm_lt_iff _ hδ]
  intro t
  let h : ℝ := T / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos hT hNpos
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hNpos.ne'
  have hrec : polygonalReconstruct T N (uniformGridEval hT.le N x) t =
      TauCeti.polygonalInterpolation (E := ℝ) 0 h N
        (extendSamples (uniformGridEval hT.le N x)) t.1 := by
    simp [polygonalReconstruct, hcond, h]
  rcases eq_or_lt_of_le t.2.2 with htT | htT
  · have hgrid := TauCeti.polygonalInterpolation_apply_grid (E := ℝ)
      (a := 0) (h := h) (N := N) (k := N)
      (extendSamples (uniformGridEval hT.le N x)) hh le_rfl
    have htval : (t : ℝ) = 0 + (N : ℝ) * h := by linarith
    have hext : extendSamples (uniformGridEval hT.le N x) N = x t := by
      simp only [extendSamples, lt_add_one N, ↓reduceDIte, uniformGridEval_apply]
      congr 1
      ext
      simp [coe_uniformGridNode, h, htT, hNh]
    rw [ContinuousMap.sub_apply, hrec, htval, hgrid, hext, sub_self, norm_zero]
    exact hδ
  · let k : ℕ := ⌊(t : ℝ) / h⌋₊
    have ht_nonneg : 0 ≤ (t : ℝ) / h := div_nonneg t.2.1 hh.le
    have hk_lt_real : (t : ℝ) / h < (N : ℝ) := (div_lt_iff₀ hh).mpr (by linarith)
    have hk_lt : k < N := by
      have hle : (k : ℝ) ≤ (t : ℝ) / h := Nat.floor_le ht_nonneg
      exact_mod_cast hle.trans_lt hk_lt_real
    have ht_lo : (k : ℝ) * h ≤ (t : ℝ) := (le_div_iff₀ hh).mp (Nat.floor_le ht_nonneg)
    have ht_hi : (t : ℝ) ≤ ((k : ℝ) + 1) * h :=
      le_of_lt ((div_lt_iff₀ hh).mp (by simpa [k] using Nat.lt_floor_add_one ((t : ℝ) / h)))
    have hcell : (t : ℝ) ∈ Set.Icc (0 + (k : ℝ) * h) (0 + ((k : ℝ) + 1) * h) := by
      refine ⟨?_, ?_⟩ <;> linarith
    have hpoly := TauCeti.polygonalInterpolation_eq_of_mem_Icc (E := ℝ)
      (a := 0) (h := h) (N := N) (k := k) (t := (t : ℝ))
      (extendSamples (uniformGridEval hT.le N x)) hh hk_lt hcell
    let tk : SignalTime T := uniformGridNode hT.le N ⟨k, by omega⟩
    let tk1 : SignalTime T := uniformGridNode hT.le N ⟨k + 1, by omega⟩
    have hext0 : extendSamples (uniformGridEval hT.le N x) k = x tk := by
      simp [extendSamples, show k < N + 1 by omega, tk]
    have hext1 : extendSamples (uniformGridEval hT.le N x) (k + 1) = x tk1 := by
      simp [extendSamples, show k + 1 < N + 1 by omega, tk1]
    set α : ℝ := ((t : ℝ) - (k : ℝ) * h) / h
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hh.le
    have hα1 : α ≤ 1 := (div_le_one hh).mpr (by linarith)
    have hval : polygonalReconstruct T N (uniformGridEval hT.le N x) t =
        (1 - α) * x tk + α * x tk1 := by
      rw [hrec, hpoly, hext0, hext1]
      simp only [zero_add, smul_eq_mul, α]
      ring
    have hdt0 : |(t : ℝ) - (tk : ℝ)| ≤ h := by
      have htk : (tk : ℝ) = (k : ℝ) * h := by simp [tk, coe_uniformGridNode, h]
      rw [htk, abs_of_nonneg (by linarith)]
      linarith
    have hdt1 : |(t : ℝ) - (tk1 : ℝ)| ≤ h := by
      have htk1 : (tk1 : ℝ) = ((k : ℝ) + 1) * h := by
        simp [tk1, coe_uniformGridNode, h]
      rw [htk1, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have h1 : |x t - x tk| < δ / 2 := hosc t tk hdt0
    have h2 : |x t - x tk1| < δ / 2 := hosc t tk1 hdt1
    rw [ContinuousMap.sub_apply, hval, Real.norm_eq_abs]
    have hsplit : x t - ((1 - α) * x tk + α * x tk1) =
        (1 - α) * (x t - x tk) + α * (x t - x tk1) := by ring
    rw [hsplit]
    calc
      |(1 - α) * (x t - x tk) + α * (x t - x tk1)|
          ≤ |(1 - α) * (x t - x tk)| + |α * (x t - x tk1)| := abs_add_le _ _
      _ = (1 - α) * |x t - x tk| + α * |x t - x tk1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
      _ ≤ (1 - α) * (δ / 2) + α * (δ / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left h1.le (by linarith))
              (mul_le_mul_of_nonneg_left h2.le hα0)
      _ = δ / 2 := by ring
      _ < δ := half_lt_self hδ

/-- **Uniform Sampling Discretization Lemma**: on any compact set `𝓜 ⊆ C([0, T], ℝ)` with
`0 ≤ T`, for every `δ > 0` there exists `N ≥ 1` such that every `x ∈ 𝓜` is reconstructed from
its finite uniform sample vector `π_N(x) ∈ ℝ^{N+1}` within supremum error
`‖x - R_N(π_N(x))‖_∞ < δ`. -/
theorem exists_uniformGrid_polygonalReconstruct_dist_lt {T : ℝ} (hT : 0 ≤ T)
    {M : Set (SignalSpace T)} (hM : IsCompact M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ x ∈ M, ‖x - polygonalReconstruct T N (uniformGridEval hT N x)‖ < δ := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · refine ⟨1, Nat.one_pos, fun x _ ↦ ?_⟩
    rw [ContinuousMap.norm_lt_iff _ hδ]
    intro t
    have ht_eq : t = uniformGridNode (T := 0) le_rfl 1 0 := by
      ext
      simp [le_antisymm t.2.2 t.2.1]
    have hrec : polygonalReconstruct 0 1 (uniformGridEval le_rfl 1 x) t = x t := by
      simp [polygonalReconstruct, ← ht_eq]
    rw [ContinuousMap.sub_apply, hrec, sub_self, norm_zero]
    exact hδ
  · have hequi : Equicontinuous (fun x : M ↦ ⇑(x : SignalSpace T)) :=
      IsCompact.equicontinuous hM
    have hunif : UniformEquicontinuous (fun x : M ↦ ⇑(x : SignalSpace T)) :=
      CompactSpace.uniformEquicontinuous_of_equicontinuous hequi
    rw [Metric.uniformEquicontinuous_iff] at hunif
    obtain ⟨η, hη, hmod⟩ := hunif (δ / 2) (half_pos hδ)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (T / η)
    have hN : 0 < N := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN_gt
      linarith [div_pos hTpos hη]
    have hstep : T / (N : ℝ) < η := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_lt_iff₀ hNpos]
      have h1 := (div_lt_iff₀ hη).mp hN_gt
      linarith
    refine ⟨N, hN, fun x hx ↦ ?_⟩
    refine norm_sub_polygonalReconstruct_lt_of_pos hTpos hN hδ fun t₁ t₂ ht ↦ ?_
    have hdist : dist t₁ t₂ < η := by
      simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_le_of_lt ht hstep
    simpa [Real.dist_eq] using hmod t₁ t₂ hdist ⟨x, hx⟩

/-! ### 3. Shallow feedforward networks and `NeuralNetwork.ANN` realization -/

/-- Evaluation of a single-hidden-layer feedforward network `N_ε : ℝ^d → ℝ` with activation
`σ : ℝ → ℝ`, hidden width `K`, output weights `a : Fin K → ℝ`, input weights
`w : Fin K → EuclideanSpace ℝ (Fin d)`, and hidden biases `θ : Fin K → ℝ` (Cybenko 1989 /
Hornik 1991). -/
def shallowFeedforwardEval {d K : ℕ} (σ : ℝ → ℝ) (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin K, a j * σ (⟪w j, z⟫ + θ j)

theorem shallowFeedforwardEval_def {d K : ℕ} (σ : ℝ → ℝ) (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shallowFeedforwardEval σ a w θ z = ∑ j : Fin K, a j * σ (⟪w j, z⟫ + θ j) := by
  rfl

/-- Every continuous activation `σ` induces a continuous `shallowFeedforwardEval`. -/
theorem continuous_shallowFeedforwardEval {d K : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (a : Fin K → ℝ) (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ) :
    Continuous (shallowFeedforwardEval σ a w θ) := by
  simp_rw [funext (shallowFeedforwardEval_def σ a w θ)]
  fun_prop

/-- Canonical depth-2 `NeuralNetwork.ANN` realizing `shallowFeedforwardEval σ a w θ` on
`EuclideanSpace ℝ (Fin d)` (`inDim = d`, `outDim = 1`, `hiddenDim = [K]`). -/
def shallowFeedforwardANN {d K : ℕ} (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ) : NeuralNetwork.ANN :=
  let L₁ : NeuralNetwork.AffineLayer d K :=
    { weight := Matrix.of fun j i ↦ w j i
      bias := θ }
  let L₂ : NeuralNetwork.AffineLayer K 1 :=
    { weight := Matrix.of fun _ j ↦ a j
      bias := 0 }
  ⟨d, 1, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

@[simp]
theorem inDim_shallowFeedforwardANN {d K : ℕ} (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ) :
    (shallowFeedforwardANN a w θ).inDim = d := by
  rfl

@[simp]
theorem outDim_shallowFeedforwardANN {d K : ℕ} (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ) :
    (shallowFeedforwardANN a w θ).outDim = 1 := by
  rfl

@[simp]
theorem length_shallowFeedforwardANN {d K : ℕ} (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ) :
    (shallowFeedforwardANN a w θ).length = 2 := by
  rfl

/-- `shallowFeedforwardANN` evaluates on `EuclideanSpace ℝ (Fin d)` to `shallowFeedforwardEval`. -/
theorem realizeEuclidScalar_shallowFeedforwardANN {d K : ℕ} (σ : ℝ → ℝ) (a : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (shallowFeedforwardANN a w θ).realizeEuclidScalar σ
        (inDim_shallowFeedforwardANN a w θ) (outDim_shallowFeedforwardANN a w θ) z =
      shallowFeedforwardEval σ a w θ z := by
  simp only [shallowFeedforwardANN, NeuralNetwork.ANN.realizeEuclidScalar_apply,
    NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk, NeuralNetwork.castVec_rfl,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply, shallowFeedforwardEval_def,
    Fin.cast_eq_self]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-! ### 4. Euclidean Cybenko UAT and Theorem 4.2 -/

/-- Finite-dimensional Cybenko Universal Approximation Theorem on compact subsets
`C ⊆ EuclideanSpace ℝ (Fin d)` (deduced from
`ContinuousMap.dense_shallowNetwork_dual_restrict_of_isCompact` via `InnerProductSpace.toDual`). -/
theorem exists_shallowFeedforward_approx_of_isCompact_sigmoidal {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g C)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_sig : Real.IsSigmoidal σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (a : Fin K → ℝ) (w : Fin K → EuclideanSpace ℝ (Fin d))
      (θ : Fin K → ℝ),
      ∀ z ∈ C, |g z - shallowFeedforwardEval σ a w θ z| < ε := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨1, Nat.one_pos, 0, 0, 0, fun z hz ↦ False.elim hz⟩
  · have hcompC : CompactSpace C := isCompact_iff_compactSpace.mp hC
    have hneC : Nonempty C := hCne.to_subtype
    let mE : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel (EuclideanSpace ℝ (Fin d))
    have hbE : @BorelSpace (EuclideanSpace ℝ (Fin d)) _ mE := ⟨rfl⟩
    let gC : C(C, ℝ) := ContinuousMap.mk (C.domRestrict g)
      (continuousOn_iff_continuous_domRestrict.mp hg)
    have hdense := @ContinuousMap.dense_shallowNetwork_dual_restrict_of_isCompact
      (EuclideanSpace ℝ (Fin d)) _ _ mE hbE _ _ C hC hCne σ hσ_cont hσ_sig
    rw [Metric.dense_iff] at hdense
    obtain ⟨net, hnet_ball, hnet_mem⟩ := hdense gC ε hε
    rcases hnet_mem with ⟨K, hKpos, a, θ, fDual, hnet_eq⟩
    have hexists_w : ∀ j : Fin K, ∃ wj : EuclideanSpace ℝ (Fin d),
        ∀ z : C, (fDual j).1 z = ⟪wj, (z : EuclideanSpace ℝ (Fin d))⟫ := by
      intro j
      rcases (fDual j).2 with ⟨L, hL⟩
      refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L, fun z ↦ ?_⟩
      rw [← hL]
      simp [InnerProductSpace.toDual_symm_apply]
    choose w hw using hexists_w
    refine ⟨K, hKpos, a, w, θ, fun z hz ↦ ?_⟩
    have hdist_lt : dist net gC < ε := by simpa [Metric.mem_ball] using hnet_ball
    have hpt : |g z - net ⟨z, hz⟩| < ε := by
      have h := (ContinuousMap.dist_lt_iff hε).mp hdist_lt ⟨z, hz⟩
      simpa [gC, Real.dist_eq, abs_sub_comm] using h
    have heval : net ⟨z, hz⟩ = shallowFeedforwardEval σ a w θ z := by
      rw [hnet_eq ⟨z, hz⟩, shallowFeedforwardEval_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw j ⟨z, hz⟩]
    rwa [heval] at hpt

/-- Supremum (`sSup`) bound helper: on a compact set `M`, if a continuous error function is
strictly `< ε` at every point of `M`, then `sSup` of the error over `M` is strictly `< ε`
(including when `M = ∅`, since `sSup ∅ = 0 < ε`). -/
theorem sSup_abs_sub_lt_of_forall_lt {E : Type*} [TopologicalSpace E] {M : Set E}
    (hM : IsCompact M) {Φ Ψ : E → ℝ} (hΦ : ContinuousOn Φ M) (hΨ : ContinuousOn Ψ M)
    {ε : ℝ} (hε : 0 < ε) (hlt : ∀ x ∈ M, |Φ x - Ψ x| < ε) :
    sSup ((fun x ↦ |Φ x - Ψ x|) '' M) < ε := by
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · simpa using hε
  · have hcont : ContinuousOn (fun x ↦ |Φ x - Ψ x|) M := (hΦ.sub hΨ).abs
    obtain ⟨xMax, hxMax, hmax⟩ := hM.exists_isMaxOn hMne hcont
    have hbdd : BddAbove ((fun x ↦ |Φ x - Ψ x|) '' M) := by
      refine ⟨|Φ xMax - Ψ xMax|, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hmax hx
    have hle : sSup ((fun x ↦ |Φ x - Ψ x|) '' M) ≤ |Φ xMax - Ψ xMax| := by
      rw [csSup_le_iff hbdd (hMne.image _)]
      rintro _ ⟨x, hx, rfl⟩
      exact hmax hx
    exact lt_of_le_of_lt hle (hlt xMax hxMax)

/-- **Universal Approximation on a Compact Perceptual Manifold (Sigmoidal Networks)**: let `0 ≤ T`,
let `𝓜 ⊆ C([0, T], ℝ)` be compact, let `Φ : C([0, T], ℝ) → ℝ` be continuous on `𝓜`, and let
`σ : ℝ → ℝ` be any continuous sigmoidal activation (Cybenko 1989 / Hornik 1991). Then for every
`ε > 0`, there exist a finite embedding dimension `N ≥ 1` (producing the continuous uniform grid
projection `π_N = uniformGridEval hT N : C([0, T], ℝ) → ℝ^{N+1}`) and a shallow feedforward
neural network `N_ε = shallowFeedforwardEval σ a w θ : ℝ^{N+1} → ℝ` such that
`|Φ(x) - N_ε(π_N(x))| < ε` for all `x ∈ 𝓜` and `sup_{x ∈ 𝓜} |Φ(x) - N_ε(π_N(x))| < ε`. -/
theorem exists_universal_approx_sigmoidal_on_perceptualSet {T : ℝ} (hT : 0 ≤ T)
    {M : Set (SignalSpace T)} (hM : IsCompact M)
    {Φ : SignalSpace T → ℝ} (hΦ : ContinuousOn Φ M)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_sig : Real.IsSigmoidal σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K)
      (a : Fin K → ℝ) (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (θ : Fin K → ℝ),
      (∀ x ∈ M, |Φ x - shallowFeedforwardEval σ a w θ (uniformGridEval hT N x)| < ε) ∧
      sSup ((fun x ↦ |Φ x - shallowFeedforwardEval σ a w θ (uniformGridEval hT N x)|) '' M) <
        ε := by
  let fM : C(M, ℝ) := ContinuousMap.mk (M.domRestrict Φ)
    (continuousOn_iff_continuous_domRestrict.mp hΦ)
  obtain ⟨Φext, hΦext_restrict⟩ := ContinuousMap.exists_restrict_eq hM.isClosed fM
  have hΦext_eq : ∀ x (hx : x ∈ M), Φext x = Φ x := fun x hx ↦ by
    have h := congrFun (congrArg DFunLike.coe hΦext_restrict) ⟨x, hx⟩
    simpa [fM] using h
  have hunif_around_M : ∃ δ > 0, ∀ x ∈ M, ∀ y : SignalSpace T,
      ‖x - y‖ < δ → |Φext x - Φext y| < ε / 2 := by
    rcases M.eq_empty_or_nonempty with rfl | _
    · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
    · have hopen : ∀ x ∈ M, ∃ r > 0, ∀ y : SignalSpace T,
          dist y x < r → |Φext y - Φext x| < ε / 4 := by
        intro x _
        exact Metric.continuousAt_iff.mp Φext.continuous.continuousAt (ε / 4) (by linarith)
      choose r hrpos hr using fun x : M ↦ hopen x.1 x.2
      obtain ⟨s, hcov⟩ := hM.elim_finite_subcover
        (fun x : M ↦ Metric.ball x.1 (r x / 2))
        (fun _ ↦ Metric.isOpen_ball)
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrpos ⟨x, hx⟩))⟩)
      by_cases hs : s.Nonempty
      · let δ : ℝ := s.inf' hs fun x ↦ r x / 2
        have hδpos : 0 < δ := (Finset.lt_inf'_iff hs).mpr fun x _ ↦ half_pos (hrpos x)
        refine ⟨δ, hδpos, fun x hx y hxy ↦ ?_⟩
        obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hcov hx)
        have hδ_le : δ ≤ r z / 2 := Finset.inf'_le _ hzs
        have hxz' : dist x z.1 < r z / 2 := Metric.mem_ball.mp hxz
        have hyz : dist y z.1 < r z := by
          calc
            dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
            _ < δ + r z / 2 := add_lt_add (by simpa [dist_comm, dist_eq_norm] using hxy) hxz'
            _ ≤ r z / 2 + r z / 2 := add_le_add hδ_le le_rfl
            _ = r z := add_halves (r z)
        have h1 : |Φext x - Φext z.1| < ε / 4 :=
          hr z x (lt_trans hxz' (half_lt_self (hrpos z)))
        have h2 : |Φext y - Φext z.1| < ε / 4 := hr z y hyz
        have htri := abs_sub_le (Φext x) (Φext z.1) (Φext y)
        rw [abs_sub_comm (Φext z.1) (Φext y)] at htri
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (by simpa using hcov hx)⟩
  obtain ⟨δ, hδpos, hδmod⟩ := hunif_around_M
  obtain ⟨N, hNpos, hdisc⟩ := exists_uniformGrid_polygonalReconstruct_dist_lt hT hM hδpos
  let C : Set (EuclideanSpace ℝ (Fin (N + 1))) := uniformGridEval hT N '' M
  have hC : IsCompact C := hM.image (continuous_uniformGridEval hT N)
  let ΦN : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun z ↦ Φext (polygonalReconstruct T N z)
  have hΦN : Continuous ΦN := Φext.continuous.comp (continuous_polygonalReconstruct T N)
  obtain ⟨K, hKpos, a, w, θ, huat⟩ := exists_shallowFeedforward_approx_of_isCompact_sigmoidal
    hC hΦN.continuousOn hσ_cont hσ_sig (half_pos hε)
  have hpt : ∀ x ∈ M, |Φ x - shallowFeedforwardEval σ a w θ (uniformGridEval hT N x)| < ε := by
    intro x hx
    have h1 : |Φ x - ΦN (uniformGridEval hT N x)| < ε / 2 := by
      rw [← hΦext_eq x hx]
      exact hδmod x hx (polygonalReconstruct T N (uniformGridEval hT N x)) (hdisc x hx)
    have h2 : |ΦN (uniformGridEval hT N x) -
        shallowFeedforwardEval σ a w θ (uniformGridEval hT N x)| < ε / 2 :=
      huat (uniformGridEval hT N x) ⟨x, hx, rfl⟩
    have htri := abs_sub_le (Φ x) (ΦN (uniformGridEval hT N x))
      (shallowFeedforwardEval σ a w θ (uniformGridEval hT N x))
    linarith
  have hΨ_cont : Continuous (fun x ↦ shallowFeedforwardEval σ a w θ (uniformGridEval hT N x)) :=
    (continuous_shallowFeedforwardEval hσ_cont a w θ).comp (continuous_uniformGridEval hT N)
  exact ⟨N, K, hNpos, hKpos, a, w, θ, hpt,
    sSup_abs_sub_lt_of_forall_lt hM hΦ hΨ_cont.continuousOn hε hpt⟩

/-- **Universal Approximation for Bundled `NeuralNetwork.ANN` Architectures**: for every compact
perceptual set `𝓜 ⊆ C([0, T], ℝ)`, continuous functional `Φ` on `𝓜`, continuous sigmoidal
activation `σ : ℝ → ℝ`, and `ε > 0`, there exist `N ≥ 1` and a depth-2 `NeuralNetwork.ANN`
`net` (`net.inDim = N + 1`, `net.outDim = 1`) whose Euclidean realization approximates `Φ` within
`< ε` uniformly on `𝓜`. -/
theorem exists_universal_approx_ann_on_perceptualSet {T : ℝ} (hT : 0 ≤ T)
    {M : Set (SignalSpace T)} (hM : IsCompact M)
    {Φ : SignalSpace T → ℝ} (hΦ : ContinuousOn Φ M)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_sig : Real.IsSigmoidal σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N) (net : NeuralNetwork.ANN)
      (hin : net.inDim = N + 1) (hout : net.outDim = 1),
      net.length = 2 ∧
      (∀ x ∈ M, |Φ x - net.realizeEuclidScalar σ hin hout (uniformGridEval hT N x)| < ε) ∧
      sSup ((fun x ↦ |Φ x - net.realizeEuclidScalar σ hin hout (uniformGridEval hT N x)|) '' M) <
        ε := by
  obtain ⟨N, K, hNpos, _, a, w, θ, hpt, hsup⟩ :=
    exists_universal_approx_sigmoidal_on_perceptualSet hT hM hΦ hσ_cont hσ_sig hε
  refine ⟨N, hNpos, shallowFeedforwardANN a w θ,
    inDim_shallowFeedforwardANN a w θ, outDim_shallowFeedforwardANN a w θ,
    length_shallowFeedforwardANN a w θ, ?_, ?_⟩
  · intro x hx
    rw [realizeEuclidScalar_shallowFeedforwardANN]
    exact hpt x hx
  · simp_rw [realizeEuclidScalar_shallowFeedforwardANN]
    exact hsup

/-- Specialization of compact-manifold universal approximation to the standard logistic sigmoid
`Real.logisticSigmoid (t) = (1 + exp(-t))⁻¹`. -/
theorem exists_universal_approx_logistic_ann_on_perceptualSet {T : ℝ} (hT : 0 ≤ T)
    {M : Set (SignalSpace T)} (hM : IsCompact M)
    {Φ : SignalSpace T → ℝ} (hΦ : ContinuousOn Φ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N) (net : NeuralNetwork.ANN)
      (hin : net.inDim = N + 1) (hout : net.outDim = 1),
      net.length = 2 ∧
      (∀ x ∈ M,
        |Φ x - net.realizeEuclidScalar Real.logisticSigmoid hin hout
          (uniformGridEval hT N x)| < ε) ∧
      sSup ((fun x ↦
        |Φ x - net.realizeEuclidScalar Real.logisticSigmoid hin hout
          (uniformGridEval hT N x)|) '' M) < ε :=
  exists_universal_approx_ann_on_perceptualSet hT hM hΦ
    Real.continuous_logisticSigmoid Real.isSigmoidal_logisticSigmoid hε

/-- **Universal Approximation for ReLU Ridge Networks**: universal approximation on compact
perceptual manifolds `𝓜 ⊆ C([0, T], ℝ)` via `Real.reluRidgeNet` composed with `uniformGridEval`. -/
theorem exists_universal_approx_relu_on_perceptualSet {T : ℝ} (hT : 0 ≤ T)
    {M : Set (SignalSpace T)} (hM : IsCompact M)
    {Φ : SignalSpace T → ℝ} (hΦ : ContinuousOn Φ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < N) (c : Fin K → ℝ)
      (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (b : Fin K → ℝ) (bias : ℝ),
      (∀ x ∈ M, |Φ x - Real.reluRidgeNet c w b bias (uniformGridEval hT N x)| < ε) ∧
      sSup ((fun x ↦ |Φ x - Real.reluRidgeNet c w b bias (uniformGridEval hT N x)|) '' M) < ε := by
  obtain ⟨N, K₀, hNpos, _, a₀, w₀, θ₀, hpt₀, _⟩ :=
    exists_universal_approx_sigmoidal_on_perceptualSet hT hM hΦ
      Real.continuous_logisticSigmoid Real.isSigmoidal_logisticSigmoid (half_pos hε)
  let C : Set (EuclideanSpace ℝ (Fin (N + 1))) := uniformGridEval hT N '' M
  have hC : IsCompact C := hM.image (continuous_uniformGridEval hT N)
  let g : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    shallowFeedforwardEval Real.logisticSigmoid a₀ w₀ θ₀
  have hg : Continuous g :=
    continuous_shallowFeedforwardEval Real.continuous_logisticSigmoid a₀ w₀ θ₀
  obtain ⟨K, c, w, b, bias, hrelu⟩ :=
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hC hg.continuousOn (half_pos hε)
  have hpt : ∀ x ∈ M, |Φ x - Real.reluRidgeNet c w b bias (uniformGridEval hT N x)| < ε := by
    intro x hx
    have h1 := hpt₀ x hx
    have h2 := hrelu (uniformGridEval hT N x) ⟨x, hx, rfl⟩
    have htri := abs_sub_le (Φ x) (g (uniformGridEval hT N x))
      (Real.reluRidgeNet c w b bias (uniformGridEval hT N x))
    linarith
  have hΨ_cont : Continuous (fun x ↦ Real.reluRidgeNet c w b bias (uniformGridEval hT N x)) :=
    (Real.continuous_reluRidgeNet c w b bias).comp (continuous_uniformGridEval hT N)
  exact ⟨N, K, hNpos, c, w, b, bias, hpt,
    sSup_abs_sub_lt_of_forall_lt hM hΦ hΨ_cont.continuousOn hε hpt⟩

end Papers.arxiv_2512_05089

end
