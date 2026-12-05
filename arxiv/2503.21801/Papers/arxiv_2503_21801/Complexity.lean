module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Alex Lamb, John Langford,
   "Efficient Joint Prediction of Multiple Future Tokens", arXiv:2503.21801,
   https://arxiv.org/abs/2503.21801. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity and Bottleneck Backpropagation of JTP (Theorem 4.1)

Formalization of Section 4.1 (`\label{thm:comp}`, Theorem 4.1 and its interpretation regime) of
Kwangjun Ahn, Alex Lamb, and John Langford, *Efficient Joint Prediction of Multiple Future Tokens*
(`arXiv:2503.21801`, `main.tex:436-461`).

## Main definitions

* `Papers.arxiv_2503_21801.jtpObjectiveFn` and `bottleneckCotangent`: differentiable composite
  JTP objective through hidden states `h_{0:T-1}` and its linearly aggregated bottleneck cotangent.
* `Papers.arxiv_2503_21801.TransformerDimensions`: fixed architectural widths
  `(dModel, dKey, dMLP, vocabSize, bwdFactor)` of the Transformer and JTP head.
* `Papers.arxiv_2503_21801.causalSelfAttnLayerFlops`, `mainTransformerFlops`, `jtpHeadFlops`,
  `jtpTotalFlops`: bottom-up arithmetic operation counts derived by summing per-token projections
  and causal query-key-value pairs over layers and sequence positions.
* `Papers.arxiv_2503_21801.jtpExtraGradientCount`, `jtpTotalGradientCount`,
  `jtpFlopsPerGradient`: distinct hidden-state gradient counts and FLOPs-per-gradient ratio.

## Main results

* `Papers.arxiv_2503_21801.hasFDerivAt_jtpObjectiveFn_bottleneck`: the Fréchet derivative of
  the full NTP + depth-`D` JTP loss with respect to main-Transformer parameters factors through a
  single evaluation of the main-Transformer Jacobian composed with the summed bottleneck cotangent,
  justifying the single main-Transformer backward pass in the proof of Theorem 4.1 (`main.tex:458`).
* `Papers.arxiv_2503_21801.theorem_comp_isTheta` and `theorem_comp`: **Theorem 4.1**
  (`\label{thm:comp}`, `main.tex:440-449`) proving `Θ`/`O` scaling of total computation
  `O(T² L + T D²)`, distinct gradients `O(T D)`, and FLOPs per gradient `O(T L / D + D)` along
  `atTop ×ˢ atTop ×ˢ atTop`, backed by explicit non-asymptotic two-sided bounds for all
  `T, L, D ≥ 1`.
* `Papers.arxiv_2503_21801.totalComp_le_of_depth_le_sqrt`, `flopsPerGrad_ge_two_sqrt`,
  `flopsPerGrad_eq_two_sqrt_iff`, and `flopsPerGrad_lt_ntp_iff`: the interpretation regime
  `D ∈ (1, c √(T L))` (`main.tex:451-455`).
-/

public section

namespace Papers.arxiv_2503_21801

open Asymptotics Filter
open scoped BigOperators

/-! ### Part 1: Bottleneck Backpropagation Factorization (`main.tex:458`) -/

section BottleneckBackprop

variable {Θ H : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Combined differentiable JTP objective as a function of main-Transformer parameters `θ`,
factoring through the `T` bottleneck hidden states `enc θ : Fin T → H` (`main.tex:193-212, 458`). -/
noncomputable def jtpObjectiveFn {T D : ℕ} (enc : Θ → Fin T → H)
    (ℓNTP : Fin T → H → ℝ) (ℓMTP : Fin T → Fin D → H → ℝ) (lam : ℝ) (θ : Θ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ℓNTP t (enc θ t) +
    lam * ((T : ℝ)⁻¹ * ∑ t : Fin T, (D : ℝ)⁻¹ * ∑ i : Fin D, ℓMTP t i (enc θ t))

/-- Aggregated bottleneck cotangent functional summing the NTP gradient and the `D` JTP gradients
at each hidden state `h_t` before backpropagating through the main Transformer (`main.tex:458`). -/
noncomputable def bottleneckCotangent {T D : ℕ} (lam : ℝ)
    (gNTP : Fin T → H →L[ℝ] ℝ) (gMTP : Fin T → Fin D → H →L[ℝ] ℝ) : (Fin T → H) →L[ℝ] ℝ :=
  ∑ t : Fin T,
    (((T : ℝ)⁻¹ • gNTP t + (lam * (T : ℝ)⁻¹ * (D : ℝ)⁻¹) • ∑ i : Fin D, gMTP t i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t))

/-- **Bottleneck Backpropagation Factorization** (Proof of Theorem 4.1, `main.tex:458`):
the Fréchet derivative of the full NTP + depth-`D` JTP objective at `θ` factors through a single
evaluation of the main-Transformer derivative `Denc`, composed with the linearly aggregated
bottleneck cotangent summing all `1 + D` gradients per token position. -/
theorem hasFDerivAt_jtpObjectiveFn_bottleneck {T D : ℕ}
    {enc : Θ → Fin T → H} {Denc : Θ →L[ℝ] (Fin T → H)} {θ : Θ}
    {ℓNTP : Fin T → H → ℝ} {gNTP : Fin T → H →L[ℝ] ℝ}
    {ℓMTP : Fin T → Fin D → H → ℝ} {gMTP : Fin T → Fin D → H →L[ℝ] ℝ}
    (lam : ℝ)
    (henc : HasFDerivAt enc Denc θ)
    (hNTP : ∀ t : Fin T, HasFDerivAt (ℓNTP t) (gNTP t) (enc θ t))
    (hMTP : ∀ (t : Fin T) (i : Fin D), HasFDerivAt (ℓMTP t i) (gMTP t i) (enc θ t)) :
    HasFDerivAt (jtpObjectiveFn enc ℓNTP ℓMTP lam)
      ((bottleneckCotangent lam gNTP gMTP).comp Denc) θ := by
  have hcoord : ∀ t : Fin T,
      HasFDerivAt (fun θ' ↦ enc θ' t)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc) θ := fun t ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).hasFDerivAt.comp θ henc
  have h1 : HasFDerivAt (fun θ' ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, ℓNTP t (enc θ' t))
      ((T : ℝ)⁻¹ • ∑ t : Fin T,
        (gNTP t).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc))
      θ := by
    have hsum : HasFDerivAt (fun θ' ↦ ∑ t : Fin T, ℓNTP t (enc θ' t))
        (∑ t : Fin T,
          (gNTP t).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc)) θ :=
      HasFDerivAt.fun_sum fun t _ ↦ (hNTP t).comp θ (hcoord t)
    simpa [smul_eq_mul] using hsum.const_mul (T : ℝ)⁻¹
  have h2 : HasFDerivAt
      (fun θ' ↦ lam * ((T : ℝ)⁻¹ * ∑ t : Fin T, (D : ℝ)⁻¹ * ∑ i : Fin D, ℓMTP t i (enc θ' t)))
      (lam • ((T : ℝ)⁻¹ • ∑ t : Fin T, (D : ℝ)⁻¹ • ∑ i : Fin D,
        (gMTP t i).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc))) θ := by
    have hinner : ∀ t : Fin T,
        HasFDerivAt (fun θ' ↦ (D : ℝ)⁻¹ * ∑ i : Fin D, ℓMTP t i (enc θ' t))
          ((D : ℝ)⁻¹ • ∑ i : Fin D,
            (gMTP t i).comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc)) θ := by
      intro t
      have hsi : HasFDerivAt (fun θ' ↦ ∑ i : Fin D, ℓMTP t i (enc θ' t))
          (∑ i : Fin D,
            (gMTP t i).comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc)) θ :=
        HasFDerivAt.fun_sum fun i _ ↦ (hMTP t i).comp θ (hcoord t)
      simpa [smul_eq_mul] using hsi.const_mul (D : ℝ)⁻¹
    have hsumt := HasFDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦ hinner t
    have hscaled := hsumt.const_mul (T : ℝ)⁻¹
    simpa [smul_eq_mul] using hscaled.const_mul lam
  have htotal := h1.add h2
  have hfun : (fun θ' ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, ℓNTP t (enc θ' t)) +
      (fun θ' ↦ lam * ((T : ℝ)⁻¹ * ∑ t : Fin T, (D : ℝ)⁻¹ * ∑ i : Fin D, ℓMTP t i (enc θ' t))) =
      jtpObjectiveFn enc ℓNTP ℓMTP lam := rfl
  have hderiv :
      (T : ℝ)⁻¹ • ∑ t : Fin T,
        (gNTP t).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc) +
      lam • ((T : ℝ)⁻¹ • ∑ t : Fin T, (D : ℝ)⁻¹ • ∑ i : Fin D,
        (gMTP t i).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ H) t).comp Denc)) =
      (bottleneckCotangent lam gNTP gMTP).comp Denc := by
    ext v
    simp only [bottleneckCotangent, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun, hderiv] at htotal
  exact htotal

end BottleneckBackprop

/-! ### Part 2: Bottom-Up Operational FLOP and Gradient Accounting (`main.tex:440-461`) -/

/-- Fixed architectural dimensions of a Transformer and its JTP head (model width, attention key
dimension, MLP hidden dimension, vocabulary size, and forward+backward pass multiplier). -/
@[ext]
structure TransformerDimensions where
  /-- Hidden state / embedding dimension `d`. -/
  dModel : ℕ
  /-- Positivity of model width. -/
  dModel_pos : 0 < dModel
  /-- Attention query/key dimension `d_k`. -/
  dKey : ℕ
  /-- Positivity of query/key dimension. -/
  dKey_pos : 0 < dKey
  /-- Feedforward MLP hidden width `d_mlp`. -/
  dMLP : ℕ
  /-- Positivity of MLP width. -/
  dMLP_pos : 0 < dMLP
  /-- Output vocabulary cardinality `|V|`. -/
  vocabSize : ℕ
  /-- Positivity of vocabulary size. -/
  vocabSize_pos : 0 < vocabSize
  /-- Forward+backward multiplier (e.g. `3` for 1 forward + 2× backward). -/
  bwdFactor : ℕ
  /-- Positivity of pass multiplier. -/
  bwdFactor_pos : 0 < bwdFactor

/-- Arithmetic operations for an inner product in `ℝ^d` (`d` multiplications + `d` additions). -/
def dotProductFlops (d : ℕ) : ℕ := 2 * d

/-- Arithmetic operations for a linear map `ℝ^{dIn} → ℝ^{dOut}`. -/
def linearProjFlops (dIn dOut : ℕ) : ℕ := 2 * dIn * dOut

/-- Arithmetic operations per causal query-key-value attention pair: one `dKey` inner product, one
scalar softmax normalization step, and one `dModel` weighted value accumulation. -/
def causalAttnPairFlops (dModel dKey : ℕ) : ℕ :=
  dotProductFlops dKey + 1 + 2 * dModel

/-- Per-token Q, K, V, and output projection operations in a self-attention layer. -/
def causalAttnTokenProjFlops (dModel dKey : ℕ) : ℕ :=
  2 * linearProjFlops dModel dKey + 2 * linearProjFlops dModel dModel

/-- Exact operation count of a single causal self-attention layer on a sequence of length `seqLen`,
obtained by summing per-position projections and causal key-value pairs `0 ≤ j ≤ i`. -/
def causalSelfAttnLayerFlops (dModel dKey seqLen : ℕ) : ℕ :=
  ∑ i ∈ Finset.range seqLen,
    (causalAttnTokenProjFlops dModel dKey +
      ∑ _j ∈ Finset.range (i + 1), causalAttnPairFlops dModel dKey)

/-- Exact operation count of a two-layer positionwise MLP (`dModel → dMLP → dModel`) over a sequence
of length `seqLen`. -/
def mlpLayerFlops (dModel dMLP seqLen : ℕ) : ℕ :=
  ∑ _i ∈ Finset.range seqLen,
    (linearProjFlops dModel dMLP + dMLP + linearProjFlops dMLP dModel)

/-- Exact forward operation count of one Transformer block on sequence length `T`. -/
def transformerBlockFlops (dim : TransformerDimensions) (T : ℕ) : ℕ :=
  causalSelfAttnLayerFlops dim.dModel dim.dKey T +
    mlpLayerFlops dim.dModel dim.dMLP T + 2 * T * dim.dModel

/-- Total forward+backward operations of the `L`-layer main Transformer on sequence length `T`.
By `hasFDerivAt_jtpObjectiveFn_bottleneck`, all `T * D` extra JTP gradients merge at the bottleneck
before backpropagating through the main Transformer, so only one pass through the `L` layers is
performed (`main.tex:458`). -/
def mainTransformerFlops (dim : TransformerDimensions) (T L : ℕ) : ℕ :=
  dim.bwdFactor * ∑ _ℓ : Fin L, transformerBlockFlops dim T

/-- Forward operations of the JTP `Fetch` head at a single token position for depth `D`
(Eqs. (3)–(5), `main.tex:276-291, 458`): forming `D + 1` intermediate vectors, one causal
self-attention pass of window length `D + 1`, `D + 1` skip connections, `D + 1` vocabulary head
projections, and `D` bottleneck adjoint accumulations. -/
def jtpFetchPositionFlops (dim : TransformerDimensions) (D : ℕ) : ℕ :=
  (D + 1) * (2 * dim.dModel) +
    causalSelfAttnLayerFlops dim.dModel dim.dKey (D + 1) +
    (D + 1) * dim.dModel +
    (D + 1) * linearProjFlops dim.dModel dim.vocabSize +
    D * dim.dModel

/-- Total forward+backward operations of the JTP head across all `T` token positions for depth `D`
(`main.tex:458`). -/
def jtpHeadFlops (dim : TransformerDimensions) (T D : ℕ) : ℕ :=
  dim.bwdFactor * ∑ _t : Fin T, jtpFetchPositionFlops dim D

/-- Total forward+backward computation of the main Transformer plus JTP head (`main.tex:444, 458`).
-/
def jtpTotalFlops (dim : TransformerDimensions) (T L D : ℕ) : ℕ :=
  mainTransformerFlops dim T L + jtpHeadFlops dim T D

/-- Number of extra distinct gradients delivered by the JTP head to the `T` hidden states `h_t`
across the `D` prediction offsets (`main.tex:445-446, 460`). -/
def jtpExtraGradientCount (T D : ℕ) : ℕ :=
  Fintype.card (Fin T × Fin D)

/-- Total number of distinct (NTP + `D` JTP) gradients delivered to the `T` hidden states `h_t`
(`main.tex:445-446, 460`). -/
def jtpTotalGradientCount (T D : ℕ) : ℕ :=
  Fintype.card (Fin T × Fin (D + 1))

/-- FLOPs per distinct gradient (NTP + JTP) for sequence length `T`, `L` layers, and depth `D`
(`main.tex:448`). -/
noncomputable def jtpFlopsPerGradient (dim : TransformerDimensions) (T L D : ℕ) : ℝ :=
  (jtpTotalFlops dim T L D : ℝ) / (jtpTotalGradientCount T D : ℝ)

/-- FLOPs per extra JTP gradient (`T * D` gradients) for sequence length `T`, `L` layers, and
depth `D` (`main.tex:448`). -/
noncomputable def jtpFlopsPerExtraGradient (dim : TransformerDimensions) (T L D : ℕ) : ℝ :=
  (jtpTotalFlops dim T L D : ℝ) / (jtpExtraGradientCount T D : ℝ)

/-- Exact count of extra JTP gradients: `T * D` (`main.tex:460`). -/
theorem jtpExtraGradientCount_eq (T D : ℕ) :
    jtpExtraGradientCount T D = T * D := by
  simp [jtpExtraGradientCount]

/-- Exact count of total distinct (NTP + JTP) gradients: `T * (D + 1)`. -/
theorem jtpTotalGradientCount_eq (T D : ℕ) :
    jtpTotalGradientCount T D = T * (D + 1) := by
  simp [jtpTotalGradientCount]

/-- Real triangular sum identity: `∑_{i=0}^{n-1} (i + 1) = n (n + 1) / 2`. -/
private theorem sum_range_succ_real (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Closed-form real evaluation of `causalSelfAttnLayerFlops` showing the quadratic `n(n+1)/2`
causal-pair term plus the linear per-token projection term. -/
theorem causalSelfAttnLayerFlops_cast_real (dModel dKey seqLen : ℕ) :
    (causalSelfAttnLayerFlops dModel dKey seqLen : ℝ) =
      (seqLen : ℝ) * (causalAttnTokenProjFlops dModel dKey : ℝ) +
        ((seqLen : ℝ) * ((seqLen : ℝ) + 1) / 2) * (causalAttnPairFlops dModel dKey : ℝ) := by
  unfold causalSelfAttnLayerFlops
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one]
  rw [← Finset.sum_mul, sum_range_succ_real]

/-- Closed-form evaluation of `mlpLayerFlops`. -/
theorem mlpLayerFlops_eq (dModel dMLP seqLen : ℕ) :
    mlpLayerFlops dModel dMLP seqLen =
      seqLen * (linearProjFlops dModel dMLP + dMLP + linearProjFlops dMLP dModel) := by
  simp [mlpLayerFlops]

/-- Lower-bound constant depending solely on `dim` for Theorem 4.1. -/
noncomputable def compLowerConst (dim : TransformerDimensions) : ℝ :=
  (dim.bwdFactor : ℝ) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) / 2

/-- Upper-bound constant for the main Transformer depending solely on `dim`. -/
noncomputable def mainUpperConst (dim : TransformerDimensions) : ℝ :=
  (dim.bwdFactor : ℝ) *
    ((causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
      (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
      (linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
        linearProjFlops dim.dMLP dim.dModel : ℕ) +
      2 * (dim.dModel : ℝ))

/-- Upper-bound constant for the JTP head depending solely on `dim`. -/
noncomputable def headUpperConst (dim : TransformerDimensions) : ℝ :=
  (dim.bwdFactor : ℝ) *
    (7 * (dim.dModel : ℝ) +
      2 * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
      3 * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
      2 * (linearProjFlops dim.dModel dim.vocabSize : ℝ))

/-- Combined upper-bound constant depending solely on `dim` for Theorem 4.1. -/
noncomputable def compUpperConst (dim : TransformerDimensions) : ℝ :=
  max (mainUpperConst dim) (headUpperConst dim)

/-- The lower-bound architectural constant is strictly positive. -/
theorem compLowerConst_pos (dim : TransformerDimensions) : 0 < compLowerConst dim := by
  unfold compLowerConst causalAttnPairFlops dotProductFlops
  have hb : (0 : ℝ) < dim.bwdFactor := by exact_mod_cast dim.bwdFactor_pos
  have hd : (0 : ℝ) < dim.dModel := by exact_mod_cast dim.dModel_pos
  have hk : (0 : ℝ) < dim.dKey := by exact_mod_cast dim.dKey_pos
  positivity

/-- The upper-bound architectural constant is strictly positive. -/
theorem compUpperConst_pos (dim : TransformerDimensions) : 0 < compUpperConst dim := by
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  unfold mainUpperConst causalAttnPairFlops dotProductFlops
  have hb : (0 : ℝ) < dim.bwdFactor := by exact_mod_cast dim.bwdFactor_pos
  have hd : (0 : ℝ) < dim.dModel := by exact_mod_cast dim.dModel_pos
  positivity

/-- Explicit two-sided non-asymptotic bounds on `mainTransformerFlops` for all `T ≥ 1`. -/
theorem mainTransformerFlops_bounds (dim : TransformerDimensions) {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    compLowerConst dim * ((T : ℝ) ^ 2 * (L : ℝ)) ≤ (mainTransformerFlops dim T L : ℝ) ∧
      (mainTransformerFlops dim T L : ℝ) ≤ mainUpperConst dim * ((T : ℝ) ^ 2 * (L : ℝ)) := by
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTle : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  have htriLo : (T : ℝ) ^ 2 / 2 ≤ (T : ℝ) * ((T : ℝ) + 1) / 2 := by nlinarith
  have htriHi : (T : ℝ) * ((T : ℝ) + 1) / 2 ≤ (T : ℝ) ^ 2 := by nlinarith
  have hcast : (mainTransformerFlops dim T L : ℝ) =
      (dim.bwdFactor : ℝ) * (L : ℝ) *
        ((T : ℝ) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
          ((T : ℝ) * ((T : ℝ) + 1) / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
          (T : ℝ) * ((linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
            linearProjFlops dim.dMLP dim.dModel : ℕ) : ℝ) +
          2 * (T : ℝ) * (dim.dModel : ℝ)) := by
    unfold mainTransformerFlops transformerBlockFlops
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul,
      Nat.cast_add, causalSelfAttnLayerFlops_cast_real, mlpLayerFlops_eq]
    push_cast
    ring
  rw [hcast]
  have hb : (0 : ℝ) ≤ dim.bwdFactor := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hpair : (0 : ℝ) ≤ causalAttnPairFlops dim.dModel dim.dKey := Nat.cast_nonneg _
  have hproj : (0 : ℝ) ≤ causalAttnTokenProjFlops dim.dModel dim.dKey := Nat.cast_nonneg _
  have hmlp : (0 : ℝ) ≤ ((linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
      linearProjFlops dim.dMLP dim.dModel : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ dim.dModel := Nat.cast_nonneg _
  constructor
  · unfold compLowerConst
    have hinner : ((T : ℝ) ^ 2 / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) ≤
        (T : ℝ) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
          ((T : ℝ) * ((T : ℝ) + 1) / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
          (T : ℝ) * ((linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
            linearProjFlops dim.dMLP dim.dModel : ℕ) : ℝ) +
          2 * (T : ℝ) * (dim.dModel : ℝ) := by
      have h1 : 0 ≤ (T : ℝ) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) := by positivity
      have h2 : 0 ≤ (T : ℝ) * ((linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
          linearProjFlops dim.dMLP dim.dModel : ℕ) : ℝ) := by positivity
      have h3 : 0 ≤ 2 * (T : ℝ) * (dim.dModel : ℝ) := by positivity
      have h4 : ((T : ℝ) ^ 2 / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) ≤
          ((T : ℝ) * ((T : ℝ) + 1) / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) :=
        mul_le_mul_of_nonneg_right htriLo hpair
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hb hL)
    linarith
  · unfold mainUpperConst
    have hinner :
        (T : ℝ) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
          ((T : ℝ) * ((T : ℝ) + 1) / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
          (T : ℝ) * ((linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
            linearProjFlops dim.dMLP dim.dModel : ℕ) : ℝ) +
          2 * (T : ℝ) * (dim.dModel : ℝ) ≤
        (T : ℝ) ^ 2 *
          ((causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
            (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
            ((linearProjFlops dim.dModel dim.dMLP + dim.dMLP +
              linearProjFlops dim.dMLP dim.dModel : ℕ) : ℝ) +
            2 * (dim.dModel : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hTle hproj
      have h2 := mul_le_mul_of_nonneg_right htriHi hpair
      have h3 := mul_le_mul_of_nonneg_right hTle hmlp
      have h4 : 2 * (T : ℝ) * (dim.dModel : ℝ) ≤ (T : ℝ) ^ 2 * (2 * (dim.dModel : ℝ)) := by
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hb hL)
    linarith

/-- Explicit two-sided non-asymptotic bounds on `jtpHeadFlops` for all `D ≥ 1`. -/
theorem jtpHeadFlops_bounds (dim : TransformerDimensions) (T : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    compLowerConst dim * ((T : ℝ) * (D : ℝ) ^ 2) ≤ (jtpHeadFlops dim T D : ℝ) ∧
      (jtpHeadFlops dim T D : ℝ) ≤ headUpperConst dim * ((T : ℝ) * (D : ℝ) ^ 2) := by
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDle : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hD1le : (D : ℝ) + 1 ≤ 2 * (D : ℝ) ^ 2 := by nlinarith
  have htriLo : (D : ℝ) ^ 2 / 2 ≤ ((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2 := by nlinarith
  have htriHi : ((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2 ≤ 3 * (D : ℝ) ^ 2 := by nlinarith
  have hcast : (jtpHeadFlops dim T D : ℝ) =
      (dim.bwdFactor : ℝ) * (T : ℝ) *
        (((D : ℝ) + 1) * (2 * (dim.dModel : ℝ)) +
          (((D : ℝ) + 1) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
            (((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2) *
              (causalAttnPairFlops dim.dModel dim.dKey : ℝ)) +
          ((D : ℝ) + 1) * (dim.dModel : ℝ) +
          ((D : ℝ) + 1) * (linearProjFlops dim.dModel dim.vocabSize : ℝ) +
          (D : ℝ) * (dim.dModel : ℝ)) := by
    unfold jtpHeadFlops jtpFetchPositionFlops
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul,
      Nat.cast_add, causalSelfAttnLayerFlops_cast_real]
    push_cast
    ring
  rw [hcast]
  have hb : (0 : ℝ) ≤ dim.bwdFactor := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hpair : (0 : ℝ) ≤ causalAttnPairFlops dim.dModel dim.dKey := Nat.cast_nonneg _
  have hproj : (0 : ℝ) ≤ causalAttnTokenProjFlops dim.dModel dim.dKey := Nat.cast_nonneg _
  have hvoc : (0 : ℝ) ≤ linearProjFlops dim.dModel dim.vocabSize := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ dim.dModel := Nat.cast_nonneg _
  constructor
  · unfold compLowerConst
    have hinner : ((D : ℝ) ^ 2 / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) ≤
        ((D : ℝ) + 1) * (2 * (dim.dModel : ℝ)) +
          (((D : ℝ) + 1) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
            (((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2) *
              (causalAttnPairFlops dim.dModel dim.dKey : ℝ)) +
          ((D : ℝ) + 1) * (dim.dModel : ℝ) +
          ((D : ℝ) + 1) * (linearProjFlops dim.dModel dim.vocabSize : ℝ) +
          (D : ℝ) * (dim.dModel : ℝ) := by
      have h1 : 0 ≤ ((D : ℝ) + 1) * (2 * (dim.dModel : ℝ)) := by positivity
      have h2 : 0 ≤ ((D : ℝ) + 1) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) := by
        positivity
      have h3 : 0 ≤ ((D : ℝ) + 1) * (dim.dModel : ℝ) := by positivity
      have h4 : 0 ≤ ((D : ℝ) + 1) * (linearProjFlops dim.dModel dim.vocabSize : ℝ) := by positivity
      have h5 : 0 ≤ (D : ℝ) * (dim.dModel : ℝ) := by positivity
      have h6 : ((D : ℝ) ^ 2 / 2) * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) ≤
          (((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2) *
            (causalAttnPairFlops dim.dModel dim.dKey : ℝ) :=
        mul_le_mul_of_nonneg_right htriLo hpair
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hb hT)
    linarith
  · unfold headUpperConst
    have hinner :
        ((D : ℝ) + 1) * (2 * (dim.dModel : ℝ)) +
          (((D : ℝ) + 1) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
            (((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2) *
              (causalAttnPairFlops dim.dModel dim.dKey : ℝ)) +
          ((D : ℝ) + 1) * (dim.dModel : ℝ) +
          ((D : ℝ) + 1) * (linearProjFlops dim.dModel dim.vocabSize : ℝ) +
          (D : ℝ) * (dim.dModel : ℝ) ≤
        (D : ℝ) ^ 2 *
          (7 * (dim.dModel : ℝ) +
            2 * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) +
            3 * (causalAttnPairFlops dim.dModel dim.dKey : ℝ) +
            2 * (linearProjFlops dim.dModel dim.vocabSize : ℝ)) := by
      have h1 : ((D : ℝ) + 1) * (2 * (dim.dModel : ℝ)) + ((D : ℝ) + 1) * (dim.dModel : ℝ) +
          (D : ℝ) * (dim.dModel : ℝ) ≤ (D : ℝ) ^ 2 * (7 * (dim.dModel : ℝ)) := by nlinarith
      have h2 : ((D : ℝ) + 1) * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ) ≤
          (D : ℝ) ^ 2 * (2 * (causalAttnTokenProjFlops dim.dModel dim.dKey : ℝ)) := by nlinarith
      have h3 : (((D : ℝ) + 1) * (((D : ℝ) + 1) + 1) / 2) *
          (causalAttnPairFlops dim.dModel dim.dKey : ℝ) ≤
          (D : ℝ) ^ 2 * (3 * (causalAttnPairFlops dim.dModel dim.dKey : ℝ)) := by nlinarith
      have h4 : ((D : ℝ) + 1) * (linearProjFlops dim.dModel dim.vocabSize : ℝ) ≤
          (D : ℝ) ^ 2 * (2 * (linearProjFlops dim.dModel dim.vocabSize : ℝ)) := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hb hT)
    linarith

/-- Explicit two-sided non-asymptotic bounds on total JTP computation for all `T ≥ 1, L ≥ 1, D ≥ 1`
(Theorem 4.1(i), `main.tex:444`). -/
theorem jtpTotalFlops_bounds (dim : TransformerDimensions)
    {T L D : ℕ} (hT : 1 ≤ T) (hD : 1 ≤ D) :
    compLowerConst dim * ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) ≤
      (jtpTotalFlops dim T L D : ℝ) ∧
    (jtpTotalFlops dim T L D : ℝ) ≤
      compUpperConst dim * ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) := by
  obtain ⟨hMLo, hMHi⟩ := mainTransformerFlops_bounds dim hT L
  obtain ⟨hHLo, hHHi⟩ := jtpHeadFlops_bounds dim T hD
  have hMmax : mainUpperConst dim ≤ compUpperConst dim := le_max_left _ _
  have hHmax : headUpperConst dim ≤ compUpperConst dim := le_max_right _ _
  have hterm1 : mainUpperConst dim * ((T : ℝ) ^ 2 * (L : ℝ)) ≤
      compUpperConst dim * ((T : ℝ) ^ 2 * (L : ℝ)) :=
    mul_le_mul_of_nonneg_right hMmax (by positivity)
  have hterm2 : headUpperConst dim * ((T : ℝ) * (D : ℝ) ^ 2) ≤
      compUpperConst dim * ((T : ℝ) * (D : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hHmax (by positivity)
  unfold jtpTotalFlops
  push_cast
  constructor <;> linarith

/-- Explicit two-sided bounds on FLOPs per distinct gradient for all `T ≥ 1, L ≥ 1, D ≥ 1`
(Theorem 4.1 consequence, `main.tex:448`). -/
theorem jtpFlopsPerGradient_bounds (dim : TransformerDimensions)
    {T L D : ℕ} (hT : 1 ≤ T) (hD : 1 ≤ D) :
    (compLowerConst dim / 2) * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ)) ≤
      jtpFlopsPerGradient dim T L D ∧
    jtpFlopsPerGradient dim T L D ≤
      compUpperConst dim * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ)) := by
  obtain ⟨hLo, hHi⟩ := jtpTotalFlops_bounds dim (L := L) hT hD
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
  have hD1pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hTDpos : (0 : ℝ) < (T : ℝ) * (D : ℝ) := mul_pos hTpos hDpos
  have hTD1pos : (0 : ℝ) < (T : ℝ) * ((D : ℝ) + 1) := mul_pos hTpos hD1pos
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hGradLo : (T : ℝ) * (D : ℝ) ≤ (T : ℝ) * ((D : ℝ) + 1) := by nlinarith
  have hGradHi : (T : ℝ) * ((D : ℝ) + 1) ≤ 2 * ((T : ℝ) * (D : ℝ)) := by nlinarith
  have hquot : ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) / ((T : ℝ) * (D : ℝ)) =
      ((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ) := by
    field_simp [hTpos.ne', hDpos.ne']
  unfold jtpFlopsPerGradient
  rw [jtpTotalGradientCount_eq]
  push_cast
  constructor
  · calc
      (compLowerConst dim / 2) * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ))
          = compLowerConst dim * ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) /
              (2 * ((T : ℝ) * (D : ℝ))) := by
            rw [← hquot]
            ring
      _ ≤ (jtpTotalFlops dim T L D : ℝ) / (2 * ((T : ℝ) * (D : ℝ))) := by
            exact div_le_div_of_nonneg_right hLo (by positivity)
      _ ≤ (jtpTotalFlops dim T L D : ℝ) / ((T : ℝ) * ((D : ℝ) + 1)) := by
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTD1pos hGradHi
  · calc
      (jtpTotalFlops dim T L D : ℝ) / ((T : ℝ) * ((D : ℝ) + 1))
          ≤ (jtpTotalFlops dim T L D : ℝ) / ((T : ℝ) * (D : ℝ)) := by
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTDpos hGradLo
      _ ≤ compUpperConst dim * ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) /
            ((T : ℝ) * (D : ℝ)) := by
            exact div_le_div_of_nonneg_right hHi hTDpos.le
      _ = compUpperConst dim * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ)) := by
            rw [← hquot, mul_div_assoc]

/-- Explicit two-sided bounds on FLOPs per extra JTP gradient (`T * D`) for all `T ≥ 1, D ≥ 1`
(Theorem 4.1 consequence, `main.tex:448`). -/
theorem jtpFlopsPerExtraGradient_bounds (dim : TransformerDimensions)
    {T L D : ℕ} (hT : 1 ≤ T) (hD : 1 ≤ D) :
    compLowerConst dim * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ)) ≤
      jtpFlopsPerExtraGradient dim T L D ∧
    jtpFlopsPerExtraGradient dim T L D ≤
      compUpperConst dim * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ)) := by
  obtain ⟨hLo, hHi⟩ := jtpTotalFlops_bounds dim (L := L) hT hD
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
  have hTDpos : (0 : ℝ) < (T : ℝ) * (D : ℝ) := mul_pos hTpos hDpos
  have hquot : ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) / ((T : ℝ) * (D : ℝ)) =
      ((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ) := by
    field_simp [hTpos.ne', hDpos.ne']
  unfold jtpFlopsPerExtraGradient
  rw [jtpExtraGradientCount_eq]
  push_cast
  constructor
  · calc
      compLowerConst dim * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ))
          = compLowerConst dim * ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) /
              ((T : ℝ) * (D : ℝ)) := by
            rw [← hquot, mul_div_assoc]
      _ ≤ (jtpTotalFlops dim T L D : ℝ) / ((T : ℝ) * (D : ℝ)) :=
            div_le_div_of_nonneg_right hLo hTDpos.le
  · calc
      (jtpTotalFlops dim T L D : ℝ) / ((T : ℝ) * (D : ℝ))
          ≤ compUpperConst dim * ((T : ℝ) ^ 2 * (L : ℝ) + (T : ℝ) * (D : ℝ) ^ 2) /
              ((T : ℝ) * (D : ℝ)) :=
            div_le_div_of_nonneg_right hHi hTDpos.le
      _ = compUpperConst dim * (((T : ℝ) * (L : ℝ)) / (D : ℝ) + (D : ℝ)) := by
            rw [← hquot, mul_div_assoc]

/-- The product filter `(T, L, D) → (∞, ∞, ∞)` on `ℕ × ℕ × ℕ` used for asymptotic complexity. -/
abbrev compFilter : Filter (ℕ × ℕ × ℕ) :=
  (atTop : Filter ℕ) ×ˢ ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ))

/-- Eventually under `compFilter`, all three parameters satisfy `1 ≤ T`, `1 ≤ L`, `1 ≤ D`. -/
private theorem eventually_one_le_compFilter :
    ∀ᶠ p : ℕ × ℕ × ℕ in compFilter, 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 := by
  have hLD : ∀ᶠ q : ℕ × ℕ in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ), 1 ≤ q.1 ∧ 1 ≤ q.2 :=
    Filter.eventually_prod_iff.mpr
      ⟨fun L ↦ 1 ≤ L, Filter.eventually_ge_atTop 1,
        fun D ↦ 1 ≤ D, Filter.eventually_ge_atTop 1, fun {_} hL {_} hD ↦ ⟨hL, hD⟩⟩
  exact Filter.eventually_prod_iff.mpr
    ⟨fun T ↦ 1 ≤ T, Filter.eventually_ge_atTop 1,
      fun q ↦ 1 ≤ q.1 ∧ 1 ≤ q.2, hLD, fun {_} hT {_} hq ↦ ⟨hT, hq⟩⟩

/-- `jtpFlopsPerGradient` is always nonnegative. -/
private theorem jtpFlopsPerGradient_nonneg (dim : TransformerDimensions) (T L D : ℕ) :
    0 ≤ jtpFlopsPerGradient dim T L D :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Theorem 4.1 (`\label{thm:comp}`, sharp `Θ`-form)** (`main.tex:440-449`):
for any fixed Transformer architecture `dim`, as `(T, L, D) → (∞, ∞, ∞)`:
1. Total computation is `Θ(T² L + T D²)`.
2. Distinct hidden-state gradients are `Θ(T D)` (with exact count `T * D` extra and `T * (D + 1)`
   total).
3. FLOPs per gradient scale as `Θ(T L / D + D)`. -/
theorem theorem_comp_isTheta (dim : TransformerDimensions) :
    ((fun p : ℕ × ℕ × ℕ ↦ (jtpTotalFlops dim p.1 p.2.1 p.2.2 : ℝ))
      =Θ[compFilter]
      (fun p ↦ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2)) ∧
    ((fun p : ℕ × ℕ × ℕ ↦ (jtpTotalGradientCount p.1 p.2.2 : ℝ))
      =Θ[compFilter]
      (fun p ↦ (p.1 : ℝ) * (p.2.2 : ℝ))) ∧
    ((fun p : ℕ × ℕ × ℕ ↦ jtpFlopsPerGradient dim p.1 p.2.1 p.2.2)
      =Θ[compFilter]
      (fun p ↦ ((p.1 : ℝ) * (p.2.1 : ℝ)) / (p.2.2 : ℝ) + (p.2.2 : ℝ))) := by
  have hcLo := compLowerConst_pos dim
  have hcHi := compUpperConst_pos dim
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine IsBigO.of_bound (compUpperConst dim) ?_
    filter_upwards [eventually_one_le_compFilter] with p ⟨hT, _, hD⟩
    have h := (jtpTotalFlops_bounds dim (L := p.2.1) hT hD).2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h
  · refine IsBigO.of_bound (compLowerConst dim)⁻¹ ?_
    filter_upwards [eventually_one_le_compFilter] with p ⟨hT, _, hD⟩
    have h := (jtpTotalFlops_bounds dim (L := p.2.1) hT hD).1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2
          = (compLowerConst dim)⁻¹ *
              (compLowerConst dim * ((p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2))
            := by field_simp [hcLo.ne']
      _ ≤ (compLowerConst dim)⁻¹ * (jtpTotalFlops dim p.1 p.2.1 p.2.2 : ℝ) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcLo.le)
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_one_le_compFilter] with p ⟨_, _, hD⟩
    rw [jtpTotalGradientCount_eq, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    have hDreal : (1 : ℝ) ≤ p.2.2 := by exact_mod_cast hD
    push_cast
    nlinarith
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_one_le_compFilter] with p ⟨_, _, _⟩
    rw [jtpTotalGradientCount_eq, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    nlinarith
  · refine IsBigO.of_bound (compUpperConst dim) ?_
    filter_upwards [eventually_one_le_compFilter] with p ⟨hT, _, hD⟩
    have h := (jtpFlopsPerGradient_bounds dim (L := p.2.1) hT hD).2
    rw [Real.norm_of_nonneg (jtpFlopsPerGradient_nonneg dim p.1 p.2.1 p.2.2),
      Real.norm_of_nonneg (by positivity)]
    exact h
  · refine IsBigO.of_bound (2 / compLowerConst dim) ?_
    filter_upwards [eventually_one_le_compFilter] with p ⟨hT, _, hD⟩
    have h := (jtpFlopsPerGradient_bounds dim (L := p.2.1) hT hD).1
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (jtpFlopsPerGradient_nonneg dim p.1 p.2.1 p.2.2)]
    calc
      ((p.1 : ℝ) * (p.2.1 : ℝ)) / (p.2.2 : ℝ) + (p.2.2 : ℝ)
          = (2 / compLowerConst dim) *
              ((compLowerConst dim / 2) * (((p.1 : ℝ) * (p.2.1 : ℝ)) / (p.2.2 : ℝ) + (p.2.2 : ℝ)))
            := by field_simp [hcLo.ne']
      _ ≤ (2 / compLowerConst dim) * jtpFlopsPerGradient dim p.1 p.2.1 p.2.2 :=
            mul_le_mul_of_nonneg_left h (div_nonneg (by norm_num) hcLo.le)

/-- **Theorem 4.1 (`\label{thm:comp}`, Big-O statement)** (`main.tex:440-449`):
for a main Transformer with `L` layers, input sequence length `T`, and JTP depth `D`:
(i) total computation is `O(T² L + T D²)`;
(ii) distinct hidden-state gradients are `O(T D)`;
(iii) consequently, FLOPs per gradient scale as `O(T L / D + D)`. -/
theorem theorem_comp (dim : TransformerDimensions) :
    ((fun p : ℕ × ℕ × ℕ ↦ (jtpTotalFlops dim p.1 p.2.1 p.2.2 : ℝ))
      =O[compFilter]
      (fun p ↦ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2)) ∧
    ((fun p : ℕ × ℕ × ℕ ↦ (jtpTotalGradientCount p.1 p.2.2 : ℝ))
      =O[compFilter]
      (fun p ↦ (p.1 : ℝ) * (p.2.2 : ℝ))) ∧
    ((fun p : ℕ × ℕ × ℕ ↦ jtpFlopsPerGradient dim p.1 p.2.1 p.2.2)
      =O[compFilter]
      (fun p ↦ ((p.1 : ℝ) * (p.2.1 : ℝ)) / (p.2.2 : ℝ) + (p.2.2 : ℝ))) :=
  let ⟨h1, h2, h3⟩ := theorem_comp_isTheta dim
  ⟨h1.isBigO, h2.isBigO, h3.isBigO⟩

/-! ### Part 3: Interpretation Regime `D ∈ (1, c √(T L))` (`main.tex:451-455`) -/

/-- **Negligible Overhead Regime** (`main.tex:451-455`): whenever `0 ≤ D ≤ c √(T L)` (for
`T ≥ 0`, `L ≥ 0`), the JTP overhead `T D²` is at most `c² T² L`, so the total asymptotic cost
`T² L + T D²` stays within `(1 + c²) T² L = O(T² L)`. -/
theorem totalComp_le_of_depth_le_sqrt {T L D c : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hD0 : 0 ≤ D)
    (hD : D ≤ c * Real.sqrt (T * L)) :
    T ^ 2 * L + T * D ^ 2 ≤ (1 + c ^ 2) * (T ^ 2 * L) := by
  have hsq : D ^ 2 ≤ (c * Real.sqrt (T * L)) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hT hL)] at hsq
  nlinarith

/-- **AM-GM Optimality of `D = √(T L)`** (`main.tex:448-455`): for all positive `T, L, D`,
the FLOPs-per-gradient scaling function `T L / D + D` is bounded below by `2 √(T L)`. -/
theorem flopsPerGrad_ge_two_sqrt {T L D : ℝ} (hT : 0 < T) (hL : 0 < L) (hD : 0 < D) :
    2 * Real.sqrt (T * L) ≤ (T * L) / D + D := by
  have hsq : 0 ≤ (D - Real.sqrt (T * L)) ^ 2 := sq_nonneg _
  have hTL : Real.sqrt (T * L) ^ 2 = T * L := Real.sq_sqrt (mul_nonneg hT.le hL.le)
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD]
  nlinarith

/-- Equality in `flopsPerGrad_ge_two_sqrt` holds if and only if `D = √(T L)`. -/
theorem flopsPerGrad_eq_two_sqrt_iff {T L D : ℝ} (hT : 0 < T) (hL : 0 < L) (hD : 0 < D) :
    (T * L) / D + D = 2 * Real.sqrt (T * L) ↔ D = Real.sqrt (T * L) := by
  have hTL : Real.sqrt (T * L) ^ 2 = T * L := Real.sq_sqrt (mul_nonneg hT.le hL.le)
  rw [div_add' _ _ _ hD.ne', div_eq_iff hD.ne']
  constructor
  · intro heq
    have hsq : (D - Real.sqrt (T * L)) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro heq
    rw [heq]
    nlinarith

/-- **Strict FLOPs-per-Gradient Improvement over Standard NTP** (`main.tex:451-455`): for `D > 1`
and arbitrary real `T, L`, JTP's FLOPs-per-gradient scaling `T L / D + D` is strictly better than
standard next-token prediction's `T L` if and only if `D² < T L (D - 1)`. -/
theorem flopsPerGrad_lt_ntp_iff {T L D : ℝ} (hD : 1 < D) :
    (T * L) / D + D < T * L ↔ D ^ 2 < T * L * (D - 1) := by
  have hDpos : 0 < D := by linarith
  rw [div_add' _ _ _ hDpos.ne', div_lt_iff₀ hDpos]
  constructor <;> intro h <;> linarith

/-- Concrete non-vacuity witness for `hasFDerivAt_jtpObjectiveFn_bottleneck` on a nontrivial
quadratic objective (`T = 2`, `D = 2`, `λ = 1`) with nonzero bottleneck gradient. -/
theorem bottleneck_nonvacuity_witness :
    ∃ (enc : ℝ → Fin 2 → ℝ) (Denc : ℝ →L[ℝ] (Fin 2 → ℝ))
      (ℓNTP : Fin 2 → ℝ → ℝ) (gNTP : Fin 2 → ℝ →L[ℝ] ℝ)
      (ℓMTP : Fin 2 → Fin 2 → ℝ → ℝ) (gMTP : Fin 2 → Fin 2 → ℝ →L[ℝ] ℝ),
      HasFDerivAt (jtpObjectiveFn enc ℓNTP ℓMTP 1)
        ((bottleneckCotangent 1 gNTP gMTP).comp Denc) 1 ∧
      ((bottleneckCotangent 1 gNTP gMTP).comp Denc) 1 ≠ 0 := by
  let enc : ℝ → Fin 2 → ℝ := fun θ t ↦ ((t.1 : ℝ) + 1) * θ
  let Denc : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun t : Fin 2 ↦ ((t.1 : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ
  let ℓNTP : Fin 2 → ℝ → ℝ := fun _ h ↦ h * h
  let gNTP : Fin 2 → ℝ →L[ℝ] ℝ := fun t ↦ (2 * ((t.1 : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
  let ℓMTP : Fin 2 → Fin 2 → ℝ → ℝ := fun _ i h ↦ ((i.1 : ℝ) + 1) * (h * h)
  let gMTP : Fin 2 → Fin 2 → ℝ →L[ℝ] ℝ := fun t i ↦
    (((i.1 : ℝ) + 1) * (2 * ((t.1 : ℝ) + 1))) • ContinuousLinearMap.id ℝ ℝ
  have henc : HasFDerivAt enc Denc 1 := by
    rw [hasFDerivAt_pi]
    intro t
    simpa [enc, Denc, smul_eq_mul] using
      (hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)).const_mul ((t.1 : ℝ) + 1)
  have hNTP : ∀ t : Fin 2, HasFDerivAt (ℓNTP t) (gNTP t) (enc 1 t) := by
    intro t
    have hmul := (hasFDerivAt_id (𝕜 := ℝ) (enc 1 t)).mul (hasFDerivAt_id (𝕜 := ℝ) (enc 1 t))
    have hg : id (enc 1 t) • ContinuousLinearMap.id ℝ ℝ +
        id (enc 1 t) • ContinuousLinearMap.id ℝ ℝ = gNTP t := by
      ext
      simp [gNTP, enc]
      ring
    exact hg ▸ hmul
  have hMTP : ∀ (t i : Fin 2), HasFDerivAt (ℓMTP t i) (gMTP t i) (enc 1 t) := by
    intro t i
    have hmul := ((hasFDerivAt_id (𝕜 := ℝ) (enc 1 t)).mul
      (hasFDerivAt_id (𝕜 := ℝ) (enc 1 t))).const_mul ((i.1 : ℝ) + 1)
    have hg : ((i.1 : ℝ) + 1) •
        (id (enc 1 t) • ContinuousLinearMap.id ℝ ℝ +
          id (enc 1 t) • ContinuousLinearMap.id ℝ ℝ) = gMTP t i := by
      ext
      simp [gMTP, enc]
      ring
    exact hg ▸ hmul
  refine ⟨enc, Denc, ℓNTP, gNTP, ℓMTP, gMTP,
    hasFDerivAt_jtpObjectiveFn_bottleneck 1 henc hNTP hMTP, ?_⟩
  simp only [bottleneckCotangent, Denc, gNTP, gMTP, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num

/-- Concrete non-vacuity witness for `TransformerDimensions` and `theorem_comp` using the paper's
Section 3 Transformer configuration (`e_dim = 384`, `d_k = 48`, `d_mlp = 1536`, `|V| = 50`,
`main.tex:324-331`). -/
theorem complexity_nonvacuity_witness :
    ∃ dim : TransformerDimensions,
      dim.dModel = 384 ∧ dim.dKey = 48 ∧ dim.dMLP = 1536 ∧ dim.vocabSize = 50 ∧
      0 < jtpTotalFlops dim 10 6 3 ∧
      jtpExtraGradientCount 10 3 = 30 ∧
      ((fun p : ℕ × ℕ × ℕ ↦ (jtpTotalFlops dim p.1 p.2.1 p.2.2 : ℝ))
        =O[compFilter]
        (fun p ↦ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2)) := by
  let dim : TransformerDimensions :=
    { dModel := 384, dModel_pos := by norm_num
      dKey := 48, dKey_pos := by norm_num
      dMLP := 1536, dMLP_pos := by norm_num
      vocabSize := 50, vocabSize_pos := by norm_num
      bwdFactor := 3, bwdFactor_pos := by norm_num }
  refine ⟨dim, rfl, rfl, rfl, rfl, ?_, by simp [jtpExtraGradientCount_eq], (theorem_comp dim).1⟩
  have hlo := (jtpTotalFlops_bounds dim (T := 10) (L := 6) (D := 3) (by norm_num) (by norm_num)).1
  have hpos : (0 : ℝ) < (jtpTotalFlops dim 10 6 3 : ℝ) :=
    lt_of_lt_of_le (mul_pos (compLowerConst_pos dim) (by norm_num)) hlo
  exact_mod_cast hpos

end Papers.arxiv_2503_21801
