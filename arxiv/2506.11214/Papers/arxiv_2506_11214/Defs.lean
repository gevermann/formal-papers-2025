module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Integration

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Definitions, Assumptions, and Algorithms for Normalized SFOMs under Heavy-Tailed Noise

Core definitions, problem assumptions, algorithmic recursions, parameter schedules, complexity
constants, and output-index sampling conventions for `arXiv:2506.11214v2` (*Complexity of
normalized stochastic first-order methods with momentum under heavy-tailed noise*, Mathematics of
Operations Research, DOI `10.1287/moor.2025.1081`).

## Main declarations

- **Section 2 notation**:
  `Papers.arxiv_2506_11214.paperSgn`,
  `Papers.arxiv_2506_11214.rieszGradOrder`, `Papers.arxiv_2506_11214.rieszGradDiag`,
  `Papers.arxiv_2506_11214.taylorGradResidual`, `Papers.arxiv_2506_11214.normalizedDir`,
  `Papers.arxiv_2506_11214.potentialVal`, `Papers.arxiv_2506_11214.potentialSeq`.
- **Assumptions & output index**:
  `Papers.arxiv_2506_11214.BasicAssumption`,
  `Papers.arxiv_2506_11214.BasicAssumption.apply_le_quadratic_upper`,
  `Papers.arxiv_2506_11214.HighOrderSmoothAssumption`,
  `Papers.arxiv_2506_11214.WeaklyAverageSmoothAssumption`,
  `Papers.arxiv_2506_11214.IsUniformOutputIndex`,
  `Papers.arxiv_2506_11214.integral_comp_isUniformOutputIndex`.
- **Algorithms, schedules & constants**:
  `Papers.arxiv_2506_11214.polyakIter`, `Papers.arxiv_2506_11214.polyakDir`,
  `Papers.arxiv_2506_11214.multiExtrapIter`, `Papers.arxiv_2506_11214.multiExtrapPoint`,
  `Papers.arxiv_2506_11214.multiExtrapDir`,
  `recursiveIter`, `recursiveDir`, together with the known-`α` and unknown-`α` parameter
  schedules and
  constants `M1Alpha`, `M1AlphaTilde`, `M1AlphaHat`, `MpAlpha`, `MpAlphaTilde`, `MpAlphaHat`,
  `MAlphaRm`, `MAlphaRmTilde`, `MAlphaRmHat`.

## References

Read against `main.tex` (`arXiv:2506.11214v2`):
- Section 2 (`\label{sec:nap}`, lines 196–233):
  `\label{def:taylor-res}` (`taylorGradResidual`),
  `\label{asp:basic}` (`BasicAssumption`),
  `\label{ineq:1st-desc}` (`BasicAssumption.apply_le_quadratic_upper`).
- Section 3.1 (`\label{subsec:nsgd-pm}`, lines 240–313):
  `\label{alg:unf-sfom-pm}` (`polyakIter`, `polyakDir`),
  `\label{M1a}` (`M1Alpha`), `\label{pm-eta-theta}` (`pmKnownEta`, `pmKnownTheta`),
  `\label{M1a-o}` (`M1AlphaTilde`, `M1AlphaHat`),
  `\label{pm-eta-theta-o}` (`pmUnknownEta`, `pmUnknownTheta`).
- Section 3.2 (`\label{subsec:nsgd-mem}`, lines 326–446):
  `\label{alg:unf-sfom}` (`multiExtrapIter`, `multiExtrapPoint`, `multiExtrapDir`),
  `\label{asp:high-smooth}` (`HighOrderSmoothAssumption`),
  `\label{def:Mpa-known}` (`MpAlpha`),
  `\label{def:eta-known-rate-mem}` (`memKnownEta`),
  `\label{def:theta-known-rate-mem}` (`memExtrapGamma`, `memExtrapTheta`),
  `\label{def:gmak-mem-know}` (`memKnownGammaBase`),
  `\label{def:t-Mpa-unk}` (`MpAlphaTilde`), `\label{def:h-Mpa-unk}` (`MpAlphaHat`),
  `\label{def:eta-unknown-rate-mem}` (`memUnknownEta`),
  `\label{def:gmak-mem-unknow}` (`memUnknownGammaBase`),
  `\label{pth-lss}` / `\label{sum-tht-bd}` (`VandermondeExtrapCond`, `SumThetaInUnit`).
- Section 3.3 (`\label{subsec:nsgd-rm}`, lines 448–537):
  `\label{alg:unf-sfom-rm}` (`recursiveIter`, `recursiveDir`),
  `\label{asp:gen-ave-smth}` (`WeaklyAverageSmoothAssumption`),
  `\label{Ma-rm}` (`MAlphaRm`), `\label{rm-eta-theta}` (`rmKnownStep`),
  `\label{Ma-tilde-rm}` (`MAlphaRmTilde`), `\label{Ma-hat-rm}` (`MAlphaRmHat`),
  `\label{rm-eta-theta-un}` (`rmUnknownStep`).
- Section 5 (`\label{sec:pf-man}`, lines 722–726):
  `\label{def:pot-pm}` (`potentialVal`, `potentialSeq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### Section 2: Sign convention, Riesz higher derivatives, Taylor residual & potential -/

/-- Sign convention returning `1` for `s ≥ 0` and `-1` for `s < 0`. -/
def paperSgn (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 else -1

/-- Definitional unfolding of `paperSgn`. -/
theorem paperSgn_def (s : ℝ) : paperSgn s = if 0 ≤ s then 1 else -1 := by rfl

@[simp, grind =]
theorem paperSgn_of_nonneg {s : ℝ} (hs : 0 ≤ s) : paperSgn s = 1 := by
  simp [paperSgn, hs]

@[simp, grind =]
theorem paperSgn_of_neg {s : ℝ} (hs : s < 0) : paperSgn s = -1 := by
  simp [paperSgn, not_le.mpr hs]

/-- Riesz vector representation `∇ʳ φ(x)(h₁, …, h_{r-1}) ∈ ℝⁿ` of the `r`-th iterated Fréchet
derivative `Dʳ φ(x)` characterized by `⟪∇ʳ φ(x)(h₁, …, h_{r-1}), hᵣ⟫ = Dʳ φ(x)[h₁, …, hᵣ]` for
`r ≥ 1` (taking `0` at `r = 0`). -/
def rieszGradOrder {n : ℕ} :
    (r : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) →
      (Fin (r - 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)
  | 0, _, _, _ => 0
  | r + 1, φ, x, h =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((iteratedFDeriv ℝ (r + 1) φ x).curryRight h)

@[simp, grind =]
theorem rieszGradOrder_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    rieszGradOrder 0 φ x h = 0 := by rfl

/-- Definitional unfolding of `rieszGradOrder` at `r + 1`. -/
theorem rieszGradOrder_succ_def {n r : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : Fin r → EuclideanSpace ℝ (Fin n)) :
    rieszGradOrder (r + 1) φ x h =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((iteratedFDeriv ℝ (r + 1) φ x).curryRight h) := by rfl

/-- Defining Riesz pairing property `⟪∇^{r+1} φ(x)(h), v⟫ = D^{r+1} φ(x)[h₁, …, hᵣ, v]`. -/
@[simp, grind =]
theorem inner_rieszGradOrder_succ {n r : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : Fin r → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪rieszGradOrder (r + 1) φ x h, v⟫_ℝ =
      iteratedFDeriv ℝ (r + 1) φ x (@Fin.snoc r (fun _ ↦ EuclideanSpace ℝ (Fin n)) h v) := by
  rw [rieszGradOrder_succ_def, InnerProductSpace.toDual_symm_apply,
    ContinuousMultilinearMap.curryRight_apply]

/-- At order `r = 1`, `rieszGradOrder 1 φ x h` coincides with the Riesz gradient `∇ φ x`. -/
@[simp, grind =]
theorem rieszGradOrder_one {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    rieszGradOrder 1 φ x h = ∇ φ x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_rieszGradOrder_succ, iteratedFDeriv_one_apply, gradient,
    InnerProductSpace.toDual_symm_apply]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, Fin.snoc_last]

/-- Diagonal Riesz higher-order derivative `∇ʳ φ(x)(u)^{r-1} := ∇ʳ φ(x)(u, …, u)`. -/
def rieszGradDiag {n : ℕ} (r : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  rieszGradOrder r φ x (fun _ ↦ u)

/-- Definitional unfolding of `rieszGradDiag`. -/
theorem rieszGradDiag_def {n : ℕ} (r : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    rieszGradDiag r φ x u = rieszGradOrder r φ x (fun _ ↦ u) := by rfl

@[simp, grind =]
theorem rieszGradDiag_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    rieszGradDiag 0 φ x u = 0 := by rfl

@[simp, grind =]
theorem rieszGradDiag_one {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    rieszGradDiag 1 φ x u = ∇ φ x := by
  exact rieszGradOrder_one φ x _

/-- Inner-product characterization `⟪∇^{r+1} φ(x)(u)^r, v⟫ = D^{r+1} φ(x)[u, …, u, v]`. -/
@[simp, grind =]
theorem inner_rieszGradDiag_succ {n r : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪rieszGradDiag (r + 1) φ x u, v⟫_ℝ =
      iteratedFDeriv ℝ (r + 1) φ x
        (@Fin.snoc r (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ u) v) := by
  exact inner_rieszGradOrder_succ φ x (fun _ ↦ u) v

/-- Degree-`r` scalar homogeneity `∇^{r+1} φ(x)(c • u)^r = c^r • ∇^{r+1} φ(x)(u)^r`. -/
theorem rieszGradDiag_succ_smul {n r : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    rieszGradDiag (r + 1) φ x (c • u) = (c ^ r) • rieszGradDiag (r + 1) φ x u := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_rieszGradDiag_succ, real_inner_smul_left, inner_rieszGradDiag_succ]
  have hsnoc :
      @Fin.snoc r (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ c • u) v =
        fun i : Fin (r + 1) ↦
          (@Fin.snoc r (fun _ ↦ ℝ) (fun _ ↦ c) (1 : ℝ) i) •
            @Fin.snoc r (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ u) v i := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp
    · simp
  rw [hsnoc, (iteratedFDeriv ℝ (r + 1) φ x).map_smul_univ]
  simp [Fin.prod_univ_castSucc]

/-- Residual `ℛ_p(y, x)` of the `p`-th order Taylor expansion of `∇ f`:
`ℛ_p(y, x) = ∇ f(y) - ∑_{r=1}^p ((r - 1)!)⁻¹ • ∇ʳ f(x)(y - x)^{r - 1}`. -/
def taylorGradResidual {n : ℕ} (p : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∇ f y - ∑ r ∈ Finset.Icc 1 p, ((Nat.factorial (r - 1) : ℝ)⁻¹) • rieszGradDiag r f x (y - x)

/-- Definitional unfolding of `taylorGradResidual`. -/
theorem taylorGradResidual_def {n : ℕ} (p : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    taylorGradResidual p f y x =
      ∇ f y -
        ∑ r ∈ Finset.Icc 1 p, ((Nat.factorial (r - 1) : ℝ)⁻¹) • rieszGradDiag r f x (y - x) := by
  rfl

/-- Normalized search direction `m / ‖m‖ := ‖m‖⁻¹ • m` (equal to `0` when `m = 0`). -/
def normalizedDir {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖m‖⁻¹ • m

/-- Definitional unfolding of `normalizedDir`. -/
theorem normalizedDir_def {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) :
    normalizedDir m = ‖m‖⁻¹ • m := by rfl

@[simp, grind =]
theorem normalizedDir_zero {n : ℕ} : normalizedDir (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [normalizedDir]

/-- The norm of `normalizedDir m` is always at most `1`. -/
theorem norm_normalizedDir_le_one {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) :
    ‖normalizedDir m‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
    rw [normalizedDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

/-- When `m ≠ 0`, `normalizedDir m` is a unit vector. -/
theorem norm_normalizedDir_of_ne_zero {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} (hm : m ≠ 0) :
    ‖normalizedDir m‖ = 1 := by
  have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  rw [normalizedDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Pairing `m` against `normalizedDir m` yields `‖m‖` unconditionally (including at `m = 0`). -/
@[simp, grind =]
theorem inner_self_normalizedDir {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) :
    ⟪m, normalizedDir m⟫_ℝ = ‖m‖ := by
  by_cases hm : m = 0
  · simp [hm]
  · have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
    rw [normalizedDir_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']

/-- Potential value `f(x) + p_k ‖m - ∇ f(x)‖^α` at a single state `(x, m)`. -/
def potentialVal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α p_k : ℝ)
    (x m : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + p_k * ‖m - ∇ f x‖ ^ α

/-- Definitional unfolding of `potentialVal`. -/
theorem potentialVal_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α p_k : ℝ)
    (x m : EuclideanSpace ℝ (Fin n)) :
    potentialVal f α p_k x m = f x + p_k * ‖m - ∇ f x‖ ^ α := by rfl

@[simp, grind =]
theorem potentialVal_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α p_k : ℝ)
    (x m : EuclideanSpace ℝ (Fin n)) :
    potentialVal f α p_k x m = f x + p_k * ‖m - ∇ f x‖ ^ α := by rfl

/-- Potential sequence `𝒫_k(ω) = f(x^k(ω)) + p_k ‖m^k(ω) - ∇ f(x^k(ω))‖^α`. -/
def potentialSeq {n : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) (pSeq : ℕ → ℝ)
    (x m : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) : ℝ :=
  potentialVal f α (pSeq k) (x k ω) (m k ω)

/-- Definitional unfolding of `potentialSeq`. -/
theorem potentialSeq_def {n : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (pSeq : ℕ → ℝ) (x m : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    potentialSeq f α pSeq x m k ω = f (x k ω) + pSeq k * ‖m k ω - ∇ f (x k ω)‖ ^ α := by rfl

@[simp, grind =]
theorem potentialSeq_apply {n : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (pSeq : ℕ → ℝ) (x m : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    potentialSeq f α pSeq x m k ω = f (x k ω) + pSeq k * ‖m k ω - ∇ f (x k ω)‖ ^ α := by rfl

/-! ### Assumptions 1, 2, and 3, Remark 1, and Uniform Output Index -/

/-- Standing smoothness, lower-boundedness, and heavy-tailed unbiased oracle assumption:
- `f : ℝⁿ → ℝ` is differentiable and bounded below by `fLow`;
- `∇ f` is `L₁`-Lipschitz continuous with `L₁ > 0`;
- `(Ξ, μ)` is a probability space and `G : ℝⁿ × Ξ → ℝⁿ` is jointly measurable, unbiased
  (`𝔼[G(x; ξ)] = ∇ f(x)`), and has uniformly bounded `α`-th central moment
  `𝔼[‖G(x; ξ) - ∇ f(x)‖^α] ≤ σ^α` with `σ > 0` and `α ∈ (1, 2]`. -/
structure BasicAssumption {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ξ) (fLow L₁ σ α : ℝ) : Prop where
  /-- Differentiability of `f` on `ℝⁿ`. -/
  differentiable_f : Differentiable ℝ f
  /-- Lower bound `f(x) ≥ fLow` for all `x ∈ ℝⁿ`. -/
  lower_bound : ∀ x : EuclideanSpace ℝ (Fin n), fLow ≤ f x
  /-- Positivity `L₁ > 0` of the gradient Lipschitz constant. -/
  L₁_pos : 0 < L₁
  /-- Global `L₁`-Lipschitz continuity of `∇ f`. -/
  grad_lipschitz : ∀ x y : EuclideanSpace ℝ (Fin n), ‖∇ f x - ∇ f y‖ ≤ L₁ * ‖x - y‖
  /-- Positivity `σ > 0` of the noise scale. -/
  σ_pos : 0 < σ
  /-- Strict lower tail-exponent bound `1 < α`. -/
  one_lt_α : 1 < α
  /-- Upper tail-exponent bound `α ≤ 2`. -/
  α_le_two : α ≤ 2
  /-- `(Ξ, μ)` is a probability space. -/
  isProbabilityMeasure_μ : IsProbabilityMeasure μ
  /-- Joint Borel measurability of the stochastic gradient oracle `G`. -/
  measurable_G : Measurable (Function.uncurry G)
  /-- Unbiasedness `𝔼[G(x; ξ)] = ∇ f(x)` at every `x ∈ ℝⁿ`. -/
  unbiased : ∀ x : EuclideanSpace ℝ (Fin n), ∫ z, G x z ∂μ = ∇ f x
  /-- Integrability of the `α`-th central moment `z ↦ ‖G(x; z) - ∇ f(x)‖^α`. -/
  integrable_central_moment : ∀ x : EuclideanSpace ℝ (Fin n),
    Integrable (fun z ↦ ‖G x z - ∇ f x‖ ^ α) μ
  /-- Uniform `α`-th central moment bound `𝔼[‖G(x; ξ) - ∇ f(x)‖^α] ≤ σ^α`. -/
  central_moment_le : ∀ x : EuclideanSpace ℝ (Fin n),
    ∫ z, ‖G x z - ∇ f x‖ ^ α ∂μ ≤ σ ^ α

namespace BasicAssumption

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {fLow L₁ σ α : ℝ}

/-- `BasicAssumption` yields `TauCeti.HasLipschitzGrad L₁ f (∇ f)`. -/
theorem hasLipschitzGrad (h : BasicAssumption f G μ fLow L₁ σ α) :
    TauCeti.HasLipschitzGrad L₁ f (∇ f) :=
  ⟨h.L₁_pos.le, fun x ↦ (h.differentiable_f x).hasGradientAt.hasFDerivAt, h.grad_lipschitz⟩

/-- Quadratic smoothness upper bound:
`f(y) ≤ f(x) + ⟪∇ f(x), y - x⟫ + (L₁ / 2) ‖y - x‖²` for all `x, y ∈ ℝⁿ`. -/
theorem apply_le_quadratic_upper (h : BasicAssumption f G μ fLow L₁ σ α)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + L₁ / 2 * ‖y - x‖ ^ 2 :=
  h.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Continuity of `f` under `BasicAssumption`. -/
theorem continuous_f (h : BasicAssumption f G μ fLow L₁ σ α) : Continuous f :=
  h.differentiable_f.continuous

/-- Continuity of `∇ f` under `BasicAssumption`. -/
theorem continuous_grad (h : BasicAssumption f G μ fLow L₁ σ α) : Continuous (∇ f) :=
  h.hasLipschitzGrad.continuous_grad

/-- Measurability of `z ↦ G x z` for each fixed `x`. -/
theorem measurable_G_right (h : BasicAssumption f G μ fLow L₁ σ α)
    (x : EuclideanSpace ℝ (Fin n)) : Measurable (fun z ↦ G x z) :=
  h.measurable_G.comp (measurable_const.prodMk measurable_id)

/-- Bochner integrability of `z ↦ G x z - ∇ f x` deduced from the finite `α`-th central moment. -/
theorem integrable_sub_grad (h : BasicAssumption f G μ fLow L₁ σ α)
    (x : EuclideanSpace ℝ (Fin n)) : Integrable (fun z ↦ G x z - ∇ f x) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_μ
  have hmeas : AEStronglyMeasurable (fun z ↦ G x z - ∇ f x) μ :=
    ((h.measurable_G_right x).sub measurable_const).aestronglyMeasurable
  have hp_ne_zero : ENNReal.ofReal α ≠ 0 := by
    simp [lt_trans zero_lt_one h.one_lt_α]
  have hp_ne_top : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem : MemLp (fun z ↦ G x z - ∇ f x) (ENNReal.ofReal α) μ := by
    rw [← memLp_norm_rpow_iff (q := ENNReal.ofReal α) hmeas hp_ne_zero hp_ne_top]
    rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one h.one_lt_α).le,
      ENNReal.div_self hp_ne_zero hp_ne_top]
    exact memLp_one_iff_integrable.mpr (h.integrable_central_moment x)
  exact hmem.integrable (ENNReal.one_le_ofReal.mpr h.one_lt_α.le)

/-- Bochner integrability of `z ↦ G x z` at every `x ∈ ℝⁿ`. -/
theorem integrable_G (h : BasicAssumption f G μ fLow L₁ σ α)
    (x : EuclideanSpace ℝ (Fin n)) : Integrable (fun z ↦ G x z) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_μ
  exact ((h.integrable_sub_grad x).add (integrable_const (∇ f x))).congr
    (Eventually.of_forall fun z ↦ sub_add_cancel (G x z) (∇ f x))

/-- Mean-zero noise identity `∫ z, (G x z - ∇ f x) ∂μ = 0`. -/
theorem integral_sub_grad_eq_zero (h : BasicAssumption f G μ fLow L₁ σ α)
    (x : EuclideanSpace ℝ (Fin n)) : ∫ z, (G x z - ∇ f x) ∂μ = 0 := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_μ
  rw [integral_sub (h.integrable_G x) (integrable_const (∇ f x)), h.unbiased x,
    integral_const, probReal_univ, one_smul, sub_self]

end BasicAssumption

/-- Higher-order smoothness assumption: `f` is `C^p` on `ℝⁿ` for some
integer `p ≥ 2` and `D^p f` is `Lₚ`-Lipschitz continuous with `Lₚ > 0`. -/
structure HighOrderSmoothAssumption {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (Lₚ : ℝ) : Prop where
  /-- Order bound `p ≥ 2`. -/
  two_le_p : 2 ≤ p
  /-- Positivity `Lₚ > 0` of the `p`-th derivative Lipschitz constant. -/
  Lₚ_pos : 0 < Lₚ
  /-- `p`-th order continuous differentiability of `f` on `ℝⁿ`. -/
  contDiff_f : ContDiff ℝ p f
  /-- Global `Lₚ`-Lipschitz continuity of `D^p f`. -/
  iteratedFDeriv_lipschitz : ∀ x y : EuclideanSpace ℝ (Fin n),
    ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤ Lₚ * ‖x - y‖

/-- Weakly average smoothness assumption: there exists `L > 0` such
that `𝔼[‖G(x; ξ) - G(y; ξ)‖^α] ≤ L^α ‖x - y‖^α` for all `x, y ∈ ℝⁿ`. -/
structure WeaklyAverageSmoothAssumption {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ξ) (α L : ℝ) : Prop where
  /-- Positivity `L > 0` of the weakly average smoothness constant. -/
  L_pos : 0 < L
  /-- Integrability of `z ↦ ‖G(x; z) - G(y; z)‖^α` for all `x, y ∈ ℝⁿ`. -/
  integrable_diff_moment : ∀ x y : EuclideanSpace ℝ (Fin n),
    Integrable (fun z ↦ ‖G x z - G y z‖ ^ α) μ
  /-- Uniform `α`-th moment Lipschitz bound `𝔼[‖G(x; ξ) - G(y; ξ)‖^α] ≤ L^α ‖x - y‖^α`. -/
  diff_moment_le : ∀ x y : EuclideanSpace ℝ (Fin n),
    ∫ z, ‖G x z - G y z‖ ^ α ∂μ ≤ L ^ α * ‖x - y‖ ^ α

/-- Uniform random output index `ι_K` drawn from `{0, …, K - 1}` independently of the stochastic
oracle sample stream `ξ = {ξ^k}_{k ≥ 0}`. -/
structure IsUniformOutputIndex {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (ξ : ℕ → Ω → Ξ) (K : ℕ) (ι_K : Ω → ℕ) : Prop where
  /-- Measurability of `ι_K`. -/
  measurable_index : Measurable ι_K
  /-- Range bound `ι_K(ω) < K` for every `ω ∈ Ω`. -/
  lt_horizon : ∀ ω : Ω, ι_K ω < K
  /-- Independence of `ι_K` from the entire sample trajectory `ω ↦ (k ↦ ξ k ω)`. -/
  indep_samples : IndepFun ι_K (fun ω k ↦ ξ k ω) P
  /-- Uniform distribution `P(ι_K = k) = 1 / K` on `{0, …, K - 1}`. -/
  prob_eq : ∀ k < K, P (ι_K ⁻¹' {k}) = (K : ℝ≥0∞)⁻¹

/-- Expectation identity `𝔼[ψ_{ι_K}(ξ)] = K⁻¹ ∑_{k=0}^{K-1} 𝔼[ψ_k(ξ)]` for any integrable stream
observables `ψ_k : (ℕ → Ξ) → ℝ`. -/
theorem integral_comp_isUniformOutputIndex {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K)
    {ψ : ℕ → (ℕ → Ξ) → ℝ}
    (hψ_meas : ∀ k < K, Measurable (ψ k))
    (hψ_int : ∀ k < K, Integrable (fun ω ↦ ψ k (fun j ↦ ξ j ω)) P) :
    (∫ ω, ψ (ι_K ω) (fun j ↦ ξ j ω) ∂P) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ψ k (fun j ↦ ξ j ω) ∂P := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ψ k (fun j ↦ ξ j ω)
  have hdecomp : ∀ ω : Ω, Y (ι_K ω) ω =
      ∑ k ∈ Finset.range K, (ι_K ⁻¹' {k}).indicator (Y k) ω := by
    intro ω
    rw [Finset.sum_eq_single (ι_K ω)]
    · simp
    · intro k _ hk
      exact Set.indicator_of_notMem (s := ι_K ⁻¹' {k})
        (fun hmem ↦ hk (Set.mem_singleton_iff.mp hmem).symm) (Y k)
    · intro hmem
      exact absurd (Finset.mem_range.mpr (hι.lt_horizon ω)) hmem
  have hind_int : ∀ k ∈ Finset.range K, Integrable ((ι_K ⁻¹' {k}).indicator (Y k)) P := by
    intro k hk
    exact (hψ_int k (Finset.mem_range.mp hk)).indicator
      (hι.measurable_index (measurableSet_singleton k))
  have hsum_int : ∀ s : Finset ℕ, (∀ k ∈ s, Integrable ((ι_K ⁻¹' {k}).indicator (Y k)) P) →
      Integrable (fun ω ↦ ∑ k ∈ s, (ι_K ⁻¹' {k}).indicator (Y k) ω) P ∧
        (∫ ω, (∑ k ∈ s, (ι_K ⁻¹' {k}).indicator (Y k) ω) ∂P) =
          ∑ k ∈ s, ∫ ω, (ι_K ⁻¹' {k}).indicator (Y k) ω ∂P := by
    intro s
    refine Finset.induction_on s (fun _ ↦ ⟨by simp, by simp⟩) fun a t hat ih ht ↦ ?_
    simp_rw [Finset.sum_insert hat]
    have ha : Integrable ((ι_K ⁻¹' {a}).indicator (Y a)) P := ht a (Finset.mem_insert_self a t)
    have ht' := ih (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
    exact ⟨ha.add ht'.1, by rw [integral_add ha ht'.1, ht'.2]⟩
  change (∫ ω, Y (ι_K ω) ω ∂P) = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, Y k ω ∂P
  simp_rw [hdecomp]
  rw [(hsum_int (Finset.range K) hind_int).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < K := Finset.mem_range.mp hk
  have hYk_indep : IndepFun ((ι_K ⁻¹' {k}).indicator (1 : Ω → ℝ)) (Y k) P := by
    have hcomp : (({k} : Set ℕ).indicator (1 : ℕ → ℝ)) ∘ ι_K =
        (ι_K ⁻¹' {k}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : ι_K ω = k <;> simp [hω]
    rw [← hcomp]
    exact hι.indep_samples.comp
      ((measurable_const : Measurable (1 : ℕ → ℝ)).indicator (measurableSet_singleton k))
      (hψ_meas k hk_lt)
  have hmul : (ι_K ⁻¹' {k}).indicator (Y k) = ((ι_K ⁻¹' {k}).indicator (1 : Ω → ℝ)) * Y k := by
    ext ω
    by_cases hω : ω ∈ ι_K ⁻¹' {k} <;> simp [hω]
  have hYk_meas : Measurable (Y k) := (hψ_meas k hk_lt).comp (measurable_pi_iff.mpr hξ)
  rw [hmul, hYk_indep.integral_mul_eq_mul_integral
    ((measurable_const : Measurable (1 : Ω → ℝ)).indicator
      (hι.measurable_index (measurableSet_singleton k))).aestronglyMeasurable
    hYk_meas.aestronglyMeasurable]
  rw [integral_indicator_one (hι.measurable_index (measurableSet_singleton k)), Measure.real,
    hι.prob_eq k hk_lt, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-! ### Section 3.1: Algorithm 1 (Normalized SFOM with Polyak Momentum) & Constants -/

/-- Joint `(x^k, m^k)` recursion of Algorithm 1, initialized from
`m⁻¹ = 0` and `θ₋₁ = 1` so `(x⁰, m⁰) = (x₀, G(x₀; ξ⁰))`. -/
def polyakState {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0, ω => (x₀, G x₀ (ξ 0 ω))
  | k + 1, ω =>
      let prev := polyakState G x₀ η θ ξ k ω
      let xNext := prev.1 - η k • normalizedDir prev.2
      let mNext := (1 - θ k) • prev.2 + θ k • G xNext (ξ (k + 1) ω)
      (xNext, mNext)

/-- Iterate sequence `x^k` generated by Algorithm 1. -/
def polyakIter {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (polyakState G x₀ η θ ξ k ω).1

/-- Momentum search direction `m^k` generated by Algorithm 1. -/
def polyakDir {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (polyakState G x₀ η θ ξ k ω).2

/-- Definitional unfolding of `polyakIter`. -/
theorem polyakIter_def {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakIter G x₀ η θ ξ k ω = (polyakState G x₀ η θ ξ k ω).1 := by rfl

/-- Definitional unfolding of `polyakDir`. -/
theorem polyakDir_def {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakDir G x₀ η θ ξ k ω = (polyakState G x₀ η θ ξ k ω).2 := by rfl

@[simp, grind =]
theorem polyakIter_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    polyakIter G x₀ η θ ξ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem polyakDir_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    polyakDir G x₀ η θ ξ 0 ω = G x₀ (ξ 0 ω) := by rfl

/-- Consistency of `polyakDir ... 0` with `m⁰ = (1 - θ₋₁) m⁻¹ + θ₋₁ G(x⁰; ξ⁰)` at `(m⁻¹, θ₋₁) =
(0, 1)`. -/
theorem polyakDir_zero_eq_init {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    polyakDir G x₀ η θ ξ 0 ω =
      (1 - (1 : ℝ)) • (0 : EuclideanSpace ℝ (Fin n)) +
        (1 : ℝ) • G (polyakIter G x₀ η θ ξ 0 ω) (ξ 0 ω) := by
  simp

@[simp, grind =]
theorem polyakIter_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakIter G x₀ η θ ξ (k + 1) ω =
      polyakIter G x₀ η θ ξ k ω - η k • normalizedDir (polyakDir G x₀ η θ ξ k ω) := by rfl

@[simp, grind =]
theorem polyakDir_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakDir G x₀ η θ ξ (k + 1) ω =
      (1 - θ k) • polyakDir G x₀ η θ ξ k ω +
        θ k • G (polyakIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω) := by rfl

/-- Complexity constant `M_{1,α}` for Polyak momentum with known `α`. -/
def M1Alpha {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fLow L₁ σ α : ℝ) : ℝ :=
  2 * (f x₀ - fLow + 3 * σ ^ α + L₁ + (α - 1) * (2 / α) ^ (α / (α - 1)) + 3 * L₁ ^ α)

/-- Definitional unfolding of `M1Alpha`. -/
theorem M1Alpha_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fLow L₁ σ α : ℝ) :
    M1Alpha f x₀ fLow L₁ σ α =
      2 * (f x₀ - fLow + 3 * σ ^ α + L₁ + (α - 1) * (2 / α) ^ (α / (α - 1)) +
        3 * L₁ ^ α) := by rfl

/-- Step-size schedule `η_k = 1 / (k + 1)^{(2α - 1)/(3α - 2)}` for Polyak momentum with known
`α`. -/
def pmKnownEta (α : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ ((2 * α - 1) / (3 * α - 2))

/-- Definitional unfolding of `pmKnownEta`. -/
theorem pmKnownEta_def (α : ℝ) (k : ℕ) :
    pmKnownEta α k = 1 / ((k : ℝ) + 1) ^ ((2 * α - 1) / (3 * α - 2)) := by rfl

@[simp, grind =]
theorem pmKnownEta_apply (α : ℝ) (k : ℕ) :
    pmKnownEta α k = 1 / ((k : ℝ) + 1) ^ ((2 * α - 1) / (3 * α - 2)) := by rfl

/-- Momentum weight schedule `θ_k = 1 / (k + 1)^{α/(3α - 2)}` for Polyak momentum with known `α`. -/
def pmKnownTheta (α : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ (α / (3 * α - 2))

/-- Definitional unfolding of `pmKnownTheta`. -/
theorem pmKnownTheta_def (α : ℝ) (k : ℕ) :
    pmKnownTheta α k = 1 / ((k : ℝ) + 1) ^ (α / (3 * α - 2)) := by rfl

@[simp, grind =]
theorem pmKnownTheta_apply (α : ℝ) (k : ℕ) :
    pmKnownTheta α k = 1 / ((k : ℝ) + 1) ^ (α / (3 * α - 2)) := by rfl

/-- First complexity constant `M̃_{1,α}` for Polyak momentum with unknown `α`. -/
def M1AlphaTilde {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fLow L₁ σ α : ℝ) : ℝ :=
  2 * (f x₀ - fLow + σ ^ α + L₁ / 2 + 3 * L₁ ^ α)

/-- Definitional unfolding of `M1AlphaTilde`. -/
theorem M1AlphaTilde_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fLow L₁ σ α : ℝ) :
    M1AlphaTilde f x₀ fLow L₁ σ α = 2 * (f x₀ - fLow + σ ^ α + L₁ / 2 + 3 * L₁ ^ α) := by rfl

/-- Second complexity constant `M̂_{1,α}` for Polyak momentum with unknown `α`. -/
def M1AlphaHat (σ α : ℝ) : ℝ :=
  2 * ((α - 1) * (2 / α) ^ (α / (α - 1)) + 2 * σ ^ α)

/-- Definitional unfolding of `M1AlphaHat`. -/
theorem M1AlphaHat_def (σ α : ℝ) :
    M1AlphaHat σ α = 2 * ((α - 1) * (2 / α) ^ (α / (α - 1)) + 2 * σ ^ α) := by rfl

/-- Step-size schedule `η_k = 1 / (k + 1)^{3/4}` for Polyak momentum with unknown `α`. -/
def pmUnknownEta (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 4)

/-- Definitional unfolding of `pmUnknownEta`. -/
theorem pmUnknownEta_def (k : ℕ) : pmUnknownEta k = 1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 4) := by rfl

@[simp, grind =]
theorem pmUnknownEta_apply (k : ℕ) : pmUnknownEta k = 1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 4) := by rfl

/-- Momentum weight schedule `θ_k = 1 / (k + 1)^{1/2}` for Polyak momentum with unknown `α`. -/
def pmUnknownTheta (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `pmUnknownTheta`. -/
theorem pmUnknownTheta_def (k : ℕ) :
    pmUnknownTheta k = 1 / ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by rfl

@[simp, grind =]
theorem pmUnknownTheta_apply (k : ℕ) :
    pmUnknownTheta k = 1 / ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by rfl

/-! ### Section 3.2: Algorithm 2 (Multi-Extrapolated Momentum) & Constants -/

/-- Joint `(x^k, z^k, m^k)` recursion of Algorithm 2, initialized from
`x⁻¹ = x⁰`, `m⁻¹ = 0`, and `(γ_{-1,t}, θ_{-1,t}) = (1, 1 / q)` so `z^{0,t} = x₀` and
`m⁰ = G(x₀; ξ⁰)`. -/
def multiExtrapState {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × (ℕ → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)
  | 0, ω => (x₀, fun _ ↦ x₀, G x₀ (ξ 0 ω))
  | k + 1, ω =>
      let prev := multiExtrapState G x₀ q η γ θ ξ k ω
      let xNext := prev.1 - η k • normalizedDir prev.2.2
      let zNext : ℕ → EuclideanSpace ℝ (Fin n) :=
        fun t ↦ xNext + ((1 - γ k t) / γ k t) • (xNext - prev.1)
      let mNext :=
        (1 - ∑ t ∈ Finset.Icc 1 q, θ k t) • prev.2.2 +
          ∑ t ∈ Finset.Icc 1 q, θ k t • G (zNext t) (ξ (k + 1) ω)
      (xNext, zNext, mNext)

/-- Iterate sequence `x^k` generated by Algorithm 2. -/
def multiExtrapIter {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (multiExtrapState G x₀ q η γ θ ξ k ω).1

/-- Extrapolated point `z^{k, t}` generated by Algorithm 2. -/
def multiExtrapPoint {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (multiExtrapState G x₀ q η γ θ ξ k ω).2.1 t

/-- Momentum search direction `m^k` generated by Algorithm 2. -/
def multiExtrapDir {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (multiExtrapState G x₀ q η γ θ ξ k ω).2.2

@[simp, grind =]
theorem multiExtrapIter_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    multiExtrapIter G x₀ q η γ θ ξ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem multiExtrapPoint_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    multiExtrapPoint G x₀ q η γ θ ξ 0 t ω = x₀ := by rfl

@[simp, grind =]
theorem multiExtrapDir_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    multiExtrapDir G x₀ q η γ θ ξ 0 ω = G x₀ (ξ 0 ω) := by rfl

/-- Consistency of `multiExtrapDir ... 0` with the `k = 0` update from `x⁻¹ = x⁰`, `m⁻¹ = 0`, and
`(γ_{-1,t}, θ_{-1,t}) = (1, 1 / q)` whenever `1 ≤ q`. -/
theorem multiExtrapDir_zero_eq_init {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {q : ℕ} (hq : 1 ≤ q) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    multiExtrapDir G x₀ q η γ θ ξ 0 ω =
      (1 - ∑ _t ∈ Finset.Icc 1 q, (1 / (q : ℝ))) • (0 : EuclideanSpace ℝ (Fin n)) +
        ∑ t ∈ Finset.Icc 1 q,
          (1 / (q : ℝ)) • G (multiExtrapPoint G x₀ q η γ θ ξ 0 t ω) (ξ 0 ω) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multiExtrapDir_zero, smul_zero, zero_add]
  simp only [multiExtrapPoint_zero, Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hq_ne, one_smul]

@[simp, grind =]
theorem multiExtrapIter_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω =
      multiExtrapIter G x₀ q η γ θ ξ k ω -
        η k • normalizedDir (multiExtrapDir G x₀ q η γ θ ξ k ω) := by rfl

@[simp, grind =]
theorem multiExtrapPoint_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k t : ℕ) (ω : Ω) :
    multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω =
      multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω +
        ((1 - γ k t) / γ k t) •
          (multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω -
            multiExtrapIter G x₀ q η γ θ ξ k ω) := by rfl

@[simp, grind =]
theorem multiExtrapDir_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    multiExtrapDir G x₀ q η γ θ ξ (k + 1) ω =
      (1 - ∑ t ∈ Finset.Icc 1 q, θ k t) • multiExtrapDir G x₀ q η γ θ ξ k ω +
        ∑ t ∈ Finset.Icc 1 q,
          θ k t • G (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω) := by rfl

/-- Vandermonde linear system condition: for every `k ≥ 0` and every order
`r ∈ {1, …, q}`, `∑_{t=1}^q θ_{k,t} / γ_{k,t}^r = 1`. -/
def VandermondeExtrapCond (q : ℕ) (γ θ : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ r ∈ Finset.Icc 1 q, ∑ t ∈ Finset.Icc 1 q, θ k t / (γ k t) ^ r = 1

/-- Definitional unfolding of `VandermondeExtrapCond`. -/
theorem vandermondeExtrapCond_def (q : ℕ) (γ θ : ℕ → ℕ → ℝ) :
    VandermondeExtrapCond q γ θ =
      (∀ k : ℕ, ∀ r ∈ Finset.Icc 1 q, ∑ t ∈ Finset.Icc 1 q, θ k t / (γ k t) ^ r = 1) := by rfl

theorem vandermondeExtrapCond_iff {q : ℕ} {γ θ : ℕ → ℕ → ℝ} :
    VandermondeExtrapCond q γ θ ↔
      ∀ k : ℕ, ∀ r ∈ Finset.Icc 1 q, ∑ t ∈ Finset.Icc 1 q, θ k t / (γ k t) ^ r = 1 := by rfl

/-- Unit-interval momentum sum condition: `∑_{t=1}^q θ_{k,t} ∈ (0, 1)` for
all `k ≥ 0`. -/
def SumThetaInUnit (q : ℕ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < ∑ t ∈ Finset.Icc 1 q, θ k t ∧ ∑ t ∈ Finset.Icc 1 q, θ k t < 1

/-- Definitional unfolding of `SumThetaInUnit`. -/
theorem sumThetaInUnit_def (q : ℕ) (θ : ℕ → ℕ → ℝ) :
    SumThetaInUnit q θ =
      (∀ k : ℕ, 0 < ∑ t ∈ Finset.Icc 1 q, θ k t ∧ ∑ t ∈ Finset.Icc 1 q, θ k t < 1) := by rfl

theorem sumThetaInUnit_iff {q : ℕ} {θ : ℕ → ℕ → ℝ} :
    SumThetaInUnit q θ ↔
      ∀ k : ℕ, 0 < ∑ t ∈ Finset.Icc 1 q, θ k t ∧ ∑ t ∈ Finset.Icc 1 q, θ k t < 1 := by rfl

/-- Reciprocal-square extrapolation weight `γ_{k,t} = γ_k / t²`. -/
def memExtrapGamma (γBase : ℕ → ℝ) (k t : ℕ) : ℝ :=
  γBase k / (t : ℝ) ^ 2

/-- Definitional unfolding of `memExtrapGamma`. -/
theorem memExtrapGamma_def (γBase : ℕ → ℝ) (k t : ℕ) :
    memExtrapGamma γBase k t = γBase k / (t : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem memExtrapGamma_apply (γBase : ℕ → ℝ) (k t : ℕ) :
    memExtrapGamma γBase k t = γBase k / (t : ℝ) ^ 2 := by rfl

/-- Lagrange-Vandermonde momentum weight `θ_{k,t}`. -/
def memExtrapTheta (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) : ℝ :=
  (∏ s ∈ (Finset.Icc 1 q).erase t, (1 - (s : ℝ) ^ 2 / γBase k)) /
    (((t : ℝ) ^ 2 / γBase k) *
      ∏ s ∈ (Finset.Icc 1 q).erase t, (((t : ℝ) ^ 2 - (s : ℝ) ^ 2) / γBase k))

/-- Definitional unfolding of `memExtrapTheta`. -/
theorem memExtrapTheta_def (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) :
    memExtrapTheta q γBase k t =
      (∏ s ∈ (Finset.Icc 1 q).erase t, (1 - (s : ℝ) ^ 2 / γBase k)) /
        (((t : ℝ) ^ 2 / γBase k) *
          ∏ s ∈ (Finset.Icc 1 q).erase t, (((t : ℝ) ^ 2 - (s : ℝ) ^ 2) / γBase k)) := by rfl

@[simp, grind =]
theorem memExtrapTheta_apply (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) :
    memExtrapTheta q γBase k t =
      (∏ s ∈ (Finset.Icc 1 q).erase t, (1 - (s : ℝ) ^ 2 / γBase k)) /
        (((t : ℝ) ^ 2 / γBase k) *
          ∏ s ∈ (Finset.Icc 1 q).erase t, (((t : ℝ) ^ 2 - (s : ℝ) ^ 2) / γBase k)) := by rfl

/-- Complexity constant `M_{p,α}` for multi-extrapolated momentum with known `α`. -/
def MpAlpha {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (p : ℕ) (fLow L₁ Lₚ σ α : ℝ) : ℝ :=
  4 * (f x₀ - fLow + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α + L₁ / 2 +
    (30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
    306 * (p : ℝ) ^ (2 * α * (p : ℝ)) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α +
    64 * ((p : ℝ) - 1) ^ α * σ ^ α)

/-- Definitional unfolding of `MpAlpha`. -/
theorem MpAlpha_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (p : ℕ) (fLow L₁ Lₚ σ α : ℝ) :
    MpAlpha f x₀ p fLow L₁ Lₚ σ α =
      4 * (f x₀ - fLow + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α + L₁ / 2 +
        (30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
        306 * (p : ℝ) ^ (2 * α * (p : ℝ)) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α +
        64 * ((p : ℝ) - 1) ^ α * σ ^ α) := by rfl

/-- Step-size schedule `η_k = 1 / (k + 4)^{(pα + α - 1)/(p(2α - 1) + α - 1)}` for Algorithm 2 with
known `α`. -/
def memKnownEta (p : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 4) ^ (((p : ℝ) * α + α - 1) / ((p : ℝ) * (2 * α - 1) + α - 1))

/-- Definitional unfolding of `memKnownEta`. -/
theorem memKnownEta_def (p : ℕ) (α : ℝ) (k : ℕ) :
    memKnownEta p α k =
      1 / ((k : ℝ) + 4) ^ (((p : ℝ) * α + α - 1) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by rfl

@[simp, grind =]
theorem memKnownEta_apply (p : ℕ) (α : ℝ) (k : ℕ) :
    memKnownEta p α k =
      1 / ((k : ℝ) + 4) ^ (((p : ℝ) * α + α - 1) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by rfl

/-- Base extrapolation schedule `γ_k = 1 / (k + 4)^{pα/(p(2α - 1) + α - 1)}` for Algorithm 2 with
known `α`. -/
def memKnownGammaBase (p : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 4) ^ (((p : ℝ) * α) / ((p : ℝ) * (2 * α - 1) + α - 1))

/-- Definitional unfolding of `memKnownGammaBase`. -/
theorem memKnownGammaBase_def (p : ℕ) (α : ℝ) (k : ℕ) :
    memKnownGammaBase p α k =
      1 / ((k : ℝ) + 4) ^ (((p : ℝ) * α) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by rfl

@[simp, grind =]
theorem memKnownGammaBase_apply (p : ℕ) (α : ℝ) (k : ℕ) :
    memKnownGammaBase p α k =
      1 / ((k : ℝ) + 4) ^ (((p : ℝ) * α) / ((p : ℝ) * (2 * α - 1) + α - 1)) := by rfl

/-- First complexity constant `M̃_{p,α}` for multi-extrapolated momentum with unknown `α`. -/
def MpAlphaTilde {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (p : ℕ) (fLow L₁ Lₚ σ α : ℝ) : ℝ :=
  4 * (f x₀ - fLow + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α + L₁ / 2 +
    306 * (p : ℝ) ^ (2 * (p : ℝ) * α) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α)

/-- Definitional unfolding of `MpAlphaTilde`. -/
theorem MpAlphaTilde_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (p : ℕ) (fLow L₁ Lₚ σ α : ℝ) :
    MpAlphaTilde f x₀ p fLow L₁ Lₚ σ α =
      4 * (f x₀ - fLow + (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ α + L₁ / 2 +
        306 * (p : ℝ) ^ (2 * (p : ℝ) * α) * Lₚ ^ α / (Nat.factorial p : ℝ) ^ α) := by rfl

/-- Second complexity constant `M̂_{p,α}` for multi-extrapolated momentum with unknown `α`. -/
def MpAlphaHat (p : ℕ) (σ α : ℝ) : ℝ :=
  8 * ((30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
    64 * ((p : ℝ) - 1) ^ α * σ ^ α)

/-- Definitional unfolding of `MpAlphaHat`. -/
theorem MpAlphaHat_def (p : ℕ) (σ α : ℝ) :
    MpAlphaHat p σ α =
      8 * ((30 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
        64 * ((p : ℝ) - 1) ^ α * σ ^ α) := by rfl

/-- Step-size schedule `η_k = 1 / (k + 4)^{(2p + 1)/(3p + 1)}` for Algorithm 2 with unknown `α`. -/
def memUnknownEta (p : ℕ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 4) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1))

/-- Definitional unfolding of `memUnknownEta`. -/
theorem memUnknownEta_def (p : ℕ) (k : ℕ) :
    memUnknownEta p k = 1 / ((k : ℝ) + 4) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem memUnknownEta_apply (p : ℕ) (k : ℕ) :
    memUnknownEta p k = 1 / ((k : ℝ) + 4) ^ ((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)) := by rfl

/-- Base extrapolation schedule `γ_k = 1 / (k + 4)^{2p/(3p + 1)}` for Algorithm 2 with unknown
`α`. -/
def memUnknownGammaBase (p : ℕ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 4) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))

/-- Definitional unfolding of `memUnknownGammaBase`. -/
theorem memUnknownGammaBase_def (p : ℕ) (k : ℕ) :
    memUnknownGammaBase p k = 1 / ((k : ℝ) + 4) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem memUnknownGammaBase_apply (p : ℕ) (k : ℕ) :
    memUnknownGammaBase p k = 1 / ((k : ℝ) + 4) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by rfl

/-! ### Section 3.3: Algorithm 3 (Normalized SFOM with Recursive Momentum) & Constants -/

/-- Joint `(x^k, m^k)` recursion of Algorithm 3, initialized from
`x⁻¹ = x⁰`, `m⁻¹ = 0`, and `θ₋₁ = 1` so `(x⁰, m⁰) = (x₀, G(x₀; ξ⁰))`. -/
def recursiveState {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0, ω => (x₀, G x₀ (ξ 0 ω))
  | k + 1, ω =>
      let prev := recursiveState G x₀ η θ ξ k ω
      let xNext := prev.1 - η k • normalizedDir prev.2
      let mNext :=
        (1 - θ k) • prev.2 + G xNext (ξ (k + 1) ω) - (1 - θ k) • G prev.1 (ξ (k + 1) ω)
      (xNext, mNext)

/-- Iterate sequence `x^k` generated by Algorithm 3. -/
def recursiveIter {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (recursiveState G x₀ η θ ξ k ω).1

/-- Momentum search direction `m^k` generated by Algorithm 3. -/
def recursiveDir {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (recursiveState G x₀ η θ ξ k ω).2

@[simp, grind =]
theorem recursiveIter_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    recursiveIter G x₀ η θ ξ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem recursiveDir_zero {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    recursiveDir G x₀ η θ ξ 0 ω = G x₀ (ξ 0 ω) := by rfl

/-- Consistency of `recursiveDir ... 0` with
`m⁰ = (1 - θ₋₁) m⁻¹ + G(x⁰; ξ⁰) - (1 - θ₋₁) G(x⁻¹; ξ⁰)` at `(x⁻¹, m⁻¹, θ₋₁) = (x₀, 0, 1)`. -/
theorem recursiveDir_zero_eq_init {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    recursiveDir G x₀ η θ ξ 0 ω =
      (1 - (1 : ℝ)) • (0 : EuclideanSpace ℝ (Fin n)) +
        G (recursiveIter G x₀ η θ ξ 0 ω) (ξ 0 ω) -
        (1 - (1 : ℝ)) • G x₀ (ξ 0 ω) := by
  simp

@[simp, grind =]
theorem recursiveIter_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    recursiveIter G x₀ η θ ξ (k + 1) ω =
      recursiveIter G x₀ η θ ξ k ω - η k • normalizedDir (recursiveDir G x₀ η θ ξ k ω) := by rfl

@[simp, grind =]
theorem recursiveDir_succ {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    recursiveDir G x₀ η θ ξ (k + 1) ω =
      (1 - θ k) • recursiveDir G x₀ η θ ξ k ω +
        G (recursiveIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω) -
        (1 - θ k) • G (recursiveIter G x₀ η θ ξ k ω) (ξ (k + 1) ω) := by rfl

/-- Complexity constant `M_α` for recursive momentum with known `α`. -/
def MAlphaRm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fLow L₁ L σ α : ℝ) : ℝ :=
  2 * (f x₀ - fLow + σ ^ α + L₁ / 2 +
    (2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
    12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α)

/-- Definitional unfolding of `MAlphaRm`. -/
theorem MAlphaRm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fLow L₁ L σ α : ℝ) :
    MAlphaRm f x₀ fLow L₁ L σ α =
      2 * (f x₀ - fLow + σ ^ α + L₁ / 2 +
        (2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
        12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α) := by rfl

/-- Coupled step-size and momentum schedule `η_k = θ_k = 1 / (k + 1)^{α/(2α - 1)}` for Algorithm 3
with known `α`. -/
def rmKnownStep (α : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ (α / (2 * α - 1))

/-- Definitional unfolding of `rmKnownStep`. -/
theorem rmKnownStep_def (α : ℝ) (k : ℕ) :
    rmKnownStep α k = 1 / ((k : ℝ) + 1) ^ (α / (2 * α - 1)) := by rfl

@[simp, grind =]
theorem rmKnownStep_apply (α : ℝ) (k : ℕ) :
    rmKnownStep α k = 1 / ((k : ℝ) + 1) ^ (α / (2 * α - 1)) := by rfl

/-- First complexity constant `M̃_α` for recursive momentum with unknown `α`. -/
def MAlphaRmTilde {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fLow L₁ σ α : ℝ) : ℝ :=
  2 * (f x₀ - fLow + σ ^ α + L₁ / 2)

/-- Definitional unfolding of `MAlphaRmTilde`. -/
theorem MAlphaRmTilde_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fLow L₁ σ α : ℝ) :
    MAlphaRmTilde f x₀ fLow L₁ σ α = 2 * (f x₀ - fLow + σ ^ α + L₁ / 2) := by rfl

/-- Second complexity constant `M̂_α` for recursive momentum with unknown `α`. -/
def MAlphaRmHat (L₁ L σ α : ℝ) : ℝ :=
  2 * ((2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
    12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α)

/-- Definitional unfolding of `MAlphaRmHat`. -/
theorem MAlphaRmHat_def (L₁ L σ α : ℝ) :
    MAlphaRmHat L₁ L σ α =
      2 * ((2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
        12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α) := by rfl

/-- Coupled step-size and momentum schedule `η_k = θ_k = 1 / (k + 1)^{2/3}` for Algorithm 3 with
unknown `α`. -/
def rmUnknownStep (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)

/-- Definitional unfolding of `rmUnknownStep`. -/
theorem rmUnknownStep_def (k : ℕ) : rmUnknownStep k = 1 / ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) := by rfl

@[simp, grind =]
theorem rmUnknownStep_apply (k : ℕ) : rmUnknownStep k = 1 / ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) := by rfl

end Papers.arxiv_2506_11214
