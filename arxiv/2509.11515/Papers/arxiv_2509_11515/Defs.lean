module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Whole-Line Function Spaces and Operators for Bi-Laplacian Equations with Transport

This module sets up the Carathéodory nonlinearity hypotheses, Nemytskii $L^2(\Omega)$ superposition
bounds, scalar weak derivative projections on one-dimensional fourth-order Sobolev spaces, and the
whole-line ($\Omega = \mathbb{R}$) differential, Fourier, multiplier, and nonlocal integral
operators for stationary fourth-order integro-differential equations with transport
(`arXiv:2509.11515`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2509_11515.IsCaratheodoryLipschitz`: Carathéodory regularity, affine $L^2(\Omega)$
  growth, and uniform state-Lipschitz continuity for $F : \mathbb{R} \times \Omega \to \mathbb{R}$.
* `Papers.arxiv_2509_11515.nemytskiiLp`: Nemytskii superposition map sending $L^2(\Omega)$ into
  $L^2(\Omega)$ with Lipschitz constant $l$.
* `Papers.arxiv_2509_11515.wkpDerivL`, `Papers.arxiv_2509_11515.wkpFourOfChain`,
  `Papers.arxiv_2509_11515.h4RealDerivL`: scalar weak derivative projections of orders
  $0, \dots, 4$ on $W^{4,2}(\Omega)$ and $H^4(\mathbb{R})$, plus weak-chain synthesis.
* `Papers.arxiv_2509_11515.h4RealGraphNorm`,
  `Papers.arxiv_2509_11515.realLineBiLaplacianTransportOp`,
  `Papers.arxiv_2509_11515.realLineSymbol`,
  `Papers.arxiv_2509_11515.realFourierTransform`,
  `Papers.arxiv_2509_11515.realPlancherelTransform`,
  `Papers.arxiv_2509_11515.realLineMultiplierNorm`,
  `Papers.arxiv_2509_11515.HasRealLineZeroMean`,
  `Papers.arxiv_2509_11515.SolvesRealLineAuxProblem`,
  `Papers.arxiv_2509_11515.SolvesRealLineEquation`: whole-line graph norm, differential operator
  $L_{a,b}$, symbol $\lambda_{a,b}(p)$, Fourier transforms, multiplier norm $N_{a,b}$, zero-mean
  orthogonality condition, and auxiliary/nonlinear equation predicates.

## Source correspondence

* Nonlinearity regularity assumption (`nfnldbi.tex:238-253`):
  `IsCaratheodoryLipschitz`, `memLp_nemytskii_of_caratheodoryLipschitz`, `norm_nemytskiiLp_sub_le`.
* Whole-line equations and operators (`nfnldbi.tex:193-197`, `262-265`, `280-284`, `300-304`):
  `SolvesRealLineEquation`, `SolvesRealLineAuxProblem`, `h4RealGraphNorm`,
  `realLineBiLaplacianTransportOp`, `realLineSymbol`.
* Whole-line Fourier transform and multiplier norm (`nfnldbi.tex:1076-1098`, `1120-1122`,
  `1206-1213`): `realFourierTransform`, `realPlancherelTransform`, `realLineMultiplierNorm`,
  `HasRealLineZeroMean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set ContinuousLinearMap TauCeti
open scoped ENNReal NNReal

/-! ### Section 1: Carathéodory Nonlinearity and Nemytskii Operator -/

/-- Carathéodory regularity, affine $L^2(\Omega)$ growth $|F(u,x)| \le k |u| + h(x)$ with $k > 0$
and $0 \le h \in L^2(\Omega)$, and uniform state-Lipschitz continuity
$|F(u_1,x) - F(u_2,x)| \le l |u_1 - u_2|$ with $l > 0$. -/
def IsCaratheodoryLipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℝ → Ω → ℝ) (k : ℝ) (h : Ω → ℝ) (l : ℝ) : Prop :=
  (∀ u : ℝ, AEStronglyMeasurable (fun x ↦ F u x) μ) ∧
  (∀ x : Ω, Continuous (fun u ↦ F u x)) ∧
  0 < k ∧
  (∀ x : Ω, 0 ≤ h x) ∧
  MemLp h 2 μ ∧
  (∀ (u : ℝ) (x : Ω), |F u x| ≤ k * |u| + h x) ∧
  0 < l ∧
  (∀ (u₁ u₂ : ℝ) (x : Ω), |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|)

theorem isCaratheodoryLipschitz_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℝ → Ω → ℝ) (k : ℝ) (h : Ω → ℝ) (l : ℝ) :
    IsCaratheodoryLipschitz μ F k h l =
      ((∀ u : ℝ, AEStronglyMeasurable (fun x ↦ F u x) μ) ∧
      (∀ x : Ω, Continuous (fun u ↦ F u x)) ∧
      0 < k ∧
      (∀ x : Ω, 0 ≤ h x) ∧
      MemLp h 2 μ ∧
      (∀ (u : ℝ) (x : Ω), |F u x| ≤ k * |u| + h x) ∧
      0 < l ∧
      (∀ (u₁ u₂ : ℝ) (x : Ω), |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|)) := by rfl

@[simp]
theorem isCaratheodoryLipschitz_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ} :
    IsCaratheodoryLipschitz μ F k h l ↔
      (∀ u : ℝ, AEStronglyMeasurable (fun x ↦ F u x) μ) ∧
      (∀ x : Ω, Continuous (fun u ↦ F u x)) ∧
      0 < k ∧
      (∀ x : Ω, 0 ≤ h x) ∧
      MemLp h 2 μ ∧
      (∀ (u : ℝ) (x : Ω), |F u x| ≤ k * |u| + h x) ∧
      0 < l ∧
      (∀ (u₁ u₂ : ℝ) (x : Ω), |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|) := Iff.rfl

/-- Under `IsCaratheodoryLipschitz`, composing $F$ with any almost everywhere strongly measurable
$v : \Omega \to \mathbb{R}$ produces an almost everywhere strongly measurable function. -/
theorem aestronglyMeasurable_nemytskii {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) {v : Ω → ℝ} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ F (v x) x) μ := by
  rcases hF with ⟨hmeas, hcont, -⟩
  exact hv.apply_of_forall_of_continuousAt (g := fun x u ↦ F u x) hmeas
    (Eventually.of_forall fun x ↦ (hcont x).continuousAt)

/-- Under `IsCaratheodoryLipschitz`, the Nemytskii composition $x \mapsto F(v(x), x)$ maps
$L^2(\Omega)$ into $L^2(\Omega)$. -/
theorem memLp_nemytskii_of_caratheodoryLipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) {v : Ω → ℝ} (hv : MemLp v 2 μ) :
    MemLp (fun x ↦ F (v x) x) 2 μ := by
  have hmeas := aestronglyMeasurable_nemytskii hF hv.aestronglyMeasurable
  rcases hF with ⟨-, -, -, -, hh, hgrowth, -⟩
  have hdom : MemLp (fun x ↦ k * |v x| + h x) 2 μ :=
    (hv.norm.const_mul k).add hh
  refine MemLp.mono' hdom hmeas (Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using hgrowth (v x) x

/-- Under `IsCaratheodoryLipschitz`, the zero-state profile $x \mapsto F(0, x)$ lies in
$L^2(\Omega)$. -/
theorem memLp_zero_of_caratheodoryLipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) :
    MemLp (fun x ↦ F 0 x) 2 μ :=
  memLp_nemytskii_of_caratheodoryLipschitz hF (MemLp.zero : MemLp (0 : Ω → ℝ) 2 μ)

/-- Bundled Nemytskii superposition operator $v \mapsto (x \mapsto F(v(x), x))$ on $L^2(\Omega)$. -/
def nemytskiiLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_nemytskii_of_caratheodoryLipschitz hF (Lp.memLp v)).toLp (fun x ↦ F (v x) x)

theorem nemytskiiLp_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) (v : Lp ℝ 2 μ) :
    nemytskiiLp hF v =
      (memLp_nemytskii_of_caratheodoryLipschitz hF (Lp.memLp v)).toLp (fun x ↦ F (v x) x) :=
  by rfl

theorem coeFn_nemytskiiLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) (v : Lp ℝ 2 μ) :
    (nemytskiiLp hF v : Ω → ℝ) =ᵐ[μ] fun x ↦ F (v x) x :=
  MemLp.coeFn_toLp (memLp_nemytskii_of_caratheodoryLipschitz hF (Lp.memLp v))

/-- $L^2(\Omega)$ Lipschitz bound $\|F(v_1(\cdot), \cdot) - F(v_2(\cdot), \cdot)\|_{L^2(\Omega)}
\le l \|v_1 - v_2\|_{L^2(\Omega)}$. -/
theorem norm_nemytskiiLp_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} {k : ℝ} {h : Ω → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz μ F k h l) (v₁ v₂ : Lp ℝ 2 μ) :
    ‖nemytskiiLp hF v₁ - nemytskiiLp hF v₂‖ ≤ l * ‖v₁ - v₂‖ := by
  have hl_pos : 0 < l := hF.2.2.2.2.2.2.1
  have hlip := hF.2.2.2.2.2.2.2
  rw [Lp.norm_def, Lp.norm_def]
  have hae : ∀ᵐ x ∂μ, ‖(nemytskiiLp hF v₁ - nemytskiiLp hF v₂ : Lp ℝ 2 μ) x‖ ≤
      ‖(l • (v₁ - v₂) : Lp ℝ 2 μ) x‖ := by
    filter_upwards [Lp.coeFn_sub (nemytskiiLp hF v₁) (nemytskiiLp hF v₂),
      coeFn_nemytskiiLp hF v₁, coeFn_nemytskiiLp hF v₂,
      Lp.coeFn_smul l (v₁ - v₂), Lp.coeFn_sub v₁ v₂] with x hxsub hx1 hx2 hxsmul hxvsub
    rw [hxsub, Pi.sub_apply, hx1, hx2, hxsmul, Pi.smul_apply, hxvsub, Pi.sub_apply,
      smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hl_pos]
    exact hlip (v₁ x) (v₂ x) x
  have he : eLpNorm (nemytskiiLp hF v₁ - nemytskiiLp hF v₂ : Lp ℝ 2 μ) 2 μ ≤
      eLpNorm (l • (v₁ - v₂) : Lp ℝ 2 μ) 2 μ :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae
  have hfin : eLpNorm (l • (v₁ - v₂) : Lp ℝ 2 μ) 2 μ ≠ ⊤ := Lp.eLpNorm_ne_top _
  calc (eLpNorm (nemytskiiLp hF v₁ - nemytskiiLp hF v₂ : Lp ℝ 2 μ) 2 μ).toReal
      ≤ (eLpNorm (l • (v₁ - v₂) : Lp ℝ 2 μ) 2 μ).toReal :=
        ENNReal.toReal_mono hfin he
    _ = ‖(l • (v₁ - v₂) : Lp ℝ 2 μ)‖ := (Lp.norm_def _).symm
    _ = l * ‖v₁ - v₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl_pos, Lp.norm_def]

/-! ### Section 2: Scalar Weak Derivatives on 1D Fourth-Order Sobolev Spaces -/

private def iteratedGradientRealEquiv : (j : ℕ) → IteratedGradient ℝ j ≃ₗᵢ[ℝ] ℝ
  | 0 => LinearIsometryEquiv.refl ℝ ℝ
  | j + 1 =>
    { toFun := fun L ↦ iteratedGradientRealEquiv j (L 1)
      map_add' := fun L₁ L₂ ↦ by simp
      map_smul' := fun c L ↦ by simp
      invFun := fun r ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        ((iteratedGradientRealEquiv j).symm r)
      left_inv := fun L ↦ by
        dsimp only
        apply ContinuousLinearMap.ext_ring
        rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
          LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun r ↦ by
        dsimp only
        rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
          LinearIsometryEquiv.apply_symm_apply]
      norm_map' := fun L ↦ by
        change ‖iteratedGradientRealEquiv j (L 1)‖ = ‖L‖
        rw [(iteratedGradientRealEquiv j).norm_map]
        refine le_antisymm (by simpa only [norm_one, mul_one] using L.le_opNorm 1)
          (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
        have hx : L x = x • L 1 := by
          simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
        rw [hx, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs, mul_comm] }

private theorem iteratedGradientRealEquiv_symm_succ_one (j : ℕ) (r : ℝ) :
    (iteratedGradientRealEquiv (j + 1)).symm r 1 = (iteratedGradientRealEquiv j).symm r := by
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight ((iteratedGradientRealEquiv j).symm r)) 1 = _
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]

private def scalarIteratedGradientL (Ω : Opens ℝ) (j : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 (j + 1) →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)) :=
  ((iteratedGradientRealEquiv j).toLinearIsometry.toContinuousLinearMap.compLpL 2
    ((volume : Measure ℝ).restrict (Ω : Set ℝ))).comp (Wkp.iteratedGradientL j)

private theorem norm_scalarIteratedGradientL (Ω : Opens ℝ) (j : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (j + 1)) :
    ‖scalarIteratedGradientL Ω j u‖ = ‖Wkp.iteratedGradient j u‖ := by
  rw [scalarIteratedGradientL, comp_apply, Wkp.iteratedGradientL_apply, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [
    ((iteratedGradientRealEquiv j).toLinearIsometry.toContinuousLinearMap).coeFn_compLpL
      (Wkp.iteratedGradient j u)] with x hx
  rw [hx]
  exact (iteratedGradientRealEquiv j).norm_map _

/-- Scalar weak derivative projection of order $j \in \{0, 1, 2, 3, 4\}$ from $W^{4,2}(\Omega)$
into $L^2(\Omega)$ for an open subset $\Omega \subseteq \mathbb{R}$. -/
def wkpDerivL (Ω : Opens ℝ) : Fin 5 →
    Wkp (volume : Measure ℝ) Ω 2 4 →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ))
  | ⟨0, _⟩ => Wkp.valueL 4
  | ⟨1, _⟩ => (scalarIteratedGradientL Ω 0).comp
      ((Wkp.lowerOrderL 1).comp ((Wkp.lowerOrderL 2).comp (Wkp.lowerOrderL 3)))
  | ⟨2, _⟩ => (scalarIteratedGradientL Ω 1).comp
      ((Wkp.lowerOrderL 2).comp (Wkp.lowerOrderL 3))
  | ⟨3, _⟩ => (scalarIteratedGradientL Ω 2).comp (Wkp.lowerOrderL 3)
  | ⟨4, _⟩ => scalarIteratedGradientL Ω 3

theorem wkpDerivL_zero_apply (Ω : Opens ℝ) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    wkpDerivL Ω 0 u = Wkp.value 4 u := by
  change Wkp.valueL 4 u = Wkp.value 4 u
  exact Wkp.valueL_apply 4 u

private theorem wkpDerivL_one_apply (Ω : Opens ℝ) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    wkpDerivL Ω 1 u =
      scalarIteratedGradientL Ω 0 (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))) := by
  change (scalarIteratedGradientL Ω 0)
    ((Wkp.lowerOrderL 1) ((Wkp.lowerOrderL 2) ((Wkp.lowerOrderL 3) u))) = _
  rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

private theorem wkpDerivL_two_apply (Ω : Opens ℝ) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    wkpDerivL Ω 2 u =
      scalarIteratedGradientL Ω 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)) := by
  change (scalarIteratedGradientL Ω 1) ((Wkp.lowerOrderL 2) ((Wkp.lowerOrderL 3) u)) = _
  rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

private theorem wkpDerivL_three_apply (Ω : Opens ℝ) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    wkpDerivL Ω 3 u = scalarIteratedGradientL Ω 2 (Wkp.lowerOrder 3 u) := by
  change (scalarIteratedGradientL Ω 2) ((Wkp.lowerOrderL 3) u) = _
  rw [Wkp.lowerOrderL_apply]

private theorem wkpDerivL_four_apply (Ω : Opens ℝ) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    wkpDerivL Ω 4 u = scalarIteratedGradientL Ω 3 u := rfl

/-- Exact Pythagorean identity
$\|u\|_{W^{4,2}(\Omega)}^2 = \sum_{j=0}^4 \|u^{(j)}\|_{L^2(\Omega)}^2$. -/
theorem norm_sq_wkp_four_eq (Ω : Opens ℝ) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    ‖u‖ ^ 2 = ∑ j : Fin 5, ‖wkpDerivL Ω j u‖ ^ 2 := by
  have h4 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 3 u
  have h3 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 2 (Wkp.lowerOrder 3 u)
  have h2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1
    (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))
  have h1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
    (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)))
  have hv : Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))) =
      Wkp.value 4 u := by
    rw [Wkp.lowerOrder_zero, ← Wkp.value_one, ← Wkp.value_succ 1, ← Wkp.value_succ 2,
      ← Wkp.value_succ 3]
  rw [Fin.sum_univ_five, wkpDerivL_zero_apply, wkpDerivL_one_apply, wkpDerivL_two_apply,
    wkpDerivL_three_apply, wkpDerivL_four_apply, norm_scalarIteratedGradientL,
    norm_scalarIteratedGradientL, norm_scalarIteratedGradientL, norm_scalarIteratedGradientL]
  rw [h4, h3, h2, h1, hv]

theorem norm_wkpDerivL_le (Ω : Opens ℝ) (j : Fin 5) (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    ‖wkpDerivL Ω j u‖ ≤ ‖u‖ := by
  have hsq : ‖wkpDerivL Ω j u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_wkp_four_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖wkpDerivL Ω i u‖) (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Consecutive scalar weak derivatives `wkpDerivL Ω j` and `wkpDerivL Ω (j + 1)` satisfy
`HasWeakLineDerivOn` in direction $1$ on $\Omega$. -/
theorem hasWeakLineDerivOn_wkpDerivL (Ω : Opens ℝ) (j : Fin 4)
    (u : Wkp (volume : Measure ℝ) Ω 2 4) :
    HasWeakLineDerivOn (volume : Measure ℝ) Ω
      (wkpDerivL Ω j.castSucc u) (wkpDerivL Ω j.succ u) 1 := by
  have hstep : ∀ (m : ℕ) (w : Wkp (volume : Measure ℝ) Ω 2 (m + 2)),
      HasWeakLineDerivOn (volume : Measure ℝ) Ω
        (scalarIteratedGradientL Ω m (Wkp.lowerOrder (m + 1) w))
        (scalarIteratedGradientL Ω (m + 1) w) 1 := by
    intro m w
    have hw := (Wkp.hasWeakFDerivOn_iteratedGradient m w).hasWeakLineDerivOn 1
    let L : IteratedGradient ℝ m →L[ℝ] ℝ :=
      (iteratedGradientRealEquiv m).toLinearIsometry.toContinuousLinearMap
    let Lsucc : IteratedGradient ℝ (m + 1) →L[ℝ] ℝ :=
      (iteratedGradientRealEquiv (m + 1)).toLinearIsometry.toContinuousLinearMap
    have hL := hw.clm_comp L
    rw [scalarIteratedGradientL, comp_apply, Wkp.iteratedGradientL_apply,
      scalarIteratedGradientL, comp_apply, Wkp.iteratedGradientL_apply]
    refine (hL.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [L.coeFn_compLpL (Wkp.iteratedGradient m (Wkp.lowerOrder (m + 1) w))]
        with x hx
      exact hx.symm
    · filter_upwards [Lsucc.coeFn_compLpL (Wkp.iteratedGradient (m + 1) w)] with x hx
      exact hx.symm
  match j with
  | ⟨0, _⟩ =>
    have h0 : (⟨0, by decide⟩ : Fin 4).castSucc = (0 : Fin 5) := rfl
    have h1 : (⟨0, by decide⟩ : Fin 4).succ = (1 : Fin 5) := rfl
    rw [h0, h1, wkpDerivL_zero_apply, wkpDerivL_one_apply]
    set w1 := Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))
    have hval : Wkp.value 4 u = Wkp.value 1 w1 := by
      rw [Wkp.value_succ 3, Wkp.value_succ 2, Wkp.value_succ 1]
    rw [hval, scalarIteratedGradientL, comp_apply, Wkp.iteratedGradientL_apply]
    have hw := (Wkp.hasWeakFDerivOn_value w1).hasWeakLineDerivOn 1
    refine hw.congr_ae_deriv ?_
    filter_upwards [
      ((iteratedGradientRealEquiv 0).toLinearIsometry.toContinuousLinearMap).coeFn_compLpL
        (Wkp.iteratedGradient 0 w1)] with x hx
    rw [hx]
    simp [iteratedGradientRealEquiv]
  | ⟨1, _⟩ =>
    have h1 : (⟨1, by decide⟩ : Fin 4).castSucc = (1 : Fin 5) := rfl
    have h2 : (⟨1, by decide⟩ : Fin 4).succ = (2 : Fin 5) := rfl
    rw [h1, h2, wkpDerivL_one_apply, wkpDerivL_two_apply]
    exact hstep 0 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))
  | ⟨2, _⟩ =>
    have h2 : (⟨2, by decide⟩ : Fin 4).castSucc = (2 : Fin 5) := rfl
    have h3 : (⟨2, by decide⟩ : Fin 4).succ = (3 : Fin 5) := rfl
    rw [h2, h3, wkpDerivL_two_apply, wkpDerivL_three_apply]
    exact hstep 1 (Wkp.lowerOrder 3 u)
  | ⟨3, _⟩ =>
    have h3 : (⟨3, by decide⟩ : Fin 4).castSucc = (3 : Fin 5) := rfl
    have h4 : (⟨3, by decide⟩ : Fin 4).succ = (4 : Fin 5) := rfl
    rw [h3, h4, wkpDerivL_three_apply, wkpDerivL_four_apply]
    exact hstep 2 u

private theorem hasWeakFDerivOn_of_hasWeakLineDerivOn_real {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens ℝ} {u u' : ℝ → F}
    (h : HasWeakLineDerivOn (volume : Measure ℝ) Ω u u' 1) :
    HasWeakFDerivOn (volume : Measure ℝ) Ω u
      (fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u' x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := h.smul_direction v
  rw [smul_eq_mul, mul_one] at hv
  exact hv

private def liftIteratedGradientL (Ω : Opens ℝ) (m : ℕ)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ))) :
    Lp (IteratedGradient ℝ m) 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)) :=
  ((iteratedGradientRealEquiv m).symm.toLinearIsometry.toContinuousLinearMap).compLpL 2 _ f

private def wkpOneOfChain (Ω : Opens ℝ)
    (d : Fin 5 → Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) Ω (d j.castSucc) (d j.succ) 1) :
    Wkp (volume : Measure ℝ) Ω 2 1 :=
  W1p.mk (E := ℝ) (mu := (volume : Measure ℝ)) (Omega := Ω) (p := (2 : ℝ≥0∞)) (d 0) (d 1) <| by
    refine (hasWeakFDerivOn_of_hasWeakLineDerivOn_real (hd 0)).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by ext; simp [ContinuousLinearMap.smulRight_apply]

private def wkpTwoOfChain (Ω : Opens ℝ)
    (d : Fin 5 → Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) Ω (d j.castSucc) (d j.succ) 1) :
    Wkp (volume : Measure ℝ) Ω 2 2 :=
  Wkp.mk 0 (wkpOneOfChain Ω d hd) (liftIteratedGradientL Ω 1 (d 2)) <| by
    have hgrad : Wkp.iteratedGradient 0 (wkpOneOfChain Ω d hd) = d 1 := by
      rw [Wkp.iteratedGradient_zero, wkpOneOfChain]
      exact W1p.gradient_mk (E := ℝ) (mu := (volume : Measure ℝ)) (Omega := Ω) (p := (2 : ℝ≥0∞))
        (d 0) (d 1) _
    rw [hgrad]
    refine (hasWeakFDerivOn_of_hasWeakLineDerivOn_real (hd 1)).congr_ae_deriv ?_
    filter_upwards [
      ((iteratedGradientRealEquiv 1).symm.toLinearIsometry.toContinuousLinearMap).coeFn_compLpL
        (d 2)] with x hx
    rw [liftIteratedGradientL, hx]
    ext
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    exact (iteratedGradientRealEquiv_symm_succ_one 0 (d 2 x)).symm

private def wkpThreeOfChain (Ω : Opens ℝ)
    (d : Fin 5 → Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) Ω (d j.castSucc) (d j.succ) 1) :
    Wkp (volume : Measure ℝ) Ω 2 3 :=
  let lift1 := (iteratedGradientRealEquiv 1).symm.toLinearIsometry.toContinuousLinearMap
  Wkp.mk 1 (wkpTwoOfChain Ω d hd) (liftIteratedGradientL Ω 2 (d 3)) <| by
    have hgrad : Wkp.iteratedGradient 1 (wkpTwoOfChain Ω d hd) = liftIteratedGradientL Ω 1 (d 2) :=
      Wkp.iteratedGradient_mk 0 (wkpOneOfChain Ω d hd) _ _
    rw [hgrad]
    have hw := hasWeakFDerivOn_of_hasWeakLineDerivOn_real ((hd 2).clm_comp lift1)
    refine (hw.congr_ae (lift1.coeFn_compLpL (d 2)).symm).congr_ae_deriv ?_
    filter_upwards [
      ((iteratedGradientRealEquiv 2).symm.toLinearIsometry.toContinuousLinearMap).coeFn_compLpL
        (d 3)] with x hx
    rw [liftIteratedGradientL, hx]
    apply ContinuousLinearMap.ext_ring
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    exact (iteratedGradientRealEquiv_symm_succ_one 1 (d 3 x)).symm

/-- Construct an element of $W^{4,2}(\Omega)$ from a five-term weak-derivative chain
$(d_0, d_1, d_2, d_3, d_4)$ in $L^2(\Omega)$ satisfying `HasWeakLineDerivOn` at each step. -/
def wkpFourOfChain (Ω : Opens ℝ)
    (d : Fin 5 → Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) Ω (d j.castSucc) (d j.succ) 1) :
    Wkp (volume : Measure ℝ) Ω 2 4 :=
  let lift2 := (iteratedGradientRealEquiv 2).symm.toLinearIsometry.toContinuousLinearMap
  Wkp.mk 2 (wkpThreeOfChain Ω d hd) (liftIteratedGradientL Ω 3 (d 4)) <| by
    have hgrad :
        Wkp.iteratedGradient 2 (wkpThreeOfChain Ω d hd) = liftIteratedGradientL Ω 2 (d 3) :=
      Wkp.iteratedGradient_mk 1 (wkpTwoOfChain Ω d hd) _ _
    rw [hgrad]
    have hw := hasWeakFDerivOn_of_hasWeakLineDerivOn_real ((hd 3).clm_comp lift2)
    refine (hw.congr_ae (lift2.coeFn_compLpL (d 3)).symm).congr_ae_deriv ?_
    filter_upwards [
      ((iteratedGradientRealEquiv 3).symm.toLinearIsometry.toContinuousLinearMap).coeFn_compLpL
        (d 4)] with x hx
    rw [liftIteratedGradientL, hx]
    apply ContinuousLinearMap.ext_ring
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    exact (iteratedGradientRealEquiv_symm_succ_one 2 (d 4 x)).symm

theorem wkpDerivL_wkpFourOfChain (Ω : Opens ℝ)
    (d : Fin 5 → Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) Ω (d j.castSucc) (d j.succ) 1)
    (j : Fin 5) :
    wkpDerivL Ω j (wkpFourOfChain Ω d hd) = d j := by
  have hcancel : ∀ (m : ℕ) (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ))),
      ((iteratedGradientRealEquiv m).toLinearIsometry.toContinuousLinearMap.compLpL 2 _)
        (liftIteratedGradientL Ω m f) = f := by
    intro m f
    apply Lp.ext
    filter_upwards [
      ((iteratedGradientRealEquiv m).toLinearIsometry.toContinuousLinearMap).coeFn_compLpL
        (liftIteratedGradientL Ω m f),
      ((iteratedGradientRealEquiv m).symm.toLinearIsometry.toContinuousLinearMap).coeFn_compLpL f]
      with x hx1 hx2
    rw [hx1, liftIteratedGradientL, hx2]
    exact (iteratedGradientRealEquiv m).apply_symm_apply (f x)
  match j with
  | ⟨0, _⟩ =>
    change wkpDerivL Ω 0 (wkpFourOfChain Ω d hd) = d 0
    rw [wkpDerivL_zero_apply, wkpFourOfChain, Wkp.value_mk, wkpThreeOfChain, Wkp.value_mk,
      wkpTwoOfChain, Wkp.value_mk, Wkp.value_one, wkpOneOfChain]
    exact W1p.value_mk (E := ℝ) (mu := (volume : Measure ℝ)) (Omega := Ω) (p := (2 : ℝ≥0∞))
      (d 0) (d 1) _
  | ⟨1, _⟩ =>
    change wkpDerivL Ω 1 (wkpFourOfChain Ω d hd) = d 1
    rw [wkpDerivL_one_apply, wkpFourOfChain, Wkp.lowerOrder_mk, wkpThreeOfChain,
      Wkp.lowerOrder_mk, wkpTwoOfChain, Wkp.lowerOrder_mk, scalarIteratedGradientL, comp_apply,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_zero, wkpOneOfChain,
      W1p.gradient_mk (E := ℝ) (mu := (volume : Measure ℝ)) (Omega := Ω) (p := (2 : ℝ≥0∞))
        (d 0) (d 1) _]
    apply Lp.ext
    filter_upwards [
      ((iteratedGradientRealEquiv 0).toLinearIsometry.toContinuousLinearMap).coeFn_compLpL (d 1)]
      with x hx
    rw [hx]; rfl
  | ⟨2, _⟩ =>
    change wkpDerivL Ω 2 (wkpFourOfChain Ω d hd) = d 2
    rw [wkpDerivL_two_apply, wkpFourOfChain, Wkp.lowerOrder_mk, wkpThreeOfChain,
      Wkp.lowerOrder_mk, wkpTwoOfChain, scalarIteratedGradientL, comp_apply,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_mk]
    exact hcancel 1 (d 2)
  | ⟨3, _⟩ =>
    change wkpDerivL Ω 3 (wkpFourOfChain Ω d hd) = d 3
    rw [wkpDerivL_three_apply, wkpFourOfChain, Wkp.lowerOrder_mk, wkpThreeOfChain,
      scalarIteratedGradientL, comp_apply, Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_mk]
    exact hcancel 2 (d 3)
  | ⟨4, _⟩ =>
    change wkpDerivL Ω 4 (wkpFourOfChain Ω d hd) = d 4
    rw [wkpDerivL_four_apply, wkpFourOfChain, scalarIteratedGradientL, comp_apply,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_mk]
    exact hcancel 3 (d 4)

attribute [irreducible] wkpDerivL wkpFourOfChain

/-! ### Section 3: Whole Real Line ($\Omega = \mathbb{R}$) Definitions -/

private lemma restrict_top_real_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private def castTopL2 :
    Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq).toLinearIsometry.toContinuousLinearMap

/-- Scalar weak derivative projection of order $j \in \{0, \dots, 4\}$ from $H^4(\mathbb{R})$ to
$L^2(\mathbb{R})$. -/
def h4RealDerivL (j : Fin 5) :
    Wkp (volume : Measure ℝ) ⊤ 2 4 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2.comp (wkpDerivL ⊤ j)

theorem norm_h4RealDerivL (j : Fin 5) (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖h4RealDerivL j u‖ = ‖wkpDerivL ⊤ j u‖ :=
  (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq).norm_map _

theorem norm_sq_h4Real_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖u‖ ^ 2 = ∑ j : Fin 5, ‖h4RealDerivL j u‖ ^ 2 := by
  rw [norm_sq_wkp_four_eq ⊤ u]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_h4RealDerivL]

theorem hasWeakLineDerivOn_h4RealDerivL (j : Fin 4) (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤
      (h4RealDerivL j.castSucc u) (h4RealDerivL j.succ u) 1 := by
  refine ((hasWeakLineDerivOn_wkpDerivL ⊤ j u).congr_ae ?_).congr_ae_deriv ?_
  · exact Eventually.of_forall fun x ↦
      (coeFn_castLpₗᵢ restrict_top_real_eq (wkpDerivL ⊤ j.castSucc u) x).symm
  · exact Eventually.of_forall fun x ↦
      (coeFn_castLpₗᵢ restrict_top_real_eq (wkpDerivL ⊤ j.succ u) x).symm

/-- Value injectivity: an element of $H^4(\mathbb{R})$ is uniquely determined by its
$L^2(\mathbb{R})$ value `h4RealDerivL 0 u`. -/
theorem h4RealDerivL_zero_injective : Function.Injective (h4RealDerivL 0) := by
  intro u v h
  apply Wkp.ext 4
  have hcast : castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq (wkpDerivL ⊤ 0 u) =
      castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq (wkpDerivL ⊤ 0 v) := h
  have hw := (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq).injective hcast
  rw [wkpDerivL_zero_apply ⊤ u, wkpDerivL_zero_apply ⊤ v] at hw
  exact hw

/-- Construct an element of $H^4(\mathbb{R})$ from five $L^2(\mathbb{R})$ functions
$(d_0, d_1, d_2, d_3, d_4)$ satisfying `HasWeakLineDerivOn` at each consecutive step. -/
def h4RealOfChain (d : Fin 5 → Lp ℝ 2 (volume : Measure ℝ))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (d j.castSucc) (d j.succ) 1) :
    Wkp (volume : Measure ℝ) ⊤ 2 4 :=
  let e := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq.symm
  wkpFourOfChain ⊤ (fun j ↦ e (d j)) fun j ↦ by
    refine ((hd j).congr_ae ?_).congr_ae_deriv ?_
    · exact Eventually.of_forall fun x ↦
        (coeFn_castLpₗᵢ restrict_top_real_eq.symm (d j.castSucc) x).symm
    · exact Eventually.of_forall fun x ↦
        (coeFn_castLpₗᵢ restrict_top_real_eq.symm (d j.succ) x).symm

theorem h4RealDerivL_h4RealOfChain (d : Fin 5 → Lp ℝ 2 (volume : Measure ℝ))
    (hd : ∀ j : Fin 4, HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (d j.castSucc) (d j.succ) 1)
    (j : Fin 5) :
    h4RealDerivL j (h4RealOfChain d hd) = d j := by
  change castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq
    (wkpDerivL ⊤ j (h4RealOfChain d hd)) = d j
  rw [h4RealOfChain, wkpDerivL_wkpFourOfChain,
    ← castLpₗᵢ_symm (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq]
  exact (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_real_eq).apply_symm_apply (d j)

attribute [irreducible] h4RealDerivL h4RealOfChain

/-- Graph norm $\|u\|_{H^4(\mathbb{R})} := \sqrt{\|u\|_{L^2(\mathbb{R})}^2 +
\|u^{(4)}\|_{L^2(\mathbb{R})}^2}$ on $H^4(\mathbb{R})$. -/
def h4RealGraphNorm (u : Wkp (volume : Measure ℝ) ⊤ 2 4) : ℝ :=
  Real.sqrt (‖h4RealDerivL 0 u‖ ^ 2 + ‖h4RealDerivL 4 u‖ ^ 2)

theorem h4RealGraphNorm_def (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm u = Real.sqrt (‖h4RealDerivL 0 u‖ ^ 2 + ‖h4RealDerivL 4 u‖ ^ 2) := by rfl

@[simp]
theorem h4RealGraphNorm_sq (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm u ^ 2 = ‖h4RealDerivL 0 u‖ ^ 2 + ‖h4RealDerivL 4 u‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem h4RealGraphNorm_nonneg (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    0 ≤ h4RealGraphNorm u :=
  Real.sqrt_nonneg _

@[simp]
theorem h4RealGraphNorm_zero : h4RealGraphNorm 0 = 0 := by
  simp [h4RealGraphNorm_def]

theorem h4RealGraphNorm_neg (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm (-u) = h4RealGraphNorm u := by
  simp [h4RealGraphNorm_def]

theorem norm_h4RealDerivL_zero_le_graphNorm (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖h4RealDerivL 0 u‖ ≤ h4RealGraphNorm u := by
  rw [h4RealGraphNorm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖h4RealDerivL 4 u‖])

theorem h4RealGraphNorm_le_norm (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm u ≤ ‖u‖ := by
  rw [h4RealGraphNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg u, ?_⟩
  rw [norm_sq_h4Real_eq, Fin.sum_univ_five]
  linarith [sq_nonneg ‖h4RealDerivL 1 u‖, sq_nonneg ‖h4RealDerivL 2 u‖,
    sq_nonneg ‖h4RealDerivL 3 u‖]

theorem h4RealGraphNorm_add_le (u v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm (u + v) ≤ h4RealGraphNorm u + h4RealGraphNorm v := by
  have h0 : ‖h4RealDerivL 0 (u + v)‖ ≤ ‖h4RealDerivL 0 u‖ + ‖h4RealDerivL 0 v‖ := by
    rw [map_add]; exact norm_add_le _ _
  have h4 : ‖h4RealDerivL 4 (u + v)‖ ≤ ‖h4RealDerivL 4 u‖ + ‖h4RealDerivL 4 v‖ := by
    rw [map_add]; exact norm_add_le _ _
  have hcs : ‖h4RealDerivL 0 u‖ * ‖h4RealDerivL 0 v‖ + ‖h4RealDerivL 4 u‖ * ‖h4RealDerivL 4 v‖ ≤
      h4RealGraphNorm u * h4RealGraphNorm v := by
    refine (sq_le_sq₀ (by positivity)
      (mul_nonneg (h4RealGraphNorm_nonneg u) (h4RealGraphNorm_nonneg v))).mp ?_
    rw [mul_pow, h4RealGraphNorm_sq, h4RealGraphNorm_sq]
    nlinarith [sq_nonneg (‖h4RealDerivL 0 u‖ * ‖h4RealDerivL 4 v‖ -
      ‖h4RealDerivL 4 u‖ * ‖h4RealDerivL 0 v‖)]
  have hsum_nonneg : 0 ≤ h4RealGraphNorm u + h4RealGraphNorm v :=
    add_nonneg (h4RealGraphNorm_nonneg u) (h4RealGraphNorm_nonneg v)
  refine (sq_le_sq₀ (h4RealGraphNorm_nonneg _) hsum_nonneg).mp ?_
  have h0sq : ‖h4RealDerivL 0 (u + v)‖ ^ 2 ≤ (‖h4RealDerivL 0 u‖ + ‖h4RealDerivL 0 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h0 2
  have h4sq : ‖h4RealDerivL 4 (u + v)‖ ^ 2 ≤ (‖h4RealDerivL 4 u‖ + ‖h4RealDerivL 4 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h4 2
  calc h4RealGraphNorm (u + v) ^ 2
      = ‖h4RealDerivL 0 (u + v)‖ ^ 2 + ‖h4RealDerivL 4 (u + v)‖ ^ 2 := h4RealGraphNorm_sq _
    _ ≤ (‖h4RealDerivL 0 u‖ + ‖h4RealDerivL 0 v‖) ^ 2 +
        (‖h4RealDerivL 4 u‖ + ‖h4RealDerivL 4 v‖) ^ 2 := add_le_add h0sq h4sq
    _ = h4RealGraphNorm u ^ 2 + h4RealGraphNorm v ^ 2 +
        2 * (‖h4RealDerivL 0 u‖ * ‖h4RealDerivL 0 v‖ +
          ‖h4RealDerivL 4 u‖ * ‖h4RealDerivL 4 v‖) := by
        rw [h4RealGraphNorm_sq, h4RealGraphNorm_sq]; ring
    _ ≤ (h4RealGraphNorm u + h4RealGraphNorm v) ^ 2 := by nlinarith

/-- Non-selfadjoint fourth-order differential operator with transport
$L_{a,b} u := \frac{d^4 u}{dx^4} - b \frac{du}{dx} - a u : H^4(\mathbb{R}) \to L^2(\mathbb{R})$. -/
def realLineBiLaplacianTransportOp (a b : ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 4 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h4RealDerivL 4 - b • h4RealDerivL 1 - a • h4RealDerivL 0

theorem realLineBiLaplacianTransportOp_def (a b : ℝ) :
    realLineBiLaplacianTransportOp a b =
      h4RealDerivL 4 - b • h4RealDerivL 1 - a • h4RealDerivL 0 := by rfl

theorem realLineBiLaplacianTransportOp_apply (a b : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    realLineBiLaplacianTransportOp a b u =
      h4RealDerivL 4 u - b • h4RealDerivL 1 u - a • h4RealDerivL 0 u := by rfl

/-- Essential-spectrum symbol $\lambda_{a,b}(p) = p^4 - a - i b p$ of $L_{a,b}$ on $\mathbb{R}$. -/
def realLineSymbol (a b p : ℝ) : ℂ :=
  (p : ℂ) ^ 4 - (a : ℂ) - Complex.I * (b : ℂ) * (p : ℂ)

theorem realLineSymbol_def (a b p : ℝ) :
    realLineSymbol a b p = (p : ℂ) ^ 4 - (a : ℂ) - Complex.I * (b : ℂ) * (p : ℂ) := by rfl

@[simp]
theorem realLineSymbol_apply (a b p : ℝ) :
    realLineSymbol a b p = (p : ℂ) ^ 4 - (a : ℂ) - Complex.I * (b : ℂ) * (p : ℂ) := by rfl

/-- Standard unitary Fourier transform $\widehat{G}(p) := \frac{1}{\sqrt{2\pi}}
\int_{-\infty}^\infty G(x) e^{-ipx}\,dx$ of a real-valued function
$G : \mathbb{R} \to \mathbb{R}$. -/
def realFourierTransform (G : ℝ → ℝ) (p : ℝ) : ℂ :=
  MeasureTheory.bochnerFourier (fun x : ℝ ↦ (G x : ℂ)) p

theorem realFourierTransform_def (G : ℝ → ℝ) :
    realFourierTransform G = fun p : ℝ ↦ MeasureTheory.bochnerFourier (fun x : ℝ ↦ (G x : ℂ)) p :=
  by rfl

theorem realFourierTransform_apply (G : ℝ → ℝ) (p : ℝ) :
    realFourierTransform G p =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
        ∫ x : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ) := by
  rw [realFourierTransform, MeasureTheory.bochnerFourier_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg Real.two_pi_pos.le,
      Real.sqrt_eq_rpow]
  rw [hfin, hpow]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm, mul_left_comm]

/-- Plancherel $L^2(\mathbb{R})$ Fourier transform of a real-valued function $f \in L^2(\mathbb{R})$
with the $(2\pi)^{-1/2}$ normalization. -/
def realPlancherelTransform (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.bochnerPlancherelEquivReal ℂ (Complex.ofRealCLM.compLp f)

theorem realPlancherelTransform_def (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realPlancherelTransform f =
      Lp.bochnerPlancherelEquivReal ℂ (Complex.ofRealCLM.compLp f) := by rfl

@[simp]
theorem norm_realPlancherelTransform (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖realPlancherelTransform f‖ = ‖f‖ := by
  rw [realPlancherelTransform_def, LinearIsometryEquiv.norm_map, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
  rw [hx]; simp

/-- Auxiliary multiplier quantity $N_{a,b} \in [0, \infty]$ on the whole real line:
$\max\bigl(\|\widehat{G}(p)/(p^4 - a - ibp)\|_{L^\infty(\mathbb{R})},
\|p^4 \widehat{G}(p)/(p^4 - a - ibp)\|_{L^\infty(\mathbb{R})}\bigr)$. -/
def realLineMultiplierNorm (G : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  max (eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
    (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume)

theorem realLineMultiplierNorm_def (G : ℝ → ℝ) (a b : ℝ) :
    realLineMultiplierNorm G a b =
      max (eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
        (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p)
          ⊤ volume) := by rfl

/-- Whole-line orthogonality relation $(G(x), 1)_{L^2(\mathbb{R})} = \int_{\mathbb{R}} G(x)\,dx =
0$. -/
def HasRealLineZeroMean (G : ℝ → ℝ) : Prop :=
  ∫ x : ℝ, G x = 0

theorem hasRealLineZeroMean_def (G : ℝ → ℝ) :
    HasRealLineZeroMean G = (∫ x : ℝ, G x = 0) := by rfl

@[simp]
theorem hasRealLineZeroMean_iff {G : ℝ → ℝ} :
    HasRealLineZeroMean G ↔ ∫ x : ℝ, G x = 0 := Iff.rfl

/-- Nonlocal convolution integral $\int_{-\infty}^\infty G(x - y) F(v(y), y)\,dy$ on
$\mathbb{R}$. -/
def realLineNonlocalConv (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 4) (x : ℝ) : ℝ :=
  ∫ y : ℝ, G (x - y) * F (h4RealDerivL 0 v y) y

theorem realLineNonlocalConv_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 4) (x : ℝ) :
    realLineNonlocalConv G F v x = ∫ y : ℝ, G (x - y) * F (h4RealDerivL 0 v y) y := by rfl

@[simp]
theorem realLineNonlocalConv_apply (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 4) (x : ℝ) :
    realLineNonlocalConv G F v x = ∫ y : ℝ, G (x - y) * F (h4RealDerivL 0 v y) y := by rfl

/-- Solution predicate for the linear auxiliary equation
$\frac{d^4 u}{dx^4} - b \frac{du}{dx} - a u = \int_{-\infty}^\infty G(x - y) F(v(y), y)\,dy$ in
$L^2(\mathbb{R})$. -/
def SolvesRealLineAuxProblem (a b : ℝ) (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (v u : Wkp (volume : Measure ℝ) ⊤ 2 4) : Prop :=
  ∀ᵐ x : ℝ ∂volume, realLineBiLaplacianTransportOp a b u x = realLineNonlocalConv G F v x

theorem solvesRealLineAuxProblem_def (a b : ℝ) (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (v u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    SolvesRealLineAuxProblem a b G F v u =
      (∀ᵐ x : ℝ ∂volume, realLineBiLaplacianTransportOp a b u x = realLineNonlocalConv G F v x) :=
  by rfl

@[simp]
theorem solvesRealLineAuxProblem_iff {a b : ℝ} {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {v u : Wkp (volume : Measure ℝ) ⊤ 2 4} :
    SolvesRealLineAuxProblem a b G F v u ↔
      ∀ᵐ x : ℝ ∂volume, realLineBiLaplacianTransportOp a b u x = realLineNonlocalConv G F v x :=
  Iff.rfl

/-- Solution predicate for the nonlinear integro-differential equation
$-\frac{d^4 u}{dx^4} + b \frac{du}{dx} + a u + \int_{-\infty}^\infty G(x - y) F(u(y), y)\,dy = 0$
in $L^2(\mathbb{R})$. -/
def SolvesRealLineEquation (a b : ℝ) (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 4) : Prop :=
  ∀ᵐ x : ℝ ∂volume,
    -(h4RealDerivL 4 u x) + b * h4RealDerivL 1 u x + a * h4RealDerivL 0 u x +
      realLineNonlocalConv G F u x = 0

theorem solvesRealLineEquation_def (a b : ℝ) (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    SolvesRealLineEquation a b G F u =
      (∀ᵐ x : ℝ ∂volume,
        -(h4RealDerivL 4 u x) + b * h4RealDerivL 1 u x + a * h4RealDerivL 0 u x +
          realLineNonlocalConv G F u x = 0) := by rfl

/-- Equivalence between the stationary nonlinear equation and being a fixed-point solution of the
auxiliary linear problem. -/
theorem solvesRealLineEquation_iff_aux {a b : ℝ} {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {u : Wkp (volume : Measure ℝ) ⊤ 2 4} :
    SolvesRealLineEquation a b G F u ↔ SolvesRealLineAuxProblem a b G F u u := by
  rw [solvesRealLineEquation_def, solvesRealLineAuxProblem_iff]
  have hsub1 := Lp.coeFn_sub (h4RealDerivL 4 u - b • h4RealDerivL 1 u) (a • h4RealDerivL 0 u)
  have hsub2 := Lp.coeFn_sub (h4RealDerivL 4 u) (b • h4RealDerivL 1 u)
  have hsmulb := Lp.coeFn_smul b (h4RealDerivL 1 u)
  have hsmula := Lp.coeFn_smul a (h4RealDerivL 0 u)
  constructor <;> intro h
  · filter_upwards [h, hsub1, hsub2, hsmulb, hsmula] with x hx hs1 hs2 hsb hsa
    rw [realLineBiLaplacianTransportOp_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply,
      hsb, Pi.smul_apply, smul_eq_mul, hsa, Pi.smul_apply, smul_eq_mul]
    linarith
  · filter_upwards [h, hsub1, hsub2, hsmulb, hsmula] with x hx hs1 hs2 hsb hsa
    rw [realLineBiLaplacianTransportOp_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply,
      hsb, Pi.smul_apply, smul_eq_mul, hsa, Pi.smul_apply, smul_eq_mul] at hx
    linarith

end Papers.arxiv_2509_11515
