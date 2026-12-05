module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.Optimality
public import Papers.arxiv_2510_27451.MeasurePair

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Data.EReal.Operations

/-!
# Zolotarev-2 Sign Bridge, Optimal Coupling Map, and Cost Hypotheses `(H1)`--`(H3')`

This module adapts the canonical `PaperLib` Zolotarev-2 interface to the sign convention
$\int u\,\mathrm{d}(\mu - \nu)$ used in Karol Bołbotowski, *"Bi-martingale optimal transport and
its applications"* (`arXiv:2510.27451v1`), defines the optimal coupling map `\ov\zeta` and
optimal bi-martingale plan set `\ov\Gamma(\mu, \nu)`, and formalizes the superlinear cost
hypotheses `(H1)`--`(H3)` and `(H3')`.

## Main declarations

* `Papers.arxiv_2510_27451.zolotarev2EDist_eq_iSup_sub_left`,
  `Papers.arxiv_2510_27451.exists_hasOneLipGrad_zolotarev2Dist_eq_sub_left`,
  `Papers.arxiv_2510_27451.hasOneLipGrad_iff_threePoint_left`: Zolotarev-2 sign bridge and
  Le Gruyer's three-point characterization (`\eqref{eq:Z2}`, `\eqref{eq:u_adm_char}`,
  `\eqref{eq:3-point_ineq}`).
* `Papers.arxiv_2510_27451.ovZeta`, `Papers.arxiv_2510_27451.ovGamma`,
  `Papers.arxiv_2510_27451.threePoint_sub_taylor_left_eq`: optimal coupling map `\ov\zeta`
  (`\eqref{eq:ovzeta}`) and bi-martingale solution set `\ov\Gamma(\mu, \nu)` (`\eqref{eq:ovGamma}`).
* `Papers.arxiv_2510_27451.IsSuperlinearReal`, `Papers.arxiv_2510_27451.IsSuperlinear`,
  `Papers.arxiv_2510_27451.HasCostH1`, `Papers.arxiv_2510_27451.HasCostH2`,
  `Papers.arxiv_2510_27451.HasCostH3`, `Papers.arxiv_2510_27451.HasCostH3'`,
  `Papers.arxiv_2510_27451.IsAdmissibleCostOn`: cost regularity, convexity, and superlinearity
  assumptions `(H1)`--`(H3)` and `(H3')`.

## Source correspondence

* Section `\label{sec:notation}` (`\eqref{eq:u_adm_char}`, `\eqref{eq:3-point_ineq}`).
* Sections `\label{ssec:bimatringale_intro}`, and `\label{sec:Zol}`
  (`\eqref{eq:Z2}`, `\eqref{eq:ovzeta}`, `\eqref{eq:ovGamma}`, `(H1)`--`(H3')`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Zolotarev-2 sign bridge, admissible potentials, and `\ov\zeta` -/

section ZolotarevSignBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Paper's sign convention: `zolotarev2EDist μ ν` equals the supremum of
`ENNReal.ofReal (∫ u dμ - ∫ u dν)` over `HasOneLipGrad u`. -/
theorem zolotarev2EDist_eq_iSup_sub_left [MeasurableSpace E] (μ ν : Measure E) :
    zolotarev2EDist μ ν =
      ⨆ (u : E → ℝ) (_ : HasOneLipGrad u), ENNReal.ofReal ((∫ x, u x ∂μ) - (∫ x, u x ∂ν)) := by
  rw [zolotarev2EDist_comm, zolotarev2EDist_def]

/-- Whenever `zolotarev2EDist μ ν ≠ ⊤`, every `HasOneLipGrad` potential satisfies
$\int u\,\mathrm{d}\mu - \int u\,\mathrm{d}\nu \le Z_2(\mu, \nu)$. -/
theorem integral_sub_left_le_zolotarev2Dist [MeasurableSpace E] {u : E → ℝ} (hu : HasOneLipGrad u)
    {μ ν : Measure E} (hfin : zolotarev2EDist μ ν ≠ ⊤) :
    (∫ x, u x ∂μ) - (∫ x, u x ∂ν) ≤ zolotarev2Dist μ ν := by
  rw [zolotarev2Dist_comm]
  exact integral_sub_le_zolotarev2Dist hu (by rwa [zolotarev2EDist_comm])

/-- Existence of an optimal `HasOneLipGrad` potential attaining `zolotarev2Dist μ ν` under the
paper's sign convention: $\int u\,\mathrm{d}\mu - \int u\,\mathrm{d}\nu =
Z_2(\mu, \nu)$. -/
theorem exists_hasOneLipGrad_zolotarev2Dist_eq_sub_left [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ u : E → ℝ, HasOneLipGrad u ∧ (∫ x, u x ∂μ) - (∫ x, u x ∂ν) = zolotarev2Dist μ ν := by
  obtain ⟨u, hu, hopt⟩ := exists_hasOneLipGrad_zolotarev2Dist_eq hν hμ hmean.symm
  exact ⟨u, hu, hopt.trans (zolotarev2Dist_comm ν μ)⟩

/-- Paper's three-point inequality for differentiable potentials:
`(u x + ⟪∇ u x, z - x⟫) - (u y + ⟪∇ u y, z - y⟫) ≤ (‖z - x‖^2 + ‖z - y‖^2) / 2`. -/
theorem hasOneLipGrad_iff_threePoint_left {u : E → ℝ} (hu : Differentiable ℝ u) :
    HasOneLipGrad u ↔ ∀ x y z : E,
      (u x + ⟪gradient u x, z - x⟫) - (u y + ⟪gradient u y, z - y⟫) ≤
        (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2 := by
  rw [hasOneLipGrad_iff_threePoint hu]
  constructor
  · intro h x y z
    simpa only [add_comm (‖z - y‖ ^ 2) (‖z - x‖ ^ 2)] using h y x z
  · intro h x y z
    simpa only [add_comm (‖z - x‖ ^ 2) (‖z - y‖ ^ 2)] using h y x z

/-- Convexity-semiconcavity characterization of `HasOneLipGrad`. -/
theorem hasOneLipGrad_iff_convex_semiconcave {u : E → ℝ} :
    HasOneLipGrad u ↔ ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 - u x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 + u x) :=
  hasOneLipGrad_iff_convexOn

/-- The optimal coupling map associated with an optimal potential `u`
for the paper's sign convention the Zolotarev-2 dual problem:
$\overline{\zeta}(x, y) = \frac{x + y}{2} + \frac{\nabla u(x) - \nabla u(y)}{2}$. -/
noncomputable def ovZeta (u : E → ℝ) (x y : E) : E :=
  (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gradient u x - gradient u y)

/-- Definitional unfolding of `ovZeta`. -/
lemma ovZeta_def (u : E → ℝ) :
    ovZeta u = fun x y ↦ (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gradient u x - gradient u y) := by
  unfold ovZeta; rfl

/-- Pointwise evaluation of `ovZeta`. -/
@[simp, grind =] lemma ovZeta_apply (u : E → ℝ) (x y : E) :
    ovZeta u x y = (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gradient u x - gradient u y) := by
  rfl

/-- Helper: gradient of pointwise negated function. -/
private lemma gradient_neg_apply (u : E → ℝ) (z : E) :
    gradient (fun w ↦ -u w) z = -gradient u z := by
  unfold gradient
  have hf : fderiv ℝ (fun w ↦ -u w) z = -fderiv ℝ u z := fderiv_fun_neg
  rw [hf, map_neg]

/-- Translation bridge between `ovZeta u` and `MeasureTheory.midpointGradTarget (fun z ↦ -u z)`. -/
lemma ovZeta_eq_midpointGradTarget_neg (u : E → ℝ) (x y : E) :
    ovZeta u x y = midpointGradTarget (fun z ↦ -u z) x y := by
  rw [ovZeta_apply, midpointGradTarget_apply, gradient_neg_apply u x, gradient_neg_apply u y]
  simp only [sub_eq_add_neg, neg_neg, add_comm]

/-- Continuity of `(x, y) ↦ ovZeta u x y` when `u` satisfies `HasOneLipGrad`. -/
lemma continuous_ovZeta {u : E → ℝ} (hu : HasOneLipGrad u) :
    Continuous (fun p : E × E ↦ ovZeta u p.1 p.2) := by
  simp_rw [ovZeta_eq_midpointGradTarget_neg]
  exact continuous_midpointGradTarget hu.neg

/-- Exact `2`-Lipschitz bound for `ovZeta u`:
`‖ovZeta u x₁ y₁ - ovZeta u x₂ y₂‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖`. -/
lemma norm_ovZeta_sub_le {u : E → ℝ} (hu : HasOneLipGrad u) (x₁ y₁ x₂ y₂ : E) :
    ‖ovZeta u x₁ y₁ - ovZeta u x₂ y₂‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
  have hdiff : ovZeta u x₁ y₁ - ovZeta u x₂ y₂ =
      (2 : ℝ)⁻¹ • ((x₁ - x₂) + (gradient u x₁ - gradient u x₂)) +
        (2 : ℝ)⁻¹ • ((y₁ - y₂) - (gradient u y₁ - gradient u y₂)) := by
    simp only [ovZeta_apply]
    module
  rw [hdiff]
  have h1 := hu.norm_gradient_sub_le x₁ x₂
  have h2 := hu.norm_gradient_sub_le y₁ y₂
  have hn1 : ‖(2 : ℝ)⁻¹ • ((x₁ - x₂) + (gradient u x₁ - gradient u x₂))‖ ≤ ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le (x₁ - x₂) (gradient u x₁ - gradient u x₂)]
  have hn2 : ‖(2 : ℝ)⁻¹ • ((y₁ - y₂) - (gradient u y₁ - gradient u y₂))‖ ≤ ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_sub_le (y₁ - y₂) (gradient u y₁ - gradient u y₂)]
  exact (norm_add_le _ _).trans (add_le_add hn1 hn2)

/-- Exact three-point gap identity for the paper's sign convention:
completing the square in `z` around `ovZeta u x y`. -/
theorem threePoint_sub_taylor_left_eq (u : E → ℝ) (x y z : E) :
    ((‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2) -
        ((u x + ⟪gradient u x, z - x⟫) - (u y + ⟪gradient u y, z - y⟫)) =
      ‖z - ovZeta u x y‖ ^ 2 +
        ((⟪-gradient u x - gradient u y, y - x⟫ / 2 + ‖x - y‖ ^ 2 / 4 -
          ‖gradient u x - gradient u y‖ ^ 2 / 4) - (u x - u y)) := by
  have h := threePoint_sub_taylor_eq (fun w ↦ -u w) x y z
  rw [← ovZeta_eq_midpointGradTarget_neg, gradient_neg_apply u x, gradient_neg_apply u y] at h
  have h1 : (-u y + ⟪-gradient u y, z - y⟫) - (-u x + ⟪-gradient u x, z - x⟫) =
      (u x + ⟪gradient u x, z - x⟫) - (u y + ⟪gradient u y, z - y⟫) := by
    rw [inner_neg_left, inner_neg_left]; ring
  have h2 : ⟪-gradient u x + -gradient u y, y - x⟫ = ⟪-gradient u x - gradient u y, y - x⟫ := by
    congr 1; abel
  have h3 : ‖-gradient u y - -gradient u x‖ = ‖gradient u x - gradient u y‖ := by
    rw [show (-gradient u y - -gradient u x : E) = gradient u x - gradient u y by abel]
  have h4 : -u y - -u x = u x - u y := by ring
  rw [h1, h2, h3, h4] at h
  exact h

/-- Set of bi-martingale plans `\ov\Gamma(\mu, \nu)` with respect to the coupling map `ovZeta u`. -/
noncomputable def ovGamma [MeasurableSpace E] (u : E → ℝ) (μ ν : Measure E) :
    Set (Measure (E × E)) :=
  {γ : Measure (E × E) | TauCeti.IsCoupling γ μ ν ∧
    γ.withDensityᵥ (fun p : E × E ↦ ovZeta u p.1 p.2) ∈ couplingSpaceQ μ ν}

/-- Characterization of membership in `ovGamma u μ ν`. -/
@[simp, grind =] lemma mem_ovGamma_iff [MeasurableSpace E] {u : E → ℝ} {μ ν : Measure E}
    {γ : Measure (E × E)} :
    γ ∈ ovGamma u μ ν ↔ TauCeti.IsCoupling γ μ ν ∧
      γ.withDensityᵥ (fun p : E × E ↦ ovZeta u p.1 p.2) ∈ couplingSpaceQ μ ν :=
  Iff.rfl

/-- Equivalence between `γ ∈ ovGamma u μ ν` and `(γ, γ.withDensityᵥ (ovZeta u)) ∈ ΓQ(μ, ν)`. -/
lemma mem_ovGamma_iff_mem_bimartingalePairs [MeasurableSpace E]
    {u : E → ℝ} {μ ν : Measure E} {γ : Measure (E × E)} :
    γ ∈ ovGamma u μ ν ↔
      (γ, γ.withDensityᵥ (fun p : E × E ↦ ovZeta u p.1 p.2)) ∈ bimartingalePairs μ ν := by
  simp only [mem_ovGamma_iff, mem_bimartingalePairs_iff,
    withDensityᵥ_absolutelyContinuous_toENNReal, and_true]

end ZolotarevSignBridge

/-! ### Superlinear cost hypotheses `(H1)`--`(H3)` and `(H3')` -/

section CostConditions

variable {E : Type*} [NormedAddCommGroup E]

/-- Superlinearity of a real-valued function $h : E \to \mathbb{R}$:
for every slope $M \in \mathbb{R}$ there exists $R > 0$ such that $M \|z\| \le h(z)$ for
$\|z\| \ge R$. -/
def IsSuperlinearReal (h : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → M * ‖z‖ ≤ h z

/-- Superlinearity of an extended-real function $f : E \to \mathbb{R} \cup \{+\infty\}$. -/
@[expose] def IsSuperlinear (f : E → EReal) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → ((M * ‖z‖ : ℝ) : EReal) ≤ f z

/-- Hypothesis `(H1)` on $X \times Y \times E$: joint lower semicontinuity on $X \times Y \times E$,
never taking $-\infty$, and bounded below on $X \times Y \times E$. -/
@[expose] def HasCostH1 (X Y : Set E) (c : E × E × E → EReal) : Prop :=
  LowerSemicontinuousOn (fun q : (E × E) × E ↦ c (q.1.1, q.1.2, q.2))
      ((X ×ˢ Y) ×ˢ Set.univ) ∧
    (∀ q : E × E × E, c q ≠ ⊥) ∧
    ∃ C₀ : ℝ, ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C₀ : EReal) ≤ c (x, y, z)

/-- Hypothesis `(H2)` on $X \times Y \times E$: convexity of $z \mapsto c(x, y, z)$ for all
$(x, y) \in X \times Y$. -/
@[expose] def HasCostH2 [NormedSpace ℝ E] (X Y : Set E) (c : E × E × E → EReal) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, Convex ℝ {p : E × ℝ | c (x, y, p.1) ≤ (p.2 : EReal)}

/-- Hypothesis `(H3)` on $X \times Y \times E$: equi-superlinear convex minorant
$h : E \to \mathbb{R}$ independent of $(x, y) \in X \times Y$. -/
@[expose] def HasCostH3 [NormedSpace ℝ E] (X Y : Set E) (c : E × E × E → EReal) : Prop :=
  ∃ h : E → ℝ, ConvexOn ℝ Set.univ h ∧ IsSuperlinearReal h ∧
    ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (h z : EReal) ≤ c (x, y, z)

/-- Weakened equi-superlinear hypothesis `(H3')` with marginal-shifted lower bound:
$c(x, y, z) \ge \tilde{h}(z - \alpha x - \beta y)$ for a $\mu$- and $\nu$-integrable convex
superlinear function $\tilde{h}$ and scalars $\alpha, \beta \in \mathbb{R}$. -/
@[expose] def HasCostH3' [NormedSpace ℝ E] [MeasurableSpace E]
    (X Y : Set E) (μ ν : Measure E) (c : E × E × E → EReal) : Prop :=
  ∃ (h : E → ℝ) (α β : ℝ), ConvexOn ℝ Set.univ h ∧ IsSuperlinearReal h ∧
    Integrable h μ ∧ Integrable h ν ∧
    ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (h (z - α • x - β • y) : EReal) ≤ c (x, y, z)

/-- Combined `(H1)`--`(H3)` cost assumptions on `X ×ˢ Y ×ˢ univ`. -/
@[expose] def IsAdmissibleCostOn [NormedSpace ℝ E] (X Y : Set E) (c : E × E × E → EReal) : Prop :=
  HasCostH1 X Y c ∧ HasCostH2 X Y c ∧ HasCostH3 X Y c

/-- Definitional unfolding of `IsSuperlinearReal`. -/
lemma isSuperlinearReal_def (h : E → ℝ) :
    IsSuperlinearReal h ↔ ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → M * ‖z‖ ≤ h z :=
  Iff.rfl

/-- Definitional unfolding of `IsSuperlinear`. -/
lemma isSuperlinear_def (f : E → EReal) :
    IsSuperlinear f ↔ ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → ((M * ‖z‖ : ℝ) : EReal) ≤ f z :=
  Iff.rfl

/-- Definitional unfolding of `HasCostH1`. -/
lemma hasCostH1_def (X Y : Set E) (c : E × E × E → EReal) :
    HasCostH1 X Y c ↔
      LowerSemicontinuousOn (fun q : (E × E) × E ↦ c (q.1.1, q.1.2, q.2))
          ((X ×ˢ Y) ×ˢ Set.univ) ∧
        (∀ q : E × E × E, c q ≠ ⊥) ∧
        ∃ C₀ : ℝ, ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C₀ : EReal) ≤ c (x, y, z) :=
  Iff.rfl

/-- Definitional unfolding of `HasCostH2`. -/
lemma hasCostH2_def [NormedSpace ℝ E] (X Y : Set E) (c : E × E × E → EReal) :
    HasCostH2 X Y c ↔
      ∀ x ∈ X, ∀ y ∈ Y, Convex ℝ {p : E × ℝ | c (x, y, p.1) ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- Definitional unfolding of `HasCostH3`. -/
lemma hasCostH3_def [NormedSpace ℝ E] (X Y : Set E) (c : E × E × E → EReal) :
    HasCostH3 X Y c ↔
      ∃ h : E → ℝ, ConvexOn ℝ Set.univ h ∧ IsSuperlinearReal h ∧
        ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (h z : EReal) ≤ c (x, y, z) :=
  Iff.rfl

/-- Definitional unfolding of `HasCostH3'`. -/
lemma hasCostH3'_def [NormedSpace ℝ E] [MeasurableSpace E]
    (X Y : Set E) (μ ν : Measure E) (c : E × E × E → EReal) :
    HasCostH3' X Y μ ν c ↔
      ∃ (h : E → ℝ) (α β : ℝ), ConvexOn ℝ Set.univ h ∧ IsSuperlinearReal h ∧
        Integrable h μ ∧ Integrable h ν ∧
        ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (h (z - α • x - β • y) : EReal) ≤ c (x, y, z) :=
  Iff.rfl

/-- Definitional unfolding of `IsAdmissibleCostOn`. -/
lemma isAdmissibleCostOn_def [NormedSpace ℝ E] (X Y : Set E) (c : E × E × E → EReal) :
    IsAdmissibleCostOn X Y c ↔ HasCostH1 X Y c ∧ HasCostH2 X Y c ∧ HasCostH3 X Y c :=
  Iff.rfl

/-- A convex superlinear real function on a finite-dimensional real normed space dominates any
linear function up to an additive constant: for all $\varepsilon > 0$ there exists $C_1 \ge 0$ such
that $\|z\| \le \varepsilon (h(z) + C_1)$ everywhere. -/
lemma isSuperlinearReal_exists_norm_le [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_sup : IsSuperlinearReal h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : E, ‖z‖ ≤ ε * (h z + C₁) := by
  have hh_cont : Continuous h := continuousOn_univ.mp (hh_conv.continuousOn isOpen_univ)
  obtain ⟨R, hR, htail⟩ := hh_sup ε⁻¹
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ hh_cont.continuousOn
  let C₁ : ℝ := max 0 (max (R / ε - h z₀) (-h z₀))
  refine ⟨C₁, le_max_left _ _, fun z ↦ ?_⟩
  by_cases hz : R ≤ ‖z‖
  · have hM := htail z hz
    have h0 : 0 ≤ C₁ := le_max_left _ _
    have h1 : ε⁻¹ * ‖z‖ ≤ h z + C₁ := by linarith
    have h2 : ‖z‖ = ε * (ε⁻¹ * ‖z‖) := by field_simp [hε.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hε.le
  · have hz_ball : z ∈ Metric.closedBall (0 : E) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hz).le
    have hmin : h z₀ ≤ h z := hz₀ hz_ball
    have hC1 : R / ε - h z₀ ≤ C₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : R / ε ≤ h z + C₁ := by linarith
    have h2 : R ≤ ε * (h z + C₁) := by
      calc R = ε * (R / ε) := by field_simp [hε.ne']
        _ ≤ ε * (h z + C₁) := mul_le_mul_of_nonneg_left h1 hε.le
    exact (not_le.mp hz).le.trans h2

/-- Under `(H3)`, for every $\varepsilon > 0$ there exists $C_1 \ge 0$ such that
$\|z\| \le \varepsilon (c(x, y, z) + C_1)$ whenever $(x, y) \in X \times Y$. -/
lemma HasCostH3.exists_norm_le_mul_add [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X Y : Set E} {c : E × E × E → EReal} (hc : HasCostH3 X Y c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, ((‖z‖ : ℝ) : EReal) ≤
      ((ε : ℝ) : EReal) * (c (x, y, z) + (C₁ : EReal)) := by
  obtain ⟨h, hh_conv, hh_sup, hle⟩ := hc
  obtain ⟨C₁, hC₁, hbound⟩ := isSuperlinearReal_exists_norm_le hh_conv hh_sup hε
  refine ⟨C₁, hC₁, fun x hx y hy z ↦ ?_⟩
  have h1 : ((‖z‖ : ℝ) : EReal) ≤ ((ε * (h z + C₁) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (hbound z)
  have h2 : ((ε * (h z + C₁) : ℝ) : EReal) =
      ((ε : ℝ) : EReal) * ((h z : EReal) + (C₁ : EReal)) := by
    simp only [EReal.coe_mul, EReal.coe_add]
  have h3 : ((ε : ℝ) : EReal) * ((h z : EReal) + (C₁ : EReal)) ≤
      ((ε : ℝ) : EReal) * (c (x, y, z) + (C₁ : EReal)) :=
    (EReal.coe_mul_le_coe_mul_iff hε _ _).mpr (add_le_add (hle x hx y hy z) le_rfl)
  exact h1.trans (h2 ▸ h3)

end CostConditions

end Papers.arxiv_2510_27451
