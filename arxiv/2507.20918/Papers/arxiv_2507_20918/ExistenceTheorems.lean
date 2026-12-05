module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import Papers.arxiv_2507_20918.EllipticBootstrap
public import Papers.arxiv_2507_20918.SimpleEigenvalueBifurcation

/-!
# Existence Theorems for Expanding Traveling Flame Fronts

Formalizes the main bifurcation existence theorems in Section 3 (`\label{firstExistenceTheorem}`,
`\label{secondExistenceTheorem}`) of Sultan Aitzhan, Benjamin F. Akers, and David M. Ambrose,
*Coherent Structures in Flame Fronts* (`Traveling_Flames-arxiv.tex`,
`arXiv:2507.20918v1`), connecting both `SimpleEigenvalueBifurcation` and the named
Crandall–Rabinowitz branch curves on $H^3_{\mathrm{odd}} \times \mathbb{R}$ directly to classical
$C^3(\mathbb{R}, \mathbb{R})$, $2\pi$-periodic reconstructed traveling flame fronts
(`EllipticBootstrap`). All declarations reside in `namespace Papers.arxiv_2507_20918` and rely
only on standard Lean axioms.

## Main declarations and source correspondence

- Section 2–3 kinematics (`\eqref{periodicity}`, `\eqref{lengthFormula}`,
  `\eqref{UTravelingEquation}`–`\eqref{VTravelingEquation}`): `IsClassicalTravelingInterface`.
- Section 3, `\label{Crandall-Rabinowitz}` (lines 239–253, 307–314):
  `stateFirst_cr_hypotheses_of_flame_op`, `nonlinShiftedOp_swap_cr_branch`,
  `linShiftedOp_swap_cr_branch`.
- Section 3, `\label{firstExistenceTheorem}` (lines 288–303): `nonlinBranchAlpha`,
  `nonlinBranchTheta`, `nonlinBranchBeta`, `nonlinBranch_classical_traveling_curve`,
  `first_existence_theorem`, `nonlinRecastBranchAlpha`, `nonlinRecastBranchTheta`,
  `nonlinRecastBranchBeta`, `nonlinRecastBranch_classical_traveling_curve`,
  `first_existence_theorem_recast`.
- Section 3, `\label{secondExistenceTheorem}` (lines 438–448): `linBranchAlpha`, `linBranchTheta`,
  `linBranchBeta`, `linBranch_classical_traveling_curve`, `second_existence_theorem`.
- Section 4, `\label{computationSection}` (lines 487–500, 584–609):
  `section4_bifurcation_onset_parameters`.
-/

public section
noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2507_20918

/-! ### 1. Classical $C^3$ Periodic Traveling-Interface Kinematics -/

/-- A pair $(\theta, \beta) \in H^3_{\mathrm{odd}} \times \mathbb{R}$ realizes a classical $C^3$
periodic traveling interface if `evalReal θ` is $C^3$ on $\mathbb{R}$, its arclength element and
period length $L = 4\pi^2 / \int_0^{2\pi} \cos(\theta(\sigma))\,d\sigma$ are positive, and
`(reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ t)` satisfies horizontal
quasi-periodicity, vertical periodicity, and normal/tangential velocity decomposition everywhere. -/
@[expose]
def IsClassicalTravelingInterface (θ : H3Odd) (β : ℝ) : Prop :=
  ContDiff ℝ 3 (evalReal θ) ∧ 0 < curveArclengthElem (evalReal θ) ∧ 0 < curveLength (evalReal θ) ∧
    curveLength (evalReal θ) =
      4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
    (∀ σ t,
      reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
      reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
    (∀ σ t, HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
      ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
        (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t)

/-- Definitional unfolding of `IsClassicalTravelingInterface`. -/
theorem isClassicalTravelingInterface_def (θ : H3Odd) (β : ℝ) :
    IsClassicalTravelingInterface θ β =
      (ContDiff ℝ 3 (evalReal θ) ∧ 0 < curveArclengthElem (evalReal θ) ∧
        0 < curveLength (evalReal θ) ∧ curveLength (evalReal θ) =
          4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
        (∀ σ t,
          reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
          reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
        (∀ σ t, HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
          ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
            (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t)) := by rfl

/-- Equivalence characterization of `IsClassicalTravelingInterface`. -/
@[simp, grind =] theorem isClassicalTravelingInterface_iff {θ : H3Odd} {β : ℝ} :
    IsClassicalTravelingInterface θ β ↔
      ContDiff ℝ 3 (evalReal θ) ∧ 0 < curveArclengthElem (evalReal θ) ∧
        0 < curveLength (evalReal θ) ∧ curveLength (evalReal θ) =
          4 * Real.pi ^ 2 / ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ u) ∧
        (∀ σ t,
          reconstructX (evalReal θ) (σ + 2 * Real.pi) = reconstructX (evalReal θ) σ + 2 * Real.pi ∧
          reconstructY (evalReal θ) β (σ + 2 * Real.pi) t = reconstructY (evalReal θ) β σ t) ∧
        (∀ σ t, HasDerivAt (fun τ ↦ (reconstructX (evalReal θ) σ, reconstructY (evalReal θ) β σ τ))
          ((-β * Real.cos (evalReal θ σ)) • unitNormal (evalReal θ σ) +
            (-β * Real.sin (evalReal θ σ)) • unitTangent (evalReal θ σ)) t) := Iff.rfl

/-! ### 2. State-First Crandall–Rabinowitz Cross-Verification -/

section StateFirstCrossVerification

/-- Any parameter-first flame operator `G : ℝ × (H3Odd × ℝ) → L2Even` that is smooth on
`Set.univ ×ˢ flameOpenDomain`, vanishes on `(α, (0, 0))`, and satisfies `IsCrandallRabinowitzAt` at
`α₀` along `(sinMode k₀, 0)` satisfies all four hypotheses `(i)–(iv)` of the state-first
`crandall_rabinowitz_bifurcation` theorem after coordinate swapping `G ∘ Prod.swap`. -/
theorem stateFirst_cr_hypotheses_of_flame_op {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ}
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hG_zero : ∀ α : ℝ, G (α, (0, 0)) = 0)
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) :
    let F : (H3Odd × ℝ) × ℝ → L2Even := G ∘ Prod.swap
    (∀ α : ℝ, F (0, α) = 0) ∧ (partialFDerivU F 0 α₀).IsFredholm ∧
      (partialFDerivU F 0 α₀).index = 0 ∧ ContDiffOn ℝ 2 F (flameOpenDomain ×ˢ Set.univ) ∧
      (partialFDerivU F 0 α₀).ker = Submodule.span ℝ {(sinMode k₀, (0 : ℝ))} ∧
      (_root_.deriv (partialFDerivU F 0) α₀) (sinMode k₀, 0) ∉ (partialFDerivU F 0 α₀).range := by
  intro F
  let sw : ((H3Odd × ℝ) × ℝ) ≃L[ℝ] ℝ × (H3Odd × ℝ) :=
    ContinuousLinearEquiv.prodComm ℝ (H3Odd × ℝ) ℝ
  have hCR3 : ContDiffOn ℝ 2 F (flameOpenDomain ×ˢ Set.univ) :=
    (hG_cd.comp sw.toContinuousLinearMap.contDiff.contDiffOn
      fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩).of_le (by simp)
  have hF_at1 : ContDiffAt ℝ 1 F (0, α₀) :=
    (hCR3.contDiffAt ((isOpen_flameOpenDomain.prod isOpen_univ).mem_nhds
      ⟨zero_zero_mem_flameOpenDomain, trivial⟩)).of_le one_le_two
  have hswap_id : F ∘ Prod.swap = G := funext fun ⟨_, _⟩ ↦ rfl
  have hsp : partialFDerivU F 0 α₀ = spatialFDeriv (𝕜 := ℝ) G 0 α₀ := by
    rw [partialFDerivU_swap (hF_at1.differentiableAt one_ne_zero), hswap_id]
  have hd : _root_.deriv (partialFDerivU F 0) α₀ =
      _root_.deriv (spatialFDeriv (𝕜 := ℝ) G 0) α₀ := by
    rw [deriv_partialFDerivU_swap hF_at1, hswap_id]
  exact ⟨fun α ↦ hG_zero α, hsp ▸ hCR.isFredholm, hsp ▸ hCR.index_eq_zero, hCR3,
    hsp ▸ hCR.ker_eq, by rw [hd, hsp]; exact hCR.transversal⟩

/-- Direct invocation of `crandall_rabinowitz_bifurcation` on `nonlinShiftedOp ∘ Prod.swap` at
`flameAlpha0 k₀`. -/
theorem nonlinShiftedOp_swap_cr_branch {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ (xCurve : ℝ → H3Odd × ℝ) (αCurve : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ ContDiffOn ℝ 1 xCurve (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 αCurve (Set.Ioo (-δ) δ) ∧
        xCurve 0 = 0 ∧ αCurve 0 = flameAlpha0 k₀ ∧ HasDerivAt xCurve (sinMode k₀, 0) 0 ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → xCurve ϖ ≠ 0) ∧
        Set.InjOn (fun ϖ ↦ (xCurve ϖ, αCurve ϖ)) (Set.Ioo (-δ) δ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, (xCurve ϖ, αCurve ϖ) ∈ flameOpenDomain ×ˢ Set.univ ∧
          (nonlinShiftedOp ∘ Prod.swap) (xCurve ϖ, αCurve ϖ) = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stateFirst_cr_hypotheses_of_flame_op
    contDiffOn_nonlinShiftedOp nonlinShiftedOp_zero (isCrandallRabinowitzAt_nonlinShiftedOp hk₀)
  exact crandall_rabinowitz_bifurcation _ h1 h2 h3 isOpen_flameOpenDomain
    zero_zero_mem_flameOpenDomain isOpen_univ (Set.mem_univ _) h4 h5 h6

/-- Direct invocation of `crandall_rabinowitz_bifurcation` on `linShiftedOp ∘ Prod.swap` at
`4 * k₀^2 + 1`. -/
theorem linShiftedOp_swap_cr_branch {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ (xCurve : ℝ → H3Odd × ℝ) (αCurve : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ ContDiffOn ℝ 1 xCurve (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 αCurve (Set.Ioo (-δ) δ) ∧
        xCurve 0 = 0 ∧ αCurve 0 = 4 * (k₀ : ℝ) ^ 2 + 1 ∧ HasDerivAt xCurve (sinMode k₀, 0) 0 ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → xCurve ϖ ≠ 0) ∧
        Set.InjOn (fun ϖ ↦ (xCurve ϖ, αCurve ϖ)) (Set.Ioo (-δ) δ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, (xCurve ϖ, αCurve ϖ) ∈ flameOpenDomain ×ˢ Set.univ ∧
          (linShiftedOp ∘ Prod.swap) (xCurve ϖ, αCurve ϖ) = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stateFirst_cr_hypotheses_of_flame_op
    contDiffOn_linShiftedOp linShiftedOp_zero (isCrandallRabinowitzAt_linShiftedOp hk₀)
  exact crandall_rabinowitz_bifurcation _ h1 h2 h3 isOpen_flameOpenDomain
    zero_zero_mem_flameOpenDomain isOpen_univ (Set.mem_univ _) h4 h5 h6

end StateFirstCrossVerification

/-! ### 3. Named Crandall–Rabinowitz Branch Curves and Fourier Amplitude API -/

section NamedBranches

/-- Smooth (`k = ⊤`) `crandallRabinowitzParam` on `Set.univ ×ˢ flameOpenDomain` and
`flameDomCompl k₀`. -/
@[expose] def flameCRParam {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) : ℝ → ℝ :=
  crandallRabinowitzParam (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨Set.mem_univ _, zero_zero_mem_flameOpenDomain⟩ (k := ⊤) le_top hG_cd hCR
    (isClosed_flameDomCompl k₀) (isCompl_span_sinMode_flameDomCompl hk₀)

/-- Smooth (`k = ⊤`) `crandallRabinowitzState` on `Set.univ ×ˢ flameOpenDomain` and
`flameDomCompl k₀`. -/
@[expose] def flameCRState {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) : ℝ → H3Odd × ℝ :=
  crandallRabinowitzState (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨Set.mem_univ _, zero_zero_mem_flameOpenDomain⟩ (k := ⊤) le_top hG_cd hCR
    (isClosed_flameDomCompl k₀) (isCompl_span_sinMode_flameDomCompl hk₀)

/-- Evaluation of `flameCRParam` at onset amplitude `0`. -/
@[simp, grind =] theorem flameCRParam_zero {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) : flameCRParam hk₀ hG_cd hCR 0 = α₀ :=
  crandallRabinowitzParam_zero _ _ (k := ⊤) _ _ _ _ _

/-- Evaluation of `flameCRState` at onset amplitude `0`. -/
@[simp, grind =] theorem flameCRState_zero {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) : flameCRState hk₀ hG_cd hCR 0 = 0 :=
  crandallRabinowitzState_zero _ _ (k := ⊤) _ _ _ _ _

/-- Bifurcating parameter curve $\alpha(\varpi)$ for the linear model (`α(0) = 4 k₀^2 + 1`). -/
def linBranchAlpha {k₀ : ℕ} (hk₀ : 1 ≤ k₀) : ℝ → ℝ :=
  flameCRParam hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀)
/-- Definitional unfolding of `linBranchAlpha`. -/
theorem linBranchAlpha_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) : linBranchAlpha hk₀ =
    flameCRParam hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀) := by rfl
/-- Evaluation of `linBranchAlpha` at `0`. -/
@[simp, grind =] theorem linBranchAlpha_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    linBranchAlpha hk₀ 0 = 4 * (k₀ : ℝ) ^ 2 + 1 := by simp [linBranchAlpha_def]

/-- Bifurcating tangent-angle curve $\theta(\varpi) \in H^3_{\mathrm{odd}}$ for the linear model. -/
def linBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : H3Odd :=
  (flameCRState hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀) ϖ).1
/-- Definitional unfolding of `linBranchTheta`. -/
theorem linBranchTheta_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : linBranchTheta hk₀ ϖ =
    (flameCRState hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀) ϖ).1 := by
  rfl
/-- Evaluation of `linBranchTheta` at `0`. -/
@[simp, grind =] theorem linBranchTheta_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    linBranchTheta hk₀ 0 = 0 := by simp [linBranchTheta_def]

/-- Bifurcating vertical speed curve $\beta(\varpi) = 1 + \gamma(\varpi)$ for the linear model. -/
def linBranchBeta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : ℝ :=
  1 + (flameCRState hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀) ϖ).2
/-- Definitional unfolding of `linBranchBeta`. -/
theorem linBranchBeta_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : linBranchBeta hk₀ ϖ = 1 +
    (flameCRState hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀) ϖ).2 := by
  rfl
/-- Evaluation of `linBranchBeta` at `0`. -/
@[simp, grind =] theorem linBranchBeta_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    linBranchBeta hk₀ 0 = 1 := by simp [linBranchBeta_def]

/-- Bifurcating parameter curve $\alpha(\varpi)$ for the nonlinear model (`1 + α / 2`). -/
def nonlinBranchAlpha {k₀ : ℕ} (hk₀ : 1 ≤ k₀) : ℝ → ℝ :=
  flameCRParam hk₀ contDiffOn_nonlinShiftedOp (isCrandallRabinowitzAt_nonlinShiftedOp hk₀)
/-- Definitional unfolding of `nonlinBranchAlpha`. -/
theorem nonlinBranchAlpha_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) : nonlinBranchAlpha hk₀ =
    flameCRParam hk₀ contDiffOn_nonlinShiftedOp (isCrandallRabinowitzAt_nonlinShiftedOp hk₀) := by
  rfl
/-- Evaluation of `nonlinBranchAlpha` at `0`. -/
@[simp, grind =] theorem nonlinBranchAlpha_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinBranchAlpha hk₀ 0 = flameAlpha0 k₀ := by simp [nonlinBranchAlpha_def]

/-- Bifurcating tangent-angle curve $\theta(\varpi)$ for the nonlinear model (`1 + α / 2`). -/
def nonlinBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : H3Odd :=
  (flameCRState hk₀ contDiffOn_nonlinShiftedOp (isCrandallRabinowitzAt_nonlinShiftedOp hk₀) ϖ).1
/-- Definitional unfolding of `nonlinBranchTheta`. -/
theorem nonlinBranchTheta_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : nonlinBranchTheta hk₀ ϖ =
    (flameCRState hk₀ contDiffOn_nonlinShiftedOp
      (isCrandallRabinowitzAt_nonlinShiftedOp hk₀) ϖ).1 := by rfl
/-- Evaluation of `nonlinBranchTheta` at `0`. -/
@[simp, grind =] theorem nonlinBranchTheta_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinBranchTheta hk₀ 0 = 0 := by simp [nonlinBranchTheta_def]

/-- Bifurcating vertical speed curve $\beta(\varpi)$ for the nonlinear model (`1 + α / 2`). -/
def nonlinBranchBeta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : ℝ :=
  1 + (flameCRState hk₀ contDiffOn_nonlinShiftedOp (isCrandallRabinowitzAt_nonlinShiftedOp hk₀) ϖ).2
/-- Definitional unfolding of `nonlinBranchBeta`. -/
theorem nonlinBranchBeta_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : nonlinBranchBeta hk₀ ϖ = 1 +
    (flameCRState hk₀ contDiffOn_nonlinShiftedOp
      (isCrandallRabinowitzAt_nonlinShiftedOp hk₀) ϖ).2 := by rfl
/-- Evaluation of `nonlinBranchBeta` at `0`. -/
@[simp, grind =] theorem nonlinBranchBeta_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinBranchBeta hk₀ 0 = 1 := by simp [nonlinBranchBeta_def]

/-- Bifurcating parameter curve $\alpha(\varpi)$ for the recast nonlinear model (`1 + α^2 / 2`). -/
def nonlinRecastBranchAlpha {k₀ : ℕ} (hk₀ : 1 ≤ k₀) : ℝ → ℝ :=
  flameCRParam hk₀ contDiffOn_nonlinRecastShiftedOp
    (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀)
/-- Definitional unfolding of `nonlinRecastBranchAlpha`. -/
theorem nonlinRecastBranchAlpha_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) : nonlinRecastBranchAlpha hk₀ =
    flameCRParam hk₀ contDiffOn_nonlinRecastShiftedOp
      (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀) := by rfl
/-- Evaluation of `nonlinRecastBranchAlpha` at `0`. -/
@[simp, grind =] theorem nonlinRecastBranchAlpha_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinRecastBranchAlpha hk₀ 0 = flameAlpha0 k₀ := by simp [nonlinRecastBranchAlpha_def]

/-- Bifurcating tangent-angle curve $\theta(\varpi)$ for the recast nonlinear model
(`1 + α^2 / 2`). -/
def nonlinRecastBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : H3Odd :=
  (flameCRState hk₀ contDiffOn_nonlinRecastShiftedOp
    (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀) ϖ).1
/-- Definitional unfolding of `nonlinRecastBranchTheta`. -/
theorem nonlinRecastBranchTheta_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) :
    nonlinRecastBranchTheta hk₀ ϖ = (flameCRState hk₀ contDiffOn_nonlinRecastShiftedOp
      (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀) ϖ).1 := by rfl
/-- Evaluation of `nonlinRecastBranchTheta` at `0`. -/
@[simp, grind =] theorem nonlinRecastBranchTheta_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinRecastBranchTheta hk₀ 0 = 0 := by simp [nonlinRecastBranchTheta_def]

/-- Bifurcating vertical speed curve $\beta(\varpi)$ for the recast nonlinear model
(`1 + α^2 / 2`). -/
def nonlinRecastBranchBeta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) : ℝ :=
  1 + (flameCRState hk₀ contDiffOn_nonlinRecastShiftedOp
    (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀) ϖ).2
/-- Definitional unfolding of `nonlinRecastBranchBeta`. -/
theorem nonlinRecastBranchBeta_def {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) :
    nonlinRecastBranchBeta hk₀ ϖ = 1 + (flameCRState hk₀ contDiffOn_nonlinRecastShiftedOp
      (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀) ϖ).2 := by rfl
/-- Evaluation of `nonlinRecastBranchBeta` at `0`. -/
@[simp, grind =] theorem nonlinRecastBranchBeta_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinRecastBranchBeta hk₀ 0 = 1 := by simp [nonlinRecastBranchBeta_def]

private lemma sinCoeffOdd_flameCRState {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) (ϖ : ℝ) :
    sinCoeffOdd k₀ (flameCRState hk₀ hG_cd hCR ϖ).1 = ϖ := by
  let z := crandallRabinowitzCompl (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨Set.mem_univ _, zero_zero_mem_flameOpenDomain⟩ (k := ⊤) le_top hG_cd hCR
    (isClosed_flameDomCompl k₀) (isCompl_span_sinMode_flameDomCompl hk₀)
  have hst := crandallRabinowitzState_def (isOpen_univ.prod isOpen_flameOpenDomain)
    ⟨Set.mem_univ _, zero_zero_mem_flameOpenDomain⟩ (k := ⊤) le_top hG_cd hCR
    (isClosed_flameDomCompl k₀) (isCompl_span_sinMode_flameDomCompl hk₀) ϖ
  have hz0 : sinCoeffOdd k₀ (z ϖ : H3Odd × ℝ).1 = 0 := mem_flameDomCompl_iff.mp (z ϖ).2
  have hfst := congrArg Prod.fst hst
  dsimp only [Prod.fst_add, Prod.smul_fst] at hfst
  rw [flameCRState, hfst, map_add, map_smul, map_smul, sinCoeffOdd_sinMode k₀ hk₀, hz0]; simp

/-- The $k_0$-th Fourier sine coefficient of `linBranchTheta hk₀ ϖ` equals $\varpi$. -/
@[simp, grind =] theorem sinCoeffOdd_linBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) :
    sinCoeffOdd k₀ (linBranchTheta hk₀ ϖ) = ϖ :=
  sinCoeffOdd_flameCRState hk₀ contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀) ϖ
/-- `linBranchTheta hk₀` is globally injective on $\mathbb{R}$. -/
theorem injective_linBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    Function.Injective (linBranchTheta hk₀) :=
  fun _ _ h ↦ by simpa using congrArg (sinCoeffOdd k₀) h
/-- For every $\varpi \ne 0$, `linBranchTheta hk₀ ϖ` is non-flat. -/
theorem linBranchTheta_ne_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ϖ : ℝ} (hϖ : ϖ ≠ 0) :
    linBranchTheta hk₀ ϖ ≠ 0 :=
  fun h0 ↦ hϖ (injective_linBranchTheta hk₀ (h0.trans (linBranchTheta_zero hk₀).symm))

/-- The $k_0$-th Fourier sine coefficient of `nonlinBranchTheta hk₀ ϖ` equals $\varpi$. -/
@[simp, grind =] theorem sinCoeffOdd_nonlinBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) :
    sinCoeffOdd k₀ (nonlinBranchTheta hk₀ ϖ) = ϖ :=
  sinCoeffOdd_flameCRState hk₀ contDiffOn_nonlinShiftedOp
    (isCrandallRabinowitzAt_nonlinShiftedOp hk₀) ϖ
/-- `nonlinBranchTheta hk₀` is globally injective on $\mathbb{R}$. -/
theorem injective_nonlinBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    Function.Injective (nonlinBranchTheta hk₀) :=
  fun _ _ h ↦ by simpa using congrArg (sinCoeffOdd k₀) h
/-- For every $\varpi \ne 0$, `nonlinBranchTheta hk₀ ϖ` is non-flat. -/
theorem nonlinBranchTheta_ne_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ϖ : ℝ} (hϖ : ϖ ≠ 0) :
    nonlinBranchTheta hk₀ ϖ ≠ 0 :=
  fun h0 ↦ hϖ (injective_nonlinBranchTheta hk₀ (h0.trans (nonlinBranchTheta_zero hk₀).symm))

/-- The $k_0$-th Fourier sine coefficient of `nonlinRecastBranchTheta hk₀ ϖ` equals $\varpi$. -/
@[simp, grind =] theorem sinCoeffOdd_nonlinRecastBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ϖ : ℝ) :
    sinCoeffOdd k₀ (nonlinRecastBranchTheta hk₀ ϖ) = ϖ :=
  sinCoeffOdd_flameCRState hk₀ contDiffOn_nonlinRecastShiftedOp
    (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀) ϖ
/-- `nonlinRecastBranchTheta hk₀` is globally injective on $\mathbb{R}$. -/
theorem injective_nonlinRecastBranchTheta {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    Function.Injective (nonlinRecastBranchTheta hk₀) :=
  fun _ _ h ↦ by simpa using congrArg (sinCoeffOdd k₀) h
/-- For every $\varpi \ne 0$, `nonlinRecastBranchTheta hk₀ ϖ` is non-flat. -/
theorem nonlinRecastBranchTheta_ne_zero {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ϖ : ℝ} (hϖ : ϖ ≠ 0) :
    nonlinRecastBranchTheta hk₀ ϖ ≠ 0 :=
  fun h0 ↦ hϖ (injective_nonlinRecastBranchTheta hk₀
    (h0.trans (nonlinRecastBranchTheta_zero hk₀).symm))

private lemma flameBranch_core {G : ℝ × (H3Odd × ℝ) → L2Even} {α₀ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.univ ×ˢ flameOpenDomain))
    (hCR : IsCrandallRabinowitzAt G α₀ (sinMode k₀, 0)) :
    let α := flameCRParam hk₀ hG_cd hCR; let st := flameCRState hk₀ hG_cd hCR
    let θ := fun ϖ ↦ (st ϖ).1; let β := fun ϖ ↦ 1 + (st ϖ).2
    ∃ ε > (0 : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Ioo (-ε) ε) ∧ ContDiffOn ℝ (⊤ : ℕ∞) β (Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) α (Set.Ioo (-ε) ε) ∧ HasDerivAt θ (sinMode k₀) 0 ∧ HasDerivAt β 0 0 ∧
      (∀ ϖ ∈ Set.Ioo (-ε) ε, 0 < meanCos (θ ϖ) ∧ G (α ϖ, (θ ϖ, (st ϖ).2)) = 0) := by
  intro α st θ β
  obtain ⟨ε, hε, W, -, -, hWU, hα_cd, -, -, hst_cd, hst_hd, -, -, hbr, -⟩ :=
    exists_crandallRabinowitz_open_nhds (isOpen_univ.prod isOpen_flameOpenDomain)
      ⟨Set.mem_univ _, zero_zero_mem_flameOpenDomain⟩ (k := ⊤) le_top hG_cd hCR
      (isClosed_flameDomCompl k₀) (isCompl_span_sinMode_flameDomCompl hk₀)
  refine ⟨ε, hε, (ContinuousLinearMap.fst ℝ H3Odd ℝ).contDiff.comp_contDiffOn hst_cd,
    contDiffOn_const.add ((ContinuousLinearMap.snd ℝ H3Odd ℝ).contDiff.comp_contDiffOn hst_cd),
    hα_cd, (ContinuousLinearMap.fst ℝ H3Odd ℝ).hasFDerivAt.comp_hasDerivAt 0 hst_hd,
    ((ContinuousLinearMap.snd ℝ H3Odd ℝ).hasFDerivAt.comp_hasDerivAt 0 hst_hd).const_add (1 : ℝ),
    fun ϖ hϖ ↦ ⟨(hWU (hbr ϖ hϖ).1).2, (hbr ϖ hϖ).2⟩⟩

private lemma flameBranch_package {k₀ : ℕ} {θ : ℝ → H3Odd} {β α : ℝ → ℝ} {α₀ ε δ₁ : ℝ}
    {P : H3Odd × ℝ × ℝ → Prop} {Q : ℝ → Prop} (hε : 0 < ε) (hδ₁ : 0 < δ₁)
    (hθ_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Ioo (-ε) ε))
    (hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β (Set.Ioo (-ε) ε))
    (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Set.Ioo (-ε) ε))
    (hθ0 : θ 0 = 0) (hβ0 : β 0 = 1) (hα0 : α 0 = α₀)
    (hθ_hd : HasDerivAt θ (sinMode k₀) 0) (hβ_hd : HasDerivAt β 0 0)
    (hsin : ∀ ϖ : ℝ, sinCoeffOdd k₀ (θ ϖ) = ϖ)
    (hPQ : ∀ ϖ ∈ Set.Ioo (-δ₁) δ₁, P (θ ϖ, β ϖ, α ϖ) ∧ Q ϖ) :
    (∀ N ∈ 𝓝 ((0 : H3Odd), (1 : ℝ), α₀), {p ∈ N | p.1 ≠ 0 ∧ P p}.Infinite) ∧
      ∃ δ > (0 : ℝ),
        ContDiffOn ℝ 1 θ (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 β (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ 1 α (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (θ 0, β 0, α 0) = (0, 1, α₀) ∧ HasDerivAt θ (sinMode k₀) 0 ∧ HasDerivAt β 0 0 ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, sinCoeffOdd k₀ (θ ϖ) = ϖ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → θ ϖ ≠ 0) ∧
        Set.InjOn (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, P (θ ϖ, β ϖ, α ϖ) ∧ Q ϖ) := by
  let δ := min ε δ₁
  have hδ : 0 < δ := lt_min hε hδ₁
  have hsub_ε : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε :=
    fun x hx ↦ ⟨by linarith [hx.1, min_le_left ε δ₁], by linarith [hx.2, min_le_left ε δ₁]⟩
  have hsub_δ₁ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₁) δ₁ :=
    fun x hx ↦ ⟨by linarith [hx.1, min_le_right ε δ₁], by linarith [hx.2, min_le_right ε δ₁]⟩
  have hθ_top := hθ_cd.mono hsub_ε; have hβ_top := hβ_cd.mono hsub_ε
  have hα_top := hα_cd.mono hsub_ε; have hγ_top := hθ_top.prodMk (hβ_top.prodMk hα_top)
  have hinj : Function.Injective θ := fun a b h ↦ by
    have h1 := congrArg (sinCoeffOdd k₀) h; rwa [hsin a, hsin b] at h1
  have hne : ∀ ϖ : ℝ, ϖ ≠ 0 → θ ϖ ≠ 0 := fun ϖ hϖ h0 ↦ hϖ (hinj (h0.trans hθ0.symm))
  refine ⟨?_, δ, hδ, hθ_top.of_le (by simp), hβ_top.of_le (by simp), hα_top.of_le (by simp),
    hγ_top, by rw [hθ0, hβ0, hα0], hθ_hd, hβ_hd, fun ϖ _ ↦ hsin ϖ, fun ϖ _ h ↦ hne ϖ h,
    fun _ _ _ _ heq ↦ hinj (congrArg (Prod.fst : H3Odd × ℝ × ℝ → H3Odd) heq),
    fun ϖ hϖ ↦ hPQ ϖ (hsub_δ₁ hϖ)⟩
  intro N hN
  let γ : ℝ → H3Odd × ℝ × ℝ := fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)
  have hIoo : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hδ, hδ⟩
  have hpre : γ ⁻¹' N ∈ 𝓝 (0 : ℝ) := (hγ_top.continuousOn.continuousAt hIoo).preimage_mem_nhds
    (by simpa [γ, hθ0, hβ0, hα0] using hN)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hIoo hpre)
  let seq : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 2)
  have hseq_inj : Function.Injective (fun n : ℕ ↦ γ (seq n)) := fun m n hmn ↦ by
    have hθ_eq : seq m = seq n := hinj (congrArg (Prod.fst : H3Odd × ℝ × ℝ → H3Odd) hmn)
    have hmul : r * ((n : ℝ) + 2) = r * ((m : ℝ) + 2) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hθ_eq
    have hlin : (m : ℝ) = (n : ℝ) := by linarith [mul_left_cancel₀ hr_pos.ne' hmul]
    exact Nat.cast_injective hlin
  refine Set.infinite_of_injective_forall_mem hseq_inj fun n ↦ ?_
  have hpos : 0 < seq n := div_pos hr_pos (by positivity)
  have hlt : seq n < r := div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨hmem_δ, hmem_N⟩ := hr_sub (by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact ⟨by linarith, hlt⟩)
  exact ⟨hmem_N, hne (seq n) hpos.ne', (hPQ (seq n) (hsub_δ₁ hmem_δ)).1⟩

end NamedBranches

/-! ### 4. Main Existence Theorems, Classical $C^3$ Realization, and Onset Parameters -/

section ExistenceTheorems

/-- Along `(nonlinBranchTheta hk₀, nonlinBranchBeta hk₀, nonlinBranchAlpha hk₀)`, there exists
$\delta > 0$ such that every $\varpi \in (-\delta, \delta)$ realizes a classical $C^3$,
$2\pi$-periodic traveling interface solving both forms of the nonlinear PDE (`1 + α / 2`). -/
theorem nonlinBranch_classical_traveling_curve {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let θ := nonlinBranchTheta hk₀; let β := nonlinBranchBeta hk₀; let α := nonlinBranchAlpha hk₀
    ∃ δ > (0 : ℝ), ∀ ϖ ∈ Set.Ioo (-δ) δ,
      0 < meanCos (θ ϖ) ∧ α ϖ < -3 ∧ nonlinModelMap (α ϖ) (θ ϖ, β ϖ) = 0 ∧
      IsClassicalTravelingInterface (θ ϖ) (β ϖ) ∧
      (∀ σ,
        (let sσ := curveArclengthElem (evalReal (θ ϖ)); let L := curveLength (evalReal (θ ϖ));
         let κ : ℝ → ℝ := fun u ↦ deriv (evalReal (θ ϖ)) u / sσ;
         let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ; let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ;
         -(-β ϖ * Real.cos (evalReal (θ ϖ) σ)) = nonlinNormalVelRHS (α ϖ) (κ σ) (κss σ) ∧
           β ϖ * Real.cos (evalReal (θ ϖ) σ) =
             1 + (α ϖ - 1) * (2 * Real.pi / L) * deriv (evalReal (θ ϖ)) σ +
               (α ϖ) ^ 2 * (α ϖ + 3) * ((2 * Real.pi) ^ 3 / L ^ 3) *
                 deriv (deriv (deriv (evalReal (θ ϖ)))) σ +
               (1 + α ϖ / 2) * κ σ ^ 2 +
               (2 * α ϖ + 5 * (α ϖ) ^ 2 - (α ϖ) ^ 3 / 3) * κ σ ^ 3)) := by
  intro θ β α
  obtain ⟨ε, hε, -, -, hα_cd, -, -, hbr⟩ := flameBranch_core hk₀ contDiffOn_nonlinShiftedOp
    (isCrandallRabinowitzAt_nonlinShiftedOp hk₀)
  have hIoo : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩
  have hα0_lt : α 0 < -3 := by
    change nonlinBranchAlpha hk₀ 0 < -3
    rw [nonlinBranchAlpha_zero hk₀]; exact flameAlpha0_lt_neg_three hk₀
  have hpre : α ⁻¹' Set.Iio (-3 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    (hα_cd.continuousOn.continuousAt hIoo).preimage_mem_nhds (isOpen_Iio.mem_nhds hα0_lt)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hIoo hpre)
  refine ⟨δ, hδ, fun ϖ hϖ ↦ ?_⟩
  obtain ⟨hϖ_ε, hα_neg3⟩ := hδ_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  obtain ⟨hmean, hsol⟩ := hbr ϖ hϖ_ε
  obtain ⟨h1, h2, h3, h4, h5, h6, hpde⟩ :=
    nonlinModel_classical_traveling_curve hmean hα_neg3 hsol
  exact ⟨hmean, hα_neg3, hsol, ⟨h1, h2, h3, h4, h5, h6⟩, hpde⟩

/-- **First Existence Theorem for Nonlinear Traveling Flame Fronts** (`nonlinModelMap`, quadratic
curvature coefficient $1 + \alpha / 2$): for every integer $k_0 \ge 1$, the cubic dispersion
polynomial $q(\alpha) = (\alpha - 1) - \alpha^2(\alpha + 3) k_0^2$ has a unique real root
`flameAlpha0 k₀ < -3` of multiplicity $1$, every neighborhood of $(0, 1, \alpha_0)$ in
$H^3_{\mathrm{odd}} \times \mathbb{R} \times \mathbb{R}$ contains infinitely many non-flat
traveling solutions, and `(nonlinBranchTheta hk₀, nonlinBranchBeta hk₀, nonlinBranchAlpha hk₀)`
forms an injective smooth branch through $(0, 1, \alpha_0)$ tangent to $\sin(k_0 \sigma)$ that
solves `nonlinModelMap` and realizes classical $C^3$ periodic traveling interfaces. -/
theorem first_existence_theorem {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let θ := nonlinBranchTheta hk₀; let β := nonlinBranchBeta hk₀; let α := nonlinBranchAlpha hk₀
    (∃! α₀ : ℝ, flameCubicEval k₀ α₀ = 0) ∧ flameCubicEval k₀ (flameAlpha0 k₀) = 0 ∧
      (flameCubicPoly k₀).rootMultiplicity (flameAlpha0 k₀) = 1 ∧ flameAlpha0 k₀ < -3 ∧
      (∀ N ∈ 𝓝 ((0 : H3Odd), (1 : ℝ), flameAlpha0 k₀),
        {p ∈ N | p.1 ≠ 0 ∧ 0 < meanCos p.1 ∧ p.2.2 < -3 ∧
          nonlinModelMap p.2.2 (p.1, p.2.1) = 0}.Infinite) ∧
      ∃ δ > (0 : ℝ),
        ContDiffOn ℝ 1 θ (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 β (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ 1 α (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (θ 0, β 0, α 0) = (0, 1, flameAlpha0 k₀) ∧
        HasDerivAt θ (sinMode k₀) 0 ∧ HasDerivAt β 0 0 ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, sinCoeffOdd k₀ (θ ϖ) = ϖ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → θ ϖ ≠ 0) ∧
        Set.InjOn (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ,
          (0 < meanCos (θ ϖ) ∧ α ϖ < -3 ∧ nonlinModelMap (α ϖ) (θ ϖ, β ϖ) = 0) ∧
          IsClassicalTravelingInterface (θ ϖ) (β ϖ)) := by
  intro θ β α
  obtain ⟨ε, hε, hθ_cd, hβ_cd, hα_cd, hθ_hd, hβ_hd, -⟩ :=
    flameBranch_core hk₀ contDiffOn_nonlinShiftedOp (isCrandallRabinowitzAt_nonlinShiftedOp hk₀)
  obtain ⟨δ₁, hδ₁, hcl⟩ := nonlinBranch_classical_traveling_curve hk₀
  exact ⟨existsUnique_root_flameCubicEval hk₀, flameCubicEval_flameAlpha0 hk₀,
    rootMultiplicity_flameAlpha0_flameCubicPoly hk₀, flameAlpha0_lt_neg_three hk₀,
    flameBranch_package hε hδ₁ hθ_cd hβ_cd hα_cd (nonlinBranchTheta_zero hk₀)
      (nonlinBranchBeta_zero hk₀) (nonlinBranchAlpha_zero hk₀) hθ_hd hβ_hd
      (sinCoeffOdd_nonlinBranchTheta hk₀)
      fun ϖ hϖ ↦ let ⟨hm, hlt, hs, hif, _⟩ := hcl ϖ hϖ; ⟨⟨hm, hlt, hs⟩, hif⟩⟩

/-- Along `(nonlinRecastBranchTheta hk₀, nonlinRecastBranchBeta hk₀, nonlinRecastBranchAlpha hk₀)`
($1 + \alpha^2 / 2$), there exists $\delta > 0$ such that every $\varpi \in (-\delta, \delta)$
realizes a classical $C^3$, $2\pi$-periodic traveling interface solving the recast nonlinear PDE. -/
theorem nonlinRecastBranch_classical_traveling_curve {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let θ := nonlinRecastBranchTheta hk₀; let β := nonlinRecastBranchBeta hk₀
    let α := nonlinRecastBranchAlpha hk₀
    ∃ δ > (0 : ℝ), ∀ ϖ ∈ Set.Ioo (-δ) δ,
      0 < meanCos (θ ϖ) ∧ α ϖ < -3 ∧ nonlinRecastModelMap (α ϖ) (θ ϖ, β ϖ) = 0 ∧
      IsClassicalTravelingInterface (θ ϖ) (β ϖ) ∧
      (∀ σ,
        (let sσ := curveArclengthElem (evalReal (θ ϖ));
         let κ : ℝ → ℝ := fun u ↦ deriv (evalReal (θ ϖ)) u / sσ;
         let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ; let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ;
         -(-β ϖ * Real.cos (evalReal (θ ϖ) σ)) = nonlinRecastRHS (α ϖ) (κ σ) (κss σ) ∧
           β ϖ * Real.cos (evalReal (θ ϖ) σ) =
             1 + (α ϖ - 1) * (deriv (evalReal (θ ϖ)) σ / sσ) +
               (1 + (α ϖ) ^ 2 / 2) * (deriv (evalReal (θ ϖ)) σ ^ 2 / sσ ^ 2) +
               (2 * α ϖ + 5 * (α ϖ) ^ 2 - (α ϖ) ^ 3 / 3) *
                 (deriv (evalReal (θ ϖ)) σ ^ 3 / sσ ^ 3) +
               (α ϖ) ^ 2 * (α ϖ + 3) * (deriv (deriv (deriv (evalReal (θ ϖ)))) σ / sσ ^ 3))) := by
  intro θ β α
  obtain ⟨ε, hε, -, -, hα_cd, -, -, hbr⟩ := flameBranch_core hk₀ contDiffOn_nonlinRecastShiftedOp
    (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀)
  have hIoo : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩
  have hα0_lt : α 0 < -3 := by
    change nonlinRecastBranchAlpha hk₀ 0 < -3
    rw [nonlinRecastBranchAlpha_zero hk₀]; exact flameAlpha0_lt_neg_three hk₀
  have hpre : α ⁻¹' Set.Iio (-3 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    (hα_cd.continuousOn.continuousAt hIoo).preimage_mem_nhds (isOpen_Iio.mem_nhds hα0_lt)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hIoo hpre)
  refine ⟨δ, hδ, fun ϖ hϖ ↦ ?_⟩
  obtain ⟨hϖ_ε, hα_neg3⟩ := hδ_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  obtain ⟨hmean, hsol⟩ := hbr ϖ hϖ_ε
  obtain ⟨h1, h2, h3, h4, h5, h6, hpde⟩ :=
    nonlinRecastModel_classical_traveling_curve hmean hα_neg3 hsol
  exact ⟨hmean, hα_neg3, hsol, ⟨h1, h2, h3, h4, h5, h6⟩, hpde⟩

/-- **First Existence Theorem (Recast Operator Variant, $1 + \alpha^2 / 2$)**: complete existence,
local neighborhood infinitude, and classical $C^3$ traveling-front realization for
`nonlinRecastModelMap` at every integer wavenumber $k_0 \ge 1$. -/
theorem first_existence_theorem_recast {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let θ := nonlinRecastBranchTheta hk₀; let β := nonlinRecastBranchBeta hk₀
    let α := nonlinRecastBranchAlpha hk₀
    (∃! α₀ : ℝ, flameCubicEval k₀ α₀ = 0) ∧ flameCubicEval k₀ (flameAlpha0 k₀) = 0 ∧
      (flameCubicPoly k₀).rootMultiplicity (flameAlpha0 k₀) = 1 ∧ flameAlpha0 k₀ < -3 ∧
      (∀ N ∈ 𝓝 ((0 : H3Odd), (1 : ℝ), flameAlpha0 k₀),
        {p ∈ N | p.1 ≠ 0 ∧ 0 < meanCos p.1 ∧ p.2.2 < -3 ∧
          nonlinRecastModelMap p.2.2 (p.1, p.2.1) = 0}.Infinite) ∧
      ∃ δ > (0 : ℝ),
        ContDiffOn ℝ 1 θ (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 β (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ 1 α (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (θ 0, β 0, α 0) = (0, 1, flameAlpha0 k₀) ∧
        HasDerivAt θ (sinMode k₀) 0 ∧ HasDerivAt β 0 0 ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, sinCoeffOdd k₀ (θ ϖ) = ϖ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → θ ϖ ≠ 0) ∧
        Set.InjOn (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ,
          (0 < meanCos (θ ϖ) ∧ α ϖ < -3 ∧ nonlinRecastModelMap (α ϖ) (θ ϖ, β ϖ) = 0) ∧
          IsClassicalTravelingInterface (θ ϖ) (β ϖ)) := by
  intro θ β α
  obtain ⟨ε, hε, hθ_cd, hβ_cd, hα_cd, hθ_hd, hβ_hd, -⟩ := flameBranch_core hk₀
    contDiffOn_nonlinRecastShiftedOp (isCrandallRabinowitzAt_nonlinRecastShiftedOp hk₀)
  obtain ⟨δ₁, hδ₁, hcl⟩ := nonlinRecastBranch_classical_traveling_curve hk₀
  exact ⟨existsUnique_root_flameCubicEval hk₀, flameCubicEval_flameAlpha0 hk₀,
    rootMultiplicity_flameAlpha0_flameCubicPoly hk₀, flameAlpha0_lt_neg_three hk₀,
    flameBranch_package hε hδ₁ hθ_cd hβ_cd hα_cd (nonlinRecastBranchTheta_zero hk₀)
      (nonlinRecastBranchBeta_zero hk₀) (nonlinRecastBranchAlpha_zero hk₀) hθ_hd hβ_hd
      (sinCoeffOdd_nonlinRecastBranchTheta hk₀)
      fun ϖ hϖ ↦ let ⟨hm, hlt, hs, hif, _⟩ := hcl ϖ hϖ; ⟨⟨hm, hlt, hs⟩, hif⟩⟩

/-- Along `(linBranchTheta hk₀, linBranchBeta hk₀, linBranchAlpha hk₀)`, there exists $\delta > 0$
such that every $\varpi \in (-\delta, \delta)$ realizes a classical $C^3$, $2\pi$-periodic
traveling interface solving both forms of the linear PDE pointwise on $\mathbb{R}$. -/
theorem linBranch_classical_traveling_curve {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let θ := linBranchTheta hk₀; let β := linBranchBeta hk₀; let α := linBranchAlpha hk₀
    ∃ δ > (0 : ℝ), ∀ ϖ ∈ Set.Ioo (-δ) δ,
      0 < meanCos (θ ϖ) ∧ linModelMap (α ϖ) (θ ϖ, β ϖ) = 0 ∧
      IsClassicalTravelingInterface (θ ϖ) (β ϖ) ∧
      (∀ σ,
        (let sσ := curveArclengthElem (evalReal (θ ϖ)); let L := curveLength (evalReal (θ ϖ));
         let κ : ℝ → ℝ := fun u ↦ deriv (evalReal (θ ϖ)) u / sσ;
         let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ; let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ;
         -(-β ϖ * Real.cos (evalReal (θ ϖ) σ)) = linNormalVelRHS (α ϖ) (κ σ) (κss σ) ∧
           β ϖ * Real.cos (evalReal (θ ϖ) σ) =
             1 + (α ϖ - 1) * (2 * Real.pi / L) * deriv (evalReal (θ ϖ)) σ +
               4 * ((2 * Real.pi) ^ 3 / L ^ 3) * deriv (deriv (deriv (evalReal (θ ϖ)))) σ)) := by
  intro θ β α
  obtain ⟨δ, hδ, -, -, -, -, -, hbr⟩ := flameBranch_core hk₀ contDiffOn_linShiftedOp
    (isCrandallRabinowitzAt_linShiftedOp hk₀)
  refine ⟨δ, hδ, fun ϖ hϖ ↦ ?_⟩
  obtain ⟨hmean, hsol⟩ := hbr ϖ hϖ
  obtain ⟨h1, h2, h3, h4, h5, h6, hpde⟩ := linModel_classical_traveling_curve hmean hsol
  exact ⟨hmean, hsol, ⟨h1, h2, h3, h4, h5, h6⟩, hpde⟩

/-- **Second Existence Theorem for Linear Traveling Flame Fronts** (`linModelMap`): for every
integer $k_0 \ge 1$ with $\alpha_1 = 4 k_0^2 + 1$, every neighborhood of $(0, 1, \alpha_1)$ in
$H^3_{\mathrm{odd}} \times \mathbb{R} \times \mathbb{R}$ contains infinitely many non-flat
traveling solutions, and `(linBranchTheta hk₀, linBranchBeta hk₀, linBranchAlpha hk₀)` forms an
injective smooth branch through $(0, 1, \alpha_1)$ tangent to $\sin(k_0 \sigma)$ that solves
`linModelMap` and realizes classical $C^3$ periodic traveling interfaces. -/
theorem second_existence_theorem {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let α₁ : ℝ := 4 * (k₀ : ℝ) ^ 2 + 1
    let θ := linBranchTheta hk₀; let β := linBranchBeta hk₀; let α := linBranchAlpha hk₀
    (∀ N ∈ 𝓝 ((0 : H3Odd), (1 : ℝ), α₁),
      {p ∈ N | p.1 ≠ 0 ∧ 0 < meanCos p.1 ∧ linModelMap p.2.2 (p.1, p.2.1) = 0}.Infinite) ∧
      ∃ δ > (0 : ℝ),
        ContDiffOn ℝ 1 θ (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 β (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ 1 α (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (θ 0, β 0, α 0) = (0, 1, α₁) ∧ HasDerivAt θ (sinMode k₀) 0 ∧ HasDerivAt β 0 0 ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, sinCoeffOdd k₀ (θ ϖ) = ϖ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → θ ϖ ≠ 0) ∧
        Set.InjOn (fun ϖ ↦ (θ ϖ, β ϖ, α ϖ)) (Set.Ioo (-δ) δ) ∧
        (∀ ϖ ∈ Set.Ioo (-δ) δ,
          (0 < meanCos (θ ϖ) ∧ linModelMap (α ϖ) (θ ϖ, β ϖ) = 0) ∧
          IsClassicalTravelingInterface (θ ϖ) (β ϖ)) := by
  intro α₁ θ β α
  obtain ⟨δ, hδ, hθ_cd, hβ_cd, hα_cd, hθ_hd, hβ_hd, hbr⟩ := flameBranch_core hk₀
    contDiffOn_linShiftedOp (isCrandallRabinowitzAt_linShiftedOp hk₀)
  exact flameBranch_package hδ hδ hθ_cd hβ_cd hα_cd (linBranchTheta_zero hk₀)
    (linBranchBeta_zero hk₀) (linBranchAlpha_zero hk₀) hθ_hd hβ_hd (sinCoeffOdd_linBranchTheta hk₀)
    fun ϖ hϖ ↦
      let ⟨hm, hs⟩ := hbr ϖ hϖ
      let ⟨h1, h2, h3, h4, h5, h6, _⟩ := linModel_classical_traveling_curve hm hs
      ⟨⟨hm, hs⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Concrete onset parameters at wavenumbers $k_0 = 1, 2, 3$: the linear branches bifurcate from
$\alpha_1 = 5, 17, 37$ with flat onset length $2\pi$, and the nonlinear branches bifurcate from the
localized roots `flameAlpha0 1`, `flameAlpha0 2`, `flameAlpha0 3`. -/
theorem section4_bifurcation_onset_parameters :
    linBranchAlpha (by decide : 1 ≤ 1) 0 = 5 ∧ linBranchAlpha (by decide : 1 ≤ 2) 0 = 17 ∧
      linBranchAlpha (by decide : 1 ≤ 3) 0 = 37 ∧
      curveLength (evalReal (linBranchTheta (by decide : 1 ≤ 1) 0)) = 2 * Real.pi ∧
      nonlinBranchAlpha (by decide : 1 ≤ 1) 0 ∈ Set.Ioo (-3.384) (-3.382) ∧
      nonlinBranchAlpha (by decide : 1 ≤ 2) 0 ∈ Set.Ioo (-3.107) (-3.106) ∧
      nonlinBranchAlpha (by decide : 1 ≤ 3) 0 ∈ Set.Ioo (-3.049) (-3.048) := by
  have hev0 : (evalReal (0 : H3Odd) : ℝ → ℝ) = 0 := by rw [map_zero]; rfl
  refine ⟨by norm_num [linBranchAlpha_zero], by norm_num [linBranchAlpha_zero],
    by norm_num [linBranchAlpha_zero], ?_, ?_, ?_, ?_⟩
  · rw [linBranchTheta_zero, hev0, flatState_curveLength]
  · simpa using flameAlpha0_one_mem_Ioo
  · simpa using flameAlpha0_two_mem_Ioo
  · simpa using flameAlpha0_three_mem_Ioo

end ExistenceTheorems

end Papers.arxiv_2507_20918
end
