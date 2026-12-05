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
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bifurcation from a Simple Eigenvalue in the State-First Convention

Formalizes the Crandall–Rabinowitz bifurcation theorem from a simple eigenvalue as stated in
Section 3 (`\label{Crandall-Rabinowitz}`, citing Kielhöfer 2004, Theorem I.5.1) of Sultan Aitzhan,
Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

Whereas `PaperLib.Analysis.Bifurcation.CrandallRabinowitz` orders product domains as
$\mathbb{R} \times E$ (parameter first, state second), the source paper formulates operators in
the state-first convention $F : X \times \mathbb{R} \to Z$ with partial Fréchet derivative
$F_u(x, \lambda) \in \mathcal{L}(X, Z)$ and mixed derivative $F_{u\lambda}(0, \lambda_0) v_0$.
This module defines `partialFDerivU`, establishes its exact bridge to `spatialFDeriv` under
coordinate swapping and its symmetric second-derivative formulas, and proves the full
state-first Crandall–Rabinowitz bifurcation theorems (`crandall_rabinowitz_bifurcation_smooth` and
`crandall_rabinowitz_bifurcation`) together with a concrete planar transcritical benchmark on
`EuclideanSpace ℝ (Fin 2)`.

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **State-first partial Fréchet derivative and mixed-derivative formulas**:
  - `partialFDerivU`, `partialFDerivU_def`, `partialFDerivU_comp_swap`, `partialFDerivU_swap`,
    `partialFDerivU_eventuallyEq_spatialFDeriv_swap`, `deriv_partialFDerivU_swap`,
    `deriv_partialFDerivU_apply_eq_fderiv_fderiv`,
    `deriv_partialFDerivU_apply_eq_fderiv_fderiv_symm`.
- **Simple-eigenvalue verification and Crandall–Rabinowitz bifurcation theorems**:
  - `isCrandallRabinowitzAt_swap_of_hypotheses`,
    `crandall_rabinowitz_bifurcation_smooth`,
    `crandall_rabinowitz_bifurcation`.
- **Planar non-vacuity witness**:
  - `planarStateFirstTranscriticalMap`,
    `exists_branch_planarStateFirstTranscriticalMap`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 3 (`\label{existenceSection}`), `\label{Crandall-Rabinowitz}` and conditions
    `\label{CRcond1}`–`\label{CRcond4}` (lines 239–253):
    `partialFDerivU`, `deriv_partialFDerivU_apply_eq_fderiv_fderiv`,
    `isCrandallRabinowitzAt_swap_of_hypotheses`, `crandall_rabinowitz_bifurcation_smooth`,
    `crandall_rabinowitz_bifurcation`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2507_20918

/-! ### 1. State-first partial Fréchet derivative and mixed-derivative identities -/

section PartialDerivative
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial Fréchet derivative $F_u(x, \lambda) \in \mathcal{L}(X, Z)$ of an operator
$F : X \times \mathbb{R} \to Z$ with respect to the first (state) argument $u \in X$ at
$(x, \lambda)$. -/
@[expose]
noncomputable def partialFDerivU (F : X × ℝ → Z) (x : X) (lam : ℝ) : X →L[ℝ] Z :=
  fderiv ℝ (fun u ↦ F (u, lam)) x

/-- Defining formula for `partialFDerivU`. -/
theorem partialFDerivU_def (F : X × ℝ → Z) (x : X) (lam : ℝ) :
    partialFDerivU F x lam = fderiv ℝ (fun u ↦ F (u, lam)) x :=
  rfl

/-- Evaluating `partialFDerivU` on a coordinate-swapped parameter-first operator
$G \circ \mathrm{swap}$ differentiates the slice $u \mapsto G(\lambda, u)$. -/
@[simp, grind =]
theorem partialFDerivU_comp_swap (G : ℝ × X → Z) (x : X) (lam : ℝ) :
    partialFDerivU (G ∘ Prod.swap) x lam = fderiv ℝ (fun u ↦ G (lam, u)) x :=
  rfl

/-- When $F : X \times \mathbb{R} \to Z$ is differentiable at $(x, \lambda)$, `partialFDerivU`
agrees with `spatialFDeriv` of the coordinate-swapped map $F \circ \mathrm{swap}$ at
$(\lambda, x)$. -/
theorem partialFDerivU_swap {F : X × ℝ → Z} {x : X} {lam : ℝ}
    (hF : DifferentiableAt ℝ F (x, lam)) :
    partialFDerivU F x lam = spatialFDeriv (𝕜 := ℝ) (F ∘ Prod.swap) x lam := by
  let e : (ℝ × X) ≃L[ℝ] X × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ X
  have he : (F ∘ Prod.swap) = F ∘ e := rfl
  have hFe : DifferentiableAt ℝ (F ∘ Prod.swap) (lam, x) := by
    rw [he]
    exact hF.comp (lam, x) e.differentiableAt
  simpa [partialFDerivU_def, Function.comp_def] using fderiv_timeSlice hFe

/-- If $F : X \times \mathbb{R} \to Z$ is $C^1$ at $(x_0, \lambda_0)$, then the parameter family
$\lambda \mapsto F_u(x_0, \lambda)$ agrees near $\lambda_0$ with
$\lambda \mapsto \mathrm{spatialFDeriv}(F \circ \mathrm{swap}, x_0, \lambda)$. -/
theorem partialFDerivU_eventuallyEq_spatialFDeriv_swap {F : X × ℝ → Z} {x₀ : X} {lam₀ : ℝ}
    (hF : ContDiffAt ℝ 1 F (x₀, lam₀)) :
    partialFDerivU F x₀ =ᶠ[𝓝 lam₀] spatialFDeriv (𝕜 := ℝ) (F ∘ Prod.swap) x₀ := by
  have hev : ∀ᶠ p in 𝓝 (x₀, lam₀), ContDiffAt ℝ 1 F p := hF.eventually (by simp)
  have hslice : ContinuousAt (fun lam : ℝ ↦ (x₀, lam)) lam₀ :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hslice.eventually hev] with lam hlam
  exact partialFDerivU_swap (hlam.differentiableAt one_ne_zero)

/-- For $F$ of class $C^1$ at $(x_0, \lambda_0)$, the parameter derivative of `partialFDerivU F x₀`
at $\lambda_0$ equals that of `spatialFDeriv (F ∘ Prod.swap) x₀`. -/
theorem deriv_partialFDerivU_swap {F : X × ℝ → Z} {x₀ : X} {lam₀ : ℝ}
    (hF : ContDiffAt ℝ 1 F (x₀, lam₀)) :
    _root_.deriv (partialFDerivU F x₀) lam₀ =
      _root_.deriv (spatialFDeriv (𝕜 := ℝ) (F ∘ Prod.swap) x₀) lam₀ :=
  (partialFDerivU_eventuallyEq_spatialFDeriv_swap hF).deriv_eq

/-- Mixed partial derivative identification: for $F : X \times \mathbb{R} \to Z$ of class $C^2$ at
$(x_0, \lambda_0)$ and any $v \in X$,
$(\partial_\lambda F_u(x_0, \lambda_0)) v = D^2 F(x_0, \lambda_0)((0, 1), (v, 0))$. -/
theorem deriv_partialFDerivU_apply_eq_fderiv_fderiv {F : X × ℝ → Z} {x₀ : X} {lam₀ : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, lam₀)) (v : X) :
    (_root_.deriv (partialFDerivU F x₀) lam₀) v =
      fderiv ℝ (fderiv ℝ F) (x₀, lam₀) (0, 1) (v, 0) := by
  let e : (ℝ × X) ≃L[ℝ] X × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ X
  have he_eq : (F ∘ Prod.swap) = F ∘ (e : ℝ × X →L[ℝ] X × ℝ) := rfl
  have he_cd : ContDiffAt ℝ 2 (e : ℝ × X →L[ℝ] X × ℝ) (lam₀, x₀) :=
    (e.toContinuousLinearMap.contDiff (𝕜 := ℝ)).contDiffAt
  have hFe : ContDiffAt ℝ 2 (F ∘ Prod.swap) (lam₀, x₀) := by
    rw [he_eq]
    exact hF.comp (lam₀, x₀) he_cd
  have hF' : ContDiffAt ℝ 2 F ((e : ℝ × X →L[ℝ] X × ℝ) (lam₀, x₀)) := hF
  rw [deriv_partialFDerivU_swap (hF.of_le one_le_two),
    Bifurcation.deriv_spatialFDeriv_apply_eq_fderiv_fderiv hFe v, he_eq,
    TauCeti.fderiv_fderiv_comp_apply hF' he_cd (1, 0) (0, v)]
  have he2 : fderiv ℝ (fderiv ℝ (e : ℝ × X →L[ℝ] X × ℝ)) (lam₀, x₀) = 0 := by
    rw [show fderiv ℝ (e : ℝ × X →L[ℝ] X × ℝ) = fun _ ↦ (e : ℝ × X →L[ℝ] X × ℝ) from
      funext fun _ ↦ e.toContinuousLinearMap.fderiv, fderiv_const_apply]
  rw [he2, e.toContinuousLinearMap.fderiv]
  simp [e]

/-- Symmetric mixed partial derivative identification: for $F : X \times \mathbb{R} \to Z$ of class
$C^2$ at $(x_0, \lambda_0)$ and any $v \in X$,
$(\partial_\lambda F_u(x_0, \lambda_0)) v = D^2 F(x_0, \lambda_0)((v, 0), (0, 1))$. -/
theorem deriv_partialFDerivU_apply_eq_fderiv_fderiv_symm {F : X × ℝ → Z} {x₀ : X} {lam₀ : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, lam₀)) (v : X) :
    (_root_.deriv (partialFDerivU F x₀) lam₀) v =
      fderiv ℝ (fderiv ℝ F) (x₀, lam₀) (v, 0) (0, 1) := by
  rw [deriv_partialFDerivU_apply_eq_fderiv_fderiv hF v]
  exact hF.isSymmSndFDerivAt (by simp) (0, 1) (v, 0)

/-- Bridge from the state-first Fredholm index-zero and simple-eigenvalue hypotheses on
$F : X \times \mathbb{R} \to Z$ to `Bifurcation.IsCrandallRabinowitzAt (F ∘ Prod.swap) lam₀ v₀`. -/
theorem isCrandallRabinowitzAt_swap_of_hypotheses (F : X × ℝ → Z) {U : Set X} {V : Set ℝ}
    {lam₀ : ℝ} {v₀ : X}
    (hCR1 : ∀ lam : ℝ, F (0, lam) = 0)
    (hCR2_fred : (partialFDerivU F 0 lam₀).IsFredholm)
    (hCR2_ind : (partialFDerivU F 0 lam₀).index = 0)
    (hU : IsOpen U) (h0U : (0 : X) ∈ U) (hV : IsOpen V) (hlamV : lam₀ ∈ V)
    (hCR3 : ContDiffOn ℝ 2 F (U ×ˢ V))
    (hCR4_ker : (partialFDerivU F 0 lam₀).ker = Submodule.span ℝ {v₀})
    (hCR4_trans : (_root_.deriv (partialFDerivU F 0) lam₀) v₀ ∉
      (partialFDerivU F 0 lam₀).range) :
    Bifurcation.IsCrandallRabinowitzAt (F ∘ Prod.swap) lam₀ v₀ := by
  let L₀ : X →L[ℝ] Z := partialFDerivU F 0 lam₀
  have hv₀ : v₀ ≠ 0 := by
    rintro rfl
    exact hCR4_trans (by simp)
  have hF_at2 : ContDiffAt ℝ 2 F (0, lam₀) :=
    hCR3.contDiffAt ((hU.prod hV).mem_nhds ⟨h0U, hlamV⟩)
  let e : (ℝ × X) ≃L[ℝ] X × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ X
  have hFe_at2 : ContDiffAt ℝ 2 (F ∘ Prod.swap) (lam₀, 0) :=
    hF_at2.comp (lam₀, 0) (e.toContinuousLinearMap.contDiff (𝕜 := ℝ)).contDiffAt
  have hsp_eq : spatialFDeriv (𝕜 := ℝ) (F ∘ Prod.swap) 0 lam₀ = L₀ :=
    (partialFDerivU_swap ((hF_at2.of_le one_le_two).differentiableAt one_ne_zero)).symm
  have hd_eq : _root_.deriv (spatialFDeriv (𝕜 := ℝ) (F ∘ Prod.swap) 0) lam₀ =
      _root_.deriv (partialFDerivU F 0) lam₀ :=
    (deriv_partialFDerivU_swap (hF_at2.of_le one_le_two)).symm
  have hrk_ker : Module.rank ℝ L₀.ker = 1 := by
    rw [show L₀.ker = Submodule.span ℝ {v₀} from hCR4_ker]
    refine rank_eq_one ⟨v₀, Submodule.mem_span_singleton_self v₀⟩
      (fun h0 ↦ hv₀ (congrArg Subtype.val h0)) fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c, rfl⟩
  have hfin_ker : Module.finrank ℝ L₀.ker = 1 :=
    Module.finrank_eq_of_rank_eq (n := 1) (by simpa using hrk_ker)
  have hfin_coker_inst : FiniteDimensional ℝ (Z ⧸ L₀.range) := hCR2_fred.finite_coker
  have hfin_coker : Module.finrank ℝ (Z ⧸ L₀.range) = 1 := by
    have hind : L₀.index = 0 := hCR2_ind
    rw [ContinuousLinearMap.index_eq_finrank_sub] at hind
    change (Module.finrank ℝ L₀.ker : ℤ) - (Module.finrank ℝ (Z ⧸ L₀.range) : ℤ) = 0 at hind
    rw [hfin_ker] at hind
    omega
  have hrk_coker : Module.rank ℝ (Z ⧸ L₀.range) = 1 := by
    rw [← Module.finrank_eq_rank ℝ (Z ⧸ L₀.range), hfin_coker]
    simp
  refine ⟨hFe_at2, Filter.Eventually.of_forall fun lam ↦ hCR1 lam, hv₀, ?_, ?_, ?_, ?_⟩
  · rw [hsp_eq]; exact hCR4_ker
  · rw [hsp_eq]; exact hCR2_fred.isClosed_range
  · rw [hsp_eq]; exact hrk_coker
  · rw [hd_eq, hsp_eq]; exact hCR4_trans

end PartialDerivative

/-! ### 2. Crandall–Rabinowitz bifurcation theorem in the state-first convention -/

section BifurcationTheorem
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Higher-regularity ($C^k$, $1 \le k$) Crandall–Rabinowitz bifurcation theorem in the state-first
convention $F : X \times \mathbb{R} \to Z$: if $F \in C^{k+1}(U \times V, Z)$ vanishes along
$(0, \lambda)$, $F_u(0, \lambda_0)$ is Fredholm of index $0$ with kernel spanned by $v_0$, and
$(\partial_\lambda F_u(0, \lambda_0)) v_0 \notin \mathrm{ran}\, F_u(0, \lambda_0)$, then there is
an injective nontrivial $C^k$ solution curve $\varpi \mapsto (x(\varpi), \lambda(\varpi))$ through
$(0, \lambda_0)$ tangent to $v_0$ at $\varpi = 0$. -/
theorem crandall_rabinowitz_bifurcation_smooth (F : X × ℝ → Z) {U : Set X} {V : Set ℝ}
    {lam₀ : ℝ} {v₀ : X} {k : ℕ∞} (hk : 1 ≤ k)
    (hCR1 : ∀ lam : ℝ, F (0, lam) = 0)
    (hCR2_fred : (partialFDerivU F 0 lam₀).IsFredholm)
    (hCR2_ind : (partialFDerivU F 0 lam₀).index = 0)
    (hU : IsOpen U) (h0U : (0 : X) ∈ U) (hV : IsOpen V) (hlamV : lam₀ ∈ V)
    (hCR3 : ContDiffOn ℝ (k + 1 : ℕ∞) F (U ×ˢ V))
    (hCR4_ker : (partialFDerivU F 0 lam₀).ker = Submodule.span ℝ {v₀})
    (hCR4_trans : (_root_.deriv (partialFDerivU F 0) lam₀) v₀ ∉
      (partialFDerivU F 0 lam₀).range) :
    ∃ (xCurve : ℝ → X) (lamCurve : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧
      ContDiffOn ℝ k xCurve (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ k lamCurve (Set.Ioo (-δ) δ) ∧
      xCurve 0 = 0 ∧
      lamCurve 0 = lam₀ ∧
      HasDerivAt xCurve v₀ 0 ∧
      (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → xCurve ϖ ≠ 0) ∧
      Set.InjOn (fun ϖ ↦ (xCurve ϖ, lamCurve ϖ)) (Set.Ioo (-δ) δ) ∧
      (∀ ϖ ∈ Set.Ioo (-δ) δ, (xCurve ϖ, lamCurve ϖ) ∈ U ×ˢ V ∧ F (xCurve ϖ, lamCurve ϖ) = 0) := by
  have hk2 : (2 : ℕ∞ω) ≤ (k + 1 : ℕ∞) :=
    WithTop.coe_le_coe.mpr (add_le_add_left hk 1)
  have hCR_at : Bifurcation.IsCrandallRabinowitzAt (F ∘ Prod.swap) lam₀ v₀ :=
    isCrandallRabinowitzAt_swap_of_hypotheses F hCR1 hCR2_fred hCR2_ind hU h0U hV hlamV
      (hCR3.of_le hk2) hCR4_ker hCR4_trans
  let Ω : Set (ℝ × X) := V ×ˢ U
  have hΩ : IsOpen Ω := hV.prod hU
  have hmemΩ : (lam₀, (0 : X)) ∈ Ω := ⟨hlamV, h0U⟩
  let e : (ℝ × X) ≃L[ℝ] X × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ X
  have hF_swap : ContDiffOn ℝ (k + 1 : ℕ∞) (F ∘ Prod.swap) Ω :=
    hCR3.comp e.toContinuousLinearMap.contDiff.contDiffOn fun ⟨_, _⟩ ⟨hv, hu⟩ ↦ ⟨hu, hv⟩
  obtain ⟨Z₀, hZ₀_cl, hZ₀_compl⟩ :=
    Bifurcation.exists_isClosed_isCompl_span_singleton hCR_at.ne_zero
  let lamCurve :=
    Bifurcation.crandallRabinowitzParam hΩ hmemΩ hk hF_swap hCR_at hZ₀_cl hZ₀_compl
  let xCurve :=
    Bifurcation.crandallRabinowitzState hΩ hmemΩ hk hF_swap hCR_at hZ₀_cl hZ₀_compl
  obtain ⟨δ, hδ, W, -, -, hWΩ, hlam_cd, -, -, hx_cd, hx_hd, -, hx_ne, hbr, -⟩ :=
    Bifurcation.exists_crandallRabinowitz_open_nhds hΩ hmemΩ hk hF_swap hCR_at hZ₀_cl hZ₀_compl
  refine ⟨xCurve, lamCurve, δ, hδ, hx_cd, hlam_cd,
    Bifurcation.crandallRabinowitzState_zero hΩ hmemΩ hk hF_swap hCR_at hZ₀_cl hZ₀_compl,
    Bifurcation.crandallRabinowitzParam_zero hΩ hmemΩ hk hF_swap hCR_at hZ₀_cl hZ₀_compl,
    hx_hd, hx_ne, ?_, fun ϖ hϖ ↦ ?_⟩
  · intro ϖ₁ _ ϖ₂ _ heq
    have hx_eq : xCurve ϖ₁ = xCurve ϖ₂ := congrArg Prod.fst heq
    have hdual := congrArg
      (Bifurcation.crandallRabinowitzDomDual hCR_at.ne_zero hZ₀_cl hZ₀_compl) hx_eq
    simpa [xCurve] using hdual
  · obtain ⟨hmemW, hzero⟩ := hbr ϖ hϖ
    obtain ⟨hmemV, hmemU⟩ := hWΩ hmemW
    exact ⟨⟨hmemU, hmemV⟩, hzero⟩

/-- **Crandall–Rabinowitz bifurcation from a simple eigenvalue** (state-first convention
$F : X \times \mathbb{R} \to Z$): suppose $X$ and $Z$ are real Banach spaces and
$F : X \times \mathbb{R} \to Z$ satisfies:
1. $F(0, \lambda) = 0$ for all $\lambda \in \mathbb{R}$;
2. $F_u(0, \lambda_0)$ is a Fredholm operator of index $0$;
3. $F \in C^2(U \times V, Z)$ on open neighborhoods $U \ni 0$ in $X$ and $V \ni \lambda_0$ in
   $\mathbb{R}$;
4. $\ker F_u(0, \lambda_0) = \mathrm{span}_{\mathbb{R}}\{v_0\}$ and
   $(\partial_\lambda F_u(0, \lambda_0)) v_0 \notin \mathrm{ran}\, F_u(0, \lambda_0)$.

Then there exists a nontrivial $C^1$ curve $\varpi \mapsto (x(\varpi), \lambda(\varpi))$ on
$(-\delta, \delta)$ ($\delta > 0$) passing through $(0, \lambda_0)$ at $\varpi = 0$ with
$x'(0) = v_0$, $x(\varpi) \ne 0$ for $\varpi \ne 0$, injectivity on $(-\delta, \delta)$, and
$F(x(\varpi), \lambda(\varpi)) = 0$ for all $\varpi \in (-\delta, \delta)$. -/
theorem crandall_rabinowitz_bifurcation (F : X × ℝ → Z) {U : Set X} {V : Set ℝ}
    {lam₀ : ℝ} {v₀ : X}
    (hCR1 : ∀ lam : ℝ, F (0, lam) = 0)
    (hCR2_fred : (partialFDerivU F 0 lam₀).IsFredholm)
    (hCR2_ind : (partialFDerivU F 0 lam₀).index = 0)
    (hU : IsOpen U) (h0U : (0 : X) ∈ U) (hV : IsOpen V) (hlamV : lam₀ ∈ V)
    (hCR3 : ContDiffOn ℝ 2 F (U ×ˢ V))
    (hCR4_ker : (partialFDerivU F 0 lam₀).ker = Submodule.span ℝ {v₀})
    (hCR4_trans : (_root_.deriv (partialFDerivU F 0) lam₀) v₀ ∉
      (partialFDerivU F 0 lam₀).range) :
    ∃ (xCurve : ℝ → X) (lamCurve : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧
      ContDiffOn ℝ 1 xCurve (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1 lamCurve (Set.Ioo (-δ) δ) ∧
      xCurve 0 = 0 ∧
      lamCurve 0 = lam₀ ∧
      HasDerivAt xCurve v₀ 0 ∧
      (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → xCurve ϖ ≠ 0) ∧
      Set.InjOn (fun ϖ ↦ (xCurve ϖ, lamCurve ϖ)) (Set.Ioo (-δ) δ) ∧
      (∀ ϖ ∈ Set.Ioo (-δ) δ, (xCurve ϖ, lamCurve ϖ) ∈ U ×ˢ V ∧ F (xCurve ϖ, lamCurve ϖ) = 0) :=
  have h2 : (((1 : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = 2 := rfl
  crandall_rabinowitz_bifurcation_smooth F (k := 1) le_rfl hCR1 hCR2_fred hCR2_ind
    hU h0U hV hlamV (h2 ▸ hCR3) hCR4_ker hCR4_trans

end BifurcationTheorem

/-! ### 3. Concrete planar benchmark witness -/

section PlanarBenchmark

/-- State-first planar transcritical operator
$F(x, \lambda) = (\lambda x_0 - x_0^2) e_0 + x_1 e_1$ on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def planarStateFirstTranscriticalMap
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Bifurcation.planarTranscriticalMap p.swap

/-- Defining formula for `planarStateFirstTranscriticalMap`. -/
theorem planarStateFirstTranscriticalMap_def (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planarStateFirstTranscriticalMap p = Bifurcation.planarTranscriticalMap p.swap := by
  rfl

/-- Concrete instantiation of `crandall_rabinowitz_bifurcation` on `EuclideanSpace ℝ (Fin 2)`,
certifying joint satisfiability of all hypotheses and producing a nontrivial $C^1$ bifurcating
curve tangent to $e_0$ at $(0, 0)$. -/
theorem exists_branch_planarStateFirstTranscriticalMap :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ∃ (xCurve : ℝ → EuclideanSpace ℝ (Fin 2)) (lamCurve : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧
      ContDiffOn ℝ 1 xCurve (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1 lamCurve (Set.Ioo (-δ) δ) ∧
      xCurve 0 = 0 ∧
      lamCurve 0 = 0 ∧
      HasDerivAt xCurve e₀ 0 ∧
      (∀ ϖ ∈ Set.Ioo (-δ) δ, ϖ ≠ 0 → xCurve ϖ ≠ 0) ∧
      Set.InjOn (fun ϖ ↦ (xCurve ϖ, lamCurve ϖ)) (Set.Ioo (-δ) δ) ∧
      (∀ ϖ ∈ Set.Ioo (-δ) δ,
        planarStateFirstTranscriticalMap (xCurve ϖ, lamCurve ϖ) = 0) := by
  intro e₀
  have hCR := Bifurcation.isCrandallRabinowitzAt_planarTranscriticalMap
  let sw : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hcont : ContDiff ℝ (⊤ : ℕ∞ω) planarStateFirstTranscriticalMap :=
    Bifurcation.contDiff_planarTranscriticalMap.comp sw.toContinuousLinearMap.contDiff
  have hswap_id : planarStateFirstTranscriticalMap ∘ Prod.swap =
      Bifurcation.planarTranscriticalMap := rfl
  have hsp : partialFDerivU planarStateFirstTranscriticalMap 0 0 =
      spatialFDeriv (𝕜 := ℝ) Bifurcation.planarTranscriticalMap 0 0 := by
    rw [partialFDerivU_swap (hcont.differentiable (by simp) (0, 0)), hswap_id]
  have hd : _root_.deriv (partialFDerivU planarStateFirstTranscriticalMap 0) 0 =
      _root_.deriv (spatialFDeriv (𝕜 := ℝ) Bifurcation.planarTranscriticalMap 0) 0 := by
    rw [deriv_partialFDerivU_swap (hcont.contDiffAt.of_le le_top), hswap_id]
  obtain ⟨xCurve, lamCurve, δ, hδ, hx, hlam, hx0, hlam0, hxd, hne, hinj, hsol⟩ :=
    crandall_rabinowitz_bifurcation planarStateFirstTranscriticalMap (U := Set.univ) (V := Set.univ)
      (lam₀ := 0) (v₀ := e₀)
      (fun lam ↦ by simp [planarStateFirstTranscriticalMap_def])
      (hsp ▸ hCR.isFredholm)
      (hsp ▸ hCR.index_eq_zero)
      isOpen_univ (mem_univ 0) isOpen_univ (mem_univ 0)
      (hcont.contDiffOn.of_le le_top)
      (hsp ▸ hCR.ker_eq)
      (by rw [hd, hsp]; exact hCR.transversal)
  exact ⟨xCurve, lamCurve, δ, hδ, hx, hlam, hx0, hlam0, hxd, hne, hinj, fun ϖ hϖ ↦ (hsol ϖ hϖ).2⟩

end PlanarBenchmark

end Papers.arxiv_2507_20918
end
