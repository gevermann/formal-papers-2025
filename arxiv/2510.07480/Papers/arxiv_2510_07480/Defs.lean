module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.GaussianInversion
public import TauCeti.Analysis.Distribution.TestFunction.Lp
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Core Operator Definitions for Projection Pair Range Conditions (`arxiv-2510.07480`)

Shared canonical operator structures, domains, and predicates for
*Determination of Range Conditions for General Projection Pair Operators* (`arXiv:2510.07480v1`),
strictly isolated inside `namespace Papers.arxiv_2510_07480`.
-/

public section

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal

namespace Papers.arxiv_2510_07480

/-- Planar Jacobian determinant $\det(d\gamma / d(r, t))$ of $\gamma \colon \mathbb{R} \times
\mathbb{R} \to \mathbb{R}^2$ at $p \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarJacDet (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℝ :=
  LinearMap.det (planarEuclideanEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ γ p)).toLinearMap

lemma planarJacDet_def (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : planarJacDet γ p =
    LinearMap.det
      (planarEuclideanEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ γ p)).toLinearMap := by
  unfold planarJacDet; rfl

/-- Planar Jacobian determinant $\det(d\psi / dx)$ of an inverse chart $\psi \colon \mathbb{R}^2
\to \mathbb{R} \times \mathbb{R}$ at $x \in \mathbb{R}^2$. -/
noncomputable def planarInvJacDet (ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  LinearMap.det ((fderiv ℝ ψ x).comp planarEuclideanEquiv.toContinuousLinearMap).toLinearMap

lemma planarInvJacDet_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarInvJacDet ψ x =
    LinearMap.det
      ((fderiv ℝ ψ x).comp planarEuclideanEquiv.toContinuousLinearMap).toLinearMap := by
  unfold planarInvJacDet; rfl

/-- Membership of a scalar function $g \colon \mathbb{R} \to \mathbb{R}$ in $L^\infty_c(R)$:
essentially bounded on $R$ with compact topological support contained in $R$. -/
def MemLInfCompact (g : ℝ → ℝ) (R : Set ℝ) : Prop :=
  MemLp g ⊤ (volume.restrict R) ∧ HasCompactSupport g ∧ tsupport g ⊆ R

lemma memLInfCompact_def (g : ℝ → ℝ) (R : Set ℝ) :
    MemLInfCompact g R =
      (MemLp g ⊤ (volume.restrict R) ∧ HasCompactSupport g ∧ tsupport g ⊆ R) := by
  unfold MemLInfCompact; rfl

theorem memLInfCompact_iff (g : ℝ → ℝ) (R : Set ℝ) :
    MemLInfCompact g R ↔
      MemLp g ⊤ (volume.restrict R) ∧ HasCompactSupport g ∧ tsupport g ⊆ R := by
  unfold MemLInfCompact; rfl

/-- Curve-parametrized planar single projection operator on an open bounded connected imaging domain
$\Omega \subset \mathbb{R}^2$ (`\label{def_projection_curves}`). -/
@[ext]
structure SingleProjectionOperator (Ω : Opens (EuclideanSpace ℝ (Fin 2))) where
  /-- Parametrization $\gamma \colon \Gamma \to \Omega$ as an `OpenPartialHomeomorph`. -/
  curve : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))
  /-- Multiplicative ray-curve weight $\zeta \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
  weight : ℝ × ℝ → ℝ
  /-- The target of `curve` equals the imaging domain $\Omega$. -/
  target_eq : curve.target = (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  /-- The imaging domain $\Omega$ is bounded. -/
  domain_isBounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  /-- The imaging domain $\Omega$ is connected. -/
  domain_isConnected : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  /-- The curve parameter domain $\Gamma = \mathrm{curve.source}$ is bounded. -/
  source_isBounded : Bornology.IsBounded curve.source
  /-- Forward parametrization $\gamma$ is $\mathcal{C}^1$ on $\Gamma$. -/
  contDiffOn_toFun : ContDiffOn ℝ 1 curve curve.source
  /-- Inverse parametrization $\gamma^{-1}$ is $\mathcal{C}^1$ on $\Omega$. -/
  contDiffOn_invFun : ContDiffOn ℝ 1 curve.symm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Uniform bound on the forward Jacobian determinant $\det(d\gamma / d(r, t))$ over $\Gamma$. -/
  jacDet_bdd : ∃ M > 0, ∀ p ∈ curve.source, |planarJacDet curve p| ≤ M
  /-- Uniform bound on the inverse Jacobian determinant $\det(d\gamma^{-1} / dx)$ over $\Omega$. -/
  invJacDet_bdd : ∃ M > 0, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    |planarInvJacDet curve.symm x| ≤ M
  /-- Borel measurability of the weight $\zeta$ restricted to $\Gamma$. -/
  weight_measurable : Measurable (curve.source.domRestrict weight)
  /-- Positive uniform lower and upper bounds $0 < c < C$ for $\zeta$ on $\Gamma$. -/
  weight_bounds : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ p ∈ curve.source, weight p ∈ Set.Icc c C

namespace SingleProjectionOperator
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : SingleProjectionOperator Ω)

/-- Ray index domain $R = \{r \in \mathbb{R} \mid \exists t,\, (r, t) \in \Gamma\}$. -/
def rayDomain : Set ℝ := Prod.fst '' P.curve.source
lemma rayDomain_def : P.rayDomain = Prod.fst '' P.curve.source := by unfold rayDomain; rfl
@[simp, grind =] theorem mem_rayDomain_iff {r : ℝ} :
    r ∈ P.rayDomain ↔ ∃ t : ℝ, (r, t) ∈ P.curve.source := by
  rw [rayDomain_def]; simp [Prod.exists]

/-- Ray slice $T(r) = \{t \in \mathbb{R} \mid (r, t) \in \Gamma\}$ at ray parameter $r$. -/
def raySlice (r : ℝ) : Set ℝ := {t : ℝ | (r, t) ∈ P.curve.source}
lemma raySlice_def (r : ℝ) : P.raySlice r = {t : ℝ | (r, t) ∈ P.curve.source} := by
  unfold raySlice; rfl
@[simp, grind =] theorem mem_raySlice_iff {r t : ℝ} :
    t ∈ P.raySlice r ↔ (r, t) ∈ P.curve.source := by rw [raySlice_def]; rfl

/-- Inverse ray-index coordinate $\rho(x) = (\gamma^{-1}(x))_1$. -/
noncomputable def rayInv (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (P.curve.symm x).1
lemma rayInv_def : P.rayInv = fun x ↦ (P.curve.symm x).1 := by unfold rayInv; rfl
@[simp, grind =] theorem rayInv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    P.rayInv x = (P.curve.symm x).1 := by rw [rayInv_def]

/-- Inverse curve-parameter coordinate $\tau(x) = (\gamma^{-1}(x))_2$. -/
noncomputable def paramInv (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (P.curve.symm x).2
lemma paramInv_def : P.paramInv = fun x ↦ (P.curve.symm x).2 := by unfold paramInv; rfl
@[simp, grind =] theorem paramInv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    P.paramInv x = (P.curve.symm x).2 := by rw [paramInv_def]

/-- Spatial weight $\widetilde{\zeta}(x) = \zeta(\gamma^{-1}(x))$ on $\mathbb{R}^2$. -/
noncomputable def spatialWeight (x : EuclideanSpace ℝ (Fin 2)) : ℝ := P.weight (P.curve.symm x)
lemma spatialWeight_def : P.spatialWeight = fun x ↦ P.weight (P.curve.symm x) := by
  unfold spatialWeight; rfl
@[simp, grind =] theorem spatialWeight_apply (x : EuclideanSpace ℝ (Fin 2)) :
    P.spatialWeight x = P.weight (P.curve.symm x) := by rw [spatialWeight_def]

/-- Evaluation $[\mathfrak{p} f](r) = \int_{T(r)} f(\gamma(r, t))\,\zeta(r, t)\,dt$
(`\label{equ_def_single_proj_operator}`). -/
noncomputable def eval (f : 𝓓(Ω, ℝ)) (r : ℝ) : ℝ :=
  ∫ t in P.raySlice r, f (P.curve (r, t)) * P.weight (r, t)
lemma eval_def (f : 𝓓(Ω, ℝ)) :
    P.eval f = fun r : ℝ ↦ ∫ t in P.raySlice r, f (P.curve (r, t)) * P.weight (r, t) := by
  unfold eval; rfl
@[simp, grind =] theorem eval_apply (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    P.eval f r = ∫ t in P.raySlice r, f (P.curve (r, t)) * P.weight (r, t) := by rw [eval_def]

end SingleProjectionOperator

/-- Projection pair operator $\mathcal{P} = (\mathfrak{p}_1, \mathfrak{p}_2)$ on $\Omega$. -/
@[ext]
structure ProjPairOperator (Ω : Opens (EuclideanSpace ℝ (Fin 2))) where
  /-- First single projection operator $\mathfrak{p}_1$. -/
  first : SingleProjectionOperator Ω
  /-- Second single projection operator $\mathfrak{p}_2$. -/
  second : SingleProjectionOperator Ω

/-- Product $L^2$ Hilbert space $L^2(R_1) \times L^2(R_2)$. -/
abbrev ProjPairLp2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω) : Type :=
  WithLp 2 (Lp ℝ 2 (volume.restrict P.first.rayDomain) ×
    Lp ℝ 2 (volume.restrict P.second.rayDomain))

lemma ProjPairLp2_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω) :
    ProjPairLp2 P =
      WithLp 2 (Lp ℝ 2 (volume.restrict P.first.rayDomain) ×
        Lp ℝ 2 (volume.restrict P.second.rayDomain)) := by
  unfold ProjPairLp2; rfl

namespace ProjPairOperator
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω)

/-- Evaluation $\mathcal{P} f = (\mathfrak{p}_1 f, \mathfrak{p}_2 f)$ on $f \in \mathcal{D}(\Omega,
\mathbb{R})$. -/
noncomputable def eval (f : 𝓓(Ω, ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) := (P.first.eval f, P.second.eval f)
lemma eval_def (f : 𝓓(Ω, ℝ)) : P.eval f = (P.first.eval f, P.second.eval f) := by unfold eval; rfl
@[simp, grind =] theorem eval_apply (f : 𝓓(Ω, ℝ)) :
    P.eval f = (P.first.eval f, P.second.eval f) := by rw [eval_def]

/-- Projection kernel pair $(V_1, V_2)$ for $\mathcal{P}$ (`\label{def_LPPRC_kernel}`). -/
def IsProjKernelPair (V₁ V₂ : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn V₁ P.first.rayDomain volume ∧
    LocallyIntegrableOn V₂ P.second.rayDomain volume ∧
    ¬(V₁ =ᵐ[volume.restrict P.first.rayDomain] 0) ∧
    ¬(V₂ =ᵐ[volume.restrict P.second.rayDomain] 0) ∧
    ∀ f : 𝓓(Ω, ℝ),
      ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ =
        ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂

lemma isProjKernelPair_def (V₁ V₂ : ℝ → ℝ) :
    P.IsProjKernelPair V₁ V₂ ↔
      LocallyIntegrableOn V₁ P.first.rayDomain volume ∧
        LocallyIntegrableOn V₂ P.second.rayDomain volume ∧
        ¬(V₁ =ᵐ[volume.restrict P.first.rayDomain] 0) ∧
        ¬(V₂ =ᵐ[volume.restrict P.second.rayDomain] 0) ∧
        ∀ f : 𝓓(Ω, ℝ),
          ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ =
            ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂ := by
  unfold IsProjKernelPair; rfl

/-- Projection pair range condition (PPRC) induced by $(V_1, V_2)$ on $g = (g_1, g_2)$
(`\label{equ_dcc_controlable_condition}`). -/
def satisfiesRangeCondition (V₁ V₂ : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ∫ r₁ in P.first.rayDomain, g.1 r₁ * V₁ r₁ = ∫ r₂ in P.second.rayDomain, g.2 r₂ * V₂ r₂

lemma satisfiesRangeCondition_def (V₁ V₂ : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) :
    P.satisfiesRangeCondition V₁ V₂ g =
      (∫ r₁ in P.first.rayDomain, g.1 r₁ * V₁ r₁ =
        ∫ r₂ in P.second.rayDomain, g.2 r₂ * V₂ r₂) := by
  unfold satisfiesRangeCondition; rfl

@[simp, grind =] theorem satisfiesRangeCondition_iff (V₁ V₂ : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) :
    P.satisfiesRangeCondition V₁ V₂ g ↔
      ∫ r₁ in P.first.rayDomain, g.1 r₁ * V₁ r₁ =
        ∫ r₂ in P.second.rayDomain, g.2 r₂ * V₂ r₂ := by
  rw [satisfiesRangeCondition_def]

/-- Ray-pair map $(\rho_1, \rho_2) \colon \mathbb{R}^2 \to \mathbb{R} \times \mathbb{R}$. -/
noncomputable def rayPairMap (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (P.first.rayInv x, P.second.rayInv x)
lemma rayPairMap_def : P.rayPairMap = fun x ↦ (P.first.rayInv x, P.second.rayInv x) := by
  unfold rayPairMap; rfl
@[simp, grind =] theorem rayPairMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    P.rayPairMap x = (P.first.rayInv x, P.second.rayInv x) := by rw [rayPairMap_def]

/-- Joint ray-pair domain $\Upsilon = (\rho_1, \rho_2)(\Omega) \subseteq R_1 \times R_2$. -/
noncomputable def rayPairDomain : Set (ℝ × ℝ) :=
  P.rayPairMap '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
lemma rayPairDomain_def :
    P.rayPairDomain = P.rayPairMap '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  unfold rayPairDomain; rfl
@[simp, grind =] theorem mem_rayPairDomain_iff {q : ℝ × ℝ} :
    q ∈ P.rayPairDomain ↔
      ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), P.rayPairMap x = q := by
  rw [rayPairDomain_def]; rfl

/-- Projection pair $(\mathfrak{p}_2, \mathfrak{p}_1)$ swapping the two components of `P`. -/
def swap : ProjPairOperator Ω := ⟨P.second, P.first⟩
lemma swap_def : P.swap = ⟨P.second, P.first⟩ := by unfold swap; rfl
@[simp, grind =] theorem swap_first : P.swap.first = P.second := by rw [swap_def]
@[simp, grind =] theorem swap_second : P.swap.second = P.first := by rw [swap_def]
@[simp, grind =] theorem swap_swap : P.swap.swap = P := by ext <;> simp
@[grind =] theorem swap_eval_apply (f : 𝓓(Ω, ℝ)) :
    P.swap.eval f = (P.second.eval f, P.first.eval f) := by simp [eval_apply]
@[grind =] theorem swap_rayPairMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    P.swap.rayPairMap x = (P.rayPairMap x).swap := by simp [rayPairMap_apply]

/-- Quadruple ray-pair domain $\widehat{\Upsilon}$ (`\label{equ_proof_non_separable4}`). -/
def quadRayPairDomain : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {u | (u.1.1, u.2.1) ∈ P.rayPairDomain ∧ (u.1.2, u.2.1) ∈ P.rayPairDomain ∧
    (u.1.1, u.2.2) ∈ P.rayPairDomain ∧ (u.1.2, u.2.2) ∈ P.rayPairDomain}
lemma quadRayPairDomain_def : P.quadRayPairDomain =
    {u | (u.1.1, u.2.1) ∈ P.rayPairDomain ∧ (u.1.2, u.2.1) ∈ P.rayPairDomain ∧
      (u.1.1, u.2.2) ∈ P.rayPairDomain ∧ (u.1.2, u.2.2) ∈ P.rayPairDomain} := by
  unfold quadRayPairDomain; rfl
@[simp, grind =] theorem mem_quadRayPairDomain_iff {u : (ℝ × ℝ) × (ℝ × ℝ)} :
    u ∈ P.quadRayPairDomain ↔
      (u.1.1, u.2.1) ∈ P.rayPairDomain ∧ (u.1.2, u.2.1) ∈ P.rayPairDomain ∧
        (u.1.1, u.2.2) ∈ P.rayPairDomain ∧ (u.1.2, u.2.2) ∈ P.rayPairDomain := by
  rw [quadRayPairDomain_def]; rfl

end ProjPairOperator

/-- Curve independence assumption on $\mathcal{P} = (\mathfrak{p}_1, \mathfrak{p}_2)$
(`\label{Assumption_curve_independent}`). -/
class IsCurveIndependent {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (P : ProjPairOperator Ω) : Prop where
  /-- Injectivity of $(\rho_1, \rho_2)$ on $\Omega$. -/
  injOn_rayPairMap : Set.InjOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Bijectivity of `fderiv ℝ P.rayPairMap x` at every $x \in \Omega$. -/
  bijective_fderiv_rayPairMap :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), Function.Bijective (fderiv ℝ P.rayPairMap x)

end Papers.arxiv_2510_07480
