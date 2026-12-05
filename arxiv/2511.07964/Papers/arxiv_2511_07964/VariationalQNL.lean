module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "Standard versus
   Asymptotic Preserving Time Discretizations for the Poisson-Nernst-Planck System in the
   Quasi-Neutral Limit", arXiv:2511.07964, https://arxiv.org/abs/2511.07964. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07964.Parameters
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Formulations, Galerkin Semi-Discretization, and QNL Equivalence (`arXiv:2511.07964`)

Formalizes the Sobolev and zero-mean potential spaces $V = H^1(\Omega)$ and
$Q = \{q \in H^1(\Omega) : \int_\Omega q = 0\}$, the continuous weak formulations in species
variables $(c_+, c_-, \Phi)$ (`pro:variational1`) and Quasi-Neutral Limit (QNL) variables
$(\mathcal{C}, \mathcal{Q}, \Phi)$ (`pro:variational`), their exact weak-form equivalence, the
finite-dimensional Galerkin semi-discrete formulations and $3 \times 3$ block-operator QNL
similarity (`eq:FEM_semidiscr_1`--`eq:FEM_semidiscr`, `eq:vectorial1`--`eq:vectorial2`), the
discrete formulations (`pro:variational1_h`--`pro:variational_h`), and the one-dimensional mesh
Péclet stability threshold (`eq:pec`--`eq:pec3`) from Clarissa Astuto, *"Standard versus Asymptotic
Preserving Time Discretizations for the Poisson-Nernst-Planck System in the Quasi-Neutral Limit"*
(`arXiv:2511.07964`).

## Main declarations

- **Sobolev & QNL test spaces**: `Papers.arxiv_2511_07964.PnpSobolevSpace`,
  `Papers.arxiv_2511_07964.qnlPotentialSubspace`,
  `Papers.arxiv_2511_07964.mem_qnlPotentialSubspace_iff`.
- **Weak bilinear and drift pairings**: `Papers.arxiv_2511_07964.stiffnessInner`,
  `Papers.arxiv_2511_07964.massInner`, `Papers.arxiv_2511_07964.driftIntegrand`,
  `Papers.arxiv_2511_07964.driftPairing`.
- **Continuous variational formulations & equivalence**:
  `Papers.arxiv_2511_07964.IsSpeciesVariationalSol`,
  `Papers.arxiv_2511_07964.IsQnlVariationalSol`,
  `Papers.arxiv_2511_07964.sobolevQnlEquiv`,
  `Papers.arxiv_2511_07964.isSpeciesVariationalSol_iff_isQnlVariationalSol`.
- **Galerkin semi-discretization & vectorial block DAE similarity**:
  `Papers.arxiv_2511_07964.IsSpeciesGalerkinSol`,
  `Papers.arxiv_2511_07964.IsQnlGalerkinSol`,
  `Papers.arxiv_2511_07964.isSpeciesGalerkinSol_iff_isQnlGalerkinSol`,
  `Papers.arxiv_2511_07964.blockMass_qnl_conj`,
  `Papers.arxiv_2511_07964.blockOp_qnl_conj`,
  `Papers.arxiv_2511_07964.speciesVectorialDAE_iff_qnlVectorialDAE`.
- **1D mesh Péclet stability bound**: `Papers.arxiv_2511_07964.peclet_threshold_iff`,
  `Papers.arxiv_2511_07964.peclet_concentration_bound`.

## Formalization Notes

- `main_arx.tex` (`eq:vectorial1`, Section 3.2 line 412) prints the third row of
  $\Theta[\mathbf{Q}]$ as $(\mathbb{B}[q_h], -\mathbb{B}[q_h], \varepsilon \mathbb{L}[q_h])$,
  omitting the species mass reciprocals $m_+^{-1}, m_-^{-1}$ and negating
  $-\varepsilon \mathbb{L}[q_h]$ relative to `eq:FEM_semidiscr_1` (line 327) and `eq:vectorial2`
  (line 425). Here `speciesBlockOp` uses the consistent third row
  $m_+^{-1} B_Q c_+ - m_-^{-1} B_Q c_- - \varepsilon L_Q \Phi$; see
  `Papers/arxiv_2511_07964/README.md` (`## Formalization Notes`, Item 2).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07964

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

/-! ### 1. Sobolev Function Space $V = H^1(\Omega)$ and Zero-Mean Potential Space $Q$ -/

section SobolevSpaces

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

/-- First-order real Hilbert Sobolev space $V = H^1(\Omega) = W^{1,2}(\Omega)$ on an open
domain $\Omega \subseteq E$ equipped with an additive Haar measure $\mu$. -/
abbrev PnpSobolevSpace (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :=
  TauCeti.W1p μ Ω 2

/-- Definitional characterization of `PnpSobolevSpace`. -/
theorem PnpSobolevSpace_def (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    PnpSobolevSpace μ Ω = TauCeti.W1p μ Ω 2 :=
  rfl

/-- On a domain $\Omega$ of finite measure, the $L^2(\Omega)$ value component of every Sobolev
function in $H^1(\Omega)$ is Bochner integrable on $\Omega$. -/
theorem integrableOn_sobolev_value {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (u : TauCeti.W1p μ Ω 2) :
    IntegrableOn (TauCeti.W1p.value u) (Ω : Set E) μ :=
  (Lp.memLp (TauCeti.W1p.value u)).integrable one_le_two

/-- Zero-mean Sobolev potential subspace
$Q = \{q \in H^1(\Omega) : \int_\Omega q\,\mathrm{d}\mu = 0\}$ enforcing uniqueness of the
electrostatic potential under homogeneous Neumann boundary conditions. -/
def qnlPotentialSubspace (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] : Submodule ℝ (TauCeti.W1p μ Ω 2) where
  carrier := {q : TauCeti.W1p μ Ω 2 | ∫ x in Ω, (TauCeti.W1p.value q) x ∂μ = 0}
  zero_mem' := by
    change ∫ x in Ω, (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2)) x ∂μ = 0
    have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) : E → ℝ) =ᵐ[μ.restrict (Ω : Set E)] 0 := by
      simpa only [← TauCeti.W1p.valueL_apply, map_zero] using
        Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set E))
    rw [integral_congr_ae h0]
    simp
  add_mem' {q₁ q₂} hq₁ hq₂ := by
    change ∫ x in Ω, (TauCeti.W1p.value (q₁ + q₂)) x ∂μ = 0
    have hadd : ∫ x in Ω, (TauCeti.W1p.value (q₁ + q₂)) x ∂μ =
        ∫ x in Ω, ((TauCeti.W1p.value q₁) x + (TauCeti.W1p.value q₂) x) ∂μ :=
      integral_congr_ae (TauCeti.W1p.value_add_ae q₁ q₂)
    rw [hadd, integral_add (integrableOn_sobolev_value q₁) (integrableOn_sobolev_value q₂)]
    change (∫ x in Ω, (TauCeti.W1p.value q₁) x ∂μ) +
      (∫ x in Ω, (TauCeti.W1p.value q₂) x ∂μ) = 0
    rw [hq₁, hq₂, add_zero]
  smul_mem' r {q} hq := by
    change ∫ x in Ω, (TauCeti.W1p.value (r • q)) x ∂μ = 0
    have hsmul : ∫ x in Ω, (TauCeti.W1p.value (r • q)) x ∂μ =
        ∫ x in Ω, r • (TauCeti.W1p.value q) x ∂μ :=
      integral_congr_ae (TauCeti.W1p.value_smul_ae r q)
    rw [hsmul, integral_smul]
    change r • (∫ x in Ω, (TauCeti.W1p.value q) x ∂μ) = 0
    rw [hq, smul_zero]

/-- Definitional characterization of `qnlPotentialSubspace`. -/
theorem qnlPotentialSubspace_def {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (q : TauCeti.W1p μ Ω 2) :
    q ∈ qnlPotentialSubspace μ Ω ↔ ∫ x in Ω, (TauCeti.W1p.value q) x ∂μ = 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_qnlPotentialSubspace_iff {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (q : TauCeti.W1p μ Ω 2) :
    q ∈ qnlPotentialSubspace μ Ω ↔ ∫ x in Ω, (TauCeti.W1p.value q) x ∂μ = 0 :=
  Iff.rfl

theorem zero_mem_qnlPotentialSubspace (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] :
    (0 : TauCeti.W1p μ Ω 2) ∈ qnlPotentialSubspace μ Ω :=
  (qnlPotentialSubspace μ Ω).zero_mem

end SobolevSpaces

/-! ### 2. Weak Stiffness, Mass, and Nonlinear Drift Pairings -/

section WeakPairings

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- $L^2(\Omega)$ stiffness pairing $(\nabla u, \nabla v)_{L^2(\Omega)}$ of weak gradients in
$H^1(\Omega)$. -/
def stiffnessInner (u v : TauCeti.W1p μ Ω 2) : ℝ :=
  ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ

/-- $L^2(\Omega)$ mass pairing $(u, v)_{L^2(\Omega)}$ of Sobolev functions in $H^1(\Omega)$. -/
def massInner (u v : TauCeti.W1p μ Ω 2) : ℝ :=
  ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ

/-- Pointwise integrand $w(x) \langle \nabla \Phi(x), \nabla v(x) \rangle_{\mathbb{R}}$ for the
electrostatic drift pairing $(w \nabla \Phi, \nabla v)_{L^2(\Omega)}$. -/
def driftIntegrand (w phi v : TauCeti.W1p μ Ω 2) (x : E) : ℝ :=
  (TauCeti.W1p.value w) x * ⟪(TauCeti.W1p.gradient phi) x, (TauCeti.W1p.gradient v) x⟫_ℝ

/-- Nonlinear electrostatic drift pairing $(w \nabla \Phi, \nabla v)_{L^2(\Omega)}$ defined as the
set integral of `driftIntegrand w phi v` over $\Omega$. -/
def driftPairing (w phi v : TauCeti.W1p μ Ω 2) : ℝ :=
  ∫ x in Ω, driftIntegrand w phi v x ∂μ

/-- Definitional formula for `stiffnessInner`. -/
theorem stiffnessInner_def (u v : TauCeti.W1p μ Ω 2) :
    stiffnessInner u v = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ :=
  rfl

/-- Definitional formula for `massInner`. -/
theorem massInner_def (u v : TauCeti.W1p μ Ω 2) :
    massInner u v = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ :=
  rfl

/-- Definitional formula for `driftIntegrand`. -/
theorem driftIntegrand_def (w phi v : TauCeti.W1p μ Ω 2) (x : E) :
    driftIntegrand w phi v x =
      (TauCeti.W1p.value w) x * ⟪(TauCeti.W1p.gradient phi) x, (TauCeti.W1p.gradient v) x⟫_ℝ :=
  rfl

/-- Definitional formula for `driftPairing`. -/
theorem driftPairing_def (w phi v : TauCeti.W1p μ Ω 2) :
    driftPairing w phi v =
      ∫ x in Ω,
        (TauCeti.W1p.value w) x * ⟪(TauCeti.W1p.gradient phi) x, (TauCeti.W1p.gradient v) x⟫_ℝ ∂μ :=
  rfl

@[simp]
theorem stiffnessInner_zero_left (v : TauCeti.W1p μ Ω 2) : stiffnessInner 0 v = 0 := by
  simp [stiffnessInner_def, ← TauCeti.W1p.gradientL_apply]

@[simp]
theorem stiffnessInner_zero_right (u : TauCeti.W1p μ Ω 2) : stiffnessInner u 0 = 0 := by
  simp [stiffnessInner_def, ← TauCeti.W1p.gradientL_apply]

theorem stiffnessInner_comm (u v : TauCeti.W1p μ Ω 2) :
    stiffnessInner u v = stiffnessInner v u :=
  real_inner_comm _ _

@[simp]
theorem stiffnessInner_add_left (u₁ u₂ v : TauCeti.W1p μ Ω 2) :
    stiffnessInner (u₁ + u₂) v = stiffnessInner u₁ v + stiffnessInner u₂ v := by
  simp only [stiffnessInner_def, TauCeti.W1p.gradient_add, inner_add_left]

@[simp]
theorem stiffnessInner_sub_left (u₁ u₂ v : TauCeti.W1p μ Ω 2) :
    stiffnessInner (u₁ - u₂) v = stiffnessInner u₁ v - stiffnessInner u₂ v := by
  simp only [stiffnessInner_def, TauCeti.W1p.gradient_sub, inner_sub_left]

@[simp]
theorem stiffnessInner_smul_left (r : ℝ) (u v : TauCeti.W1p μ Ω 2) :
    stiffnessInner (r • u) v = r * stiffnessInner u v := by
  simp only [stiffnessInner_def, ← TauCeti.W1p.gradientL_apply, map_smul, inner_smul_left,
    RCLike.conj_to_real]

@[simp]
theorem stiffnessInner_add_right (u v₁ v₂ : TauCeti.W1p μ Ω 2) :
    stiffnessInner u (v₁ + v₂) = stiffnessInner u v₁ + stiffnessInner u v₂ := by
  simp only [stiffnessInner_def, TauCeti.W1p.gradient_add, inner_add_right]

@[simp]
theorem stiffnessInner_sub_right (u v₁ v₂ : TauCeti.W1p μ Ω 2) :
    stiffnessInner u (v₁ - v₂) = stiffnessInner u v₁ - stiffnessInner u v₂ := by
  simp only [stiffnessInner_def, TauCeti.W1p.gradient_sub, inner_sub_right]

@[simp]
theorem stiffnessInner_smul_right (r : ℝ) (u v : TauCeti.W1p μ Ω 2) :
    stiffnessInner u (r • v) = r * stiffnessInner u v := by
  simp only [stiffnessInner_def, ← TauCeti.W1p.gradientL_apply, map_smul, inner_smul_right]

@[simp]
theorem massInner_zero_left (v : TauCeti.W1p μ Ω 2) : massInner 0 v = 0 := by
  simp [massInner_def, ← TauCeti.W1p.valueL_apply]

@[simp]
theorem massInner_zero_right (u : TauCeti.W1p μ Ω 2) : massInner u 0 = 0 := by
  simp [massInner_def, ← TauCeti.W1p.valueL_apply]

theorem massInner_comm (u v : TauCeti.W1p μ Ω 2) :
    massInner u v = massInner v u :=
  real_inner_comm _ _

@[simp]
theorem massInner_add_left (u₁ u₂ v : TauCeti.W1p μ Ω 2) :
    massInner (u₁ + u₂) v = massInner u₁ v + massInner u₂ v := by
  simp only [massInner_def, ← TauCeti.W1p.valueL_apply, map_add, inner_add_left]

@[simp]
theorem massInner_sub_left (u₁ u₂ v : TauCeti.W1p μ Ω 2) :
    massInner (u₁ - u₂) v = massInner u₁ v - massInner u₂ v := by
  simp only [massInner_def, ← TauCeti.W1p.valueL_apply, map_sub, inner_sub_left]

@[simp]
theorem massInner_smul_left (r : ℝ) (u v : TauCeti.W1p μ Ω 2) :
    massInner (r • u) v = r * massInner u v := by
  simp only [massInner_def, ← TauCeti.W1p.valueL_apply, map_smul, inner_smul_left,
    RCLike.conj_to_real]

@[simp]
theorem massInner_add_right (u v₁ v₂ : TauCeti.W1p μ Ω 2) :
    massInner u (v₁ + v₂) = massInner u v₁ + massInner u v₂ := by
  simp only [massInner_def, ← TauCeti.W1p.valueL_apply, map_add, inner_add_right]

@[simp]
theorem massInner_sub_right (u v₁ v₂ : TauCeti.W1p μ Ω 2) :
    massInner u (v₁ - v₂) = massInner u v₁ - massInner u v₂ := by
  simp only [massInner_def, ← TauCeti.W1p.valueL_apply, map_sub, inner_sub_right]

@[simp]
theorem massInner_smul_right (r : ℝ) (u v : TauCeti.W1p μ Ω 2) :
    massInner u (r • v) = r * massInner u v := by
  simp only [massInner_def, ← TauCeti.W1p.valueL_apply, map_smul, inner_smul_right]

private theorem driftIntegrand_add_left_ae (w₁ w₂ phi v : TauCeti.W1p μ Ω 2) :
    driftIntegrand (w₁ + w₂) phi v =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ driftIntegrand w₁ phi v x + driftIntegrand w₂ phi v x := by
  filter_upwards [TauCeti.W1p.value_add_ae w₁ w₂] with x hx
  simp only [driftIntegrand_def, Pi.add_apply, hx, add_mul]

private theorem driftIntegrand_smul_left_ae (r : ℝ) (w phi v : TauCeti.W1p μ Ω 2) :
    driftIntegrand (r • w) phi v =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ r * driftIntegrand w phi v x := by
  filter_upwards [TauCeti.W1p.value_smul_ae r w] with x hx
  simp only [driftIntegrand_def, Pi.smul_apply, smul_eq_mul, hx, mul_assoc]

private theorem driftIntegrand_sub_left_ae (w₁ w₂ phi v : TauCeti.W1p μ Ω 2) :
    driftIntegrand (w₁ - w₂) phi v =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ driftIntegrand w₁ phi v x - driftIntegrand w₂ phi v x := by
  filter_upwards [TauCeti.W1p.value_sub_ae w₁ w₂] with x hx
  simp only [driftIntegrand_def, Pi.sub_apply, hx, sub_mul]

/-- Integrability of `driftIntegrand` on $\Omega$ is preserved under addition in the weight $w$. -/
theorem driftIntegrand_integrableOn_add_left {w₁ w₂ phi v : TauCeti.W1p μ Ω 2}
    (hw₁ : IntegrableOn (driftIntegrand w₁ phi v) (Ω : Set E) μ)
    (hw₂ : IntegrableOn (driftIntegrand w₂ phi v) (Ω : Set E) μ) :
    IntegrableOn (driftIntegrand (w₁ + w₂) phi v) (Ω : Set E) μ :=
  (hw₁.add hw₂).congr (driftIntegrand_add_left_ae w₁ w₂ phi v).symm

/-- Integrability of `driftIntegrand` on $\Omega$ is preserved under scalar multiplication in
$w$. -/
theorem driftIntegrand_integrableOn_smul_left (r : ℝ) {w phi v : TauCeti.W1p μ Ω 2}
    (hw : IntegrableOn (driftIntegrand w phi v) (Ω : Set E) μ) :
    IntegrableOn (driftIntegrand (r • w) phi v) (Ω : Set E) μ :=
  (hw.const_mul r).congr (driftIntegrand_smul_left_ae r w phi v).symm

/-- Integrability of `driftIntegrand` on $\Omega$ is preserved under subtraction in $w$. -/
theorem driftIntegrand_integrableOn_sub_left {w₁ w₂ phi v : TauCeti.W1p μ Ω 2}
    (hw₁ : IntegrableOn (driftIntegrand w₁ phi v) (Ω : Set E) μ)
    (hw₂ : IntegrableOn (driftIntegrand w₂ phi v) (Ω : Set E) μ) :
    IntegrableOn (driftIntegrand (w₁ - w₂) phi v) (Ω : Set E) μ :=
  (hw₁.sub hw₂).congr (driftIntegrand_sub_left_ae w₁ w₂ phi v).symm

@[simp]
theorem driftPairing_zero_left (phi v : TauCeti.W1p μ Ω 2) :
    driftPairing 0 phi v = 0 := by
  have h0 : driftIntegrand (0 : TauCeti.W1p μ Ω 2) phi v =ᵐ[μ.restrict (Ω : Set E)] 0 := by
    have hv : (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) : E → ℝ) =ᵐ[μ.restrict (Ω : Set E)] 0 := by
      simpa only [← TauCeti.W1p.valueL_apply, map_zero] using
        Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set E))
    filter_upwards [hv] with x hx
    simp only [driftIntegrand_def, hx, Pi.zero_apply, zero_mul]
  rw [driftPairing, integral_congr_ae h0]
  simp

/-- Additivity of `driftPairing` in the concentration weight $w$ when both drift integrands are
integrable on $\Omega$. -/
theorem driftPairing_add_left {w₁ w₂ phi v : TauCeti.W1p μ Ω 2}
    (hw₁ : IntegrableOn (driftIntegrand w₁ phi v) (Ω : Set E) μ)
    (hw₂ : IntegrableOn (driftIntegrand w₂ phi v) (Ω : Set E) μ) :
    driftPairing (w₁ + w₂) phi v = driftPairing w₁ phi v + driftPairing w₂ phi v := by
  rw [driftPairing, integral_congr_ae (driftIntegrand_add_left_ae w₁ w₂ phi v),
    integral_add hw₁ hw₂]
  rfl

/-- Scalar homogeneity of `driftPairing` in the concentration weight $w$. -/
@[simp]
theorem driftPairing_smul_left (r : ℝ) (w phi v : TauCeti.W1p μ Ω 2) :
    driftPairing (r • w) phi v = r * driftPairing w phi v := by
  rw [driftPairing, integral_congr_ae (driftIntegrand_smul_left_ae r w phi v), driftPairing]
  simpa only [smul_eq_mul] using
    integral_smul r (fun x ↦ driftIntegrand w phi v x) (μ := μ.restrict (Ω : Set E))

/-- Subtraction linearity of `driftPairing` in the concentration weight $w$ when both drift
integrands are integrable on $\Omega$. -/
theorem driftPairing_sub_left {w₁ w₂ phi v : TauCeti.W1p μ Ω 2}
    (hw₁ : IntegrableOn (driftIntegrand w₁ phi v) (Ω : Set E) μ)
    (hw₂ : IntegrableOn (driftIntegrand w₂ phi v) (Ω : Set E) μ) :
    driftPairing (w₁ - w₂) phi v = driftPairing w₁ phi v - driftPairing w₂ phi v := by
  rw [driftPairing, integral_congr_ae (driftIntegrand_sub_left_ae w₁ w₂ phi v),
    integral_sub hw₁ hw₂]
  rfl

end WeakPairings

/-! ### 3. Module-Level QNL Linear Equivalence and Recombination Identities -/

section ModuleQnl

/-- $\mathbb{R}$-linear equivalence $(M \times M) \simeqₗ[ℝ] (M \times M)$ lifting the QNL
change of variables $(\mathcal{C}, \mathcal{Q}) = (\frac{c_+}{m_+} + \frac{c_-}{m_-},
\varepsilon^{-1}(\frac{c_+}{m_+} - \frac{c_-}{m_-}))$ to any real vector space $M$. -/
def moduleQnlEquiv (c : AdimPnpCoeff) (M : Type*) [AddCommGroup M] [Module ℝ M] :
    (M × M) ≃ₗ[ℝ] (M × M) where
  toFun x := (c.mPlus⁻¹ • x.1 + c.mMinus⁻¹ • x.2,
    c.eps⁻¹ • (c.mPlus⁻¹ • x.1 - c.mMinus⁻¹ • x.2))
  invFun y := ((c.mPlus / 2) • (y.1 + c.eps • y.2),
    (c.mMinus / 2) • (y.1 - c.eps • y.2))
  left_inv x := by
    dsimp only
    have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
    have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
    have he : c.eps ≠ 0 := c.eps_pos.ne'
    have hp : (c.mPlus / 2) * (2 * c.mPlus⁻¹) = 1 := by field_simp
    have hq : (c.mMinus / 2) * (2 * c.mMinus⁻¹) = 1 := by field_simp
    apply Prod.ext
    · rw [smul_smul, mul_inv_cancel₀ he, one_smul]
      have hadd : (c.mPlus⁻¹ • x.1 + c.mMinus⁻¹ • x.2) +
          (c.mPlus⁻¹ • x.1 - c.mMinus⁻¹ • x.2) = (2 * c.mPlus⁻¹) • x.1 := by module
      rw [hadd, smul_smul, hp, one_smul]
    · rw [smul_smul, mul_inv_cancel₀ he, one_smul]
      have hsub : (c.mPlus⁻¹ • x.1 + c.mMinus⁻¹ • x.2) -
          (c.mPlus⁻¹ • x.1 - c.mMinus⁻¹ • x.2) = (2 * c.mMinus⁻¹) • x.2 := by module
      rw [hsub, smul_smul, hq, one_smul]
  right_inv y := by
    dsimp only
    have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
    have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
    have he : c.eps ≠ 0 := c.eps_pos.ne'
    have hp : c.mPlus⁻¹ * (c.mPlus / 2) = 1 / 2 := by field_simp
    have hq : c.mMinus⁻¹ * (c.mMinus / 2) = 1 / 2 := by field_simp
    apply Prod.ext
    · rw [smul_smul, hp, smul_smul, hq]
      module
    · rw [smul_smul, hp, smul_smul, hq]
      have hsub : (1 / 2 : ℝ) • (y.1 + c.eps • y.2) - (1 / 2 : ℝ) • (y.1 - c.eps • y.2) =
          c.eps • y.2 := by module
      rw [hsub, smul_smul, inv_mul_cancel₀ he, one_smul]
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' r x := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul]
      rw [show r * c.mPlus⁻¹ = c.mPlus⁻¹ * r from mul_comm _ _,
        show r * c.mMinus⁻¹ = c.mMinus⁻¹ * r from mul_comm _ _]
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_smul]
      rw [show r * (c.eps⁻¹ * c.mPlus⁻¹) = c.eps⁻¹ * (c.mPlus⁻¹ * r) by ring,
        show r * (c.eps⁻¹ * c.mMinus⁻¹) = c.eps⁻¹ * (c.mMinus⁻¹ * r) by ring]

@[simp, grind =]
theorem moduleQnlEquiv_apply (c : AdimPnpCoeff) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (x : M × M) :
    moduleQnlEquiv c M x =
      (c.mPlus⁻¹ • x.1 + c.mMinus⁻¹ • x.2,
        c.eps⁻¹ • (c.mPlus⁻¹ • x.1 - c.mMinus⁻¹ • x.2)) :=
  rfl

@[simp, grind =]
theorem moduleQnlEquiv_symm_apply (c : AdimPnpCoeff) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (y : M × M) :
    (moduleQnlEquiv c M).symm y =
      ((c.mPlus / 2) • (y.1 + c.eps • y.2),
        (c.mMinus / 2) • (y.1 - c.eps • y.2)) :=
  rfl

/-- Over $\mathbb{R}$, `moduleQnlEquiv c ℝ` agrees with `AdimPnpCoeff.qnlEquiv`. -/
theorem moduleQnlEquiv_real_eq_qnlEquiv (c : AdimPnpCoeff) (x : ℝ × ℝ) :
    moduleQnlEquiv c ℝ x = c.qnlEquiv x := by
  apply Prod.ext
  · simp [AdimPnpCoeff.toQnlC_def, div_eq_inv_mul]
  · simp [AdimPnpCoeff.toQnlQ_def, div_eq_inv_mul]

/-- Module-level drift recombination identity:
$\widehat{D} \mathcal{C} + \varepsilon \widetilde{D} \mathcal{Q} =
(D_+ / m_+) c_+ - (D_- / m_-) c_-$. -/
theorem moduleQnl_drift_recomb (c : AdimPnpCoeff) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (uPlus uMinus : M) :
    c.dHat • (moduleQnlEquiv c M (uPlus, uMinus)).1 +
        (c.eps * c.dTilde) • (moduleQnlEquiv c M (uPlus, uMinus)).2 =
      (c.dPlus * c.mPlus⁻¹) • uPlus - (c.dMinus * c.mMinus⁻¹) • uMinus := by
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  simp only [moduleQnlEquiv_apply, smul_add, smul_sub, smul_smul]
  have h1 : c.dHat * c.mPlus⁻¹ + c.eps * c.dTilde * (c.eps⁻¹ * c.mPlus⁻¹) =
      c.dPlus * c.mPlus⁻¹ := by
    rw [AdimPnpCoeff.dHat_def, AdimPnpCoeff.dTilde_def]
    field_simp
    ring
  have h2 : c.dHat * c.mMinus⁻¹ - c.eps * c.dTilde * (c.eps⁻¹ * c.mMinus⁻¹) =
      -(c.dMinus * c.mMinus⁻¹) := by
    rw [AdimPnpCoeff.dHat_def, AdimPnpCoeff.dTilde_def]
    field_simp
    ring
  calc
    (c.dHat * c.mPlus⁻¹) • uPlus + (c.dHat * c.mMinus⁻¹) • uMinus +
        ((c.eps * c.dTilde * (c.eps⁻¹ * c.mPlus⁻¹)) • uPlus -
          (c.eps * c.dTilde * (c.eps⁻¹ * c.mMinus⁻¹)) • uMinus)
      = (c.dHat * c.mPlus⁻¹ + c.eps * c.dTilde * (c.eps⁻¹ * c.mPlus⁻¹)) • uPlus +
          (c.dHat * c.mMinus⁻¹ - c.eps * c.dTilde * (c.eps⁻¹ * c.mMinus⁻¹)) • uMinus := by
        module
    _ = (c.dPlus * c.mPlus⁻¹) • uPlus - (c.dMinus * c.mMinus⁻¹) • uMinus := by
        rw [h1, h2]
        module

/-- Module-level diffusion recombination identity:
$\widetilde{D} \mathcal{C} + \varepsilon \widehat{D} \mathcal{Q} =
(D_+ / m_+) c_+ + (D_- / m_-) c_-$. -/
theorem moduleQnl_diffusion_recomb (c : AdimPnpCoeff) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (uPlus uMinus : M) :
    c.dTilde • (moduleQnlEquiv c M (uPlus, uMinus)).1 +
        (c.eps * c.dHat) • (moduleQnlEquiv c M (uPlus, uMinus)).2 =
      (c.dPlus * c.mPlus⁻¹) • uPlus + (c.dMinus * c.mMinus⁻¹) • uMinus := by
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  simp only [moduleQnlEquiv_apply, smul_add, smul_sub, smul_smul]
  have h1 : c.dTilde * c.mPlus⁻¹ + c.eps * c.dHat * (c.eps⁻¹ * c.mPlus⁻¹) =
      c.dPlus * c.mPlus⁻¹ := by
    rw [AdimPnpCoeff.dHat_def, AdimPnpCoeff.dTilde_def]
    field_simp
    ring
  have h2 : c.dTilde * c.mMinus⁻¹ - c.eps * c.dHat * (c.eps⁻¹ * c.mMinus⁻¹) =
      c.dMinus * c.mMinus⁻¹ := by
    rw [AdimPnpCoeff.dHat_def, AdimPnpCoeff.dTilde_def]
    field_simp
    ring
  calc
    (c.dTilde * c.mPlus⁻¹) • uPlus + (c.dTilde * c.mMinus⁻¹) • uMinus +
        ((c.eps * c.dHat * (c.eps⁻¹ * c.mPlus⁻¹)) • uPlus -
          (c.eps * c.dHat * (c.eps⁻¹ * c.mMinus⁻¹)) • uMinus)
      = (c.dTilde * c.mPlus⁻¹ + c.eps * c.dHat * (c.eps⁻¹ * c.mPlus⁻¹)) • uPlus +
          (c.dTilde * c.mMinus⁻¹ - c.eps * c.dHat * (c.eps⁻¹ * c.mMinus⁻¹)) • uMinus := by
        module
    _ = (c.dPlus * c.mPlus⁻¹) • uPlus + (c.dMinus * c.mMinus⁻¹) • uMinus := by
        rw [h1, h2]

end ModuleQnl

/-! ### 4. Continuous & Galerkin Variational Formulations and QNL Equivalence -/

section SobolevQnlEquiv

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Sobolev-space QNL $\mathbb{R}$-linear equivalence on $H^1(\Omega) \times H^1(\Omega)$
mapping $(c_+, c_-)$ to $(\mathcal{C}, \mathcal{Q})$. -/
def sobolevQnlEquiv (c : AdimPnpCoeff) (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2) ≃ₗ[ℝ]
      (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2) :=
  moduleQnlEquiv c (TauCeti.W1p μ Ω 2)

/-- Definitional formula for `sobolevQnlEquiv`. -/
theorem sobolevQnlEquiv_def (c : AdimPnpCoeff) (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    sobolevQnlEquiv c μ Ω = moduleQnlEquiv c (TauCeti.W1p μ Ω 2) :=
  rfl

@[simp, grind =]
theorem sobolevQnlEquiv_apply (c : AdimPnpCoeff) (x : TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2) :
    sobolevQnlEquiv c μ Ω x =
      (c.mPlus⁻¹ • x.1 + c.mMinus⁻¹ • x.2,
        c.eps⁻¹ • (c.mPlus⁻¹ • x.1 - c.mMinus⁻¹ • x.2)) :=
  rfl

@[simp, grind =]
theorem sobolevQnlEquiv_symm_apply (c : AdimPnpCoeff) (y : TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2) :
    (sobolevQnlEquiv c μ Ω).symm y =
      ((c.mPlus / 2) • (y.1 + c.eps • y.2),
        (c.mMinus / 2) • (y.1 - c.eps • y.2)) :=
  rfl

private theorem qnl_galerkin_conc_identity (c : AdimPnpCoeff)
    (cPlus cMinus dtCPlus dtCMinus phi v : TauCeti.W1p μ Ω 2)
    (hintPlus : IntegrableOn (driftIntegrand cPlus phi v) (Ω : Set E) μ)
    (hintMinus : IntegrableOn (driftIntegrand cMinus phi v) (Ω : Set E) μ) :
    let cap := sobolevQnlEquiv c μ Ω (cPlus, cMinus)
    let dtCap := sobolevQnlEquiv c μ Ω (dtCPlus, dtCMinus)
    massInner dtCap.1 v -
        (-c.dTilde * stiffnessInner cap.1 v - c.eps * c.dHat * stiffnessInner cap.2 v -
          driftPairing (c.dHat • cap.1 + (c.eps * c.dTilde) • cap.2) phi v) =
      c.mPlus⁻¹ * (massInner dtCPlus v -
          (-c.dPlus * (stiffnessInner cPlus v + driftPairing cPlus phi v))) +
        c.mMinus⁻¹ * (massInner dtCMinus v -
          (-c.dMinus * (stiffnessInner cMinus v - driftPairing cMinus phi v))) := by
  dsimp only
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  have hrecomb : c.dHat • (sobolevQnlEquiv c μ Ω (cPlus, cMinus)).1 +
      (c.eps * c.dTilde) • (sobolevQnlEquiv c μ Ω (cPlus, cMinus)).2 =
      (c.dPlus * c.mPlus⁻¹) • cPlus - (c.dMinus * c.mMinus⁻¹) • cMinus :=
    moduleQnl_drift_recomb c cPlus cMinus
  rw [hrecomb,
    driftPairing_sub_left (driftIntegrand_integrableOn_smul_left _ hintPlus)
      (driftIntegrand_integrableOn_smul_left _ hintMinus),
    driftPairing_smul_left, driftPairing_smul_left]
  simp only [sobolevQnlEquiv_apply, massInner_add_left, massInner_smul_left,
    stiffnessInner_add_left, stiffnessInner_sub_left, stiffnessInner_smul_left]
  have h1 : c.dTilde * c.mPlus⁻¹ + c.eps * c.dHat * (c.eps⁻¹ * c.mPlus⁻¹) =
      c.dPlus * c.mPlus⁻¹ := by
    rw [AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def]
    field_simp
    ring
  have h2 : c.dTilde * c.mMinus⁻¹ - c.eps * c.dHat * (c.eps⁻¹ * c.mMinus⁻¹) =
      c.dMinus * c.mMinus⁻¹ := by
    rw [AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def]
    field_simp
    ring
  calc
    c.mPlus⁻¹ * massInner dtCPlus v + c.mMinus⁻¹ * massInner dtCMinus v -
        (-c.dTilde * (c.mPlus⁻¹ * stiffnessInner cPlus v + c.mMinus⁻¹ * stiffnessInner cMinus v) -
          c.eps * c.dHat * (c.eps⁻¹ * (c.mPlus⁻¹ * stiffnessInner cPlus v -
            c.mMinus⁻¹ * stiffnessInner cMinus v)) -
          (c.dPlus * c.mPlus⁻¹ * driftPairing cPlus phi v -
            c.dMinus * c.mMinus⁻¹ * driftPairing cMinus phi v))
      = c.mPlus⁻¹ * massInner dtCPlus v + c.mMinus⁻¹ * massInner dtCMinus v +
          (c.dTilde * c.mPlus⁻¹ + c.eps * c.dHat * (c.eps⁻¹ * c.mPlus⁻¹)) *
            stiffnessInner cPlus v +
          (c.dTilde * c.mMinus⁻¹ - c.eps * c.dHat * (c.eps⁻¹ * c.mMinus⁻¹)) *
            stiffnessInner cMinus v +
          c.dPlus * c.mPlus⁻¹ * driftPairing cPlus phi v -
          c.dMinus * c.mMinus⁻¹ * driftPairing cMinus phi v := by ring
    _ = c.mPlus⁻¹ * (massInner dtCPlus v -
          (-c.dPlus * (stiffnessInner cPlus v + driftPairing cPlus phi v))) +
        c.mMinus⁻¹ * (massInner dtCMinus v -
          (-c.dMinus * (stiffnessInner cMinus v - driftPairing cMinus phi v))) := by
        rw [h1, h2]
        ring

private theorem qnl_galerkin_charge_identity (c : AdimPnpCoeff)
    (cPlus cMinus dtCPlus dtCMinus phi u : TauCeti.W1p μ Ω 2)
    (hintPlus : IntegrableOn (driftIntegrand cPlus phi u) (Ω : Set E) μ)
    (hintMinus : IntegrableOn (driftIntegrand cMinus phi u) (Ω : Set E) μ) :
    let cap := sobolevQnlEquiv c μ Ω (cPlus, cMinus)
    let dtCap := sobolevQnlEquiv c μ Ω (dtCPlus, dtCMinus)
    c.eps * massInner dtCap.2 u -
        (-c.dHat * stiffnessInner cap.1 u - c.eps * c.dTilde * stiffnessInner cap.2 u -
          driftPairing (c.dTilde • cap.1 + (c.eps * c.dHat) • cap.2) phi u) =
      c.mPlus⁻¹ * (massInner dtCPlus u -
          (-c.dPlus * (stiffnessInner cPlus u + driftPairing cPlus phi u))) -
        c.mMinus⁻¹ * (massInner dtCMinus u -
          (-c.dMinus * (stiffnessInner cMinus u - driftPairing cMinus phi u))) := by
  dsimp only
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  have hrecomb : c.dTilde • (sobolevQnlEquiv c μ Ω (cPlus, cMinus)).1 +
      (c.eps * c.dHat) • (sobolevQnlEquiv c μ Ω (cPlus, cMinus)).2 =
      (c.dPlus * c.mPlus⁻¹) • cPlus + (c.dMinus * c.mMinus⁻¹) • cMinus :=
    moduleQnl_diffusion_recomb c cPlus cMinus
  rw [hrecomb,
    driftPairing_add_left (driftIntegrand_integrableOn_smul_left _ hintPlus)
      (driftIntegrand_integrableOn_smul_left _ hintMinus),
    driftPairing_smul_left, driftPairing_smul_left]
  simp only [sobolevQnlEquiv_apply, massInner_sub_left, massInner_smul_left,
    stiffnessInner_add_left, stiffnessInner_sub_left, stiffnessInner_smul_left]
  have h1 : c.dHat * c.mPlus⁻¹ + c.eps * c.dTilde * (c.eps⁻¹ * c.mPlus⁻¹) =
      c.dPlus * c.mPlus⁻¹ := by
    rw [AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def]
    field_simp
    ring
  have h2 : c.dHat * c.mMinus⁻¹ - c.eps * c.dTilde * (c.eps⁻¹ * c.mMinus⁻¹) =
      -(c.dMinus * c.mMinus⁻¹) := by
    rw [AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def]
    field_simp
    ring
  have heps : c.eps * (c.eps⁻¹ * (c.mPlus⁻¹ * massInner dtCPlus u -
      c.mMinus⁻¹ * massInner dtCMinus u)) =
      c.mPlus⁻¹ * massInner dtCPlus u - c.mMinus⁻¹ * massInner dtCMinus u := by
    field_simp
  calc
    c.eps * (c.eps⁻¹ * (c.mPlus⁻¹ * massInner dtCPlus u - c.mMinus⁻¹ * massInner dtCMinus u)) -
        (-c.dHat * (c.mPlus⁻¹ * stiffnessInner cPlus u + c.mMinus⁻¹ * stiffnessInner cMinus u) -
          c.eps * c.dTilde * (c.eps⁻¹ * (c.mPlus⁻¹ * stiffnessInner cPlus u -
            c.mMinus⁻¹ * stiffnessInner cMinus u)) -
          (c.dPlus * c.mPlus⁻¹ * driftPairing cPlus phi u +
            c.dMinus * c.mMinus⁻¹ * driftPairing cMinus phi u))
      = c.mPlus⁻¹ * massInner dtCPlus u - c.mMinus⁻¹ * massInner dtCMinus u +
          (c.dHat * c.mPlus⁻¹ + c.eps * c.dTilde * (c.eps⁻¹ * c.mPlus⁻¹)) *
            stiffnessInner cPlus u +
          (c.dHat * c.mMinus⁻¹ - c.eps * c.dTilde * (c.eps⁻¹ * c.mMinus⁻¹)) *
            stiffnessInner cMinus u +
          c.dPlus * c.mPlus⁻¹ * driftPairing cPlus phi u +
          c.dMinus * c.mMinus⁻¹ * driftPairing cMinus phi u := by
        rw [heps]
        ring
    _ = c.mPlus⁻¹ * (massInner dtCPlus u -
          (-c.dPlus * (stiffnessInner cPlus u + driftPairing cPlus phi u))) -
        c.mMinus⁻¹ * (massInner dtCMinus u -
          (-c.dMinus * (stiffnessInner cMinus u - driftPairing cMinus phi u))) := by
        rw [h1, h2]
        ring

end SobolevQnlEquiv

section VariationalFormulations

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [IsFiniteMeasure (μ.restrict (Ω : Set E))]

/-- Continuous weak formulation in species concentrations $(c_+, c_-, \Phi) \in V \times V \times Q$
and time derivatives $(\partial_t c_+, \partial_t c_-) \in V \times V$. -/
structure IsSpeciesVariationalSol (c : AdimPnpCoeff)
    (cPlus cMinus : TauCeti.W1p μ Ω 2) (phi : qnlPotentialSubspace μ Ω)
    (dtCPlus dtCMinus : TauCeti.W1p μ Ω 2) : Prop where
  /-- Cation weak transport equation tested against every $v \in H^1(\Omega)$. -/
  cationEq : ∀ v : TauCeti.W1p μ Ω 2,
    massInner dtCPlus v =
      -c.dPlus * (stiffnessInner cPlus v + driftPairing cPlus (phi : TauCeti.W1p μ Ω 2) v)
  /-- Anion weak transport equation tested against every $u \in H^1(\Omega)$. -/
  anionEq : ∀ u : TauCeti.W1p μ Ω 2,
    massInner dtCMinus u =
      -c.dMinus * (stiffnessInner cMinus u - driftPairing cMinus (phi : TauCeti.W1p μ Ω 2) u)
  /-- Weak Poisson equation tested against every $q \in Q$. -/
  poissonEq : ∀ q : qnlPotentialSubspace μ Ω,
    c.eps * stiffnessInner (phi : TauCeti.W1p μ Ω 2) (q : TauCeti.W1p μ Ω 2) =
      massInner (c.mPlus⁻¹ • cPlus - c.mMinus⁻¹ • cMinus) (q : TauCeti.W1p μ Ω 2)

/-- Continuous weak formulation in Quasi-Neutral Limit variables
$(\mathcal{C}, \mathcal{Q}, \Phi) \in V \times V \times Q$ and time derivatives
$(\partial_t \mathcal{C}, \partial_t \mathcal{Q}) \in V \times V$. -/
structure IsQnlVariationalSol (c : AdimPnpCoeff)
    (capC capQ : TauCeti.W1p μ Ω 2) (phi : qnlPotentialSubspace μ Ω)
    (dtCapC dtCapQ : TauCeti.W1p μ Ω 2) : Prop where
  /-- Total scaled concentration weak equation tested against every $v \in H^1(\Omega)$. -/
  concEq : ∀ v : TauCeti.W1p μ Ω 2,
    massInner dtCapC v =
      -c.dTilde * stiffnessInner capC v - c.eps * c.dHat * stiffnessInner capQ v -
        driftPairing (c.dHat • capC + (c.eps * c.dTilde) • capQ) (phi : TauCeti.W1p μ Ω 2) v
  /-- Scaled charge density weak equation tested against every $u \in H^1(\Omega)$. -/
  chargeEq : ∀ u : TauCeti.W1p μ Ω 2,
    c.eps * massInner dtCapQ u =
      -c.dHat * stiffnessInner capC u - c.eps * c.dTilde * stiffnessInner capQ u -
        driftPairing (c.dTilde • capC + (c.eps * c.dHat) • capQ) (phi : TauCeti.W1p μ Ω 2) u
  /-- Weak QNL Poisson equation tested against every $q \in Q$. -/
  poissonEq : ∀ q : qnlPotentialSubspace μ Ω,
    stiffnessInner (phi : TauCeti.W1p μ Ω 2) (q : TauCeti.W1p μ Ω 2) =
      massInner capQ (q : TauCeti.W1p μ Ω 2)

/-- The trivial equilibrium state $(0, 0, 0)$ with zero time derivatives solves
`IsSpeciesVariationalSol`. -/
theorem zero_isSpeciesVariationalSol (c : AdimPnpCoeff) :
    IsSpeciesVariationalSol c (0 : TauCeti.W1p μ Ω 2) 0 0 0 0 where
  cationEq v := by simp
  anionEq u := by simp
  poissonEq q := by simp

/-- The trivial equilibrium state $(0, 0, 0)$ with zero time derivatives solves
`IsQnlVariationalSol`. -/
theorem zero_isQnlVariationalSol (c : AdimPnpCoeff) :
    IsQnlVariationalSol c (0 : TauCeti.W1p μ Ω 2) 0 0 0 0 where
  concEq v := by simp
  chargeEq u := by simp
  poissonEq q := by simp

/-- Galerkin semi-discrete weak formulation in species variables restricted to subspaces
$V_h \subseteq V$ and $Q_h \subseteq Q$. -/
structure IsSpeciesGalerkinSol (c : AdimPnpCoeff)
    (V_h : Submodule ℝ (TauCeti.W1p μ Ω 2)) (Q_h : Submodule ℝ (qnlPotentialSubspace μ Ω))
    (cPlus_h cMinus_h : V_h) (phi_h : Q_h) (dtCPlus_h dtCMinus_h : V_h) : Prop where
  /-- Discrete cation weak equation for all $v_h \in V_h$. -/
  cationEq : ∀ v_h : V_h,
    massInner (dtCPlus_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) =
      -c.dPlus * (stiffnessInner (cPlus_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) +
        driftPairing (cPlus_h : TauCeti.W1p μ Ω 2)
          ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2))
  /-- Discrete anion weak equation for all $u_h \in V_h$. -/
  anionEq : ∀ u_h : V_h,
    massInner (dtCMinus_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) =
      -c.dMinus * (stiffnessInner (cMinus_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) -
        driftPairing (cMinus_h : TauCeti.W1p μ Ω 2)
          ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2))
  /-- Discrete Poisson weak equation for all $q_h \in Q_h$. -/
  poissonEq : ∀ q_h : Q_h,
    c.eps * stiffnessInner ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) =
      massInner (c.mPlus⁻¹ • (cPlus_h : TauCeti.W1p μ Ω 2) -
          c.mMinus⁻¹ • (cMinus_h : TauCeti.W1p μ Ω 2))
        ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)

/-- Galerkin semi-discrete weak formulation in QNL variables restricted to subspaces
$V_h \subseteq V$ and $Q_h \subseteq Q$. -/
structure IsQnlGalerkinSol (c : AdimPnpCoeff)
    (V_h : Submodule ℝ (TauCeti.W1p μ Ω 2)) (Q_h : Submodule ℝ (qnlPotentialSubspace μ Ω))
    (capC_h capQ_h : V_h) (phi_h : Q_h) (dtCapC_h dtCapQ_h : V_h) : Prop where
  /-- Discrete $\mathcal{C}_h$ weak equation for all $v_h \in V_h$. -/
  concEq : ∀ v_h : V_h,
    massInner (dtCapC_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) =
      -c.dTilde * stiffnessInner (capC_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) -
        c.eps * c.dHat * stiffnessInner (capQ_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) -
        driftPairing (c.dHat • (capC_h : TauCeti.W1p μ Ω 2) +
            (c.eps * c.dTilde) • (capQ_h : TauCeti.W1p μ Ω 2))
          ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2)
  /-- Discrete $\mathcal{Q}_h$ weak equation for all $u_h \in V_h$. -/
  chargeEq : ∀ u_h : V_h,
    c.eps * massInner (dtCapQ_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) =
      -c.dHat * stiffnessInner (capC_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) -
        c.eps * c.dTilde * stiffnessInner (capQ_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) -
        driftPairing (c.dTilde • (capC_h : TauCeti.W1p μ Ω 2) +
            (c.eps * c.dHat) • (capQ_h : TauCeti.W1p μ Ω 2))
          ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2)
  /-- Discrete QNL Poisson weak equation for all $q_h \in Q_h$. -/
  poissonEq : ∀ q_h : Q_h,
    stiffnessInner ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) =
      massInner (capQ_h : TauCeti.W1p μ Ω 2)
        ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)

/-- At the full subspaces $V_h = \top$ and $Q_h = \top$, `IsSpeciesGalerkinSol` coincides with
`IsSpeciesVariationalSol`. -/
theorem isSpeciesGalerkinSol_top_iff (c : AdimPnpCoeff)
    (cPlus cMinus : TauCeti.W1p μ Ω 2) (phi : qnlPotentialSubspace μ Ω)
    (dtCPlus dtCMinus : TauCeti.W1p μ Ω 2) :
    IsSpeciesGalerkinSol c (⊤ : Submodule ℝ (TauCeti.W1p μ Ω 2))
        (⊤ : Submodule ℝ (qnlPotentialSubspace μ Ω))
        ⟨cPlus, trivial⟩ ⟨cMinus, trivial⟩ ⟨phi, trivial⟩
        ⟨dtCPlus, trivial⟩ ⟨dtCMinus, trivial⟩ ↔
      IsSpeciesVariationalSol c cPlus cMinus phi dtCPlus dtCMinus :=
  ⟨fun h ↦ ⟨fun v ↦ h.cationEq ⟨v, trivial⟩, fun u ↦ h.anionEq ⟨u, trivial⟩,
    fun q ↦ h.poissonEq ⟨q, trivial⟩⟩,
   fun h ↦ ⟨fun v ↦ h.cationEq v.1, fun u ↦ h.anionEq u.1, fun q ↦ h.poissonEq q.1⟩⟩

/-- At the full subspaces $V_h = \top$ and $Q_h = \top$, `IsQnlGalerkinSol` coincides with
`IsQnlVariationalSol`. -/
theorem isQnlGalerkinSol_top_iff (c : AdimPnpCoeff)
    (capC capQ : TauCeti.W1p μ Ω 2) (phi : qnlPotentialSubspace μ Ω)
    (dtCapC dtCapQ : TauCeti.W1p μ Ω 2) :
    IsQnlGalerkinSol c (⊤ : Submodule ℝ (TauCeti.W1p μ Ω 2))
        (⊤ : Submodule ℝ (qnlPotentialSubspace μ Ω))
        ⟨capC, trivial⟩ ⟨capQ, trivial⟩ ⟨phi, trivial⟩
        ⟨dtCapC, trivial⟩ ⟨dtCapQ, trivial⟩ ↔
      IsQnlVariationalSol c capC capQ phi dtCapC dtCapQ :=
  ⟨fun h ↦ ⟨fun v ↦ h.concEq ⟨v, trivial⟩, fun u ↦ h.chargeEq ⟨u, trivial⟩,
    fun q ↦ h.poissonEq ⟨q, trivial⟩⟩,
   fun h ↦ ⟨fun v ↦ h.concEq v.1, fun u ↦ h.chargeEq u.1, fun q ↦ h.poissonEq q.1⟩⟩

/-- **Galerkin Weak-Form Equivalence Theorem**: on any subspaces $V_h \subseteq H^1(\Omega)$ and
$Q_h \subseteq Q$, the species semi-discrete variational problem (`pro:variational1_h`) holds if
and only if the QNL semi-discrete variational problem (`pro:variational_h`) holds under
$(\mathcal{C}_h, \mathcal{Q}_h) = \mathrm{moduleQnlEquiv}\ c\ V_h\ (c_{+,h}, c_{-,h})$ and
$(\partial_t \mathcal{C}_h, \partial_t \mathcal{Q}_h) =
\mathrm{moduleQnlEquiv}\ c\ V_h\ (\partial_t c_{+,h}, \partial_t c_{-,h})$. -/
theorem isSpeciesGalerkinSol_iff_isQnlGalerkinSol (c : AdimPnpCoeff)
    (V_h : Submodule ℝ (TauCeti.W1p μ Ω 2)) (Q_h : Submodule ℝ (qnlPotentialSubspace μ Ω))
    (cPlus_h cMinus_h : V_h) (phi_h : Q_h) (dtCPlus_h dtCMinus_h : V_h)
    (hintPlus : ∀ v_h : V_h,
      IntegrableOn (driftIntegrand (cPlus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2))
        (Ω : Set E) μ)
    (hintMinus : ∀ v_h : V_h,
      IntegrableOn (driftIntegrand (cMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2))
        (Ω : Set E) μ) :
    IsSpeciesGalerkinSol c V_h Q_h cPlus_h cMinus_h phi_h dtCPlus_h dtCMinus_h ↔
      IsQnlGalerkinSol c V_h Q_h
        (moduleQnlEquiv c V_h (cPlus_h, cMinus_h)).1
        (moduleQnlEquiv c V_h (cPlus_h, cMinus_h)).2
        phi_h
        (moduleQnlEquiv c V_h (dtCPlus_h, dtCMinus_h)).1
        (moduleQnlEquiv c V_h (dtCPlus_h, dtCMinus_h)).2 := by
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
  have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v_h
      have hid := qnl_galerkin_conc_identity c (cPlus_h : TauCeti.W1p μ Ω 2)
        (cMinus_h : TauCeti.W1p μ Ω 2) (dtCPlus_h : TauCeti.W1p μ Ω 2)
        (dtCMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        (v_h : TauCeti.W1p μ Ω 2) (hintPlus v_h) (hintMinus v_h)
      have hc := h.cationEq v_h
      have ha := h.anionEq v_h
      simp only [sobolevQnlEquiv_apply, moduleQnlEquiv_apply, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul_of_tower] at hid ⊢
      exact sub_eq_zero.mp
        (hid.trans (by rw [hc, ha, sub_self, sub_self, mul_zero, mul_zero, add_zero]))
    · intro u_h
      have hid := qnl_galerkin_charge_identity c (cPlus_h : TauCeti.W1p μ Ω 2)
        (cMinus_h : TauCeti.W1p μ Ω 2) (dtCPlus_h : TauCeti.W1p μ Ω 2)
        (dtCMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        (u_h : TauCeti.W1p μ Ω 2) (hintPlus u_h) (hintMinus u_h)
      have hc := h.cationEq u_h
      have ha := h.anionEq u_h
      simp only [sobolevQnlEquiv_apply, moduleQnlEquiv_apply, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul_of_tower] at hid ⊢
      exact sub_eq_zero.mp
        (hid.trans (by rw [hc, ha, sub_self, sub_self, mul_zero, mul_zero, sub_self]))
    · intro q_h
      have hp := h.poissonEq q_h
      simp only [moduleQnlEquiv_apply, Submodule.coe_smul_of_tower, Submodule.coe_sub,
        massInner_smul_left] at hp ⊢
      apply mul_left_cancel₀ he
      calc
        c.eps * stiffnessInner ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
            ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
          = massInner (c.mPlus⁻¹ • (cPlus_h : TauCeti.W1p μ Ω 2) -
              c.mMinus⁻¹ • (cMinus_h : TauCeti.W1p μ Ω 2))
              ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) := hp
        _ = c.eps * (c.eps⁻¹ * massInner (c.mPlus⁻¹ • (cPlus_h : TauCeti.W1p μ Ω 2) -
              c.mMinus⁻¹ • (cMinus_h : TauCeti.W1p μ Ω 2))
              ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)) := by
            field_simp
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v_h
      have hid1 := qnl_galerkin_conc_identity c (cPlus_h : TauCeti.W1p μ Ω 2)
        (cMinus_h : TauCeti.W1p μ Ω 2) (dtCPlus_h : TauCeti.W1p μ Ω 2)
        (dtCMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        (v_h : TauCeti.W1p μ Ω 2) (hintPlus v_h) (hintMinus v_h)
      have hid2 := qnl_galerkin_charge_identity c (cPlus_h : TauCeti.W1p μ Ω 2)
        (cMinus_h : TauCeti.W1p μ Ω 2) (dtCPlus_h : TauCeti.W1p μ Ω 2)
        (dtCMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        (v_h : TauCeti.W1p μ Ω 2) (hintPlus v_h) (hintMinus v_h)
      have hc := h.concEq v_h
      have hq := h.chargeEq v_h
      simp only [sobolevQnlEquiv_apply, moduleQnlEquiv_apply, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul_of_tower] at hid1 hid2 hc hq
      have hsum : 2 * (c.mPlus⁻¹ * (massInner (dtCPlus_h : TauCeti.W1p μ Ω 2)
          (v_h : TauCeti.W1p μ Ω 2) -
          (-c.dPlus * (stiffnessInner (cPlus_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) +
            driftPairing (cPlus_h : TauCeti.W1p μ Ω 2)
              ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
              (v_h : TauCeti.W1p μ Ω 2))))) = 0 := by
        linarith
      have hscaled : c.mPlus⁻¹ * (massInner (dtCPlus_h : TauCeti.W1p μ Ω 2)
          (v_h : TauCeti.W1p μ Ω 2) -
          (-c.dPlus * (stiffnessInner (cPlus_h : TauCeti.W1p μ Ω 2) (v_h : TauCeti.W1p μ Ω 2) +
            driftPairing (cPlus_h : TauCeti.W1p μ Ω 2)
              ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
              (v_h : TauCeti.W1p μ Ω 2)))) = 0 := by
        linarith
      have hdiff := (mul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hm)
      linarith
    · intro u_h
      have hid1 := qnl_galerkin_conc_identity c (cPlus_h : TauCeti.W1p μ Ω 2)
        (cMinus_h : TauCeti.W1p μ Ω 2) (dtCPlus_h : TauCeti.W1p μ Ω 2)
        (dtCMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        (u_h : TauCeti.W1p μ Ω 2) (hintPlus u_h) (hintMinus u_h)
      have hid2 := qnl_galerkin_charge_identity c (cPlus_h : TauCeti.W1p μ Ω 2)
        (cMinus_h : TauCeti.W1p μ Ω 2) (dtCPlus_h : TauCeti.W1p μ Ω 2)
        (dtCMinus_h : TauCeti.W1p μ Ω 2)
        ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
        (u_h : TauCeti.W1p μ Ω 2) (hintPlus u_h) (hintMinus u_h)
      have hc := h.concEq u_h
      have hq := h.chargeEq u_h
      simp only [sobolevQnlEquiv_apply, moduleQnlEquiv_apply, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul_of_tower] at hid1 hid2 hc hq
      have hsub : 2 * (c.mMinus⁻¹ * (massInner (dtCMinus_h : TauCeti.W1p μ Ω 2)
          (u_h : TauCeti.W1p μ Ω 2) -
          (-c.dMinus * (stiffnessInner (cMinus_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) -
            driftPairing (cMinus_h : TauCeti.W1p μ Ω 2)
              ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
              (u_h : TauCeti.W1p μ Ω 2))))) = 0 := by
        linarith
      have hscaled : c.mMinus⁻¹ * (massInner (dtCMinus_h : TauCeti.W1p μ Ω 2)
          (u_h : TauCeti.W1p μ Ω 2) -
          (-c.dMinus * (stiffnessInner (cMinus_h : TauCeti.W1p μ Ω 2) (u_h : TauCeti.W1p μ Ω 2) -
            driftPairing (cMinus_h : TauCeti.W1p μ Ω 2)
              ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
              (u_h : TauCeti.W1p μ Ω 2)))) = 0 := by
        linarith
      have hdiff := (mul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hn)
      linarith
    · intro q_h
      have hp := h.poissonEq q_h
      simp only [moduleQnlEquiv_apply, Submodule.coe_smul_of_tower, Submodule.coe_sub,
        massInner_smul_left] at hp ⊢
      calc
        c.eps * stiffnessInner ((phi_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
            ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)
          = c.eps * (c.eps⁻¹ * massInner (c.mPlus⁻¹ • (cPlus_h : TauCeti.W1p μ Ω 2) -
              c.mMinus⁻¹ • (cMinus_h : TauCeti.W1p μ Ω 2))
              ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2)) := by
            rw [hp]
        _ = massInner (c.mPlus⁻¹ • (cPlus_h : TauCeti.W1p μ Ω 2) -
              c.mMinus⁻¹ • (cMinus_h : TauCeti.W1p μ Ω 2))
              ((q_h : qnlPotentialSubspace μ Ω) : TauCeti.W1p μ Ω 2) := by
            field_simp

/-- **Continuous Variational Equivalence Theorem (`pro:variational1` $\iff$ `pro:variational`)**:
under the Sobolev QNL transformation $(\mathcal{C}, \mathcal{Q}) =
\mathrm{sobolevQnlEquiv}\ c\ \mu\ \Omega\ (c_+, c_-)$ and
$(\partial_t \mathcal{C}, \partial_t \mathcal{Q}) =
\mathrm{sobolevQnlEquiv}\ c\ \mu\ \Omega\ (\partial_t c_+, \partial_t c_-)$, the continuous
species weak formulation holds if and only if the continuous QNL weak formulation holds. -/
theorem isSpeciesVariationalSol_iff_isQnlVariationalSol (c : AdimPnpCoeff)
    (cPlus cMinus : TauCeti.W1p μ Ω 2) (phi : qnlPotentialSubspace μ Ω)
    (dtCPlus dtCMinus : TauCeti.W1p μ Ω 2)
    (hintPlus : ∀ v : TauCeti.W1p μ Ω 2,
      IntegrableOn (driftIntegrand cPlus (phi : TauCeti.W1p μ Ω 2) v) (Ω : Set E) μ)
    (hintMinus : ∀ v : TauCeti.W1p μ Ω 2,
      IntegrableOn (driftIntegrand cMinus (phi : TauCeti.W1p μ Ω 2) v) (Ω : Set E) μ) :
    IsSpeciesVariationalSol c cPlus cMinus phi dtCPlus dtCMinus ↔
      IsQnlVariationalSol c
        (sobolevQnlEquiv c μ Ω (cPlus, cMinus)).1
        (sobolevQnlEquiv c μ Ω (cPlus, cMinus)).2
        phi
        (sobolevQnlEquiv c μ Ω (dtCPlus, dtCMinus)).1
        (sobolevQnlEquiv c μ Ω (dtCPlus, dtCMinus)).2 := by
  rw [← isSpeciesGalerkinSol_top_iff, ← isQnlGalerkinSol_top_iff]
  exact isSpeciesGalerkinSol_iff_isQnlGalerkinSol c ⊤ ⊤
    ⟨cPlus, trivial⟩ ⟨cMinus, trivial⟩ ⟨phi, trivial⟩
    ⟨dtCPlus, trivial⟩ ⟨dtCMinus, trivial⟩
    (fun v ↦ hintPlus v.1) (fun v ↦ hintMinus v.1)

end VariationalFormulations

/-! ### 5. Vectorial Block-Operator DAE Similarity (`eq:vectorial1` vs. `eq:vectorial2`) -/

section VectorialBlockDAE

/-- Right $3 \times 3$ block QNL change-of-variables equivalence
$(c_+, c_-, \Phi) \mapsto (\mathcal{C}, \mathcal{Q}, \Phi)$ on $X_1 \times X_1 \times X_2$. -/
def qnlRightBlockEquiv (c : AdimPnpCoeff) (X₁ X₂ : Type*)
    [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup X₂] [Module ℝ X₂] :
    (X₁ × X₁ × X₂) ≃ₗ[ℝ] (X₁ × X₁ × X₂) where
  toFun q := ((moduleQnlEquiv c X₁ (q.1, q.2.1)).1, (moduleQnlEquiv c X₁ (q.1, q.2.1)).2, q.2.2)
  invFun q := (((moduleQnlEquiv c X₁).symm (q.1, q.2.1)).1,
    ((moduleQnlEquiv c X₁).symm (q.1, q.2.1)).2, q.2.2)
  left_inv q := by
    rcases q with ⟨q₁, q₂, q₃⟩
    have hl := (moduleQnlEquiv c X₁).left_inv (q₁, q₂)
    exact Prod.ext (congrArg (Prod.fst : X₁ × X₁ → X₁) hl)
      (Prod.ext (congrArg (Prod.snd : X₁ × X₁ → X₁) hl) rfl)
  right_inv q := by
    rcases q with ⟨q₁, q₂, q₃⟩
    have hr := (moduleQnlEquiv c X₁).right_inv (q₁, q₂)
    exact Prod.ext (congrArg (Prod.fst : X₁ × X₁ → X₁) hr)
      (Prod.ext (congrArg (Prod.snd : X₁ × X₁ → X₁) hr) rfl)
  map_add' p q := by
    apply Prod.ext
    · exact congrArg (Prod.fst : X₁ × X₁ → X₁)
        ((moduleQnlEquiv c X₁).map_add (p.1, p.2.1) (q.1, q.2.1))
    · apply Prod.ext
      · exact congrArg (Prod.snd : X₁ × X₁ → X₁)
          ((moduleQnlEquiv c X₁).map_add (p.1, p.2.1) (q.1, q.2.1))
      · rfl
  map_smul' r q := by
    apply Prod.ext
    · exact congrArg (Prod.fst : X₁ × X₁ → X₁)
        ((moduleQnlEquiv c X₁).map_smul r (q.1, q.2.1))
    · apply Prod.ext
      · exact congrArg (Prod.snd : X₁ × X₁ → X₁)
          ((moduleQnlEquiv c X₁).map_smul r (q.1, q.2.1))
      · rfl

@[simp, grind =]
theorem qnlRightBlockEquiv_apply (c : AdimPnpCoeff) {X₁ X₂ : Type*}
    [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup X₂] [Module ℝ X₂] (q : X₁ × X₁ × X₂) :
    qnlRightBlockEquiv c X₁ X₂ q =
      ((moduleQnlEquiv c X₁ (q.1, q.2.1)).1, (moduleQnlEquiv c X₁ (q.1, q.2.1)).2, q.2.2) :=
  rfl

/-- Left $3 \times 3$ block equation-combination equivalence mapping the species residual equations
$(R_+, R_-, R_\Phi)$ to $(m_+^{-1} R_+ + m_-^{-1} R_-, m_+^{-1} R_+ - m_-^{-1} R_-,
-\varepsilon^{-1} R_\Phi)$ on $Y_1 \times Y_1 \times Y_2$. -/
def qnlLeftBlockEquiv (c : AdimPnpCoeff) (Y₁ Y₂ : Type*)
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂] :
    (Y₁ × Y₁ × Y₂) ≃ₗ[ℝ] (Y₁ × Y₁ × Y₂) where
  toFun r := (c.mPlus⁻¹ • r.1 + c.mMinus⁻¹ • r.2.1,
    c.mPlus⁻¹ • r.1 - c.mMinus⁻¹ • r.2.1,
    (-c.eps⁻¹) • r.2.2)
  invFun s := ((c.mPlus / 2) • (s.1 + s.2.1),
    (c.mMinus / 2) • (s.1 - s.2.1),
    (-c.eps) • s.2.2)
  left_inv r := by
    dsimp only
    have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
    have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
    have he : c.eps ≠ 0 := c.eps_pos.ne'
    have hp : (c.mPlus / 2) * (2 * c.mPlus⁻¹) = 1 := by field_simp
    have hq : (c.mMinus / 2) * (2 * c.mMinus⁻¹) = 1 := by field_simp
    apply Prod.ext
    · have hadd : (c.mPlus⁻¹ • r.1 + c.mMinus⁻¹ • r.2.1) +
          (c.mPlus⁻¹ • r.1 - c.mMinus⁻¹ • r.2.1) = (2 * c.mPlus⁻¹) • r.1 := by module
      rw [hadd, smul_smul, hp, one_smul]
    · apply Prod.ext
      · have hsub : (c.mPlus⁻¹ • r.1 + c.mMinus⁻¹ • r.2.1) -
            (c.mPlus⁻¹ • r.1 - c.mMinus⁻¹ • r.2.1) = (2 * c.mMinus⁻¹) • r.2.1 := by module
        rw [hsub, smul_smul, hq, one_smul]
      · simp only [neg_smul, smul_neg, smul_smul, neg_mul, neg_neg, mul_inv_cancel₀ he, one_smul]
  right_inv s := by
    dsimp only
    have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
    have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
    have he : c.eps ≠ 0 := c.eps_pos.ne'
    have hp : c.mPlus⁻¹ * (c.mPlus / 2) = 1 / 2 := by field_simp
    have hq : c.mMinus⁻¹ * (c.mMinus / 2) = 1 / 2 := by field_simp
    apply Prod.ext
    · rw [smul_smul, hp, smul_smul, hq]
      module
    · apply Prod.ext
      · rw [smul_smul, hp, smul_smul, hq]
        module
      · simp only [neg_smul, smul_neg, smul_smul, neg_mul, neg_neg, inv_mul_cancel₀ he, one_smul]
  map_add' r s := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add]; module
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' a r := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul]
      rw [show a * c.mPlus⁻¹ = c.mPlus⁻¹ * a from mul_comm _ _,
        show a * c.mMinus⁻¹ = c.mMinus⁻¹ * a from mul_comm _ _]
    · apply Prod.ext
      · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_smul]
        rw [show a * c.mPlus⁻¹ = c.mPlus⁻¹ * a from mul_comm _ _,
          show a * c.mMinus⁻¹ = c.mMinus⁻¹ * a from mul_comm _ _]
      · simp only [Prod.smul_snd, RingHom.id_apply, smul_smul]
        rw [show a * (-c.eps⁻¹) = (-c.eps⁻¹) * a from mul_comm _ _]

@[simp, grind =]
theorem qnlLeftBlockEquiv_apply (c : AdimPnpCoeff) {Y₁ Y₂ : Type*}
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂] (r : Y₁ × Y₁ × Y₂) :
    qnlLeftBlockEquiv c Y₁ Y₂ r =
      (c.mPlus⁻¹ • r.1 + c.mMinus⁻¹ • r.2.1,
        c.mPlus⁻¹ • r.1 - c.mMinus⁻¹ • r.2.1,
        (-c.eps⁻¹) • r.2.2) :=
  rfl

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup X₂] [Module ℝ X₂]
  [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]

/-- Block singular DAE mass operator $\mathbb{B}_{\mathrm{spec}} = \mathrm{diag}(B_V, B_V, 0)$
for the species formulation (`eq:vectorial1`). -/
def speciesBlockMass (B_V : X₁ →ₗ[ℝ] Y₁) :
    (X₁ × X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₁ × Y₂) where
  toFun u := (B_V u.1, B_V u.2.1, 0)
  map_add' u v := by simp
  map_smul' r u := by simp

@[simp, grind =]
theorem speciesBlockMass_apply (B_V : X₁ →ₗ[ℝ] Y₁) (u : X₁ × X₁ × X₂) :
    speciesBlockMass (X₂ := X₂) (Y₂ := Y₂) B_V u = (B_V u.1, B_V u.2.1, 0) :=
  rfl

/-- Block singular DAE mass operator
$\mathbb{B}_{\mathrm{qnl}} = \mathrm{diag}(B_V, \varepsilon B_V, 0)$ for the QNL formulation
(`eq:vectorial2`). -/
def qnlBlockMass (c : AdimPnpCoeff) (B_V : X₁ →ₗ[ℝ] Y₁) :
    (X₁ × X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₁ × Y₂) where
  toFun u := (B_V u.1, c.eps • B_V u.2.1, 0)
  map_add' u v := by simp [smul_add]
  map_smul' r u := by simp [smul_comm r c.eps]

@[simp, grind =]
theorem qnlBlockMass_apply (c : AdimPnpCoeff) (B_V : X₁ →ₗ[ℝ] Y₁) (u : X₁ × X₁ × X₂) :
    qnlBlockMass (X₂ := X₂) (Y₂ := Y₂) c B_V u = (B_V u.1, c.eps • B_V u.2.1, 0) :=
  rfl

/-- Block spatial operator $\Theta_{\mathrm{spec}}[w_+, w_-]$ of the species semi-discrete
DAE system (`eq:vectorial1`). -/
def speciesBlockOp (c : AdimPnpCoeff)
    (L_V : X₁ →ₗ[ℝ] Y₁) (H_V : X₁ →ₗ[ℝ] (X₂ →ₗ[ℝ] Y₁))
    (B_Q : X₁ →ₗ[ℝ] Y₂) (L_Q : X₂ →ₗ[ℝ] Y₂)
    (wPlus wMinus : X₁) : (X₁ × X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₁ × Y₂) where
  toFun u :=
    ((-c.dPlus) • L_V u.1 - c.dPlus • H_V wPlus u.2.2,
     (-c.dMinus) • L_V u.2.1 + c.dMinus • H_V wMinus u.2.2,
     c.mPlus⁻¹ • B_Q u.1 - c.mMinus⁻¹ • B_Q u.2.1 - c.eps • L_Q u.2.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> module
  map_smul' r u := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
      Prod.mk.injEq, smul_add, smul_sub, smul_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm r (-c.dPlus), mul_comm r c.dPlus]
    · rw [mul_comm r (-c.dMinus), mul_comm r c.dMinus]
    · rw [mul_comm r c.mPlus⁻¹, mul_comm r c.mMinus⁻¹, mul_comm r c.eps]

@[simp, grind =]
theorem speciesBlockOp_apply (c : AdimPnpCoeff)
    (L_V : X₁ →ₗ[ℝ] Y₁) (H_V : X₁ →ₗ[ℝ] (X₂ →ₗ[ℝ] Y₁))
    (B_Q : X₁ →ₗ[ℝ] Y₂) (L_Q : X₂ →ₗ[ℝ] Y₂)
    (wPlus wMinus : X₁) (u : X₁ × X₁ × X₂) :
    speciesBlockOp c L_V H_V B_Q L_Q wPlus wMinus u =
      ((-c.dPlus) • L_V u.1 - c.dPlus • H_V wPlus u.2.2,
       (-c.dMinus) • L_V u.2.1 + c.dMinus • H_V wMinus u.2.2,
       c.mPlus⁻¹ • B_Q u.1 - c.mMinus⁻¹ • B_Q u.2.1 - c.eps • L_Q u.2.2) :=
  rfl

/-- Block spatial operator $\Theta_{\mathrm{qnl}}[W_{\mathcal{C}}, W_{\mathcal{Q}}]$ of the QNL
semi-discrete DAE system (`eq:vectorial2`). -/
def qnlBlockOp (c : AdimPnpCoeff)
    (L_V : X₁ →ₗ[ℝ] Y₁) (H_V : X₁ →ₗ[ℝ] (X₂ →ₗ[ℝ] Y₁))
    (B_Q : X₁ →ₗ[ℝ] Y₂) (L_Q : X₂ →ₗ[ℝ] Y₂)
    (wCapC wCapQ : X₁) : (X₁ × X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₁ × Y₂) where
  toFun u :=
    ((-c.dTilde) • L_V u.1 - (c.eps * c.dHat) • L_V u.2.1 -
        H_V (c.dHat • wCapC + (c.eps * c.dTilde) • wCapQ) u.2.2,
     (-c.dHat) • L_V u.1 - (c.eps * c.dTilde) • L_V u.2.1 -
        H_V (c.dTilde • wCapC + (c.eps * c.dHat) • wCapQ) u.2.2,
     -B_Q u.2.1 + L_Q u.2.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> module
  map_smul' r u := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
      Prod.mk.injEq, smul_add, smul_sub, smul_neg, smul_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm r (-c.dTilde), mul_comm r (c.eps * c.dHat)]
    · rw [mul_comm r (-c.dHat), mul_comm r (c.eps * c.dTilde)]
    · trivial

@[simp, grind =]
theorem qnlBlockOp_apply (c : AdimPnpCoeff)
    (L_V : X₁ →ₗ[ℝ] Y₁) (H_V : X₁ →ₗ[ℝ] (X₂ →ₗ[ℝ] Y₁))
    (B_Q : X₁ →ₗ[ℝ] Y₂) (L_Q : X₂ →ₗ[ℝ] Y₂)
    (wCapC wCapQ : X₁) (u : X₁ × X₁ × X₂) :
    qnlBlockOp c L_V H_V B_Q L_Q wCapC wCapQ u =
      ((-c.dTilde) • L_V u.1 - (c.eps * c.dHat) • L_V u.2.1 -
          H_V (c.dHat • wCapC + (c.eps * c.dTilde) • wCapQ) u.2.2,
       (-c.dHat) • L_V u.1 - (c.eps * c.dTilde) • L_V u.2.1 -
          H_V (c.dTilde • wCapC + (c.eps * c.dHat) • wCapQ) u.2.2,
       -B_Q u.2.1 + L_Q u.2.2) :=
  rfl

/-- Exact block mass conjugation
$S \circ \mathbb{B}_{\mathrm{spec}} = \mathbb{B}_{\mathrm{qnl}} \circ T$. -/
theorem blockMass_qnl_conj (c : AdimPnpCoeff) (B_V : X₁ →ₗ[ℝ] Y₁) (u : X₁ × X₁ × X₂) :
    qnlLeftBlockEquiv c Y₁ Y₂ (speciesBlockMass (X₂ := X₂) (Y₂ := Y₂) B_V u) =
      qnlBlockMass c B_V (qnlRightBlockEquiv c X₁ X₂ u) := by
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  simp only [qnlLeftBlockEquiv_apply, qnlRightBlockEquiv_apply, speciesBlockMass_apply,
    qnlBlockMass_apply, moduleQnlEquiv_apply, map_add, map_sub, map_smul, smul_zero]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rw [smul_smul, mul_inv_cancel₀ he, one_smul]
    · rfl

/-- Exact block spatial-operator conjugation
$S \circ \Theta_{\mathrm{spec}}[w_+, w_-] =
\Theta_{\mathrm{qnl}}[W_{\mathcal{C}}, W_{\mathcal{Q}}] \circ T$. -/
theorem blockOp_qnl_conj (c : AdimPnpCoeff)
    (L_V : X₁ →ₗ[ℝ] Y₁) (H_V : X₁ →ₗ[ℝ] (X₂ →ₗ[ℝ] Y₁))
    (B_Q : X₁ →ₗ[ℝ] Y₂) (L_Q : X₂ →ₗ[ℝ] Y₂)
    (wPlus wMinus : X₁) (u : X₁ × X₁ × X₂) :
    qnlLeftBlockEquiv c Y₁ Y₂
        (speciesBlockOp c L_V H_V B_Q L_Q wPlus wMinus u) =
      qnlBlockOp c L_V H_V B_Q L_Q
        (moduleQnlEquiv c X₁ (wPlus, wMinus)).1
        (moduleQnlEquiv c X₁ (wPlus, wMinus)).2
        (qnlRightBlockEquiv c X₁ X₂ u) := by
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  have hd1 := moduleQnl_diffusion_recomb c u.1 u.2.1
  have hd2 := moduleQnl_drift_recomb c u.1 u.2.1
  have hw1 := moduleQnl_drift_recomb c wPlus wMinus
  have hw2 := moduleQnl_diffusion_recomb c wPlus wMinus
  have hL1 : L_V (c.dTilde • (moduleQnlEquiv c X₁ (u.1, u.2.1)).1 +
      (c.eps * c.dHat) • (moduleQnlEquiv c X₁ (u.1, u.2.1)).2) =
      (c.dPlus * c.mPlus⁻¹) • L_V u.1 + (c.dMinus * c.mMinus⁻¹) • L_V u.2.1 := by
    rw [hd1, map_add, map_smul, map_smul]
  have hL2 : L_V (c.dHat • (moduleQnlEquiv c X₁ (u.1, u.2.1)).1 +
      (c.eps * c.dTilde) • (moduleQnlEquiv c X₁ (u.1, u.2.1)).2) =
      (c.dPlus * c.mPlus⁻¹) • L_V u.1 - (c.dMinus * c.mMinus⁻¹) • L_V u.2.1 := by
    rw [hd2, map_sub, map_smul, map_smul]
  simp only [qnlLeftBlockEquiv_apply, qnlRightBlockEquiv_apply, speciesBlockOp_apply,
    qnlBlockOp_apply]
  apply Prod.ext
  · rw [hw1, map_sub, map_smul, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]
    have hL : (-c.dTilde) • L_V (moduleQnlEquiv c X₁ (u.1, u.2.1)).1 -
        (c.eps * c.dHat) • L_V (moduleQnlEquiv c X₁ (u.1, u.2.1)).2 =
        -((c.dPlus * c.mPlus⁻¹) • L_V u.1 + (c.dMinus * c.mMinus⁻¹) • L_V u.2.1) := by
      rw [← hL1, map_add, map_smul, map_smul]
      module
    rw [hL]
    simp only [smul_sub, smul_add, smul_smul]
    module
  · apply Prod.ext
    · simp only [hw2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      have hL : (-c.dHat) • L_V (moduleQnlEquiv c X₁ (u.1, u.2.1)).1 -
          (c.eps * c.dTilde) • L_V (moduleQnlEquiv c X₁ (u.1, u.2.1)).2 =
          -((c.dPlus * c.mPlus⁻¹) • L_V u.1 - (c.dMinus * c.mMinus⁻¹) • L_V u.2.1) := by
        rw [← hL2, map_add, map_smul, map_smul]
        module
      rw [hL]
      simp only [smul_sub, smul_add, smul_smul]
      module
    · simp only [moduleQnlEquiv_apply, map_sub, map_smul, neg_smul, smul_sub, smul_smul,
        neg_mul, inv_mul_cancel₀ he, one_smul]
      module

/-- **Vectorial Block DAE Equivalence (`eq:vectorial1` $\iff$ `eq:vectorial2`)**: the species
semi-discrete vectorial DAE $\mathbb{B}_{\mathrm{spec}} \partial_t \mathbf{Q}_{\mathrm{spec}} =
\Theta_{\mathrm{spec}}[\mathbf{Q}_{\mathrm{spec}}]\mathbf{Q}_{\mathrm{spec}}$ holds if and only
if the QNL vectorial DAE $\mathbb{B}_{\mathrm{qnl}} \partial_t \mathbf{Q}_{\mathrm{qnl}} =
\Theta_{\mathrm{qnl}}[\mathbf{Q}_{\mathrm{qnl}}]\mathbf{Q}_{\mathrm{qnl}}$ holds under the
block QNL transformation $\mathbf{Q}_{\mathrm{qnl}} = T(\mathbf{Q}_{\mathrm{spec}})$. -/
theorem speciesVectorialDAE_iff_qnlVectorialDAE (c : AdimPnpCoeff)
    (B_V : X₁ →ₗ[ℝ] Y₁) (L_V : X₁ →ₗ[ℝ] Y₁) (H_V : X₁ →ₗ[ℝ] (X₂ →ₗ[ℝ] Y₁))
    (B_Q : X₁ →ₗ[ℝ] Y₂) (L_Q : X₂ →ₗ[ℝ] Y₂)
    (stateSpec dtStateSpec : X₁ × X₁ × X₂) :
    speciesBlockMass (X₂ := X₂) (Y₂ := Y₂) B_V dtStateSpec =
        speciesBlockOp c L_V H_V B_Q L_Q stateSpec.1 stateSpec.2.1 stateSpec ↔
      qnlBlockMass c B_V (qnlRightBlockEquiv c X₁ X₂ dtStateSpec) =
        qnlBlockOp c L_V H_V B_Q L_Q
          (qnlRightBlockEquiv c X₁ X₂ stateSpec).1
          (qnlRightBlockEquiv c X₁ X₂ stateSpec).2.1
          (qnlRightBlockEquiv c X₁ X₂ stateSpec) := by
  rw [← (qnlLeftBlockEquiv c Y₁ Y₂).injective.eq_iff,
    blockMass_qnl_conj c B_V dtStateSpec,
    blockOp_qnl_conj c L_V H_V B_Q L_Q stateSpec.1 stateSpec.2.1 stateSpec]
  rfl

end VectorialBlockDAE

/-! ### 6. One-Dimensional Mesh Péclet Stability Condition (`eq:pec`--`eq:pec3`) -/

section PecletStability

/-- Sharp equivalence between the concentration-to-Debye threshold
$c / m < 2 h^{-2} \varepsilon$ (`eq:pec3`) and the Péclet bound
$h \varepsilon^{-1} (c / m) < 2 / h$ (`eq:pec`, `eq:pec2`) for positive mesh size $h > 0$,
Debye parameter $\varepsilon > 0$, and molar mass ratio $m > 0$. -/
theorem peclet_threshold_iff {h eps m c : ℝ} (hh : 0 < h) (heps : 0 < eps) :
    c / m < 2 * h ^ (-2 : ℤ) * eps ↔ h * eps⁻¹ * (c / m) < 2 / h := by
  have hh_ne : h ≠ 0 := hh.ne'
  have he_ne : eps ≠ 0 := heps.ne'
  have hpos : 0 < eps * h⁻¹ := mul_pos heps (inv_pos.mpr hh)
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  constructor
  · intro hc
    have hmul : (c / m) * (h * eps⁻¹) < (2 * (h ^ 2)⁻¹ * eps) * (h * eps⁻¹) :=
      mul_lt_mul_of_pos_right hc (mul_pos hh (inv_pos.mpr heps))
    have h1 : (c / m) * (h * eps⁻¹) = h * eps⁻¹ * (c / m) := by ring
    have h2 : (2 * (h ^ 2)⁻¹ * eps) * (h * eps⁻¹) = 2 / h := by
      field_simp
    linarith
  · intro hp
    have hmul : (h * eps⁻¹ * (c / m)) * (eps * h⁻¹) < (2 / h) * (eps * h⁻¹) :=
      mul_lt_mul_of_pos_right hp hpos
    have h1 : (h * eps⁻¹ * (c / m)) * (eps * h⁻¹) = c / m := by
      field_simp
    have h2 : (2 / h) * (eps * h⁻¹) = 2 * (h ^ 2)⁻¹ * eps := by
      field_simp
    linarith

/-- **1D Mesh Péclet Stability Bound (`eq:pec`, `eq:pec2`, `eq:pec3`)**: for positive mesh step
$h > 0$, Debye parameter $\varepsilon > 0$, and molar mass $m > 0$, if the discrete electric field
satisfies $|\partial_x \Phi| \le h \varepsilon^{-1} (c / m)$ and the concentration satisfies
$c / m < 2 h^{-2} \varepsilon$, then the mesh Péclet stability condition $|\partial_x \Phi| < 2 / h$
holds. -/
theorem peclet_concentration_bound {h eps m c dPhi : ℝ}
    (hh : 0 < h) (heps : 0 < eps)
    (hgrad : |dPhi| ≤ h * eps⁻¹ * (c / m))
    (hconc : c / m < 2 * h ^ (-2 : ℤ) * eps) :
    |dPhi| < 2 / h :=
  lt_of_le_of_lt hgrad ((peclet_threshold_iff hh heps).mp hconc)

/-- Equivalent Debye-parameter lower bound $\frac{c}{2m} h^2 < \varepsilon$ for the 1D mesh
Péclet threshold $c / m < 2 h^{-2} \varepsilon$. -/
theorem peclet_debye_step_iff {h eps m c : ℝ} (hh : 0 < h) :
    c / m < 2 * h ^ (-2 : ℤ) * eps ↔ (c / m) * h ^ 2 / 2 < eps := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hh2_ne : h ^ 2 ≠ 0 := hh2.ne'
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  constructor
  · intro hc
    have hmul : (c / m) * (h ^ 2 / 2) < (2 * (h ^ 2)⁻¹ * eps) * (h ^ 2 / 2) :=
      mul_lt_mul_of_pos_right hc (div_pos hh2 (by norm_num))
    have h1 : (c / m) * (h ^ 2 / 2) = (c / m) * h ^ 2 / 2 := by ring
    have h2 : (2 * (h ^ 2)⁻¹ * eps) * (h ^ 2 / 2) = eps := by
      field_simp
    linarith
  · intro he
    have hmul : ((c / m) * h ^ 2 / 2) * (2 * (h ^ 2)⁻¹) < eps * (2 * (h ^ 2)⁻¹) :=
      mul_lt_mul_of_pos_right he (mul_pos (by norm_num) (inv_pos.mpr hh2))
    have h1 : ((c / m) * h ^ 2 / 2) * (2 * (h ^ 2)⁻¹) = c / m := by
      field_simp
    have h2 : eps * (2 * (h ^ 2)⁻¹) = 2 * (h ^ 2)⁻¹ * eps := by ring
    linarith

end PecletStability

/-- Counterexample showing that for any `AdimPnpCoeff` with $\varepsilon = 1$ (such as the Table 1
parameters `tableOneCoeff 1` where $m_+ = 23$ and $m_- = 265$), omitting the species mass
reciprocals $m_+^{-1}, m_-^{-1}$ and negated Laplacian sign $-\varepsilon \mathbb{L}$ in the third
row of `eq:vectorial1` fails to conjugate to `qnlBlockOp` ($0 \neq m_+^{-1} + 1$, which equals
$24/23$ on `tableOneCoeff 1`). -/
theorem vectorial1_unscaled_third_row_counterexample (c : AdimPnpCoeff) (heps : c.eps = 1) :
    let u : ℝ × ℝ × ℝ := (-1, 0, 1)
    (-c.eps⁻¹) • (u.1 - u.2.1 + c.eps • u.2.2) ≠
      -(moduleQnlEquiv c ℝ (u.1, u.2.1)).2 + u.2.2 := by
  dsimp only
  simp only [moduleQnlEquiv_apply, heps, inv_one, smul_eq_mul]
  intro heq
  ring_nf at heq
  have hpos : 0 < c.mPlus⁻¹ := inv_pos.mpr c.mPlus_pos
  linarith

end Papers.arxiv_2511_07964
