module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, "Realizability-preserving monolithic convex
limiting in continuous Galerkin discretizations of the M1 model of radiative transfer",
arXiv:2509.07689, https://arxiv.org/abs/2509.07689. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_07689.LowOrderIDP

/-!
# Monolithic Convex Limiting (MCL) for Continuous Galerkin $M_1$ Discretizations

This module formalizes Section 4 (`\label{sec:MCL}`, lines 665–836) of `arXiv:2509.07689`,
constructing the two-step monolithic convex limiting (MCL) algorithm for high-order continuous
Galerkin (CG) discretizations of the $M_1$ model and proving that the resulting fully discrete
flux-corrected scheme (`\eqref{eq:fullydiscreteMCL}`) preserves the convex realizable cone
`realizableSet d` ($\mathcal{R}_1$).

## Main declarations

- **Antidiffusive fluxes & target bar states (`\eqref{eq:CGADF}`–`\eqref{target2}`)**:
  `Papers.«arxiv-2509.07689».rawCGAntidiffusiveFlux`,
  `Papers.«arxiv-2509.07689».rawAntidiffusiveFlux`,
  `Papers.«arxiv-2509.07689».rawAntidiffusiveFlux_skew`,
  `Papers.«arxiv-2509.07689».sum_strictStencil_rawAntidiffusiveFlux_eq_zero`,
  `Papers.«arxiv-2509.07689».highOrderBarState`,
  `Papers.«arxiv-2509.07689».lowOrderFlux_add_antidiffusive_eq_highOrderBarState`.
- **Step 1: Componentwise monolithic convex limiting
(`\eqref{eq:localbp}`–`\eqref{eq:limitedfluxes}`)**:
  `Papers.«arxiv-2509.07689».localBoundMax`,
  `Papers.«arxiv-2509.07689».localBoundMin`,
  `Papers.«arxiv-2509.07689».componentLimitedFlux`,
  `Papers.«arxiv-2509.07689».componentLimitedBarState`,
  `Papers.«arxiv-2509.07689».componentLimitedFlux_skew`,
  `Papers.«arxiv-2509.07689».componentLimitedBarState_mem_Icc`,
  `Papers.«arxiv-2509.07689».vectorComponentLimitedFlux`,
  `Papers.«arxiv-2509.07689».vectorComponentLimitedBarState`,
  `Papers.«arxiv-2509.07689».vectorComponentLimitedFlux_skew`,
  `Papers.«arxiv-2509.07689».vectorComponentLimitedBarState_fst_pos`.
- **Step 2: Synchronized IDP velocity fix & Main Theorem
(`\eqref{eq:HOIDPbarstats}`–`\eqref{eq:pij<qij}`)**:
  `Papers.«arxiv-2509.07689».mclQuadPoly`,
  `Papers.«arxiv-2509.07689».mclSlackQ`,
  `Papers.«arxiv-2509.07689».mclLinearBoundR`,
  `Papers.«arxiv-2509.07689».mclDefaultEps`,
  `Papers.«arxiv-2509.07689».mclTightSlackQ`,
  `Papers.«arxiv-2509.07689».mclCorrectionFactor`,
  `Papers.«arxiv-2509.07689».mclIDPFlux`,
  `Papers.«arxiv-2509.07689».mclIDPBarState`,
  `Papers.«arxiv-2509.07689».mclCorrectionFactor_symm`,
  `Papers.«arxiv-2509.07689».mclIDPFlux_skew`,
  `Papers.«arxiv-2509.07689».mclQuadPoly_le_mul_linearBoundR`,
  `Papers.«arxiv-2509.07689».mclQuadPoly_correctionFactor_lt_slackQ`,
  `Papers.«arxiv-2509.07689».mclIDPBarState_mem_realizableSet`,
  `Papers.«arxiv-2509.07689».fullMCLStage`,
  `Papers.«arxiv-2509.07689».fullMCLStage_mem_realizableSet`,
  `Papers.«arxiv-2509.07689».sspRK2HeunMCLStage_mem_realizableSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.07689`), Section 4:
- Consistent-to-low-order antidiffusive fluxes `\eqref{eq:CGADF}`, `\eqref{eq:rawADF}`, target
  scheme `\eqref{target}`, and high-order bar-state form `\eqref{target2}` (lines 667–705):
  `rawCGAntidiffusiveFlux`, `rawAntidiffusiveFlux`, `rawAntidiffusiveFlux_skew`,
  `highOrderBarState`, `lowOrderFlux_add_antidiffusive_eq_highOrderBarState`.
- Componentwise bounds `\eqref{eq:localbounds}`, local maximum principle
`\eqref{eq:localbp}`–`\eqref{eq:fluxbounds}`,
  and limited fluxes `\eqref{eq:limitedfluxes}` (lines 726–770): `localBoundMax`, `localBoundMin`,
  `componentLimitedFlux`, `componentLimitedBarState`, `componentLimitedFlux_skew`,
  `componentLimitedBarState_mem_Icc`, `vectorComponentLimitedFlux`,
  `vectorComponentLimitedBarState`.
- Synchronized IDP fix `\eqref{eq:HOIDPbarstats}`–`\eqref{eq:pij<qij}` (lines 776–832):
  `mclQuadPoly`, `mclSlackQ`, `mclLinearBoundR`, `mclTightSlackQ`, `mclCorrectionFactor`,
  `mclIDPFlux`, `mclIDPBarState`, `mclQuadPoly_correctionFactor_lt_slackQ`,
  `mclIDPBarState_mem_realizableSet`.
- Fully discrete flux-corrected MCL scheme `\eqref{eq:fullydiscreteMCL}` (lines 720–722 & 833–836):
  `fullMCLStage`, `fullMCLStage_mem_realizableSet`.

## Formalization notes

- In `main.tex` line 717, item 3 misprints skew-symmetry of the limited flux as `f_{ij}^* =
-f_{ij}^*`
  instead of `f_{ji}^* = -f_{ij}^*` (as written in line 688 and line 734). Both
  `componentLimitedFlux_skew` and `mclIDPFlux_skew` formalize `f_{ji}^* = -f_{ij}^*`.
- In `main.tex` line 804, the linear coefficient of `P_{ij}(\alpha)` is misprinted with the
  prelimited bar state `\bar{u}_{ij}^*` (`\bar{\boldsymbol{\psi}}_{ij}^{(1),*} \cdot
  \mathbf{f}_{ij}^{*(1)} - \bar{\psi}_{ij}^{(0),*} f_{ij}^{*(0)}`)
  instead of the low-order bar state `\bar{u}_{ij}` (`\bar{\boldsymbol{\psi}}_{ij}^{(1)} \cdot
  \mathbf{f}_{ij}^{*(1)} - \bar{\psi}_{ij}^{(0)} f_{ij}^{*(0)}`).
  Expanding `|\bar{\boldsymbol{\psi}}_{ij}^{(1)} + \frac{\alpha}{2
  d_{ij}}\mathbf{f}_{ij}^{*(1)}|^2 < (\bar{\psi}_{ij}^{(0)} + \frac{\alpha}{2 d_{ij}}
  f_{ij}^{*(0)})^2`
  with `Q_{ij} = (2 d_{ij})^2 ((\bar{\psi}_{ij}^{(0)})^2 - |\bar{\boldsymbol{\psi}}_{ij}^{(1)}|^2)`
  requires the low-order bar state `\bar{u}_{ij}` in `P_{ij}(\alpha)`. `mclQuadPoly` and
  `mclLinearBoundR` use the mathematically exact low-order bar state `\bar{u}_{ij}`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2509_07689

/-! ### 1. Antidiffusive Fluxes and High-Order Bar States (`\eqref{eq:CGADF}`–`\eqref{target2}`) -/

section AntidiffusiveFluxes

variable {d : ℕ}

/-- Raw CG antidiffusive flux decomposing the difference between consistent and low-order
residuals (`\eqref{eq:CGADF}`, line 669):
`f_{ij} = m_{ij} (\dot{u}_i - \dot{u}_j) + (d_{ij} + m_{ij}^\sigma) (u_i - u_j)`. -/
def rawCGAntidiffusiveFlux (m_ij d_ij m_σij : ℝ) (u_i u_j uDot_i uDot_j : State d) : State d :=
  m_ij • (uDot_i - uDot_j) + (d_ij + m_σij) • (u_i - u_j)

/-- Definitional unfolding of `rawCGAntidiffusiveFlux`. -/
theorem rawCGAntidiffusiveFlux_def (m_ij d_ij m_σij : ℝ) (u_i u_j uDot_i uDot_j : State d) :
    rawCGAntidiffusiveFlux m_ij d_ij m_σij u_i u_j uDot_i uDot_j =
      m_ij • (uDot_i - uDot_j) + (d_ij + m_σij) • (u_i - u_j) :=
  rfl

/-- Modified raw antidiffusive flux using lumped nodal time derivatives `\dot{u}_i^L`
(`\eqref{eq:rawADF}`, line 682):
`f_{ij}^s = m_{ij} (\dot{u}_i^L - \dot{u}_j^L) + (d_{ij} + m_{ij}^\sigma) (u_i - u_j)`. -/
def rawAntidiffusiveFlux (m_ij d_ij m_σij : ℝ) (u_i u_j uDotL_i uDotL_j : State d) : State d :=
  rawCGAntidiffusiveFlux m_ij d_ij m_σij u_i u_j uDotL_i uDotL_j

/-- Definitional unfolding of `rawAntidiffusiveFlux`. -/
theorem rawAntidiffusiveFlux_def (m_ij d_ij m_σij : ℝ) (u_i u_j uDotL_i uDotL_j : State d) :
    rawAntidiffusiveFlux m_ij d_ij m_σij u_i u_j uDotL_i uDotL_j =
      m_ij • (uDotL_i - uDotL_j) + (d_ij + m_σij) • (u_i - u_j) :=
  rfl

/-- Skew-symmetry of `rawAntidiffusiveFlux` (line 688): `f_{ji}^s = -f_{ij}^s` whenever
`m_{ji} = m_{ij}`, `d_{ji} = d_{ij}`, and `m_{ji}^\sigma = m_{ij}^\sigma`. -/
theorem rawAntidiffusiveFlux_skew {m_ij m_ji d_ij d_ji m_σij m_σji : ℝ}
    (hm : m_ji = m_ij) (hd : d_ji = d_ij) (hσ : m_σji = m_σij)
    (u_i u_j uDotL_i uDotL_j : State d) :
    rawAntidiffusiveFlux m_ji d_ji m_σji u_j u_i uDotL_j uDotL_i =
      -rawAntidiffusiveFlux m_ij d_ij m_σij u_i u_j uDotL_i uDotL_j := by
  rw [rawAntidiffusiveFlux_def, rawAntidiffusiveFlux_def, hm, hd, hσ,
    ← neg_sub uDotL_i uDotL_j, ← neg_sub u_i u_j, smul_neg, smul_neg, neg_add]

/-- Global conservation of skew-symmetric edge fluxes over strict stencils:
if `f_{ji} = -f_{ij}` on `strictStencil φ i`, then `\sum_i \sum_{j \in \mathcal{N}_i^*} f_{ij} =
0`. -/
theorem sum_strictStencil_skew_eq_zero {I : Type*} [Fintype I]
    {φ : I → Vec d → ℝ} {f : I → I → State d}
    (hf : ∀ i j, j ∈ strictStencil φ i → f j i = -f i j) :
    ∑ i : I, ∑ j ∈ strictStencil φ i, f i j = 0 := by
  classical
  have hrewrite :
      ∑ i : I, ∑ j ∈ strictStencil φ i, f i j =
        ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.2 ∈ strictStencil φ p.1), f p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hswap :
      ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.2 ∈ strictStencil φ p.1), f p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.2 ∈ strictStencil φ p.1), f p.2 p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact mem_strictStencil_comm.mp hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact mem_strictStencil_comm.mp hp
    · intro _ _
      rfl
  have hneg :
      ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.2 ∈ strictStencil φ p.1), f p.2 p.1 =
        -(∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.2 ∈ strictStencil φ p.1), f p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hf p.1 p.2 hp
  have htwice :
      (∑ i : I, ∑ j ∈ strictStencil φ i, f i j) +
        (∑ i : I, ∑ j ∈ strictStencil φ i, f i j) = 0 := by
    conv_lhs => rhs; rw [hrewrite, hswap, hneg, ← hrewrite]
    exact add_neg_cancel _
  have htwo : (2 : ℝ) • ∑ i : I, ∑ j ∈ strictStencil φ i, f i j = 0 := by
    rw [two_smul]
    exact htwice
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- High-order / limited bar state `\bar{u}_{ij}^* = \bar{u}_{ij} + \frac{f_{ij}^*}{2 d_{ij}}`
(`\eqref{target2}`, line 705 and `\eqref{eq:limitedbarstates}`, line 711). -/
def highOrderBarState (d_ij : ℝ) (c_ij : Vec d) (u_i u_j f_ij : State d) : State d :=
  lowOrderBarState d_ij c_ij u_i u_j + (1 / (2 * d_ij)) • f_ij

/-- Definitional unfolding of `highOrderBarState`. -/
theorem highOrderBarState_def (d_ij : ℝ) (c_ij : Vec d) (u_i u_j f_ij : State d) :
    highOrderBarState d_ij c_ij u_i u_j f_ij =
      lowOrderBarState d_ij c_ij u_i u_j + (1 / (2 * d_ij)) • f_ij :=
  rfl

/-- Target / flux-corrected bar-state identity (`\eqref{target2}`, lines 700–702):
for `d_{ij} ≠ 0`, `2 d_{ij} (\bar{u}_{ij} - u_i) + f_{ij} = 2 d_{ij} (\bar{u}_{ij}^* - u_i)`. -/
theorem lowOrderFlux_add_antidiffusive_eq_highOrderBarState {d_ij : ℝ} (hd : d_ij ≠ 0)
    (c_ij : Vec d) (u_i u_j f_ij : State d) :
    (2 * d_ij) • (lowOrderBarState d_ij c_ij u_i u_j - u_i) + f_ij =
      (2 * d_ij) • (highOrderBarState d_ij c_ij u_i u_j f_ij - u_i) := by
  have h1 : highOrderBarState d_ij c_ij u_i u_j f_ij - u_i =
      (lowOrderBarState d_ij c_ij u_i u_j - u_i) + (1 / (2 * d_ij)) • f_ij := by
    rw [highOrderBarState_def]; abel
  rw [h1, smul_add, smul_smul, mul_one_div_cancel (mul_ne_zero two_ne_zero hd), one_smul]

end AntidiffusiveFluxes

/-! ### 2. Step 1: Componentwise Monolithic Convex Limiting
(`\eqref{eq:localbp}`–`\eqref{eq:limitedfluxes}`) -/

section ComponentwiseLimiting

variable {I : Type*} {d : ℕ}

/-- Upper local bound `\phi_i^{\max} = \max\{\max_{j \in \mathcal{N}_i} \phi_j, \max_{j \in
\mathcal{N}_i^*} \bar{\phi}_{ij}\}`
(`\eqref{eq:localbounds}`, line 737). -/
def localBoundMax [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) (i : I) : ℝ :=
  max ((insert i (stencil φ i)).sup' (Finset.insert_nonempty i _) φVal)
    ((insert i (strictStencil φ i)).sup' (Finset.insert_nonempty i _)
      fun j ↦ if j = i then φVal i else barVal i j)

/-- Lower local bound `\phi_i^{\min} = \min\{\min_{j \in \mathcal{N}_i} \phi_j, \min_{j \in
\mathcal{N}_i^*} \bar{\phi}_{ij}\}`
(`\eqref{eq:localbounds}`, line 738). -/
def localBoundMin [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) (i : I) : ℝ :=
  min ((insert i (stencil φ i)).inf' (Finset.insert_nonempty i _) φVal)
    ((insert i (strictStencil φ i)).inf' (Finset.insert_nonempty i _)
      fun j ↦ if j = i then φVal i else barVal i j)

theorem localBoundMin_le_self [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) (i : I) :
    localBoundMin φ φVal barVal i ≤ φVal i :=
  min_le_of_left_le (Finset.inf'_le φVal (Finset.mem_insert_self i _))

theorem self_le_localBoundMax [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) (i : I) :
    φVal i ≤ localBoundMax φ φVal barVal i :=
  le_max_of_le_left (Finset.le_sup' φVal (Finset.mem_insert_self i _))

theorem localBoundMin_le_stencil [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) {i j : I} (hj : j ∈ stencil φ i) :
    localBoundMin φ φVal barVal i ≤ φVal j :=
  min_le_of_left_le (Finset.inf'_le φVal (Finset.mem_insert_of_mem hj))

theorem stencil_le_localBoundMax [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) {i j : I} (hj : j ∈ stencil φ i) :
    φVal j ≤ localBoundMax φ φVal barVal i :=
  le_max_of_le_left (Finset.le_sup' φVal (Finset.mem_insert_of_mem hj))

theorem localBoundMin_le_barState [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) {i j : I} (hj : j ∈ strictStencil φ i) :
    localBoundMin φ φVal barVal i ≤ barVal i j := by
  have hne : j ≠ i := (mem_strictStencil_iff.mp hj).1
  have hle := Finset.inf'_le (s := insert i (strictStencil φ i))
    (fun k ↦ if k = i then φVal i else barVal i k)
    (Finset.mem_insert_of_mem hj)
  simp only [hne, ↓reduceIte] at hle
  exact min_le_of_right_le hle

theorem barState_le_localBoundMax [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) {i j : I} (hj : j ∈ strictStencil φ i) :
    barVal i j ≤ localBoundMax φ φVal barVal i := by
  have hne : j ≠ i := (mem_strictStencil_iff.mp hj).1
  have hle := Finset.le_sup' (s := insert i (strictStencil φ i))
    (fun k ↦ if k = i then φVal i else barVal i k)
    (Finset.mem_insert_of_mem hj)
  simp only [hne, ↓reduceIte] at hle
  exact le_max_of_le_right hle

/-- Strict positivity of `localBoundMin` when all stencil nodal values and low-order bar-state
values are strictly positive (line 768). -/
theorem localBoundMin_pos [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (φVal : I → ℝ)
    (barVal : I → I → ℝ) (i : I)
    (hφ_pos : ∀ j ∈ insert i (stencil φ i), 0 < φVal j)
    (hbar_pos : ∀ j ∈ strictStencil φ i, 0 < barVal i j) :
    0 < localBoundMin φ φVal barVal i := by
  rw [localBoundMin, lt_min_iff, Finset.lt_inf'_iff, Finset.lt_inf'_iff]
  refine ⟨hφ_pos, fun j hj ↦ ?_⟩
  rcases Finset.mem_insert.mp hj with rfl | hjS
  · simp only [↓reduceIte]
    exact hφ_pos j (Finset.mem_insert_self j _)
  · have hne : j ≠ i := (mem_strictStencil_iff.mp hjS).1
    simp [hne, hbar_pos j hjS]

/-- Componentwise limited antidiffusive flux `f_{ij}^{\phi,*}` (`\eqref{eq:limitedfluxes}`,
lines 756–761). -/
def componentLimitedFlux (d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij : ℝ) : ℝ :=
  if 0 < f_ij then
    min f_ij ((2 * d_ij) * min (φMax_i - bar_ij) (bar_ji - φMin_j))
  else
    max f_ij ((2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j))

/-- Definitional unfolding of `componentLimitedFlux`. -/
theorem componentLimitedFlux_def (d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij : ℝ) :
    componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij =
      if 0 < f_ij then
        min f_ij ((2 * d_ij) * min (φMax_i - bar_ij) (bar_ji - φMin_j))
      else
        max f_ij ((2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j)) :=
  rfl

/-- Componentwise limited bar state `\bar{\phi}_{ij}^* = \bar{\phi}_{ij} +
\frac{f_{ij}^{\phi,*}}{2 d_{ij}}`
(`\eqref{eq:localbp}`, line 730). -/
def componentLimitedBarState (d_ij bar_ij f_star : ℝ) : ℝ :=
  bar_ij + f_star / (2 * d_ij)

/-- Definitional unfolding of `componentLimitedBarState`. -/
theorem componentLimitedBarState_def (d_ij bar_ij f_star : ℝ) :
    componentLimitedBarState d_ij bar_ij f_star = bar_ij + f_star / (2 * d_ij) :=
  rfl

private lemma min_neg_neg_eq (a b : ℝ) : min (-a) (-b) = -max a b :=
  le_antisymm (le_neg.mpr (max_le (le_neg.mp (min_le_left _ _)) (le_neg.mp (min_le_right _ _))))
    (le_min (neg_le_neg (le_max_left _ _)) (neg_le_neg (le_max_right _ _)))

private lemma max_neg_neg_eq (a b : ℝ) : max (-a) (-b) = -min a b :=
  le_antisymm (max_le (neg_le_neg (min_le_left _ _)) (neg_le_neg (min_le_right _ _)))
    (neg_le.mpr (le_min (neg_le.mp (le_max_left _ _)) (neg_le.mp (le_max_right _ _))))

/-- **Skew-symmetry of componentwise limited fluxes (`\eqref{eq:localbp}`, line 734 & line 762)**:
for `f_{ji} = -f_{ij}`, `d_{ji} = d_{ij} ≥ 0`, and admissible local bounds containing
`\bar{\phi}_{ij}` and `\bar{\phi}_{ji}`, `f_{ji}^{\phi,*} = -f_{ij}^{\phi,*}`. -/
theorem componentLimitedFlux_skew
    {d_ij d_ji φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij f_ji : ℝ}
    (hd : d_ji = d_ij) (hd_nn : 0 ≤ d_ij) (hf : f_ji = -f_ij)
    (hi_min : φMin_i ≤ bar_ij) (hi_max : bar_ij ≤ φMax_i)
    (hj_min : φMin_j ≤ bar_ji) (hj_max : bar_ji ≤ φMax_j) :
    componentLimitedFlux d_ji φMin_j φMax_j φMin_i φMax_i bar_ji bar_ij f_ji =
      -componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij := by
  rw [componentLimitedFlux_def, componentLimitedFlux_def, hd, hf]
  rcases lt_trichotomy 0 f_ij with hpos | rfl | hneg
  · have hnot : ¬ (0 < -f_ij) := by linarith
    simp only [hpos, hnot, ↓reduceIte]
    have hmin_eq : max (φMin_j - bar_ji) (bar_ij - φMax_i) =
        -min (φMax_i - bar_ij) (bar_ji - φMin_j) := by
      rw [max_comm,
        show bar_ij - φMax_i = -(φMax_i - bar_ij) by ring,
        show φMin_j - bar_ji = -(bar_ji - φMin_j) by ring,
        max_neg_neg_eq]
    rw [hmin_eq, mul_neg, max_neg_neg_eq]
  · have h0 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
    simp only [neg_zero, h0, ↓reduceIte]
    have h1 : (2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (max_le (sub_nonpos.mpr hi_min) (sub_nonpos.mpr hj_max))
    have h2 : (2 * d_ij) * max (φMin_j - bar_ji) (bar_ij - φMax_i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (max_le (sub_nonpos.mpr hj_min) (sub_nonpos.mpr hi_max))
    rw [max_eq_left h2, max_eq_left h1, neg_zero]
  · have hpos' : 0 < -f_ij := by linarith
    have hnot : ¬ (0 < f_ij) := by linarith
    simp only [hpos', hnot, ↓reduceIte]
    have hmin_eq : min (φMax_j - bar_ji) (bar_ij - φMin_i) =
        -max (φMin_i - bar_ij) (bar_ji - φMax_j) := by
      rw [min_comm,
        show bar_ij - φMin_i = -(φMin_i - bar_ij) by ring,
        show φMax_j - bar_ji = -(bar_ji - φMax_j) by ring,
        min_neg_neg_eq]
    rw [hmin_eq, mul_neg, min_neg_neg_eq]

/-- **Flux bounds `\eqref{eq:fluxbounds}` (lines 747–752)**:
for `0 ≤ d_{ij}` and `\phi_i^{\min} \le \bar{\phi}_{ij} \le \phi_i^{\max}`,
`\phi_j^{\min} \le \bar{\phi}_{ji} \le \phi_j^{\max}`, the limited flux `f_{ij}^{\phi,*}`
satisfies both two-sided flux constraints `\eqref{eq:fluxbounds}`. -/
theorem componentLimitedFlux_satisfies_fluxBounds
    {d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji : ℝ}
    (hd_nn : 0 ≤ d_ij)
    (hi_min : φMin_i ≤ bar_ij) (hi_max : bar_ij ≤ φMax_i)
    (hj_min : φMin_j ≤ bar_ji) (hj_max : bar_ji ≤ φMax_j) (f_ij : ℝ) :
    let f_star := componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij
    ((2 * d_ij) * (φMin_i - bar_ij) ≤ f_star ∧ f_star ≤ (2 * d_ij) * (φMax_i - bar_ij)) ∧
    ((2 * d_ij) * (φMin_j - bar_ji) ≤ -f_star ∧ -f_star ≤ (2 * d_ij) * (φMax_j - bar_ji)) := by
  dsimp only
  rw [componentLimitedFlux_def]
  have h2d : 0 ≤ 2 * d_ij := by linarith
  split_ifs with hpos
  · have hub_nn : 0 ≤ (2 * d_ij) * min (φMax_i - bar_ij) (bar_ji - φMin_j) :=
      mul_nonneg h2d (le_min (sub_nonneg.mpr hi_max) (sub_nonneg.mpr hj_min))
    have hmin_nn : 0 ≤ min f_ij ((2 * d_ij) * min (φMax_i - bar_ij) (bar_ji - φMin_j)) :=
      le_min hpos.le hub_nn
    have hle1 : min f_ij ((2 * d_ij) * min (φMax_i - bar_ij) (bar_ji - φMin_j)) ≤
        (2 * d_ij) * (φMax_i - bar_ij) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) h2d)
    have hle2 : min f_ij ((2 * d_ij) * min (φMax_i - bar_ij) (bar_ji - φMin_j)) ≤
        (2 * d_ij) * (bar_ji - φMin_j) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) h2d)
    refine ⟨⟨?_, hle1⟩, ⟨?_, ?_⟩⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hi_min)).trans hmin_nn
    · linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hj_max)]
  · have hlb_np : (2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2d (max_le (sub_nonpos.mpr hi_min) (sub_nonpos.mpr hj_max))
    have hmax_np : max f_ij ((2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j)) ≤ 0 :=
      max_le (not_lt.mp hpos) hlb_np
    have hge1 : (2 * d_ij) * (φMin_i - bar_ij) ≤
        max f_ij ((2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j)) :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h2d).trans (le_max_right _ _)
    have hge2 : (2 * d_ij) * (bar_ji - φMax_j) ≤
        max f_ij ((2 * d_ij) * max (φMin_i - bar_ij) (bar_ji - φMax_j)) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h2d).trans (le_max_right _ _)
    refine ⟨⟨hge1, ?_⟩, ⟨?_, ?_⟩⟩
    · exact hmax_np.trans (mul_nonneg h2d (sub_nonneg.mpr hi_max))
    · linarith [mul_nonneg h2d (sub_nonneg.mpr hj_min)]
    · linarith

/-- **Local maximum principle `\eqref{eq:localbp}` (lines 729–733 & 763–765)**:
for `0 < d_{ij}`, `\bar{\phi}_{ij}^* \in [\phi_i^{\min}, \phi_i^{\max}]` and
`\bar{\phi}_{ji}^* \in [\phi_j^{\min}, \phi_j^{\max}]`. -/
theorem componentLimitedBarState_mem_Icc
    {d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji : ℝ}
    (hd : 0 < d_ij)
    (hi_min : φMin_i ≤ bar_ij) (hi_max : bar_ij ≤ φMax_i)
    (hj_min : φMin_j ≤ bar_ji) (hj_max : bar_ji ≤ φMax_j) (f_ij : ℝ) :
    let f_star := componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij
    componentLimitedBarState d_ij bar_ij f_star ∈ Set.Icc φMin_i φMax_i ∧
    componentLimitedBarState d_ij bar_ji (-f_star) ∈ Set.Icc φMin_j φMax_j := by
  dsimp only
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ :=
    componentLimitedFlux_satisfies_fluxBounds hd.le hi_min hi_max hj_min hj_max f_ij
  have h2d : 0 < 2 * d_ij := by linarith
  rw [componentLimitedBarState_def, componentLimitedBarState_def, Set.mem_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hdiv : φMin_i - bar_ij ≤
        componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij / (2 * d_ij) :=
      (le_div_iff₀' h2d).mpr h1
    linarith
  · have hdiv :
        componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij / (2 * d_ij) ≤
          φMax_i - bar_ij :=
      (div_le_iff₀' h2d).mpr h2
    linarith
  · have hdiv : φMin_j - bar_ji ≤
        (-componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij) / (2 * d_ij) :=
      (le_div_iff₀' h2d).mpr h3
    linarith
  · have hdiv :
        (-componentLimitedFlux d_ij φMin_i φMax_i φMin_j φMax_j bar_ij bar_ji f_ij) / (2 * d_ij) ≤
          φMax_j - bar_ji :=
      (div_le_iff₀' h2d).mpr h4
    linarith

/-- Componentwise limited vector antidiffusive flux `f_{ij}^* = (f_{ij}^{*(0)},
\mathbf{f}_{ij}^{*(1)})`
obtained by applying `componentLimitedFlux` independently to each conserved variable
`\phi \in \{\psi^{(0)}, \psi_1^{(1)}, \dots, \psi_d^{(1)}\}` (lines 726 & 776–778). -/
def vectorComponentLimitedFlux [Fintype I] [DecidableEq I] (φ : I → Vec d → ℝ) (d_op : I → I → ℝ)
    (u : I → State d) (ubar : I → I → State d) (f : I → I → State d) (i j : I) : State d :=
  (componentLimitedFlux (d_op i j)
      (localBoundMin φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) i)
      (localBoundMax φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) i)
      (localBoundMin φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) j)
      (localBoundMax φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) j)
      (ubar i j).1 (ubar j i).1 (f i j).1,
   WithLp.toLp 2 fun m : Fin d ↦
    componentLimitedFlux (d_op i j)
      (localBoundMin φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) i)
      (localBoundMax φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) i)
      (localBoundMin φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) j)
      (localBoundMax φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) j)
      ((ubar i j).2.ofLp m) ((ubar j i).2.ofLp m) ((f i j).2.ofLp m))

/-- Componentwise limited bar state `\bar{u}_{ij}^* = \bar{u}_{ij} + \frac{f_{ij}^*}{2 d_{ij}}`
(`\eqref{eq:limitedbarstates}`). -/
def vectorComponentLimitedBarState (d_ij : ℝ) (ubar_ij fstar_ij : State d) : State d :=
  ubar_ij + (1 / (2 * d_ij)) • fstar_ij

/-- Skew-symmetry of `vectorComponentLimitedFlux`: `f_{ji}^* = -f_{ij}^*` on `strictStencil φ i`. -/
theorem vectorComponentLimitedFlux_skew [Fintype I] [DecidableEq I] {φ : I → Vec d → ℝ}
    {d_op : I → I → ℝ} (hd_symm : ∀ a b, d_op b a = d_op a b)
    (hd_nn : ∀ a b, 0 ≤ d_op a b)
    {u : I → State d} {ubar : I → I → State d} {f : I → I → State d}
    {i j : I} (hj : j ∈ strictStencil φ i) (hf_skew : f j i = -f i j) :
    vectorComponentLimitedFlux φ d_op u ubar f j i =
      -vectorComponentLimitedFlux φ d_op u ubar f i j := by
  have hi : i ∈ strictStencil φ j := mem_strictStencil_comm.mp hj
  refine Prod.ext ?_ ?_
  · have hf0 : (f j i).1 = -(f i j).1 := by simpa using congrArg Prod.fst hf_skew
    exact componentLimitedFlux_skew (hd_symm i j) (hd_nn i j) hf0
      (localBoundMin_le_barState φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hj)
      (barState_le_localBoundMax φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hj)
      (localBoundMin_le_barState φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hi)
      (barState_le_localBoundMax φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hi)
  · ext m
    have hfm : (f j i).2.ofLp m = -(f i j).2.ofLp m := by
      simpa using congrArg (fun s : State d ↦ s.2.ofLp m) hf_skew
    simp only [vectorComponentLimitedFlux, Prod.snd_neg, WithLp.ofLp_neg, Pi.neg_apply]
    exact componentLimitedFlux_skew (hd_symm i j) (hd_nn i j) hfm
      (localBoundMin_le_barState φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) hj)
      (barState_le_localBoundMax φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) hj)
      (localBoundMin_le_barState φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) hi)
      (barState_le_localBoundMax φ (fun k ↦ (u k).2.ofLp m) (fun a b ↦ (ubar a b).2.ofLp m) hi)

/-- **Positivity of componentwise limited density (`\bar{\psi}_{ij}^{(0),*} \ge \psi_i^{(0),\min}
> 0`,
line 768)**: for `0 < d_{ij}` and strictly positive nodal and low-order bar-state densities,
the zeroth moment of `vectorComponentLimitedBarState` is strictly positive. -/
theorem vectorComponentLimitedBarState_fst_pos [Fintype I] [DecidableEq I] {φ : I → Vec d → ℝ}
    {d_op : I → I → ℝ} {u : I → State d} {ubar : I → I → State d}
    (f : I → I → State d) {i j : I} (hj : j ∈ strictStencil φ i)
    (hd : 0 < d_op i j)
    (hu_pos : ∀ k ∈ insert i (stencil φ i), 0 < (u k).1)
    (hubar_pos : ∀ k ∈ strictStencil φ i, 0 < (ubar i k).1) :
    0 < (vectorComponentLimitedBarState (d_op i j) (ubar i j)
      (vectorComponentLimitedFlux φ d_op u ubar f i j)).1 := by
  have hi : i ∈ strictStencil φ j := mem_strictStencil_comm.mp hj
  have hmem := (componentLimitedBarState_mem_Icc hd
    (localBoundMin_le_barState φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hj)
    (barState_le_localBoundMax φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hj)
    (localBoundMin_le_barState φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hi)
    (barState_le_localBoundMax φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) hi)
    (f i j).1).1
  have hmin_pos : 0 < localBoundMin φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) i :=
    localBoundMin_pos φ (fun k ↦ (u k).1) (fun a b ↦ (ubar a b).1) i hu_pos hubar_pos
  have heq : (vectorComponentLimitedBarState (d_op i j) (ubar i j)
      (vectorComponentLimitedFlux φ d_op u ubar f i j)).1 =
      componentLimitedBarState (d_op i j) (ubar i j).1
        (vectorComponentLimitedFlux φ d_op u ubar f i j).1 := by
    simp [vectorComponentLimitedBarState, componentLimitedBarState, div_eq_inv_mul]
  rw [heq]
  exact lt_of_lt_of_le hmin_pos hmem.1

end ComponentwiseLimiting

/-! ### 3. Step 2: Synchronized IDP Velocity Fix & Full MCL IDP Theorem
(`\eqref{eq:HOIDPbarstats}`–`\eqref{eq:pij<qij}`) -/

section SynchronizedIDPFix

variable {I : Type*} {d : ℕ}

/-- Quadratic realizability polynomial `P_{ij}(\alpha)` (`\eqref{eq:pij<qij}`, lines 803–805):
`P_{ij}(\alpha) = (|\mathbf{f}_{ij}^{*(1)}|^2 - (f_{ij}^{*(0)})^2)\alpha^2 + 4
d_{ij}(\bar{\boldsymbol{\psi}}_{ij}^{(1)} \cdot \mathbf{f}_{ij}^{*(1)} - \bar{\psi}_{ij}^{(0)}
f_{ij}^{*(0)})\alpha`. -/
def mclQuadPoly (d_ij : ℝ) (ubar_ij fstar_ij : State d) (α : ℝ) : ℝ :=
  (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) * α ^ 2 +
    4 * d_ij * (⟪ubar_ij.2, fstar_ij.2⟫_ℝ - ubar_ij.1 * fstar_ij.1) * α

/-- Positive realizability slack `Q_{ij} = (2 d_{ij})^2 ((\bar{\psi}_{ij}^{(0)})^2 -
|\bar{\boldsymbol{\psi}}_{ij}^{(1)}|^2)`
(lines 807–808). -/
def mclSlackQ (d_ij : ℝ) (ubar_ij : State d) : ℝ :=
  (2 * d_ij) ^ 2 * (ubar_ij.1 ^ 2 - ‖ubar_ij.2‖ ^ 2)

/-- Linear upper bound `R_{ij}` on `P_{ij}(\alpha)` for `\alpha \in [0, 1]` (line 816):
`R_{ij} = \max\{0, |\mathbf{f}_{ij}^{*(1)}|^2 - (f_{ij}^{*(0)})^2\} + 4
d_{ij}(\bar{\boldsymbol{\psi}}_{ij}^{(1)} \cdot \mathbf{f}_{ij}^{*(1)} - \bar{\psi}_{ij}^{(0)}
f_{ij}^{*(0)})`. -/
def mclLinearBoundR (d_ij : ℝ) (ubar_ij fstar_ij : State d) : ℝ :=
  max 0 (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) +
    4 * d_ij * (⟪ubar_ij.2, fstar_ij.2⟫_ℝ - ubar_ij.1 * fstar_ij.1)

/-- Default safety tolerance `\varepsilon = 10^{-15}` in `\tilde{Q}_{ij} = (1 - \varepsilon) Q_{ij}`
(line 818). -/
def mclDefaultEps : ℝ := (10 : ℝ) ^ (-15 : ℤ)

/-- Tightened slack `\tilde{Q}_{ij} = (1 - \varepsilon) Q_{ij}` (line 818). -/
def mclTightSlackQ (eps d_ij : ℝ) (ubar_ij : State d) : ℝ :=
  (1 - eps) * mclSlackQ d_ij ubar_ij

/-- Symmetric synchronized IDP correction factor `\alpha_{ij}^{\mathrm{IDP}} \in [0, 1]`
(lines 821–827). -/
def mclCorrectionFactor (eps d_ij d_ji : ℝ) (ubar_ij ubar_ji fstar_ij fstar_ji : State d) : ℝ :=
  let Qtilde_ij := mclTightSlackQ eps d_ij ubar_ij
  let Qtilde_ji := mclTightSlackQ eps d_ji ubar_ji
  let R_ij := mclLinearBoundR d_ij ubar_ij fstar_ij
  let R_ji := mclLinearBoundR d_ji ubar_ji fstar_ji
  if Qtilde_ij < R_ij ∧ Qtilde_ji < R_ji then min (Qtilde_ij / R_ij) (Qtilde_ji / R_ji)
  else if Qtilde_ij < R_ij then Qtilde_ij / R_ij
  else if Qtilde_ji < R_ji then Qtilde_ji / R_ji
  else 1

/-- Final physically admissible antidiffusive flux `f_{ij}^{\mathrm{IDP}} =
\alpha_{ij}^{\mathrm{IDP}} f_{ij}^*`
(line 781). -/
def mclIDPFlux (eps d_ij d_ji : ℝ) (ubar_ij ubar_ji fstar_ij fstar_ji : State d) : State d :=
  mclCorrectionFactor eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji • fstar_ij

/-- Final physically admissible MCL bar state `\bar{u}_{ij}^{\mathrm{IDP}} = \bar{u}_{ij} +
\frac{\alpha_{ij}^{\mathrm{IDP}} f_{ij}^*}{2 d_{ij}}`
(`\eqref{eq:HOIDPbarstats}`, line 786). -/
def mclIDPBarState (eps d_ij d_ji : ℝ) (ubar_ij ubar_ji fstar_ij fstar_ji : State d) : State d :=
  ubar_ij + (1 / (2 * d_ij)) • mclIDPFlux eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji

theorem mclDefaultEps_pos : 0 < mclDefaultEps := by
  rw [mclDefaultEps]; positivity

theorem mclDefaultEps_lt_one : mclDefaultEps < 1 := by
  rw [mclDefaultEps]; norm_num

/-- Positivity of `Q_{ij}` whenever `d_{ij} ≠ 0` and `\bar{u}_{ij} \in \mathcal{R}_1` (line 810). -/
theorem mclSlackQ_pos {d_ij : ℝ} (hd : d_ij ≠ 0) {ubar_ij : State d}
    (hubar : ubar_ij ∈ realizableSet d) :
    0 < mclSlackQ d_ij ubar_ij := by
  rw [mem_realizableSet] at hubar
  rw [mclSlackQ]
  have h1 : 0 < (2 * d_ij) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hd)
  have h2 : 0 < ubar_ij.1 ^ 2 - ‖ubar_ij.2‖ ^ 2 := by
    nlinarith [norm_nonneg ubar_ij.2, hubar.1, hubar.2]
  exact mul_pos h1 h2

/-- Tightened slack bounds `0 < \tilde{Q}_{ij} < Q_{ij}` for `\varepsilon \in (0, 1)`. -/
theorem mclTightSlackQ_bounds {eps d_ij : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (hd : d_ij ≠ 0) {ubar_ij : State d} (hubar : ubar_ij ∈ realizableSet d) :
    0 < mclTightSlackQ eps d_ij ubar_ij ∧
      mclTightSlackQ eps d_ij ubar_ij < mclSlackQ d_ij ubar_ij := by
  have hQ := mclSlackQ_pos hd hubar
  rw [mclTightSlackQ]
  refine ⟨mul_pos (sub_pos.mpr heps1) hQ, ?_⟩
  nlinarith

/-- Symmetry of the synchronized IDP correction factor: `\alpha_{ji}^{\mathrm{IDP}} =
\alpha_{ij}^{\mathrm{IDP}}`. -/
theorem mclCorrectionFactor_symm (eps d_ij d_ji : ℝ) (ubar_ij ubar_ji fstar_ij fstar_ji : State d) :
    mclCorrectionFactor eps d_ji d_ij ubar_ji ubar_ij fstar_ji fstar_ij =
      mclCorrectionFactor eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji := by
  dsimp only [mclCorrectionFactor]
  by_cases h1 : mclTightSlackQ eps d_ij ubar_ij < mclLinearBoundR d_ij ubar_ij fstar_ij
  · by_cases h2 : mclTightSlackQ eps d_ji ubar_ji < mclLinearBoundR d_ji ubar_ji fstar_ji
    · simp only [h1, h2, and_self, ↓reduceIte, min_comm]
    · simp only [h1, h2, and_false, false_and, ↓reduceIte]
  · by_cases h2 : mclTightSlackQ eps d_ji ubar_ji < mclLinearBoundR d_ji ubar_ji fstar_ji
    · simp only [h1, h2, and_false, false_and, ↓reduceIte]
    · simp only [h1, h2, and_false, ↓reduceIte]

/-- Skew-symmetry of the final IDP antidiffusive flux: `f_{ji}^{\mathrm{IDP}} =
-f_{ij}^{\mathrm{IDP}}`
whenever `f_{ji}^* = -f_{ij}^*`. -/
theorem mclIDPFlux_skew (eps d_ij d_ji : ℝ) (ubar_ij ubar_ji fstar_ij fstar_ji : State d)
    (hf : fstar_ji = -fstar_ij) :
    mclIDPFlux eps d_ji d_ij ubar_ji ubar_ij fstar_ji fstar_ij =
      -mclIDPFlux eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji := by
  rw [mclIDPFlux, mclIDPFlux, mclCorrectionFactor_symm, hf, smul_neg]

/-- Unit-interval membership `\alpha_{ij}^{\mathrm{IDP}} \in [0, 1]` whenever `\tilde{Q}_{ij} > 0`
and `\tilde{Q}_{ji} > 0` (line 784). -/
theorem mclCorrectionFactor_mem_Icc {eps d_ij d_ji : ℝ}
    {ubar_ij ubar_ji fstar_ij fstar_ji : State d}
    (hQ1 : 0 < mclTightSlackQ eps d_ij ubar_ij)
    (hQ2 : 0 < mclTightSlackQ eps d_ji ubar_ji) :
    mclCorrectionFactor eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [mclCorrectionFactor]
  set Qt1 := mclTightSlackQ eps d_ij ubar_ij
  set Qt2 := mclTightSlackQ eps d_ji ubar_ji
  set R1 := mclLinearBoundR d_ij ubar_ij fstar_ij
  set R2 := mclLinearBoundR d_ji ubar_ji fstar_ji
  split_ifs with h12 h1 h2
  · have hR1 : 0 < R1 := hQ1.trans h12.1
    have hR2 : 0 < R2 := hQ2.trans h12.2
    refine ⟨le_min (div_nonneg hQ1.le hR1.le) (div_nonneg hQ2.le hR2.le), ?_⟩
    exact (min_le_left _ _).trans ((div_le_one hR1).mpr h12.1.le)
  · have hR1 : 0 < R1 := hQ1.trans h1
    exact ⟨div_nonneg hQ1.le hR1.le, (div_le_one hR1).mpr h1.le⟩
  · have hR2 : 0 < R2 := hQ2.trans h2
    exact ⟨div_nonneg hQ2.le hR2.le, (div_le_one hR2).mpr h2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Linear upper bound `P_{ij}(\alpha) \le \alpha R_{ij}` for all `\alpha \in [0, 1]` (line 814). -/
theorem mclQuadPoly_le_mul_linearBoundR (d_ij : ℝ) (ubar_ij fstar_ij : State d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    mclQuadPoly d_ij ubar_ij fstar_ij α ≤ α * mclLinearBoundR d_ij ubar_ij fstar_ij := by
  rw [mclQuadPoly, mclLinearBoundR]
  have hsq : α ^ 2 ≤ α := by nlinarith
  have hmax : 0 ≤ max 0 (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) := le_max_left _ _
  have hle_max : ‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2 ≤
      max 0 (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) := le_max_right _ _
  calc (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) * α ^ 2 +
        4 * d_ij * (⟪ubar_ij.2, fstar_ij.2⟫_ℝ - ubar_ij.1 * fstar_ij.1) * α
      ≤ max 0 (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) * α ^ 2 +
          4 * d_ij * (⟪ubar_ij.2, fstar_ij.2⟫_ℝ - ubar_ij.1 * fstar_ij.1) * α := by
        gcongr
    _ ≤ max 0 (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) * α +
          4 * d_ij * (⟪ubar_ij.2, fstar_ij.2⟫_ℝ - ubar_ij.1 * fstar_ij.1) * α := by
        gcongr
    _ = α * (max 0 (‖fstar_ij.2‖ ^ 2 - fstar_ij.1 ^ 2) +
          4 * d_ij * (⟪ubar_ij.2, fstar_ij.2⟫_ℝ - ubar_ij.1 * fstar_ij.1)) := by
        ring

/-- **Strict quadratic slack inequality `\eqref{eq:pij<qij}` (lines 829–831)**:
for `0 < \varepsilon < 1`, `d_{ij}, d_{ji} ≠ 0`, and `\bar{u}_{ij}, \bar{u}_{ji} \in \mathcal{R}_1`,
the correction factor `\alpha_{ij}^{\mathrm{IDP}}` satisfies
`P_{ij}(\alpha_{ij}^{\mathrm{IDP}}) \le \alpha_{ij}^{\mathrm{IDP}} R_{ij} \le \tilde{Q}_{ij} <
Q_{ij}`
and
`P_{ji}(\alpha_{ij}^{\mathrm{IDP}}) \le \alpha_{ij}^{\mathrm{IDP}} R_{ji} \le \tilde{Q}_{ji} <
Q_{ji}`. -/
theorem mclQuadPoly_correctionFactor_lt_slackQ {eps d_ij d_ji : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hd_ij : d_ij ≠ 0) (hd_ji : d_ji ≠ 0)
    {ubar_ij ubar_ji : State d}
    (hubar_ij : ubar_ij ∈ realizableSet d) (hubar_ji : ubar_ji ∈ realizableSet d)
    (fstar_ij fstar_ji : State d) :
    let α := mclCorrectionFactor eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji
    mclQuadPoly d_ij ubar_ij fstar_ij α < mclSlackQ d_ij ubar_ij ∧
    mclQuadPoly d_ji ubar_ji fstar_ji α < mclSlackQ d_ji ubar_ji := by
  dsimp only
  obtain ⟨hQt1_pos, hQt1_lt⟩ := mclTightSlackQ_bounds heps0 heps1 hd_ij hubar_ij
  obtain ⟨hQt2_pos, hQt2_lt⟩ := mclTightSlackQ_bounds heps0 heps1 hd_ji hubar_ji
  set α := mclCorrectionFactor eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji
  obtain ⟨hα0, hα1⟩ := mclCorrectionFactor_mem_Icc (fstar_ij := fstar_ij) (fstar_ji := fstar_ji)
    hQt1_pos hQt2_pos
  have h_bound_ij : α * mclLinearBoundR d_ij ubar_ij fstar_ij ≤
      mclTightSlackQ eps d_ij ubar_ij := by
    dsimp only [α, mclCorrectionFactor]
    set Qt1 := mclTightSlackQ eps d_ij ubar_ij
    set Qt2 := mclTightSlackQ eps d_ji ubar_ji
    set R1 := mclLinearBoundR d_ij ubar_ij fstar_ij
    set R2 := mclLinearBoundR d_ji ubar_ji fstar_ji
    split_ifs with h12 h1 h2
    · have hR1 : 0 < R1 := hQt1_pos.trans h12.1
      calc min (Qt1 / R1) (Qt2 / R2) * R1
          ≤ (Qt1 / R1) * R1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hR1.le
        _ = Qt1 := div_mul_cancel₀ Qt1 hR1.ne'
    · have hR1 : 0 < R1 := hQt1_pos.trans h1
      rw [div_mul_cancel₀ Qt1 hR1.ne']
    · have hR2 : 0 < R2 := hQt2_pos.trans h2
      have hα2 : 0 ≤ Qt2 / R2 := div_nonneg hQt2_pos.le hR2.le
      have hR1_le : R1 ≤ Qt1 := not_lt.mp h1
      have hQt1_nn : 0 ≤ Qt1 := hQt1_pos.le
      have hα2_le1 : Qt2 / R2 ≤ 1 := (div_le_one hR2).mpr h2.le
      nlinarith
    · have hR1_le : R1 ≤ Qt1 := not_lt.mp h1
      linarith
  have h_bound_ji : α * mclLinearBoundR d_ji ubar_ji fstar_ji ≤
      mclTightSlackQ eps d_ji ubar_ji := by
    have hsymm : α = mclCorrectionFactor eps d_ji d_ij ubar_ji ubar_ij fstar_ji fstar_ij :=
      (mclCorrectionFactor_symm eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).symm
    rw [hsymm]
    dsimp only [mclCorrectionFactor]
    set Qt1 := mclTightSlackQ eps d_ij ubar_ij
    set Qt2 := mclTightSlackQ eps d_ji ubar_ji
    set R1 := mclLinearBoundR d_ij ubar_ij fstar_ij
    set R2 := mclLinearBoundR d_ji ubar_ji fstar_ji
    split_ifs with h21 h2 h1
    · have hR2 : 0 < R2 := hQt2_pos.trans h21.1
      calc min (Qt2 / R2) (Qt1 / R1) * R2
          ≤ (Qt2 / R2) * R2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hR2.le
        _ = Qt2 := div_mul_cancel₀ Qt2 hR2.ne'
    · have hR2 : 0 < R2 := hQt2_pos.trans h2
      rw [div_mul_cancel₀ Qt2 hR2.ne']
    · have hR1 : 0 < R1 := hQt1_pos.trans h1
      have hα1 : 0 ≤ Qt1 / R1 := div_nonneg hQt1_pos.le hR1.le
      have hR2_le : R2 ≤ Qt2 := not_lt.mp h2
      have hQt2_nn : 0 ≤ Qt2 := hQt2_pos.le
      have hα1_le1 : Qt1 / R1 ≤ 1 := (div_le_one hR1).mpr h1.le
      nlinarith
    · have hR2_le : R2 ≤ Qt2 := not_lt.mp h2
      linarith
  exact ⟨(mclQuadPoly_le_mul_linearBoundR d_ij ubar_ij fstar_ij hα0 hα1).trans_lt
      (h_bound_ij.trans_lt hQt1_lt),
    (mclQuadPoly_le_mul_linearBoundR d_ji ubar_ji fstar_ji hα0 hα1).trans_lt
      (h_bound_ji.trans_lt hQt2_lt)⟩

/-- **Realizability of final MCL bar states `\bar{u}_{ij}^{\mathrm{IDP}} \in \mathcal{R}_1`
(lines 786–832)**:
if `\bar{u}_{ij}, \bar{u}_{ji} \in \mathcal{R}_1`, `d_{ij}, d_{ji} > 0`, `0 < \varepsilon < 1`,
and the prelimited bar state `\bar{u}_{ij}^* = \bar{u}_{ij} + \frac{f_{ij}^*}{2 d_{ij}}` has
positive zeroth moment (guaranteed by Step 1), then `\bar{u}_{ij}^{\mathrm{IDP}} \in
\mathcal{R}_1`. -/
theorem mclIDPBarState_mem_realizableSet {eps d_ij d_ji : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hd_ij : 0 < d_ij) (hd_ji : 0 < d_ji)
    {ubar_ij ubar_ji fstar_ij fstar_ji : State d}
    (hubar_ij : ubar_ij ∈ realizableSet d) (hubar_ji : ubar_ji ∈ realizableSet d)
    (hfstar_fst : 0 < (vectorComponentLimitedBarState d_ij ubar_ij fstar_ij).1) :
    mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji ∈ realizableSet d := by
  set α := mclCorrectionFactor eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji
  obtain ⟨hQt1_pos, _⟩ := mclTightSlackQ_bounds heps0 heps1 hd_ij.ne' hubar_ij
  obtain ⟨hQt2_pos, _⟩ := mclTightSlackQ_bounds heps0 heps1 hd_ji.ne' hubar_ji
  obtain ⟨hα0, hα1⟩ := mclCorrectionFactor_mem_Icc (fstar_ij := fstar_ij) (fstar_ji := fstar_ji)
    hQt1_pos hQt2_pos
  have hubar_ij_mem := hubar_ij
  rw [mem_realizableSet] at hubar_ij_mem ⊢
  have hfst_pos : 0 < (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).1 := by
    have hconv_fst : (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).1 =
        (1 - α) * ubar_ij.1 +
          α * (vectorComponentLimitedBarState d_ij ubar_ij fstar_ij).1 := by
      simp only [mclIDPBarState, mclIDPFlux, vectorComponentLimitedBarState, α,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    rw [hconv_fst]
    by_cases hα_zero : α = 0
    · simp [hα_zero, hubar_ij_mem.1]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
      have h1 : 0 ≤ (1 - α) * ubar_ij.1 := mul_nonneg (sub_nonneg.mpr hα1) hubar_ij_mem.1.le
      have h2 : 0 < α * (vectorComponentLimitedBarState d_ij ubar_ij fstar_ij).1 :=
        mul_pos hα_pos hfstar_fst
      linarith
  refine ⟨hfst_pos, ?_⟩
  have hP_lt := (mclQuadPoly_correctionFactor_lt_slackQ heps0 heps1 hd_ij.ne' hd_ji.ne'
    hubar_ij hubar_ji fstar_ij fstar_ji).1
  set c : ℝ := α / (2 * d_ij)
  have hvec_eq : (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).2 =
      ubar_ij.2 + c • fstar_ij.2 := by
    simp only [mclIDPBarState, mclIDPFlux, α, c, Prod.snd_add, Prod.smul_snd, smul_smul,
      one_div_mul_eq_div]
  have hfst_eq : (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).1 =
      ubar_ij.1 + c * fstar_ij.1 := by
    simp only [mclIDPBarState, mclIDPFlux, α, c, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  have h2d_ne : 2 * d_ij ≠ 0 := mul_ne_zero two_ne_zero hd_ij.ne'
  have h2d_sq_pos : 0 < (2 * d_ij) ^ 2 := sq_pos_of_ne_zero h2d_ne
  have h_identity :
      (2 * d_ij) ^ 2 *
        (‖(mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).2‖ ^ 2 -
          (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).1 ^ 2) =
      mclQuadPoly d_ij ubar_ij fstar_ij α - mclSlackQ d_ij ubar_ij := by
    rw [hvec_eq, hfst_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_right, mclQuadPoly, mclSlackQ]
    simp only [mul_pow, sq_abs, c]
    field_simp [h2d_ne]
    ring
  have hdiff_neg :
      ‖(mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).2‖ ^ 2 -
        (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).1 ^ 2 < 0 := by
    nlinarith [h_identity, hP_lt]
  nlinarith [norm_nonneg (mclIDPBarState eps d_ij d_ji ubar_ij ubar_ji fstar_ij fstar_ji).2,
    hfst_pos]

/-- Full discrete implicit-explicit MCL update `\eqref{eq:fullydiscreteMCL}` (lines 721 & 833–836):
`u_i^{\mathrm{SSP}} = \frac{m_i}{m_i + \Delta t m_i^{\tilde\sigma}}\left[u_i + \frac{\Delta
t}{m_i}\left(\sum_{j \in \mathcal{N}_i^*} 2 d_{ij}(\bar{u}_{ij}^{\mathrm{IDP}} - u_i) +
s_i\right)\right]`. -/
def fullMCLStage [Fintype I] (φ : I → Vec d → ℝ) (m_i m_σa m_σt dt : ℝ)
    (d_op : I → I → ℝ) (ubarIDP : I → I → State d) (u : I → State d) (s_i : State d)
    (i : I) : State d :=
  reactionScaleState m_i m_σa m_σt dt
    (u i + (dt / m_i) •
      ((∑ j ∈ strictStencil φ i, (2 * d_op i j) • (ubarIDP i j - u i)) + s_i))

/-- **Main Theorem of `arXiv:2509.07689` (lines 720–722 & 833–836)**:
the fully discrete flux-corrected MCL scheme (`\eqref{eq:fullydiscreteMCL}`) preserves the
invariant domain `\mathcal{R}_1` (`realizableSet d`) under the CFL condition `\eqref{eq:CFL}`
whenever the limited bar states `\bar{u}_{ij}^{\mathrm{IDP}}` belong to `\mathcal{R}_1`,
the source load `s_i \in \overline{\mathcal{R}_1}`, and `0 \le m_i^{\sigma_a} \le m_i^{\sigma_t}`.
-/
theorem fullMCLStage_mem_realizableSet [Fintype I] {φ : I → Vec d → ℝ} {i : I}
    {m_i m_σa m_σt dt : ℝ} (hm : 0 < m_i) (hdt : 0 ≤ dt)
    (hσa : 0 ≤ m_σa) (hσat : m_σa ≤ m_σt)
    {d_op : I → I → ℝ} (hd_nn : ∀ j ∈ strictStencil φ i, 0 ≤ d_op i j)
    (hcfl : (2 * dt / m_i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1)
    {ubarIDP : I → I → State d}
    (hubar : ∀ j ∈ strictStencil φ i, ubarIDP i j ∈ realizableSet d)
    {u : I → State d} (hui : u i ∈ realizableSet d)
    {s_i : State d} (hs : s_i ∈ closedRealizableSet d) :
    fullMCLStage φ m_i m_σa m_σt dt d_op ubarIDP u s_i i ∈ realizableSet d := by
  classical
  rw [fullMCLStage]
  refine reactionScaleState_mem_realizableSet hm hdt hσa hσat ?_
  rw [smul_add, ← add_assoc]
  refine add_mem_realizableSet_of_mem_closed ?_
    (smul_mem_closedRealizableSet (div_nonneg hdt hm.le) hs)
  let S := strictStencil φ i
  let w₀ : ℝ := 1 - (2 * dt / m_i) * ∑ j ∈ S, d_op i j
  let w : I → ℝ := fun j ↦ (2 * dt * d_op i j) / m_i
  have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr hcfl
  have hw : ∀ j ∈ S, 0 ≤ w j := fun j hj ↦
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (hd_nn j hj)) hm.le
  have hsum_w : w₀ + ∑ j ∈ S, w j = 1 := by
    simp only [w₀, w, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hrew :
      u i + (dt / m_i) • ∑ j ∈ S, (2 * d_op i j) • (ubarIDP i j - u i) =
        w₀ • u i + ∑ j ∈ S, w j • ubarIDP i j := by
    have hsum :
        (dt / m_i) • ∑ j ∈ S, (2 * d_op i j) • (ubarIDP i j - u i) =
          (∑ j ∈ S, w j • ubarIDP i j) - ((2 * dt / m_i) * ∑ j ∈ S, d_op i j) • u i := by
      rw [Finset.smul_sum]
      have hterm : ∀ j ∈ S,
          (dt / m_i) • ((2 * d_op i j) • (ubarIDP i j - u i)) =
            w j • ubarIDP i j - w j • u i := fun j _ ↦ by
        simp only [w]
        rw [smul_smul, smul_sub]
        congr 1 <;> ring_nf
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
      congr 2
      simp only [w, ← Finset.sum_div, ← Finset.mul_sum]
      ring
    rw [hsum]
    simp only [w₀, sub_smul, one_smul]
    abel
  rw [hrew]
  have hconv := (convex_realizableSet d).sum_mem
    (t := insert i S)
    (w := fun j ↦ if j = i then w₀ else w j)
    (z := fun j ↦ if j = i then u i else ubarIDP i j)
    (fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simp [hw₀]
      · have hne : j ≠ i := (mem_strictStencil_iff.mp hjS).1
        simp [hne, hw j hjS])
    (by
      rw [Finset.sum_insert (notMem_strictStencil_self (φ := φ) (i := i))]
      simp only [↓reduceIte]
      have hsum_eq : ∑ j ∈ S, (if j = i then w₀ else w j) = ∑ j ∈ S, w j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : j ≠ i := (mem_strictStencil_iff.mp hj).1
          simp [hne]
      rw [hsum_eq]
      exact hsum_w)
    (fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simp [hui]
      · have hne : j ≠ i := (mem_strictStencil_iff.mp hjS).1
        simp [hne, hubar j hjS])
  rw [Finset.sum_insert (notMem_strictStencil_self (φ := φ) (i := i))] at hconv
  simp only [↓reduceIte] at hconv
  have hsum_z :
      ∑ j ∈ S, (if j = i then w₀ else w j) • (if j = i then u i else ubarIDP i j) =
      ∑ j ∈ S, w j • ubarIDP i j :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne : j ≠ i := (mem_strictStencil_iff.mp hj).1
      simp [hne]
  rw [hsum_z] at hconv
  exact hconv

/-- End-to-end two-step MCL realizability theorem combining Step 1 (`vectorComponentLimitedFlux`),
Step 2 (`mclIDPBarState`), and the fully discrete update (`fullMCLStage`): on any mesh where
`0 < d_{ij}` for `j ∈ strictStencil φ i` (and `d_{ij} = 0` otherwise with `c_{ij} = 0`),
the complete two-step MCL update produces `u_i^{\mathrm{SSP}} ∈ \mathcal{R}_1`. -/
theorem endToEndMCLStage_mem_realizableSet [Fintype I] [DecidableEq I] {φ : I → Vec d → ℝ}
    {m_op : I → ℝ} (hm : ∀ i, 0 < m_op i)
    {m_σa m_σt : I → ℝ} (hσa : ∀ i, 0 ≤ m_σa i) (hσat : ∀ i, m_σa i ≤ m_σt i)
    {dt : ℝ} (hdt : 0 ≤ dt)
    {d_op : I → I → ℝ}
    (hd_pos : ∀ a b, b ∈ strictStencil φ a → 0 < d_op a b)
    {c : I → I → Vec d} (hdc : ∀ a b, b ∈ strictStencil φ a → ‖c a b‖ ≤ d_op a b)
    (hcfl : ∀ i, (2 * dt / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1)
    {u : I → State d} (hu : ∀ i, u i ∈ realizableSet d)
    (f_raw : I → I → State d)
    {s_op : I → State d} (hs : ∀ i, s_op i ∈ closedRealizableSet d)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (i : I) :
    let ubar : I → I → State d := fun a b ↦ lowOrderBarState (d_op a b) (c a b) (u a) (u b)
    let fstar : I → I → State d := vectorComponentLimitedFlux φ d_op u ubar f_raw
    let ubarIDP : I → I → State d := fun a b ↦
      mclIDPBarState eps (d_op a b) (d_op b a) (ubar a b) (ubar b a) (fstar a b) (fstar b a)
    fullMCLStage φ (m_op i) (m_σa i) (m_σt i) dt d_op ubarIDP u (s_op i) i ∈
      realizableSet d := by
  dsimp only
  set ubar : I → I → State d := fun a b ↦ lowOrderBarState (d_op a b) (c a b) (u a) (u b)
  set fstar : I → I → State d := vectorComponentLimitedFlux φ d_op u ubar f_raw
  have hubar_real : ∀ a b, b ∈ strictStencil φ a → ubar a b ∈ realizableSet d := fun a b hb ↦
    lowOrderBarState_mem_realizableSet (hdc a b hb) (hu a) (hu b)
  have hu_fst_pos : ∀ a, ∀ k ∈ insert a (stencil φ a), 0 < (u k).1 := fun a k _ ↦
    (mem_realizableSet.mp (hu k)).1
  have hubar_fst_pos : ∀ a, ∀ k ∈ strictStencil φ a, 0 < (ubar a k).1 := fun a k hk ↦
    (mem_realizableSet.mp (hubar_real a k hk)).1
  refine fullMCLStage_mem_realizableSet (hm i) hdt (hσa i) (hσat i)
    (fun j hj ↦ (hd_pos i j hj).le) (hcfl i) ?_ (hu i) (hs i)
  intro j hj
  have hj_rev : i ∈ strictStencil φ j := mem_strictStencil_comm.mp hj
  refine mclIDPBarState_mem_realizableSet heps0 heps1 (hd_pos i j hj) (hd_pos j i hj_rev)
    (hubar_real i j hj) (hubar_real j i hj_rev) ?_
  exact vectorComponentLimitedBarState_fst_pos f_raw hj (hd_pos i j hj)
    (hu_fst_pos i) (hubar_fst_pos i)

/-- Two-stage Heun SSP-RK2 step for the end-to-end MCL scheme (Section 5, line 844):
both stages and their midpoint convex combination preserve `realizableSet d`. -/
theorem sspRK2HeunMCLStage_mem_realizableSet [Fintype I] [DecidableEq I] {φ : I → Vec d → ℝ}
    {m_op : I → ℝ} (hm : ∀ i, 0 < m_op i)
    {m_σa m_σt : I → ℝ} (hσa : ∀ i, 0 ≤ m_σa i) (hσat : ∀ i, m_σa i ≤ m_σt i)
    {dt : ℝ} (hdt : 0 ≤ dt)
    {d_op : I → I → ℝ}
    (hd_pos : ∀ a b, b ∈ strictStencil φ a → 0 < d_op a b)
    {c : I → I → Vec d} (hdc : ∀ a b, b ∈ strictStencil φ a → ‖c a b‖ ≤ d_op a b)
    (hcfl : ∀ i, (2 * dt / m_op i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1)
    (f_raw : (I → State d) → I → I → State d)
    {s_op : I → State d} (hs : ∀ i, s_op i ∈ closedRealizableSet d)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    {u : I → State d} (hu : ∀ i, u i ∈ realizableSet d) (i : I) :
    let step : (I → State d) → I → State d := fun w k ↦
      let ubar : I → I → State d := fun a b ↦ lowOrderBarState (d_op a b) (c a b) (w a) (w b)
      let fstar : I → I → State d := vectorComponentLimitedFlux φ d_op w ubar (f_raw w)
      let ubarIDP : I → I → State d := fun a b ↦
        mclIDPBarState eps (d_op a b) (d_op b a) (ubar a b) (ubar b a) (fstar a b) (fstar b a)
      fullMCLStage φ (m_op k) (m_σa k) (m_σt k) dt d_op ubarIDP w (s_op k) k
    (1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • step (step u) i ∈ realizableSet d := by
  intro step
  refine sspRK2HeunStage_mem_realizableSet step (fun w hw k ↦ ?_) hu i
  exact endToEndMCLStage_mem_realizableSet hm hσa hσat hdt hd_pos hdc hcfl hw
    (f_raw w) hs heps0 heps1 k

end SynchronizedIDPFix

end Papers.arxiv_2509_07689

end
