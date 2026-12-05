module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani, Enrique Zuazua, "HYCO:
   Hybrid-Cooperative Learning for Data-Driven PDE Modeling", arXiv:2509.14123,
   https://arxiv.org/abs/2509.14123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.PotentialGame
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Metrizable.Real
import Mathlib.Topology.Sequences

/-!
# HYCO Exact Potential Game Structure and Convex Two-Player Nash Equilibria

This module formalizes the game-theoretic foundations of Hybrid-Cooperative Learning (HYCO),
including the coupled physical, synthetic, and joint loss functionals, constrained and
unconstrained Nash equilibrium predicates in both the HYCO parameter ordering `(θ, lam)` and the
standard two-player minimization ordering `(s₁, s₂)`, exact potential game structure, partial
Fréchet derivative identities, idealized Gauss–Seidel block-coordinate descent monotonicity and
fixed-point optimality, sequential lower semicontinuity on subsets, and pure Nash equilibrium
existence for convex two-player games on compact metrizable subsets of locally convex Hausdorff
real topological vector spaces under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_14123.hycoPlayer1Loss`, `Papers.arxiv_2509_14123.hycoPlayer2Loss`,
  `Papers.arxiv_2509_14123.hycoJointLoss`: physical, synthetic, and joint HYCO loss functionals
  with additive decompositions and ablation specializations (`Lint = 0`, `β = 0`, `α = 0`).
- `Papers.arxiv_2509_14123.IsHYCONashEquilibriumOn`,
  `Papers.arxiv_2509_14123.IsHYCONashEquilibrium`,
  `Papers.arxiv_2509_14123.IsMinNashEquilibriumOn`,
  `Papers.arxiv_2509_14123.IsMinNashEquilibrium`,
  `Papers.arxiv_2509_14123.twoPlayerNegCostProfile`: constrained and unconstrained Nash
  equilibria in both `(θ, lam)` and `(s₁, s₂)` conventions, swap equivalences, and strategic-form
  bridges to `GameTheory.IsNashEquilibriumOn` on `Fin 2`.
- `Papers.arxiv_2509_14123.hycoPlayer1Loss_sub_eq_hycoJointLoss_sub`,
  `Papers.arxiv_2509_14123.hycoPlayer2Loss_sub_eq_hycoJointLoss_sub`,
  `Papers.arxiv_2509_14123.isExactPotentialOn_neg_hycoJointLoss`,
  `Papers.arxiv_2509_14123.isExactPotential_neg_hycoJointLoss`,
  `Papers.arxiv_2509_14123.fderiv_hycoJointLoss_right_eq`,
  `Papers.arxiv_2509_14123.fderiv_hycoJointLoss_left_eq`,
  `Papers.arxiv_2509_14123.isHYCONashEquilibriumOn_of_isMinOn_hycoJointLoss`: exact potential
  game identities, partial Fréchet derivative equalities `∂_Λ L = ∂_Λ L₁` and `∂_Θ L = ∂_Θ L₂`,
  and Nash optimality of global joint minimizers.
- `Papers.arxiv_2509_14123.IsExactGaussSeidelStep`,
  `Papers.arxiv_2509_14123.hycoJointLoss_le_of_isExactGaussSeidelStep`,
  `Papers.arxiv_2509_14123.antitone_hycoJointLoss_of_forall_isExactGaussSeidelStep`,
  `Papers.arxiv_2509_14123.isHYCONashEquilibriumOn_of_isExactGaussSeidelStep_self`,
  `Papers.arxiv_2509_14123.isHYCONashEquilibriumOn_of_isFixedPt_gaussSeidel`: idealized
  Gauss–Seidel block-coordinate descent steps, monotonic potential decrease, and fixed-point Nash
  equilibrium optimality.
- `Papers.arxiv_2509_14123.SeqLowerSemicontinuousOn`,
  `Papers.arxiv_2509_14123.seqLowerSemicontinuousOn_iff_ereal_liminf`,
  `Papers.arxiv_2509_14123.lowerSemicontinuousOn_iff_seqLowerSemicontinuousOn`: sequential lower
  semicontinuity on subsets, extended-real `liminf` characterization, closure properties, and
  equivalence with `LowerSemicontinuousOn` on first-countable subspaces.
- `Papers.arxiv_2509_14123.exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn`,
  `Papers.arxiv_2509_14123.exists_nashEquilibrium_subtype_of_convex_seqLowerSemicontinuous`,
  `Papers.arxiv_2509_14123.exists_quadratic_hyco_nashEquilibriumOn_Icc`: pure Nash equilibrium
  existence for two-player convex games on compact metrizable subsets of locally convex Hausdorff
  real topological vector spaces and a coupled 1D quadratic potential game witness.

## Source correspondence

Anchored to `HYCO_NEW.tex` (`arXiv:2509.14123`):

- Section 1.2 (Eq. (1.1)) and Section 8: `hycoPlayer1Loss`, `hycoPlayer2Loss`, `hycoJointLoss`,
  `hycoJointLoss_eq_add_hycoPlayer1Loss`, `hycoJointLoss_eq_add_hycoPlayer2Loss`,
  `hycoPlayer1Loss_zero_weight`, `hycoPlayer2Loss_zero_weight`,
  `hycoPlayer1Loss_zero_interaction`, `hycoPlayer2Loss_zero_interaction`, and
  `hycoJointLoss_zero_interaction`.
- Definition 8.1: `IsHYCONashEquilibriumOn`,
  `IsHYCONashEquilibrium`, `IsMinNashEquilibriumOn`, `IsMinNashEquilibrium`,
  `isHYCONashEquilibriumOn_iff_isMinNashEquilibriumOn_swap`,
  `isMinNashEquilibriumOn_iff_isHYCONashEquilibriumOn_swap`,
  `isHYCONashEquilibriumOn_zero_interaction_iff`, and `Fin 2` strategic-game bridges via
  `twoPlayerNegCostProfile`.
- Section 8 ("A potential-game viewpoint") and Algorithm 1: unilateral difference identities,
  `isExactPotentialOn_neg_hycoJointLoss`, `isExactPotential_neg_hycoJointLoss`,
  `fderiv_hycoJointLoss_right_eq`, `fderiv_hycoJointLoss_left_eq`,
  `isHYCONashEquilibriumOn_of_isMinOn_hycoJointLoss`, `IsExactGaussSeidelStep`,
  `hycoJointLoss_le_of_isExactGaussSeidelStep`,
  `antitone_hycoJointLoss_of_forall_isExactGaussSeidelStep`,
  `isHYCONashEquilibriumOn_of_isExactGaussSeidelStep_self`,
  `isExactGaussSeidelStep_self_iff_isHYCONashEquilibriumOn`, and
  `isHYCONashEquilibriumOn_of_isFixedPt_gaussSeidel`.
- Proposition 8.2: `SeqLowerSemicontinuousOn`,
  `lowerSemicontinuousOn_iff_seqLowerSemicontinuousOn`,
  `exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn`,
  `exists_isHYCONashEquilibriumOn_of_convex_seqLowerSemicontinuousOn`,
  `exists_nashEquilibrium_subtype_of_convex_seqLowerSemicontinuous`, and
  `exists_quadratic_hyco_nashEquilibriumOn_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14123

open Filter Topology

universe u

/-! ### 1. HYCO Coupled Player and Joint Losses -/

section HYCOLosses

variable {Θ Λ : Type*}

/-- Physical player objective in HYCO:
$\mathsf{L}_1(\theta, \lambda) = \beta\,\mathsf{L}_{\mathrm{phy}}(\lambda) +
\mathsf{L}_{\mathrm{int}}(\theta, \lambda)$, minimized over $\lambda \in \Lambda$ for fixed
$\theta \in \Theta$. -/
def hycoPlayer1Loss (β : ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) : ℝ :=
  β * Lphy lam + Lint θ lam

/-- Definitional equality for `hycoPlayer1Loss`. -/
theorem hycoPlayer1Loss_def (β : ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) :
    hycoPlayer1Loss β Lphy Lint = fun θ lam ↦ β * Lphy lam + Lint θ lam := rfl

/-- Pointwise evaluation of `hycoPlayer1Loss`. -/
@[simp, grind =]
theorem hycoPlayer1Loss_apply (β : ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoPlayer1Loss β Lphy Lint θ lam = β * Lphy lam + Lint θ lam := rfl

/-- Synthetic player objective in HYCO:
$\mathsf{L}_2(\theta, \lambda) = \alpha\,\mathsf{L}_{\mathrm{syn}}(\theta) +
\mathsf{L}_{\mathrm{int}}(\theta, \lambda)$, minimized over $\theta \in \Theta$ for fixed
$\lambda \in \Lambda$. -/
def hycoPlayer2Loss (α : ℝ) (Lsyn : Θ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) : ℝ :=
  α * Lsyn θ + Lint θ lam

/-- Definitional equality for `hycoPlayer2Loss`. -/
theorem hycoPlayer2Loss_def (α : ℝ) (Lsyn : Θ → ℝ) (Lint : Θ → Λ → ℝ) :
    hycoPlayer2Loss α Lsyn Lint = fun θ lam ↦ α * Lsyn θ + Lint θ lam := rfl

/-- Pointwise evaluation of `hycoPlayer2Loss`. -/
@[simp, grind =]
theorem hycoPlayer2Loss_apply (α : ℝ) (Lsyn : Θ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoPlayer2Loss α Lsyn Lint θ lam = α * Lsyn θ + Lint θ lam := rfl

/-- Joint cooperative objective in HYCO:
$\mathsf{L}(\theta, \lambda) = \alpha\,\mathsf{L}_{\mathrm{syn}}(\theta) +
\beta\,\mathsf{L}_{\mathrm{phy}}(\lambda) + \mathsf{L}_{\mathrm{int}}(\theta, \lambda)$. -/
def hycoJointLoss (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ)
    (θ : Θ) (lam : Λ) : ℝ :=
  α * Lsyn θ + β * Lphy lam + Lint θ lam

/-- Definitional equality for `hycoJointLoss`. -/
theorem hycoJointLoss_def (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) :
    hycoJointLoss α β Lsyn Lphy Lint =
      fun θ lam ↦ α * Lsyn θ + β * Lphy lam + Lint θ lam := rfl

/-- Pointwise evaluation of `hycoJointLoss`. -/
@[simp, grind =]
theorem hycoJointLoss_apply (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ)
    (θ : Θ) (lam : Λ) :
    hycoJointLoss α β Lsyn Lphy Lint θ lam = α * Lsyn θ + β * Lphy lam + Lint θ lam := rfl

/-- Decomposition of the HYCO joint loss into the $\lambda$-independent synthetic term and the
physical player's objective $\mathsf{L}_1$. -/
theorem hycoJointLoss_eq_add_hycoPlayer1Loss (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ)
    (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoJointLoss α β Lsyn Lphy Lint θ lam =
      α * Lsyn θ + hycoPlayer1Loss β Lphy Lint θ lam := by
  simp only [hycoJointLoss_apply, hycoPlayer1Loss_apply, add_assoc]

/-- Decomposition of the HYCO joint loss into the $\theta$-independent physical term and the
synthetic player's objective $\mathsf{L}_2$. -/
theorem hycoJointLoss_eq_add_hycoPlayer2Loss (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ)
    (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoJointLoss α β Lsyn Lphy Lint θ lam =
      β * Lphy lam + hycoPlayer2Loss α Lsyn Lint θ lam := by
  simp only [hycoJointLoss_apply, hycoPlayer2Loss_apply]
  ring

/-- Data-free physical ablation ($\beta = 0$): when the physical model receives no observational
data, player 1 is driven solely by the interaction discrepancy $\mathsf{L}_{\mathrm{int}}$. -/
theorem hycoPlayer1Loss_zero_weight (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoPlayer1Loss 0 Lphy Lint θ lam = Lint θ lam := by simp [hycoPlayer1Loss_apply]

/-- Data-free synthetic ablation ($\alpha = 0$): player 2's objective reduces to the interaction
discrepancy $\mathsf{L}_{\mathrm{int}}$. -/
theorem hycoPlayer2Loss_zero_weight (Lsyn : Θ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoPlayer2Loss 0 Lsyn Lint θ lam = Lint θ lam := by simp [hycoPlayer2Loss_apply]

/-- Decoupled ablation ($\mathsf{L}_{\mathrm{int}} = 0$): player 1's objective depends only on the
physical parameter $\lambda$. -/
theorem hycoPlayer1Loss_zero_interaction (β : ℝ) (Lphy : Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoPlayer1Loss β Lphy (0 : Θ → Λ → ℝ) θ lam = β * Lphy lam := by
  simp [hycoPlayer1Loss_apply]

/-- Decoupled ablation ($\mathsf{L}_{\mathrm{int}} = 0$): player 2's objective depends only on the
synthetic parameter $\theta$. -/
theorem hycoPlayer2Loss_zero_interaction (α : ℝ) (Lsyn : Θ → ℝ) (θ : Θ) (lam : Λ) :
    hycoPlayer2Loss α Lsyn (0 : Θ → Λ → ℝ) θ lam = α * Lsyn θ := by
  simp [hycoPlayer2Loss_apply]

/-- Decoupled ablation ($\mathsf{L}_{\mathrm{int}} = 0$): the joint loss splits additively into
independent synthetic and physical data-fit losses. -/
theorem hycoJointLoss_zero_interaction (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (θ : Θ) (lam : Λ) :
    hycoJointLoss α β Lsyn Lphy (0 : Θ → Λ → ℝ) θ lam = α * Lsyn θ + β * Lphy lam := by
  simp [hycoJointLoss_apply]

end HYCOLosses

/-! ### 2. Nash Equilibrium Definitions and Strategic-Game Bridges -/

section NashEquilibria

/-- Constrained pure Nash equilibrium in the HYCO parameter convention
$(\theta^\star, \lambda^\star) \in S_{\mathrm{syn}} \times S_{\mathrm{phy}}$: player 1 (physical)
minimizes $L_1(\theta^\star, \cdot)$ over $\lambda \in S_{\mathrm{phy}}$ and player 2 (synthetic)
minimizes $L_2(\cdot, \lambda^\star)$ over $\theta \in S_{\mathrm{syn}}$. -/
def IsHYCONashEquilibriumOn {Θ Λ : Type*} (Ssyn : Set Θ) (Sphy : Set Λ)
    (L₁ L₂ : Θ → Λ → ℝ) (θStar : Θ) (lamStar : Λ) : Prop :=
  θStar ∈ Ssyn ∧ lamStar ∈ Sphy ∧
    (∀ lam ∈ Sphy, L₁ θStar lamStar ≤ L₁ θStar lam) ∧
    (∀ θ ∈ Ssyn, L₂ θStar lamStar ≤ L₂ θ lamStar)

/-- Definitional equality for `IsHYCONashEquilibriumOn`. -/
theorem isHYCONashEquilibriumOn_def {Θ Λ : Type*} (Ssyn : Set Θ) (Sphy : Set Λ)
    (L₁ L₂ : Θ → Λ → ℝ) (θStar : Θ) (lamStar : Λ) :
    IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar =
      (θStar ∈ Ssyn ∧ lamStar ∈ Sphy ∧
        (∀ lam ∈ Sphy, L₁ θStar lamStar ≤ L₁ θStar lam) ∧
        (∀ θ ∈ Ssyn, L₂ θStar lamStar ≤ L₂ θ lamStar)) := rfl

/-- Logical characterization of `IsHYCONashEquilibriumOn`. -/
@[grind =]
theorem isHYCONashEquilibriumOn_iff {Θ Λ : Type*} {Ssyn : Set Θ} {Sphy : Set Λ}
    {L₁ L₂ : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ} :
    IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar ↔
      θStar ∈ Ssyn ∧ lamStar ∈ Sphy ∧
        (∀ lam ∈ Sphy, L₁ θStar lamStar ≤ L₁ θStar lam) ∧
        (∀ θ ∈ Ssyn, L₂ θStar lamStar ≤ L₂ θ lamStar) := Iff.rfl

/-- Unconstrained pure Nash equilibrium in the HYCO parameter convention
$(\theta^\star, \lambda^\star) \in \Theta \times \Lambda$. -/
def IsHYCONashEquilibrium {Θ Λ : Type*} (L₁ L₂ : Θ → Λ → ℝ) (θStar : Θ) (lamStar : Λ) : Prop :=
  (∀ lam : Λ, L₁ θStar lamStar ≤ L₁ θStar lam) ∧ (∀ θ : Θ, L₂ θStar lamStar ≤ L₂ θ lamStar)

/-- Definitional equality for `IsHYCONashEquilibrium`. -/
theorem isHYCONashEquilibrium_def {Θ Λ : Type*} (L₁ L₂ : Θ → Λ → ℝ) (θStar : Θ) (lamStar : Λ) :
    IsHYCONashEquilibrium L₁ L₂ θStar lamStar =
      ((∀ lam : Λ, L₁ θStar lamStar ≤ L₁ θStar lam) ∧
        (∀ θ : Θ, L₂ θStar lamStar ≤ L₂ θ lamStar)) := rfl

/-- Logical characterization of `IsHYCONashEquilibrium`. -/
@[grind =]
theorem isHYCONashEquilibrium_iff {Θ Λ : Type*} {L₁ L₂ : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ} :
    IsHYCONashEquilibrium L₁ L₂ θStar lamStar ↔
      (∀ lam : Λ, L₁ θStar lamStar ≤ L₁ θStar lam) ∧
        (∀ θ : Θ, L₂ θStar lamStar ≤ L₂ θ lamStar) := Iff.rfl

/-- Constrained `IsHYCONashEquilibriumOn` on `Set.univ` coincides with `IsHYCONashEquilibrium`. -/
@[simp]
theorem isHYCONashEquilibriumOn_univ_iff {Θ Λ : Type*} {L₁ L₂ : Θ → Λ → ℝ}
    {θStar : Θ} {lamStar : Λ} :
    IsHYCONashEquilibriumOn Set.univ Set.univ L₁ L₂ θStar lamStar ↔
      IsHYCONashEquilibrium L₁ L₂ θStar lamStar := by
  simp [isHYCONashEquilibriumOn_iff, isHYCONashEquilibrium_iff]

/-- Constrained pure Nash equilibrium for a two-player minimization game in standard variable order
$(s_1^\star, s_2^\star) \in S_1 \times S_2$: player 1 minimizes $J_1(\cdot, s_2^\star)$ over
$s_1 \in S_1$ and player 2 minimizes $J_2(s_1^\star, \cdot)$ over $s_2 \in S_2$. -/
def IsMinNashEquilibriumOn {E₁ E₂ : Type*} (S₁ : Set E₁) (S₂ : Set E₂)
    (J₁ J₂ : E₁ → E₂ → ℝ) (s₁Star : E₁) (s₂Star : E₂) : Prop :=
  s₁Star ∈ S₁ ∧ s₂Star ∈ S₂ ∧
    (∀ s₁ ∈ S₁, J₁ s₁Star s₂Star ≤ J₁ s₁ s₂Star) ∧
    (∀ s₂ ∈ S₂, J₂ s₁Star s₂Star ≤ J₂ s₁Star s₂)

/-- Definitional equality for `IsMinNashEquilibriumOn`. -/
theorem isMinNashEquilibriumOn_def {E₁ E₂ : Type*} (S₁ : Set E₁) (S₂ : Set E₂)
    (J₁ J₂ : E₁ → E₂ → ℝ) (s₁Star : E₁) (s₂Star : E₂) :
    IsMinNashEquilibriumOn S₁ S₂ J₁ J₂ s₁Star s₂Star =
      (s₁Star ∈ S₁ ∧ s₂Star ∈ S₂ ∧
        (∀ s₁ ∈ S₁, J₁ s₁Star s₂Star ≤ J₁ s₁ s₂Star) ∧
        (∀ s₂ ∈ S₂, J₂ s₁Star s₂Star ≤ J₂ s₁Star s₂)) := rfl

/-- Logical characterization of `IsMinNashEquilibriumOn`. -/
@[grind =]
theorem isMinNashEquilibriumOn_iff {E₁ E₂ : Type*} {S₁ : Set E₁} {S₂ : Set E₂}
    {J₁ J₂ : E₁ → E₂ → ℝ} {s₁Star : E₁} {s₂Star : E₂} :
    IsMinNashEquilibriumOn S₁ S₂ J₁ J₂ s₁Star s₂Star ↔
      s₁Star ∈ S₁ ∧ s₂Star ∈ S₂ ∧
        (∀ s₁ ∈ S₁, J₁ s₁Star s₂Star ≤ J₁ s₁ s₂Star) ∧
        (∀ s₂ ∈ S₂, J₂ s₁Star s₂Star ≤ J₂ s₁Star s₂) := Iff.rfl

/-- Unconstrained pure Nash equilibrium for a two-player minimization game in standard variable
order $(s_1^\star, s_2^\star) \in E_1 \times E_2$. -/
def IsMinNashEquilibrium {E₁ E₂ : Type*} (J₁ J₂ : E₁ → E₂ → ℝ) (s₁Star : E₁) (s₂Star : E₂) :
    Prop :=
  (∀ s₁ : E₁, J₁ s₁Star s₂Star ≤ J₁ s₁ s₂Star) ∧ (∀ s₂ : E₂, J₂ s₁Star s₂Star ≤ J₂ s₁Star s₂)

/-- Definitional equality for `IsMinNashEquilibrium`. -/
theorem isMinNashEquilibrium_def {E₁ E₂ : Type*} (J₁ J₂ : E₁ → E₂ → ℝ) (s₁Star : E₁) (s₂Star : E₂) :
    IsMinNashEquilibrium J₁ J₂ s₁Star s₂Star =
      ((∀ s₁ : E₁, J₁ s₁Star s₂Star ≤ J₁ s₁ s₂Star) ∧
        (∀ s₂ : E₂, J₂ s₁Star s₂Star ≤ J₂ s₁Star s₂)) := rfl

/-- Logical characterization of `IsMinNashEquilibrium`. -/
@[grind =]
theorem isMinNashEquilibrium_iff {E₁ E₂ : Type*} {J₁ J₂ : E₁ → E₂ → ℝ}
    {s₁Star : E₁} {s₂Star : E₂} :
    IsMinNashEquilibrium J₁ J₂ s₁Star s₂Star ↔
      (∀ s₁ : E₁, J₁ s₁Star s₂Star ≤ J₁ s₁ s₂Star) ∧
        (∀ s₂ : E₂, J₂ s₁Star s₂Star ≤ J₂ s₁Star s₂) := Iff.rfl

/-- Constrained `IsMinNashEquilibriumOn` on `Set.univ` coincides with `IsMinNashEquilibrium`. -/
@[simp]
theorem isMinNashEquilibriumOn_univ_iff {E₁ E₂ : Type*} {J₁ J₂ : E₁ → E₂ → ℝ}
    {s₁Star : E₁} {s₂Star : E₂} :
    IsMinNashEquilibriumOn Set.univ Set.univ J₁ J₂ s₁Star s₂Star ↔
      IsMinNashEquilibrium J₁ J₂ s₁Star s₂Star := by
  simp [isMinNashEquilibriumOn_iff, isMinNashEquilibrium_iff]

/-- Equivalence between `IsHYCONashEquilibriumOn` (where $(\theta, \lambda)$ has player 1 acting on
the second slot $\lambda$ and player 2 acting on the first slot $\theta$) and
`IsMinNashEquilibriumOn` after swapping the two strategy slots. -/
theorem isHYCONashEquilibriumOn_iff_isMinNashEquilibriumOn_swap {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {L₁ L₂ : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ} :
    IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar ↔
      IsMinNashEquilibriumOn Sphy Ssyn (fun lam θ ↦ L₁ θ lam) (fun lam θ ↦ L₂ θ lam)
        lamStar θStar := by
  simp only [isHYCONashEquilibriumOn_iff, isMinNashEquilibriumOn_iff]
  tauto

/-- Symmetric swap equivalence between `IsMinNashEquilibriumOn` and `IsHYCONashEquilibriumOn`. -/
theorem isMinNashEquilibriumOn_iff_isHYCONashEquilibriumOn_swap {E₁ E₂ : Type*}
    {S₁ : Set E₁} {S₂ : Set E₂} {J₁ J₂ : E₁ → E₂ → ℝ} {s₁Star : E₁} {s₂Star : E₂} :
    IsMinNashEquilibriumOn S₁ S₂ J₁ J₂ s₁Star s₂Star ↔
      IsHYCONashEquilibriumOn S₂ S₁ (fun s₂ s₁ ↦ J₁ s₁ s₂) (fun s₂ s₁ ↦ J₂ s₁ s₂)
        s₂Star s₁Star := by
  simp only [isMinNashEquilibriumOn_iff, isHYCONashEquilibriumOn_iff]
  tauto

/-- Decoupled HYCO Nash equilibria ($\mathsf{L}_{\mathrm{int}} = 0$): when the interaction loss
vanishes and $\alpha, \beta > 0$, $(\theta^\star, \lambda^\star)$ is a constrained HYCO Nash
equilibrium if and only if $\theta^\star$ minimizes $\mathsf{L}_{\mathrm{syn}}$ on
$S_{\mathrm{syn}}$ and $\lambda^\star$ minimizes $\mathsf{L}_{\mathrm{phy}}$ on
$S_{\mathrm{phy}}$ independently. -/
theorem isHYCONashEquilibriumOn_zero_interaction_iff {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Lsyn : Θ → ℝ} {Lphy : Λ → ℝ} {θStar : Θ} {lamStar : Λ} :
    IsHYCONashEquilibriumOn Ssyn Sphy
      (hycoPlayer1Loss β Lphy 0) (hycoPlayer2Loss α Lsyn 0) θStar lamStar ↔
      (θStar ∈ Ssyn ∧ IsMinOn Lsyn Ssyn θStar) ∧ (lamStar ∈ Sphy ∧ IsMinOn Lphy Sphy lamStar) := by
  simp only [isHYCONashEquilibriumOn_iff, hycoPlayer1Loss_zero_interaction,
    hycoPlayer2Loss_zero_interaction, isMinOn_iff, mul_le_mul_iff_right₀ hα,
    mul_le_mul_iff_right₀ hβ]
  tauto

/-- Dependent two-player strategy profile `(s₁, s₂)` indexed by `Fin 2`. -/
def twoPlayerProfile {E₁ E₂ : Type u} (s₁ : E₁) (s₂ : E₂) :
    ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i :=
  Fin.cases s₁ (fun _ ↦ s₂)

/-- Evaluation of `twoPlayerProfile` at player `0`. -/
@[simp, grind =]
theorem twoPlayerProfile_zero {E₁ E₂ : Type u} (s₁ : E₁) (s₂ : E₂) :
    twoPlayerProfile s₁ s₂ 0 = s₁ := rfl

/-- Evaluation of `twoPlayerProfile` at player `1`. -/
@[simp, grind =]
theorem twoPlayerProfile_one {E₁ E₂ : Type u} (s₁ : E₁) (s₂ : E₂) :
    twoPlayerProfile s₁ s₂ 1 = s₂ := rfl

/-- Dependent two-player feasible strategy set family `(S₁, S₂)` indexed by `Fin 2`. -/
def twoPlayerStrategySets {E₁ E₂ : Type u} (S₁ : Set E₁) (S₂ : Set E₂) :
    ∀ i : Fin 2, Set (Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) :=
  Fin.cases S₁ (fun _ ↦ S₂)

/-- Evaluation of `twoPlayerStrategySets` at player `0`. -/
@[simp, grind =]
theorem twoPlayerStrategySets_zero {E₁ E₂ : Type u} (S₁ : Set E₁) (S₂ : Set E₂) :
    twoPlayerStrategySets S₁ S₂ 0 = S₁ := rfl

/-- Evaluation of `twoPlayerStrategySets` at player `1`. -/
@[simp, grind =]
theorem twoPlayerStrategySets_one {E₁ E₂ : Type u} (S₁ : Set E₁) (S₂ : Set E₂) :
    twoPlayerStrategySets S₁ S₂ 1 = S₂ := rfl

/-- Canonical two-player maximization utility profile on `Fin 2` associated with cost functions
`J₁, J₂ : E₁ → E₂ → ℝ`, assigning utility `-J₁(x 0, x 1)` to player `0` and `-J₂(x 0, x 1)` to
player `1`. -/
def twoPlayerNegCostProfile {E₁ E₂ : Type u} (J₁ J₂ : E₁ → E₂ → ℝ) :
    Fin 2 → (∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) → ℝ :=
  Fin.cases (fun x ↦ -J₁ (x 0) (x 1)) (fun _ x ↦ -J₂ (x 0) (x 1))

/-- Definitional equality for `twoPlayerNegCostProfile`. -/
theorem twoPlayerNegCostProfile_def {E₁ E₂ : Type u} (J₁ J₂ : E₁ → E₂ → ℝ) :
    twoPlayerNegCostProfile J₁ J₂ =
      Fin.cases (fun x ↦ -J₁ (x 0) (x 1)) (fun _ x ↦ -J₂ (x 0) (x 1)) := rfl

/-- Evaluation of `twoPlayerNegCostProfile` for player `0`. -/
@[simp, grind =]
theorem twoPlayerNegCostProfile_zero {E₁ E₂ : Type u} (J₁ J₂ : E₁ → E₂ → ℝ)
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) :
    twoPlayerNegCostProfile J₁ J₂ 0 x = -J₁ (x 0) (x 1) := rfl

/-- Evaluation of `twoPlayerNegCostProfile` for player `1`. -/
@[simp, grind =]
theorem twoPlayerNegCostProfile_one {E₁ E₂ : Type u} (J₁ J₂ : E₁ → E₂ → ℝ)
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) :
    twoPlayerNegCostProfile J₁ J₂ 1 x = -J₂ (x 0) (x 1) := rfl

private lemma update_zero_apply_zero {E₁ E₂ : Type u}
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) (y : E₁) :
    Function.update x 0 y 0 = y :=
  Function.update_self 0 y x

private lemma update_zero_apply_one {E₁ E₂ : Type u}
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) (y : E₁) :
    Function.update x 0 y 1 = x 1 :=
  Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) y x

private lemma update_one_apply_zero {E₁ E₂ : Type u}
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) (y : E₂) :
    Function.update x 1 y 0 = x 0 :=
  Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) y x

private lemma update_one_apply_one {E₁ E₂ : Type u}
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) E₁ (fun _ ↦ E₂) i) (y : E₂) :
    Function.update x 1 y 1 = y :=
  Function.update_self 1 y x

/-- Equivalence between `IsMinNashEquilibriumOn` for costs `(J₁, J₂)` and
`GameTheory.IsNashEquilibriumOn` on `Fin 2` for negated-cost utilities `twoPlayerNegCostProfile`. -/
theorem isMinNashEquilibriumOn_iff_gameTheory_isNashEquilibriumOn {E₁ E₂ : Type u}
    {S₁ : Set E₁} {S₂ : Set E₂} {J₁ J₂ : E₁ → E₂ → ℝ} {s₁Star : E₁} {s₂Star : E₂} :
    IsMinNashEquilibriumOn S₁ S₂ J₁ J₂ s₁Star s₂Star ↔
      GameTheory.IsNashEquilibriumOn (twoPlayerStrategySets S₁ S₂)
        (twoPlayerNegCostProfile J₁ J₂) (twoPlayerProfile s₁Star s₂Star) := by
  rw [isMinNashEquilibriumOn_iff, GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hs₁, hs₂, hmin₁, hmin₂⟩
    refine ⟨fun i ↦ by fin_cases i; exacts [hs₁, hs₂], fun i ↦ ?_⟩
    fin_cases i
    · intro (y : E₁) (hy : y ∈ S₁)
      change twoPlayerNegCostProfile J₁ J₂ 0
          (Function.update (twoPlayerProfile s₁Star s₂Star) 0 y) ≤
        twoPlayerNegCostProfile J₁ J₂ 0 (twoPlayerProfile s₁Star s₂Star)
      rw [twoPlayerNegCostProfile_zero, twoPlayerNegCostProfile_zero, update_zero_apply_zero,
        update_zero_apply_one, twoPlayerProfile_zero, twoPlayerProfile_one, neg_le_neg_iff]
      exact hmin₁ y hy
    · intro (y : E₂) (hy : y ∈ S₂)
      change twoPlayerNegCostProfile J₁ J₂ 1
          (Function.update (twoPlayerProfile s₁Star s₂Star) 1 y) ≤
        twoPlayerNegCostProfile J₁ J₂ 1 (twoPlayerProfile s₁Star s₂Star)
      rw [twoPlayerNegCostProfile_one, twoPlayerNegCostProfile_one, update_one_apply_zero,
        update_one_apply_one, twoPlayerProfile_zero, twoPlayerProfile_one, neg_le_neg_iff]
      exact hmin₂ y hy
  · rintro ⟨hmem, hle⟩
    refine ⟨hmem 0, hmem 1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have h := hle 0 y hy
      rwa [twoPlayerNegCostProfile_zero, twoPlayerNegCostProfile_zero, update_zero_apply_zero,
        update_zero_apply_one, twoPlayerProfile_zero, twoPlayerProfile_one, neg_le_neg_iff] at h
    · have h := hle 1 y hy
      rwa [twoPlayerNegCostProfile_one, twoPlayerNegCostProfile_one, update_one_apply_zero,
        update_one_apply_one, twoPlayerProfile_zero, twoPlayerProfile_one, neg_le_neg_iff] at h

/-- Unconstrained equivalence between `IsMinNashEquilibrium` and `GameTheory.IsNashEquilibrium`
on `Fin 2` for `twoPlayerNegCostProfile`. -/
theorem isMinNashEquilibrium_iff_gameTheory_isNashEquilibrium {E₁ E₂ : Type u}
    {J₁ J₂ : E₁ → E₂ → ℝ} {s₁Star : E₁} {s₂Star : E₂} :
    IsMinNashEquilibrium J₁ J₂ s₁Star s₂Star ↔
      GameTheory.IsNashEquilibrium (twoPlayerNegCostProfile J₁ J₂)
        (twoPlayerProfile s₁Star s₂Star) := by
  rw [← isMinNashEquilibriumOn_univ_iff, isMinNashEquilibriumOn_iff_gameTheory_isNashEquilibriumOn]
  have huniv : twoPlayerStrategySets (Set.univ : Set E₁) (Set.univ : Set E₂) = fun _ ↦ Set.univ :=
    funext fun i ↦ by fin_cases i; exacts [rfl, rfl]
  rw [huniv, GameTheory.isNashEquilibriumOn_univ_iff]

/-- Strategic-form `Fin 2` characterization of `IsHYCONashEquilibriumOn` via
`twoPlayerNegCostProfile` with player `0` = physical (`Λ`) and player `1` = synthetic (`Θ`). -/
theorem isHYCONashEquilibriumOn_iff_gameTheory_isNashEquilibriumOn {Θ Λ : Type u}
    {Ssyn : Set Θ} {Sphy : Set Λ} {L₁ L₂ : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ} :
    IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar ↔
      GameTheory.IsNashEquilibriumOn (twoPlayerStrategySets Sphy Ssyn)
        (twoPlayerNegCostProfile (fun lam θ ↦ L₁ θ lam) (fun lam θ ↦ L₂ θ lam))
        (twoPlayerProfile lamStar θStar) := by
  rw [isHYCONashEquilibriumOn_iff_isMinNashEquilibriumOn_swap,
    isMinNashEquilibriumOn_iff_gameTheory_isNashEquilibriumOn]

end NashEquilibria

/-! ### 3. Exact Potential Game Viewpoint and Idealized Block-Coordinate Descent -/

section PotentialGameAndGaussSeidel

/-- Unilateral physical deviation identity: changing $\lambda \to \lambda'$ for fixed $\theta$
changes player 1's loss $\mathsf{L}_1$ and the joint loss $\mathsf{L}$ by the exact same amount. -/
theorem hycoPlayer1Loss_sub_eq_hycoJointLoss_sub {Θ Λ : Type*} (α β : ℝ)
    (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam lam' : Λ) :
    hycoPlayer1Loss β Lphy Lint θ lam' - hycoPlayer1Loss β Lphy Lint θ lam =
      hycoJointLoss α β Lsyn Lphy Lint θ lam' - hycoJointLoss α β Lsyn Lphy Lint θ lam := by
  simp only [hycoPlayer1Loss_apply, hycoJointLoss_apply]
  ring

/-- Unilateral synthetic deviation identity: changing $\theta \to \theta'$ for fixed $\lambda$
changes player 2's loss $\mathsf{L}_2$ and the joint loss $\mathsf{L}$ by the exact same amount. -/
theorem hycoPlayer2Loss_sub_eq_hycoJointLoss_sub {Θ Λ : Type*} (α β : ℝ)
    (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ θ' : Θ) (lam : Λ) :
    hycoPlayer2Loss α Lsyn Lint θ' lam - hycoPlayer2Loss α Lsyn Lint θ lam =
      hycoJointLoss α β Lsyn Lphy Lint θ' lam - hycoJointLoss α β Lsyn Lphy Lint θ lam := by
  simp only [hycoPlayer2Loss_apply, hycoJointLoss_apply]
  ring

/-- Unconstrained Monderer–Shapley exact potentiality of the negated HYCO joint loss: in the
two-player strategic maximization game where player `0` chooses $\lambda \in \Lambda$ with utility
$-\mathsf{L}_1(\theta, \lambda)$ and player `1` chooses $\theta \in \Theta$ with utility
$-\mathsf{L}_2(\theta, \lambda)$, the negated joint loss $-\mathsf{L}(\theta, \lambda)$ is an exact
potential on $\Lambda \times \Theta$. -/
theorem isExactPotential_neg_hycoJointLoss {Θ Λ : Type u} (α β : ℝ)
    (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) :
    GameTheory.IsExactPotential
      (twoPlayerNegCostProfile
        (fun lam θ ↦ hycoPlayer1Loss β Lphy Lint θ lam)
        (fun lam θ ↦ hycoPlayer2Loss α Lsyn Lint θ lam))
      (fun x ↦ -hycoJointLoss α β Lsyn Lphy Lint (x 1) (x 0)) := by
  rw [GameTheory.isExactPotential_iff]
  intro x i
  fin_cases i
  · intro (y : Λ)
    change twoPlayerNegCostProfile (fun lam θ ↦ hycoPlayer1Loss β Lphy Lint θ lam)
        (fun lam θ ↦ hycoPlayer2Loss α Lsyn Lint θ lam) 0 (Function.update x 0 y) -
      twoPlayerNegCostProfile (fun lam θ ↦ hycoPlayer1Loss β Lphy Lint θ lam)
        (fun lam θ ↦ hycoPlayer2Loss α Lsyn Lint θ lam) 0 x =
      -hycoJointLoss α β Lsyn Lphy Lint (Function.update x 0 y 1) (Function.update x 0 y 0) -
        -hycoJointLoss α β Lsyn Lphy Lint (x 1) (x 0)
    rw [twoPlayerNegCostProfile_zero, twoPlayerNegCostProfile_zero, update_zero_apply_zero,
      update_zero_apply_one]
    linarith [hycoPlayer1Loss_sub_eq_hycoJointLoss_sub α β Lsyn Lphy Lint (x 1) (x 0) y]
  · intro (y : Θ)
    change twoPlayerNegCostProfile (fun lam θ ↦ hycoPlayer1Loss β Lphy Lint θ lam)
        (fun lam θ ↦ hycoPlayer2Loss α Lsyn Lint θ lam) 1 (Function.update x 1 y) -
      twoPlayerNegCostProfile (fun lam θ ↦ hycoPlayer1Loss β Lphy Lint θ lam)
        (fun lam θ ↦ hycoPlayer2Loss α Lsyn Lint θ lam) 1 x =
      -hycoJointLoss α β Lsyn Lphy Lint (Function.update x 1 y 1) (Function.update x 1 y 0) -
        -hycoJointLoss α β Lsyn Lphy Lint (x 1) (x 0)
    rw [twoPlayerNegCostProfile_one, twoPlayerNegCostProfile_one, update_one_apply_zero,
      update_one_apply_one]
    linarith [hycoPlayer2Loss_sub_eq_hycoJointLoss_sub α β Lsyn Lphy Lint (x 1) y (x 0)]

/-- Constrained Monderer–Shapley exact potentiality of the negated HYCO joint loss on
$S_{\mathrm{phy}} \times S_{\mathrm{syn}}$. -/
theorem isExactPotentialOn_neg_hycoJointLoss {Θ Λ : Type u}
    (Ssyn : Set Θ) (Sphy : Set Λ) (α β : ℝ)
    (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) :
    GameTheory.IsExactPotentialOn (twoPlayerStrategySets Sphy Ssyn)
      (twoPlayerNegCostProfile
        (fun lam θ ↦ hycoPlayer1Loss β Lphy Lint θ lam)
        (fun lam θ ↦ hycoPlayer2Loss α Lsyn Lint θ lam))
      (fun x ↦ -hycoJointLoss α β Lsyn Lphy Lint (x 1) (x 0)) := by
  rw [GameTheory.isExactPotentialOn_iff]
  intro x _ i y _
  exact GameTheory.isExactPotential_iff.mp
    (isExactPotential_neg_hycoJointLoss α β Lsyn Lphy Lint) x i y

/-- Partial Fréchet derivative identity with respect to the physical parameter $\Lambda$:
$\partial_\Lambda \mathsf{L}(\theta, \lambda) = \partial_\Lambda \mathsf{L}_1(\theta, \lambda)$
holds unconditionally without any differentiability assumptions on $\mathsf{L}_{\mathrm{syn}}$,
$\mathsf{L}_{\mathrm{phy}}$, or $\mathsf{L}_{\mathrm{int}}$, since
$\alpha\,\mathsf{L}_{\mathrm{syn}}(\theta)$ is constant in $\lambda$. -/
theorem fderiv_hycoJointLoss_right_eq {Θ Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    fderiv ℝ (fun lam' ↦ hycoJointLoss α β Lsyn Lphy Lint θ lam') lam =
      fderiv ℝ (fun lam' ↦ hycoPlayer1Loss β Lphy Lint θ lam') lam := by
  have hfun : (fun lam' ↦ hycoJointLoss α β Lsyn Lphy Lint θ lam') =
      fun lam' ↦ α * Lsyn θ + hycoPlayer1Loss β Lphy Lint θ lam' :=
    funext fun lam' ↦ hycoJointLoss_eq_add_hycoPlayer1Loss α β Lsyn Lphy Lint θ lam'
  rw [hfun, fderiv_const_add]

/-- Partial Fréchet derivative identity with respect to the synthetic parameter $\Theta$:
$\partial_\Theta \mathsf{L}(\theta, \lambda) = \partial_\Theta \mathsf{L}_2(\theta, \lambda)$
holds unconditionally without any differentiability assumptions on $\mathsf{L}_{\mathrm{syn}}$,
$\mathsf{L}_{\mathrm{phy}}$, or $\mathsf{L}_{\mathrm{int}}$, since
$\beta\,\mathsf{L}_{\mathrm{phy}}(\lambda)$ is constant in $\theta$. -/
theorem fderiv_hycoJointLoss_left_eq {Θ Λ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α β : ℝ) (Lsyn : Θ → ℝ) (Lphy : Λ → ℝ) (Lint : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) :
    fderiv ℝ (fun θ' ↦ hycoJointLoss α β Lsyn Lphy Lint θ' lam) θ =
      fderiv ℝ (fun θ' ↦ hycoPlayer2Loss α Lsyn Lint θ' lam) θ := by
  have hfun : (fun θ' ↦ hycoJointLoss α β Lsyn Lphy Lint θ' lam) =
      fun θ' ↦ β * Lphy lam + hycoPlayer2Loss α Lsyn Lint θ' lam :=
    funext fun θ' ↦ hycoJointLoss_eq_add_hycoPlayer2Loss α β Lsyn Lphy Lint θ' lam
  rw [hfun, fderiv_const_add]

/-- Every global minimizer $(\theta^\star, \lambda^\star) \in S_{\mathrm{syn}} \times
S_{\mathrm{phy}}$ of the HYCO joint loss $\mathsf{L}$ is a constrained pure Nash equilibrium of
the coupled HYCO game $(\mathsf{L}_1, \mathsf{L}_2)$. -/
theorem isHYCONashEquilibriumOn_of_forall_hycoJointLoss_le {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {α β : ℝ}
    {Lsyn : Θ → ℝ} {Lphy : Λ → ℝ} {Lint : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ}
    (hθ : θStar ∈ Ssyn) (hlam : lamStar ∈ Sphy)
    (hmin : ∀ θ ∈ Ssyn, ∀ lam ∈ Sphy,
      hycoJointLoss α β Lsyn Lphy Lint θStar lamStar ≤
        hycoJointLoss α β Lsyn Lphy Lint θ lam) :
    IsHYCONashEquilibriumOn Ssyn Sphy
      (hycoPlayer1Loss β Lphy Lint) (hycoPlayer2Loss α Lsyn Lint) θStar lamStar := by
  refine ⟨hθ, hlam, fun lam hlam_mem ↦ ?_, fun θ hθ_mem ↦ ?_⟩
  · linarith [hmin θStar hθ lam hlam_mem,
      hycoPlayer1Loss_sub_eq_hycoJointLoss_sub α β Lsyn Lphy Lint θStar lamStar lam]
  · linarith [hmin θ hθ_mem lamStar hlam,
      hycoPlayer2Loss_sub_eq_hycoJointLoss_sub α β Lsyn Lphy Lint θStar θ lamStar]

/-- `IsMinOn` product-set wrapper: if $(\theta^\star, \lambda^\star) \in S_{\mathrm{syn}} \times
S_{\mathrm{phy}}$ minimizes `Function.uncurry (hycoJointLoss α β Lsyn Lphy Lint)` on
`Ssyn ×ˢ Sphy`, then $(\theta^\star, \lambda^\star)$ is a constrained HYCO Nash equilibrium. -/
theorem isHYCONashEquilibriumOn_of_isMinOn_hycoJointLoss {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {α β : ℝ}
    {Lsyn : Θ → ℝ} {Lphy : Λ → ℝ} {Lint : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ}
    (hmem : (θStar, lamStar) ∈ Ssyn ×ˢ Sphy)
    (hmin : IsMinOn (Function.uncurry (hycoJointLoss α β Lsyn Lphy Lint))
      (Ssyn ×ˢ Sphy) (θStar, lamStar)) :
    IsHYCONashEquilibriumOn Ssyn Sphy
      (hycoPlayer1Loss β Lphy Lint) (hycoPlayer2Loss α Lsyn Lint) θStar lamStar :=
  isHYCONashEquilibriumOn_of_forall_hycoJointLoss_le hmem.1 hmem.2 fun θ hθ lam hlam ↦
    isMinOn_iff.mp hmin (θ, lam) ⟨hθ, hlam⟩

/-- Idealized Gauss–Seidel block-coordinate descent step from $(\theta, \lambda)$ to
$(\theta', \lambda')$ on $S_{\mathrm{syn}} \times S_{\mathrm{phy}}$: first
$\lambda' \in S_{\mathrm{phy}}$ minimizes $L_1(\theta, \cdot)$ on $S_{\mathrm{phy}}$, and then
$\theta' \in S_{\mathrm{syn}}$ minimizes $L_2(\cdot, \lambda')$ on $S_{\mathrm{syn}}$ using the
freshly updated $\lambda'$. -/
def IsExactGaussSeidelStep {Θ Λ : Type*} (Ssyn : Set Θ) (Sphy : Set Λ)
    (L₁ L₂ : Θ → Λ → ℝ) (θ : Θ) (_lam : Λ) (θ' : Θ) (lam' : Λ) : Prop :=
  lam' ∈ Sphy ∧ (∀ l ∈ Sphy, L₁ θ lam' ≤ L₁ θ l) ∧
    θ' ∈ Ssyn ∧ (∀ t ∈ Ssyn, L₂ θ' lam' ≤ L₂ t lam')

/-- Definitional equality for `IsExactGaussSeidelStep`. -/
theorem isExactGaussSeidelStep_def {Θ Λ : Type*} (Ssyn : Set Θ) (Sphy : Set Λ)
    (L₁ L₂ : Θ → Λ → ℝ) (θ : Θ) (lam : Λ) (θ' : Θ) (lam' : Λ) :
    IsExactGaussSeidelStep Ssyn Sphy L₁ L₂ θ lam θ' lam' =
      (lam' ∈ Sphy ∧ (∀ l ∈ Sphy, L₁ θ lam' ≤ L₁ θ l) ∧
        θ' ∈ Ssyn ∧ (∀ t ∈ Ssyn, L₂ θ' lam' ≤ L₂ t lam')) := rfl

/-- Logical characterization of `IsExactGaussSeidelStep`. -/
@[grind =]
theorem isExactGaussSeidelStep_iff {Θ Λ : Type*} {Ssyn : Set Θ} {Sphy : Set Λ}
    {L₁ L₂ : Θ → Λ → ℝ} {θ : Θ} {lam : Λ} {θ' : Θ} {lam' : Λ} :
    IsExactGaussSeidelStep Ssyn Sphy L₁ L₂ θ lam θ' lam' ↔
      lam' ∈ Sphy ∧ (∀ l ∈ Sphy, L₁ θ lam' ≤ L₁ θ l) ∧
        θ' ∈ Ssyn ∧ (∀ t ∈ Ssyn, L₂ θ' lam' ≤ L₂ t lam') := Iff.rfl

/-- One-step monotonic decrease of the HYCO joint loss under an idealized Gauss–Seidel step: both
half-steps decrease $\mathsf{L}$ monotonically,
$\mathsf{L}(\theta', \lambda') \le \mathsf{L}(\theta, \lambda') \le \mathsf{L}(\theta, \lambda)$. -/
theorem hycoJointLoss_le_of_isExactGaussSeidelStep {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {α β : ℝ}
    {Lsyn : Θ → ℝ} {Lphy : Λ → ℝ} {Lint : Θ → Λ → ℝ} {θ θ' : Θ} {lam lam' : Λ}
    (hθ : θ ∈ Ssyn) (hlam : lam ∈ Sphy)
    (hstep : IsExactGaussSeidelStep Ssyn Sphy
      (hycoPlayer1Loss β Lphy Lint) (hycoPlayer2Loss α Lsyn Lint) θ lam θ' lam') :
    hycoJointLoss α β Lsyn Lphy Lint θ' lam' ≤ hycoJointLoss α β Lsyn Lphy Lint θ lam' ∧
      hycoJointLoss α β Lsyn Lphy Lint θ lam' ≤ hycoJointLoss α β Lsyn Lphy Lint θ lam := by
  rcases hstep with ⟨_, hmin1, _, hmin2⟩
  exact ⟨by linarith [hmin2 θ hθ,
      hycoPlayer2Loss_sub_eq_hycoJointLoss_sub α β Lsyn Lphy Lint θ θ' lam'],
    by linarith [hmin1 lam hlam,
      hycoPlayer1Loss_sub_eq_hycoJointLoss_sub α β Lsyn Lphy Lint θ lam lam']⟩

/-- Trajectory monotonicity of idealized Gauss–Seidel block-coordinate descent: along any sequence
$(\theta^k, \lambda^k)_{k \in \mathbb{N}}$ initialized in $S_{\mathrm{syn}} \times S_{\mathrm{phy}}$
such that each transition is an exact Gauss–Seidel step, the HYCO joint potential
$k \mapsto \mathsf{L}(\theta^k, \lambda^k)$ is monotonically non-increasing (`Antitone`). -/
theorem antitone_hycoJointLoss_of_forall_isExactGaussSeidelStep {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {α β : ℝ}
    {Lsyn : Θ → ℝ} {Lphy : Λ → ℝ} {Lint : Θ → Λ → ℝ} {θSeq : ℕ → Θ} {lamSeq : ℕ → Λ}
    (hθ0 : θSeq 0 ∈ Ssyn) (hlam0 : lamSeq 0 ∈ Sphy)
    (hsteps : ∀ k, IsExactGaussSeidelStep Ssyn Sphy
      (hycoPlayer1Loss β Lphy Lint) (hycoPlayer2Loss α Lsyn Lint)
      (θSeq k) (lamSeq k) (θSeq (k + 1)) (lamSeq (k + 1))) :
    Antitone (fun k ↦ hycoJointLoss α β Lsyn Lphy Lint (θSeq k) (lamSeq k)) := by
  have hmem : ∀ k, θSeq k ∈ Ssyn ∧ lamSeq k ∈ Sphy := fun k ↦
    Nat.rec ⟨hθ0, hlam0⟩ (fun n _ ↦ ⟨(hsteps n).2.2.1, (hsteps n).1⟩) k
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := hycoJointLoss_le_of_isExactGaussSeidelStep (hmem k).1 (hmem k).2 (hsteps k)
  exact hdec.1.trans hdec.2

/-- Any stationary point $(\theta^\star, \lambda^\star)$ of the idealized Gauss–Seidel step
relation (satisfying `IsExactGaussSeidelStep Ssyn Sphy L₁ L₂ θStar lamStar θStar lamStar`) is a
constrained pure Nash equilibrium. -/
theorem isHYCONashEquilibriumOn_of_isExactGaussSeidelStep_self {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {L₁ L₂ : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ}
    (hself : IsExactGaussSeidelStep Ssyn Sphy L₁ L₂ θStar lamStar θStar lamStar) :
    IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar :=
  ⟨hself.2.2.1, hself.1, hself.2.1, hself.2.2.2⟩

/-- Converse characterization: $(\theta^\star, \lambda^\star)$ is a stationary point of
`IsExactGaussSeidelStep` if and only if it is a constrained HYCO Nash equilibrium. -/
theorem isExactGaussSeidelStep_self_iff_isHYCONashEquilibriumOn {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {L₁ L₂ : Θ → Λ → ℝ} {θStar : Θ} {lamStar : Λ} :
    IsExactGaussSeidelStep Ssyn Sphy L₁ L₂ θStar lamStar θStar lamStar ↔
      IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar := by
  simp only [isExactGaussSeidelStep_iff, isHYCONashEquilibriumOn_iff]
  tauto

/-- Single-valued Gauss–Seidel map fixed-point corollary: if `stepMap : Θ × Λ → Θ × Λ` selects an
exact Gauss–Seidel update on $S_{\mathrm{syn}} \times S_{\mathrm{phy}}$, then every fixed point
$p^\star \in S_{\mathrm{syn}} \times S_{\mathrm{phy}}$ of `stepMap` is a constrained HYCO Nash
equilibrium. -/
theorem isHYCONashEquilibriumOn_of_isFixedPt_gaussSeidel {Θ Λ : Type*}
    {Ssyn : Set Θ} {Sphy : Set Λ} {L₁ L₂ : Θ → Λ → ℝ}
    {stepMap : Θ × Λ → Θ × Λ} {pStar : Θ × Λ}
    (hp : pStar ∈ Ssyn ×ˢ Sphy)
    (hstep : ∀ p ∈ Ssyn ×ˢ Sphy,
      IsExactGaussSeidelStep Ssyn Sphy L₁ L₂ p.1 p.2 (stepMap p).1 (stepMap p).2)
    (hfix : Function.IsFixedPt stepMap pStar) :
    IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ pStar.1 pStar.2 := by
  have hs := hstep pStar hp
  rw [hfix.eq] at hs
  exact isHYCONashEquilibriumOn_of_isExactGaussSeidelStep_self hs

end PotentialGameAndGaussSeidel

/-! ### 4. Sequential Lower Semicontinuity on Subsets -/

section SequentialLowerSemicontinuity

/-- Sequential lower semicontinuity of $f : X \to \mathbb{R}$ on a subset $S \subseteq X$:
for every sequence $(u_n)_{n \in \mathbb{N}}$ in $S$ converging to $x \in S$ and every threshold
$y < f(x)$, one eventually has $y < f(u_n)$. Formulated directly via strict lower thresholds to
avoid conditional completeness coboundedness assumptions on $\mathbb{R}$. -/
def SeqLowerSemicontinuousOn {X : Type*} [TopologicalSpace X] (f : X → ℝ) (S : Set X) : Prop :=
  ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ S) → x ∈ S → Tendsto u atTop (𝓝 x) →
    ∀ y < f x, ∀ᶠ n in atTop, y < f (u n)

/-- Definitional equality for `SeqLowerSemicontinuousOn`. -/
theorem seqLowerSemicontinuousOn_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) (S : Set X) :
    SeqLowerSemicontinuousOn f S =
      (∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ S) → x ∈ S → Tendsto u atTop (𝓝 x) →
        ∀ y < f x, ∀ᶠ n in atTop, y < f (u n)) := rfl

/-- Logical characterization of `SeqLowerSemicontinuousOn`. -/
@[grind =]
theorem seqLowerSemicontinuousOn_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} {S : Set X} :
    SeqLowerSemicontinuousOn f S ↔
      ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ S) → x ∈ S → Tendsto u atTop (𝓝 x) →
        ∀ y < f x, ∀ᶠ n in atTop, y < f (u n) := Iff.rfl

/-- Extended-real `liminf` characterization of `SeqLowerSemicontinuousOn`: $f : X \to \mathbb{R}$
is sequentially lower semicontinuous on $S$ if and only if $(f(x) : \overline{\mathbb{R}}) \le
\liminf_{n \to \infty} (f(u_n) : \overline{\mathbb{R}})$ for every sequence $u_n \in S$ converging
to $x \in S$. -/
theorem seqLowerSemicontinuousOn_iff_ereal_liminf {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} :
    SeqLowerSemicontinuousOn f S ↔
      ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ S) → x ∈ S → Tendsto u atTop (𝓝 x) →
        (f x : EReal) ≤ Filter.liminf (fun n ↦ (f (u n) : EReal)) atTop := by
  rw [seqLowerSemicontinuousOn_iff]
  refine forall_congr' fun u ↦ forall_congr' fun x ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    obtain ⟨y, hzy, hyfx⟩ := EReal.lt_iff_exists_real_btwn.mp hz
    have hev : ∀ᶠ n in atTop, (y : EReal) ≤ (f (u n) : EReal) :=
      (h y (EReal.coe_lt_coe_iff.mp hyfx)).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mpr hn).le
    exact hzy.le.trans (Filter.le_liminf_of_le (by isBoundedDefault) hev)
  · intro hle y hy
    exact (Filter.eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hy).trans_le hle)).mono
      fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn

/-- Sequential limit comparison: if $f$ is sequentially lower semicontinuous on $S$, $u_n \in S$
converges to $x \in S$, $f(u_n) \le b_n$, and $b_n \to b$ in $\mathbb{R}$, then $f(x) \le b$. -/
theorem SeqLowerSemicontinuousOn.le_of_tendsto {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} (hf : SeqLowerSemicontinuousOn f S)
    {u : ℕ → X} {x : X} {bSeq : ℕ → ℝ} {b : ℝ}
    (hu : ∀ n, u n ∈ S) (hx : x ∈ S) (hut : Tendsto u atTop (𝓝 x))
    (hbt : Tendsto bSeq atTop (𝓝 b)) (hle : ∀ n, f (u n) ≤ bSeq n) :
    f x ≤ b := by
  by_contra! hlt
  obtain ⟨y, hby, hyfx⟩ := exists_between hlt
  obtain ⟨n, hfn, hbn⟩ :=
    ((hf u x hu hx hut y hyfx).and (hbt.eventually (gt_mem_nhds hby))).exists
  linarith [hle n]

/-- Every topological lower semicontinuous function on $S$ is sequentially lower semicontinuous on
$S$. -/
theorem LowerSemicontinuousOn.seqLowerSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} (hf : LowerSemicontinuousOn f S) :
    SeqLowerSemicontinuousOn f S := fun _ x hu hx hut y hy ↦
  (tendsto_nhdsWithin_iff.mpr ⟨hut, Eventually.of_forall hu⟩).eventually (hf x hx y hy)

/-- Every function continuous on $S$ is sequentially lower semicontinuous on $S$. -/
theorem ContinuousOn.seqLowerSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} (hf : ContinuousOn f S) : SeqLowerSemicontinuousOn f S :=
  LowerSemicontinuousOn.seqLowerSemicontinuousOn hf.lowerSemicontinuousOn

/-- Constant functions are sequentially lower semicontinuous on every subset $S$. -/
theorem seqLowerSemicontinuousOn_const {X : Type*} [TopologicalSpace X] (c : ℝ) (S : Set X) :
    SeqLowerSemicontinuousOn (fun _ ↦ c) S :=
  ContinuousOn.seqLowerSemicontinuousOn continuousOn_const

/-- Monotonicity of `SeqLowerSemicontinuousOn` under subset inclusion $T \subseteq S$. -/
theorem SeqLowerSemicontinuousOn.mono {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S T : Set X} (hf : SeqLowerSemicontinuousOn f S) (hTS : T ⊆ S) :
    SeqLowerSemicontinuousOn f T :=
  fun u x hu hx hut y hy ↦ hf u x (fun n ↦ hTS (hu n)) (hTS hx) hut y hy

/-- Precomposition of a sequentially lower semicontinuous function with a continuous map preserving
feasible sets. -/
theorem SeqLowerSemicontinuousOn.comp_continuousOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → ℝ} {S : Set X} {T : Set Y} {g : X → Y}
    (hf : SeqLowerSemicontinuousOn f T) (hg : ContinuousOn g S) (hmaps : Set.MapsTo g S T) :
    SeqLowerSemicontinuousOn (f ∘ g) S := fun u x hu hx hut y hy ↦
  hf (g ∘ u) (g x) (fun n ↦ hmaps (hu n)) (hmaps hx)
    ((hg x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hut, Eventually.of_forall hu⟩)) y hy

/-- Closure of `SeqLowerSemicontinuousOn` under pointwise addition. -/
theorem SeqLowerSemicontinuousOn.add {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {S : Set X} (hf : SeqLowerSemicontinuousOn f S)
    (hg : SeqLowerSemicontinuousOn g S) :
    SeqLowerSemicontinuousOn (fun x ↦ f x + g x) S := by
  intro u x hu hx hut y hy
  set δ := (f x + g x - y) / 2
  refine ((hf u x hu hx hut (f x - δ) (by dsimp [δ]; linarith)).and
    (hg u x hu hx hut (g x - δ) (by dsimp [δ]; linarith))).mono fun _ ⟨hnf, hng⟩ ↦ ?_
  dsimp [δ] at hnf hng
  linarith

/-- Closure of `SeqLowerSemicontinuousOn` under multiplication by a non-negative constant
$0 \le c$. -/
theorem SeqLowerSemicontinuousOn.const_mul {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} (hf : SeqLowerSemicontinuousOn f S) {c : ℝ} (hc : 0 ≤ c) :
    SeqLowerSemicontinuousOn (fun x ↦ c * f x) S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa only [zero_mul] using seqLowerSemicontinuousOn_const 0 S
  · intro u x hu hx hut y hy
    refine (hf u x hu hx hut (y / c) ((div_lt_iff₀ hc_pos).mpr (by linarith))).mono fun n hn ↦ ?_
    linarith [(div_lt_iff₀ hc_pos).mp hn]

/-- Equivalence between topological `LowerSemicontinuousOn` and `SeqLowerSemicontinuousOn` whenever
the subspace $S \subseteq X$ has a first-countable topology (in particular, whenever $S$ is
metrizable). -/
theorem lowerSemicontinuousOn_iff_seqLowerSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} [FirstCountableTopology S] :
    LowerSemicontinuousOn f S ↔ SeqLowerSemicontinuousOn f S := by
  refine ⟨LowerSemicontinuousOn.seqLowerSemicontinuousOn, fun hseq ↦ ?_⟩
  rw [← lowerSemicontinuous_restrict_iff, lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rw [← isSeqClosed_iff_isClosed]
  exact fun u x hu hut ↦ hseq.le_of_tendsto (fun n ↦ (u n).2) x.2
    (continuous_subtype_val.continuousAt.tendsto.comp hut) tendsto_const_nhds hu

end SequentialLowerSemicontinuity

/-! ### 5. Two-Player Convex Game Nash Equilibrium Existence (Proposition 8.2) -/

section ConvexGameNashExistence

/-- Player 1's constrained best-response set $\mathrm{BR}_1(s_2) :=
\arg\min_{s_1 \in S_1} J_1(s_1, s_2)$ against $s_2$. -/
def bestResponseSet1 {E₁ E₂ : Type*} (S₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) (s₂ : E₂) : Set E₁ :=
  {s₁ ∈ S₁ | ∀ t₁ ∈ S₁, J₁ s₁ s₂ ≤ J₁ t₁ s₂}

/-- Definitional equality for `bestResponseSet1`. -/
theorem bestResponseSet1_def {E₁ E₂ : Type*} (S₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) (s₂ : E₂) :
    bestResponseSet1 S₁ J₁ s₂ = {s₁ ∈ S₁ | ∀ t₁ ∈ S₁, J₁ s₁ s₂ ≤ J₁ t₁ s₂} := rfl

/-- Membership characterization for `bestResponseSet1`. -/
@[simp, grind =]
theorem mem_bestResponseSet1_iff {E₁ E₂ : Type*} {S₁ : Set E₁} {J₁ : E₁ → E₂ → ℝ}
    {s₂ : E₂} {s₁ : E₁} :
    s₁ ∈ bestResponseSet1 S₁ J₁ s₂ ↔ s₁ ∈ S₁ ∧ ∀ t₁ ∈ S₁, J₁ s₁ s₂ ≤ J₁ t₁ s₂ := Iff.rfl

/-- Player 2's constrained best-response set $\mathrm{BR}_2(s_1) :=
\arg\min_{s_2 \in S_2} J_2(s_1, s_2)$ against $s_1$. -/
def bestResponseSet2 {E₁ E₂ : Type*} (S₂ : Set E₂) (J₂ : E₁ → E₂ → ℝ) (s₁ : E₁) : Set E₂ :=
  {s₂ ∈ S₂ | ∀ t₂ ∈ S₂, J₂ s₁ s₂ ≤ J₂ s₁ t₂}

/-- Definitional equality for `bestResponseSet2`. -/
theorem bestResponseSet2_def {E₁ E₂ : Type*} (S₂ : Set E₂) (J₂ : E₁ → E₂ → ℝ) (s₁ : E₁) :
    bestResponseSet2 S₂ J₂ s₁ = {s₂ ∈ S₂ | ∀ t₂ ∈ S₂, J₂ s₁ s₂ ≤ J₂ s₁ t₂} := rfl

/-- Membership characterization for `bestResponseSet2`. -/
@[simp, grind =]
theorem mem_bestResponseSet2_iff {E₁ E₂ : Type*} {S₂ : Set E₂} {J₂ : E₁ → E₂ → ℝ}
    {s₁ : E₁} {s₂ : E₂} :
    s₂ ∈ bestResponseSet2 S₂ J₂ s₁ ↔ s₂ ∈ S₂ ∧ ∀ t₂ ∈ S₂, J₂ s₁ s₂ ≤ J₂ s₁ t₂ := Iff.rfl

private lemma convex_bestResponseSet1 {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    {S₁ : Set E₁} {J₁ : E₁ → E₂ → ℝ} {s₂ : E₂} (hconv : ConvexOn ℝ S₁ (fun s₁ ↦ J₁ s₁ s₂)) :
    Convex ℝ (bestResponseSet1 S₁ J₁ s₂) := by
  intro x hx y hy a b ha hb hab
  rw [mem_bestResponseSet1_iff] at hx hy ⊢
  refine ⟨hconv.1 hx.1 hy.1 ha hb hab, fun t₁ ht₁ ↦ ?_⟩
  calc
    J₁ (a • x + b • y) s₂ ≤ a * J₁ x s₂ + b * J₁ y s₂ := hconv.2 hx.1 hy.1 ha hb hab
    _ ≤ a * J₁ t₁ s₂ + b * J₁ t₁ s₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 t₁ ht₁) ha)
        (mul_le_mul_of_nonneg_left (hy.2 t₁ ht₁) hb)
    _ = J₁ t₁ s₂ := by rw [← add_mul, hab, one_mul]

private lemma convex_bestResponseSet2 {E₁ E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂]
    {S₂ : Set E₂} {J₂ : E₁ → E₂ → ℝ} {s₁ : E₁} (hconv : ConvexOn ℝ S₂ (fun s₂ ↦ J₂ s₁ s₂)) :
    Convex ℝ (bestResponseSet2 S₂ J₂ s₁) := by
  intro x hx y hy a b ha hb hab
  rw [mem_bestResponseSet2_iff] at hx hy ⊢
  refine ⟨hconv.1 hx.1 hy.1 ha hb hab, fun t₂ ht₂ ↦ ?_⟩
  calc
    J₂ s₁ (a • x + b • y) ≤ a * J₂ s₁ x + b * J₂ s₁ y := hconv.2 hx.1 hy.1 ha hb hab
    _ ≤ a * J₂ s₁ t₂ + b * J₂ s₁ t₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 t₂ ht₂) ha)
        (mul_le_mul_of_nonneg_left (hy.2 t₂ ht₂) hb)
    _ = J₂ s₁ t₂ := by rw [← add_mul, hab, one_mul]

private lemma firstCountableTopology_prod_set {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (S₁ : Set X) (S₂ : Set Y)
    [FirstCountableTopology S₁] [FirstCountableTopology S₂] :
    FirstCountableTopology (S₁ ×ˢ S₂) :=
  (Homeomorph.Set.prod S₁ S₂).isInducing.firstCountableTopology

/-- Pure Nash equilibrium existence for two-player convex games on nonempty, convex, compact
metrizable subsets $S_1, S_2$ of real locally convex Hausdorff topological vector spaces $E_1, E_2$:
if each cost $J_i$ is convex in player $i$'s own variable on $S_i$, sequentially lower
semicontinuous on $S_1 \times S_2$, and continuous in the opponent's variable, then there exists a
pure Nash equilibrium $(s_1^\star, s_2^\star) \in S_1 \times S_2$. -/
theorem exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn
    {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [T2Space E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    {S₁ : Set E₁} {S₂ : Set E₂} {J₁ J₂ : E₁ → E₂ → ℝ}
    (hS₁_ne : S₁.Nonempty) (hS₁_conv : Convex ℝ S₁) (hS₁_cpt : IsCompact S₁)
    (hS₁_metr : TopologicalSpace.MetrizableSpace S₁)
    (hS₂_ne : S₂.Nonempty) (hS₂_conv : Convex ℝ S₂) (hS₂_cpt : IsCompact S₂)
    (hS₂_metr : TopologicalSpace.MetrizableSpace S₂)
    (hJ₁_conv : ∀ s₂ ∈ S₂, ConvexOn ℝ S₁ (fun s₁ ↦ J₁ s₁ s₂))
    (hJ₂_conv : ∀ s₁ ∈ S₁, ConvexOn ℝ S₂ (fun s₂ ↦ J₂ s₁ s₂))
    (hJ₁_lsc : SeqLowerSemicontinuousOn (Function.uncurry J₁) (S₁ ×ˢ S₂))
    (hJ₂_lsc : SeqLowerSemicontinuousOn (Function.uncurry J₂) (S₁ ×ˢ S₂))
    (hJ₁_cont : ∀ s₁ ∈ S₁, ContinuousOn (fun s₂ ↦ J₁ s₁ s₂) S₂)
    (hJ₂_cont : ∀ s₂ ∈ S₂, ContinuousOn (fun s₁ ↦ J₂ s₁ s₂) S₁) :
    ∃ s₁Star s₂Star, IsMinNashEquilibriumOn S₁ S₂ J₁ J₂ s₁Star s₂Star := by
  have _ : TopologicalSpace.MetrizableSpace S₁ := hS₁_metr
  have _ : TopologicalSpace.MetrizableSpace S₂ := hS₂_metr
  have _ : FirstCountableTopology (S₁ ×ˢ S₂) := firstCountableTopology_prod_set S₁ S₂
  let K : Set (E₁ × E₂) := S₁ ×ˢ S₂
  let Φ : E₁ × E₂ → Set (E₁ × E₂) :=
    fun p ↦ bestResponseSet1 S₁ J₁ p.2 ×ˢ bestResponseSet2 S₂ J₂ p.1
  have hBR1_ne : ∀ s₂ ∈ S₂, (bestResponseSet1 S₁ J₁ s₂).Nonempty := fun s₂ hs₂ ↦ by
    have hlsc : LowerSemicontinuousOn (fun s₁ ↦ J₁ s₁ s₂) S₁ :=
      (lowerSemicontinuousOn_iff_seqLowerSemicontinuousOn (S := S₁)).mpr
        (hJ₁_lsc.comp_continuousOn (continuous_id.prodMk continuous_const).continuousOn
          fun _ hs₁ ↦ ⟨hs₁, hs₂⟩)
    obtain ⟨s₁, hs₁, hmin⟩ := hlsc.exists_isMinOn hS₁_ne hS₁_cpt
    exact ⟨s₁, hs₁, isMinOn_iff.mp hmin⟩
  have hBR2_ne : ∀ s₁ ∈ S₁, (bestResponseSet2 S₂ J₂ s₁).Nonempty := fun s₁ hs₁ ↦ by
    have hlsc : LowerSemicontinuousOn (fun s₂ ↦ J₂ s₁ s₂) S₂ :=
      (lowerSemicontinuousOn_iff_seqLowerSemicontinuousOn (S := S₂)).mpr
        (hJ₂_lsc.comp_continuousOn (continuous_const.prodMk continuous_id).continuousOn
          fun _ hs₂ ↦ ⟨hs₁, hs₂⟩)
    obtain ⟨s₂, hs₂, hmin⟩ := hlsc.exists_isMinOn hS₂_ne hS₂_cpt
    exact ⟨s₂, hs₂, isMinOn_iff.mp hmin⟩
  have hΦ_ne : ∀ p ∈ K, (Φ p).Nonempty := fun p hp ↦ (hBR1_ne p.2 hp.2).prod (hBR2_ne p.1 hp.1)
  have hΦ_conv : ∀ p ∈ K, Convex ℝ (Φ p) := fun p hp ↦
    (convex_bestResponseSet1 (hJ₁_conv p.2 hp.2)).prod
      (convex_bestResponseSet2 (hJ₂_conv p.1 hp.1))
  have hΦ_sub : ∀ p ∈ K, Φ p ⊆ K := fun _ _ _ hq ↦ ⟨hq.1.1, hq.2.1⟩
  have hΦ_closed : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff_seq_subspace]
    intro xseq yseq p q hp hq hxseq hyseq hmem htx hty
    refine ⟨⟨hq.1, fun t₁ ht₁ ↦ ?_⟩, ⟨hq.2, fun t₂ ht₂ ↦ ?_⟩⟩
    · let u₁ : ℕ → E₁ × E₂ := fun n ↦ ((yseq n).1, (xseq n).2)
      have hu₁_mem : ∀ n, u₁ n ∈ K := fun n ↦ ⟨(hyseq n).1, (hxseq n).2⟩
      have hqp_mem : (q.1, p.2) ∈ K := ⟨hq.1, hp.2⟩
      have hbt₁ : Tendsto (fun n ↦ J₁ t₁ (xseq n).2) atTop (𝓝 (J₁ t₁ p.2)) :=
        (hJ₁_cont t₁ ht₁ p.2 hp.2).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.tendsto _ |>.comp htx,
            Eventually.of_forall fun n ↦ (hxseq n).2⟩)
      exact hJ₁_lsc.le_of_tendsto hu₁_mem hqp_mem
        ((continuous_fst.tendsto _ |>.comp hty).prodMk_nhds
          (continuous_snd.tendsto _ |>.comp htx))
        hbt₁ fun n ↦ (hmem n).1.2 t₁ ht₁
    · let u₂ : ℕ → E₁ × E₂ := fun n ↦ ((xseq n).1, (yseq n).2)
      have hu₂_mem : ∀ n, u₂ n ∈ K := fun n ↦ ⟨(hxseq n).1, (hyseq n).2⟩
      have hpq_mem : (p.1, q.2) ∈ K := ⟨hp.1, hq.2⟩
      have hbt₂ : Tendsto (fun n ↦ J₂ (xseq n).1 t₂) atTop (𝓝 (J₂ p.1 t₂)) :=
        (hJ₂_cont t₂ ht₂ p.1 hp.1).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.tendsto _ |>.comp htx,
            Eventually.of_forall fun n ↦ (hxseq n).1⟩)
      exact hJ₂_lsc.le_of_tendsto hu₂_mem hpq_mem
        ((continuous_fst.tendsto _ |>.comp htx).prodMk_nhds
          (continuous_snd.tendsto _ |>.comp hty))
        hbt₂ fun n ↦ (hmem n).2.2 t₂ ht₂
  obtain ⟨pStar, hpStar⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace
    (hS₁_ne.prod hS₂_ne) (hS₁_cpt.prod hS₂_cpt) (hS₁_conv.prod hS₂_conv)
    hΦ_closed hΦ_ne hΦ_conv hΦ_sub
  rcases isKakutaniFixedPtOn_iff.mp hpStar with ⟨hpK, hpΦ⟩
  exact ⟨pStar.1, pStar.2, hpK.1, hpK.2, hpΦ.1.2, hpΦ.2.2⟩

/-- HYCO parameter-ordering version of two-player convex game Nash equilibrium existence on
$S_{\mathrm{syn}} \times S_{\mathrm{phy}}$, producing a pair $(\theta^\star, \lambda^\star)$
satisfying `IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar`. -/
theorem exists_isHYCONashEquilibriumOn_of_convex_seqLowerSemicontinuousOn
    {Θ Λ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ] [TopologicalSpace Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] [LocallyConvexSpace ℝ Θ] [T2Space Θ]
    [AddCommGroup Λ] [Module ℝ Λ] [TopologicalSpace Λ] [IsTopologicalAddGroup Λ]
    [ContinuousSMul ℝ Λ] [LocallyConvexSpace ℝ Λ] [T2Space Λ]
    {Ssyn : Set Θ} {Sphy : Set Λ} {L₁ L₂ : Θ → Λ → ℝ}
    (hSsyn_ne : Ssyn.Nonempty) (hSsyn_conv : Convex ℝ Ssyn) (hSsyn_cpt : IsCompact Ssyn)
    (hSsyn_metr : TopologicalSpace.MetrizableSpace Ssyn)
    (hSphy_ne : Sphy.Nonempty) (hSphy_conv : Convex ℝ Sphy) (hSphy_cpt : IsCompact Sphy)
    (hSphy_metr : TopologicalSpace.MetrizableSpace Sphy)
    (hL₁_conv : ∀ θ ∈ Ssyn, ConvexOn ℝ Sphy (fun lam ↦ L₁ θ lam))
    (hL₂_conv : ∀ lam ∈ Sphy, ConvexOn ℝ Ssyn (fun θ ↦ L₂ θ lam))
    (hL₁_lsc : SeqLowerSemicontinuousOn (Function.uncurry L₁) (Ssyn ×ˢ Sphy))
    (hL₂_lsc : SeqLowerSemicontinuousOn (Function.uncurry L₂) (Ssyn ×ˢ Sphy))
    (hL₁_cont : ∀ lam ∈ Sphy, ContinuousOn (fun θ ↦ L₁ θ lam) Ssyn)
    (hL₂_cont : ∀ θ ∈ Ssyn, ContinuousOn (fun lam ↦ L₂ θ lam) Sphy) :
    ∃ θStar lamStar, IsHYCONashEquilibriumOn Ssyn Sphy L₁ L₂ θStar lamStar := by
  have hswap_maps : Set.MapsTo (@Prod.swap Λ Θ) (Sphy ×ˢ Ssyn) (Ssyn ×ˢ Sphy) :=
    fun _ hp ↦ ⟨hp.2, hp.1⟩
  obtain ⟨lamStar, θStar, hne⟩ :=
    exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn
      hSphy_ne hSphy_conv hSphy_cpt hSphy_metr hSsyn_ne hSsyn_conv hSsyn_cpt hSsyn_metr
      hL₁_conv hL₂_conv
      (hL₁_lsc.comp_continuousOn continuous_swap.continuousOn hswap_maps)
      (hL₂_lsc.comp_continuousOn continuous_swap.continuousOn hswap_maps)
      hL₁_cont hL₂_cont
  exact ⟨θStar, lamStar, isHYCONashEquilibriumOn_iff_isMinNashEquilibriumOn_swap.mpr hne⟩

/-- Subtype-domain formulation of convex two-player Nash equilibrium existence matching payoffs
$J_1, J_2 : S_1 \times S_2 \to \mathbb{R}$ defined directly on the subtype product $S_1 \times S_2$:
deduced by extending $J_1, J_2$ by $0$ outside $S_1 \times S_2$ on $E_1 \times E_2$. -/
theorem exists_nashEquilibrium_subtype_of_convex_seqLowerSemicontinuous
    {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [T2Space E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    {S₁ : Set E₁} {S₂ : Set E₂} (J₁ J₂ : S₁ × S₂ → ℝ)
    (hS₁_ne : S₁.Nonempty) (hS₁_conv : Convex ℝ S₁) (hS₁_cpt : IsCompact S₁)
    (hS₁_metr : TopologicalSpace.MetrizableSpace S₁)
    (hS₂_ne : S₂.Nonempty) (hS₂_conv : Convex ℝ S₂) (hS₂_cpt : IsCompact S₂)
    (hS₂_metr : TopologicalSpace.MetrizableSpace S₂)
    (hJ₁_conv : ∀ (s₂ : S₂) (x y : S₁) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ (hab : a • (x : E₁) + b • (y : E₁) ∈ S₁),
        J₁ (⟨a • (x : E₁) + b • (y : E₁), hab⟩, s₂) ≤ a * J₁ (x, s₂) + b * J₁ (y, s₂))
    (hJ₂_conv : ∀ (s₁ : S₁) (x y : S₂) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ (hab : a • (x : E₂) + b • (y : E₂) ∈ S₂),
        J₂ (s₁, ⟨a • (x : E₂) + b • (y : E₂), hab⟩) ≤ a * J₂ (s₁, x) + b * J₂ (s₁, y))
    (hJ₁_lsc : ∀ (u : ℕ → S₁ × S₂) (p : S₁ × S₂), Tendsto u atTop (𝓝 p) →
      ∀ y < J₁ p, ∀ᶠ n in atTop, y < J₁ (u n))
    (hJ₂_lsc : ∀ (u : ℕ → S₁ × S₂) (p : S₁ × S₂), Tendsto u atTop (𝓝 p) →
      ∀ y < J₂ p, ∀ᶠ n in atTop, y < J₂ (u n))
    (hJ₁_cont : ∀ s₁ : S₁, Continuous (fun s₂ : S₂ ↦ J₁ (s₁, s₂)))
    (hJ₂_cont : ∀ s₂ : S₂, Continuous (fun s₁ : S₁ ↦ J₂ (s₁, s₂))) :
    ∃ (s₁Star : S₁) (s₂Star : S₂),
      (∀ s₁ : S₁, J₁ (s₁Star, s₂Star) ≤ J₁ (s₁, s₂Star)) ∧
        (∀ s₂ : S₂, J₂ (s₁Star, s₂Star) ≤ J₂ (s₁Star, s₂)) := by
  classical
  let extendByZero (J : S₁ × S₂ → ℝ) : E₁ → E₂ → ℝ :=
    fun x₁ x₂ ↦ if h : x₁ ∈ S₁ ∧ x₂ ∈ S₂ then J (⟨x₁, h.1⟩, ⟨x₂, h.2⟩) else 0
  have hext (J : S₁ × S₂ → ℝ) (x₁ : S₁) (x₂ : S₂) : extendByZero J x₁ x₂ = J (x₁, x₂) := by
    dsimp [extendByZero]
    split_ifs with h
    · rfl
    · exact (h ⟨x₁.2, x₂.2⟩).elim
  have hExtLsc (J : S₁ × S₂ → ℝ)
      (hJ : ∀ (u : ℕ → S₁ × S₂) (p : S₁ × S₂), Tendsto u atTop (𝓝 p) →
        ∀ y < J p, ∀ᶠ n in atTop, y < J (u n)) :
      SeqLowerSemicontinuousOn (Function.uncurry (extendByZero J)) (S₁ ×ˢ S₂) := by
    intro u p hu hp hut y hy
    let uSub : ℕ → S₁ × S₂ := fun n ↦ (⟨(u n).1, (hu n).1⟩, ⟨(u n).2, (hu n).2⟩)
    let pSub : S₁ × S₂ := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    have hlim : Tendsto uSub atTop (𝓝 pSub) :=
      (tendsto_subtype_rng.mpr (continuous_fst.tendsto _ |>.comp hut)).prodMk_nhds
        (tendsto_subtype_rng.mpr (continuous_snd.tendsto _ |>.comp hut))
    have hy_eq : Function.uncurry (extendByZero J) p = J pSub := hext J ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩
    have hy' : y < J pSub := hy_eq ▸ hy
    refine (hJ uSub pSub hlim y hy').mono fun n hn ↦ ?_
    have hn_eq : Function.uncurry (extendByZero J) (u n) = J (uSub n) :=
      hext J ⟨(u n).1, (hu n).1⟩ ⟨(u n).2, (hu n).2⟩
    exact hn_eq.symm ▸ hn
  have hext₁_conv : ∀ s₂ ∈ S₂, ConvexOn ℝ S₁ (fun s₁ ↦ extendByZero J₁ s₁ s₂) := fun s₂ hs₂ ↦
    ⟨hS₁_conv, fun x hx y hy a b ha hb hab ↦ by
      have hmem := hS₁_conv hx hy ha hb hab
      simpa only [smul_eq_mul, hext J₁ ⟨a • x + b • y, hmem⟩ ⟨s₂, hs₂⟩,
        hext J₁ ⟨x, hx⟩ ⟨s₂, hs₂⟩, hext J₁ ⟨y, hy⟩ ⟨s₂, hs₂⟩] using
        hJ₁_conv ⟨s₂, hs₂⟩ ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab hmem⟩
  have hext₂_conv : ∀ s₁ ∈ S₁, ConvexOn ℝ S₂ (fun s₂ ↦ extendByZero J₂ s₁ s₂) := fun s₁ hs₁ ↦
    ⟨hS₂_conv, fun x hx y hy a b ha hb hab ↦ by
      have hmem := hS₂_conv hx hy ha hb hab
      simpa only [smul_eq_mul, hext J₂ ⟨s₁, hs₁⟩ ⟨a • x + b • y, hmem⟩,
        hext J₂ ⟨s₁, hs₁⟩ ⟨x, hx⟩, hext J₂ ⟨s₁, hs₁⟩ ⟨y, hy⟩] using
        hJ₂_conv ⟨s₁, hs₁⟩ ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab hmem⟩
  have hext₁_cont : ∀ s₁ ∈ S₁, ContinuousOn (fun s₂ ↦ extendByZero J₁ s₁ s₂) S₂ := fun s₁ hs₁ ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₂.domRestrict (fun s₂ ↦ extendByZero J₁ s₁ s₂) =
        fun s₂ : S₂ ↦ J₁ (⟨s₁, hs₁⟩, s₂) := funext fun s₂ ↦ hext J₁ ⟨s₁, hs₁⟩ s₂
    exact hfun ▸ hJ₁_cont ⟨s₁, hs₁⟩
  have hext₂_cont : ∀ s₂ ∈ S₂, ContinuousOn (fun s₁ ↦ extendByZero J₂ s₁ s₂) S₁ := fun s₂ hs₂ ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₁.domRestrict (fun s₁ ↦ extendByZero J₂ s₁ s₂) =
        fun s₁ : S₁ ↦ J₂ (s₁, ⟨s₂, hs₂⟩) := funext fun s₁ ↦ hext J₂ s₁ ⟨s₂, hs₂⟩
    exact hfun ▸ hJ₂_cont ⟨s₂, hs₂⟩
  obtain ⟨s₁Star, s₂Star, hs₁, hs₂, hmin₁, hmin₂⟩ :=
    exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn
      hS₁_ne hS₁_conv hS₁_cpt hS₁_metr hS₂_ne hS₂_conv hS₂_cpt hS₂_metr
      hext₁_conv hext₂_conv (hExtLsc J₁ hJ₁_lsc) (hExtLsc J₂ hJ₂_lsc) hext₁_cont hext₂_cont
  refine ⟨⟨s₁Star, hs₁⟩, ⟨s₂Star, hs₂⟩, fun s₁ ↦ ?_, fun s₂ ↦ ?_⟩
  · simpa only [hext J₁ ⟨s₁Star, hs₁⟩ ⟨s₂Star, hs₂⟩, hext J₁ s₁ ⟨s₂Star, hs₂⟩] using
      hmin₁ s₁.1 s₁.2
  · simpa only [hext J₂ ⟨s₁Star, hs₁⟩ ⟨s₂Star, hs₂⟩, hext J₂ ⟨s₁Star, hs₁⟩ s₂] using
      hmin₂ s₂.1 s₂.2

/-! ### 6. Concrete Coupled Quadratic HYCO Potential Game Witness on `[-1, 1] × [-1, 1]` -/

/-- Concrete coupled 1D quadratic HYCO benchmark on $[-1, 1] \times [-1, 1]$ with synthetic data
loss $(t - 1/2)^2$, physical data loss $(l + 1/2)^2$, and quadratic interaction loss $(t - l)^2$:
all hypotheses of `exists_isHYCONashEquilibriumOn_of_convex_seqLowerSemicontinuousOn` are jointly
satisfied, and the game admits a unique pure Nash equilibrium at $(\theta^\star, \lambda^\star) =
(1/6, -1/6)$. -/
theorem exists_quadratic_hyco_nashEquilibriumOn_Icc :
    ∃ θStar lamStar,
      IsHYCONashEquilibriumOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
        (hycoPlayer1Loss 1 (fun l : ℝ ↦ (l + 1 / 2) ^ 2) (fun t l : ℝ ↦ (t - l) ^ 2))
        (hycoPlayer2Loss 1 (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (fun t l : ℝ ↦ (t - l) ^ 2))
        θStar lamStar ∧
      θStar = 1 / 6 ∧ lamStar = -1 / 6 := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hconv_set : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
  have hcpt : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hmetr : TopologicalSpace.MetrizableSpace (Set.Icc (-1 : ℝ) 1) := inferInstance
  let Lsyn : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ 2
  let Lphy : ℝ → ℝ := fun l ↦ (l + 1 / 2) ^ 2
  let Lint : ℝ → ℝ → ℝ := fun t l ↦ (t - l) ^ 2
  have hL₁_conv : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun lam ↦ hycoPlayer1Loss 1 Lphy Lint θ lam) :=
    fun θ _ ↦ ⟨hconv_set, fun x _ y _ a b ha _ hab ↦ by
      simp only [hycoPlayer1Loss_apply, Lphy, Lint, smul_eq_mul, one_mul]
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      linarith [mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 - a)) (sq_nonneg (x - y))]⟩
  have hL₂_conv : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun θ ↦ hycoPlayer2Loss 1 Lsyn Lint θ lam) :=
    fun lam _ ↦ ⟨hconv_set, fun x _ y _ a b ha _ hab ↦ by
      simp only [hycoPlayer2Loss_apply, Lsyn, Lint, smul_eq_mul, one_mul]
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      linarith [mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 - a)) (sq_nonneg (x - y))]⟩
  have hL₁_cont_prod : Continuous (Function.uncurry (hycoPlayer1Loss 1 Lphy Lint)) := by
    change Continuous (fun p : ℝ × ℝ ↦ 1 * (p.2 + 1 / 2) ^ 2 + (p.1 - p.2) ^ 2); fun_prop
  have hL₂_cont_prod : Continuous (Function.uncurry (hycoPlayer2Loss 1 Lsyn Lint)) := by
    change Continuous (fun p : ℝ × ℝ ↦ 1 * (p.1 - 1 / 2) ^ 2 + (p.1 - p.2) ^ 2); fun_prop
  obtain ⟨θStar, lamStar, hNash⟩ :=
    exists_isHYCONashEquilibriumOn_of_convex_seqLowerSemicontinuousOn
      hne hconv_set hcpt hmetr hne hconv_set hcpt hmetr hL₁_conv hL₂_conv
      (ContinuousOn.seqLowerSemicontinuousOn hL₁_cont_prod.continuousOn)
      (ContinuousOn.seqLowerSemicontinuousOn hL₂_cont_prod.continuousOn)
      (fun lam _ ↦ (by dsimp [hycoPlayer1Loss, Lphy, Lint]; fun_prop :
        Continuous (fun θ : ℝ ↦ hycoPlayer1Loss 1 Lphy Lint θ lam)).continuousOn)
      (fun θ _ ↦ (by dsimp [hycoPlayer2Loss, Lsyn, Lint]; fun_prop :
        Continuous (fun lam : ℝ ↦ hycoPlayer2Loss 1 Lsyn Lint θ lam)).continuousOn)
  rcases hNash with ⟨hθ_mem, hlam_mem, hmin₁, hmin₂⟩
  have hlam_foc : lamStar = (θStar - 1 / 2) / 2 := by
    have hcand : (θStar - 1 / 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
    have hle := hmin₁ ((θStar - 1 / 2) / 2) hcand
    simp only [hycoPlayer1Loss_apply, Lphy, Lint, one_mul] at hle
    have hsq : (lamStar - (θStar - 1 / 2) / 2) ^ 2 ≤ 0 := by linarith
    have heq0 : lamStar - (θStar - 1 / 2) / 2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  have hθ_foc : θStar = (lamStar + 1 / 2) / 2 := by
    have hcand : (lamStar + 1 / 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hlam_mem.1], by linarith [hlam_mem.2]⟩
    have hle := hmin₂ ((lamStar + 1 / 2) / 2) hcand
    simp only [hycoPlayer2Loss_apply, Lsyn, Lint, one_mul] at hle
    have hsq : (θStar - (lamStar + 1 / 2) / 2) ^ 2 ≤ 0 := by linarith
    have heq0 : θStar - (lamStar + 1 / 2) / 2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  exact ⟨θStar, lamStar, ⟨hθ_mem, hlam_mem, hmin₁, hmin₂⟩, by linarith, by linarith⟩

end ConvexGameNashExistence

end Papers.arxiv_2509_14123
