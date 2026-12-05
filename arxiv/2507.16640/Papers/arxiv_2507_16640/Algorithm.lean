module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16640.Defs

/-!
# Bilevel Variational Inequalities, the `IneIREG` Algorithm, and Preliminary Identities

This module formalizes the bilevel variational inequality problem formulation, the standing problem
assumptions, the inertial iteratively regularized extragradient algorithm (`IneIREG`), and the two
foundational identities governing its extragradient and inertial updates:

1. **Lower-level solution set and standing problem assumptions** (`lowerLevelSolSet`,
   `IsBilevelVISol`, `IsBilevelVIP`): solution set $Q$ of $\mathrm{VIP}(F, X)$, bilevel solution
   predicate $\mathrm{VIP}(H, Q)$, convexity, closedness, and boundedness of $Q$, and standing
   monotone/Lipschitz/domain hypotheses on $(X, \Omega, F, H)$.
2. **The `IneIREG` iteration** (`ineIregPair`, `ineIregX`, `ineIregXPrev`, `ineIregW`,
   `ineIregWProj`, `ineIregY`, `ineIregLipConst`, `ineIregPhi`, `ineIregPhiPrev`, `ineIregDelta`):
   coupled iterates $(x_k, x_{k-1})$, inertial extrapolation $w_k = x_k + \alpha_k (x_k - x_{k-1})$,
   domain projection $w'_k = P_\Omega(w_k)$, regularized extragradient steps $y_k, x_{k+1}$,
   regularized Lipschitz constants $L_k = L_F + \eta_k L_H$, Lyapunov squared distances
   $\varphi_k, \varphi_{k-1}$ and inertial residuals $\delta_k$, feasible membership, diameter
   estimates, and history congruence.
3. **One-step extragradient descent and three-point inertial identity**
   (`ineIreg_norm_sub_sq_sub_ge`, `norm_ineIregW_sub_sq`): the regularized Korpelevich descent
   estimate and the exact inertial identity
   $\|w_k - x\|^2 = \varphi_k + \alpha_k (\varphi_k - \varphi_{k-1}) + \delta_k$.

## Main declarations

- `lowerLevelSolSet`, `lowerLevelSolSet_def`, `mem_lowerLevelSolSet_iff`,
  `lowerLevelSolSet_subset`, `convex_lowerLevelSolSet`, `isClosed_lowerLevelSolSet`,
  `isBounded_lowerLevelSolSet`, `IsBilevelVISol`, `isBilevelVISol_def`, `isBilevelVISol_iff`,
  `IsBilevelVIP`, `isBilevelVIP_def`, `isBilevelVIP_iff`: bilevel VIP formulation and standing
  problem hypotheses.
- `ineIregPair`, `ineIregPair_zero`, `ineIregPair_succ`, `ineIregX`, `ineIregX_def`,
  `ineIregXPrev`, `ineIregXPrev_def`, `ineIregW`, `ineIregW_def`, `ineIregWProj`,
  `ineIregWProj_def`, `ineIregY`, `ineIregY_def`, `ineIregLipConst`, `ineIregLipConst_def`,
  `ineIregPhi`, `ineIregPhi_def`, `ineIregPhiPrev`, `ineIregPhiPrev_def`, `ineIregDelta`,
  `ineIregDelta_def`: `IneIREG` recurrence and Lyapunov quantities.
- `ineIregX_mem`, `ineIregXPrev_mem`, `ineIregY_mem`, `ineIregWProj_mem`,
  `ineIregPhi_le_diam_sq`, `ineIregPhiPrev_le_diam_sq`, `norm_ineIregX_sub_ineIregXPrev_le_diam`,
  `norm_ineIregX_sub_ineIregXPrev_sq_le_diam_sq`, `ineIregPair_congr`, `ineIregX_congr`,
  `ineIregXPrev_congr`, `ineIregW_congr`, `ineIregY_congr`, `ineIregDelta_congr`: invariant bounds
  and prefix congruence.
- `ineIreg_norm_sub_sq_sub_ge`, `IsBilevelVIP.ineIreg_norm_sub_sq_sub_ge`, `norm_ineIregW_sub_sq`:
  extragradient descent inequality and three-point inertial norm identity.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{eq:prob}`, `\label{eq:def.Q}`, `\label{eq:probmain}`, `\label{assu:erdos}`
  (`\label{assu:erdos.seg}`, `\label{assu:erdos.ter}`, `\label{assu:erdos.qua}`):
  `lowerLevelSolSet`, `IsBilevelVISol`, `IsBilevelVIP`.
- `\label{sec:main}`, `\label{alg:main}` (`\label{eq:def.wk}`, `\label{eq:yx}`): `ineIregPair`,
  `ineIregX`, `ineIregXPrev`, `ineIregW`, `ineIregWProj`, `ineIregY`, `ineIregX_mem`,
  `ineIregXPrev_mem`, `ineIregY_mem`, `ineIregWProj_mem`, `ineIregPair_congr`.
- `\label{subsec:pre}`, `\label{pro:inv}`, `\label{eq:def.Lk}`, `\label{sec:app02}`:
  `ineIregLipConst`, `ineIreg_norm_sub_sq_sub_ge`, `IsBilevelVIP.ineIreg_norm_sub_sq_sub_ge`.
- `\label{lem:fd}` (`\label{eq:def.pd}`, `\label{eq:inervarphi}`): `ineIregPhi`, `ineIregPhiPrev`,
  `ineIregDelta`, `ineIregPhiPrev_zero_eq_ineIregPhi_zero`, `norm_ineIregW_sub_sq`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Lower-level solution set, bilevel VIP, and standing problem assumptions -/

section ProblemSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Solution set $Q = \{x \in X \mid \forall y \in X,\; \langle F(x), y - x \rangle \ge 0\}$ of the
lower-level variational inequality $\mathrm{VIP}(F, X)$. -/
def lowerLevelSolSet (X : Set E) (F : E → E) : Set E :=
  {x | GameTheory.IsVariationalInequalitySol X F x}

/-- Explicit set-builder formula for `lowerLevelSolSet`. -/
theorem lowerLevelSolSet_def (X : Set E) (F : E → E) :
    lowerLevelSolSet X F = {x | GameTheory.IsVariationalInequalitySol X F x} := by rfl

@[simp, grind =]
theorem mem_lowerLevelSolSet_iff {X : Set E} {F : E → E} {x : E} :
    x ∈ lowerLevelSolSet X F ↔ GameTheory.IsVariationalInequalitySol X F x := Iff.rfl

/-- Every lower-level VI solution belongs to the feasible set $X$. -/
theorem lowerLevelSolSet_subset (X : Set E) (F : E → E) : lowerLevelSolSet X F ⊆ X :=
  fun _ hx ↦ hx.mem

/-- If $X$ is bounded, then the lower-level VI solution set `lowerLevelSolSet X F` is bounded. -/
theorem isBounded_lowerLevelSolSet {X : Set E} (hX : Bornology.IsBounded X) (F : E → E) :
    Bornology.IsBounded (lowerLevelSolSet X F) :=
  hX.subset (lowerLevelSolSet_subset X F)

/-- If $X$ is convex and $F$ is monotone and continuous on $X$, then `lowerLevelSolSet X F` is
convex. -/
theorem convex_lowerLevelSolSet {X : Set E} {F : E → E} (hconv : Convex ℝ X)
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X) :
    Convex ℝ (lowerLevelSolSet X F) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_lowerLevelSolSet_iff, GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hcont]
    at hx₁ hx₂ ⊢
  refine ⟨hconv hx₁.1 hx₂.1 ha hb hab, fun y hy ↦ ?_⟩
  have hsub : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    calc y - (a • x₁ + b • x₂)
        = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (y - x₁) + b • (y - x₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx₁.2 y hy)) (mul_nonneg hb (hx₂.2 y hy))

/-- If $X$ is closed and convex and $F$ is monotone and continuous on $X$, then
`lowerLevelSolSet X F` is closed. -/
theorem isClosed_lowerLevelSolSet {X : Set E} {F : E → E} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X) :
    IsClosed (lowerLevelSolSet X F) := by
  have heq : lowerLevelSolSet X F = X ∩ ⋂ y ∈ X, {x : E | 0 ≤ ⟪F y, y - x⟫_ℝ} := by
    ext x
    simp only [mem_lowerLevelSolSet_iff,
      GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hcont, mem_inter_iff,
      mem_iInter, mem_ofPred_eq]
  rw [heq]
  refine hclosed.inter (isClosed_biInter fun y _ ↦ ?_)
  exact isClosed_le continuous_const (continuous_const.inner (continuous_const.sub continuous_id))

/-- Predicate asserting that $x$ solves the bilevel variational inequality problem
$\mathrm{VIP}(H, Q)$ where $Q = \mathrm{lowerLevelSolSet}(X, F)$. -/
def IsBilevelVISol (X : Set E) (F H : E → E) (x : E) : Prop :=
  GameTheory.IsVariationalInequalitySol (lowerLevelSolSet X F) H x

/-- Explicit formula for `IsBilevelVISol`. -/
theorem isBilevelVISol_def (X : Set E) (F H : E → E) (x : E) :
    IsBilevelVISol X F H x = GameTheory.IsVariationalInequalitySol (lowerLevelSolSet X F) H x := by
  rfl

@[simp, grind =]
theorem isBilevelVISol_iff {X : Set E} {F H : E → E} {x : E} :
    IsBilevelVISol X F H x ↔ GameTheory.IsVariationalInequalitySol (lowerLevelSolSet X F) H x :=
  Iff.rfl

/-- Standing bilevel variational inequality problem hypotheses: $F$ and $H$ are monotone and
Lipschitz continuous on $\mathrm{domF}$ and $\mathrm{domH}$ with positive Lipschitz constants
$L_F > 0$ and $L_H > 0$, $X$ and $\Omega$ are nonempty closed convex sets satisfying
$X \subseteq \Omega \subseteq \mathrm{domF} \cap \mathrm{domH}$, and the lower-level solution set
$Q = \mathrm{lowerLevelSolSet}(X, F)$ is nonempty. -/
def IsBilevelVIP (X Ω domF domH : Set E) (F H : E → E) (L_F L_H : ℝ) : Prop :=
  0 < L_F ∧ 0 < L_H ∧
  GameTheory.IsMonotoneOperatorOn domF F ∧ GameTheory.IsMonotoneOperatorOn domH H ∧
  (∀ u ∈ domF, ∀ v ∈ domF, ‖F u - F v‖ ≤ L_F * ‖u - v‖) ∧
  (∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) ∧
  X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
  Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧
  X ⊆ Ω ∧ Ω ⊆ domF ∩ domH ∧
  (lowerLevelSolSet X F).Nonempty

/-- Definitional equality for `IsBilevelVIP`. -/
theorem isBilevelVIP_def (X Ω domF domH : Set E) (F H : E → E) (L_F L_H : ℝ) :
    IsBilevelVIP X Ω domF domH F H L_F L_H =
      (0 < L_F ∧ 0 < L_H ∧
      GameTheory.IsMonotoneOperatorOn domF F ∧ GameTheory.IsMonotoneOperatorOn domH H ∧
      (∀ u ∈ domF, ∀ v ∈ domF, ‖F u - F v‖ ≤ L_F * ‖u - v‖) ∧
      (∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) ∧
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧
      X ⊆ Ω ∧ Ω ⊆ domF ∩ domH ∧
      (lowerLevelSolSet X F).Nonempty) := by rfl

@[simp, grind =]
theorem isBilevelVIP_iff {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ} :
    IsBilevelVIP X Ω domF domH F H L_F L_H ↔
      0 < L_F ∧ 0 < L_H ∧
      GameTheory.IsMonotoneOperatorOn domF F ∧ GameTheory.IsMonotoneOperatorOn domH H ∧
      (∀ u ∈ domF, ∀ v ∈ domF, ‖F u - F v‖ ≤ L_F * ‖u - v‖) ∧
      (∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) ∧
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧
      X ⊆ Ω ∧ Ω ⊆ domF ∩ domH ∧
      (lowerLevelSolSet X F).Nonempty := Iff.rfl

/-- Positivity `0 < L_F` of the lower-level Lipschitz constant. -/
theorem IsBilevelVIP.LF_pos {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : 0 < L_F := hp.1

/-- Positivity `0 < L_H` of the upper-level Lipschitz constant. -/
theorem IsBilevelVIP.LH_pos {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : 0 < L_H := hp.2.1

/-- Monotonicity of $F$ on $\mathrm{domF}$. -/
theorem IsBilevelVIP.monoF {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : GameTheory.IsMonotoneOperatorOn domF F :=
  hp.2.2.1

/-- Monotonicity of $H$ on $\mathrm{domH}$. -/
theorem IsBilevelVIP.monoH {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : GameTheory.IsMonotoneOperatorOn domH H :=
  hp.2.2.2.1

/-- Pointwise $L_F$-Lipschitz bound for $F$ on $\mathrm{domF}$. -/
theorem IsBilevelVIP.lipF {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) :
    ∀ u ∈ domF, ∀ v ∈ domF, ‖F u - F v‖ ≤ L_F * ‖u - v‖ := hp.2.2.2.2.1

/-- Pointwise $L_H$-Lipschitz bound for $H$ on $\mathrm{domH}$. -/
theorem IsBilevelVIP.lipH {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) :
    ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖ := hp.2.2.2.2.2.1

/-- Nonemptiness of the feasible set $X$. -/
theorem IsBilevelVIP.X_nonempty {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : X.Nonempty := hp.2.2.2.2.2.2.1

/-- Closedness of the feasible set $X$. -/
theorem IsBilevelVIP.X_isClosed {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : IsClosed X := hp.2.2.2.2.2.2.2.1

/-- Convexity of the feasible set $X$. -/
theorem IsBilevelVIP.X_convex {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : Convex ℝ X := hp.2.2.2.2.2.2.2.2.1

/-- Nonemptiness of the projection domain $\Omega$. -/
theorem IsBilevelVIP.Ω_nonempty {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : Ω.Nonempty := hp.2.2.2.2.2.2.2.2.2.1

/-- Closedness of the projection domain $\Omega$. -/
theorem IsBilevelVIP.Ω_isClosed {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : IsClosed Ω := hp.2.2.2.2.2.2.2.2.2.2.1

/-- Convexity of the projection domain $\Omega$. -/
theorem IsBilevelVIP.Ω_convex {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : Convex ℝ Ω := hp.2.2.2.2.2.2.2.2.2.2.2.1

/-- Inclusion $X \subseteq \Omega$. -/
theorem IsBilevelVIP.X_subset_Ω {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : X ⊆ Ω := hp.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Inclusion $\Omega \subseteq \mathrm{domF} \cap \mathrm{domH}$. -/
theorem IsBilevelVIP.Ω_subset_inter {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : Ω ⊆ domF ∩ domH :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Nonemptiness of the lower-level solution set $Q = \mathrm{lowerLevelSolSet}(X, F)$. -/
theorem IsBilevelVIP.solSet_nonempty {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : (lowerLevelSolSet X F).Nonempty :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Inclusion $\Omega \subseteq \mathrm{domF}$. -/
theorem IsBilevelVIP.Ω_subset_domF {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : Ω ⊆ domF :=
  hp.Ω_subset_inter.trans inter_subset_left

/-- Inclusion $\Omega \subseteq \mathrm{domH}$. -/
theorem IsBilevelVIP.Ω_subset_domH {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : Ω ⊆ domH :=
  hp.Ω_subset_inter.trans inter_subset_right

/-- Inclusion $X \subseteq \mathrm{domF}$. -/
theorem IsBilevelVIP.X_subset_domF {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : X ⊆ domF :=
  hp.X_subset_Ω.trans hp.Ω_subset_domF

/-- Inclusion $X \subseteq \mathrm{domH}$. -/
theorem IsBilevelVIP.X_subset_domH {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : X ⊆ domH :=
  hp.X_subset_Ω.trans hp.Ω_subset_domH

/-- Inclusion `lowerLevelSolSet X F ⊆ domH`. -/
theorem IsBilevelVIP.solSet_subset_domH {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) : lowerLevelSolSet X F ⊆ domH :=
  (lowerLevelSolSet_subset X F).trans hp.X_subset_domH

end ProblemSetup

/-! ### The `IneIREG` algorithm and preliminary descent and inertial identities -/

section IneIregDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coupled iterate-pair recurrence $(x_k, x_{k-1})$ of the inertial iteratively regularized
extragradient method (`IneIREG`) initialized at $(x_0, x_0)$. -/
noncomputable def ineIregPair (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) :
    ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let xk := (ineIregPair X Ω F H α lam η x₀ k).1
    let xprev := (ineIregPair X Ω F H α lam η x₀ k).2
    let wk := xk + α k • (xk - xprev)
    let wk' := Metric.nearestPointProj Ω wk
    let yk := Metric.nearestPointProj X (wk - lam k • (F wk' + η k • H wk'))
    let xnext := Metric.nearestPointProj X (wk - lam k • (F yk + η k • H yk))
    (xnext, xk)

@[simp, grind =]
theorem ineIregPair_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) :
    ineIregPair X Ω F H α lam η x₀ 0 = (x₀, x₀) := by rfl

/-- Successor step of `ineIregPair` at iteration `k + 1`. -/
theorem ineIregPair_succ (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregPair X Ω F H α lam η x₀ (k + 1) =
      let xk := (ineIregPair X Ω F H α lam η x₀ k).1
      let xprev := (ineIregPair X Ω F H α lam η x₀ k).2
      let wk := xk + α k • (xk - xprev)
      let wk' := Metric.nearestPointProj Ω wk
      let yk := Metric.nearestPointProj X (wk - lam k • (F wk' + η k • H wk'))
      let xnext := Metric.nearestPointProj X (wk - lam k • (F yk + η k • H yk))
      (xnext, xk) := by rfl

/-- Current iterate sequence $x_k$ generated by `IneIREG`. -/
noncomputable def ineIregX (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (ineIregPair X Ω F H α lam η x₀ k).1

/-- Explicit projection formula for `ineIregX`. -/
theorem ineIregX_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregX X Ω F H α lam η x₀ k = (ineIregPair X Ω F H α lam η x₀ k).1 := by rfl

/-- Previous iterate sequence $x_{k-1}$ (with $x_{-1} = x_0$ at $k = 0$) generated by `IneIREG`. -/
noncomputable def ineIregXPrev (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    E := (ineIregPair X Ω F H α lam η x₀ k).2

/-- Explicit projection formula for `ineIregXPrev`. -/
theorem ineIregXPrev_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregXPrev X Ω F H α lam η x₀ k = (ineIregPair X Ω F H α lam η x₀ k).2 := by rfl

/-- Inertially extrapolated point $w_k = x_k + \alpha_k (x_k - x_{k-1})$ of `IneIREG`. -/
noncomputable def ineIregW (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  ineIregX X Ω F H α lam η x₀ k +
    α k • (ineIregX X Ω F H α lam η x₀ k - ineIregXPrev X Ω F H α lam η x₀ k)

/-- Explicit formula for `ineIregW`. -/
theorem ineIregW_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregW X Ω F H α lam η x₀ k =
      ineIregX X Ω F H α lam η x₀ k +
        α k • (ineIregX X Ω F H α lam η x₀ k - ineIregXPrev X Ω F H α lam η x₀ k) := by rfl

/-- Domain-projected extrapolated point $w'_k = P_\Omega(w_k)$ of `IneIREG`. -/
noncomputable def ineIregWProj (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    E := Metric.nearestPointProj Ω (ineIregW X Ω F H α lam η x₀ k)

/-- Explicit formula for `ineIregWProj`. -/
theorem ineIregWProj_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregWProj X Ω F H α lam η x₀ k =
      Metric.nearestPointProj Ω (ineIregW X Ω F H α lam η x₀ k) := by rfl

/-- Midpoint extragradient iterate $y_k = P_X(w_k - \lambda_k (F(w'_k) + \eta_k H(w'_k)))$ of
`IneIREG`. -/
noncomputable def ineIregY (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  Metric.nearestPointProj X (ineIregW X Ω F H α lam η x₀ k -
    lam k • (F (ineIregWProj X Ω F H α lam η x₀ k) + η k • H (ineIregWProj X Ω F H α lam η x₀ k)))

/-- Explicit formula for `ineIregY`. -/
theorem ineIregY_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregY X Ω F H α lam η x₀ k =
      Metric.nearestPointProj X (ineIregW X Ω F H α lam η x₀ k -
        lam k •
          (F (ineIregWProj X Ω F H α lam η x₀ k) + η k • H (ineIregWProj X Ω F H α lam η x₀ k))) :=
  by rfl

/-- Regularized Lipschitz constant $L_k = L_F + \eta_k L_H$ of $F + \eta_k H$ at iteration $k$. -/
def ineIregLipConst (L_F L_H : ℝ) (η : ℕ → ℝ) (k : ℕ) : ℝ := L_F + η k * L_H

/-- Explicit formula for `ineIregLipConst`. -/
theorem ineIregLipConst_def (L_F L_H : ℝ) (η : ℕ → ℝ) (k : ℕ) :
    ineIregLipConst L_F L_H η k = L_F + η k * L_H := by rfl

@[simp, grind =]
theorem ineIregLipConst_apply (L_F L_H : ℝ) (η : ℕ → ℝ) (k : ℕ) :
    ineIregLipConst L_F L_H η k = L_F + η k * L_H := by rfl

/-- Squared distance sequence $\varphi_k(x) = \|x_k - x\|^2$ along `IneIREG`. -/
noncomputable def ineIregPhi (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    ℝ := ‖ineIregX X Ω F H α lam η x₀ k - x‖ ^ 2

/-- Explicit formula for `ineIregPhi`. -/
theorem ineIregPhi_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    ineIregPhi X Ω F H α lam η x₀ x k = ‖ineIregX X Ω F H α lam η x₀ k - x‖ ^ 2 := by rfl

/-- Shifted squared distance sequence $\varphi_{k-1}(x) = \|x_{k-1} - x\|^2$ (with
$\varphi_{-1}(x) = \|x_0 - x\|^2$ at $k = 0$) along `IneIREG`. -/
noncomputable def ineIregPhiPrev (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E)
    (k : ℕ) : ℝ := ‖ineIregXPrev X Ω F H α lam η x₀ k - x‖ ^ 2

/-- Explicit formula for `ineIregPhiPrev`. -/
theorem ineIregPhiPrev_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    ineIregPhiPrev X Ω F H α lam η x₀ x k = ‖ineIregXPrev X Ω F H α lam η x₀ k - x‖ ^ 2 := by rfl

/-- Inertial residual sequence $\delta_k = \alpha_k (1 + \alpha_k) \|x_k - x_{k-1}\|^2$ along
`IneIREG`. -/
noncomputable def ineIregDelta (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ℝ := α k * (1 + α k) * ‖ineIregX X Ω F H α lam η x₀ k - ineIregXPrev X Ω F H α lam η x₀ k‖ ^ 2

/-- Explicit formula for `ineIregDelta`. -/
theorem ineIregDelta_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregDelta X Ω F H α lam η x₀ k =
      α k * (1 + α k) * ‖ineIregX X Ω F H α lam η x₀ k - ineIregXPrev X Ω F H α lam η x₀ k‖ ^ 2 :=
  by rfl

@[simp, grind =]
theorem ineIregX_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) :
    ineIregX X Ω F H α lam η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ineIregXPrev_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) :
    ineIregXPrev X Ω F H α lam η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ineIregXPrev_succ (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregXPrev X Ω F H α lam η x₀ (k + 1) = ineIregX X Ω F H α lam η x₀ k := by rfl

/-- Next-iterate projection equation $x_{k+1} = P_X(w_k - \lambda_k (F(y_k) + \eta_k H(y_k)))$ of
`IneIREG`. -/
theorem ineIregX_succ (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregX X Ω F H α lam η x₀ (k + 1) =
      Metric.nearestPointProj X (ineIregW X Ω F H α lam η x₀ k -
        lam k • (F (ineIregY X Ω F H α lam η x₀ k) + η k • H (ineIregY X Ω F H α lam η x₀ k))) :=
  by rfl

@[simp, grind =]
theorem ineIregW_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) :
    ineIregW X Ω F H α lam η x₀ 0 = x₀ := by simp [ineIregW_def]

@[simp, grind =]
theorem ineIregPhi_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) :
    ineIregPhi X Ω F H α lam η x₀ x 0 = ‖x₀ - x‖ ^ 2 := by rfl

@[simp, grind =]
theorem ineIregPhiPrev_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) :
    ineIregPhiPrev X Ω F H α lam η x₀ x 0 = ‖x₀ - x‖ ^ 2 := by rfl

/-- Initial boundary equality $\varphi_{-1} = \varphi_0$ arising from $x_{-1} = x_0$. -/
theorem ineIregPhiPrev_zero_eq_ineIregPhi_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ)
    (x₀ x : E) : ineIregPhiPrev X Ω F H α lam η x₀ x 0 = ineIregPhi X Ω F H α lam η x₀ x 0 := by
  rfl

@[simp, grind =]
theorem ineIregPhiPrev_succ (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    ineIregPhiPrev X Ω F H α lam η x₀ x (k + 1) = ineIregPhi X Ω F H α lam η x₀ x k := by rfl

@[simp, grind =]
theorem ineIregDelta_zero (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) :
    ineIregDelta X Ω F H α lam η x₀ 0 = 0 := by simp [ineIregDelta_def]

/-- When the inertial weight $\alpha_k = 0$, the inertial residual $\delta_k$ vanishes. -/
theorem ineIregDelta_of_alpha_eq_zero {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : α k = 0) : ineIregDelta X Ω F H α lam η x₀ k = 0 := by
  simp [ineIregDelta_def, hα]

/-- Whenever $\alpha_k \ge 0$, the inertial residual $\delta_k$ is nonnegative. -/
theorem ineIregDelta_nonneg {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ : E} {k : ℕ}
    (hα : 0 ≤ α k) : 0 ≤ ineIregDelta X Ω F H α lam η x₀ k := by rw [ineIregDelta_def]; positivity

/-- Positivity of $L_k = L_F + \eta_k L_H$ when $L_F > 0$, $L_H > 0$, and $\eta_k > 0$. -/
theorem ineIregLipConst_pos {L_F L_H : ℝ} {η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hη : 0 < η k) : 0 < ineIregLipConst L_F L_H η k := by rw [ineIregLipConst_def]; positivity

/-- Positivity of $L_k = L_F + \eta_k L_H$ when $L_F > 0$, $L_H \ge 0$, and $\eta_k \ge 0$. -/
theorem ineIregLipConst_pos_of_nonneg {L_F L_H : ℝ} {η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F)
    (hLH : 0 ≤ L_H) (hη : 0 ≤ η k) : 0 < ineIregLipConst L_F L_H η k := by
  rw [ineIregLipConst_def]; positivity

/-- Nonnegativity of $\varphi_k(x) = \|x_k - x\|^2$. -/
theorem ineIregPhi_nonneg (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    0 ≤ ineIregPhi X Ω F H α lam η x₀ x k := sq_nonneg _

/-- Nonnegativity of $\varphi_{k-1}(x) = \|x_{k-1} - x\|^2$. -/
theorem ineIregPhiPrev_nonneg (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    0 ≤ ineIregPhiPrev X Ω F H α lam η x₀ x k := sq_nonneg _

/-- History congruence for `ineIregPair`: the pair $(x_k, x_{k-1})$ depends on $\alpha, \lambda,
\eta$ only at indices $j < k$. -/
theorem ineIregPair_congr {X Ω : Set E} {F H : E → E} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : ∀ j < k, α₁ j = α₂ j) (hlam : ∀ j < k, lam₁ j = lam₂ j)
    (hη : ∀ j < k, η₁ j = η₂ j) :
    ineIregPair X Ω F H α₁ lam₁ η₁ x₀ k = ineIregPair X Ω F H α₂ lam₂ η₂ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq := ih (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hlam j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hη j (Nat.lt_succ_of_lt hj))
    simp only [ineIregPair_succ, heq, hα k (Nat.lt_succ_self k), hlam k (Nat.lt_succ_self k),
      hη k (Nat.lt_succ_self k)]

/-- History congruence for the current iterate $x_k$ of `IneIREG`. -/
theorem ineIregX_congr {X Ω : Set E} {F H : E → E} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : ∀ j < k, α₁ j = α₂ j) (hlam : ∀ j < k, lam₁ j = lam₂ j)
    (hη : ∀ j < k, η₁ j = η₂ j) :
    ineIregX X Ω F H α₁ lam₁ η₁ x₀ k = ineIregX X Ω F H α₂ lam₂ η₂ x₀ k :=
  congrArg Prod.fst (ineIregPair_congr hα hlam hη)

/-- History congruence for the previous iterate $x_{k-1}$ of `IneIREG`. -/
theorem ineIregXPrev_congr {X Ω : Set E} {F H : E → E} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : ∀ j < k, α₁ j = α₂ j) (hlam : ∀ j < k, lam₁ j = lam₂ j)
    (hη : ∀ j < k, η₁ j = η₂ j) :
    ineIregXPrev X Ω F H α₁ lam₁ η₁ x₀ k = ineIregXPrev X Ω F H α₂ lam₂ η₂ x₀ k :=
  congrArg Prod.snd (ineIregPair_congr hα hlam hη)

/-- History congruence for the extrapolated point $w_k$ of `IneIREG` (depends on $\alpha_j$ for
$j \le k$ and $\lambda_j, \eta_j$ for $j < k$). -/
theorem ineIregW_congr {X Ω : Set E} {F H : E → E} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : ∀ j ≤ k, α₁ j = α₂ j) (hlam : ∀ j < k, lam₁ j = lam₂ j)
    (hη : ∀ j < k, η₁ j = η₂ j) :
    ineIregW X Ω F H α₁ lam₁ η₁ x₀ k = ineIregW X Ω F H α₂ lam₂ η₂ x₀ k := by
  have hα_lt : ∀ j < k, α₁ j = α₂ j := fun j hj ↦ hα j hj.le
  simp only [ineIregW_def, ineIregX_congr hα_lt hlam hη, ineIregXPrev_congr hα_lt hlam hη,
    hα k le_rfl]

/-- History congruence for the midpoint iterate $y_k$ of `IneIREG` (depends on $\alpha_j, \lambda_j,
\eta_j$ for $j \le k$). -/
theorem ineIregY_congr {X Ω : Set E} {F H : E → E} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : ∀ j ≤ k, α₁ j = α₂ j) (hlam : ∀ j ≤ k, lam₁ j = lam₂ j)
    (hη : ∀ j ≤ k, η₁ j = η₂ j) :
    ineIregY X Ω F H α₁ lam₁ η₁ x₀ k = ineIregY X Ω F H α₂ lam₂ η₂ x₀ k := by
  have hW : ineIregW X Ω F H α₁ lam₁ η₁ x₀ k = ineIregW X Ω F H α₂ lam₂ η₂ x₀ k :=
    ineIregW_congr hα (fun j hj ↦ hlam j hj.le) (fun j hj ↦ hη j hj.le)
  simp only [ineIregY_def, ineIregWProj_def, hW, hlam k le_rfl, hη k le_rfl]

/-- History congruence for the inertial residual $\delta_k$ of `IneIREG`. -/
theorem ineIregDelta_congr {X Ω : Set E} {F H : E → E} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hα : ∀ j ≤ k, α₁ j = α₂ j) (hlam : ∀ j < k, lam₁ j = lam₂ j)
    (hη : ∀ j < k, η₁ j = η₂ j) :
    ineIregDelta X Ω F H α₁ lam₁ η₁ x₀ k = ineIregDelta X Ω F H α₂ lam₂ η₂ x₀ k := by
  have hα_lt : ∀ j < k, α₁ j = α₂ j := fun j hj ↦ hα j hj.le
  simp only [ineIregDelta_def, ineIregX_congr hα_lt hlam hη, ineIregXPrev_congr hα_lt hlam hη,
    hα k le_rfl]

/-- Three-point inertial Lyapunov identity: for every $x \in E$ and $k \ge 0$,
$\|w_k - x\|^2 = \varphi_k(x) + \alpha_k (\varphi_k(x) - \varphi_{k-1}(x)) + \delta_k$. -/
theorem norm_ineIregW_sub_sq (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ x : E) (k : ℕ) :
    ‖ineIregW X Ω F H α lam η x₀ k - x‖ ^ 2 =
      ineIregPhi X Ω F H α lam η x₀ x k +
        α k * (ineIregPhi X Ω F H α lam η x₀ x k - ineIregPhiPrev X Ω F H α lam η x₀ x k) +
        ineIregDelta X Ω F H α lam η x₀ k := by
  set xk := ineIregX X Ω F H α lam η x₀ k
  set xprev := ineIregXPrev X Ω F H α lam η x₀ k
  have hw : ineIregW X Ω F H α lam η x₀ k - x = (xk - x) + α k • (xk - xprev) := by
    rw [ineIregW_def]; abel
  have h1 : ‖(xk - x) + α k • (xk - xprev)‖ ^ 2 =
      ‖xk - x‖ ^ 2 + 2 * (α k * ⟪xk - x, xk - xprev⟫_ℝ) + (α k) ^ 2 * ‖xk - xprev‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : ‖xprev - x‖ ^ 2 = ‖xk - x‖ ^ 2 - 2 * ⟪xk - x, xk - xprev⟫_ℝ + ‖xk - xprev‖ ^ 2 := by
    rw [show xprev - x = (xk - x) - (xk - xprev) by abel, norm_sub_sq_real]
  rw [hw, ineIregPhi_def, ineIregPhiPrev_def, ineIregDelta_def]
  change ‖(xk - x) + α k • (xk - xprev)‖ ^ 2 =
    ‖xk - x‖ ^ 2 + α k * (‖xk - x‖ ^ 2 - ‖xprev - x‖ ^ 2) + α k * (1 + α k) * ‖xk - xprev‖ ^ 2
  rw [h1, h2]; ring

end IneIregDefs

section IneIregComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every iterate $x_k$ of `IneIREG` belongs to $X$ when $X$ is closed and convex and
$x_0 \in X$. -/
theorem ineIregX_mem {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ : E}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hx₀ : x₀ ∈ X) (k : ℕ) :
    ineIregX X Ω F H α lam η x₀ k ∈ X := by
  cases k with
  | zero => exact hx₀
  | succ k =>
    rw [ineIregX_succ]; exact nearestPointProj_mem_of_isClosed_convex ⟨x₀, hx₀⟩ hX_closed hX_conv _

/-- Every shifted iterate $x_{k-1}$ of `IneIREG` belongs to $X$ when $X$ is closed and convex and
$x_0 \in X$. -/
theorem ineIregXPrev_mem {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ : E}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hx₀ : x₀ ∈ X) (k : ℕ) :
    ineIregXPrev X Ω F H α lam η x₀ k ∈ X := by
  cases k with
  | zero => exact hx₀
  | succ k => rw [ineIregXPrev_succ]; exact ineIregX_mem hX_closed hX_conv hx₀ k

/-- Every midpoint iterate $y_k$ of `IneIREG` belongs to $X$ when $X$ is nonempty, closed, and
convex. -/
theorem ineIregY_mem {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ : E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (k : ℕ) :
    ineIregY X Ω F H α lam η x₀ k ∈ X := by
  rw [ineIregY_def]; exact nearestPointProj_mem_of_isClosed_convex hX_ne hX_closed hX_conv _

/-- Every domain-projected point $w'_k = P_\Omega(w_k)$ of `IneIREG` belongs to $\Omega$ when
$\Omega$ is nonempty, closed, and convex. -/
theorem ineIregWProj_mem {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ : E}
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (k : ℕ) :
    ineIregWProj X Ω F H α lam η x₀ k ∈ Ω := by
  rw [ineIregWProj_def]; exact nearestPointProj_mem_of_isClosed_convex hΩ_ne hΩ_closed hΩ_conv _

/-- Diameter bound $\varphi_k(x) \le \mathrm{diam}(X)^2$ for $x \in X$ when $X$ is closed, convex,
and bounded and $x_0 \in X$. -/
theorem ineIregPhi_le_diam_sq {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ x : E}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hx₀ : x₀ ∈ X) (hx : x ∈ X) (k : ℕ) :
    ineIregPhi X Ω F H α lam η x₀ x k ≤ Metric.diam X ^ 2 := by
  rw [ineIregPhi_def, ← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg
    (Metric.dist_le_diam_of_mem hX_bdd (ineIregX_mem hX_closed hX_conv hx₀ k) hx) 2

/-- Diameter bound $\varphi_{k-1}(x) \le \mathrm{diam}(X)^2$ for $x \in X$ when $X$ is closed,
convex, and bounded and $x_0 \in X$. -/
theorem ineIregPhiPrev_le_diam_sq {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ} {x₀ x : E}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hx₀ : x₀ ∈ X) (hx : x ∈ X) (k : ℕ) :
    ineIregPhiPrev X Ω F H α lam η x₀ x k ≤ Metric.diam X ^ 2 := by
  rw [ineIregPhiPrev_def, ← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg
    (Metric.dist_le_diam_of_mem hX_bdd (ineIregXPrev_mem hX_closed hX_conv hx₀ k) hx) 2

/-- Step-displacement diameter bound $\|x_k - x_{k-1}\| \le \mathrm{diam}(X)$ when $X$ is closed,
convex, and bounded and $x_0 \in X$. -/
theorem norm_ineIregX_sub_ineIregXPrev_le_diam {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ}
    {x₀ : E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hx₀ : x₀ ∈ X) (k : ℕ) :
    ‖ineIregX X Ω F H α lam η x₀ k - ineIregXPrev X Ω F H α lam η x₀ k‖ ≤ Metric.diam X := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hX_bdd
    (ineIregX_mem hX_closed hX_conv hx₀ k) (ineIregXPrev_mem hX_closed hX_conv hx₀ k)

/-- Squared step-displacement diameter bound $\|x_k - x_{k-1}\|^2 \le \mathrm{diam}(X)^2$ when $X$
is closed, convex, and bounded and $x_0 \in X$. -/
theorem norm_ineIregX_sub_ineIregXPrev_sq_le_diam_sq {X Ω : Set E} {F H : E → E}
    {α lam η : ℕ → ℝ} {x₀ : E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X) (k : ℕ) :
    ‖ineIregX X Ω F H α lam η x₀ k - ineIregXPrev X Ω F H α lam η x₀ k‖ ^ 2 ≤
      Metric.diam X ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (norm_ineIregX_sub_ineIregXPrev_le_diam hX_closed hX_conv hX_bdd hx₀ k) 2

/-- Fundamental one-step extragradient descent inequality: for closed convex sets
$X \subseteq \Omega \subseteq \mathrm{domF} \cap \mathrm{domH}$, $L_F$-Lipschitz $F$ on
$\mathrm{domF}$, $L_H$-Lipschitz $H$ on $\mathrm{domH}$, $\lambda_k \ge 0$, $\eta_k \ge 0$, and
$x \in X$, $(1 - \lambda_k^2 L_k^2) \|w_k - y_k\|^2 + 2 \lambda_k \langle F(y_k), y_k - x \rangle +
2 \lambda_k \eta_k \langle H(y_k), y_k - x \rangle \le \|w_k - x\|^2 - \|x_{k+1} - x\|^2$. -/
theorem ineIreg_norm_sub_sq_sub_ge {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ}
    {α lam η : ℕ → ℝ} {x₀ x : E} {k : ℕ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hXΩ : X ⊆ Ω) (hΩF : Ω ⊆ domF) (hΩH : Ω ⊆ domH)
    (hLF : 0 ≤ L_F) (hLH : 0 ≤ L_H)
    (hlipF : ∀ u ∈ domF, ∀ v ∈ domF, ‖F u - F v‖ ≤ L_F * ‖u - v‖)
    (hlipH : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖)
    (hlam : 0 ≤ lam k) (hη : 0 ≤ η k) (hx : x ∈ X) :
    (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) *
        ‖ineIregW X Ω F H α lam η x₀ k - ineIregY X Ω F H α lam η x₀ k‖ ^ 2 +
      2 * lam k * ⟪F (ineIregY X Ω F H α lam η x₀ k), ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ +
      2 * lam k * η k * ⟪H (ineIregY X Ω F H α lam η x₀ k), ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ ≤
      ‖ineIregW X Ω F H α lam η x₀ k - x‖ ^ 2 - ‖ineIregX X Ω F H α lam η x₀ (k + 1) - x‖ ^ 2 := by
  have hX_ne : X.Nonempty := ⟨x, hx⟩
  have hΩ_ne : Ω.Nonempty := ⟨x, hXΩ hx⟩
  set wk := ineIregW X Ω F H α lam η x₀ k
  set wk' := ineIregWProj X Ω F H α lam η x₀ k
  set yk := ineIregY X Ω F H α lam η x₀ k
  set xnext := ineIregX X Ω F H α lam η x₀ (k + 1)
  set G : E → E := fun z ↦ F z + η k • H z
  have hyk_mem : yk ∈ X := ineIregY_mem hX_ne hX_closed hX_conv k
  have hxnext_mem : xnext ∈ X := by
    change ineIregX X Ω F H α lam η x₀ (k + 1) ∈ X; rw [ineIregX_succ]
    exact nearestPointProj_mem_of_isClosed_convex hX_ne hX_closed hX_conv _
  have hwk'_mem : wk' ∈ Ω := ineIregWProj_mem hΩ_ne hΩ_closed hΩ_conv k
  have hyk_mem_Ω : yk ∈ Ω := hXΩ hyk_mem
  have hab1 : ‖wk - x‖ ^ 2 - ‖xnext - x‖ ^ 2 =
      ‖wk - xnext‖ ^ 2 + 2 * ⟪wk - xnext, xnext - x⟫_ℝ := by
    rw [show wk - x = (wk - xnext) + (xnext - x) by abel, norm_add_sq_real]; ring
  have hab2 : ‖wk - yk‖ ^ 2 - ‖xnext - yk‖ ^ 2 =
      ‖wk - xnext‖ ^ 2 + 2 * ⟪wk - xnext, xnext - yk⟫_ℝ := by
    rw [show wk - yk = (wk - xnext) + (xnext - yk) by abel, norm_add_sq_real]; ring
  have hab3 : ‖wk - x‖ ^ 2 - ‖xnext - x‖ ^ 2 =
      ‖wk - yk‖ ^ 2 - ‖xnext - yk‖ ^ 2 + 2 * ⟪wk - xnext, yk - x⟫_ℝ := by
    have hinner : ⟪wk - xnext, xnext - x⟫_ℝ - ⟪wk - xnext, xnext - yk⟫_ℝ =
        ⟪wk - xnext, yk - x⟫_ℝ := by
      rw [← inner_sub_right, show (xnext - x) - (xnext - yk) = yk - x by abel]
    linarith
  have hproj_xnext : ⟪(wk - lam k • G yk) - xnext, x - xnext⟫_ℝ ≤ 0 := by
    simpa only [xnext, ineIregX_succ, wk, yk, G] using
      inner_sub_nearestPointProj_le_zero hX_ne hX_closed hX_conv (wk - lam k • G yk) hx
  have hproj_yk : ⟪(wk - lam k • G wk') - yk, xnext - yk⟫_ℝ ≤ 0 := by
    simpa only [yk, ineIregY_def, wk, wk', G] using
      inner_sub_nearestPointProj_le_zero hX_ne hX_closed hX_conv (wk - lam k • G wk') hxnext_mem
  have hproj01 : lam k * ⟪G yk, xnext - x⟫_ℝ ≤ ⟪wk - xnext, xnext - x⟫_ℝ := by
    rw [show (wk - lam k • G yk) - xnext = (wk - xnext) - lam k • G yk by abel,
      show x - xnext = -(xnext - x) by abel, inner_neg_right, inner_sub_left,
      real_inner_smul_left] at hproj_xnext
    linarith
  have hinner01 : ⟪wk - xnext - lam k • G yk, yk - xnext⟫_ℝ + lam k * ⟪G yk, yk - x⟫_ℝ ≤
      ⟪wk - xnext, yk - x⟫_ℝ := by
    have h1 : ⟪wk - xnext, yk - x⟫_ℝ =
        ⟪wk - xnext, yk - xnext⟫_ℝ + ⟪wk - xnext, xnext - x⟫_ℝ := by
      rw [← inner_add_right, show (yk - xnext) + (xnext - x) = yk - x by abel]
    have h2 : ⟪wk - xnext, yk - xnext⟫_ℝ + lam k * ⟪G yk, xnext - x⟫_ℝ =
        ⟪wk - xnext - lam k • G yk, yk - xnext⟫_ℝ + lam k * ⟪G yk, yk - x⟫_ℝ := by
      rw [inner_sub_left (wk - xnext) (lam k • G yk) (yk - xnext), real_inner_smul_left,
        show yk - x = (yk - xnext) + (xnext - x) by abel, inner_add_right]
      ring
    linarith
  have hinner02 : lam k * ⟪G wk' - G yk, yk - xnext⟫_ℝ + ‖yk - xnext‖ ^ 2 ≤
      ⟪wk - xnext - lam k • G yk, yk - xnext⟫_ℝ := by
    rw [show xnext - yk = -(yk - xnext) by abel, inner_neg_right] at hproj_yk
    have hdecomp : wk - xnext - lam k • G yk =
        ((wk - lam k • G wk') - yk) + lam k • (G wk' - G yk) + (yk - xnext) := by
      rw [smul_sub]; abel
    rw [hdecomp, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hyoung : -2 * (lam k * ⟪G wk' - G yk, yk - xnext⟫_ℝ) ≤
      lam k ^ 2 * ‖G wk' - G yk‖ ^ 2 + ‖yk - xnext‖ ^ 2 := by
    have hcs : -⟪G wk' - G yk, yk - xnext⟫_ℝ ≤ ‖G wk' - G yk‖ * ‖yk - xnext‖ := by
      simpa only [inner_neg_left, norm_neg] using
        real_inner_le_norm (-(G wk' - G yk)) (yk - xnext)
    have hmul := mul_le_mul_of_nonneg_left hcs hlam
    nlinarith [sq_nonneg (lam k * ‖G wk' - G yk‖ - ‖yk - xnext‖)]
  have hGlip : ‖G wk' - G yk‖ ≤ ineIregLipConst L_F L_H η k * ‖wk' - yk‖ := by
    have hsub : G wk' - G yk = (F wk' - F yk) + η k • (H wk' - H yk) := by
      dsimp only [G]; rw [smul_sub]; abel
    calc ‖G wk' - G yk‖
        ≤ ‖F wk' - F yk‖ + ‖η k • (H wk' - H yk)‖ := by rw [hsub]; exact norm_add_le _ _
      _ = ‖F wk' - F yk‖ + η k * ‖H wk' - H yk‖ := by rw [norm_smul, Real.norm_of_nonneg hη]
      _ ≤ L_F * ‖wk' - yk‖ + η k * (L_H * ‖wk' - yk‖) :=
          add_le_add (hlipF wk' (hΩF hwk'_mem) yk (hΩF hyk_mem_Ω))
            (mul_le_mul_of_nonneg_left (hlipH wk' (hΩH hwk'_mem) yk (hΩH hyk_mem_Ω)) hη)
      _ = ineIregLipConst L_F L_H η k * ‖wk' - yk‖ := by rw [ineIregLipConst_def]; ring
  have hproj_Ω : ‖wk' - yk‖ ≤ ‖wk - yk‖ :=
    norm_nearestPointProj_sub_le_of_mem hΩ_closed hΩ_conv wk hyk_mem_Ω
  have hLk_nonneg : 0 ≤ ineIregLipConst L_F L_H η k := by rw [ineIregLipConst_def]; positivity
  have hGbound : ‖G wk' - G yk‖ ≤ ineIregLipConst L_F L_H η k * ‖wk - yk‖ :=
    hGlip.trans (mul_le_mul_of_nonneg_left hproj_Ω hLk_nonneg)
  have hGsq : lam k ^ 2 * ‖G wk' - G yk‖ ^ 2 ≤
      lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 * ‖wk - yk‖ ^ 2 := by
    calc lam k ^ 2 * ‖G wk' - G yk‖ ^ 2
        ≤ lam k ^ 2 * (ineIregLipConst L_F L_H η k * ‖wk - yk‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGbound 2) (sq_nonneg _)
      _ = lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 * ‖wk - yk‖ ^ 2 := by ring
  have hnorm_symm : ‖xnext - yk‖ ^ 2 = ‖yk - xnext‖ ^ 2 := by rw [norm_sub_rev]
  have hGexpand : 2 * lam k * ⟪G yk, yk - x⟫_ℝ =
      2 * lam k * ⟪F yk, yk - x⟫_ℝ + 2 * lam k * η k * ⟪H yk, yk - x⟫_ℝ := by
    dsimp only [G]; rw [inner_add_left, real_inner_smul_left]; ring
  linarith

/-- Specialization of `ineIreg_norm_sub_sq_sub_ge` under the standing problem hypotheses
`IsBilevelVIP`. -/
theorem IsBilevelVIP.ineIreg_norm_sub_sq_sub_ge {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ x : E} {k : ℕ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hlam : 0 ≤ lam k) (hη : 0 ≤ η k) (hx : x ∈ X) :
    (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) *
        ‖ineIregW X Ω F H α lam η x₀ k - ineIregY X Ω F H α lam η x₀ k‖ ^ 2 +
      2 * lam k * ⟪F (ineIregY X Ω F H α lam η x₀ k), ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ +
      2 * lam k * η k * ⟪H (ineIregY X Ω F H α lam η x₀ k), ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ ≤
      ‖ineIregW X Ω F H α lam η x₀ k - x‖ ^ 2 - ‖ineIregX X Ω F H α lam η x₀ (k + 1) - x‖ ^ 2 :=
  Papers.arxiv_2507_16640.ineIreg_norm_sub_sq_sub_ge
    hp.X_isClosed hp.X_convex hp.Ω_isClosed hp.Ω_convex
    hp.X_subset_Ω hp.Ω_subset_domF hp.Ω_subset_domH
    hp.LF_pos.le hp.LH_pos.le hp.lipF hp.lipH hlam hη hx

end IneIregComplete

end Papers.arxiv_2507_16640
