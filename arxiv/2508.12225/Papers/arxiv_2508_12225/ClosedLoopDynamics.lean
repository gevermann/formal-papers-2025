module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2508_12225.ClosedLoopMatrix
public import Papers.arxiv_2508_12225.ParameterEstimator

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Closed-Loop Trajectory Dynamics, Perturbation Model, and Frozen-Time Decay

This module formalizes the closed-loop trajectory coupling, perturbation decomposition, and
uniform frozen-time exponential decay from Subsection III-B, Section IV, and the Appendix of
Mohamad T. Shahab, *"Adaptive Control with Set-Point Tracking and Linear-like Closed-loop
Behavior"* (`arXiv:2508.12225v1`):

1. **Closed-loop trajectory specification and recursive existence (`IsClosedLoopTrajectory`,
   `IsPlantClosedLoopTrajectory`, `effectiveDisturbance`, `exists_closedLoopTrajectory`)**:
   coupling of the plant difference equation, the modified projection parameter
   estimator, and the certainty-equivalence control law, together with state-space recursion
   $\psi(t+1) = \mathcal{A}_{\hat{\theta}(t)} \psi(t) + e_1 e(t+1)$ and
   rank-one perturbation matrix $\Xi(t)$.
2. **Compactness bounds and uniform frozen-time exponential bound (`exists_auxParamDiam`,
   `exists_closedLoopAuxNormBound`, `exists_closedLoopAuxLipBound`, `norm_regressorVec_succ_le`,
   `exists_uniform_frozen_pow_bound`)**: diameter $\overline{\mathbf{s}}$ of
   $\overline{\mathcal{S}}$, operator norm bound $\overline{\alpha}$ and Lipschitz bound
   $1 + \overline{K}$ for $\mathcal{A}_{\theta^*}$, the crude recursion, and the
   uniform frozen-time bound $\|\mathcal{A}_{\theta^*}^k\| \le \overline{c} \lambda_1^k$ for
   every $\lambda_1 \in (\underline{\lambda}, 1)$ and
   $\theta^* \in \overline{\mathcal{S}}$.

## Main declarations

- `Papers.arxiv_2508_12225.IsClosedLoopTrajectory`,
  `Papers.arxiv_2508_12225.isClosedLoopTrajectory_def`,
  `Papers.arxiv_2508_12225.IsPlantClosedLoopTrajectory`,
  `Papers.arxiv_2508_12225.isPlantClosedLoopTrajectory_def`,
  `Papers.arxiv_2508_12225.effectiveDisturbance`,
  `Papers.arxiv_2508_12225.IsClosedLoopTrajectory.to_isPlantClosedLoopTrajectory`,
  `Papers.arxiv_2508_12225.exists_closedLoopTrajectory`.
- `Papers.arxiv_2508_12225.closedLoopPsi_succ_eq_add_single`,
  `Papers.arxiv_2508_12225.perturbationMatrix`,
  `Papers.arxiv_2508_12225.perturbationMatrix_def`,
  `Papers.arxiv_2508_12225.perturbationMatrix_mulVec`,
  `Papers.arxiv_2508_12225.norm_perturbationMatrix_le`.
- `Papers.arxiv_2508_12225.exists_auxParamDiam`,
  `Papers.arxiv_2508_12225.exists_closedLoopAuxNormBound`,
  `Papers.arxiv_2508_12225.exists_closedLoopAuxLipBound`,
  `Papers.arxiv_2508_12225.norm_regressorVec_succ_le`,
  `Papers.arxiv_2508_12225.exists_uniform_frozen_pow_bound`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Subsection III-B (`\label{control_ax}`, lines 942–953):
    `IsClosedLoopTrajectory`, `IsPlantClosedLoopTrajectory`, `exists_closedLoopTrajectory`.
  - Section IV (`\label{keyeq2}`, lines 993–1045):
    `closedLoopPsi_succ_eq_add_single`, `perturbationMatrix`.
  - Appendix (`\label{crude2}`, lines 1460–1486, 1603–1620):
    `exists_auxParamDiam`, `exists_closedLoopAuxNormBound`, `norm_regressorVec_succ_le`,
    `exists_uniform_frozen_pow_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2508_12225

/-! ### 1. Closed-Loop Trajectory Dynamics and Perturbation Matrix -/

section ClosedLoopDynamics

/-- Causal closed-loop adaptive system trajectory from initial time `t₀`:
1. `IsPlantTrajectoryFrom n θ t₀ y u w` (plant difference equation for `t ≥ t₀`);
2. `θHat t₀ = θ₀`;
3. `θHat (t + 1) = estimatorStep ... (trackingError r y (t + 1)) (regressorVec n r y u t) (θHat t)`
   for all `t ≥ t₀`;
4. `diffInput u t = inner ℝ (controlGainVec n aStar (θHat (t - 1))) (regressorVec n r y u (t - 1))`
   for all `t > t₀`. -/
def IsClosedLoopTrajectory (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n))))
    (hNe : S.Nonempty) (hComp : IsCompact S) (hConv : Convex ℝ S)
    (aStar : Fin (2 * n + 1) → ℝ) (μ r : ℝ) (t₀ : ℤ)
    (θ : EuclideanSpace ℝ (Fin (2 * n))) (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))) : Prop :=
  IsPlantTrajectoryFrom n θ t₀ y u w ∧
  θHat t₀ = θ₀ ∧
  (∀ t ≥ t₀,
    θHat (t + 1) =
      estimatorStep (auxParamSet n S) (hNe.image _) (isCompact_auxParamSet hComp)
        (convex_auxParamSet hConv) μ (trackingError r y (t + 1))
        (regressorVec n r y u t) (θHat t)) ∧
  (∀ t > t₀,
    diffInput u t =
      inner ℝ (controlGainVec n aStar (θHat (t - 1))) (regressorVec n r y u (t - 1)))

/-- Definitional unfolding of `IsClosedLoopTrajectory`. -/
theorem isClosedLoopTrajectory_def (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n))))
    (hNe : S.Nonempty) (hComp : IsCompact S) (hConv : Convex ℝ S)
    (aStar : Fin (2 * n + 1) → ℝ) (μ r : ℝ) (t₀ : ℤ)
    (θ : EuclideanSpace ℝ (Fin (2 * n))) (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))) :
    IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat =
      (IsPlantTrajectoryFrom n θ t₀ y u w ∧
        θHat t₀ = θ₀ ∧
        (∀ t ≥ t₀,
          θHat (t + 1) =
            estimatorStep (auxParamSet n S) (hNe.image _) (isCompact_auxParamSet hComp)
              (convex_auxParamSet hConv) μ (trackingError r y (t + 1))
              (regressorVec n r y u t) (θHat t)) ∧
        (∀ t > t₀,
          diffInput u t =
            inner ℝ (controlGainVec n aStar (θHat (t - 1)))
              (regressorVec n r y u (t - 1)))) := by
  rw [IsClosedLoopTrajectory]

/-- Closed-loop adaptive system trajectory with bi-infinite plant difference equation `t ∈ ℤ`
(ensuring that $\overline{w}(t_0) = w(t_0) - w(t_0 - 1)$ satisfies
$\overline{y}(t_0 + 1) = \psi(t_0)^\top \theta^* + \overline{w}(t_0)$ at $t = t_0$). -/
def IsPlantClosedLoopTrajectory (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n))))
    (hNe : S.Nonempty) (hComp : IsCompact S) (hConv : Convex ℝ S)
    (aStar : Fin (2 * n + 1) → ℝ) (μ r : ℝ) (t₀ : ℤ)
    (θ : EuclideanSpace ℝ (Fin (2 * n))) (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))) : Prop :=
  IsPlantTrajectory n θ y u w ∧
  θHat t₀ = θ₀ ∧
  (∀ t ≥ t₀,
    θHat (t + 1) =
      estimatorStep (auxParamSet n S) (hNe.image _) (isCompact_auxParamSet hComp)
        (convex_auxParamSet hConv) μ (trackingError r y (t + 1))
        (regressorVec n r y u t) (θHat t)) ∧
  (∀ t > t₀,
    diffInput u t =
      inner ℝ (controlGainVec n aStar (θHat (t - 1))) (regressorVec n r y u (t - 1)))

/-- Definitional unfolding of `IsPlantClosedLoopTrajectory`. -/
theorem isPlantClosedLoopTrajectory_def (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n))))
    (hNe : S.Nonempty) (hComp : IsCompact S) (hConv : Convex ℝ S)
    (aStar : Fin (2 * n + 1) → ℝ) (μ r : ℝ) (t₀ : ℤ)
    (θ : EuclideanSpace ℝ (Fin (2 * n))) (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))) :
    IsPlantClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat =
      (IsPlantTrajectory n θ y u w ∧
        θHat t₀ = θ₀ ∧
        (∀ t ≥ t₀,
          θHat (t + 1) =
            estimatorStep (auxParamSet n S) (hNe.image _) (isCompact_auxParamSet hComp)
              (convex_auxParamSet hConv) μ (trackingError r y (t + 1))
              (regressorVec n r y u t) (θHat t)) ∧
        (∀ t > t₀,
          diffInput u t =
            inner ℝ (controlGainVec n aStar (θHat (t - 1)))
              (regressorVec n r y u (t - 1)))) := by
  rw [IsPlantClosedLoopTrajectory]

/-- Every `IsPlantClosedLoopTrajectory` is an `IsClosedLoopTrajectory`. -/
theorem IsPlantClosedLoopTrajectory.to_isClosedLoopTrajectory {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsPlantClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat) :
    IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat :=
  ⟨fun t _ ↦ hcl.1 t, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩

/-- Effective bi-infinite disturbance extending `w` on `[t₀, ∞)` by the plant residual for
`s < t₀`, decoupling arbitrary pre-`t₀` initial conditions `ϕ₀` from exogenous `w`. -/
def effectiveDisturbance (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (t₀ : ℤ)
    (y u w : ℤ → ℝ) (s : ℤ) : ℝ :=
  if t₀ ≤ s then w s
  else
    y (s + 1) -
      (∑ j : Fin n, plantA n θ j * y (s - (j.1 : ℤ))) -
      (∑ j : Fin n, plantB n θ j * u (s - (j.1 : ℤ)))

/-- `effectiveDisturbance` agrees with `w` for all `s ≥ t₀`. -/
@[simp]
theorem effectiveDisturbance_of_le (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (t₀ : ℤ)
    (y u w : ℤ → ℝ) {s : ℤ} (hs : t₀ ≤ s) :
    effectiveDisturbance n θ t₀ y u w s = w s := by
  simp [effectiveDisturbance, hs]

/-- Replacing `w` prior to `t₀` by `effectiveDisturbance` upgrades any causal
`IsClosedLoopTrajectory` to a bi-infinite `IsPlantClosedLoopTrajectory`. -/
theorem IsClosedLoopTrajectory.to_isPlantClosedLoopTrajectory {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat) :
    IsPlantClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u
      (effectiveDisturbance n θ t₀ y u w) θHat := by
  refine ⟨fun s ↦ ?_, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
  by_cases hs : t₀ ≤ s
  · rw [effectiveDisturbance_of_le n θ t₀ y u w hs]
    exact hcl.1 s hs
  · simp only [effectiveDisturbance, hs, ↓reduceIte]
    ring

/-- For every `t ≥ t₀` along a closed-loop trajectory, `θHat t ∈ auxParamSet n S` provided
`θ₀ ∈ auxParamSet n S`. -/
theorem IsClosedLoopTrajectory.θHat_mem_auxParamSet {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat)
    (hθ₀ : θ₀ ∈ auxParamSet n S) {t : ℤ} (ht : t₀ ≤ t) :
    θHat t ∈ auxParamSet n S := by
  have hrec : ∀ k : ℕ, θHat (t₀ + k) ∈ auxParamSet n S := by
    intro k
    induction k with
    | zero =>
      simp only [CharP.cast_eq_zero, add_zero, hcl.2.1]
      exact hθ₀
    | succ k _ =>
      have hk : t₀ ≤ t₀ + (k : ℤ) := by omega
      have heq : t₀ + ((k + 1 : ℕ) : ℤ) = (t₀ + (k : ℤ)) + 1 := by omega
      rw [heq, hcl.2.2.1 (t₀ + k) hk]
      exact estimatorStep_mem _ _ _ _ _ _ _ _
  have ht' : t = t₀ + ((t - t₀).toNat : ℤ) := by omega
  rw [ht']
  exact hrec (t - t₀).toNat

/-- Closed-loop state-space evolution:
$\psi(t+1) = \mathcal{A}_{\hat{\theta}(t)} \psi(t) + e_1 e(t+1)$ for all $t \ge t_0$. -/
theorem closedLoopPsi_succ_eq_add_single {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat)
    {t : ℤ} (ht : t₀ ≤ t) :
    (regressorVec n r y u (t + 1)).ofLp =
      closedLoopAuxMatrix n aStar (θHat t) *ᵥ (regressorVec n r y u t).ofLp +
        Pi.single 0
          (predictionError (trackingError r y (t + 1)) (regressorVec n r y u t) (θHat t)) := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, dotProduct]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    rw [Pi.single_eq_same]
    have hreg0 : (regressorVec n r y u (t + 1)).ofLp 0 = trackingError r y (t + 1) := by
      change regressorVec n r y u (t + 1) ⟨(0 : Fin (n + 1)).1, by omega⟩ = _
      rw [regressorVec_apply_castAdd]
      simp
    rw [hreg0]
    have hinner : (∑ k : Fin (2 * n + 1),
        closedLoopAuxMatrix n aStar (θHat t) 0 k * (regressorVec n r y u t).ofLp k) =
        inner ℝ (regressorVec n r y u t) (θHat t) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [closedLoopAuxMatrix_zero]
      simp [RCLike.inner_apply]
    rw [hinner, predictionError_def]
    ring
  · by_cases hin : i.1 < n + 1
    · let j0 : Fin (n + 1) := ⟨i.1, hin⟩
      rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simpa using hi0)), add_zero]
      change (regressorVec n r y u (t + 1)).ofLp ⟨j0.1, i.isLt⟩ = _
      rw [regressorVec_apply_castAdd]
      have himid : i.1 ≠ n + 1 := by omega
      let im1 : Fin (2 * n + 1) := ⟨i.1 - 1, by omega⟩
      have hsum : (∑ k : Fin (2 * n + 1),
          closedLoopAuxMatrix n aStar (θHat t) i k * (regressorVec n r y u t).ofLp k) =
          closedLoopAuxMatrix n aStar (θHat t) i im1 * (regressorVec n r y u t).ofLp im1 := by
        refine Finset.sum_eq_single im1 (fun k _ hne ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        rw [closedLoopAuxMatrix_shift hi0 himid]
        have hshift : k.1 + 1 ≠ i.1 := by
          intro heq
          exact hne (Fin.ext (by dsimp [im1]; omega))
        simp [hshift]
      rw [hsum, closedLoopAuxMatrix_shift hi0 himid]
      have hshift : im1.1 + 1 = i.1 := by dsimp [im1]; omega
      simp only [hshift, ↓reduceIte, one_mul]
      let jm1 : Fin (n + 1) := ⟨im1.1, by dsimp [im1]; omega⟩
      change _ = (regressorVec n r y u t).ofLp ⟨jm1.1, im1.isLt⟩
      rw [regressorVec_apply_castAdd]
      congr 1
      dsimp [j0, jm1, im1]
      omega
    · by_cases hien : i.1 = n + 1
      · have hn_pos : 0 < n := by omega
        rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simpa using hi0)), add_zero]
        let j0 : Fin n := ⟨0, hn_pos⟩
        have hi_nat : i = ⟨(n + 1) + j0.1, by omega⟩ := Fin.ext (by dsimp [j0]; omega)
        change (regressorVec n r y u (t + 1)).ofLp i = _
        rw [hi_nat, regressorVec_apply_natAdd]
        dsimp [j0]
        simp only [sub_zero]
        rw [hcl.2.2.2 (t + 1) (by omega)]
        have ht1 : t + 1 - 1 = t := by omega
        rw [ht1, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmid_eq : (⟨(n + 1) + 0, by omega⟩ : Fin (2 * n + 1)) = ⟨n + 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hmid_eq, closedLoopAuxMatrix_mid hn_pos]
        simp [RCLike.inner_apply, mul_comm]
      · have hgt : n + 2 ≤ i.1 := by omega
        have hi0' : i ≠ 0 := Fin.ne_of_val_ne (by simpa using hi0)
        rw [Pi.single_eq_of_ne hi0', add_zero]
        let im1 : Fin (2 * n + 1) := ⟨i.1 - 1, by omega⟩
        have hsum : (∑ k : Fin (2 * n + 1),
            closedLoopAuxMatrix n aStar (θHat t) i k * (regressorVec n r y u t).ofLp k) =
            closedLoopAuxMatrix n aStar (θHat t) i im1 * (regressorVec n r y u t).ofLp im1 := by
          refine Finset.sum_eq_single im1 (fun k _ hne ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          rw [closedLoopAuxMatrix_shift hi0 hien]
          have hshift : k.1 + 1 ≠ i.1 := by
            intro heq
            exact hne (Fin.ext (by dsimp [im1]; omega))
          simp [hshift]
        rw [hsum, closedLoopAuxMatrix_shift hi0 hien]
        have hshift : im1.1 + 1 = i.1 := by dsimp [im1]; omega
        simp only [hshift, ↓reduceIte, one_mul]
        let j1 : Fin n := ⟨i.1 - (n + 1), by omega⟩
        let j2 : Fin n := ⟨i.1 - 1 - (n + 1), by omega⟩
        have hi_eq : i = ⟨(n + 1) + j1.1, by omega⟩ := Fin.ext (by dsimp [j1]; omega)
        have him1_eq : im1 = ⟨(n + 1) + j2.1, by omega⟩ := Fin.ext (by dsimp [im1, j2]; omega)
        change (regressorVec n r y u (t + 1)).ofLp i = (regressorVec n r y u t).ofLp im1
        rw [hi_eq, him1_eq, regressorVec_apply_natAdd, regressorVec_apply_natAdd]
        congr 1
        dsimp [j1, j2]
        omega

/-- Rank-one perturbation matrix $\Xi(t) = e_1 \frac{e(t+1)}{\|\psi(t)\|^2} \psi(t)^\top$
(zero when $\psi(t) = 0$). -/
def perturbationMatrix {d : ℕ} (eNext : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  if ψ = 0 then 0
  else Matrix.of fun i j ↦ if i.1 = 0 then (eNext / ‖ψ‖ ^ 2) * ψ j else 0

/-- Definitional unfolding of `perturbationMatrix`. -/
theorem perturbationMatrix_def {d : ℕ} (eNext : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) :
    perturbationMatrix eNext ψ =
      if ψ = 0 then 0
      else Matrix.of fun i j ↦ if i.1 = 0 then (eNext / ‖ψ‖ ^ 2) * ψ j else 0 := by
  rw [perturbationMatrix]

/-- Whenever `ψ ≠ 0`, `perturbationMatrix eNext ψ *ᵥ ψ.ofLp = Pi.single 0 eNext`. -/
theorem perturbationMatrix_mulVec {d : ℕ} (eNext : ℝ) {ψ : EuclideanSpace ℝ (Fin (d + 1))}
    (hψ : ψ ≠ 0) :
    perturbationMatrix eNext ψ *ᵥ ψ.ofLp = Pi.single 0 eNext := by
  ext i
  rw [Matrix.mulVec, dotProduct, perturbationMatrix_def]
  simp only [hψ, ↓reduceIte]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    rw [Pi.single_eq_same]
    simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ j : Fin (d + 1), ψ j * ψ.ofLp j) = ‖ψ‖ ^ 2 := by
      have hinner : inner ℝ ψ ψ = ‖ψ‖ ^ 2 := real_inner_self_eq_norm_sq ψ
      rw [PiLp.inner_apply] at hinner
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hinner
      change ψ.ofLp j * ψ.ofLp j = inner ℝ (ψ.ofLp j) (ψ.ofLp j)
      rw [RCLike.inner_apply, conj_trivial]
    rw [hsum]
    have hnorm_ne : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
    field_simp [hnorm_ne]
  · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simpa using hi0))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.of_apply, hi0, ↓reduceIte, zero_mul]

/-- Spectral operator-norm bound `‖perturbationMatrix eNext ψ‖ ≤ |eNext| / ‖ψ‖`. -/
theorem norm_perturbationMatrix_le {d : ℕ} (eNext : ℝ) {ψ : EuclideanSpace ℝ (Fin d)}
    (hψ : ψ ≠ 0) :
    ‖perturbationMatrix eNext ψ‖ ≤ |eNext| / ‖ψ‖ := by
  have hd : 0 < d := by
    by_contra! hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
    subst hd_eq
    exact hψ (Subsingleton.elim _ _)
  have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  let M : Matrix (Fin d) (Fin d) ℝ := perturbationMatrix eNext ψ
  change ‖M‖ ≤ |eNext| / ‖ψ‖
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hact := Matrix.toEuclideanCLM_toLp M x.ofLp
  rw [hact, PiLp.norm_eq_of_L2]
  have hrow_zero : ∀ i : Fin d, i.1 ≠ 0 → (M *ᵥ x.ofLp) i = 0 := by
    intro i hi0
    rw [Matrix.mulVec, dotProduct]
    dsimp only [M]
    rw [perturbationMatrix_def]
    simp only [hψ, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.of_apply, hi0, ↓reduceIte, zero_mul]
  let i0 : Fin d := ⟨0, hd⟩
  have hsum : (∑ i : Fin d, ‖(WithLp.toLp 2 (M *ᵥ x.ofLp)) i‖ ^ 2) =
      ‖(M *ᵥ x.ofLp) i0‖ ^ 2 := by
    refine Finset.sum_eq_single i0 (fun i _ hne ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
    have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    change ‖(M *ᵥ x.ofLp) i‖ ^ 2 = 0
    rw [hrow_zero i hi0, norm_zero, sq, zero_mul]
  rw [hsum, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  have hrow0 : (M *ᵥ x.ofLp) i0 = (eNext / ‖ψ‖ ^ 2) * inner ℝ ψ x := by
    rw [Matrix.mulVec, dotProduct]
    dsimp only [M, i0]
    rw [perturbationMatrix_def]
    simp only [hψ, ↓reduceIte, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ψ.ofLp j * x.ofLp j = inner ℝ (ψ.ofLp j) (x.ofLp j)
    rw [RCLike.inner_apply]
    simp [mul_comm]
  rw [hrow0, abs_mul, abs_div, abs_pow, abs_of_pos hnorm_pos]
  have hcs := abs_real_inner_le_norm ψ x
  calc (|eNext| / ‖ψ‖ ^ 2) * |inner ℝ ψ x|
      ≤ (|eNext| / ‖ψ‖ ^ 2) * (‖ψ‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (|eNext| / ‖ψ‖) * ‖x‖ := by
        field_simp [hnorm_pos.ne']

/-- Constructive recursive existence of a causal closed-loop trajectory for any arbitrary initial
history `(y₀, u₀)` on `(-∞, t₀]`, arbitrary disturbance `w`, true parameter `θ`, and initial
estimate `θ₀`. -/
theorem exists_closedLoopTrajectory (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n))))
    (hNe : S.Nonempty) (hComp : IsCompact S) (hConv : Convex ℝ S)
    (aStar : Fin (2 * n + 1) → ℝ) (μ r : ℝ) (t₀ : ℤ)
    (θ : EuclideanSpace ℝ (Fin (2 * n))) (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (y₀ u₀ w : ℤ → ℝ) :
    ∃ (y u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))),
      (∀ t ≤ t₀, y t = y₀ t) ∧
      (∀ t ≤ t₀, u t = u₀ t) ∧
      IsClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat := by
  let Sbar := auxParamSet n S
  have hNeBar : Sbar.Nonempty := hNe.image _
  have hCompBar : IsCompact Sbar := isCompact_auxParamSet hComp
  have hConvBar : Convex ℝ Sbar := convex_auxParamSet hConv
  let step :
      ℕ → ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → EuclideanSpace ℝ (Fin (2 * n + 1)))) →
        ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → EuclideanSpace ℝ (Fin (2 * n + 1)))) :=
    fun k st ↦
      let yCur := st.1
      let uCur := st.2.1
      let thCur := st.2.2
      let tk : ℤ := t₀ + (k : ℤ)
      let yNextVal : ℝ :=
        (∑ j : Fin n, plantA n θ j * yCur (tk - (j.1 : ℤ))) +
          (∑ j : Fin n, plantB n θ j * uCur (tk - (j.1 : ℤ))) + w tk
      let yNext : ℤ → ℝ := Function.update yCur (tk + 1) yNextVal
      let ψk := regressorVec n r yNext uCur tk
      let thNextVal := estimatorStep Sbar hNeBar hCompBar hConvBar μ
        (trackingError r yNext (tk + 1)) ψk (thCur tk)
      let thNext : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
        Function.update thCur (tk + 1) thNextVal
      let uNextVal : ℝ := uCur tk + inner ℝ (controlGainVec n aStar (thCur tk)) ψk
      let uNext : ℤ → ℝ := Function.update uCur (tk + 1) uNextVal
      (yNext, uNext, thNext)
  let seq : ℕ → ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → EuclideanSpace ℝ (Fin (2 * n + 1)))) :=
    Nat.rec (y₀, u₀, fun _ ↦ θ₀) step
  have hpres_y : ∀ k : ℕ, ∀ t ≤ t₀ + (k : ℤ), (seq (k + 1)).1 t = (seq k).1 t := by
    intro k t ht
    dsimp [seq, step]
    exact Function.update_of_ne (by omega) _ _
  have hpres_u : ∀ k : ℕ, ∀ t ≤ t₀ + (k : ℤ), (seq (k + 1)).2.1 t = (seq k).2.1 t := by
    intro k t ht
    dsimp [seq, step]
    exact Function.update_of_ne (by omega) _ _
  have hpres_th : ∀ k : ℕ, ∀ t ≤ t₀ + (k : ℤ), (seq (k + 1)).2.2 t = (seq k).2.2 t := by
    intro k t ht
    dsimp [seq, step]
    exact Function.update_of_ne (by omega) _ _
  have hstable_y : ∀ k m : ℕ, k ≤ m → ∀ t ≤ t₀ + (k : ℤ), (seq m).1 t = (seq k).1 t := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m' hle ih =>
      intro t ht
      have hcast : (k : ℤ) ≤ (m' : ℤ) := Nat.cast_le.mpr hle
      exact (hpres_y m' t (by omega)).trans (ih t ht)
  have hstable_u : ∀ k m : ℕ, k ≤ m → ∀ t ≤ t₀ + (k : ℤ), (seq m).2.1 t = (seq k).2.1 t := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m' hle ih =>
      intro t ht
      have hcast : (k : ℤ) ≤ (m' : ℤ) := Nat.cast_le.mpr hle
      exact (hpres_u m' t (by omega)).trans (ih t ht)
  have hstable_th : ∀ k m : ℕ, k ≤ m → ∀ t ≤ t₀ + (k : ℤ), (seq m).2.2 t = (seq k).2.2 t := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m' hle ih =>
      intro t ht
      have hcast : (k : ℤ) ≤ (m' : ℤ) := Nat.cast_le.mpr hle
      exact (hpres_th m' t (by omega)).trans (ih t ht)
  let y : ℤ → ℝ := fun t ↦ (seq (t - t₀).toNat).1 t
  let u : ℤ → ℝ := fun t ↦ (seq (t - t₀).toNat).2.1 t
  let θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1)) := fun t ↦ (seq (t - t₀).toNat).2.2 t
  have hy_eval : ∀ k : ℕ, ∀ t ≤ t₀ + (k : ℤ), y t = (seq k).1 t := by
    intro k t ht
    by_cases hle : (t - t₀).toNat ≤ k
    · exact (hstable_y _ k hle t (by omega)).symm
    · exact hstable_y k _ (by omega) t ht
  have hu_eval : ∀ k : ℕ, ∀ t ≤ t₀ + (k : ℤ), u t = (seq k).2.1 t := by
    intro k t ht
    by_cases hle : (t - t₀).toNat ≤ k
    · exact (hstable_u _ k hle t (by omega)).symm
    · exact hstable_u k _ (by omega) t ht
  have hth_eval : ∀ k : ℕ, ∀ t ≤ t₀ + (k : ℤ), θHat t = (seq k).2.2 t := by
    intro k t ht
    by_cases hle : (t - t₀).toNat ≤ k
    · exact (hstable_th _ k hle t (by omega)).symm
    · exact hstable_th k _ (by omega) t ht
  have hreg_eq : ∀ (k : ℕ) (v : ℝ),
      regressorVec n r (Function.update (seq k).1 (t₀ + (k : ℤ) + 1) v)
        (seq k).2.1 (t₀ + (k : ℤ)) = regressorVec n r y u (t₀ + (k : ℤ)) := by
    intro k v
    ext i
    by_cases hi : i.1 < n + 1
    · let j0 : Fin (n + 1) := ⟨i.1, hi⟩
      change regressorVec n r _ _ _ ⟨j0.1, i.isLt⟩ =
        regressorVec n r y u (t₀ + (k : ℤ)) ⟨j0.1, i.isLt⟩
      rw [regressorVec_apply_castAdd, regressorVec_apply_castAdd,
        trackingError_def, trackingError_def]
      congr 1
      dsimp [j0]
      rw [Function.update_of_ne (by omega)]
      exact (hy_eval k (t₀ + (k : ℤ) - (i.1 : ℤ)) (by omega)).symm
    · let j : Fin n := ⟨i.1 - (n + 1), by omega⟩
      have hi' : i = ⟨(n + 1) + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      change regressorVec n r _ _ _ i = regressorVec n r y u (t₀ + (k : ℤ)) i
      rw [hi', regressorVec_apply_natAdd, regressorVec_apply_natAdd,
        diffInput_def, diffInput_def]
      have hu1 := (hu_eval k (t₀ + (k : ℤ) - (j.1 : ℤ)) (by omega)).symm
      have hu2 := (hu_eval k (t₀ + (k : ℤ) - (j.1 : ℤ) - 1) (by omega)).symm
      rw [hu1, hu2]
  refine ⟨y, u, θHat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simpa [seq] using hy_eval 0 t (by omega)
  · intro t ht
    simpa [seq] using hu_eval 0 t (by omega)
  · intro t ht
    let k : ℕ := (t - t₀).toNat
    have htk : t₀ + (k : ℤ) = t := by dsimp [k]; omega
    have hy1 : y (t + 1) = (seq (k + 1)).1 (t₀ + (k : ℤ) + 1) := by
      have ht1 : t + 1 = t₀ + (k : ℤ) + 1 := by omega
      rw [ht1]
      exact hy_eval (k + 1) (t₀ + (k : ℤ) + 1) (by omega)
    rw [hy1]
    dsimp [seq, step]
    rw [Function.update_self, htk]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      exact (hy_eval k (t - (j.1 : ℤ)) (by omega)).symm
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      exact (hu_eval k (t - (j.1 : ℤ)) (by omega)).symm
  · simpa [seq] using hth_eval 0 t₀ (by omega)
  · intro t ht
    let k : ℕ := (t - t₀).toNat
    have htk : t₀ + (k : ℤ) = t := by dsimp [k]; omega
    have hth1 : θHat (t + 1) = (seq (k + 1)).2.2 (t₀ + (k : ℤ) + 1) := by
      have ht1 : t + 1 = t₀ + (k : ℤ) + 1 := by omega
      rw [ht1]
      exact hth_eval (k + 1) (t₀ + (k : ℤ) + 1) (by omega)
    rw [hth1]
    dsimp [seq, step]
    rw [Function.update_self, hreg_eq]
    have hy_tr : trackingError r
        (Function.update (seq k).1 (t₀ + (k : ℤ) + 1)
          ((∑ j : Fin n, plantA n θ j * (seq k).1 (t₀ + (k : ℤ) - (j.1 : ℤ))) +
            (∑ j : Fin n, plantB n θ j * (seq k).2.1 (t₀ + (k : ℤ) - (j.1 : ℤ))) +
            w (t₀ + (k : ℤ))))
        (t₀ + (k : ℤ) + 1) = trackingError r y (t + 1) := by
      rw [trackingError_def, trackingError_def, Function.update_self]
      congr 1
      have ht1 : t + 1 = t₀ + (k : ℤ) + 1 := by omega
      have hy_at := hy_eval (k + 1) (t₀ + (k : ℤ) + 1) (by omega)
      rw [ht1, hy_at]
      dsimp [seq, step]
      rw [Function.update_self]
    have hth_at : (seq k).2.2 (t₀ + (k : ℤ)) = θHat t := by
      rw [htk, hth_eval k t (by omega)]
    rw [hy_tr, hth_at, htk]
  · intro t ht
    let k : ℕ := (t - 1 - t₀).toNat
    have htk : t₀ + (k : ℤ) = t - 1 := by dsimp [k]; omega
    have hu1 : u t = (seq (k + 1)).2.1 (t₀ + (k : ℤ) + 1) := by
      have ht_eq : t = t₀ + (k : ℤ) + 1 := by omega
      rw [ht_eq]
      exact hu_eval (k + 1) (t₀ + (k : ℤ) + 1) (by omega)
    rw [diffInput_def, hu1]
    dsimp [seq, step]
    rw [Function.update_self, hreg_eq]
    have hu_prev : (seq k).2.1 (t₀ + (k : ℤ)) = u (t - 1) := by
      rw [htk, hu_eval k (t - 1) (by omega)]
    have hth_prev : (seq k).2.2 (t₀ + (k : ℤ)) = θHat (t - 1) := by
      rw [htk, hth_eval k (t - 1) (by omega)]
    rw [hu_prev, hth_prev, htk]
    ring

end ClosedLoopDynamics

/-! ### 2. Compactness Bounds, Crude Bound, and Uniform Frozen-Time Decay -/

section UniformBounds

/-- Diameter bound $\overline{\mathbf{s}} > 0$ on $\overline{\mathcal{S}}$. -/
theorem exists_auxParamDiam {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hComp : IsCompact S) :
    ∃ s_bar > 0, ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S, ‖θ₁ - θ₂‖ ≤ s_bar := by
  let Sbar := auxParamSet n S
  by_cases hNe : S.Nonempty
  · have hCompBar : IsCompact Sbar := isCompact_auxParamSet hComp
    have hProd : IsCompact (Sbar ×ˢ Sbar) := hCompBar.prod hCompBar
    have hProdNe : (Sbar ×ˢ Sbar).Nonempty := (hNe.image _).prod (hNe.image _)
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin (2 * n + 1)) ×
        EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ‖p.1 - p.2‖ :=
      (continuous_fst.sub continuous_snd).norm
    obtain ⟨p₀, _, hp₀⟩ := hProd.exists_isMaxOn hProdNe hcont.continuousOn
    refine ⟨‖p₀.1 - p₀.2‖ + 1, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
    exact (hp₀ (⟨hθ₁, hθ₂⟩ : (θ₁, θ₂) ∈ Sbar ×ˢ Sbar)).trans (le_add_of_nonneg_right zero_le_one)
  · refine ⟨1, zero_lt_one, fun θ₁ hθ₁ _ _ ↦ ?_⟩
    exfalso
    obtain ⟨θ, hθ, _⟩ := hθ₁
    exact hNe ⟨θ, hθ⟩

/-- Continuity of `closedLoopAuxMatrix n aStar` on any subset `T` where `auxDenomPoly` and
`auxNumerPoly` are coprime. -/
theorem continuousOn_closedLoopAuxMatrix (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    {T : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hcop : ∀ θstar ∈ T, IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    ContinuousOn (closedLoopAuxMatrix n aStar) T := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i k ↦ ?_
  have hentry : ContinuousOn (fun θstar ↦ closedLoopAuxMatrix n aStar θstar i k) T := by
    simp_rw [closedLoopAuxMatrix_def, Matrix.of_apply]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      exact ((PiLp.continuous_apply 2 _ k).comp continuous_id).continuousOn
    · simp only [hi0, ↓reduceIte]
      by_cases himid : i.1 = n + 1
      · simp only [himid, ↓reduceIte]
        exact (PiLp.continuous_apply 2 _ k).continuousOn.comp
          (continuousOn_controlGainVec n aStar hcop) (Set.mapsTo_univ _ _)
      · simp only [himid, ↓reduceIte]
        exact continuousOn_const
  exact continuousOn_iff_continuous_domRestrict.mp hentry

/-- Uniform operator-norm bound $\overline{\alpha} > 0$ for $\mathcal{A}_{\theta^*}$ on
$\overline{\mathcal{S}}$. -/
theorem exists_closedLoopAuxNormBound {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    (aStar : Fin (2 * n + 1) → ℝ) :
    ∃ alpha_bar > 0, ∀ θstar ∈ auxParamSet n S,
      ‖closedLoopAuxMatrix n aStar θstar‖ ≤ alpha_bar := by
  by_cases hNe : S.Nonempty
  · have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain hNe hS₂
    let Sbar := auxParamSet n S
    have hCompBar : IsCompact Sbar := isCompact_auxParamSet hS₁.2.1
    have hNeBar : Sbar.Nonempty := hNe.image _
    have hcop : ∀ θstar ∈ Sbar, IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar) :=
      fun θstar hθ ↦ isCoprime_auxPoly_of_mem_auxParamSet hn hS₁ hS₂ hθ
    obtain ⟨θ₀, -, hmax⟩ := hCompBar.exists_isMaxOn hNeBar
      (continuousOn_closedLoopAuxMatrix n aStar hcop).norm
    refine ⟨‖closedLoopAuxMatrix n aStar θ₀‖ + 1, by positivity, fun θstar hθ ↦ ?_⟩
    exact (hmax hθ).trans (le_add_of_nonneg_right zero_le_one)
  · refine ⟨1, zero_lt_one, fun θstar hθ ↦ ?_⟩
    exfalso
    obtain ⟨θ, hθS, _⟩ := hθ
    exact hNe ⟨θ, hθS⟩

/-- Lipschitz bound on $\mathcal{A}_{\theta^*}$ over $\overline{\mathcal{S}}$:
$\|\mathcal{A}_{\theta_1} - \mathcal{A}_{\theta_2}\| \le (1 + \overline{K})
\|\theta_1 - \theta_2\|$. -/
theorem exists_closedLoopAuxLipBound {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    (aStar : Fin (2 * n + 1) → ℝ) :
    ∃ K_bar > 0, ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S,
      ‖closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂‖ ≤
        (1 + K_bar) * ‖θ₁ - θ₂‖ := by
  obtain ⟨K_bar, hK_pos, hK⟩ := exists_lipschitz_controlGainVec_on_auxParamSet hS₁ hS₂ aStar
  refine ⟨K_bar, hK_pos, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hact := Matrix.toEuclideanCLM_toLp
    (closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) x.ofLp
  rw [hact, PiLp.norm_eq_of_L2]
  have hzero_row : ∀ i : Fin (2 * n + 1), i.1 ≠ 0 → i.1 ≠ n + 1 →
      ((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) i = 0 := by
    intro i hi0 himid
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.sub_apply, closedLoopAuxMatrix_shift hi0 himid, closedLoopAuxMatrix_shift hi0 himid,
      sub_self, zero_mul]
  have hrow0 :
      |((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp)
        ⟨0, Nat.succ_pos _⟩| ≤ ‖θ₁ - θ₂‖ * ‖x‖ := by
    rw [Matrix.mulVec, dotProduct]
    have hinner : (∑ k : Fin (2 * n + 1),
        (closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂)
          ⟨0, Nat.succ_pos _⟩ k * x.ofLp k) = inner ℝ (θ₁ - θ₂) x := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_apply, Fin.zero_eta, closedLoopAuxMatrix_zero, closedLoopAuxMatrix_zero]
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    exact abs_real_inner_le_norm (θ₁ - θ₂) x
  have hrow_mid : ∀ hn : 0 < n,
      |((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp)
        ⟨n + 1, by omega⟩| ≤ K_bar * ‖θ₁ - θ₂‖ * ‖x‖ := by
    intro hn
    rw [Matrix.mulVec, dotProduct]
    have hinner : (∑ k : Fin (2 * n + 1),
        (closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂)
          ⟨n + 1, by omega⟩ k * x.ofLp k) =
        inner ℝ (controlGainVec n aStar θ₁ - controlGainVec n aStar θ₂) x := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_apply, closedLoopAuxMatrix_mid hn, closedLoopAuxMatrix_mid hn]
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    exact (abs_real_inner_le_norm _ x).trans
      (mul_le_mul_of_nonneg_right (hK θ₁ hθ₁ θ₂ hθ₂) (norm_nonneg x))
  have hsum_le : (∑ i : Fin (2 * n + 1),
      ‖((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) i‖ ^ 2) ≤
      ((1 + K_bar) * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by
    by_cases hn : n = 0
    · subst hn
      rw [Finset.sum_eq_single (⟨0, Nat.succ_pos 0⟩ : Fin 1)
        (fun i _ hne ↦ by fin_cases i; exact absurd rfl hne)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      rw [Real.norm_eq_abs]
      have h1 : |((closedLoopAuxMatrix 0 aStar θ₁ - closedLoopAuxMatrix 0 aStar θ₂) *ᵥ x.ofLp)
          ⟨0, Nat.succ_pos 0⟩| ≤ (1 + K_bar) * ‖θ₁ - θ₂‖ * ‖x‖ := by
        have hmul_nonneg : 0 ≤ ‖θ₁ - θ₂‖ * ‖x‖ := by positivity
        nlinarith [hrow0, hK_pos, hmul_nonneg]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let i0 : Fin (2 * n + 1) := ⟨0, Nat.succ_pos _⟩
      let imid : Fin (2 * n + 1) := ⟨n + 1, by omega⟩
      have hne_i : i0 ≠ imid := Fin.ne_of_val_ne (by dsimp [i0, imid]; omega)
      have hsplit : (∑ i : Fin (2 * n + 1),
          ‖((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) i‖ ^ 2) =
          ‖((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) i0‖ ^ 2 +
          ‖((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp)
            imid‖ ^ 2 := by
        refine Finset.sum_eq_add i0 imid hne_i (fun i _ hne ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        have hi0 : i.1 ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
        have himid : i.1 ≠ n + 1 := fun h ↦ hne.2 (Fin.ext h)
        rw [hzero_row i hi0 himid, norm_zero, sq, zero_mul]
      rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsq1 :
          |((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) i0| ^ 2 ≤
          (‖θ₁ - θ₂‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hrow0 2
      have hsq2 :
          |((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp)
            imid| ^ 2 ≤
          (K_bar * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hrow_mid hn_pos) 2
      have ha : 0 ≤ ‖θ₁ - θ₂‖ * ‖x‖ := by positivity
      have hb : 0 ≤ K_bar * ‖θ₁ - θ₂‖ * ‖x‖ := by positivity
      calc |((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) i0| ^ 2 +
            |((closedLoopAuxMatrix n aStar θ₁ - closedLoopAuxMatrix n aStar θ₂) *ᵥ x.ofLp) imid| ^ 2
          ≤ (‖θ₁ - θ₂‖ * ‖x‖) ^ 2 + (K_bar * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := add_le_add hsq1 hsq2
        _ ≤ (‖θ₁ - θ₂‖ * ‖x‖ + K_bar * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by nlinarith
        _ = ((1 + K_bar) * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Crude one-step regressor growth bound:
$\|\psi(t+1)\| \le (\overline{\alpha} + \overline{\mathbf{s}})\|\psi(t)\| + |\overline{w}(t)|$
for all $t \ge t_0$. -/
theorem norm_regressorVec_succ_le {n : ℕ} (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    {hNe : S.Nonempty} {hComp : IsCompact S} {hConv : Convex ℝ S}
    {aStar : Fin (2 * n + 1) → ℝ} {μ r : ℝ} {t₀ : ℤ}
    {θ : EuclideanSpace ℝ (Fin (2 * n))} (hθ : θ ∈ S)
    {θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ₀ : θ₀ ∈ auxParamSet n S)
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcl : IsPlantClosedLoopTrajectory n S hNe hComp hConv aStar μ r t₀ θ θ₀ y u w θHat)
    {alpha_bar s_bar : ℝ}
    (halpha : ∀ θstar ∈ auxParamSet n S, ‖closedLoopAuxMatrix n aStar θstar‖ ≤ alpha_bar)
    (hs : ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S, ‖θ₁ - θ₂‖ ≤ s_bar)
    {t : ℤ} (ht : t₀ ≤ t) :
    ‖regressorVec n r y u (t + 1)‖ ≤
      (alpha_bar + s_bar) * ‖regressorVec n r y u t‖ + |diffDisturbance w t| := by
  let ψt := regressorVec n r y u t
  let eNext := predictionError (trackingError r y (t + 1)) ψt (θHat t)
  let v1 : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    WithLp.toLp 2 (closedLoopAuxMatrix n aStar (θHat t) *ᵥ ψt.ofLp)
  let v2 : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    WithLp.toLp 2 (Pi.single (M := fun _ : Fin (2 * n + 1) ↦ ℝ) 0 eNext)
  have hcl_from := hcl.to_isClosedLoopTrajectory
  have hrec := closedLoopPsi_succ_eq_add_single hcl_from ht
  have hvec : regressorVec n r y u (t + 1) = v1 + v2 := by
    ext i
    exact congr_fun hrec i
  have h1 : ‖v1‖ ≤ alpha_bar * ‖ψt‖ := by
    have hop := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin (2 * n + 1)) (𝕜 := ℝ)
        (closedLoopAuxMatrix n aStar (θHat t))) ψt
    have hact := Matrix.toEuclideanCLM_toLp (closedLoopAuxMatrix n aStar (θHat t)) ψt.ofLp
    rw [hact] at hop
    have ha := halpha (θHat t) (hcl_from.θHat_mem_auxParamSet hθ₀ ht)
    rw [Matrix.cstar_norm_def] at ha
    exact hop.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hsingle : ‖v2‖ = |eNext| := by
    dsimp only [v2]
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin (2 * n + 1),
        ‖(Pi.single (M := fun _ : Fin (2 * n + 1) ↦ ℝ) 0 eNext) i‖ ^ 2) = |eNext| ^ 2 := by
      rw [Finset.sum_eq_single (0 : Fin (2 * n + 1))
        (fun i _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [Real.norm_eq_abs]
    rw [hsum, Real.sqrt_sq (abs_nonneg _)]
  have he_bound : |eNext| ≤ s_bar * ‖ψt‖ + |diffDisturbance w t| := by
    have heq := predictionError_eq_neg_inner_paramError_add (θHat := θHat t)
      (auxOutput_eq_inner_regressor hn hcl.1 r t)
    change eNext = -inner ℝ ψt (paramError (θHat t) (liftParam n θ)) + diffDisturbance w t at heq
    rw [heq]
    have h_inner : |-inner ℝ ψt (paramError (θHat t) (liftParam n θ))| ≤ s_bar * ‖ψt‖ := by
      rw [abs_neg]
      refine (abs_real_inner_le_norm ψt _).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψt)
      exact hs (θHat t) (hcl_from.θHat_mem_auxParamSet hθ₀ ht) (liftParam n θ) ⟨θ, hθ, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add h_inner le_rfl)
  calc ‖regressorVec n r y u (t + 1)‖
      = ‖v1 + v2‖ := by rw [hvec]
    _ ≤ ‖v1‖ + ‖v2‖ := norm_add_le _ _
    _ ≤ alpha_bar * ‖ψt‖ + |eNext| := by rw [hsingle]; exact add_le_add h1 le_rfl
    _ ≤ alpha_bar * ‖ψt‖ + (s_bar * ‖ψt‖ + |diffDisturbance w t|) :=
          add_le_add le_rfl he_bound
    _ = (alpha_bar + s_bar) * ‖ψt‖ + |diffDisturbance w t| := by ring

/-- Uniform frozen-time exponential bound: if `S` is admissible with nonzero static gain and
$\mathbf{A}^*(z^{-1})$ has root radius $\underline{\lambda}$, then for every
$\lambda_1 \in (\underline{\lambda}, 1)$ there exists $\overline{c} > 1$ such that
$\|\mathcal{A}_{\theta^*}^k\| \le \overline{c} \lambda_1^k$ for all
$\theta^* \in \overline{\mathcal{S}}$ and $k \in \mathbb{N}$. -/
theorem exists_uniform_frozen_pow_bound {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ}
    {lam₁ : ℝ} (hlam₁_gt : underlineLambda n aStar < lam₁) (hlam₁_lt : lam₁ < 1) :
    ∃ c_bar > 1, ∀ θstar ∈ auxParamSet n S, ∀ k : ℕ,
      ‖closedLoopAuxMatrix n aStar θstar ^ k‖ ≤ c_bar * lam₁ ^ k := by
  by_cases hNe : S.Nonempty
  · have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain hNe hS₂
    have hlam₁_pos : 0 < lam₁ := (underlineLambda_nonneg n aStar).trans_lt hlam₁_gt
    let Sbar := auxParamSet n S
    have hCompBar : IsCompact Sbar := isCompact_auxParamSet hS₁.2.1
    have hNeBar : Sbar.Nonempty := hNe.image _
    have hcop : ∀ θstar ∈ Sbar, IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar) :=
      fun θstar hθ ↦ isCoprime_auxPoly_of_mem_auxParamSet hn hS₁ hS₂ hθ
    let B : EuclideanSpace ℝ (Fin (2 * n + 1)) →
        Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
      fun θstar ↦ lam₁⁻¹ • closedLoopAuxMatrix n aStar θstar
    have hB_cont : ContinuousOn B Sbar :=
      (continuousOn_closedLoopAuxMatrix n aStar hcop).const_smul lam₁⁻¹
    have hB_pow_cont : ∀ m : ℕ, ContinuousOn (fun θstar ↦ B θstar ^ m) Sbar :=
      fun m ↦ hB_cont.pow m
    have hB_schur : ∀ θstar ∈ Sbar, (B θstar).IsSchurStable := by
      intro θstar hθ
      rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
      intro μ hμ
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
      obtain ⟨v, hv_ne, hv_eq⟩ := hμ
      let lam₁C : ℂ := (lam₁ : ℂ)
      have hlam₁C_ne : lam₁C ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₁_pos.ne'
      have hv_A : ((closedLoopAuxMatrix n aStar θstar).map Complex.ofRealHom) *ᵥ v =
          (lam₁C * μ) • v := by
        have hmap : (B θstar).map Complex.ofRealHom =
            (lam₁C⁻¹) • ((closedLoopAuxMatrix n aStar θstar).map Complex.ofRealHom) := by
          ext i j
          simp [B, lam₁C]
        rw [hmap, Matrix.smul_mulVec] at hv_eq
        calc ((closedLoopAuxMatrix n aStar θstar).map Complex.ofRealHom) *ᵥ v
            = lam₁C • ((lam₁C⁻¹) •
                (((closedLoopAuxMatrix n aStar θstar).map Complex.ofRealHom) *ᵥ v)) := by
              rw [smul_smul, mul_inv_cancel₀ hlam₁C_ne, one_smul]
          _ = lam₁C • (μ • v) := by rw [hv_eq]
          _ = (lam₁C * μ) • v := by rw [smul_smul]
      have hspec_A : lam₁C * μ ∈
          spectrum ℂ ((closedLoopAuxMatrix n aStar θstar).map Complex.ofRealHom) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hv_A⟩
      have hev_char : ((closedLoopAuxMatrix n aStar θstar).map Complex.ofRealHom).charpoly.eval
          (lam₁C * μ) = 0 :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec_A
      rw [Matrix.charpoly_map, charpoly_closedLoopAuxMatrix hn aStar (hcop θstar hθ),
        Polynomial.eval_map] at hev_char
      have hnorm_le := norm_le_underlineLambda_of_eval_eq_zero hev_char
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam₁_pos.le] at hnorm_le
      have hmul_lt : lam₁ * ‖μ‖ < lam₁ * 1 := by
        rw [mul_one]
        exact hnorm_le.trans_lt hlam₁_gt
      exact (mul_lt_mul_iff_right₀ hlam₁_pos).mp hmul_lt
    have hlocal : ∀ θstar ∈ Sbar, ∃ K : ℕ, 1 ≤ K ∧ ‖B θstar ^ K‖ < 1 := by
      intro θstar hθ
      obtain ⟨M, hM, γ, hγ, hmul⟩ :=
        Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp (hB_schur θstar hθ)
      have hpow_le : ∀ k : ℕ, ‖B θstar ^ k‖ ≤ M * γ ^ k := by
        intro k
        rw [Matrix.cstar_norm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (by have := hγ.1; positivity) fun x ↦ ?_
        have hact := Matrix.toEuclideanCLM_toLp (B θstar ^ k) x.ofLp
        rw [hact]
        exact hmul k x.ofLp
      have htend : Tendsto (fun k : ℕ ↦ M * γ ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul M
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
      refine ⟨K₀ + 1, by omega, (hpow_le (K₀ + 1)).trans_lt (hK₀ (K₀ + 1) (by omega))⟩
    choose K_of hK_pos hK_lt using fun p : Sbar ↦ hlocal p.1 p.2
    let U : Sbar → Set (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
      fun p ↦ {θstar | ‖B θstar ^ K_of p‖ < 1}
    have hopen_within : ∀ p : Sbar, ∃ V : Set (EuclideanSpace ℝ (Fin (2 * n + 1))),
        IsOpen V ∧ V ∩ Sbar = U p ∩ Sbar := by
      intro p
      have hcont_norm : ContinuousOn (fun θstar ↦ ‖B θstar ^ K_of p‖) Sbar :=
        (hB_pow_cont (K_of p)).norm
      have hopen_sub : IsOpen ((Sbar.domRestrict fun θstar ↦ ‖B θstar ^ K_of p‖) ⁻¹' Set.Iio 1) :=
        isOpen_Iio.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_norm)
      rw [isOpen_induced_iff] at hopen_sub
      obtain ⟨V, hV_open, hV_pre⟩ := hopen_sub
      refine ⟨V, hV_open, ?_⟩
      ext x
      constructor
      · rintro ⟨hxV, hxS⟩
        have hx' : (⟨x, hxS⟩ : Sbar) ∈ ((↑) : Sbar → EuclideanSpace ℝ (Fin (2 * n + 1))) ⁻¹' V :=
          hxV
        rw [hV_pre] at hx'
        exact ⟨hx', hxS⟩
      · rintro ⟨hxU, hxS⟩
        have hx' : (⟨x, hxS⟩ : Sbar) ∈
            (Sbar.domRestrict fun θstar ↦ ‖B θstar ^ K_of p‖) ⁻¹' Set.Iio 1 := hxU
        rw [← hV_pre] at hx'
        exact ⟨hx', hxS⟩
    choose V hV_open hV_eq using hopen_within
    have hcover : Sbar ⊆ ⋃ p : Sbar, V p := by
      intro θstar hθ
      rw [Set.mem_iUnion]
      refine ⟨⟨θstar, hθ⟩, ?_⟩
      have hmem : θstar ∈ U ⟨θstar, hθ⟩ ∩ Sbar := ⟨hK_lt ⟨θstar, hθ⟩, hθ⟩
      rw [← hV_eq ⟨θstar, hθ⟩] at hmem
      exact hmem.1
    obtain ⟨finCover, hfinCover⟩ := hCompBar.elim_finite_subcover V hV_open hcover
    let K_max : ℕ := max 1 (finCover.sup K_of)
    have hM_exists : ∀ r ≤ K_max, ∃ M_r ≥ 1, ∀ θstar ∈ Sbar, ‖B θstar ^ r‖ ≤ M_r := by
      intro r _
      obtain ⟨θ_r, -, hmax_r⟩ := hCompBar.exists_isMaxOn hNeBar (hB_pow_cont r).norm
      exact ⟨max 1 ‖B θ_r ^ r‖, le_max_left _ _, fun θstar hθ ↦
        (hmax_r hθ).trans (le_max_right _ _)⟩
    choose M_of hM_ge hM_le using hM_exists
    let C₀ : ℝ := max 1 ((Finset.range (K_max + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos K_max)⟩
      (fun r ↦ if hr : r ≤ K_max then M_of r hr else 1))
    have hC₀_ge_one : 1 ≤ C₀ := le_max_left _ _
    have hB_unif : ∀ θstar ∈ Sbar, ∀ k : ℕ, ‖B θstar ^ k‖ ≤ C₀ := by
      intro θstar hθ k
      have hmem_union := hfinCover hθ
      rw [Set.mem_iUnion₂] at hmem_union
      obtain ⟨p, hp_fin, hp_V⟩ := hmem_union
      have hp_U : ‖B θstar ^ K_of p‖ < 1 := by
        have hm : θstar ∈ V p ∩ Sbar := ⟨hp_V, hθ⟩
        rw [hV_eq p] at hm
        exact hm.1
      have hKp_pos : 0 < K_of p := hK_pos p
      have hKp_le : K_of p ≤ K_max :=
        (Finset.le_sup hp_fin).trans (le_max_right _ _)
      let q := k / K_of p
      let r := k % K_of p
      have hr_lt : r < K_of p := Nat.mod_lt k hKp_pos
      have hr_le : r ≤ K_max := hr_lt.le.trans hKp_le
      have hk_eq : k = K_of p * q + r := (Nat.div_add_mod k (K_of p)).symm
      have hpow_split : B θstar ^ k = (B θstar ^ K_of p) ^ q * B θstar ^ r := by
        rw [hk_eq, pow_add, pow_mul]
      have hMr_le : M_of r hr_le ≤ C₀ := by
        have hmem_range : r ∈ Finset.range (K_max + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)
        have hsup := Finset.le_sup'
          (fun m ↦ if hm : m ≤ K_max then M_of m hm else 1) hmem_range
        simp only [hr_le, ↓reduceDIte] at hsup
        exact hsup.trans (le_max_right _ _)
      calc ‖B θstar ^ k‖
          = ‖(B θstar ^ K_of p) ^ q * B θstar ^ r‖ := by rw [hpow_split]
        _ ≤ ‖(B θstar ^ K_of p) ^ q‖ * ‖B θstar ^ r‖ := norm_mul_le _ _
        _ ≤ ‖B θstar ^ K_of p‖ ^ q * ‖B θstar ^ r‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le _ q) (norm_nonneg _)
        _ ≤ 1 * M_of r hr_le :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hp_U.le) (hM_le r hr_le θstar hθ)
              (norm_nonneg _) zero_le_one
        _ = M_of r hr_le := one_mul _
        _ ≤ C₀ := hMr_le
    refine ⟨C₀ + 1, by linarith, fun θstar hθ k ↦ ?_⟩
    have hB_pow : B θstar ^ k = (lam₁⁻¹) ^ k • closedLoopAuxMatrix n aStar θstar ^ k := by
      dsimp only [B]
      rw [smul_pow]
    have hA_eq : closedLoopAuxMatrix n aStar θstar ^ k = lam₁ ^ k • B θstar ^ k := by
      rw [hB_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hlam₁_pos.ne', one_pow, one_smul]
    rw [hA_eq, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam₁_pos.le k)]
    calc lam₁ ^ k * ‖B θstar ^ k‖
        ≤ lam₁ ^ k * C₀ :=
          mul_le_mul_of_nonneg_left (hB_unif θstar hθ k) (pow_nonneg hlam₁_pos.le k)
      _ ≤ (C₀ + 1) * lam₁ ^ k := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (pow_nonneg hlam₁_pos.le k)
  · refine ⟨2, one_lt_two, fun θstar hθ _ ↦ ?_⟩
    exfalso
    obtain ⟨θ, hθS, _⟩ := hθ
    exact hNe ⟨θ, hθS⟩

end UniformBounds

end Papers.arxiv_2508_12225
