
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacheng Shi, Daniel Zelazo, "Extending the
   Leader-First Follower Structure for Bearing-only Formation Control on Directed Graphs",
   arXiv:2501.12355, https://arxiv.org/abs/2501.12355, DOI:
   https://doi.org/10.1109/TCNS.2025.3626655. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2501_12355.OneToManyEquilibria

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Lyapunov Stability and Instability for 1-to-Many Bearing-Only Formation Control

This module formalizes the dynamical stability and instability analysis for the 1-to-many directed
star topology (`n - 1` stationary leaders and one follower `n - 1`) in Section 3.1 of Shi and
Zelazo (`arXiv:2501.12355v3`), proved under standard Lean axioms:

1. **Lyapunov function, state matrix, and derivative identity**:
   the follower configuration embedding `oneToManyConfig`, the weighted and unweighted 1-to-many
   state matrices `weightedOneToManyStateMatrix` and `oneToManyStateMatrix`, the quadratic Lyapunov
   function `oneToManyLyapunov`, the collision-free trajectory predicate `IsOneToManyTrajectory`,
   the exact quadratic dissipation identity `inner_bofcAgentVel_oneToMany_eq`, and the Lyapunov
   time derivative `hasDerivAt_oneToManyLyapunov`.
2. **Positivity across parallel and non-parallel regimes and Lyapunov monotonicity**:
   positive definiteness `oneToManyStateMatrix_posDef` in the non-parallel regime and kernel
   avoidance `not_mem_ker_of_all_parallel` in the collinear regime, strict quadratic dissipation
   `dotProduct_oneToManyStateMatrix_mulVec_pos` for every collision-free non-equilibrium state,
   and Lyapunov non-increase `oneToManyLyapunov_antitone`.
3. **Exponential stability and repaired Weyl rate monotonicity (Theorem 1 and Corollary 1)**:
   uniform quadratic coercivity `exists_pos_mul_norm_sq_le_oneToManyStateMatrix` on closed balls,
   ball-uniform semi-global exponential convergence `oneToMany_semiGlobal_ball_exp_stability`,
   trajectory-wise `oneToMany_semiGlobal_exp_stability`, uniform local exponential convergence with
   automatic collision avoidance `oneToMany_local_exp_stability`, follower speed bound
   `norm_bofcAgentVel_oneToManyGraph_le` explaining why a single global rate across all `p_n(0)`
   fails, and non-strict monotone growth (`≤`) of the minimum eigenvalue when adding leaders
   (`minEigenvalue_weightedOneToManyStateMatrix_mono`, `minEigenvalue_oneToManyTargetMatrix_le_add`;
   strict inequality fails for repeated minimum eigenvalues as shown in `ExamplesAndErrata.lean`).
4. **Instability of the anti-target equilibrium (Lemma 6, `tex/special-1-to-many.tex:8-14`)**:
   sign-reversed Lyapunov derivative `hasDerivAt_oneToManyLyapunov_unstable`, radial non-decrease
   `oneToManyLyapunov_unstable_monotone`, and finite-time exit from small neighborhoods via
   exponential divergence `oneToManyUnstableEquilibrium_instability`.

## Main declarations

- `Papers.arxiv_2501_12355.oneToManyConfig`,
  `Papers.arxiv_2501_12355.weightedOneToManyStateMatrix`,
  `Papers.arxiv_2501_12355.oneToManyStateMatrix`,
  `Papers.arxiv_2501_12355.oneToManyLyapunov`,
  `Papers.arxiv_2501_12355.IsOneToManyTrajectory`
- `Papers.arxiv_2501_12355.inner_bofcAgentVel_oneToMany_eq`,
  `Papers.arxiv_2501_12355.hasDerivAt_oneToManyLyapunov`
- `Papers.arxiv_2501_12355.oneToManyStateMatrix_posDef`,
  `Papers.arxiv_2501_12355.dotProduct_oneToManyStateMatrix_mulVec_pos`,
  `Papers.arxiv_2501_12355.oneToManyLyapunov_antitone`
- `Papers.arxiv_2501_12355.oneToMany_semiGlobal_ball_exp_stability`,
  `Papers.arxiv_2501_12355.oneToMany_semiGlobal_exp_stability`,
  `Papers.arxiv_2501_12355.oneToMany_local_exp_stability`,
  `Papers.arxiv_2501_12355.norm_bofcAgentVel_oneToManyGraph_le`,
  `Papers.arxiv_2501_12355.minEigenvalue_weightedOneToManyStateMatrix_mono`,
  `Papers.arxiv_2501_12355.minEigenvalue_oneToManyTargetMatrix_le_add`
- `Papers.arxiv_2501_12355.hasDerivAt_oneToManyLyapunov_unstable`,
  `Papers.arxiv_2501_12355.oneToManyUnstableEquilibrium_instability`

## Source correspondence

- `tex/one-to-many.tex` and `tex/special-1-to-many.tex` (`arXiv:2501.12355v3`, Section 3.1):
  - Theorem 1 (`tex/one-to-many.tex:306-310`): `oneToManyLyapunov`, `oneToManyStateMatrix`,
    `inner_bofcAgentVel_oneToMany_eq`, `hasDerivAt_oneToManyLyapunov`,
    `oneToManyStateMatrix_eq_smul_of_all_parallel`, `not_mem_ker_of_all_parallel`,
    `oneToManyStateMatrix_posDef`, `dotProduct_oneToManyStateMatrix_mulVec_pos`,
    `oneToManyLyapunov_antitone`, `oneToMany_semiGlobal_ball_exp_stability`,
    `oneToMany_semiGlobal_exp_stability`, `oneToMany_local_exp_stability`,
    `norm_bofcAgentVel_oneToManyGraph_le`.
  - Corollary 1 (`tex/one-to-many.tex:384-386`, repaired to non-strict monotonicity `≤`):
    `minEigenvalue_weightedOneToManyStateMatrix_mono`,
    `minEigenvalue_oneToManyTargetMatrix_le_add`.
  - Lemma 6 (`tex/special-1-to-many.tex:8-14`): `hasDerivAt_oneToManyLyapunov_unstable`,
    `oneToManyLyapunov_unstable_monotone`, `oneToManyUnstableEquilibrium_instability`.
-/

public section

namespace Papers.arxiv_2501_12355

open scoped InnerProductSpace RealInnerProductSpace Matrix

section LyapunovAndStateMatrix

/-- Full `n`-agent configuration formed by stationary leader positions `pLead` and follower
position `x` at index `n - 1`. -/
@[expose] def oneToManyConfig {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ if hi : i.val < n - 1 then pLead ⟨i, hi⟩ else x

theorem oneToManyConfig_def {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    oneToManyConfig pLead x = fun i ↦ if hi : i.val < n - 1 then pLead ⟨i, hi⟩ else x := rfl

@[simp, grind =]
theorem oneToManyConfig_leader {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : LeaderIdx n) :
    oneToManyConfig pLead x j.1 = pLead j :=
  dite_eq_left j.2

@[simp, grind =]
theorem oneToManyConfig_follower {n d : ℕ} (hn : 1 ≤ n)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    oneToManyConfig pLead x (oneToManyFollower hn) = x :=
  dite_eq_right (by rw [oneToManyFollower_def, Fin.val_mk]; omega)

theorem oneToManyConfig_eq_update {n d : ℕ} (hn : 1 ≤ n)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pLeadFull : Fin n → EuclideanSpace ℝ (Fin d)}
    (hlead : ∀ j : LeaderIdx n, pLeadFull j.1 = pLead j)
    (x : EuclideanSpace ℝ (Fin d)) :
    Function.update pLeadFull (oneToManyFollower hn) x = oneToManyConfig pLead x := by
  funext i
  by_cases hi : i.val < n - 1
  · have hne : i ≠ oneToManyFollower hn := by
      intro heq
      have := congrArg Fin.val heq
      simp only [oneToManyFollower_def] at this
      omega
    rw [Function.update_of_ne hne, oneToManyConfig_leader pLead x ⟨i, hi⟩, hlead ⟨i, hi⟩]
  · have heq : i = oneToManyFollower hn :=
      Fin.ext (by simp only [oneToManyFollower_def]; omega)
    subst heq
    rw [Function.update_self, oneToManyConfig_follower]

/-- Weighted sum of orthogonal bearing projection matrices over a subset `s` of leaders. -/
@[expose] noncomputable def weightedOneToManyStateMatrix {n d : ℕ} (s : Finset (LeaderIdx n))
    (w : LeaderIdx n → ℝ) (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ s, w j • projMatrix (pLead j - x)

theorem weightedOneToManyStateMatrix_def {n d : ℕ} (s : Finset (LeaderIdx n))
    (w : LeaderIdx n → ℝ) (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedOneToManyStateMatrix s w pLead x = ∑ j ∈ s, w j • projMatrix (pLead j - x) := rfl

theorem weightedOneToManyStateMatrix_isSymm {n d : ℕ} (s : Finset (LeaderIdx n))
    (w : LeaderIdx n → ℝ) (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (weightedOneToManyStateMatrix s w pLead x).IsSymm := by
  rw [weightedOneToManyStateMatrix_def]
  refine Finset.sum_induction _ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.IsSymm)
    (fun A B hA hB ↦ hA.add hB) Matrix.isSymm_zero fun j _ ↦ ?_
  exact (projMatrix_isSymm (pLead j - x)).smul (w j)

theorem weightedOneToManyStateMatrix_isHermitian {n d : ℕ} (s : Finset (LeaderIdx n))
    (w : LeaderIdx n → ℝ) (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (weightedOneToManyStateMatrix s w pLead x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (weightedOneToManyStateMatrix_isSymm s w pLead x)

theorem weightedOneToManyStateMatrix_posSemidef {n d : ℕ} (s : Finset (LeaderIdx n))
    {w : LeaderIdx n → ℝ} (hw : ∀ j ∈ s, 0 ≤ w j)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (weightedOneToManyStateMatrix s w pLead x).PosSemidef := by
  rw [weightedOneToManyStateMatrix_def]
  exact posSemidef_sum_projMatrix s hw (fun j ↦ pLead j - x)

/-- Time-varying state matrix `M(x) = \sum_{j < n - 1} ‖p_j - p^*‖⁻¹ P_{p_j - x}` governing the
Lyapunov derivative (`tex/one-to-many.tex:314-321, 346-351`) of the 1-to-many BOFC system. -/
@[expose] noncomputable def oneToManyStateMatrix {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : LeaderIdx n, ‖pLead j - pStar‖⁻¹ • projMatrix (pLead j - x)

theorem oneToManyStateMatrix_def {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    oneToManyStateMatrix pLead pStar x =
      ∑ j : LeaderIdx n, ‖pLead j - pStar‖⁻¹ • projMatrix (pLead j - x) := rfl

theorem oneToManyStateMatrix_eq_weighted {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    oneToManyStateMatrix pLead pStar x =
      weightedOneToManyStateMatrix Finset.univ (fun j ↦ ‖pLead j - pStar‖⁻¹) pLead x := rfl

theorem oneToManyStateMatrix_isSymm {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    (oneToManyStateMatrix pLead pStar x).IsSymm :=
  weightedOneToManyStateMatrix_isSymm Finset.univ (fun j ↦ ‖pLead j - pStar‖⁻¹) pLead x

theorem oneToManyStateMatrix_isHermitian {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    (oneToManyStateMatrix pLead pStar x).IsHermitian :=
  weightedOneToManyStateMatrix_isHermitian Finset.univ (fun j ↦ ‖pLead j - pStar‖⁻¹) pLead x

theorem oneToManyStateMatrix_posSemidef {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    (oneToManyStateMatrix pLead pStar x).PosSemidef :=
  weightedOneToManyStateMatrix_posSemidef Finset.univ
    (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) pLead x

theorem dotProduct_oneToManyStateMatrix_mulVec {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar x v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar x *ᵥ v.ofLp) =
      ∑ j : LeaderIdx n, ‖pLead j - pStar‖⁻¹ * ‖projOp (pLead j - x) v‖ ^ 2 := by
  rw [oneToManyStateMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_projMatrix_mulVec_eq_norm_sq]

private lemma continuousAt_finset_sum_fun {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuousAt_oneToManyStateMatrix {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : LeaderIdx n, x ≠ pLead j) :
    ContinuousAt (oneToManyStateMatrix pLead pStar) x := by
  let : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedSpace
  refine continuousAt_finset_sum_fun Finset.univ
    (fun j y ↦ ‖pLead j - pStar‖⁻¹ • projMatrix (pLead j - y)) fun j _ ↦ ?_
  have hsub : ContinuousAt (fun y ↦ pLead j - y) x :=
    continuousAt_const.sub continuousAt_id
  have hne : pLead j - x ≠ 0 := sub_ne_zero.mpr (hx j).symm
  exact (continuous_const_smul ‖pLead j - pStar‖⁻¹).continuousAt.comp
    ((continuousAt_projMatrix hne).comp hsub)

/-- Quadratic Lyapunov function `V(x) = (1 / 2) ‖x - p^*‖^2` for the 1-to-many follower. -/
@[expose] noncomputable def oneToManyLyapunov {d : ℕ}
    (pStar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - pStar‖ ^ 2

theorem oneToManyLyapunov_def {d : ℕ}
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    oneToManyLyapunov pStar x = (1 / 2 : ℝ) * ‖x - pStar‖ ^ 2 := rfl

@[simp, grind =]
theorem oneToManyLyapunov_apply {d : ℕ}
    (pStar x : EuclideanSpace ℝ (Fin d)) :
    oneToManyLyapunov pStar x = (1 / 2 : ℝ) * ‖x - pStar‖ ^ 2 := rfl

theorem oneToManyLyapunov_self {d : ℕ} (pStar : EuclideanSpace ℝ (Fin d)) :
    oneToManyLyapunov pStar pStar = 0 := by
  simp

theorem oneToManyLyapunov_nonneg {d : ℕ} (pStar x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ oneToManyLyapunov pStar x := by
  rw [oneToManyLyapunov_def]
  positivity

theorem oneToManyLyapunov_eq_zero_iff {d : ℕ} {pStar x : EuclideanSpace ℝ (Fin d)} :
    oneToManyLyapunov pStar x = 0 ↔ x = pStar := by
  rw [oneToManyLyapunov_def, mul_eq_zero]
  norm_num [sub_eq_zero]

theorem oneToManyLyapunov_pos_iff {d : ℕ} {pStar x : EuclideanSpace ℝ (Fin d)} :
    0 < oneToManyLyapunov pStar x ↔ x ≠ pStar := by
  rw [lt_iff_le_and_ne, and_iff_right (oneToManyLyapunov_nonneg pStar x), ne_comm]
  exact not_congr oneToManyLyapunov_eq_zero_iff

theorem oneToManyLyapunov_le_iff_norm_le {d : ℕ} {pStar x y : EuclideanSpace ℝ (Fin d)} :
    oneToManyLyapunov pStar x ≤ oneToManyLyapunov pStar y ↔ ‖x - pStar‖ ≤ ‖y - pStar‖ := by
  rw [oneToManyLyapunov_def, oneToManyLyapunov_def,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2),
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem hasDerivAt_oneToManyLyapunov_comp {d : ℕ} (pStar : EuclideanSpace ℝ (Fin d))
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p_n v t) :
    HasDerivAt (fun s ↦ oneToManyLyapunov pStar (p_n s)) ⟪p_n t - pStar, v⟫_ℝ t := by
  have hsq : HasDerivAt (fun s ↦ ‖p_n s - pStar‖ ^ 2) (2 * ⟪p_n t - pStar, v⟫_ℝ) t :=
    (hp.sub_const pStar).norm_sq
  exact (hsq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- A collision-free solution `p_n : [0, ∞) → ℝ^d` of the 1-to-many follower BOFC ODE with
stationary leaders at `pLead`. -/
@[expose] def IsOneToManyTrajectory {n d : ℕ} (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (p_n : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    HasDerivAt p_n
      (bofcAgentVel (oneToManyGraph n) gDes
        (oneToManyConfig pLead (p_n t)) (oneToManyFollower hn)) t) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ j : LeaderIdx n, p_n t ≠ pLead j)

theorem isOneToManyTrajectory_def {n d : ℕ} (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (p_n : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsOneToManyTrajectory hn gDes pLead p_n =
      ((∀ t : ℝ, 0 ≤ t →
        HasDerivAt p_n
          (bofcAgentVel (oneToManyGraph n) gDes
            (oneToManyConfig pLead (p_n t)) (oneToManyFollower hn)) t) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ j : LeaderIdx n, p_n t ≠ pLead j)) := rfl

@[grind =]
theorem isOneToManyTrajectory_iff {n d : ℕ} {hn : 1 ≤ n}
    {gDes : BearingVector (oneToManyGraph n) d}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsOneToManyTrajectory hn gDes pLead p_n ↔
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt p_n
          (bofcAgentVel (oneToManyGraph n) gDes
            (oneToManyConfig pLead (p_n t)) (oneToManyFollower hn)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ j : LeaderIdx n, p_n t ≠ pLead j) := .rfl

theorem IsOneToManyTrajectory.hasDerivAt {n d : ℕ} {hn : 1 ≤ n}
    {gDes : BearingVector (oneToManyGraph n) d}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (htraj : IsOneToManyTrajectory hn gDes pLead p_n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt p_n
      (bofcAgentVel (oneToManyGraph n) gDes
        (oneToManyConfig pLead (p_n t)) (oneToManyFollower hn)) t :=
  htraj.1 t ht

theorem IsOneToManyTrajectory.ne_leader {n d : ℕ} {hn : 1 ≤ n}
    {gDes : BearingVector (oneToManyGraph n) d}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (htraj : IsOneToManyTrajectory hn gDes pLead p_n) {t : ℝ} (ht : 0 ≤ t) (j : LeaderIdx n) :
    p_n t ≠ pLead j :=
  htraj.2 t ht j

theorem IsOneToManyTrajectory.of_update {n d : ℕ} {hn : 1 ≤ n}
    {gDes : BearingVector (oneToManyGraph n) d}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pLeadFull : Fin n → EuclideanSpace ℝ (Fin d)}
    (hlead : ∀ j : LeaderIdx n, pLeadFull j.1 = pLead j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (hode : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt p_n
        (bofcAgentVel (oneToManyGraph n) gDes
          (Function.update pLeadFull (oneToManyFollower hn) (p_n t))
          (oneToManyFollower hn)) t)
    (hcoll : ∀ t : ℝ, 0 ≤ t → ∀ j : LeaderIdx n, p_n t ≠ pLead j) :
    IsOneToManyTrajectory hn gDes pLead p_n := by
  refine ⟨fun t ht ↦ ?_, hcoll⟩
  rw [← oneToManyConfig_eq_update hn hlead (p_n t)]
  exact hode t ht

/-- Exact quadratic identity (`tex/one-to-many.tex:314-321, 346-351`) for the inner product of
the follower error `x - p^*` with the 1-to-many BOFC velocity field. -/
theorem inner_bofcAgentVel_oneToMany_eq {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead,
      bofcAgentVel (oneToManyGraph n) gDes
        (oneToManyConfig pLead x)
        (oneToManyFollower (by have := hasp.three_le; omega))⟫_ℝ =
      - ((x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ⬝ᵥ
          (oneToManyStateMatrix pLead
              (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x *ᵥ
            (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp)) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  have hpStar : pStar = p (oneToManyFollower hn) :=
    oneToManyEquilibriumPos_eq_of_realizes hasp hbp hlead
  have hterm : ∀ j : LeaderIdx n,
      projOp (pLead j - x) (gDes (oneToManyFollowerEdge hn j)) =
        ‖pLead j - pStar‖⁻¹ • projOp (pLead j - x) (x - pStar) := fun j ↦ by
    have hgb : gDes (oneToManyFollowerEdge hn j) =
        bearingVec (p (oneToManyFollower hn)) (p j.1) := by
      rw [← hbp]
      rfl
    have hgf : gDes (oneToManyFollowerEdge hn j) =
        ‖pLead j - pStar‖⁻¹ • (pLead j - pStar) := by
      rw [hgb, bearingVec_def, unitVec_def, ← hpStar, hlead j]
    have hsplit : pLead j - pStar = (pLead j - x) + (x - pStar) := by abel
    rw [hgf, map_smul, hsplit, map_add, projOp_self, zero_add]
  rw [bofcAgentVel_oneToManyGraph_follower hn]
  simp only [oneToManyConfig_leader, oneToManyConfig_follower, hterm]
  rw [inner_neg_right, inner_sum, dotProduct_oneToManyStateMatrix_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, ← dotProduct_projMatrix_mulVec_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, projOp_def,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- Time derivative `\dot V(p_n(t)) = -(p_n(t) - p^*)^T M(p_n(t)) (p_n(t) - p^*)` along any
solution of the 1-to-many follower ODE (`tex/one-to-many.tex:314-321, 346-351`). -/
theorem hasDerivAt_oneToManyLyapunov {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hode : HasDerivAt p_n
      (bofcAgentVel (oneToManyGraph n) gDes
        (oneToManyConfig pLead (p_n t))
        (oneToManyFollower (by have := hasp.three_le; omega))) t) :
    HasDerivAt
      (fun s ↦ oneToManyLyapunov
        (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) (p_n s))
      (- ((p_n t - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ⬝ᵥ
          (oneToManyStateMatrix pLead
              (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) (p_n t) *ᵥ
            (p_n t -
              oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp))) t := by
  rw [← inner_bofcAgentVel_oneToMany_eq hasp hbp hlead (p_n t)]
  exact hasDerivAt_oneToManyLyapunov_comp _ hode

end LyapunovAndStateMatrix

section PositivityAndMonotonicity

private lemma leader_ne_equilibriumPos {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j) (j : LeaderIdx n) :
    pLead j ≠ oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  rw [oneToManyEquilibriumPos_eq_of_realizes hasp hbp hlead, ← hlead j]
  exact (hp (oneToManyFollowerEdge hn j).2).symm

private lemma areNonParallel_leader_sub_equilibrium {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {i j : LeaderIdx n} (hij : i ≠ j) :
    AreNonParallel
      (pLead i - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead)
      (pLead j - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  have hpStar : oneToManyEquilibriumPos hn gDes pLead = p (oneToManyFollower hn) :=
    oneToManyEquilibriumPos_eq_of_realizes hasp hbp hlead
  have hnp : AreNonParallel
      (gDes (oneToManyFollowerEdge hn i)) (gDes (oneToManyFollowerEdge hn j)) :=
    hasp.areNonParallel_bearing hij
  have hdi : 0 < ‖pLead i - oneToManyEquilibriumPos hn gDes pLead‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead i))
  have hdj : 0 < ‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead j))
  have hgbi : gDes (oneToManyFollowerEdge hn i) =
      bearingVec (p (oneToManyFollower hn)) (p i.1) := by
    rw [← hbp]
    rfl
  have hgbj : gDes (oneToManyFollowerEdge hn j) =
      bearingVec (p (oneToManyFollower hn)) (p j.1) := by
    rw [← hbp]
    rfl
  have hgi : pLead i - oneToManyEquilibriumPos hn gDes pLead =
      ‖pLead i - oneToManyEquilibriumPos hn gDes pLead‖ •
        gDes (oneToManyFollowerEdge hn i) := by
    rw [hgbi, bearingVec_def, hpStar, hlead i, smul_norm_unitVec]
  have hgj : pLead j - oneToManyEquilibriumPos hn gDes pLead =
      ‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖ •
        gDes (oneToManyFollowerEdge hn j) := by
    rw [hgbj, bearingVec_def, hpStar, hlead j, smul_norm_unitVec]
  rw [areNonParallel_iff] at hnp ⊢
  refine ⟨sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead i),
    sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead j), fun c heq ↦ ?_⟩
  rw [hgi, hgj] at heq
  refine hnp.2.2
    (‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖⁻¹ *
      (c * ‖pLead i - oneToManyEquilibriumPos hn gDes pLead‖)) ?_
  calc gDes (oneToManyFollowerEdge hn j)
      = ‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖⁻¹ •
          (‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖ •
            gDes (oneToManyFollowerEdge hn j)) := by
        rw [smul_smul, inv_mul_cancel₀ hdj.ne', one_smul]
    _ = ‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖⁻¹ •
          (c •
            (‖pLead i - oneToManyEquilibriumPos hn gDes pLead‖ •
              gDes (oneToManyFollowerEdge hn i))) := by
        rw [heq]
    _ = (‖pLead j - oneToManyEquilibriumPos hn gDes pLead‖⁻¹ *
          (c * ‖pLead i - oneToManyEquilibriumPos hn gDes pLead‖)) •
          gDes (oneToManyFollowerEdge hn i) := by
        rw [smul_smul, smul_smul, mul_assoc]

/-- **Non-parallel regime**: when `x` is not collinear with all leaders (i.e., two relative
displacements `pLead i - x` and `pLead j - x` are non-parallel),
`oneToManyStateMatrix pLead pStar x` is positive definite and has strictly positive minimum
eigenvalue. -/
theorem oneToManyStateMatrix_posDef {n d : ℕ}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hpStar : ∀ j : LeaderIdx n, pLead j ≠ pStar)
    {x : EuclideanSpace ℝ (Fin d)}
    (hnp : ∃ i j : LeaderIdx n, AreNonParallel (pLead i - x) (pLead j - x)) :
    (oneToManyStateMatrix pLead pStar x).PosDef := by
  obtain ⟨i, j, hij⟩ := hnp
  rw [oneToManyStateMatrix_def]
  refine posDef_sum_projMatrix_of_exists_areNonParallel Finset.univ
    (fun k _ ↦ inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hpStar k))))
    (fun k ↦ pLead k - x) ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij⟩

theorem oneToManyStateMatrix_minEigenvalue_pos {n d : ℕ} [NeZero d]
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hpStar : ∀ j : LeaderIdx n, pLead j ≠ pStar)
    {x : EuclideanSpace ℝ (Fin d)}
    (hnp : ∃ i j : LeaderIdx n, AreNonParallel (pLead i - x) (pLead j - x)) :
    0 < minEigenvalue (oneToManyStateMatrix_isHermitian pLead pStar x) :=
  (minEigenvalue_pos_iff_posDef _).mpr (oneToManyStateMatrix_posDef hpStar hnp)

/-- **Collinear regime, matrix collapse**: if all collision-free displacements `pLead j - x`
are parallel to `pLead j₀ - x`, then `M(x) = (\sum_j ‖p_j - p^*‖⁻¹) P_{p_{j₀} - x}`. -/
theorem oneToManyStateMatrix_eq_smul_of_all_parallel {n d : ℕ}
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (pStar : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : LeaderIdx n, x ≠ pLead j)
    (j₀ : LeaderIdx n)
    (hpar : ∀ j : LeaderIdx n, ¬ AreNonParallel (pLead j₀ - x) (pLead j - x)) :
    oneToManyStateMatrix pLead pStar x =
      (∑ j : LeaderIdx n, ‖pLead j - pStar‖⁻¹) • projMatrix (pLead j₀ - x) := by
  have hproj_eq : ∀ j : LeaderIdx n, projMatrix (pLead j - x) = projMatrix (pLead j₀ - x) := by
    intro j
    have h0 : pLead j₀ - x ≠ 0 := sub_ne_zero.mpr (hx j₀).symm
    have hj : pLead j - x ≠ 0 := sub_ne_zero.mpr (hx j).symm
    have hnot := hpar j
    rw [areNonParallel_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc⟩ := hnot h0 hj
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hj hc
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · have hpos' : 0 < -c := neg_pos.mpr hneg
      have hneg_vec : pLead j - x = (-c) • (-(pLead j₀ - x)) := by
        rw [hc, neg_smul, smul_neg, neg_neg]
      rw [hneg_vec, projMatrix_smul_pos hpos', projMatrix_neg]
    · rw [hc, projMatrix_smul_pos hpos]
  rw [oneToManyStateMatrix_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hproj_eq j]

/-- **Collinear regime, kernel avoidance**: under Assumption 1, if `x ≠ p^*` is collinear
with all leaders, then `x - p^*` is not parallel to `pLead j₀ - x` and therefore lies outside
`\ker M(x) = \mathrm{span}\{pLead j₀ - x\}`. -/
theorem not_mem_ker_of_all_parallel {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : LeaderIdx n, x ≠ pLead j)
    (hx_ne : x ≠ oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead)
    (j₀ : LeaderIdx n)
    (hpar : ∀ j : LeaderIdx n, ¬ AreNonParallel (pLead j₀ - x) (pLead j - x)) :
    oneToManyStateMatrix pLead
        (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x *ᵥ
      (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ≠ 0 := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  intro hker
  rw [oneToManyStateMatrix_eq_smul_of_all_parallel pLead pStar hx j₀ hpar,
    Matrix.smul_mulVec, smul_eq_zero] at hker
  have hsum_pos : 0 < ∑ j : LeaderIdx n, ‖pLead j - pStar‖⁻¹ :=
    Finset.sum_pos
      (fun j _ ↦ inv_pos.mpr
        (norm_pos_iff.mpr (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead j))))
      ⟨j₀, Finset.mem_univ _⟩
  have hproj0 : projMatrix (pLead j₀ - x) *ᵥ (x - pStar).ofLp = 0 :=
    hker.resolve_left hsum_pos.ne'
  obtain ⟨c₀, hc₀⟩ := projMatrix_mulVec_eq_zero_iff.mp hproj0
  have hdiff_ne : x - pStar ≠ 0 := sub_ne_zero.mpr hx_ne
  have hc₀_ne : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc₀
    exact hdiff_ne hc₀
  have hcol_all : ∀ j : LeaderIdx n, ∃ α : ℝ, pLead j - pStar = α • (x - pStar) := by
    intro j
    have h0 : pLead j₀ - x ≠ 0 := sub_ne_zero.mpr (hx j₀).symm
    have hj : pLead j - x ≠ 0 := sub_ne_zero.mpr (hx j).symm
    have hnot := hpar j
    rw [areNonParallel_iff] at hnot
    push Not at hnot
    obtain ⟨β, hβ⟩ := hnot h0 hj
    refine ⟨β * c₀⁻¹ + 1, ?_⟩
    calc pLead j - pStar
        = (pLead j - x) + (x - pStar) := by abel
      _ = β • (pLead j₀ - x) + (x - pStar) := by rw [hβ]
      _ = β • (c₀⁻¹ • (x - pStar)) + (1 : ℝ) • (x - pStar) := by
          rw [hc₀, inv_smul_smul₀ hc₀_ne, one_smul]
      _ = (β * c₀⁻¹ + 1) • (x - pStar) := by rw [smul_smul, add_smul]
  let i₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  let i₁ : LeaderIdx n := ⟨⟨1, by omega⟩, by dsimp; omega⟩
  have hnp : AreNonParallel (pLead i₀ - pStar) (pLead i₁ - pStar) := by
    refine areNonParallel_leader_sub_equilibrium hasp hp hbp hlead fun heq ↦ ?_
    have := congrArg (fun z : LeaderIdx n ↦ z.1.1) heq
    dsimp only [i₀, i₁] at this
    omega
  obtain ⟨α₀, hα₀⟩ := hcol_all i₀
  obtain ⟨α₁, hα₁⟩ := hcol_all i₁
  have hα₀_ne : α₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hα₀
    exact hnp.1 hα₀
  exact hnp.2.2 (α₁ * α₀⁻¹)
    (by rw [hα₀, hα₁, smul_smul, mul_assoc, inv_mul_cancel₀ hα₀_ne, mul_one])

/-- Strict quadratic dissipation `(x - p^*)^T M(x) (x - p^*) > 0` for every collision-free
non-equilibrium state `x ≠ p^*` across both collinear and non-parallel regimes. -/
theorem dotProduct_oneToManyStateMatrix_mulVec_pos {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : LeaderIdx n, x ≠ pLead j)
    (hx_ne : x ≠ oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) :
    0 < (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ⬝ᵥ
      (oneToManyStateMatrix pLead
          (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x *ᵥ
        (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp) := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  let j₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  by_cases hcase : ∀ j : LeaderIdx n, ¬ AreNonParallel (pLead j₀ - x) (pLead j - x)
  · have hker := not_mem_ker_of_all_parallel hasp hp hbp hlead hx hx_ne j₀ hcase
    have hpsd := oneToManyStateMatrix_posSemidef pLead pStar x
    refine lt_of_le_of_ne ?_ fun heq ↦ hker ?_
    · simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (x - pStar).ofLp
    · rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial]
      exact heq.symm
  · push Not at hcase
    obtain ⟨j₁, hj₁⟩ := hcase
    have hpd := oneToManyStateMatrix_posDef (pStar := pStar)
      (leader_ne_equilibriumPos hasp hp hbp hlead) ⟨j₀, j₁, hj₁⟩
    have hv_ne : (x - pStar).ofLp ≠ 0 := by
      intro h0
      exact hx_ne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hv_ne

/-- Non-increase of the Lyapunov function `V(p_n(t))` along any 1-to-many trajectory. -/
theorem oneToManyLyapunov_antitone {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (hode : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt p_n
        (bofcAgentVel (oneToManyGraph n) gDes
          (oneToManyConfig pLead (p_n t))
          (oneToManyFollower (by have := hasp.three_le; omega))) t) :
    AntitoneOn
      (fun t ↦ oneToManyLyapunov
        (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) (p_n t))
      (Set.Ici (0 : ℝ)) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  let V : ℝ → ℝ := fun t ↦ oneToManyLyapunov pStar (p_n t)
  let V' : ℝ → ℝ := fun t ↦
    - ((p_n t - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar (p_n t) *ᵥ (p_n t - pStar).ofLp))
  intro a ha b _ hab
  have hderiv : ∀ s ∈ Set.Ici a, HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_oneToManyLyapunov hasp hbp hlead (hode s (ha.trans hs))
  have hle : ∀ s ∈ Set.Ici a, V' s ≤ -(0 : ℝ) * V s := by
    intro s _
    dsimp only [V']
    rw [neg_zero, zero_mul, neg_nonpos]
    simpa only [star_trivial] using
      (oneToManyStateMatrix_posSemidef pLead pStar (p_n s)).dotProduct_mulVec_nonneg
        (p_n s - pStar).ofLp
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hderiv hle hab
  change V b ≤ V a
  simpa only [sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one] using hgron

theorem norm_sub_equilibrium_le_initial {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (hode : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt p_n
        (bofcAgentVel (oneToManyGraph n) gDes
          (oneToManyConfig pLead (p_n t))
          (oneToManyFollower (by have := hasp.three_le; omega))) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖p_n t - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ ≤
      ‖p_n 0 - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ :=
  oneToManyLyapunov_le_iff_norm_le.mp
    (oneToManyLyapunov_antitone hasp hbp hlead hode (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht)

end PositivityAndMonotonicity

section ExponentialStabilityAndWeyl

private lemma exists_closedBall_posDef_oneToManyStateMatrix {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ Metric.closedBall
      (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) r₀,
      (oneToManyStateMatrix pLead
        (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x).PosDef := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  let i₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  let i₁ : LeaderIdx n := ⟨⟨1, by omega⟩, by dsimp; omega⟩
  have hnp_star : AreNonParallel (pLead i₀ - pStar) (pLead i₁ - pStar) := by
    refine areNonParallel_leader_sub_equilibrium hasp hp hbp hlead fun heq ↦ ?_
    have := congrArg (fun z : LeaderIdx n ↦ z.1.1) heq
    dsimp only [i₀, i₁] at this
    omega
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | pLead i₀ - x ≠ 0 ∧ pLead i₁ - x ≠ 0 ∧
      unitVec (pLead i₀ - x) ≠ unitVec (pLead i₁ - x) ∧
      unitVec (pLead i₀ - x) ≠ -unitVec (pLead i₁ - x)}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨hx0, hx1, hu_ne, hu_neg⟩ := hx
    have hev0 : ∀ᶠ y in nhds x, pLead i₀ - y ≠ 0 :=
      (isOpen_ne.preimage (continuous_const.sub continuous_id)).mem_nhds hx0
    have hev1 : ∀ᶠ y in nhds x, pLead i₁ - y ≠ 0 :=
      (isOpen_ne.preimage (continuous_const.sub continuous_id)).mem_nhds hx1
    have hc0 : ContinuousAt (fun y ↦ unitVec (pLead i₀ - y)) x :=
      (continuousAt_unitVec hx0).comp (continuous_const.sub continuous_id).continuousAt
    have hc1 : ContinuousAt (fun y ↦ unitVec (pLead i₁ - y)) x :=
      (continuousAt_unitVec hx1).comp (continuous_const.sub continuous_id).continuousAt
    have hev2 : ∀ᶠ y in nhds x, unitVec (pLead i₀ - y) ≠ unitVec (pLead i₁ - y) := by
      filter_upwards [(hc0.sub hc1).eventually_ne (sub_ne_zero.mpr hu_ne)] with y hy
      exact sub_ne_zero.mp hy
    have hev3 : ∀ᶠ y in nhds x, unitVec (pLead i₀ - y) ≠ -unitVec (pLead i₁ - y) := by
      filter_upwards [(hc0.add hc1).eventually_ne
        (fun h ↦ hu_neg (eq_neg_of_add_eq_zero_left h))] with y hy heq
      exact hy (by dsimp; rw [heq, neg_add_cancel])
    filter_upwards [hev0, hev1, hev2, hev3] with y hy0 hy1 hy2 hy3
    exact ⟨hy0, hy1, hy2, hy3⟩
  have hpStar_mem : pStar ∈ U := by
    refine ⟨hnp_star.1, hnp_star.2.1, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have h1 : pLead i₁ - pStar =
          (‖pLead i₁ - pStar‖ * ‖pLead i₀ - pStar‖⁻¹) • (pLead i₀ - pStar) := by
        calc pLead i₁ - pStar
            = ‖pLead i₁ - pStar‖ • unitVec (pLead i₁ - pStar) :=
              (smul_norm_unitVec _).symm
          _ = ‖pLead i₁ - pStar‖ • unitVec (pLead i₀ - pStar) := by rw [heq]
          _ = (‖pLead i₁ - pStar‖ * ‖pLead i₀ - pStar‖⁻¹) • (pLead i₀ - pStar) := by
              rw [unitVec_def, smul_smul]
      exact hnp_star.2.2 _ h1
    · have h1 : pLead i₁ - pStar =
          (-(‖pLead i₁ - pStar‖ * ‖pLead i₀ - pStar‖⁻¹)) • (pLead i₀ - pStar) := by
        calc pLead i₁ - pStar
            = ‖pLead i₁ - pStar‖ • unitVec (pLead i₁ - pStar) :=
              (smul_norm_unitVec _).symm
          _ = ‖pLead i₁ - pStar‖ • (-unitVec (pLead i₀ - pStar)) := by
              rw [heq, neg_neg]
          _ = (-(‖pLead i₁ - pStar‖ * ‖pLead i₀ - pStar‖⁻¹)) • (pLead i₀ - pStar) := by
              rw [unitVec_def, smul_neg, smul_smul, neg_smul]
      exact hnp_star.2.2 _ h1
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hpStar_mem)
  refine ⟨r₀, hr₀, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1, hu_ne, hu_neg⟩ := hball hx
  refine oneToManyStateMatrix_posDef
    (leader_ne_equilibriumPos hasp hp hbp hlead) ⟨i₀, i₁, hx0, hx1, fun c hc ↦ ?_⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hx1 hc
  have hunit : unitVec (pLead i₁ - x) = (c * |c|⁻¹) • unitVec (pLead i₀ - x) := by
    rw [unitVec_def, unitVec_def, hc, norm_smul, Real.norm_eq_abs, mul_inv_rev,
      smul_smul, smul_smul]
    congr 1
    ring
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · rw [abs_of_neg hneg, inv_neg, mul_neg, mul_inv_cancel₀ hneg.ne, neg_one_smul] at hunit
    exact hu_neg (by rw [hunit, neg_neg])
  · rw [abs_of_pos hpos, mul_inv_cancel₀ hpos.ne', one_smul] at hunit
    exact hu_ne hunit.symm

private lemma exists_nhds_lower_bound_at_leader {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j) (j : LeaderIdx n) :
    ∃ U ∈ nhds (pLead j), ∃ m > (0 : ℝ), ∀ x ∈ U,
      m ≤ (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ⬝ᵥ
        (oneToManyStateMatrix pLead
            (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x *ᵥ
          (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp) := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  let k : LeaderIdx n :=
    if j.1.1 = 0 then ⟨⟨1, by omega⟩, by dsimp; omega⟩
    else ⟨⟨0, by omega⟩, by dsimp; omega⟩
  have hjk : j ≠ k := by
    intro heq
    by_cases hj0 : j.1.1 = 0
    · have hk : k = ⟨⟨1, by omega⟩, by dsimp; omega⟩ := by simp only [k, hj0, ↓reduceIte]
      rw [hk] at heq
      have hval := congrArg (fun z : LeaderIdx n ↦ z.1.1) heq
      dsimp at hval
      omega
    · have hk : k = ⟨⟨0, by omega⟩, by dsimp; omega⟩ := by simp only [k, hj0, ↓reduceIte]
      rw [hk] at heq
      have hval := congrArg (fun z : LeaderIdx n ↦ z.1.1) heq
      dsimp at hval
      omega
  have hnp_jk := areNonParallel_leader_sub_equilibrium hasp hp hbp hlead hjk
  have hpk_ne : pLead k - pLead j ≠ 0 := by
    intro h0
    have hkj : pLead k = pLead j := sub_eq_zero.mp h0
    exact hnp_jk.2.2 1 (by simp [hkj])
  have hproj_ne : projOp (pLead k - pLead j) (pLead j - pStar) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := projOp_eq_zero_iff.mp h0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hnp_jk.1 hc
    have hcol : pLead k - pStar = (c⁻¹ + 1) • (pLead j - pStar) := by
      calc pLead k - pStar
          = (pLead k - pLead j) + (pLead j - pStar) := by abel
        _ = c⁻¹ • (pLead j - pStar) + (1 : ℝ) • (pLead j - pStar) := by
            rw [hc, inv_smul_smul₀ hc0, one_smul]
        _ = (c⁻¹ + 1) • (pLead j - pStar) := by rw [add_smul]
    exact hnp_jk.2.2 _ hcol
  let f_k : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ‖pLead k - pStar‖⁻¹ * ‖projOp (pLead k - x) (x - pStar)‖ ^ 2
  have hf_pos : 0 < f_k (pLead j) := by
    have hw : 0 < ‖pLead k - pStar‖⁻¹ :=
      inv_pos.mpr
        (norm_pos_iff.mpr (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead k)))
    have hnrm : 0 < ‖projOp (pLead k - pLead j) (pLead j - pStar)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hproj_ne)
    exact mul_pos hw hnrm
  have hf_cont : ContinuousAt f_k (pLead j) := by
    have hu : ContinuousAt (fun x ↦ unitVec (pLead k - x)) (pLead j) :=
      (continuousAt_unitVec hpk_ne).comp (continuous_const.sub continuous_id).continuousAt
    have hv : ContinuousAt (fun x ↦ x - pStar) (pLead j) :=
      (continuous_id.sub continuous_const).continuousAt
    have hprod : ContinuousAt (fun x ↦ projOp (pLead k - x) (x - pStar)) (pLead j) :=
      (hv.sub ((hu.inner (𝕜 := ℝ) hv).smul hu)).congr
        (Filter.Eventually.of_forall fun x ↦ (projOp_apply (pLead k - x) (x - pStar)).symm)
    exact continuousAt_const.mul ((hprod.norm).pow 2)
  have hev : ∀ᶠ x in nhds (pLead j), f_k (pLead j) / 2 ≤ f_k x :=
    hf_cont.eventually (Ici_mem_nhds (half_lt_self hf_pos))
  refine ⟨{x | f_k (pLead j) / 2 ≤ f_k x}, hev, f_k (pLead j) / 2, half_pos hf_pos,
    fun x hx ↦ ?_⟩
  refine hx.trans ?_
  rw [dotProduct_oneToManyStateMatrix_mulVec]
  exact Finset.single_le_sum
    (f := fun m : LeaderIdx n ↦ ‖pLead m - pStar‖⁻¹ * ‖projOp (pLead m - x) (x - pStar)‖ ^ 2)
    (fun m _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _))
    (Finset.mem_univ k)

private lemma exists_nhds_lower_bound_away_from_leaders {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ j : LeaderIdx n, x₀ ≠ pLead j)
    (hx₀_ne : x₀ ≠ oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) :
    ∃ U ∈ nhds x₀, ∃ m > (0 : ℝ), ∀ x ∈ U,
      m ≤ (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ⬝ᵥ
        (oneToManyStateMatrix pLead
            (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x *ᵥ
          (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (x - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar x *ᵥ (x - pStar).ofLp)
  have hq_pos : 0 < q x₀ :=
    dotProduct_oneToManyStateMatrix_mulVec_pos hasp hp hbp hlead hx₀ hx₀_ne
  have hq_cont : ContinuousAt q x₀ := by
    have hM := continuousAt_oneToManyStateMatrix pLead pStar hx₀
    have hv : ContinuousAt (fun x ↦ x - pStar) x₀ :=
      (continuous_id.sub continuous_const).continuousAt
    have hsum : ContinuousAt (fun x ↦ ∑ i : Fin d,
        (x - pStar).ofLp i * ∑ j : Fin d, oneToManyStateMatrix pLead pStar x i j *
          (x - pStar).ofLp j) x₀ := by
      refine continuousAt_finset_sum_fun Finset.univ
        (fun i x ↦ (x - pStar).ofLp i * ∑ j : Fin d,
          oneToManyStateMatrix pLead pStar x i j * (x - pStar).ofLp j) fun i _ ↦ ?_
      have hvi : ContinuousAt (fun x ↦ (x - pStar).ofLp i) x₀ :=
        (EuclideanSpace.proj i).continuous.continuousAt.comp hv
      refine hvi.mul (continuousAt_finset_sum_fun Finset.univ
        (fun j x ↦ oneToManyStateMatrix pLead pStar x i j * (x - pStar).ofLp j)
        fun j _ ↦ ?_)
      have hMij : ContinuousAt (fun x ↦ oneToManyStateMatrix pLead pStar x i j) x₀ :=
        (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hM)
      have hvj : ContinuousAt (fun x ↦ (x - pStar).ofLp j) x₀ :=
        (EuclideanSpace.proj j).continuous.continuousAt.comp hv
      exact hMij.mul hvj
    simpa only [q, dotProduct, Matrix.mulVec] using hsum
  have hev : ∀ᶠ x in nhds x₀, q x₀ / 2 ≤ q x :=
    hq_cont.eventually (Ici_mem_nhds (half_lt_self hq_pos))
  exact ⟨{x | q x₀ / 2 ≤ q x}, hev, q x₀ / 2, half_pos hq_pos, fun x hx ↦ hx⟩

/-- Uniform quadratic coercivity `(x - p^*)^T M(x) (x - p^*) ≥ λ ‖x - p^*‖^2` on any closed ball
`Metric.closedBall p^* R`. -/
theorem exists_pos_mul_norm_sq_le_oneToManyStateMatrix {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    (R : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Metric.closedBall
      (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) R,
      lam * ‖x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ ^ 2 ≤
        (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp ⬝ᵥ
          (oneToManyStateMatrix pLead
              (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) x *ᵥ
            (x - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead).ofLp) := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    have hx0 : x = oneToManyEquilibriumPos (by omega) gDes pLead := Subsingleton.elim _ _
    simp [hx0]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨r₀, hr₀, hpd_ball⟩ := exists_closedBall_posDef_oneToManyStateMatrix hasp hp hbp hlead
  let j₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  have hne_univ : (Finset.univ : Finset (LeaderIdx n)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let dMin : ℝ := Finset.univ.inf' hne_univ fun j : LeaderIdx n ↦ ‖pLead j - pStar‖
  have hdMin : 0 < dMin :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead j))
  let r₁ : ℝ := min r₀ (dMin / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hdMin)
  have hpd_ball₁ : ∀ x ∈ Metric.closedBall pStar r₁,
      (oneToManyStateMatrix pLead pStar x).PosDef := fun x hx ↦
    hpd_ball x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
  let : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedSpace
  have hcont_ball : ContinuousOn (oneToManyStateMatrix pLead pStar)
      (Metric.closedBall pStar r₁) := by
    intro x hx
    refine (continuousAt_oneToManyStateMatrix pLead pStar fun j hxj ↦ ?_).continuousWithinAt
    have hlt : ‖x - pStar‖ ≤ dMin / 2 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - pStar‖ ≤ r₁).trans
        (min_le_right _ _)
    have hle : dMin ≤ ‖pLead j - pStar‖ := Finset.inf'_le _ (Finset.mem_univ j)
    rw [hxj] at hlt
    linarith
  obtain ⟨c₁, hc₁, hball_le⟩ := exists_pos_mul_norm_sq_le_of_posDef
    (isCompact_closedBall pStar r₁) hcont_ball hpd_ball₁
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall pStar R \ Metric.ball pStar r₁
  have hK_compact : IsCompact K := (isCompact_closedBall pStar R).diff Metric.isOpen_ball
  have hpoint : ∀ x₀ ∈ K, ∃ U ∈ nhds x₀, ∃ m > (0 : ℝ), ∀ x ∈ U,
      m ≤ (x - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar x *ᵥ (x - pStar).ofLp) := by
    intro x₀ hx₀
    have hx₀_ne : x₀ ≠ pStar := fun heq ↦ hx₀.2 (heq ▸ Metric.mem_ball_self hr₁)
    by_cases hcoll : ∃ j : LeaderIdx n, x₀ = pLead j
    · obtain ⟨j, rfl⟩ := hcoll
      exact exists_nhds_lower_bound_at_leader hasp hp hbp hlead j
    · push Not at hcoll
      exact exists_nhds_lower_bound_away_from_leaders hasp hp hbp hlead hcoll hx₀_ne
  choose U hU m hm hU_le using fun x : K ↦ hpoint x.1 x.2
  have hcover : K ⊆ ⋃ x : K, interior (U x) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨x, hx⟩)⟩
  obtain ⟨t, ht_cover⟩ := hK_compact.elim_finite_subcover (fun x : K ↦ interior (U x))
    (fun _ ↦ isOpen_interior) hcover
  let m₀ : ℝ := if hne : t.Nonempty then t.inf' hne (fun x ↦ m x) else 1
  have hm₀ : 0 < m₀ := by
    dsimp only [m₀]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff _).mpr fun x _ ↦ hm x
    · exact one_pos
  have hK_lower : ∀ x ∈ K, m₀ ≤
      (x - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar x *ᵥ (x - pStar).ofLp) := by
    intro x hx
    have hx_mem := ht_cover hx
    simp only [Set.mem_iUnion] at hx_mem
    obtain ⟨y, hy_t, hy_int⟩ := hx_mem
    have hne : t.Nonempty := ⟨y, hy_t⟩
    have hm_le : m₀ ≤ m y := by
      dsimp only [m₀]
      rw [dite_eq_left hne]
      exact Finset.inf'_le _ hy_t
    exact hm_le.trans (hU_le y x (interior_subset hy_int))
  refine ⟨min c₁ (m₀ / (R ^ 2 + 1)), lt_min hc₁ (div_pos hm₀ (by positivity)), fun x hx ↦ ?_⟩
  by_cases hxb : x ∈ Metric.closedBall pStar r₁
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hball_le x hxb (x - pStar))
  · have hxK : x ∈ K := ⟨hx, fun hb ↦ hxb (Metric.ball_subset_closedBall hb)⟩
    have hnormR : ‖x - pStar‖ ≤ R := by simpa [dist_eq_norm] using hx
    have hsqR : ‖x - pStar‖ ^ 2 ≤ R ^ 2 + 1 := by
      have h0 : 0 ≤ ‖x - pStar‖ := norm_nonneg _
      nlinarith
    calc min c₁ (m₀ / (R ^ 2 + 1)) * ‖x - pStar‖ ^ 2
        ≤ (m₀ / (R ^ 2 + 1)) * ‖x - pStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (m₀ / (R ^ 2 + 1)) * (R ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hsqR (div_nonneg hm₀.le (by positivity))
      _ = m₀ := div_mul_cancel₀ _ (by positivity)
      _ ≤ (x - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar x *ᵥ (x - pStar).ofLp) :=
          hK_lower x hxK

/-- **Theorem 1 (`tex/one-to-many.tex:306-310`), ball-uniform semi-global exponential stability**:
under Assumption 1, for every radius `R : ℝ`, there exists a uniform rate `lam > 0` depending
only on `(gDes, pLead, R)` such that every collision-free trajectory `p_n` starting in
`Metric.closedBall p^* R` converges exponentially to `p^*` at rate `lam`. -/
theorem oneToMany_semiGlobal_ball_exp_stability {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    (R : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ p_n : ℝ → EuclideanSpace ℝ (Fin d),
        IsOneToManyTrajectory (by have := hasp.three_le; omega) gDes pLead p_n →
        p_n 0 ∈ Metric.closedBall
          (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) R →
        ∀ t : ℝ, 0 ≤ t →
          ‖p_n t - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ ≤
            ‖p_n 0 - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ *
              Real.exp (-lam * t) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  obtain ⟨c, hc, hcoerc⟩ :=
    exists_pos_mul_norm_sq_le_oneToManyStateMatrix hasp hp hbp hlead R
  refine ⟨c, hc, fun p_n htraj hp0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ oneToManyLyapunov pStar (p_n s)
  let V' : ℝ → ℝ := fun s ↦
    - ((p_n s - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar (p_n s) *ᵥ (p_n s - pStar).ofLp))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_oneToManyLyapunov hasp hbp hlead (htraj.hasDerivAt hs)
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(2 * c) * V s := by
    intro s hs
    have hmem : p_n s ∈ Metric.closedBall pStar R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hp0 ⊢
      exact (norm_sub_equilibrium_le_initial hasp hbp hlead htraj.1 hs).trans hp0
    have hcs := hcoerc (p_n s) hmem
    dsimp only [V', V, oneToManyLyapunov]
    linarith
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hderiv hle ht
  dsimp only [V, oneToManyLyapunov] at hgron
  have hsq : ‖p_n t - pStar‖ ^ 2 ≤ (‖p_n 0 - pStar‖ * Real.exp (-c * t)) ^ 2 := by
    have hexp : Real.exp (-((2 * c) * (t - 0))) = Real.exp (-c * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp] at hgron
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mp hsq

/-- **Theorem 1 (`tex/one-to-many.tex:306-310`), semi-global exponential stability**: under
Assumption 1, every collision-free trajectory `p_n` on `[0, ∞)` converges exponentially to the
unique equilibrium position `p^* = oneToManyEquilibriumPos hn gDes pLead`. -/
theorem oneToMany_semiGlobal_exp_stability {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (htraj : IsOneToManyTrajectory (by have := hasp.three_le; omega) gDes pLead p_n) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, 0 ≤ t →
      ‖p_n t - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ ≤
        ‖p_n 0 - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ *
          Real.exp (-lam * t) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  obtain ⟨lam, hlam, hbound⟩ :=
    oneToMany_semiGlobal_ball_exp_stability hasp hp hbp hlead ‖p_n 0 - pStar‖
  exact ⟨lam, hlam, hbound p_n htraj (by rw [Metric.mem_closedBall, dist_eq_norm])⟩

/-- Uniform speed bound for the 1-to-many follower BOFC law: `‖\dot p_n‖ ≤ n - 1` whenever
target bearings are unit vectors, explaining why a uniform global exponential rate independent of
initial distance `‖p_n 0 - p^*‖` cannot hold across all `p_n 0 ∈ ℝ^d`. -/
theorem norm_bofcAgentVel_oneToManyGraph_le {n d : ℕ} (hn : 1 ≤ n)
    {gDes : BearingVector (oneToManyGraph n) d} (hg : ∀ e, ‖gDes e‖ = 1)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖bofcAgentVel (oneToManyGraph n) gDes p (oneToManyFollower hn)‖ ≤ (n - 1 : ℝ) := by
  rw [bofcAgentVel_oneToManyGraph_follower hn, norm_neg]
  have hsum :
      ‖∑ j : LeaderIdx n,
          projOp (p j.1 - p (oneToManyFollower hn)) (gDes (oneToManyFollowerEdge hn j))‖ ≤
        ∑ _j : LeaderIdx n, (1 : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (norm_projOp_le _ _).trans_eq (hg (oneToManyFollowerEdge hn j))
  have heqv : LeaderIdx n ≃ Fin (n - 1) :=
    { toFun := fun j ↦ ⟨j.1.val, j.2⟩
      invFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩, k.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : (Fintype.card (LeaderIdx n) : ℝ) = (n - 1 : ℝ) := by
    rw [Fintype.card_congr heqv, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] using hsum

/-- **Theorem 1 (`tex/one-to-many.tex:306-310`), uniform local exponential stability with automatic
collision avoidance**: there exist `r > 0` and `lam > 0` depending only on `(pLead, p^*)` such that
every solution of the follower ODE starting in `Metric.ball p^* r` remains in `Metric.ball p^* r`,
never collides with any leader, and decays exponentially at rate `lam`. -/
theorem oneToMany_local_exp_stability {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j) :
    ∃ r : ℝ, 0 < r ∧ ∃ lam : ℝ, 0 < lam ∧
      ∀ p_n : ℝ → EuclideanSpace ℝ (Fin d),
        (∀ t : ℝ, 0 ≤ t →
          HasDerivAt p_n
            (bofcAgentVel (oneToManyGraph n) gDes
              (oneToManyConfig pLead (p_n t))
              (oneToManyFollower (by have := hasp.three_le; omega))) t) →
        p_n 0 ∈
            Metric.ball
              (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) r →
        (∀ t : ℝ, 0 ≤ t →
          p_n t ∈
            Metric.ball
              (oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) r) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ j : LeaderIdx n, p_n t ≠ pLead j) ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖p_n t - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ ≤
            ‖p_n 0 - oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead‖ *
              Real.exp (-lam * t)) := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pStar := oneToManyEquilibriumPos hn gDes pLead
  let j₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  have hne : (Finset.univ : Finset (LeaderIdx n)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let dMin : ℝ := Finset.univ.inf' hne fun j : LeaderIdx n ↦ ‖pLead j - pStar‖
  have hdMin : 0 < dMin :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp hp hbp hlead j))
  let r : ℝ := dMin / 2
  have hr : 0 < r := half_pos hdMin
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_oneToManyStateMatrix hasp hp hbp hlead r
  refine ⟨r, hr, c, hc, fun p_n hode hp0 ↦ ?_⟩
  have hball : ∀ t : ℝ, 0 ≤ t → p_n t ∈ Metric.ball pStar r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at hp0 ⊢
    exact (norm_sub_equilibrium_le_initial hasp hbp hlead hode ht).trans_lt hp0
  have hcoll : ∀ t : ℝ, 0 ≤ t → ∀ j : LeaderIdx n, p_n t ≠ pLead j := by
    intro t ht j heq
    have hlt : ‖p_n t - pStar‖ < dMin / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, r] using hball t ht
    have hle : dMin ≤ ‖pLead j - pStar‖ := Finset.inf'_le _ (Finset.mem_univ j)
    rw [heq] at hlt
    linarith
  have htraj : IsOneToManyTrajectory hn gDes pLead p_n := ⟨hode, hcoll⟩
  refine ⟨hball, hcoll, fun t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ oneToManyLyapunov pStar (p_n s)
  let V' : ℝ → ℝ := fun s ↦
    - ((p_n s - pStar).ofLp ⬝ᵥ (oneToManyStateMatrix pLead pStar (p_n s) *ᵥ (p_n s - pStar).ofLp))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_oneToManyLyapunov hasp hbp hlead (htraj.hasDerivAt hs)
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(2 * c) * V s := by
    intro s hs
    have hcs := hcoerc (p_n s) (Metric.ball_subset_closedBall (hball s hs))
    dsimp only [V', V, oneToManyLyapunov]
    linarith
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hderiv hle ht
  dsimp only [V, oneToManyLyapunov] at hgron
  have hsq : ‖p_n t - pStar‖ ^ 2 ≤ (‖p_n 0 - pStar‖ * Real.exp (-c * t)) ^ 2 := by
    have hexp : Real.exp (-((2 * c) * (t - 0))) = Real.exp (-c * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp] at hgron
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mp hsq

/-- **Corollary 1 (`tex/one-to-many.tex:384-386`, repaired Weyl rate monotonicity)**: adding
leaders (`s₁ ⊆ s₂`) with nonnegative weights does not decrease the minimum eigenvalue of the
1-to-many state matrix (`≤`). The strict inequality (`<`) claimed in `arXiv:2501.12355v3` fails when
the state matrix has a repeated minimum eigenvalue (see
`counterexample_cor1_oneToMany_minEigenvalue_eq` in `ExamplesAndErrata.lean`). -/
theorem minEigenvalue_weightedOneToManyStateMatrix_mono {n d : ℕ} [NeZero d]
    {s₁ s₂ : Finset (LeaderIdx n)} (hs : s₁ ⊆ s₂)
    {w : LeaderIdx n → ℝ} (hw : ∀ j ∈ s₂, 0 ≤ w j)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    minEigenvalue (weightedOneToManyStateMatrix_isHermitian s₁ w pLead x) ≤
      minEigenvalue (weightedOneToManyStateMatrix_isHermitian s₂ w pLead x) := by
  have hsplit : weightedOneToManyStateMatrix s₂ w pLead x =
      weightedOneToManyStateMatrix s₁ w pLead x +
        weightedOneToManyStateMatrix (s₂ \ s₁) w pLead x := by
    rw [weightedOneToManyStateMatrix_def, weightedOneToManyStateMatrix_def,
      weightedOneToManyStateMatrix_def, ← Finset.sum_sdiff hs, add_comm]
  have hB : (weightedOneToManyStateMatrix (s₂ \ s₁) w pLead x).PosSemidef :=
    weightedOneToManyStateMatrix_posSemidef (s₂ \ s₁)
      (fun j hj ↦ hw j (Finset.mem_sdiff.mp hj).1) pLead x
  have hmono := minEigenvalue_le_add_of_posSemidef
    (weightedOneToManyStateMatrix_isHermitian s₁ w pLead x) hB
  convert hmono using 2

/-- **Corollary 1 (`tex/one-to-many.tex:384-386`, v3 target-bearing matrix form, repaired)**:
adding a leader `ℓ` with nonnegative weight `wNew ≥ 0` to `M = ∑ j ∈ s, γ • P_{gDes_{nj}}`
satisfies the non-strict Weyl lower bound `minEigenvalue M ≤ minEigenvalue (M + wNew •
P_{gDes_{nℓ}})`. -/
theorem minEigenvalue_oneToManyTargetMatrix_le_add {n d : ℕ} [NeZero d] (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d)
    (s : Finset (LeaderIdx n)) (ℓ : LeaderIdx n) {γ wNew : ℝ} (hwNew : 0 ≤ wNew)
    (hM : (∑ j ∈ s, γ • projMatrix (gDes (oneToManyFollowerEdge hn j))).IsHermitian)
    (hM' : ((∑ j ∈ s, γ • projMatrix (gDes (oneToManyFollowerEdge hn j))) +
      wNew • projMatrix (gDes (oneToManyFollowerEdge hn ℓ))).IsHermitian) :
    minEigenvalue hM ≤ minEigenvalue hM' :=
  minEigenvalue_le_add_of_posSemidef hM ((projMatrix_posSemidef _).smul hwNew)

end ExponentialStabilityAndWeyl

section UnstableEquilibrium

/-- Sign-reversed quadratic identity at the anti-target equilibrium `\bar p_n` when leader
positions `\bar p_j` come from `\bar p \in F_B^{-1}(-gDes)` (`tex/special-1-to-many.tex:8-14`). -/
theorem inner_bofcAgentVel_oneToMany_unstable_eq {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLeadBar : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pBar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbpBar : bearingFunction (oneToManyGraph n) pBar = -gDes)
    (hleadBar : ∀ j : LeaderIdx n, pBar j.1 = pLeadBar j)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x - pBar (oneToManyFollower (by have := hasp.three_le; omega)),
      bofcAgentVel (oneToManyGraph n) gDes
        (oneToManyConfig pLeadBar x)
        (oneToManyFollower (by have := hasp.three_le; omega))⟫_ℝ =
      (x - pBar (oneToManyFollower (by have := hasp.three_le; omega))).ofLp ⬝ᵥ
        (oneToManyStateMatrix pLeadBar
            (pBar (oneToManyFollower (by have := hasp.three_le; omega))) x *ᵥ
          (x - pBar (oneToManyFollower (by have := hasp.three_le; omega))).ofLp) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pBarFn := pBar (oneToManyFollower hn)
  have hterm : ∀ j : LeaderIdx n,
      projOp (pLeadBar j - x) (gDes (oneToManyFollowerEdge hn j)) =
        - (‖pLeadBar j - pBarFn‖⁻¹ • projOp (pLeadBar j - x) (x - pBarFn)) := fun j ↦ by
    have hgb : (-gDes) (oneToManyFollowerEdge hn j) =
        bearingVec (pBar (oneToManyFollower hn)) (pBar j.1) := by
      rw [← hbpBar]
      rfl
    have hgf : (-gDes) (oneToManyFollowerEdge hn j) =
        ‖pLeadBar j - pBarFn‖⁻¹ • (pLeadBar j - pBarFn) := by
      rw [hgb, bearingVec_def, unitVec_def, hleadBar j]
    have hg : gDes (oneToManyFollowerEdge hn j) =
        -(‖pLeadBar j - pBarFn‖⁻¹ • (pLeadBar j - pBarFn)) := by
      have := congrArg Neg.neg hgf
      simpa using this
    have hsplit : pLeadBar j - pBarFn = (pLeadBar j - x) + (x - pBarFn) := by abel
    rw [hg, map_neg, map_smul, hsplit, map_add, projOp_self, zero_add]
  rw [bofcAgentVel_oneToManyGraph_follower hn]
  simp only [oneToManyConfig_leader, oneToManyConfig_follower, hterm, Finset.sum_neg_distrib,
    neg_neg]
  rw [inner_sum, dotProduct_oneToManyStateMatrix_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, ← dotProduct_projMatrix_mulVec_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, projOp_def,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- Time derivative `\dot V(p_n(t)) = +(p_n(t) - \bar p_n)^T M(p_n(t)) (p_n(t) - \bar p_n) \ge 0`
at the anti-target equilibrium (`tex/special-1-to-many.tex:8-14`). -/
theorem hasDerivAt_oneToManyLyapunov_unstable {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLeadBar : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pBar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbpBar : bearingFunction (oneToManyGraph n) pBar = -gDes)
    (hleadBar : ∀ j : LeaderIdx n, pBar j.1 = pLeadBar j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hode : HasDerivAt p_n
      (bofcAgentVel (oneToManyGraph n) gDes
        (oneToManyConfig pLeadBar (p_n t))
        (oneToManyFollower (by have := hasp.three_le; omega))) t) :
    HasDerivAt
      (fun s ↦ oneToManyLyapunov
        (pBar (oneToManyFollower (by have := hasp.three_le; omega))) (p_n s))
      ((p_n t - pBar (oneToManyFollower (by have := hasp.three_le; omega))).ofLp ⬝ᵥ
        (oneToManyStateMatrix pLeadBar
            (pBar (oneToManyFollower (by have := hasp.three_le; omega))) (p_n t) *ᵥ
          (p_n t - pBar (oneToManyFollower (by have := hasp.three_le; omega))).ofLp)) t := by
  rw [← inner_bofcAgentVel_oneToMany_unstable_eq hasp hbpBar hleadBar (p_n t)]
  exact hasDerivAt_oneToManyLyapunov_comp _ hode

/-- Monotone non-decrease of `V(p_n(t)) = (1 / 2) ‖p_n(t) - \bar p_n‖^2` around the anti-target
equilibrium (`tex/special-1-to-many.tex:8-14`). -/
theorem oneToManyLyapunov_unstable_monotone {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLeadBar : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pBar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbpBar : bearingFunction (oneToManyGraph n) pBar = -gDes)
    (hleadBar : ∀ j : LeaderIdx n, pBar j.1 = pLeadBar j)
    {p_n : ℝ → EuclideanSpace ℝ (Fin d)}
    (hode : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt p_n
        (bofcAgentVel (oneToManyGraph n) gDes
          (oneToManyConfig pLeadBar (p_n t))
          (oneToManyFollower (by have := hasp.three_le; omega))) t) :
    MonotoneOn
      (fun t ↦ oneToManyLyapunov
        (pBar (oneToManyFollower (by have := hasp.three_le; omega))) (p_n t))
      (Set.Ici (0 : ℝ)) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let pBarFn := pBar (oneToManyFollower hn)
  let W : ℝ → ℝ := fun t ↦ -oneToManyLyapunov pBarFn (p_n t)
  let W' : ℝ → ℝ := fun t ↦
    - ((p_n t - pBarFn).ofLp ⬝ᵥ
        (oneToManyStateMatrix pLeadBar pBarFn (p_n t) *ᵥ (p_n t - pBarFn).ofLp))
  intro a ha b _ hab
  have hderiv : ∀ s ∈ Set.Ici a, HasDerivAt W (W' s) s := fun s hs ↦
    (hasDerivAt_oneToManyLyapunov_unstable hasp hbpBar hleadBar (hode s (ha.trans hs))).neg
  have hle : ∀ s ∈ Set.Ici a, W' s ≤ -(0 : ℝ) * W s := by
    intro s _
    dsimp only [W']
    rw [neg_zero, zero_mul, neg_nonpos]
    simpa only [star_trivial] using
      (oneToManyStateMatrix_posSemidef pLeadBar pBarFn (p_n s)).dotProduct_mulVec_nonneg
        (p_n s - pBarFn).ofLp
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hderiv hle hab
  have h1 : W b ≤ W a := by
    simpa only [sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one] using hgron
  exact neg_le_neg_iff.mp h1

/-- **Lemma 6 (`tex/special-1-to-many.tex:8-14`)**, Lyapunov / Chetaev instability: there exists
`ε₀ = (1 / 2) \min_j ‖\bar p_j - \bar p_n‖ > 0` such that for every `0 < ε ≤ ε₀` and every
perturbed initial condition `p_n(0) ≠ \bar p_n` with `‖p_n(0) - \bar p_n‖ < ε`, any collision-free
trajectory on `[0, ∞)` exits `Metric.ball \bar p_n ε` at some finite time `T > 0`. -/
theorem oneToManyUnstableEquilibrium_instability {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLeadBar : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pBar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hpBar : IsWellDefinedConfig (oneToManyGraph n) pBar)
    (hbpBar : bearingFunction (oneToManyGraph n) pBar = -gDes)
    (hleadBar : ∀ j : LeaderIdx n, pBar j.1 = pLeadBar j) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ p_n : ℝ → EuclideanSpace ℝ (Fin d),
          IsOneToManyTrajectory (by have := hasp.three_le; omega) gDes pLeadBar p_n →
          p_n 0 ≠ pBar (oneToManyFollower (by have := hasp.three_le; omega)) →
          ‖p_n 0 - pBar (oneToManyFollower (by have := hasp.three_le; omega))‖ < ε →
          ∃ T : ℝ, 0 < T ∧
            p_n T ∉ Metric.ball (pBar (oneToManyFollower (by have := hasp.three_le; omega))) ε := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let pBarFn := pBar (oneToManyFollower hn)
  have hpStar_neg : oneToManyEquilibriumPos hn (-gDes) pLeadBar = pBarFn :=
    oneToManyEquilibriumPos_eq_of_realizes hasp.neg hbpBar hleadBar
  let j₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  have hne : (Finset.univ : Finset (LeaderIdx n)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let dMin : ℝ := Finset.univ.inf' hne fun j : LeaderIdx n ↦ ‖pLeadBar j - pBarFn‖
  have hdMin : 0 < dMin := by
    rw [Finset.lt_inf'_iff]
    intro j _
    rw [← hpStar_neg]
    exact norm_pos_iff.mpr
      (sub_ne_zero.mpr (leader_ne_equilibriumPos hasp.neg hpBar hbpBar hleadBar j))
  refine ⟨(1 / 2 : ℝ) * dMin, by positivity, fun ε hε _ p_n htraj hp0_ne hp0_lt ↦ ?_⟩
  by_contra! hstay
  obtain ⟨c, hc, hcoerc⟩ :=
    exists_pos_mul_norm_sq_le_oneToManyStateMatrix hasp.neg hpBar hbpBar hleadBar ε
  rw [hpStar_neg] at hcoerc
  let W : ℝ → ℝ := fun s ↦ -oneToManyLyapunov pBarFn (p_n s)
  let W' : ℝ → ℝ := fun s ↦
    - ((p_n s - pBarFn).ofLp ⬝ᵥ
        (oneToManyStateMatrix pLeadBar pBarFn (p_n s) *ᵥ (p_n s - pBarFn).ofLp))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W (W' s) s := fun s hs ↦
    (hasDerivAt_oneToManyLyapunov_unstable hasp hbpBar hleadBar (htraj.hasDerivAt hs)).neg
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), W' s ≤ -(-(2 * c)) * W s := by
    intro s hs
    have hmem : p_n s ∈ Metric.closedBall pBarFn ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact hp0_lt.le
      · have hs_ball := hstay s hs_pos
        rw [Metric.mem_ball, dist_eq_norm] at hs_ball
        exact hs_ball.le
    have hcs := hcoerc (p_n s) hmem
    dsimp only [W', W, oneToManyLyapunov]
    linarith
  have hgrow : ∀ t : ℝ, 0 ≤ t →
      ‖p_n 0 - pBarFn‖ * Real.exp (c * t) ≤ ‖p_n t - pBarFn‖ := by
    intro t ht
    have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hderiv hle ht
    dsimp only [W, oneToManyLyapunov] at hgron
    have hsq : (‖p_n 0 - pBarFn‖ * Real.exp (c * t)) ^ 2 ≤ ‖p_n t - pBarFn‖ ^ 2 := by
      have hexp : Real.exp (-(-(2 * c) * (t - 0))) = Real.exp (c * t) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp] at hgron
      linarith
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)).mp hsq
  have h0_pos : 0 < ‖p_n 0 - pBarFn‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp0_ne)
  have htend : Filter.Tendsto (fun t : ℝ ↦ ‖p_n 0 - pBarFn‖ * Real.exp (c * t))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop h0_pos
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id))
  obtain ⟨T, hT1, hT2⟩ :=
    ((Filter.tendsto_atTop.mp htend (ε + 1)).and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  have hlt_T : ‖p_n T - pBarFn‖ < ε := by
    have hT_ball := hstay T hT2
    rw [Metric.mem_ball, dist_eq_norm] at hT_ball
    exact hT_ball
  linarith [hgrow T hT2.le]

end UnstableEquilibrium

attribute [nolint defsWithUnderscore]
  oneToManyConfig weightedOneToManyStateMatrix oneToManyStateMatrix
  oneToManyLyapunov IsOneToManyTrajectory

end Papers.arxiv_2501_12355
