module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Variational and Discrete Parametric Obstacle Problem

This module formalizes Section 3 of Martin Eigel, Cosmas Heiß, and
Janina E. Schütte, *Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Admissible discrete obstacle cone `VariationalObstacleSet`, variational obstacle solution
  predicate `IsVariationalObstacleSol`, and coefficient-space discrete obstacle complementarity
  predicate `IsDiscreteObstacleSol`.
* Exact equivalence between `IsDiscreteObstacleSol` and `Complementarity.IsLCPSolution`
  (`isDiscreteObstacleSol_iff_isLCPSolution`), and between `IsVariationalObstacleSol` and
  `IsDiscreteObstacleSol` (`isVariationalObstacleSol_iff_isDiscreteObstacleSol`).
* Existence and uniqueness of discrete and variational obstacle solutions for symmetric positive
  definite stiffness matrices (`existsUnique_isDiscreteObstacleSol`,
  `existsUnique_isVariationalObstacleSol`) via P-matrix uniqueness and strongly monotone
  variational inequalities.
* A priori obstacle-to-solution energy error bound
  $\|\boldsymbol{\varphi} - \mathbf{u}\|_{A_{\mathbf{y}}} \le C_{H^1} \|f\|_{H^{-1}} +
  c_{H^1}^{-1} \|\varphi_h\|_{H^1}$ (`energyNorm_obs_h_sub_sol_le`,
  `energyNorm_obs_sub_sol_le`).
* Concrete non-degenerate `Fin 2` witness (`exists_obstacle_lcp_witness_fin_two`) exhibiting
  simultaneous active contact and free nodes.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2504_05026

/-! ### Section 3: Variational and Discrete Parametric Obstacle Problem -/

section ParametricObstacle

variable {N : ℕ} {V_h : Type*}

/-- Admissible finite element obstacle cone
`K_obs = {v_h ∈ V_h | ∀ i, basis.coord i obs_h ≤ basis.coord i v_h}`. -/
def VariationalObstacleSet [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (obs_h : V_h) : Set V_h :=
  {v_h : V_h | ∀ i : Fin N, basis.coord i obs_h ≤ basis.coord i v_h}

/-- Membership characterization for `VariationalObstacleSet`. -/
@[simp, grind =]
theorem mem_variationalObstacleSet_iff [AddCommGroup V_h] [Module ℝ V_h]
    {basis : Module.Basis (Fin N) ℝ V_h} {obs_h v_h : V_h} :
    v_h ∈ VariationalObstacleSet basis obs_h ↔
      ∀ i : Fin N, basis.coord i obs_h ≤ basis.coord i v_h :=
  Iff.rfl

/-- The obstacle itself belongs to `VariationalObstacleSet`. -/
theorem self_mem_variationalObstacleSet [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (obs_h : V_h) :
    obs_h ∈ VariationalObstacleSet basis obs_h :=
  fun _ ↦ le_rfl

/-- Variational obstacle problem solution predicate (Problem 1):
`u_h ∈ K_obs` and `∀ v_h ∈ K_obs, f(v_h - u_h) ≤ a_y(u_h, v_h - u_h)`. -/
def IsVariationalObstacleSol [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h)
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (f : V_h →ₗ[ℝ] ℝ) (obs_h u_h : V_h) : Prop :=
  u_h ∈ VariationalObstacleSet basis obs_h ∧
    ∀ v_h ∈ VariationalObstacleSet basis obs_h, f (v_h - u_h) ≤ a_y u_h (v_h - u_h)

/-- Definitional unfolding of `IsVariationalObstacleSol`. -/
theorem isVariationalObstacleSol_def [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h)
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (f : V_h →ₗ[ℝ] ℝ) (obs_h u_h : V_h) :
    IsVariationalObstacleSol basis a_y f obs_h u_h ↔
      u_h ∈ VariationalObstacleSet basis obs_h ∧
        ∀ v_h ∈ VariationalObstacleSet basis obs_h, f (v_h - u_h) ≤ a_y u_h (v_h - u_h) :=
  Iff.rfl

/-- Logical equivalence unfolding `IsVariationalObstacleSol`. -/
@[simp, grind =]
theorem isVariationalObstacleSol_iff [AddCommGroup V_h] [Module ℝ V_h]
    {basis : Module.Basis (Fin N) ℝ V_h}
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} {f : V_h →ₗ[ℝ] ℝ} {obs_h u_h : V_h} :
    IsVariationalObstacleSol basis a_y f obs_h u_h ↔
      u_h ∈ VariationalObstacleSet basis obs_h ∧
        ∀ v_h ∈ VariationalObstacleSet basis obs_h, f (v_h - u_h) ≤ a_y u_h (v_h - u_h) :=
  Iff.rfl

/-- Discrete parametric obstacle problem solution predicate (Problem 2):
`∀ i, obs_i ≤ u_i`, `∀ i, f_i ≤ (A_y *ᵥ u)_i`, and `∀ i, obs_i < u_i → (A_y *ᵥ u)_i = f_i`. -/
def IsDiscreteObstacleSol (A_y : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec u_vec : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, obs_vec i ≤ u_vec i) ∧
    (∀ i : Fin N, f_vec i ≤ (A_y *ᵥ u_vec) i) ∧
    (∀ i : Fin N, obs_vec i < u_vec i → (A_y *ᵥ u_vec) i = f_vec i)

/-- Definitional unfolding of `IsDiscreteObstacleSol`. -/
theorem isDiscreteObstacleSol_def (A_y : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec u_vec : Fin N → ℝ) :
    IsDiscreteObstacleSol A_y f_vec obs_vec u_vec ↔
      (∀ i : Fin N, obs_vec i ≤ u_vec i) ∧
        (∀ i : Fin N, f_vec i ≤ (A_y *ᵥ u_vec) i) ∧
        (∀ i : Fin N, obs_vec i < u_vec i → (A_y *ᵥ u_vec) i = f_vec i) :=
  Iff.rfl

/-- Logical equivalence unfolding `IsDiscreteObstacleSol`. -/
@[simp, grind =]
theorem isDiscreteObstacleSol_iff {A_y : Matrix (Fin N) (Fin N) ℝ}
    {f_vec obs_vec u_vec : Fin N → ℝ} :
    IsDiscreteObstacleSol A_y f_vec obs_vec u_vec ↔
      (∀ i : Fin N, obs_vec i ≤ u_vec i) ∧
        (∀ i : Fin N, f_vec i ≤ (A_y *ᵥ u_vec) i) ∧
        (∀ i : Fin N, obs_vec i < u_vec i → (A_y *ᵥ u_vec) i = f_vec i) :=
  Iff.rfl

/-- Equivalence between discrete obstacle solutions `IsDiscreteObstacleSol A_y f_vec obs_vec u_vec`
and shifted linear complementarity solutions
`Complementarity.IsLCPSolution A_y (A_y *ᵥ obs_vec - f_vec) (u_vec - obs_vec)`. -/
theorem isDiscreteObstacleSol_iff_isLCPSolution (A_y : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec u_vec : Fin N → ℝ) :
    IsDiscreteObstacleSol A_y f_vec obs_vec u_vec ↔
      Complementarity.IsLCPSolution A_y (A_y *ᵥ obs_vec - f_vec) (u_vec - obs_vec) := by
  have hshift : ∀ i : Fin N,
      (A_y *ᵥ (u_vec - obs_vec) + (A_y *ᵥ obs_vec - f_vec)) i = (A_y *ᵥ u_vec) i - f_vec i := by
    intro i
    rw [mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [isDiscreteObstacleSol_iff, Complementarity.isLCPSolution_iff]
  simp_rw [hshift, Pi.sub_apply]
  constructor
  · rintro ⟨hu_ge, hAu_ge, hcomp⟩
    refine ⟨fun i ↦ sub_nonneg.mpr (hu_ge i), fun i ↦ sub_nonneg.mpr (hAu_ge i), fun i ↦ ?_⟩
    rcases eq_or_lt_of_le (hu_ge i) with heq | hlt
    · rw [heq, sub_self, zero_mul]
    · rw [sub_eq_zero.mpr (hcomp i hlt), mul_zero]
  · rintro ⟨hd_nonneg, hq_nonneg, hmul⟩
    refine ⟨fun i ↦ sub_nonneg.mp (hd_nonneg i), fun i ↦ sub_nonneg.mp (hq_nonneg i),
      fun i hlt ↦ ?_⟩
    have hne : u_vec i - obs_vec i ≠ 0 := sub_ne_zero.mpr hlt.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hmul i)).resolve_left hne)

/-- Equivalence between variational obstacle solutions on `V_h` and discrete coefficient
obstacle solutions on `Fin N → ℝ`. -/
theorem isVariationalObstacleSol_iff_isDiscreteObstacleSol
    [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h)
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (f : V_h →ₗ[ℝ] ℝ)
    (obs_vec u_vec : Fin N → ℝ) :
    IsVariationalObstacleSol basis a_y f (feExpand basis obs_vec) (feExpand basis u_vec) ↔
      IsDiscreteObstacleSol (stiffnessMatrix a_y basis) (fun i ↦ f (basis i))
        obs_vec u_vec := by
  have hpair : ∀ v_vec : Fin N → ℝ,
      a_y (feExpand basis u_vec) (feExpand basis v_vec - feExpand basis u_vec) -
          f (feExpand basis v_vec - feExpand basis u_vec) =
        dotProduct (v_vec - u_vec)
          (stiffnessMatrix a_y basis *ᵥ u_vec - fun i ↦ f (basis i)) := by
    intro v_vec
    rw [← feExpand_sub, stiffnessMatrix_def, dotProduct_sub,
      Matrix.dotProduct_mulVec_galerkinStiffness]
    have hf_dot : dotProduct (v_vec - u_vec) (fun i ↦ f (basis i)) =
        f (feExpand basis (v_vec - u_vec)) := by
      simp [dotProduct, feExpand_def, map_sum, map_smul, smul_eq_mul]
    rw [hf_dot]
    rfl
  rw [isVariationalObstacleSol_iff, isDiscreteObstacleSol_iff]
  simp_rw [mem_variationalObstacleSet_iff, coord_feExpand]
  constructor
  · rintro ⟨hu_ge, hvi⟩
    have hAu_ge : ∀ i : Fin N, f (basis i) ≤ (stiffnessMatrix a_y basis *ᵥ u_vec) i := by
      intro i
      let v_vec : Fin N → ℝ := Function.update u_vec i (u_vec i + 1)
      have hv_ge : ∀ j : Fin N, obs_vec j ≤ basis.coord j (feExpand basis v_vec) := by
        intro j
        rw [coord_feExpand]
        by_cases hji : j = i
        · subst hji
          simp only [v_vec, Function.update_self]
          linarith [hu_ge j]
        · simp [v_vec, hji, hu_ge j]
      have htest := sub_nonneg.mpr (hvi (feExpand basis v_vec) hv_ge)
      rw [hpair v_vec, dotProduct] at htest
      have hsum : ∑ j : Fin N, (v_vec - u_vec) j *
          (stiffnessMatrix a_y basis *ᵥ u_vec - fun k ↦ f (basis k)) j =
            (stiffnessMatrix a_y basis *ᵥ u_vec) i - f (basis i) := by
        rw [Finset.sum_eq_single i]
        · simp [v_vec]
        · intro j _ hji
          simp [v_vec, hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsum, sub_nonneg] at htest
      exact htest
    refine ⟨hu_ge, hAu_ge, fun i hlt ↦ ?_⟩
    let v_vec : Fin N → ℝ := Function.update u_vec i (obs_vec i)
    have hv_ge : ∀ j : Fin N, obs_vec j ≤ basis.coord j (feExpand basis v_vec) := by
      intro j
      rw [coord_feExpand]
      by_cases hji : j = i
      · subst hji; simp [v_vec]
      · simp [v_vec, hji, hu_ge j]
    have htest := sub_nonneg.mpr (hvi (feExpand basis v_vec) hv_ge)
    rw [hpair v_vec, dotProduct] at htest
    have hsum : ∑ j : Fin N, (v_vec - u_vec) j *
        (stiffnessMatrix a_y basis *ᵥ u_vec - fun k ↦ f (basis k)) j =
          (obs_vec i - u_vec i) *
            ((stiffnessMatrix a_y basis *ᵥ u_vec) i - f (basis i)) := by
      rw [Finset.sum_eq_single i]
      · simp [v_vec]
      · intro j _ hji
        simp [v_vec, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum] at htest
    have hprod_nonpos :
        (u_vec i - obs_vec i) * ((stiffnessMatrix a_y basis *ᵥ u_vec) i - f (basis i)) ≤ 0 := by
      linarith
    have hnonneg : 0 ≤ (stiffnessMatrix a_y basis *ᵥ u_vec) i - f (basis i) :=
      sub_nonneg.mpr (hAu_ge i)
    have hle : (stiffnessMatrix a_y basis *ᵥ u_vec) i - f (basis i) ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod_nonpos (sub_pos.mpr hlt)
    exact sub_eq_zero.mp (le_antisymm hle hnonneg)
  · rintro ⟨hu_ge, hAu_ge, hcomp⟩
    refine ⟨hu_ge, fun v_h hv_ge ↦ ?_⟩
    let v_vec : Fin N → ℝ := fun i ↦ basis.coord i v_h
    have hv_eq : feExpand basis v_vec = v_h := feExpand_coord basis v_h
    rw [← hv_eq, ← sub_nonneg, hpair v_vec, dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    rcases eq_or_lt_of_le (hu_ge i) with heq | hlt
    · have h1 : 0 ≤ v_vec i - u_vec i := by linarith [hv_ge i]
      have h2 : 0 ≤ (stiffnessMatrix a_y basis *ᵥ u_vec) i - f (basis i) :=
        sub_nonneg.mpr (hAu_ge i)
      exact mul_nonneg h1 h2
    · rw [hcomp i hlt, sub_self, mul_zero]

/-- Existence and uniqueness of the discrete parametric obstacle solution for any symmetric
positive definite stiffness matrix `A_y : Matrix (Fin N) (Fin N) ℝ`. -/
theorem existsUnique_isDiscreteObstacleSol {A_y : Matrix (Fin N) (Fin N) ℝ} (hA : A_y.PosDef)
    (f_vec obs_vec : Fin N → ℝ) :
    ∃! u_vec : Fin N → ℝ, IsDiscreteObstacleSol A_y f_vec obs_vec u_vec := by
  have hunique : ∀ u₁ u₂ : Fin N → ℝ,
      IsDiscreteObstacleSol A_y f_vec obs_vec u₁ →
      IsDiscreteObstacleSol A_y f_vec obs_vec u₂ → u₁ = u₂ := by
    intro u₁ u₂ h₁ h₂
    rw [isDiscreteObstacleSol_iff_isLCPSolution] at h₁ h₂
    have hd_eq := Complementarity.eq_of_isLCPSolution_of_isPMatrix
      (Matrix.isPMatrix_of_posDef hA) h₁ h₂
    exact sub_left_injective hd_eq
  cases N with
  | zero =>
    refine ⟨0, ?_, fun u hu ↦ hunique u 0 hu ?_⟩ <;>
      simp [isDiscreteObstacleSol_iff]
  | succ n =>
    let q : Fin (n + 1) → ℝ := A_y *ᵥ obs_vec - f_vec
    let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | ∀ i, 0 ≤ z i}
    let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun z ↦ WithLp.toLp 2 (A_y *ᵥ z.ofLp + q)
    have hne : K.Nonempty := ⟨0, fun _ ↦ le_rfl⟩
    have hK_eq : K = ⋂ i : Fin (n + 1), {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z i} := by
      ext z
      simp [K]
    have hK_closed : IsClosed K := by
      rw [hK_eq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    have hconv : Convex ℝ K := fun x hx y hy a b ha hb _ i ↦
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    let α : ℝ := hA.isHermitian.isSymm.minEigenvalue
    have hα : 0 < α := hA.isSymm_minEigenvalue_pos
    have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G := by
      intro x _ y _
      have hG_sub : (G x - G y).ofLp = A_y *ᵥ (x - y).ofLp := by
        ext i
        simp only [G, WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, mulVec_sub]
        ring
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hG_sub,
        EuclideanSpace.real_norm_sq_eq]
      have hray := hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (x - y).ofLp
      have hnorm : dotProduct (x - y).ofLp (x - y).ofLp = ∑ i, (x - y) i ^ 2 := by
        simp [dotProduct, sq]
      rw [← hnorm]
      exact hray
    let L : ℝ := max α ‖A_y‖
    have hL : α ≤ L := le_max_left _ _
    have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
      intro x _ y _
      have hG_sub : G x - G y = WithLp.toLp 2 (A_y *ᵥ (x - y).ofLp) := by
        ext i
        simp only [G, PiLp.sub_apply, Pi.add_apply, Pi.sub_apply, WithLp.ofLp_sub, mulVec_sub]
        ring
      rw [hG_sub]
      exact (A_y.l2_opNorm_mulVec (x - y)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    obtain ⟨xStar, hxVI, _⟩ :=
      GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
        hne hK_closed.isComplete hconv hα hL hstrong hlip
    have hdLCP : Complementarity.IsLCPSolution A_y q xStar.ofLp :=
      (Complementarity.isNCPSolution_iff_isVariationalInequalitySol
        (fun v ↦ A_y *ᵥ v + q) xStar).mpr hxVI
    have huSol : IsDiscreteObstacleSol A_y f_vec obs_vec (xStar.ofLp + obs_vec) := by
      rw [isDiscreteObstacleSol_iff_isLCPSolution, add_sub_cancel_right]
      exact hdLCP
    exact ⟨xStar.ofLp + obs_vec, huSol, fun u hu ↦ hunique u _ hu huSol⟩

/-- Existence and uniqueness of the variational obstacle solution in `V_h` for a symmetric
$H^1$-coercive bilinear form `a_y`. -/
theorem existsUnique_isVariationalObstacleSol
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h)
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (hsym : ∀ u v, a_y u v = a_y v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V_h, α * ‖v‖ ^ 2 ≤ a_y v v)
    (f : V_h →ₗ[ℝ] ℝ) (obs_h : V_h) :
    ∃! u_h : V_h, IsVariationalObstacleSol basis a_y f obs_h u_h := by
  let obs_vec : Fin N → ℝ := fun i ↦ basis.coord i obs_h
  let f_vec : Fin N → ℝ := fun i ↦ f (basis i)
  have hA : (stiffnessMatrix a_y basis).PosDef :=
    posDef_stiffnessMatrix basis hsym hα hcoer
  obtain ⟨u_vec, hu_sol, hu_uniq⟩ := existsUnique_isDiscreteObstacleSol hA f_vec obs_vec
  have hobs_eq : feExpand basis obs_vec = obs_h := feExpand_coord basis obs_h
  refine ⟨feExpand basis u_vec, ?_, ?_⟩
  · dsimp only
    rw [← hobs_eq, isVariationalObstacleSol_iff_isDiscreteObstacleSol]
    exact hu_sol
  · intro w hw
    have hw_eq : feExpand basis (fun i ↦ basis.coord i w) = w := feExpand_coord basis w
    rw [← hw_eq, ← hobs_eq, isVariationalObstacleSol_iff_isDiscreteObstacleSol] at hw
    rw [← hw_eq, hu_uniq _ hw]

/-- Function-space a priori obstacle-to-solution energy bound (eq. (27)):
`‖obs_h - u_h‖_{A_y} ≤ C_{H^1} ‖f‖_{H^{-1}} + c_{H^1}^{-1} ‖obs_h‖_{H^1}`. -/
theorem energyNorm_obs_h_sub_sol_le
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    {basis : Module.Basis (Fin N) ℝ V_h}
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, a_y u v = a_y v u) (hnonneg : ∀ w, 0 ≤ a_y w w)
    {c_H1 C_H1 : ℝ} (hcH1 : 0 < c_H1) (hCH1 : 0 ≤ C_H1)
    (hnorm_lo : ∀ v : V_h, c_H1 * energyNorm a_y v ≤ ‖v‖)
    (hnorm_hi : ∀ v : V_h, ‖v‖ ≤ C_H1 * energyNorm a_y v)
    (f : StrongDual ℝ V_h) {obs_h u_h : V_h}
    (hsol : IsVariationalObstacleSol basis a_y (f : V_h →ₗ[ℝ] ℝ) obs_h u_h) :
    energyNorm a_y (obs_h - u_h) ≤
      C_H1 * dualHminus1Norm f + (1 / c_H1) * ‖obs_h‖ := by
  have he_nonneg : 0 ≤ energyNorm a_y (obs_h - u_h) := Real.sqrt_nonneg _
  have hvi : f (obs_h - u_h) ≤ a_y u_h (obs_h - u_h) :=
    hsol.2 obs_h (self_mem_variationalObstacleSet basis obs_h)
  have hsplit : energyNorm a_y (obs_h - u_h) ^ 2 =
      -a_y u_h (obs_h - u_h) + a_y obs_h (obs_h - u_h) := by
    rw [energyNorm_sq (hnonneg (obs_h - u_h))]
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have hcs : a_y obs_h (obs_h - u_h) ≤
      energyNorm a_y obs_h * energyNorm a_y (obs_h - u_h) :=
    (le_abs_self _).trans (abs_bilinear_le_energyNorm_mul hsym hnonneg obs_h (obs_h - u_h))
  have hf_bound : -f (obs_h - u_h) ≤
      C_H1 * dualHminus1Norm f * energyNorm a_y (obs_h - u_h) := by
    calc -f (obs_h - u_h) ≤ |f (obs_h - u_h)| := neg_le_abs _
      _ ≤ dualHminus1Norm f * ‖obs_h - u_h‖ := abs_dual_apply_le f (obs_h - u_h)
      _ ≤ dualHminus1Norm f * (C_H1 * energyNorm a_y (obs_h - u_h)) :=
          mul_le_mul_of_nonneg_left (hnorm_hi (obs_h - u_h)) (norm_nonneg f)
      _ = C_H1 * dualHminus1Norm f * energyNorm a_y (obs_h - u_h) := by ring
  have hobs_bound : energyNorm a_y obs_h ≤ (1 / c_H1) * ‖obs_h‖ := by
    rw [one_div_mul_eq_div, le_div_iff₀' hcH1]
    exact hnorm_lo obs_h
  have hquad_bound : energyNorm a_y (obs_h - u_h) ^ 2 ≤
      (C_H1 * dualHminus1Norm f + (1 / c_H1) * ‖obs_h‖) * energyNorm a_y (obs_h - u_h) := by
    calc energyNorm a_y (obs_h - u_h) ^ 2
        = -a_y u_h (obs_h - u_h) + a_y obs_h (obs_h - u_h) := hsplit
      _ ≤ -f (obs_h - u_h) + energyNorm a_y obs_h * energyNorm a_y (obs_h - u_h) := by
          linarith
      _ ≤ C_H1 * dualHminus1Norm f * energyNorm a_y (obs_h - u_h) +
            ((1 / c_H1) * ‖obs_h‖) * energyNorm a_y (obs_h - u_h) := by
          gcongr
      _ = (C_H1 * dualHminus1Norm f + (1 / c_H1) * ‖obs_h‖) *
            energyNorm a_y (obs_h - u_h) := by ring
  rcases eq_or_lt_of_le he_nonneg with h0 | hpos
  · rw [← h0]
    have hf0 : 0 ≤ dualHminus1Norm f := norm_nonneg f
    positivity
  · rw [sq] at hquad_bound
    exact le_of_mul_le_mul_right hquad_bound hpos

/-- Discrete coefficient a priori obstacle-to-solution energy bound (eq. (27)):
`‖obs_vec - u_vec‖_{A_y} ≤ C_{H^1} ‖f‖_{H^{-1}} + c_{H^1}^{-1} ‖obs_h‖_{H^1}`. -/
theorem energyNorm_obs_sub_sol_le
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    {basis : Module.Basis (Fin N) ℝ V_h}
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, a_y u v = a_y v u) (hnonneg : ∀ w, 0 ≤ a_y w w)
    {c_H1 C_H1 : ℝ} (hcH1 : 0 < c_H1) (hCH1 : 0 ≤ C_H1)
    (hnorm_lo : ∀ v : V_h, c_H1 * energyNorm a_y v ≤ ‖v‖)
    (hnorm_hi : ∀ v : V_h, ‖v‖ ≤ C_H1 * energyNorm a_y v)
    (f : StrongDual ℝ V_h) {obs_vec u_vec : Fin N → ℝ}
    (hsol : IsDiscreteObstacleSol (stiffnessMatrix a_y basis)
      (fun i ↦ f (basis i)) obs_vec u_vec) :
    discreteEnergyNorm (stiffnessMatrix a_y basis) (obs_vec - u_vec) ≤
      C_H1 * dualHminus1Norm f + (1 / c_H1) * ‖feExpand basis obs_vec‖ := by
  have hvar : IsVariationalObstacleSol basis a_y (f : V_h →ₗ[ℝ] ℝ)
      (feExpand basis obs_vec) (feExpand basis u_vec) :=
    (isVariationalObstacleSol_iff_isDiscreteObstacleSol basis a_y
      (f : V_h →ₗ[ℝ] ℝ) obs_vec u_vec).mpr hsol
  rw [← energyNorm_feExpand, feExpand_sub]
  exact energyNorm_obs_h_sub_sol_le hsym hnonneg hcH1 hCH1 hnorm_lo hnorm_hi f hvar

end ParametricObstacle

/-! ### Non-Degenerate `Fin 2` Witness -/

section Witness

/-- Concrete non-degenerate `Fin 2` witness with `A_y = diag(2, 2)`, obstacle `obs_vec = ![1, -1]`,
forcing `f_vec = ![0, 2]`, and unique discrete obstacle solution `u_vec = ![1, 1]` exhibiting an
active contact node (`i = 0`, `u_0 = obs_0 = 1`, `(A_y *ᵥ u)_0 = 2 > 0 = f_0`) and a free inactive
node (`i = 1`, `u_1 = 1 > -1 = obs_1`, `(A_y *ᵥ u)_1 = 2 = f_1`). -/
theorem exists_obstacle_lcp_witness_fin_two :
    ∃ (A_y : Matrix (Fin 2) (Fin 2) ℝ) (f_vec obs_vec u_vec : Fin 2 → ℝ),
      A_y.PosDef ∧
      IsDiscreteObstacleSol A_y f_vec obs_vec u_vec ∧
      Complementarity.IsLCPSolution A_y (A_y *ᵥ obs_vec - f_vec) (u_vec - obs_vec) ∧
      u_vec 0 = obs_vec 0 ∧ f_vec 0 < (A_y *ᵥ u_vec) 0 ∧
      obs_vec 1 < u_vec 1 ∧ (A_y *ᵥ u_vec) 1 = f_vec 1 := by
  let A_y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  let f_vec : Fin 2 → ℝ := ![0, 2]
  let obs_vec : Fin 2 → ℝ := ![1, -1]
  let u_vec : Fin 2 → ℝ := ![1, 1]
  have hA : A_y.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hAu : ∀ i : Fin 2, (A_y *ᵥ u_vec) i = 2 := by
    intro i
    fin_cases i <;> simp [A_y, u_vec, mulVec, dotProduct, Fin.sum_univ_two]
  have hsol : IsDiscreteObstacleSol A_y f_vec obs_vec u_vec := by
    rw [isDiscreteObstacleSol_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [obs_vec, u_vec],
      fun i ↦ by fin_cases i <;> simp [hAu 0, hAu 1, f_vec],
      fun i hlt ↦ ?_⟩
    fin_cases i
    · norm_num [obs_vec, u_vec] at hlt
    · simp [hAu 1, f_vec]
  refine ⟨A_y, f_vec, obs_vec, u_vec, hA, hsol,
    (isDiscreteObstacleSol_iff_isLCPSolution A_y f_vec obs_vec u_vec).mp hsol,
    by norm_num [u_vec, obs_vec], by simp [hAu 0, f_vec],
    by norm_num [obs_vec, u_vec], by simp [hAu 1, f_vec]⟩

end Witness

end Papers.arxiv_2504_05026
