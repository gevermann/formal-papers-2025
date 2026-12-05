module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Discrete Velocity Moments, Progenitor Matrices, and Sign States

This module formalizes the foundational objects and linear-algebraic structure of the generalized
particle reduction scheme for the Stochastic Weighted Particle Method (SWPM) from
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
*A generalized reduction scheme for the Stochastic Weighted Particle Method* (`arXiv:2509.13259v1`).

Given a finite ensemble of weighted stochastic particles with velocities in
`EuclideanSpace ℝ (Fin d)` and real weights, we define multi-index monomial evaluations, discrete
velocity moments, moment-preservation relations, the progenitor matrix linear system
$\mathbf{P}\mathbf{w} = \boldsymbol{\mu}$, exact 2D and 3D moment-counting formulas up to order $K$,
the 8-block upper-triangular decomposition of 3D progenitor matrices with invertibility criteria for
diagonal block Types 1–4, and the sign-state compatibility conditions governing positive-weight
particle splitting into quadrants and octants.

## Main declarations

- **2D and 3D Euclidean velocity constructors**:
  - `vel2`, `vel2_ext_iff`, `vel3`, `vel3_add`, `vel3_smul`, `vel3_ext_iff`.
- **Discrete velocity moments and moment preservation**:
  - `momentOrder`, `monomialEval`, `totalWeight`, `particleMoment`,
    `particleMoment_subtype_ne_zero`, `particleMoment_subtype_pos_of_nonneg`,
    `moment2D`, `moment3D`, `PreservesMomentsOn`, `PreservesMomentsUpTo`,
    `preservesMomentsUpTo_two_iff_moment2D`, `preservesMomentsUpTo_three_iff_moment3D`.
- **Progenitor matrix and moment linear system**:
  - `progenitorMatrix`, `momentVec`, `progenitorMatrix_mulVec_apply`,
    `progenitorMatrix_mulVec_eq_momentVec_iff`, `existsUnique_weights_of_isUnit_progenitorMatrix`.
- **Exact moment-counting formulas**:
  - `momentsUpTo`, `card_momentsUpTo`, `card_momentsUpTo_two`,
    `card_momentsUpTo_two_real`, `card_momentsUpTo_three`, `card_momentsUpTo_three_real`.
- **8-block upper-triangular structure and Types 1–4 diagonal blocks**:
  - `BlockTag3D`, `momentBlockTag3D`, `HasBlockSupport3D`,
    `card_momentsUpTo_block_xy`, `card_momentsUpTo_block_xyz`,
    `progenitorMatrix_zero_of_support_mismatch`, `progenitorMatrix_blockTriangular`,
    `isUnit_progenitorMatrix_iff_forall_block3D`, `pureAxisBlock`,
    `pureAxisBlock_eq_vandermonde_transpose_mul_diagonal`, `det_vandermonde_transpose`,
    `det_vandermonde_transpose_eq_sign_mul`, `erratum_vandermonde_det_sign_two`,
    `det_pureAxisBlock`, `isUnit_pureAxisBlock_iff`, `isUnit_progenitorMatrix_type1`,
    `isUnit_progenitorMatrix_type3_xy_iff`, `isUnit_progenitorMatrix_type4_xyz_iff`.
- **Unit signs and quadrant/octant sign-state compatibility**:
  - `unitSign`, `IsSignCompatible`, `isSignCompatible_m110_pos_iff`,
    `isSignCompatible_m110_neg_iff`, `isSignCompatible_m111_pos_iff`,
    `isSignCompatible_m111_neg_iff`, `orthantVel`, `compatibleOctants`,
    `card_compatible_octants_m111`.

## Source correspondence

- `arXiv:2509.13259v1`, Section 1 (Eq. `\eqref{eqn:muPw}`) and Section 2.1
  (`\label{sec:EnsureSolutions}`, Eqs. `\eqref{eqn:MomentOfTriple}`, `\eqref{eqn:Pijv}`, 2D and 3D
  moment counts $N_K^{(2)}$ and $N_K^{(3)}$, Eqs. `\eqref{eqn:muK}`, `\eqref{eqn:muxylexio}`,
  `\eqref{eqn:PwmuK}`, and Types 1–4 diagonal block invertibility criteria).
- `arXiv:2509.13259v1`, Section 2.3.1 (`\label{sec:PosWeightsK2}`, omission of zero-weight reduced
  particles) and Section 2.3.2 (`\label{sec:PosWeightsK3}`, Eqs. `\eqref{signstate}`,
  `\eqref{eq:signM110}`, `\eqref{quadrupsignstate}`).

## Formalization Notes

- In `arXiv:2509.13259v1`, Section 2.1 (lines 438–464), the Type 2 pure-axis block is factored as
  $\mathbf{V} \cdot \mathrm{diag}(v_1, \dots, v_K)$ where $\mathbf{V}_{i,j} = v_j^{i-1}$ for
  $1 \le i, j \le K$ (the transpose $(\mathrm{vandermonde}(u))^{\mathsf{T}}$), and its determinant
  is written as $\det \mathbf{V} = \prod_{0 \le k < l \le K} (v_k - v_l)$ (with lower index $0$ on
  $1$-indexed parameters $v_1, \dots, v_K$ and factor order $v_k - v_l$ rather than $v_l - v_k$).
  For $1$-indexed $(v_1, \dots, v_K)$, the exact Vandermonde determinant is
  $\det \mathbf{V} = \prod_{1 \le k < l \le K} (v_l - v_k)
  = (-1)^{K(K-1)/2} \prod_{1 \le k < l \le K} (v_k - v_l)$ (`det_vandermonde_transpose`,
  `det_vandermonde_transpose_eq_sign_mul`), as verified at $K = 2$, $(v_1, v_2) = (1, 2)$ where
  $\det \mathbf{V} = 1 \neq 1 - 2$ (`erratum_vandermonde_det_sign_two`). Because
  $(-1)^{K(K-1)/2} \neq 0$, the nonvanishing criterion $\det \mathbf{V} \neq 0 \iff
  \forall k \neq l,\, v_k \neq v_l$ and the resulting Type 2 block invertibility characterization
  (`isUnit_pureAxisBlock_iff`) are unaffected.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13259

open scoped Matrix

/-! ### 2D and 3D Euclidean velocity constructors -/

/-- Construct a 2D velocity vector `(vx, vy)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vel2 (vx vy : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![vx, vy]

lemma vel2_def (vx vy : ℝ) : vel2 vx vy = WithLp.toLp 2 ![vx, vy] := by rfl

@[simp, grind =]
lemma vel2_apply_zero (vx vy : ℝ) : vel2 vx vy 0 = vx := by rfl

@[simp, grind =]
lemma vel2_apply_one (vx vy : ℝ) : vel2 vx vy 1 = vy := by rfl

/-- Coordinatewise extensionality for 2D Euclidean velocity vectors. -/
theorem vel2_ext_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]

@[simp]
lemma vel2_zero : vel2 0 0 = 0 := by rw [vel2_ext_iff]; simp

lemma vel2_add (vx₁ vy₁ vx₂ vy₂ : ℝ) :
    vel2 vx₁ vy₁ + vel2 vx₂ vy₂ = vel2 (vx₁ + vx₂) (vy₁ + vy₂) := by
  rw [vel2_ext_iff]; simp

lemma vel2_smul (c vx vy : ℝ) : c • vel2 vx vy = vel2 (c * vx) (c * vy) := by
  rw [vel2_ext_iff]; simp

@[simp]
lemma vel2_inj {vx₁ vy₁ vx₂ vy₂ : ℝ} :
    vel2 vx₁ vy₁ = vel2 vx₂ vy₂ ↔ vx₁ = vx₂ ∧ vy₁ = vy₂ := by
  rw [vel2_ext_iff]; simp

/-- Construct a 3D velocity vector `(vx, vy, vz)` in `EuclideanSpace ℝ (Fin 3)`. -/
def vel3 (vx vy vz : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![vx, vy, vz]

lemma vel3_def (vx vy vz : ℝ) : vel3 vx vy vz = WithLp.toLp 2 ![vx, vy, vz] := by rfl

@[simp, grind =]
lemma vel3_apply_zero (vx vy vz : ℝ) : vel3 vx vy vz 0 = vx := by rfl

@[simp, grind =]
lemma vel3_apply_one (vx vy vz : ℝ) : vel3 vx vy vz 1 = vy := by rfl

@[simp, grind =]
lemma vel3_apply_two (vx vy vz : ℝ) : vel3 vx vy vz 2 = vz := by rfl

/-- Coordinatewise extensionality for 3D Euclidean velocity vectors. -/
theorem vel3_ext_iff {u v : EuclideanSpace ℝ (Fin 3)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
  rw [PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

@[simp]
lemma vel3_zero : vel3 0 0 0 = 0 := by rw [vel3_ext_iff]; simp

/-- Coordinatewise addition for `vel3`. -/
theorem vel3_add (vx₁ vy₁ vz₁ vx₂ vy₂ vz₂ : ℝ) :
    vel3 vx₁ vy₁ vz₁ + vel3 vx₂ vy₂ vz₂ = vel3 (vx₁ + vx₂) (vy₁ + vy₂) (vz₁ + vz₂) := by
  rw [vel3_ext_iff]; simp

/-- Scalar multiplication for `vel3`. -/
theorem vel3_smul (c vx vy vz : ℝ) :
    c • vel3 vx vy vz = vel3 (c * vx) (c * vy) (c * vz) := by
  rw [vel3_ext_iff]; simp

@[simp]
lemma vel3_inj {vx₁ vy₁ vz₁ vx₂ vy₂ vz₂ : ℝ} :
    vel3 vx₁ vy₁ vz₁ = vel3 vx₂ vy₂ vz₂ ↔ vx₁ = vx₂ ∧ vy₁ = vy₂ ∧ vz₁ = vz₂ := by
  rw [vel3_ext_iff]; simp

/-! ### Discrete velocity moments and moment preservation -/

/-- Total order $\sum_{a=0}^{d-1} k_a$ of a velocity moment multi-index. -/
def momentOrder {d : ℕ} (k : Fin d → ℕ) : ℕ :=
  ∑ a : Fin d, k a

lemma momentOrder_def {d : ℕ} (k : Fin d → ℕ) : momentOrder k = ∑ a : Fin d, k a := by rfl

@[simp, grind =]
lemma momentOrder_zero {d : ℕ} : momentOrder (0 : Fin d → ℕ) = 0 := by simp [momentOrder]

@[simp, grind =]
lemma momentOrder_eq_zero_iff {d : ℕ} {k : Fin d → ℕ} : momentOrder k = 0 ↔ k = 0 := by
  simp [momentOrder, funext_iff]

@[simp, grind =]
lemma momentOrder_fin2 (kx ky : ℕ) : momentOrder ![kx, ky] = kx + ky := by
  simp [momentOrder, Fin.sum_univ_two]

@[simp, grind =]
lemma momentOrder_fin3 (kx ky kz : ℕ) : momentOrder ![kx, ky, kz] = kx + ky + kz := by
  simp [momentOrder, Fin.sum_univ_three, add_assoc]

/-- Monomial $\prod_{a=0}^{d-1} v_a^{k_a}$ evaluated at velocity $v$ with convention $0^0 = 1$. -/
def monomialEval {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℕ) : ℝ :=
  ∏ a : Fin d, (v a) ^ (k a)

lemma monomialEval_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℕ) :
    monomialEval v k = ∏ a : Fin d, (v a) ^ (k a) := by rfl

@[simp, grind =]
lemma monomialEval_zero {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : monomialEval v 0 = 1 := by
  simp [monomialEval]

@[simp, grind =]
lemma monomialEval_fin2 (v : EuclideanSpace ℝ (Fin 2)) (kx ky : ℕ) :
    monomialEval v ![kx, ky] = (v 0) ^ kx * (v 1) ^ ky := by
  simp [monomialEval, Fin.prod_univ_two]

@[simp, grind =]
lemma monomialEval_fin3 (v : EuclideanSpace ℝ (Fin 3)) (kx ky kz : ℕ) :
    monomialEval v ![kx, ky, kz] = (v 0) ^ kx * (v 1) ^ ky * (v 2) ^ kz := by
  simp [monomialEval, Fin.prod_univ_three, mul_assoc]

/-- If coordinate $a$ of $v$ vanishes and $k_a \neq 0$, then the monomial vanishes. -/
theorem monomialEval_eq_zero_of_coord_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {k : Fin d → ℕ} {a : Fin d} (hv : v a = 0) (hk : k a ≠ 0) :
    monomialEval v k = 0 := by
  rw [monomialEval_def]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hv, zero_pow hk])

/-- At zero velocity, every nonzero-order monomial vanishes. -/
theorem monomialEval_zero_vel_of_ne_zero {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) :
    monomialEval (0 : EuclideanSpace ℝ (Fin d)) k = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, k a ≠ 0 := Function.ne_iff.mp hk
  exact monomialEval_eq_zero_of_coord_zero rfl ha

lemma monomialEval_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℕ) :
    monomialEval (c • v) k = c ^ momentOrder k * monomialEval v k := by
  simp only [monomialEval_def, momentOrder_def, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Total weight $\sum_{j} w_j$ of a finite particle ensemble. -/
def totalWeight {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  ∑ j : ι, w j

lemma totalWeight_def {ι : Type*} [Fintype ι] (w : ι → ℝ) : totalWeight w = ∑ j : ι, w j := by rfl

@[simp, grind =]
lemma totalWeight_zero {ι : Type*} [Fintype ι] : totalWeight (0 : ι → ℝ) = 0 := by
  simp [totalWeight]

/-- Scaling all particle weights by $c$ scales `totalWeight` by $c$. -/
theorem totalWeight_smul {ι : Type*} [Fintype ι] (c : ℝ) (w : ι → ℝ) :
    totalWeight (c • w) = c * totalWeight w := by
  simp [totalWeight, Finset.mul_sum]

/-- Reindexing a particle ensemble by an equivalence preserves `totalWeight`. -/
theorem totalWeight_congr_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) :
    totalWeight (w ∘ e) = totalWeight w :=
  Fintype.sum_equiv e (w ∘ e) w fun _ ↦ rfl

/-- Positive particle weights on a nonempty index type have positive total weight. -/
theorem totalWeight_pos_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) : 0 < totalWeight w :=
  Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty

/-- Discrete velocity moment $\sum_{j} w_j \prod_{a=0}^{d-1} v_{j,a}^{k_a}$ of a particle group. -/
def particleMoment {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∑ j : ι, w j * monomialEval (v j) k

lemma particleMoment_def {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (k : Fin d → ℕ) :
    particleMoment v w k = ∑ j : ι, w j * monomialEval (v j) k := by rfl

@[simp, grind =]
lemma particleMoment_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    particleMoment v w 0 = totalWeight w := by
  simp [particleMoment, totalWeight]

/-- Scaling all weights by $c$ scales every discrete particle moment by $c$. -/
theorem particleMoment_smul_weights {ι : Type*} [Fintype ι] {d : ℕ}
    (c : ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (k : Fin d → ℕ) :
    particleMoment v (c • w) k = c * particleMoment v w k := by
  simp [particleMoment, mul_assoc, Finset.mul_sum]

/-- Reindexing particles by an equivalence preserves all discrete velocity moments. -/
theorem particleMoment_congr_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ}
    (e : ι₁ ≃ ι₂) (v : ι₂ → EuclideanSpace ℝ (Fin d)) (w : ι₂ → ℝ) (k : Fin d → ℕ) :
    particleMoment (v ∘ e) (w ∘ e) k = particleMoment v w k :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Discrete moments of a disjoint union of two particle groups add. -/
theorem particleMoment_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ}
    (v₁ : ι₁ → EuclideanSpace ℝ (Fin d)) (v₂ : ι₂ → EuclideanSpace ℝ (Fin d))
    (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (k : Fin d → ℕ) :
    particleMoment (Sum.elim v₁ v₂) (Sum.elim w₁ w₂) k =
      particleMoment v₁ w₁ k + particleMoment v₂ w₂ k := by
  simp [particleMoment, Fintype.sum_sum_type]

/-- Omitting zero-weight particles preserves every discrete velocity moment. -/
theorem particleMoment_subtype_ne_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) [Fintype {j : ι // w j ≠ 0}]
    (k : Fin d → ℕ) :
    particleMoment (fun j : {j : ι // w j ≠ 0} ↦ v j.1)
      (fun j : {j : ι // w j ≠ 0} ↦ w j.1) k = particleMoment v w k := by
  classical
  let e : {j : ι // w j ≠ 0} ⊕ {j : ι // ¬ w j ≠ 0} ≃ ι := Equiv.sumCompl (fun j ↦ w j ≠ 0)
  rw [← particleMoment_congr_equiv e v w k]
  have hsum := particleMoment_sum_elim
    (fun j : {j : ι // w j ≠ 0} ↦ v j.1) (fun j : {j : ι // ¬ w j ≠ 0} ↦ v j.1)
    (fun j : {j : ι // w j ≠ 0} ↦ w j.1) (fun j : {j : ι // ¬ w j ≠ 0} ↦ w j.1) k
  have hv : v ∘ e = Sum.elim (fun j : {j : ι // w j ≠ 0} ↦ v j.1)
      (fun j : {j : ι // ¬ w j ≠ 0} ↦ v j.1) := by ext x; cases x <;> rfl
  have hw : w ∘ e = Sum.elim (fun j : {j : ι // w j ≠ 0} ↦ w j.1)
      (fun j : {j : ι // ¬ w j ≠ 0} ↦ w j.1) := by ext x; cases x <;> rfl
  have hz : particleMoment (fun j : {j : ι // ¬ w j ≠ 0} ↦ v j.1)
      (fun j : {j : ι // ¬ w j ≠ 0} ↦ w j.1) k = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : w j.1 = 0 := not_not.mp j.2
      simp [hj]
  rw [hv, hw, hsum, hz, add_zero]

/-- For nonnegative weights, restricting to positive-weight particles preserves all moments. -/
theorem particleMoment_subtype_pos_of_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    [Fintype {j : ι // 0 < w j}] (k : Fin d → ℕ) :
    particleMoment (fun j : {j : ι // 0 < w j} ↦ v j.1)
      (fun j : {j : ι // 0 < w j} ↦ w j.1) k = particleMoment v w k := by
  classical
  let e : {j : ι // 0 < w j} ≃ {j : ι // w j ≠ 0} :=
    Equiv.subtypeEquivRight fun j ↦ (hw j).lt_iff_ne'
  exact (particleMoment_congr_equiv e
    (fun j : {j : ι // w j ≠ 0} ↦ v j.1)
    (fun j : {j : ι // w j ≠ 0} ↦ w j.1) k).trans (particleMoment_subtype_ne_zero v w k)

/-- Two-dimensional velocity moment $M_{k_x k_y} = \sum_j w_j v_{x,j}^{k_x} v_{y,j}^{k_y}$. -/
def moment2D {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) (kx ky : ℕ) : ℝ :=
  particleMoment v w ![kx, ky]

lemma moment2D_def {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) (kx ky : ℕ) :
    moment2D v w kx ky = particleMoment v w ![kx, ky] := by rfl

/-- Explicit coordinate sum formula for `moment2D`. -/
theorem moment2D_eq_sum {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) (kx ky : ℕ) :
    moment2D v w kx ky = ∑ j : ι, w j * ((v j 0) ^ kx * (v j 1) ^ ky) := by
  simp [moment2D, particleMoment]

@[simp]
lemma moment2D_zero_zero {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) :
    moment2D v w 0 0 = totalWeight w := by
  have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [moment2D_def, h0, particleMoment_zero]

/-- Three-dimensional velocity moment
$M_{k_x k_y k_z} = \sum_j w_j v_{x,j}^{k_x} v_{y,j}^{k_y} v_{z,j}^{k_z}$. -/
def moment3D {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) (kx ky kz : ℕ) : ℝ :=
  particleMoment v w ![kx, ky, kz]

lemma moment3D_def {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) (kx ky kz : ℕ) :
    moment3D v w kx ky kz = particleMoment v w ![kx, ky, kz] := by rfl

/-- Explicit coordinate sum formula for `moment3D`. -/
theorem moment3D_eq_sum {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) (kx ky kz : ℕ) :
    moment3D v w kx ky kz = ∑ j : ι, w j * ((v j 0) ^ kx * (v j 1) ^ ky * (v j 2) ^ kz) := by
  simp [moment3D, particleMoment]

@[simp]
lemma moment3D_zero_zero_zero {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) :
    moment3D v w 0 0 0 = totalWeight w := by
  have h0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [moment3D_def, h0, particleMoment_zero]

section Preservation

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {d : ℕ}

/-- Agreement of discrete velocity moments on a prescribed set $S$ of multi-indices. -/
def PreservesMomentsOn (S : Set (Fin d → ℕ))
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin d)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin d)) (wRed : ι₂ → ℝ) : Prop :=
  ∀ k ∈ S, particleMoment vRed wRed k = particleMoment vOrig wOrig k

lemma preservesMomentsOn_def (S : Set (Fin d → ℕ))
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin d)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin d)) (wRed : ι₂ → ℝ) :
    PreservesMomentsOn S vOrig wOrig vRed wRed =
      (∀ k ∈ S, particleMoment vRed wRed k = particleMoment vOrig wOrig k) := by rfl

@[simp, grind =]
lemma preservesMomentsOn_iff {S : Set (Fin d → ℕ)}
    {vOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {vRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ} :
    PreservesMomentsOn S vOrig wOrig vRed wRed ↔
      ∀ k ∈ S, particleMoment vRed wRed k = particleMoment vOrig wOrig k := by rfl

lemma PreservesMomentsOn.refl (S : Set (Fin d → ℕ))
    (v : ι₁ → EuclideanSpace ℝ (Fin d)) (w : ι₁ → ℝ) :
    PreservesMomentsOn S v w v w := fun _ _ ↦ rfl

lemma PreservesMomentsOn.symm {S : Set (Fin d → ℕ)}
    {v₁ : ι₁ → EuclideanSpace ℝ (Fin d)} {w₁ : ι₁ → ℝ}
    {v₂ : ι₂ → EuclideanSpace ℝ (Fin d)} {w₂ : ι₂ → ℝ}
    (h : PreservesMomentsOn S v₁ w₁ v₂ w₂) :
    PreservesMomentsOn S v₂ w₂ v₁ w₁ := fun k hk ↦ (h k hk).symm

lemma PreservesMomentsOn.trans {S : Set (Fin d → ℕ)}
    {v₁ : ι₁ → EuclideanSpace ℝ (Fin d)} {w₁ : ι₁ → ℝ}
    {v₂ : ι₂ → EuclideanSpace ℝ (Fin d)} {w₂ : ι₂ → ℝ}
    {v₃ : ι₃ → EuclideanSpace ℝ (Fin d)} {w₃ : ι₃ → ℝ}
    (h₁₂ : PreservesMomentsOn S v₁ w₁ v₂ w₂) (h₂₃ : PreservesMomentsOn S v₂ w₂ v₃ w₃) :
    PreservesMomentsOn S v₁ w₁ v₃ w₃ := fun k hk ↦ (h₂₃ k hk).trans (h₁₂ k hk)

lemma PreservesMomentsOn.mono {S₁ S₂ : Set (Fin d → ℕ)} (hS : S₁ ⊆ S₂)
    {vOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {vRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ}
    (h : PreservesMomentsOn S₂ vOrig wOrig vRed wRed) :
    PreservesMomentsOn S₁ vOrig wOrig vRed wRed := fun k hk ↦ h k (hS hk)

/-- Agreement of all discrete velocity moments of total order at most $K$. -/
def PreservesMomentsUpTo (K : ℕ)
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin d)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin d)) (wRed : ι₂ → ℝ) : Prop :=
  ∀ k : Fin d → ℕ, momentOrder k ≤ K →
    particleMoment vRed wRed k = particleMoment vOrig wOrig k

lemma preservesMomentsUpTo_def (K : ℕ)
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin d)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin d)) (wRed : ι₂ → ℝ) :
    PreservesMomentsUpTo K vOrig wOrig vRed wRed =
      (∀ k : Fin d → ℕ, momentOrder k ≤ K →
        particleMoment vRed wRed k = particleMoment vOrig wOrig k) := by rfl

@[simp, grind =]
lemma preservesMomentsUpTo_iff {K : ℕ}
    {vOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {vRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ} :
    PreservesMomentsUpTo K vOrig wOrig vRed wRed ↔
      ∀ k : Fin d → ℕ, momentOrder k ≤ K →
        particleMoment vRed wRed k = particleMoment vOrig wOrig k := by rfl

lemma PreservesMomentsUpTo.refl (K : ℕ)
    (v : ι₁ → EuclideanSpace ℝ (Fin d)) (w : ι₁ → ℝ) :
    PreservesMomentsUpTo K v w v w := fun _ _ ↦ rfl

lemma PreservesMomentsUpTo.symm {K : ℕ}
    {v₁ : ι₁ → EuclideanSpace ℝ (Fin d)} {w₁ : ι₁ → ℝ}
    {v₂ : ι₂ → EuclideanSpace ℝ (Fin d)} {w₂ : ι₂ → ℝ}
    (h : PreservesMomentsUpTo K v₁ w₁ v₂ w₂) :
    PreservesMomentsUpTo K v₂ w₂ v₁ w₁ := fun k hk ↦ (h k hk).symm

lemma PreservesMomentsUpTo.trans {K : ℕ}
    {v₁ : ι₁ → EuclideanSpace ℝ (Fin d)} {w₁ : ι₁ → ℝ}
    {v₂ : ι₂ → EuclideanSpace ℝ (Fin d)} {w₂ : ι₂ → ℝ}
    {v₃ : ι₃ → EuclideanSpace ℝ (Fin d)} {w₃ : ι₃ → ℝ}
    (h₁₂ : PreservesMomentsUpTo K v₁ w₁ v₂ w₂) (h₂₃ : PreservesMomentsUpTo K v₂ w₂ v₃ w₃) :
    PreservesMomentsUpTo K v₁ w₁ v₃ w₃ := fun k hk ↦ (h₂₃ k hk).trans (h₁₂ k hk)

lemma PreservesMomentsUpTo.mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {vOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {vRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ}
    (h : PreservesMomentsUpTo K₂ vOrig wOrig vRed wRed) :
    PreservesMomentsUpTo K₁ vOrig wOrig vRed wRed := fun k hk ↦ h k (hk.trans hK)

lemma PreservesMomentsUpTo.totalWeight_eq {K : ℕ}
    {vOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {vRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ}
    (h : PreservesMomentsUpTo K vOrig wOrig vRed wRed) :
    totalWeight wRed = totalWeight wOrig := by simpa using h 0 (by simp)

/-- Omitting zero-weight reduced particles preserves `PreservesMomentsUpTo`. -/
theorem preservesMomentsUpTo_subtype_ne_zero (K : ℕ)
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin d)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin d)) (wRed : ι₂ → ℝ)
    [Fintype {j : ι₂ // wRed j ≠ 0}] :
    PreservesMomentsUpTo K vOrig wOrig
      (fun j : {j : ι₂ // wRed j ≠ 0} ↦ vRed j.1)
      (fun j : {j : ι₂ // wRed j ≠ 0} ↦ wRed j.1) ↔
      PreservesMomentsUpTo K vOrig wOrig vRed wRed := by
  simp only [preservesMomentsUpTo_iff, particleMoment_subtype_ne_zero]

/-- Restricting nonnegative reduced weights to positive weights preserves `PreservesMomentsUpTo`. -/
theorem preservesMomentsUpTo_subtype_pos_of_nonneg (K : ℕ)
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin d)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin d)) {wRed : ι₂ → ℝ}
    (hw : ∀ j, 0 ≤ wRed j) [Fintype {j : ι₂ // 0 < wRed j}] :
    PreservesMomentsUpTo K vOrig wOrig
      (fun j : {j : ι₂ // 0 < wRed j} ↦ vRed j.1)
      (fun j : {j : ι₂ // 0 < wRed j} ↦ wRed j.1) ↔
      PreservesMomentsUpTo K vOrig wOrig vRed wRed := by
  simp only [preservesMomentsUpTo_iff, particleMoment_subtype_pos_of_nonneg vRed hw]

/-- In 2D, `PreservesMomentsUpTo K` is equivalent to preserving `moment2D` for `kx + ky ≤ K`. -/
theorem preservesMomentsUpTo_two_iff_moment2D (K : ℕ)
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin 2)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin 2)) (wRed : ι₂ → ℝ) :
    PreservesMomentsUpTo K vOrig wOrig vRed wRed ↔
      ∀ kx ky : ℕ, kx + ky ≤ K → moment2D vRed wRed kx ky = moment2D vOrig wOrig kx ky := by
  refine ⟨fun h kx ky hle ↦ h ![kx, ky] (by simpa using hle), fun h k hk ↦ ?_⟩
  have hk_eq : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
  rw [hk_eq] at hk ⊢
  exact h (k 0) (k 1) (by simpa using hk)

/-- In 3D, `PreservesMomentsUpTo K` is equivalent to preserving `moment3D` up to order `K`. -/
theorem preservesMomentsUpTo_three_iff_moment3D (K : ℕ)
    (vOrig : ι₁ → EuclideanSpace ℝ (Fin 3)) (wOrig : ι₁ → ℝ)
    (vRed : ι₂ → EuclideanSpace ℝ (Fin 3)) (wRed : ι₂ → ℝ) :
    PreservesMomentsUpTo K vOrig wOrig vRed wRed ↔
      ∀ kx ky kz : ℕ, kx + ky + kz ≤ K →
        moment3D vRed wRed kx ky kz = moment3D vOrig wOrig kx ky kz := by
  refine ⟨fun h kx ky kz hle ↦ h ![kx, ky, kz] (by simpa using hle), fun h k hk ↦ ?_⟩
  have hk_eq : k = ![k 0, k 1, k 2] := by ext i; fin_cases i <;> rfl
  rw [hk_eq] at hk ⊢
  exact h (k 0) (k 1) (k 2) (by simpa using hk)

end Preservation

/-! ### Progenitor matrix and moment linear system -/

/-- Progenitor matrix $\mathbf{P}$ with $(i, j)$-entry equal to `monomialEval (vRed j) (κ i)`. -/
def progenitorMatrix {rowIdx colIdx : Type*} {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vRed : colIdx → EuclideanSpace ℝ (Fin d)) :
    Matrix rowIdx colIdx ℝ :=
  Matrix.of fun i j ↦ monomialEval (vRed j) (κ i)

lemma progenitorMatrix_def {rowIdx colIdx : Type*} {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vRed : colIdx → EuclideanSpace ℝ (Fin d)) :
    progenitorMatrix κ vRed = Matrix.of fun i j ↦ monomialEval (vRed j) (κ i) := by rfl

@[simp, grind =]
lemma progenitorMatrix_apply {rowIdx colIdx : Type*} {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vRed : colIdx → EuclideanSpace ℝ (Fin d))
    (i : rowIdx) (j : colIdx) :
    progenitorMatrix κ vRed i j = monomialEval (vRed j) (κ i) := by rfl

/-- Target moment vector $\boldsymbol{\mu}$ of an original particle group indexed by $\kappa$. -/
def momentVec {rowIdx ι : Type*} [Fintype ι] {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vOrig : ι → EuclideanSpace ℝ (Fin d)) (wOrig : ι → ℝ) :
    rowIdx → ℝ :=
  fun i ↦ particleMoment vOrig wOrig (κ i)

lemma momentVec_def {rowIdx ι : Type*} [Fintype ι] {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vOrig : ι → EuclideanSpace ℝ (Fin d)) (wOrig : ι → ℝ) :
    momentVec κ vOrig wOrig = fun i ↦ particleMoment vOrig wOrig (κ i) := by rfl

@[simp, grind =]
lemma momentVec_apply {rowIdx ι : Type*} [Fintype ι] {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vOrig : ι → EuclideanSpace ℝ (Fin d)) (wOrig : ι → ℝ)
    (i : rowIdx) :
    momentVec κ vOrig wOrig i = particleMoment vOrig wOrig (κ i) := by rfl

/-- Product $(\mathbf{P}\mathbf{w})_i$ evaluates the $\kappa_i$-moment of reduced particles. -/
@[simp, grind =]
theorem progenitorMatrix_mulVec_apply {rowIdx colIdx : Type*} [Fintype colIdx] {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ)) (vRed : colIdx → EuclideanSpace ℝ (Fin d))
    (wRed : colIdx → ℝ) (i : rowIdx) :
    (progenitorMatrix κ vRed *ᵥ wRed) i = particleMoment vRed wRed (κ i) := by
  simp only [Matrix.mulVec, dotProduct, progenitorMatrix_apply, particleMoment_def, mul_comm]

/-- $\mathbf{P}\mathbf{w} = \boldsymbol{\mu}$ holds iff moments in `Set.range κ` are preserved. -/
theorem progenitorMatrix_mulVec_eq_momentVec_iff {rowIdx colIdx ι : Type*}
    [Fintype colIdx] [Fintype ι] {d : ℕ}
    (κ : rowIdx → (Fin d → ℕ))
    (vOrig : ι → EuclideanSpace ℝ (Fin d)) (wOrig : ι → ℝ)
    (vRed : colIdx → EuclideanSpace ℝ (Fin d)) (wRed : colIdx → ℝ) :
    progenitorMatrix κ vRed *ᵥ wRed = momentVec κ vOrig wOrig ↔
      PreservesMomentsOn (Set.range κ) vOrig wOrig vRed wRed := by
  rw [preservesMomentsOn_iff]
  constructor
  · rintro h _ ⟨i, rfl⟩
    simpa using congr_fun h i
  · intro h
    ext i
    simpa using h (κ i) ⟨i, rfl⟩

lemma isUnit_progenitorMatrix_iff_det_ne_zero {idx : Type*} [Fintype idx] [DecidableEq idx] {d : ℕ}
    (κ : idx → (Fin d → ℕ)) (vRed : idx → EuclideanSpace ℝ (Fin d)) :
    IsUnit (progenitorMatrix κ vRed) ↔ (progenitorMatrix κ vRed).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- When the square progenitor matrix $\mathbf{P}$ is invertible, there is a unique weight vector
solving $\mathbf{P}\mathbf{w} = \boldsymbol{\mu}$. -/
theorem existsUnique_weights_of_isUnit_progenitorMatrix {idx ι : Type*}
    [Fintype idx] [DecidableEq idx] [Fintype ι] {d : ℕ}
    (κ : idx → (Fin d → ℕ))
    (vOrig : ι → EuclideanSpace ℝ (Fin d)) (wOrig : ι → ℝ)
    (vRed : idx → EuclideanSpace ℝ (Fin d))
    (hP : IsUnit (progenitorMatrix κ vRed)) :
    ∃! wRed : idx → ℝ, progenitorMatrix κ vRed *ᵥ wRed = momentVec κ vOrig wOrig := by
  have hdet : IsUnit (progenitorMatrix κ vRed).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  refine ⟨(progenitorMatrix κ vRed)⁻¹ *ᵥ momentVec κ vOrig wOrig, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-! ### Finite sets of moment multi-indices and exact counting formulas -/

/-- Finite set of all $d$-dimensional moment multi-indices of total order at most $K$. -/
def momentsUpTo (d K : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (K + 1)).biUnion (Finset.Nat.antidiagonalTuple d)

lemma momentsUpTo_def (d K : ℕ) :
    momentsUpTo d K = (Finset.range (K + 1)).biUnion (Finset.Nat.antidiagonalTuple d) := by rfl

@[simp, grind =]
lemma mem_momentsUpTo_iff {d K : ℕ} {k : Fin d → ℕ} :
    k ∈ momentsUpTo d K ↔ momentOrder k ≤ K := by
  simp only [momentsUpTo, Finset.mem_biUnion, Finset.mem_range,
    Finset.Nat.mem_antidiagonalTuple, momentOrder_def]
  exact ⟨fun ⟨n, hn, hk⟩ ↦ by omega, fun hk ↦ ⟨∑ i, k i, by omega, rfl⟩⟩

private lemma card_antidiagonalTuple (d n : ℕ) :
    (Finset.Nat.antidiagonalTuple (d + 1) n).card = Nat.choose (n + d) d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    induction n with
    | zero => simp [Finset.Nat.antidiagonalTuple_zero_right]
    | succ n ihn =>
      let f1 : (Fin (d + 1) → ℕ) → Fin (d + 2) → ℕ := fun a ↦ Fin.cons 0 a
      let f2 : (Fin (d + 2) → ℕ) → Fin (d + 2) → ℕ := fun k ↦ Fin.cons (k 0 + 1) (Fin.tail k)
      have hpart : Finset.Nat.antidiagonalTuple (d + 2) (n + 1) =
          (Finset.Nat.antidiagonalTuple (d + 1) (n + 1)).image f1 ∪
            (Finset.Nat.antidiagonalTuple (d + 2) n).image f2 := by
        ext k
        simp only [Finset.mem_union, Finset.mem_image, Finset.Nat.mem_antidiagonalTuple, f1, f2]
        refine ⟨fun hk ↦ ?_, ?_⟩
        · obtain h0 | hpos := Nat.eq_zero_or_pos (k 0)
          · refine Or.inl ⟨Fin.tail k, ?_, ?_⟩
            · have hcs := Fin.sum_univ_succ k
              rw [h0, zero_add] at hcs
              exact hcs.symm.trans hk
            · nth_rw 2 [← Fin.cons_self_tail k]; rw [h0]
          · refine Or.inr ⟨Fin.cons (k 0 - 1) (Fin.tail k), ?_, ?_⟩
            · rw [Fin.sum_univ_succ] at hk
              rw [Fin.sum_cons]
              change k 0 - 1 + ∑ x : Fin (d + 1), k x.succ = n
              omega
            · ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
              simp [Nat.sub_add_cancel hpos]
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · simp [Fin.sum_cons, ht]
          · rw [Fin.sum_univ_succ] at ht
            rw [Fin.sum_cons]
            change t 0 + 1 + ∑ x : Fin (d + 1), t x.succ = n + 1
            omega
      have hdisj : Disjoint ((Finset.Nat.antidiagonalTuple (d + 1) (n + 1)).image f1)
          ((Finset.Nat.antidiagonalTuple (d + 2) n).image f2) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
        have h0 := congr_fun (ha.trans hb.symm) 0
        simp [f1, f2] at h0
      have hinj1 : Function.Injective f1 := fun a b hab ↦
        funext fun j ↦ by simpa [f1] using congr_fun hab j.succ
      have hinj2 : Function.Injective f2 := by
        intro a b hab; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [f2] using congr_fun hab 0
        · simpa [f2, Fin.tail] using congr_fun hab j.succ
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, ih (n + 1), ihn]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ (n + d + 1) d).symm

/-- Exact stars-and-bars count of moment multi-indices of order at most $K$ in dimension $d$. -/
theorem card_momentsUpTo (d K : ℕ) : (momentsUpTo d K).card = Nat.choose (K + d) d := by
  induction K with
  | zero =>
    have h0 : momentsUpTo d 0 = {0} := by ext k; simp [mem_momentsUpTo_iff]
    simp [h0]
  | succ K ih =>
    have hunion :
        momentsUpTo d (K + 1) = momentsUpTo d K ∪ Finset.Nat.antidiagonalTuple d (K + 1) := by
      ext k
      simp only [mem_momentsUpTo_iff, Finset.mem_union, Finset.Nat.mem_antidiagonalTuple,
        momentOrder_def]; omega
    have hdisj : Disjoint (momentsUpTo d K) (Finset.Nat.antidiagonalTuple d (K + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [mem_momentsUpTo_iff, momentOrder_def] at hk1
      rw [Finset.Nat.mem_antidiagonalTuple] at hk2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih]
    cases d with
    | zero => simp
    | succ d =>
      rw [card_antidiagonalTuple d (K + 1)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ (K + d + 1) d).symm

/-- Binomial-coefficient form of the 2D moment count $N_K^{(2)} = \binom{K+2}{2}$. -/
theorem card_momentsUpTo_two_choose (K : ℕ) : (momentsUpTo 2 K).card = Nat.choose (K + 2) 2 :=
  card_momentsUpTo 2 K

/-- Exact 2D moment-counting formula $N_K^{(2)} = 1 + 2K + K(K-1)/2$. -/
theorem card_momentsUpTo_two (K : ℕ) :
    (momentsUpTo 2 K).card = 1 + 2 * K + K * (K - 1) / 2 := by
  rw [card_momentsUpTo_two_choose, Nat.choose_two_right]
  obtain _ | K := K
  · rfl
  · obtain ⟨m, hm⟩ := Nat.even_mul_pred_self (K + 1)
    have hsub1 : K + 1 - 1 = K := rfl
    have hsub2 : K + 1 + 2 - 1 = K + 2 := rfl
    rw [hsub1] at hm ⊢
    rw [hsub2]
    have hdiv1 : (K + 1) * K / 2 = m := by omega
    have hdiv2 : (K + 1 + 2) * (K + 2) / 2 = 1 + 2 * (K + 1) + m := by
      have h2 : (K + 1 + 2) * (K + 2) = 2 * (1 + 2 * (K + 1)) + (K + 1) * K := by ring
      omega
    rw [hdiv1, hdiv2]

/-- Real-valued 2D moment-counting formula $N_K^{(2)} = 1 + 2K + K(K-1)/2$. -/
theorem card_momentsUpTo_two_real (K : ℕ) :
    ((momentsUpTo 2 K).card : ℝ) = 1 + 2 * (K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  obtain _ | K := K
  · simp [card_momentsUpTo_two]
  · rw [card_momentsUpTo_two]
    obtain ⟨m, hm⟩ := Nat.even_mul_pred_self (K + 1)
    have hsub : K + 1 - 1 = K := rfl
    rw [hsub] at hm ⊢
    have hdiv : (K + 1) * K / 2 = m := by omega
    rw [hdiv]; push_cast
    have hmR : ((K : ℝ) + 1) * (K : ℝ) = (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
    linarith

/-- Binomial-coefficient form of the 3D moment count $N_K^{(3)} = \binom{K+3}{3}$. -/
theorem card_momentsUpTo_three_choose (K : ℕ) : (momentsUpTo 3 K).card = Nat.choose (K + 3) 3 :=
  card_momentsUpTo 3 K

private lemma choose_three_mul_six (n : ℕ) : Nat.choose n 3 * 6 = n * (n - 1) * (n - 2) := by
  obtain _ | _ | _ | m := n
  · rfl
  · rfl
  · rfl
  · have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left 3 m)
    have hc' : Nat.choose (m + 3) 3 * 6 * m.factorial =
        (m + 3) * (m + 2) * (m + 1) * m.factorial := by
      simpa [Nat.factorial_succ, Nat.factorial, Nat.mul_assoc] using hc
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) hc'

private lemma choose_three_eq (n : ℕ) : Nat.choose n 3 = n * (n - 1) * (n - 2) / 6 := by
  have h := choose_three_mul_six n
  omega

/-- Exact 3D moment-counting formula
$N_K^{(3)} = 1 + 3K + 3\frac{K(K-1)}{2} + \frac{K(K-1)(K-2)}{6}$. -/
theorem card_momentsUpTo_three (K : ℕ) :
    (momentsUpTo 3 K).card =
      1 + 3 * K + 3 * (K * (K - 1) / 2) + K * (K - 1) * (K - 2) / 6 := by
  rw [card_momentsUpTo_three_choose]
  obtain _ | _ | K := K
  · decide
  · decide
  · obtain ⟨a, ha⟩ := Nat.even_mul_pred_self (K + 2)
    have hb := choose_three_mul_six (K + 2)
    have hc := choose_three_mul_six (K + 5)
    have hs1 : K + 2 - 1 = K + 1 := rfl
    have hs2 : K + 2 - 2 = K := rfl
    have hs3 : K + 5 - 1 = K + 4 := rfl
    have hs4 : K + 5 - 2 = K + 3 := rfl
    rw [hs1] at ha hb ⊢
    rw [hs2] at hb ⊢
    rw [hs3, hs4] at hc
    set b := Nat.choose (K + 2) 3
    set c := Nat.choose (K + 5) 3
    have hdiv2 : (K + 2) * (K + 1) / 2 = a := by omega
    have hdiv6 : (K + 2) * (K + 1) * K / 6 = b := by omega
    rw [hdiv2, hdiv6]
    have hpoly : (K + 5) * (K + 4) * (K + 3) =
        6 + 18 * (K + 2) + 9 * ((K + 2) * (K + 1)) + (K + 2) * (K + 1) * K := by ring
    omega

/-- Real-valued 3D moment-counting formula
$N_K^{(3)} = 1 + 3K + 3\frac{K(K-1)}{2} + \frac{K(K-1)(K-2)}{6}$. -/
theorem card_momentsUpTo_three_real (K : ℕ) :
    ((momentsUpTo 3 K).card : ℝ) =
      1 + 3 * (K : ℝ) + 3 * ((K : ℝ) * ((K : ℝ) - 1) / 2) +
        (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) / 6 := by
  obtain _ | _ | K := K
  · norm_num [card_momentsUpTo_three]
  · norm_num [card_momentsUpTo_three]
  · rw [card_momentsUpTo_three]
    obtain ⟨a, ha⟩ := Nat.even_mul_pred_self (K + 2)
    have hb := choose_three_mul_six (K + 2)
    have hs1 : K + 2 - 1 = K + 1 := rfl
    have hs2 : K + 2 - 2 = K := rfl
    rw [hs1] at ha hb ⊢
    rw [hs2] at hb ⊢
    set b := Nat.choose (K + 2) 3
    have hdiv2 : (K + 2) * (K + 1) / 2 = a := by omega
    have hdiv6 : (K + 2) * (K + 1) * K / 6 = b := by omega
    rw [hdiv2, hdiv6]; push_cast
    have haR : ((K : ℝ) + 2) * ((K : ℝ) + 1) = (a : ℝ) + (a : ℝ) := by exact_mod_cast ha
    have hbR : (b : ℝ) * 6 = ((K : ℝ) + 2) * ((K : ℝ) + 1) * (K : ℝ) := by exact_mod_cast hb
    linarith

@[simp] lemma card_momentsUpTo_two_one : (momentsUpTo 2 1).card = 3 := by
  rw [card_momentsUpTo_two_choose]; decide

@[simp] lemma card_momentsUpTo_two_two : (momentsUpTo 2 2).card = 6 := by
  rw [card_momentsUpTo_two_choose]; decide

@[simp] lemma card_momentsUpTo_two_three : (momentsUpTo 2 3).card = 10 := by
  rw [card_momentsUpTo_two_choose]; decide

@[simp] lemma card_momentsUpTo_three_one : (momentsUpTo 3 1).card = 4 := by
  rw [card_momentsUpTo_three_choose]; decide

@[simp] lemma card_momentsUpTo_three_two : (momentsUpTo 3 2).card = 10 := by
  rw [card_momentsUpTo_three_choose]; decide

@[simp] lemma card_momentsUpTo_three_three : (momentsUpTo 3 3).card = 20 := by
  rw [card_momentsUpTo_three_choose]; decide

@[simp] lemma card_momentsUpTo_three_four : (momentsUpTo 3 4).card = 35 := by
  rw [card_momentsUpTo_three_choose]; decide

/-! ### General order-$K$ 8-block upper-triangular structure and Types 1–4 blocks -/

/-- The eight coordinate-support block tags ordering 3D velocity moments and reduced particles:
`zero < x < y < z < xy < xz < yz < xyz`. -/
inductive BlockTag3D : Type
  | zero | x | y | z | xy | xz | yz | xyz

/-- Rank in `Fin 8` defining the canonical block ordering on `BlockTag3D`. -/
def BlockTag3D.toFin : BlockTag3D → Fin 8
  | .zero => 0 | .x => 1 | .y => 2 | .z => 3
  | .xy => 4 | .xz => 5 | .yz => 6 | .xyz => 7

/-- Inverse of `BlockTag3D.toFin`. -/
def BlockTag3D.ofFin : Fin 8 → BlockTag3D
  | 0 => .zero | 1 => .x | 2 => .y | 3 => .z
  | 4 => .xy | 5 => .xz | 6 => .yz | 7 => .xyz

/-- Canonical bijection between `BlockTag3D` and `Fin 8`. -/
def BlockTag3D.equivFin8 : BlockTag3D ≃ Fin 8 where
  toFun := BlockTag3D.toFin
  invFun := BlockTag3D.ofFin
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

lemma BlockTag3D.toFin_injective : Function.Injective BlockTag3D.toFin := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Linear order `zero < x < y < z < xy < xz < yz < xyz` lifted from `Fin 8`. -/
instance : LinearOrder BlockTag3D :=
  LinearOrder.lift' BlockTag3D.toFin BlockTag3D.toFin_injective

/-- Finite enumeration of the eight 3D block tags. -/
instance : Fintype BlockTag3D :=
  Fintype.ofEquiv (Fin 8) BlockTag3D.equivFin8.symm

lemma BlockTag3D.lt_iff_toFin_lt {b₁ b₂ : BlockTag3D} :
    b₁ < b₂ ↔ b₁.toFin < b₂.toFin := by rfl

/-- Boolean indicator of whether coordinate `a : Fin 3` belongs to the support tag `b`. -/
def BlockTag3D.hasCoord (b : BlockTag3D) (a : Fin 3) : Bool :=
  match b, a with
  | .zero, _ => false
  | .x, 0 => true | .x, _ => false
  | .y, 1 => true | .y, _ => false
  | .z, 2 => true | .z, _ => false
  | .xy, 0 | .xy, 1 => true | .xy, _ => false
  | .xz, 0 | .xz, 2 => true | .xz, _ => false
  | .yz, 1 | .yz, 2 => true | .yz, _ => false
  | .xyz, _ => true

/-- Inclusion of active velocity coordinates between two 3D block tags. -/
def BlockTag3D.SubSupport (b₁ b₂ : BlockTag3D) : Prop :=
  ∀ a : Fin 3, b₁.hasCoord a = true → b₂.hasCoord a = true

instance : DecidableRel BlockTag3D.SubSupport := fun b₁ b₂ ↦
  inferInstanceAs (Decidable (∀ a : Fin 3, b₁.hasCoord a = true → b₂.hasCoord a = true))

private lemma BlockTag3D.not_subSupport_of_lt {bi bj : BlockTag3D} (h : bj < bi) :
    ¬ BlockTag3D.SubSupport bi bj := by
  cases bi <;> cases bj <;> revert h <;> decide

/-- Classify a 3D moment multi-index `k : Fin 3 → ℕ` into its active coordinate block tag. -/
def momentBlockTag3D (k : Fin 3 → ℕ) : BlockTag3D :=
  match k 0 != 0, k 1 != 0, k 2 != 0 with
  | false, false, false => .zero
  | true, false, false => .x
  | false, true, false => .y
  | false, false, true => .z
  | true, true, false => .xy
  | true, false, true => .xz
  | false, true, true => .yz
  | true, true, true => .xyz

lemma momentBlockTag3D_def (k : Fin 3 → ℕ) :
    momentBlockTag3D k =
      match k 0 != 0, k 1 != 0, k 2 != 0 with
      | false, false, false => .zero | true, false, false => .x
      | false, true, false => .y | false, false, true => .z
      | true, true, false => .xy | true, false, true => .xz
      | false, true, true => .yz | true, true, true => .xyz := by rfl

@[simp]
lemma momentBlockTag3D_zero : momentBlockTag3D 0 = .zero := by rfl

private lemma momentBlockTag3D_hasCoord (k : Fin 3 → ℕ) (a : Fin 3) :
    (momentBlockTag3D k).hasCoord a = (k a != 0) := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, momentBlockTag3D] <;>
    cases h0 : (k 0 != 0) <;> cases h1 : (k 1 != 0) <;> cases h2 : (k 2 != 0) <;> rfl

lemma momentBlockTag3D_eq_xy_iff {k : Fin 3 → ℕ} :
    momentBlockTag3D k = .xy ↔ k 0 ≠ 0 ∧ k 1 ≠ 0 ∧ k 2 = 0 := by
  simp only [momentBlockTag3D]
  cases h0 : (k 0 != 0) <;> cases h1 : (k 1 != 0) <;> cases h2 : (k 2 != 0) <;> simp_all

lemma momentBlockTag3D_eq_xyz_iff {k : Fin 3 → ℕ} :
    momentBlockTag3D k = .xyz ↔ k 0 ≠ 0 ∧ k 1 ≠ 0 ∧ k 2 ≠ 0 := by
  simp only [momentBlockTag3D]
  cases h0 : (k 0 != 0) <;> cases h1 : (k 1 != 0) <;> cases h2 : (k 2 != 0) <;> simp_all

/-- The mixed-pair block $\boldsymbol{\mu}_{xy}$ up to order $K$ has $K(K-1)/2$ moments. -/
theorem card_momentsUpTo_block_xy (K : ℕ) :
    ((momentsUpTo 3 K).filter fun k ↦ momentBlockTag3D k = .xy).card = K * (K - 1) / 2 := by
  obtain _ | _ | K := K
  · have hemp : ((momentsUpTo 3 0).filter fun k ↦ momentBlockTag3D k = .xy) = ∅ := by
      ext k; simp only [Finset.mem_filter, mem_momentsUpTo_iff, Nat.le_zero,
        momentOrder_eq_zero_iff, momentBlockTag3D_eq_xy_iff, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h0, _⟩; exact h0 rfl
    simp [hemp]
  · have hemp : ((momentsUpTo 3 1).filter fun k ↦ momentBlockTag3D k = .xy) = ∅ := by
      ext k; simp only [Finset.mem_filter, mem_momentsUpTo_iff, momentBlockTag3D_eq_xy_iff,
        momentOrder_def, Fin.sum_univ_three, Finset.notMem_empty, iff_false]; omega
    simp [hemp]
  · have hbij : ((momentsUpTo 3 (K + 2)).filter fun k ↦ momentBlockTag3D k = .xy).card =
        (momentsUpTo 2 K).card := by
      refine Finset.card_bij (fun k _ ↦ ![k 0 - 1, k 1 - 1]) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, mem_momentsUpTo_iff, momentBlockTag3D_eq_xy_iff,
          momentOrder_def, Fin.sum_univ_three] at hk
        rw [mem_momentsUpTo_iff, momentOrder_fin2]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, momentBlockTag3D_eq_xy_iff] at hk₁ hk₂
        have h0 : k₁ 0 - 1 = k₂ 0 - 1 := by simpa using congr_fun heq 0
        have h1 : k₁ 1 - 1 = k₂ 1 - 1 := by simpa using congr_fun heq 1
        ext a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      · intro m hm
        rw [mem_momentsUpTo_iff, momentOrder_def, Fin.sum_univ_two] at hm
        refine ⟨![m 0 + 1, m 1 + 1, 0], ?_, by ext a; fin_cases a <;> simp⟩
        rw [Finset.mem_filter, mem_momentsUpTo_iff, momentOrder_fin3, momentBlockTag3D_eq_xy_iff]
        exact ⟨by omega, by simp⟩
    rw [hbij, card_momentsUpTo_two_choose, Nat.choose_two_right]

/-- The mixed-triple block $\boldsymbol{\mu}_{xyz}$ up to order $K$ has $K(K-1)(K-2)/6$ moments. -/
theorem card_momentsUpTo_block_xyz (K : ℕ) :
    ((momentsUpTo 3 K).filter fun k ↦ momentBlockTag3D k = .xyz).card =
      K * (K - 1) * (K - 2) / 6 := by
  obtain _ | _ | _ | K := K
  · have hemp : ((momentsUpTo 3 0).filter fun k ↦ momentBlockTag3D k = .xyz) = ∅ := by
      ext k; simp only [Finset.mem_filter, mem_momentsUpTo_iff, Nat.le_zero,
        momentOrder_eq_zero_iff, momentBlockTag3D_eq_xyz_iff, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h0, _⟩; exact h0 rfl
    simp [hemp]
  · have hemp : ((momentsUpTo 3 1).filter fun k ↦ momentBlockTag3D k = .xyz) = ∅ := by
      ext k; simp only [Finset.mem_filter, mem_momentsUpTo_iff, momentBlockTag3D_eq_xyz_iff,
        momentOrder_def, Fin.sum_univ_three, Finset.notMem_empty, iff_false]; omega
    simp [hemp]
  · have hemp : ((momentsUpTo 3 2).filter fun k ↦ momentBlockTag3D k = .xyz) = ∅ := by
      ext k; simp only [Finset.mem_filter, mem_momentsUpTo_iff, momentBlockTag3D_eq_xyz_iff,
        momentOrder_def, Fin.sum_univ_three, Finset.notMem_empty, iff_false]; omega
    simp [hemp]
  · have hbij : ((momentsUpTo 3 (K + 3)).filter fun k ↦ momentBlockTag3D k = .xyz).card =
        (momentsUpTo 3 K).card := by
      refine Finset.card_bij (fun k _ ↦ ![k 0 - 1, k 1 - 1, k 2 - 1]) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, mem_momentsUpTo_iff, momentBlockTag3D_eq_xyz_iff,
          momentOrder_def, Fin.sum_univ_three] at hk
        rw [mem_momentsUpTo_iff, momentOrder_fin3]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, momentBlockTag3D_eq_xyz_iff] at hk₁ hk₂
        have h0 : k₁ 0 - 1 = k₂ 0 - 1 := by simpa using congr_fun heq 0
        have h1 : k₁ 1 - 1 = k₂ 1 - 1 := by simpa using congr_fun heq 1
        have h2 : k₁ 2 - 1 = k₂ 2 - 1 := by simpa using congr_fun heq 2
        ext a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      · intro m hm
        rw [mem_momentsUpTo_iff, momentOrder_def, Fin.sum_univ_three] at hm
        refine ⟨![m 0 + 1, m 1 + 1, m 2 + 1], ?_, by ext a; fin_cases a <;> simp⟩
        rw [Finset.mem_filter, mem_momentsUpTo_iff, momentOrder_fin3, momentBlockTag3D_eq_xyz_iff]
        exact ⟨by omega, by simp⟩
    rw [hbij, card_momentsUpTo_three_choose, choose_three_eq]

/-- Zero-component constraints on a 3D reduced velocity vector generating column block `b`. -/
def HasBlockSupport3D (b : BlockTag3D) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  match b with
  | .zero => v = 0
  | .x => v 1 = 0 ∧ v 2 = 0
  | .y => v 0 = 0 ∧ v 2 = 0
  | .z => v 0 = 0 ∧ v 1 = 0
  | .xy => v 2 = 0
  | .xz => v 1 = 0
  | .yz => v 0 = 0
  | .xyz => True

lemma hasBlockSupport3D_def (b : BlockTag3D) (v : EuclideanSpace ℝ (Fin 3)) :
    HasBlockSupport3D b v =
      match b with
      | .zero => v = 0 | .x => v 1 = 0 ∧ v 2 = 0 | .y => v 0 = 0 ∧ v 2 = 0
      | .z => v 0 = 0 ∧ v 1 = 0 | .xy => v 2 = 0 | .xz => v 1 = 0
      | .yz => v 0 = 0 | .xyz => True := by rfl

@[simp] lemma hasBlockSupport3D_zero_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .zero v ↔ v = 0 := by rfl

@[simp] lemma hasBlockSupport3D_x_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .x v ↔ v 1 = 0 ∧ v 2 = 0 := by rfl

@[simp] lemma hasBlockSupport3D_y_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .y v ↔ v 0 = 0 ∧ v 2 = 0 := by rfl

@[simp] lemma hasBlockSupport3D_z_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .z v ↔ v 0 = 0 ∧ v 1 = 0 := by rfl

@[simp] lemma hasBlockSupport3D_xy_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .xy v ↔ v 2 = 0 := by rfl

@[simp] lemma hasBlockSupport3D_xz_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .xz v ↔ v 1 = 0 := by rfl

@[simp] lemma hasBlockSupport3D_yz_iff {v : EuclideanSpace ℝ (Fin 3)} :
    HasBlockSupport3D .yz v ↔ v 0 = 0 := by rfl

@[simp] lemma hasBlockSupport3D_xyz (v : EuclideanSpace ℝ (Fin 3)) :
    HasBlockSupport3D .xyz v := trivial

private lemma coord_zero_of_hasBlockSupport3D {b : BlockTag3D} {v : EuclideanSpace ℝ (Fin 3)}
    {a : Fin 3} (hb : HasBlockSupport3D b v) (ha : b.hasCoord a = false) : v a = 0 := by
  cases b <;> fin_cases a <;> simp_all [HasBlockSupport3D, BlockTag3D.hasCoord]

/-- Any entry $(i, j)$ of `progenitorMatrix` whose row moment block `bi` requires a velocity
coordinate forced to zero by column block `bj` vanishes, covering every zero block in the 8-block
decomposition. -/
theorem progenitorMatrix_zero_of_support_mismatch {rowIdx colIdx : Type*}
    (κ : rowIdx → (Fin 3 → ℕ)) (vRed : colIdx → EuclideanSpace ℝ (Fin 3))
    {i : rowIdx} {j : colIdx} {bi bj : BlockTag3D}
    (hi : momentBlockTag3D (κ i) = bi) (hj : HasBlockSupport3D bj (vRed j))
    (hmis : ¬ BlockTag3D.SubSupport bi bj) :
    progenitorMatrix κ vRed i j = 0 := by
  rw [BlockTag3D.SubSupport, not_forall] at hmis
  obtain ⟨a, ha⟩ := hmis
  rw [not_imp] at ha
  have hka : κ i a ≠ 0 := by
    have hcoord := momentBlockTag3D_hasCoord (κ i) a
    rw [hi, ha.1] at hcoord; simpa using hcoord.symm
  exact monomialEval_eq_zero_of_coord_zero
    (coord_zero_of_hasBlockSupport3D hj (Bool.eq_false_iff.mpr ha.2)) hka

/-- When rows and columns are tagged by `b : idx → BlockTag3D` with matching moment tags and
velocity supports, `progenitorMatrix κ vRed` is block upper-triangular. -/
theorem progenitorMatrix_blockTriangular {idx : Type*}
    (κ : idx → (Fin 3 → ℕ)) (vRed : idx → EuclideanSpace ℝ (Fin 3))
    (b : idx → BlockTag3D)
    (hκ : ∀ i, momentBlockTag3D (κ i) = b i)
    (hv : ∀ j, HasBlockSupport3D (b j) (vRed j)) :
    (progenitorMatrix κ vRed).BlockTriangular b := fun i j hlt ↦
  progenitorMatrix_zero_of_support_mismatch κ vRed (hκ i) (hv j)
    (BlockTag3D.not_subSupport_of_lt hlt)

/-- Determinant factorization of an 8-block upper-triangular 3D progenitor matrix into the product
of its eight diagonal blocks. -/
theorem det_progenitorMatrix_of_block3D {idx : Type*} [Fintype idx] [DecidableEq idx]
    (κ : idx → (Fin 3 → ℕ)) (vRed : idx → EuclideanSpace ℝ (Fin 3))
    (b : idx → BlockTag3D)
    (hκ : ∀ i, momentBlockTag3D (κ i) = b i)
    (hv : ∀ j, HasBlockSupport3D (b j) (vRed j)) :
    (progenitorMatrix κ vRed).det =
      ∏ tag : BlockTag3D, ((progenitorMatrix κ vRed).toSquareBlock b tag).det :=
  (progenitorMatrix_blockTriangular κ vRed b hκ hv).det_fintype

/-- An 8-block upper-triangular 3D progenitor matrix is invertible iff every one of its eight
diagonal blocks is invertible. -/
theorem isUnit_progenitorMatrix_iff_forall_block3D {idx : Type*} [Fintype idx] [DecidableEq idx]
    (κ : idx → (Fin 3 → ℕ)) (vRed : idx → EuclideanSpace ℝ (Fin 3))
    (b : idx → BlockTag3D)
    (hκ : ∀ i, momentBlockTag3D (κ i) = b i)
    (hv : ∀ j, HasBlockSupport3D (b j) (vRed j)) :
    IsUnit (progenitorMatrix κ vRed) ↔
      ∀ tag : BlockTag3D, IsUnit ((progenitorMatrix κ vRed).toSquareBlock b tag) := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_progenitorMatrix_of_block3D κ vRed b hκ hv, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_imp_iff]

/-- Type 2 pure-axis diagonal block $\mathbf{P}_{a,a}$ with $(i, j)$-entry $u_j^{i+1}$. -/
def pureAxisBlock {K : ℕ} (u : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ (u j) ^ (i.1 + 1)

lemma pureAxisBlock_def {K : ℕ} (u : Fin K → ℝ) :
    pureAxisBlock u = Matrix.of fun i j ↦ (u j) ^ (i.1 + 1) := by rfl

@[simp, grind =]
lemma pureAxisBlock_apply {K : ℕ} (u : Fin K → ℝ) (i j : Fin K) :
    pureAxisBlock u i j = (u j) ^ (i.1 + 1) := by rfl

lemma progenitorMatrix_pureAxis_x {K : ℕ} (vRed : Fin K → EuclideanSpace ℝ (Fin 3)) :
    progenitorMatrix (fun i : Fin K ↦ ![i.1 + 1, 0, 0]) vRed =
      pureAxisBlock (fun j ↦ vRed j 0) := by ext i j; simp

lemma progenitorMatrix_pureAxis_y {K : ℕ} (vRed : Fin K → EuclideanSpace ℝ (Fin 3)) :
    progenitorMatrix (fun i : Fin K ↦ ![0, i.1 + 1, 0]) vRed =
      pureAxisBlock (fun j ↦ vRed j 1) := by ext i j; simp

lemma progenitorMatrix_pureAxis_z {K : ℕ} (vRed : Fin K → EuclideanSpace ℝ (Fin 3)) :
    progenitorMatrix (fun i : Fin K ↦ ![0, 0, i.1 + 1]) vRed =
      pureAxisBlock (fun j ↦ vRed j 2) := by ext i j; simp

/-- Factorization of `pureAxisBlock u` into the transposed Vandermonde matrix times `diagonal u`. -/
theorem pureAxisBlock_eq_vandermonde_transpose_mul_diagonal {K : ℕ} (u : Fin K → ℝ) :
    pureAxisBlock u = (Matrix.vandermonde u)ᵀ * Matrix.diagonal u := by
  ext i j
  rw [pureAxisBlock_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
    pow_succ]

/-- Exact determinant of the transposed Vandermonde matrix: $\prod_{i < j} (u_j - u_i)$. -/
theorem det_vandermonde_transpose {K : ℕ} (u : Fin K → ℝ) :
    ((Matrix.vandermonde u)ᵀ).det = ∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (u j - u i) := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde]

private lemma sum_card_Ioi_fin (K : ℕ) :
    (∑ i : Fin K, (Finset.Ioi i).card) = K * (K - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_succ, Fin.card_Ioi]
    simp only [Fin.val_zero, Nat.sub_zero]
    have htail : (∑ x : Fin K, (Finset.Ioi x.succ).card) = ∑ x : Fin K, (Finset.Ioi x).card :=
      Finset.sum_congr rfl fun x _ ↦ by simp only [Fin.card_Ioi, Fin.val_succ]; omega
    rw [htail, ih]
    obtain ⟨m, hm⟩ := Nat.even_mul_pred_self K
    have hdiv : K * (K - 1) / 2 = m := by omega
    have hdiv' : (K + 1) * K / 2 = K + m := by
      have h2 : (K + 1) * K = 2 * K + K * (K - 1) := by
        cases K with | zero => rfl | succ n => simp only [Nat.add_sub_cancel]; ring
      omega
    simp only [Nat.add_sub_cancel, hdiv, hdiv']

/-- Relation between `((Matrix.vandermonde u)ᵀ).det` and the reversed-difference product
$\prod_{i < j} (u_i - u_j)$ via the sign $(-1)^{K(K-1)/2}$. -/
theorem det_vandermonde_transpose_eq_sign_mul {K : ℕ} (u : Fin K → ℝ) :
    ((Matrix.vandermonde u)ᵀ).det =
      (-1 : ℝ) ^ (K * (K - 1) / 2) * ∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (u i - u j) := by
  rw [det_vandermonde_transpose]
  have hinner : ∀ i : Fin K,
      ∏ j ∈ Finset.Ioi i, (u j - u i) =
        (-1 : ℝ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (u i - u j) := by
    intro i
    have hsub : ∀ j : Fin K, u j - u i = (-1 : ℝ) * (u i - u j) := fun j ↦ by ring
    simp only [hsub, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [hinner, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

/-- At $K = 2$ and $u = (1, 2)$, `((Matrix.vandermonde ![1, 2])ᵀ).det = 1`, which differs in sign
from $u_0 - u_1 = 1 - 2 = -1$. -/
theorem erratum_vandermonde_det_sign_two :
    ((Matrix.vandermonde ![1, (2 : ℝ)])ᵀ).det = 1 ∧
      ((Matrix.vandermonde ![1, (2 : ℝ)])ᵀ).det ≠ (1 : ℝ) - 2 := by
  have hdet : ((Matrix.vandermonde ![1, (2 : ℝ)])ᵀ).det = 1 := by
    rw [det_vandermonde_transpose, Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> decide
    rw [h0, h1]; norm_num
  exact ⟨hdet, by rw [hdet]; norm_num⟩

/-- Exact determinant of the Type 2 pure-axis block `pureAxisBlock u`. -/
theorem det_pureAxisBlock {K : ℕ} (u : Fin K → ℝ) :
    (pureAxisBlock u).det =
      (∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (u j - u i)) * ∏ k : Fin K, u k := by
  rw [pureAxisBlock_eq_vandermonde_transpose_mul_diagonal, Matrix.det_mul,
    det_vandermonde_transpose, Matrix.det_diagonal]

/-- The Type 2 pure-axis block `pureAxisBlock u` is invertible iff all entries of `u` are nonzero
and pairwise distinct. -/
theorem isUnit_pureAxisBlock_iff {K : ℕ} (u : Fin K → ℝ) :
    IsUnit (pureAxisBlock u) ↔ (∀ k : Fin K, u k ≠ 0) ∧ Function.Injective u := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    pureAxisBlock_eq_vandermonde_transpose_mul_diagonal, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, mul_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  simp [and_comm]

lemma progenitorMatrix_type1_eq_one {d : ℕ} (vRed : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    progenitorMatrix (fun _ : Fin 1 ↦ (0 : Fin d → ℕ)) vRed = 1 := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Type 1 diagonal block ($1 \times 1$ zeroth-moment block) is the identity and invertible. -/
theorem isUnit_progenitorMatrix_type1 {d : ℕ} (vRed : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    IsUnit (progenitorMatrix (fun _ : Fin 1 ↦ (0 : Fin d → ℕ)) vRed) := by
  rw [progenitorMatrix_type1_eq_one]; exact isUnit_one

/-- At $K = 2$, the $1 \times 1$ Type 3 mixed-pair block $\mathbf{P}_{xy,xy}$ has determinant
$v_x v_y$ and is invertible iff $v_x \neq 0$ and $v_y \neq 0$. -/
theorem isUnit_progenitorMatrix_type3_xy_iff (v : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (progenitorMatrix (fun _ : Fin 1 ↦ ![1, 1, 0]) (fun _ : Fin 1 ↦ v)) ↔
      v 0 ≠ 0 ∧ v 1 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
  simp

/-- At $K = 3$, the $1 \times 1$ Type 4 mixed-triple block $\mathbf{P}_{xyz,xyz}$ has determinant
$v_x v_y v_z$ and is invertible iff $v_x \neq 0$, $v_y \neq 0$, and $v_z \neq 0$. -/
theorem isUnit_progenitorMatrix_type4_xyz_iff (v : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (progenitorMatrix (fun _ : Fin 1 ↦ ![1, 1, 1]) (fun _ : Fin 1 ↦ v)) ↔
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
  simp [and_assoc]

/-! ### Unit signs and quadrant/octant sign-state compatibility -/

/-- Nonvanishing unit sign function mapping $(-\infty, 0)$ to $-1$ and $[0, \infty)$ to $1$. -/
def unitSign (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1

lemma unitSign_def (x : ℝ) : unitSign x = if x < 0 then -1 else 1 := by rfl

/-- Every value of `unitSign` is either `1` or `-1`. -/
theorem unitSign_eq_one_or_neg_one (x : ℝ) : unitSign x = 1 ∨ unitSign x = -1 := by
  by_cases hx : x < 0 <;> simp [unitSign, hx]

lemma unitSign_eq_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : unitSign x = 1 := by
  simp [unitSign, not_lt.mpr hx]

lemma unitSign_eq_neg_one_of_neg {x : ℝ} (hx : x < 0) : unitSign x = -1 := by
  simp [unitSign, hx]

/-- `unitSign x` is strictly positive whenever `0 ≤ x`. -/
theorem unitSign_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < unitSign x := by
  rw [unitSign_eq_one_of_nonneg hx]; exact zero_lt_one

/-- `unitSign x` is strictly negative whenever `x < 0`. -/
theorem unitSign_neg_of_neg {x : ℝ} (hx : x < 0) : unitSign x < 0 := by
  rw [unitSign_eq_neg_one_of_neg hx]; exact neg_one_lt_zero

@[simp]
lemma unitSign_sq (x : ℝ) : unitSign x ^ 2 = 1 := by
  rcases unitSign_eq_one_or_neg_one x with h | h <;> simp [h]

@[simp]
lemma unitSign_pow_three (x : ℝ) : unitSign x ^ 3 = unitSign x := by
  rcases unitSign_eq_one_or_neg_one x with h | h <;> norm_num [h]

@[simp]
lemma unitSign_mul_abs (x : ℝ) : unitSign x * |x| = x := by
  by_cases hx : x < 0
  · rw [unitSign_eq_neg_one_of_neg hx, abs_of_neg hx]; ring
  · rw [unitSign_eq_one_of_nonneg (not_lt.mp hx), abs_of_nonneg (not_lt.mp hx), one_mul]

/-- Commuted product identity `|x| * unitSign x = x`. -/
theorem abs_mul_unitSign (x : ℝ) : |x| * unitSign x = x := by
  rw [mul_comm, unitSign_mul_abs]

/-- For nonzero `x`, `unitSign x` equals `x / |x|`. -/
theorem unitSign_eq_div_abs {x : ℝ} (hx : x ≠ 0) : unitSign x = x / |x| := by
  rw [eq_div_iff (abs_ne_zero.mpr hx), unitSign_mul_abs]

lemma unitSign_eq_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : unitSign x = Real.sign x := by
  rcases hx.lt_or_gt with hlt | hgt
  · rw [unitSign_eq_neg_one_of_neg hlt, Real.sign_of_neg hlt]
  · rw [unitSign_eq_one_of_nonneg hgt.le, Real.sign_of_pos hgt]

private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  obtain hx | rfl | hx := lt_trichotomy x 0
  · obtain hy | rfl | hy := lt_trichotomy y 0
    · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
      norm_num
    · simp
    · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy)]
      norm_num
  · simp
  · obtain hy | rfl | hy := lt_trichotomy y 0
    · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy)]
      norm_num
    · simp
    · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy)]
      norm_num

private lemma real_sign_eq_one_iff {x : ℝ} : Real.sign x = 1 ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, Real.sign_of_pos⟩
  obtain hx | rfl | hx := lt_trichotomy x 0
  · rw [Real.sign_of_neg hx] at h; norm_num at h
  · simp at h
  · exact hx

private lemma real_sign_eq_neg_one_iff {x : ℝ} : Real.sign x = -1 ↔ x < 0 := by
  refine ⟨fun h ↦ ?_, Real.sign_of_neg⟩
  obtain hx | rfl | hx := lt_trichotomy x 0
  · exact hx
  · simp at h
  · rw [Real.sign_of_pos hx] at h; norm_num at h

/-- Sign-state compatibility condition $\mathrm{sign}(v^k) = \mathrm{sign}(M)$ between a particle
velocity `v` and a target moment value `M` at multi-index `k`. -/
def IsSignCompatible {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℕ) (M : ℝ) : Prop :=
  Real.sign (monomialEval v k) = Real.sign M

lemma isSignCompatible_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℕ) (M : ℝ) :
    IsSignCompatible v k M = (Real.sign (monomialEval v k) = Real.sign M) := by rfl

@[simp, grind =]
lemma isSignCompatible_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {k : Fin d → ℕ} {M : ℝ} :
    IsSignCompatible v k M ↔ Real.sign (monomialEval v k) = Real.sign M := by rfl

/-- When $M_{110} > 0$, a velocity is sign-compatible with $M_{110}$ iff $(v_x, v_y)$ lies in the
first or third quadrant of the $(v_x, v_y)$-plane. -/
theorem isSignCompatible_m110_pos_iff {v : EuclideanSpace ℝ (Fin 3)} {M110 : ℝ}
    (hM : 0 < M110) :
    IsSignCompatible v ![1, 1, 0] M110 ↔
      (0 < v 0 ∧ 0 < v 1) ∨ (v 0 < 0 ∧ v 1 < 0) := by
  rw [isSignCompatible_iff, Real.sign_of_pos hM, real_sign_eq_one_iff]
  simp [mul_pos_iff]

/-- When $M_{110} < 0$, a velocity is sign-compatible with $M_{110}$ iff $(v_x, v_y)$ lies in the
second or fourth quadrant of the $(v_x, v_y)$-plane. -/
theorem isSignCompatible_m110_neg_iff {v : EuclideanSpace ℝ (Fin 3)} {M110 : ℝ}
    (hM : M110 < 0) :
    IsSignCompatible v ![1, 1, 0] M110 ↔
      (v 0 < 0 ∧ 0 < v 1) ∨ (0 < v 0 ∧ v 1 < 0) := by
  rw [isSignCompatible_iff, Real.sign_of_neg hM, real_sign_eq_neg_one_iff]
  simp only [monomialEval_fin3, pow_one, pow_zero, mul_one, mul_neg_iff, or_comm]

/-- When $M_{111} > 0$, a 3D velocity is sign-compatible with $M_{111}$ iff its signs lie in one of
the four octants $(+,+,+)$, $(+,-,-)$, $(-,+,-)$, or $(-,-,+)$. -/
theorem isSignCompatible_m111_pos_iff {v : EuclideanSpace ℝ (Fin 3)} {M111 : ℝ}
    (hM : 0 < M111) :
    IsSignCompatible v ![1, 1, 1] M111 ↔
      (0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2) ∨
      (0 < v 0 ∧ v 1 < 0 ∧ v 2 < 0) ∨
      (v 0 < 0 ∧ 0 < v 1 ∧ v 2 < 0) ∨
      (v 0 < 0 ∧ v 1 < 0 ∧ 0 < v 2) := by
  rw [isSignCompatible_iff, Real.sign_of_pos hM, real_sign_eq_one_iff]
  simp only [monomialEval_fin3, pow_one, mul_pos_iff, mul_neg_iff]
  tauto

/-- When $M_{111} < 0$, a 3D velocity is sign-compatible with $M_{111}$ iff its signs lie in one of
the four octants $(-,-,-)$, $(-,+,+)$, $(+,-,+)$, or $(+,+,-)$. -/
theorem isSignCompatible_m111_neg_iff {v : EuclideanSpace ℝ (Fin 3)} {M111 : ℝ}
    (hM : M111 < 0) :
    IsSignCompatible v ![1, 1, 1] M111 ↔
      (v 0 < 0 ∧ v 1 < 0 ∧ v 2 < 0) ∨
      (v 0 < 0 ∧ 0 < v 1 ∧ 0 < v 2) ∨
      (0 < v 0 ∧ v 1 < 0 ∧ 0 < v 2) ∨
      (0 < v 0 ∧ 0 < v 1 ∧ v 2 < 0) := by
  rw [isSignCompatible_iff, Real.sign_of_neg hM, real_sign_eq_neg_one_iff]
  simp only [monomialEval_fin3, pow_one, mul_pos_iff, mul_neg_iff]
  tauto

/-- Unit-coordinate representative velocity $(\pm 1, \dots, \pm 1)$ of a sign orthant
`s : Fin d → ℤˣ`. -/
def orthantVel {d : ℕ} (s : Fin d → ℤˣ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ ((s a : ℤ) : ℝ)

lemma orthantVel_def {d : ℕ} (s : Fin d → ℤˣ) :
    orthantVel s = WithLp.toLp 2 fun a ↦ ((s a : ℤ) : ℝ) := by rfl

@[simp, grind =]
lemma orthantVel_apply {d : ℕ} (s : Fin d → ℤˣ) (a : Fin d) :
    orthantVel s a = ((s a : ℤ) : ℝ) := by rfl

/-- Finite set of sign octants `s : Fin 3 → ℤˣ` whose representative velocity is sign-compatible
with moment value `M` at multi-index `k`. -/
def compatibleOctants (k : Fin 3 → ℕ) (M : ℝ) : Finset (Fin 3 → ℤˣ) := by
  classical
  exact Finset.univ.filter fun s ↦ IsSignCompatible (orthantVel s) k M

@[simp, grind =]
lemma mem_compatibleOctants_iff {k : Fin 3 → ℕ} {M : ℝ} {s : Fin 3 → ℤˣ} :
    s ∈ compatibleOctants k M ↔ IsSignCompatible (orthantVel s) k M := by
  classical
  simp only [compatibleOctants]
  convert Finset.mem_filter_univ s

/-- For every nonzero mixed third moment $M_{111} \neq 0$, exactly four of the eight velocity
octants in $\mathbb{R}^3$ are sign-compatible with $M_{111}$. -/
theorem card_compatible_octants_m111 {M111 : ℝ} (hM : M111 ≠ 0) :
    (compatibleOctants ![1, 1, 1] M111).card = 4 := by
  have hunit_sign : ∀ u : ℤˣ, Real.sign ((u : ℤ) : ℝ) = ((u : ℤ) : ℝ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [Real.sign_of_neg]
  have hprod : ∀ s : Fin 3 → ℤˣ,
      Real.sign (monomialEval (orthantVel s) ![1, 1, 1]) =
        (((s 0 * s 1 * s 2 : ℤˣ) : ℤ) : ℝ) := by
    intro s
    simp only [monomialEval_fin3, pow_one, orthantVel_apply, real_sign_mul, hunit_sign,
      Units.val_mul, Int.cast_mul]
  rcases hM.lt_or_gt with hneg | hpos
  · have heq : compatibleOctants ![1, 1, 1] M111 =
        (Finset.univ : Finset (Fin 3 → ℤˣ)).filter (fun s ↦ s 0 * s 1 * s 2 = -1) := by
      ext s
      rw [mem_compatibleOctants_iff, isSignCompatible_iff, hprod s, Real.sign_of_neg hneg]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Int.units_eq_one_or (s 0 * s 1 * s 2) with h1 | hm1
      · rw [h1]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩
      · rw [hm1]; simp
    rw [heq]; decide
  · have heq : compatibleOctants ![1, 1, 1] M111 =
        (Finset.univ : Finset (Fin 3 → ℤˣ)).filter (fun s ↦ s 0 * s 1 * s 2 = 1) := by
      ext s
      rw [mem_compatibleOctants_iff, isSignCompatible_iff, hprod s, Real.sign_of_pos hpos]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Int.units_eq_one_or (s 0 * s 1 * s 2) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩
    rw [heq]; decide

end Papers.arxiv_2509_13259

end

end
