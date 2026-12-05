module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_13259.Defs

/-!
# Low-Order Particle Reduction Schemes (Orders $K = 1$, $2$, and $2.5$)

This module formalizes the concrete low-order particle reduction constructions, invertibility
criteria, explicit weight solutions, and positivity thresholds from `arXiv:2509.13259v1` for the
Stochastic Weighted Particle Method (SWPM).

We establish five low-order reduction families:
1. **General $K = 1$ reduction in $\mathbb{R}^3$**: 4-particle system preserving $M_{000}$,
   $M_{100}$, $M_{010}$, $M_{001}$, upper triangularity and determinant $v_x v_y v_z$ of the
   $4 \times 4$ progenitor matrix, explicit weights, sharp positivity, scaling existence, and the
   single-particle standardized **K1** reduction.
2. **General $K = 2$ progenitor matrix in $\mathbb{R}^3$**: $10 \times 10$ block upper-triangular
   progenitor matrix, exact factored determinant, and Vandermonde invertibility criterion.
3. **Standardized $K = 2$ in $\mathbb{R}^2$**: reduction of the 6-particle augmented system at
   $w_5 = 0$ to the 5-particle speed-$s$ scheme, order-$\le 2$ preservation, and positivity iff
   $\sqrt{2} < s$.
4. **Standardized $K = 2$ in $\mathbb{R}^3$ (**K2**) and Lama et al. boundary scheme**: 7-particle
   speed-$s$ scheme, nonnegativity ($\sqrt{3} \le s$) versus strict positivity ($\sqrt{3} < s$), and
   omission of the zero-weight origin particle at $s = \sqrt{3}$ to obtain Lama et al.'s 6-particle
   $w_i = 1 / 6$ scheme.
5. **Standardized **K2.5** in $\mathbb{R}^3$**: 10-particle pure-axis scheme preserving order
   $\le 2$ plus $M_{300}, M_{030}, M_{003}$, and existence of $s > 0$ and signs
   $\beta_x, \beta_y, \beta_z \in \{1, -1\}$ giving nonnegative (and, for nonzero axial skewness,
   strictly positive) weights.

## Main declarations

- **Order $K = 1$ and **K1****: `momentsIdxK1`, `velocitiesK1`, `progenitorK1`,
  `progenitorK1_isUpperTriangular`, `det_progenitorK1`, `isUnit_progenitorK1_iff`, `weightsK1`,
  `progenitorK1_mulVec_weightsK1`, `preservesMomentsUpTo_one_k1`, `weightsK1_pos_iff`,
  `exists_velocities_weightsK1_pos`, `printedW0K1`, `erratum_k1_sign_state_vy_contradiction`,
  `erratum_k1_printed_w0_counterexample`, `velocitiesK1Std3D`, `weightsK1Std3D`,
  `preservesMomentsUpTo_one_k1Std3D`, `weightsK1Std3D_zero_pos`.
- **General $K = 2$ in $\mathbb{R}^3$**: `momentsIdxK2`, `velocitiesK2General`,
  `progenitorK2General`, `det_progenitorK2General`, `isUnit_progenitorK2General_iff`.
- **Standardized $K = 2$ in $\mathbb{R}^2$ and $\mathbb{R}^3$**: `velocitiesK2Std2D`,
  `weightsK2Std2D`, `progenitorK2Prog2D`, `progenitorK2Prog2D_mulVec`,
  `preservesMomentsUpTo_two_k2Std2D`, `weightsK2Std2D_pos_iff`, `velocitiesK2Std3D`,
  `weightsK2Std3D`, `preservesMomentsUpTo_two_k2Std3D`, `weightsK2Std3D_nonneg_iff`,
  `weightsK2Std3D_pos_iff`, `erratum_k2Std3D_sqrt_three_zero`, `erratum_k2Std3D_sqrt_three_not_pos`,
  `velocitiesK2Lama3D`, `weightsK2Lama3D`, `preservesMomentsUpTo_two_k2Lama3D`,
  `weightsK2Lama3D_pos`.
- **Standardized **K2.5****: `velocitiesK25Std3D`, `weightsK25Std3D`,
  `preservesMomentsUpTo_two_k25Std3D`, `moment3D_k25Std3D_300`, `moment3D_k25Std3D_030`,
  `moment3D_k25Std3D_003`, `exists_speed_weightsK25Std3D_nonneg`.

## Source correspondence

- `arXiv:2509.13259v1`, Section 2.1 (`MainArticle.tex`, lines 116–170, `\eqref{eqn:vK1}`,
  `\eqref{eq:K1DiagP}`, `\eqref{eqn:1D_sign_state}`) and Section 3.2 (lines 1015–1019, **K1**):
  `momentsIdxK1`, `velocitiesK1`, `progenitorK1`, `weightsK1`, `velocitiesK1Std3D`,
  `weightsK1Std3D`.
- `arXiv:2509.13259v1`, Section 2.1 (`MainArticle.tex`, lines 172–270, `\eqref{eqn:vK2}`,
  `\eqref{eq:muK2}`, `\eqref{eqn:v_mat_2}`, `\eqref{eqn:Pwmu2}`, `\eqref{eqn:VanDerMondeInvert2}`):
  `momentsIdxK2`, `velocitiesK2General`, `progenitorK2General`, `det_progenitorK2General`,
  `isUnit_progenitorK2General_iff`.
- `arXiv:2509.13259v1`, Section 2.3.1 (`MainArticle.tex`, lines 484–540, `\eqref{eqn:k=2,2d,prog}`,
  `\eqref{weightsolnK23D}`) and Section 3.2 (lines 1021–1026, **K2**): `velocitiesK2Std2D`,
  `weightsK2Std2D`, `progenitorK2Prog2D`, `velocitiesK2Std3D`, `weightsK2Std3D`,
  `velocitiesK2Lama3D`, `weightsK2Lama3D`.
- `arXiv:2509.13259v1`, Section 2.3.2 (`MainArticle.tex`, lines 781–800, `\eqref{xvalsdot}`,
  `\eqref{wexsoldot}`) and Section 3.2 (lines 1027–1031, **K2.5**): `velocitiesK25Std3D`,
  `weightsK25Std3D`, `preservesMomentsUpTo_two_k25Std3D`, `moment3D_k25Std3D_300`,
  `moment3D_k25Std3D_030`, `moment3D_k25Std3D_003`, `exists_speed_weightsK25Std3D_nonneg`.

## Formalization Notes

- **Order $K = 1$ sign condition and $w_0$ formula (`MainArticle.tex`, lines 156–168)**:
  In `\eqref{eqn:1D_sign_state}`, the third condition reads $\mathrm{sign}(v_y) =
  \mathrm{sign}(M_{001})$ rather than $\mathrm{sign}(v_z) = \mathrm{sign}(M_{001})$, which is
  unsatisfiable when $M_{010}$ and $M_{001}$ have opposite signs
  (`erratum_k1_sign_state_vy_contradiction`). In lines 164–168, $w_0$ is printed with inverted
  fractions $M_{000} - (v_x / M_{100} + v_y / M_{010} + v_z / M_{001})$ (`printedW0K1`) rather than
  $M_{000} - (M_{100} / v_x + M_{010} / v_y + M_{001} / v_z)$ (`weightsK1`); `printedW0K1 > 0` can
  hold on positive-weight ensembles in $\|\mathbf{v}\| \le 7$ while the unique solution of
  $\mathbf{P}\mathbf{w} = \boldsymbol{\mu}$ has $w_0 < 0$ (`erratum_k1_printed_w0_counterexample`).
- **Standardized 3D $K = 2$ boundary $s = \sqrt{3}$ (`MainArticle.tex`, line 539)**:
  At $s = \sqrt{3}$ in `\eqref{weightsolnK23D}`, $w_0 = 0$ (`erratum_k2Std3D_sqrt_three_zero`,
  `erratum_k2Std3D_sqrt_three_not_pos`), so $s \ge \sqrt{3}$ characterizes nonnegativity
  (`weightsK2Std3D_nonneg_iff`) while strict positivity of all 7 weights holds iff $s > \sqrt{3}$
  (`weightsK2Std3D_pos_iff`). Omitting the zero-weight origin particle at $s = \sqrt{3}$ yields the
  6-particle strictly positive ($w_i = 1 / 6$) scheme of Lama et al. (`velocitiesK2Lama3D`,
  `weightsK2Lama3D`, `preservesMomentsUpTo_two_k2Lama3D`, `weightsK2Lama3D_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13259

open scoped Matrix
open Real

/-! ### Shared private helpers -/

private lemma norm_vel3_le {vx vy vz R : ℝ} (hR : 0 ≤ R)
    (h : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ R ^ 2) :
    ‖vel3 vx vy vz‖ ≤ R := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [vel3_apply_zero, vel3_apply_one, vel3_apply_two, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_left hR |>.mpr (by linarith)

private lemma div_pos_iff_sign_eq {M v : ℝ} (hM : M ≠ 0) (hv : v ≠ 0) :
    0 < M / v ↔ Real.sign v = Real.sign M := by
  rcases hM.lt_or_gt with hMn | hMp <;> rcases hv.lt_or_gt with hvn | hvp
  · simp [div_pos_of_neg_of_neg hMn hvn, Real.sign_of_neg hMn, Real.sign_of_neg hvn]
  · have hneg : M / v < 0 := div_neg_of_neg_of_pos hMn hvp
    rw [Real.sign_of_neg hMn, Real.sign_of_pos hvp]
    exact ⟨fun h ↦ absurd h (not_lt_of_gt hneg), fun h ↦ by norm_num at h⟩
  · have hneg : M / v < 0 := div_neg_of_pos_of_neg hMp hvn
    rw [Real.sign_of_pos hMp, Real.sign_of_neg hvn]
    exact ⟨fun h ↦ absurd h (not_lt_of_gt hneg), fun h ↦ by norm_num at h⟩
  · simp [div_pos hMp hvp, Real.sign_of_pos hMp, Real.sign_of_pos hvp]

private lemma one_sub_div_sq_pos_iff {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    0 < 1 - c / s ^ 2 ↔ √c < s := by
  rw [sub_pos, div_lt_one (pow_pos hs 2)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    have hsq : s ^ 2 ≤ (√c) ^ 2 := pow_le_pow_left₀ hs.le hle 2
    rw [Real.sq_sqrt hc] at hsq; linarith
  · have hsq : (√c) ^ 2 < s ^ 2 := pow_lt_pow_left₀ h (Real.sqrt_nonneg c) (by decide)
    rwa [Real.sq_sqrt hc] at hsq

private lemma one_sub_div_sq_nonneg_iff {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    0 ≤ 1 - c / s ^ 2 ↔ √c ≤ s := by
  rw [sub_nonneg, div_le_one (pow_pos hs 2)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hlt
    have hsq : s ^ 2 < (√c) ^ 2 := pow_lt_pow_left₀ hlt hs.le (by decide)
    rw [Real.sq_sqrt hc] at hsq; linarith
  · have hsq : (√c) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg c) h 2
    rwa [Real.sq_sqrt hc] at hsq

private lemma order_le_two_3D_cases {kx ky kz : ℕ} (h : kx + ky + kz ≤ 2) :
    (kx = 0 ∧ ky = 0 ∧ kz = 0) ∨ (kx = 1 ∧ ky = 0 ∧ kz = 0) ∨
    (kx = 0 ∧ ky = 1 ∧ kz = 0) ∨ (kx = 0 ∧ ky = 0 ∧ kz = 1) ∨
    (kx = 2 ∧ ky = 0 ∧ kz = 0) ∨ (kx = 0 ∧ ky = 2 ∧ kz = 0) ∨
    (kx = 0 ∧ ky = 0 ∧ kz = 2) ∨ (kx = 1 ∧ ky = 1 ∧ kz = 0) ∨
    (kx = 1 ∧ ky = 0 ∧ kz = 1) ∨ (kx = 0 ∧ ky = 1 ∧ kz = 1) := by omega

/-! ### 1. Order $K = 1$ general system in $\mathbb{R}^3$, Erratum 1, and standardized case K1 -/

/-- Ordered list of the four 3D velocity moment multi-indices of total order at most $1$:
$(0,0,0)$, $(1,0,0)$, $(0,1,0)$, and $(0,0,1)$. -/
def momentsIdxK1 : Fin 4 → (Fin 3 → ℕ) := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

lemma momentsIdxK1_def :
    momentsIdxK1 = ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by rfl

@[simp, grind =] lemma momentsIdxK1_zero : momentsIdxK1 0 = ![0, 0, 0] := by rfl
@[simp, grind =] lemma momentsIdxK1_one : momentsIdxK1 1 = ![1, 0, 0] := by rfl
@[simp, grind =] lemma momentsIdxK1_two : momentsIdxK1 2 = ![0, 1, 0] := by rfl
@[simp, grind =] lemma momentsIdxK1_three : momentsIdxK1 3 = ![0, 0, 1] := by rfl

/-- Reduced 3D particle velocities $(0, \mathbf{v}_x, \mathbf{v}_y, \mathbf{v}_z)$ for order
$K = 1$. -/
def velocitiesK1 (vx vy vz : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, vel3 vx 0 0, vel3 0 vy 0, vel3 0 0 vz]

lemma velocitiesK1_def (vx vy vz : ℝ) :
    velocitiesK1 vx vy vz = ![0, vel3 vx 0 0, vel3 0 vy 0, vel3 0 0 vz] := by rfl

@[simp, grind =] lemma velocitiesK1_zero (vx vy vz : ℝ) : velocitiesK1 vx vy vz 0 = 0 := by rfl
@[simp, grind =]
lemma velocitiesK1_one (vx vy vz : ℝ) : velocitiesK1 vx vy vz 1 = vel3 vx 0 0 := by rfl
@[simp, grind =]
lemma velocitiesK1_two (vx vy vz : ℝ) : velocitiesK1 vx vy vz 2 = vel3 0 vy 0 := by rfl
@[simp, grind =]
lemma velocitiesK1_three (vx vy vz : ℝ) : velocitiesK1 vx vy vz 3 = vel3 0 0 vz := by rfl

/-- The $4 \times 4$ progenitor matrix for order $K = 1$ in $\mathbb{R}^3$. -/
def progenitorK1 (vx vy vz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  progenitorMatrix momentsIdxK1 (velocitiesK1 vx vy vz)

lemma progenitorK1_def (vx vy vz : ℝ) :
    progenitorK1 vx vy vz = progenitorMatrix momentsIdxK1 (velocitiesK1 vx vy vz) := by rfl

@[simp, grind =]
lemma progenitorK1_apply (vx vy vz : ℝ) (i j : Fin 4) :
    progenitorK1 vx vy vz i j = monomialEval (velocitiesK1 vx vy vz j) (momentsIdxK1 i) := by
  rw [progenitorK1_def, progenitorMatrix_apply]

/-- The $K = 1$ progenitor matrix `progenitorK1` is upper triangular. -/
theorem progenitorK1_isUpperTriangular (vx vy vz : ℝ) :
    (progenitorK1 vx vy vz).IsUpperTriangular := by
  intro i j hij; rw [progenitorK1_apply]; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Exact determinant $v_x v_y v_z$ of the $K = 1$ progenitor matrix `progenitorK1`. -/
theorem det_progenitorK1 (vx vy vz : ℝ) :
    (progenitorK1 vx vy vz).det = vx * vy * vz := by
  rw [Matrix.det_of_isUpperTriangular (progenitorK1_isUpperTriangular vx vy vz), Fin.prod_univ_four]
  simp only [progenitorK1_apply, momentsIdxK1_zero, momentsIdxK1_one, momentsIdxK1_two,
    momentsIdxK1_three, velocitiesK1_zero, velocitiesK1_one, velocitiesK1_two, velocitiesK1_three,
    monomialEval_fin3, vel3_apply_zero, vel3_apply_one, vel3_apply_two, pow_zero, pow_one]
  ring

/-- The $K = 1$ progenitor matrix is invertible iff $v_x$, $v_y$, and $v_z$ are all nonzero. -/
theorem isUnit_progenitorK1_iff {vx vy vz : ℝ} :
    IsUnit (progenitorK1 vx vy vz) ↔ vx ≠ 0 ∧ vy ≠ 0 ∧ vz ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_progenitorK1]
  simp only [mul_ne_zero_iff, and_assoc]

/-- Explicit reduced particle weight vector solving $\mathbf{P}\mathbf{w} = \boldsymbol{\mu}$ for
order $K = 1$ in $\mathbb{R}^3$. -/
def weightsK1 (M000 M100 M010 M001 vx vy vz : ℝ) : Fin 4 → ℝ :=
  ![M000 - (M100 / vx + M010 / vy + M001 / vz), M100 / vx, M010 / vy, M001 / vz]

lemma weightsK1_def (M000 M100 M010 M001 vx vy vz : ℝ) :
    weightsK1 M000 M100 M010 M001 vx vy vz =
      ![M000 - (M100 / vx + M010 / vy + M001 / vz), M100 / vx, M010 / vy, M001 / vz] := by rfl

@[simp, grind =] lemma weightsK1_zero (M000 M100 M010 M001 vx vy vz : ℝ) :
    weightsK1 M000 M100 M010 M001 vx vy vz 0 = M000 - (M100 / vx + M010 / vy + M001 / vz) := by rfl
@[simp, grind =] lemma weightsK1_one (M000 M100 M010 M001 vx vy vz : ℝ) :
    weightsK1 M000 M100 M010 M001 vx vy vz 1 = M100 / vx := by rfl
@[simp, grind =] lemma weightsK1_two (M000 M100 M010 M001 vx vy vz : ℝ) :
    weightsK1 M000 M100 M010 M001 vx vy vz 2 = M010 / vy := by rfl
@[simp, grind =] lemma weightsK1_three (M000 M100 M010 M001 vx vy vz : ℝ) :
    weightsK1 M000 M100 M010 M001 vx vy vz 3 = M001 / vz := by rfl

/-- For nonzero axial speeds $v_x, v_y, v_z$, `weightsK1` solves the $K = 1$ linear system
$\mathbf{P}\mathbf{w} = (M_{000}, M_{100}, M_{010}, M_{001})^{\mathsf{T}}$. -/
theorem progenitorK1_mulVec_weightsK1 (M000 M100 M010 M001 : ℝ)
    {vx vy vz : ℝ} (hvx : vx ≠ 0) (hvy : vy ≠ 0) (hvz : vz ≠ 0) :
    progenitorK1 vx vy vz *ᵥ weightsK1 M000 M100 M010 M001 vx vy vz =
      ![M000, M100, M010, M001] := by
  ext i
  rw [progenitorK1_def, progenitorMatrix_mulVec_apply, particleMoment_def, Fin.sum_univ_four]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, momentsIdxK1_zero, momentsIdxK1_one, momentsIdxK1_two, momentsIdxK1_three,
      velocitiesK1_zero, velocitiesK1_one, velocitiesK1_two, velocitiesK1_three,
      weightsK1_zero, weightsK1_one, weightsK1_two, weightsK1_three,
      monomialEval_fin3, PiLp.zero_apply, vel3_apply_zero, vel3_apply_one, vel3_apply_two,
      pow_zero, pow_one] <;> field_simp <;> ring

/-- For any finite 3D particle ensemble and any nonzero $(v_x, v_y, v_z)$, the 4-particle
reduction `(velocitiesK1 vx vy vz, weightsK1 ...)` preserves all moments of order at most $1$. -/
theorem preservesMomentsUpTo_one_k1 {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    {vx vy vz : ℝ} (hvx : vx ≠ 0) (hvy : vy ≠ 0) (hvz : vz ≠ 0) :
    PreservesMomentsUpTo 1 vOrig wOrig (velocitiesK1 vx vy vz)
      (weightsK1 (moment3D vOrig wOrig 0 0 0) (moment3D vOrig wOrig 1 0 0)
        (moment3D vOrig wOrig 0 1 0) (moment3D vOrig wOrig 0 0 1) vx vy vz) := by
  rw [preservesMomentsUpTo_three_iff_moment3D]
  intro kx ky kz hle
  have hmul := progenitorK1_mulVec_weightsK1
    (moment3D vOrig wOrig 0 0 0) (moment3D vOrig wOrig 1 0 0)
    (moment3D vOrig wOrig 0 1 0) (moment3D vOrig wOrig 0 0 1) hvx hvy hvz
  have hcases : (kx = 0 ∧ ky = 0 ∧ kz = 0) ∨ (kx = 1 ∧ ky = 0 ∧ kz = 0) ∨
      (kx = 0 ∧ ky = 1 ∧ kz = 0) ∨ (kx = 0 ∧ ky = 0 ∧ kz = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [moment3D_def, progenitorK1_def] using congr_fun hmul 0
  · simpa [moment3D_def, progenitorK1_def] using congr_fun hmul 1
  · simpa [moment3D_def, progenitorK1_def] using congr_fun hmul 2
  · simpa [moment3D_def, progenitorK1_def] using congr_fun hmul 3

/-- Counterexample on a positive-weight 3D particle ensemble inside the simulation ball
$\|\mathbf{v}\| \le 7$ showing that when $M_{010} > 0$ and $M_{001} < 0$, no real velocity
component $v_y$ can simultaneously satisfy $\mathrm{sign}(v_y) = \mathrm{sign}(M_{010})$ and
$\mathrm{sign}(v_y) = \mathrm{sign}(M_{001})$. -/
theorem erratum_k1_sign_state_vy_contradiction :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (w : Fin 2 → ℝ),
      (∀ j, 0 < w j) ∧ (∀ j, ‖v j‖ ≤ 7) ∧
      0 < moment3D v w 0 0 0 ∧ 0 < moment3D v w 0 1 0 ∧ moment3D v w 0 0 1 < 0 ∧
      ¬ ∃ vy : ℝ,
        Real.sign vy = Real.sign (moment3D v w 0 1 0) ∧
        Real.sign vy = Real.sign (moment3D v w 0 0 1) := by
  refine ⟨![vel3 0 2 (-2), 0], ![1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro j; fin_cases j
    · simpa using norm_vel3_le (by norm_num) (by norm_num : (0 : ℝ) ^ 2 + 2 ^ 2 + (-2) ^ 2 ≤ 7 ^ 2)
    · simp
  · rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num
  · rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num
  · rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num
  · rintro ⟨vy, h1, h2⟩
    have hm010 : moment3D (![vel3 0 2 (-2), 0] : Fin 2 → EuclideanSpace ℝ (Fin 3))
        ![1 / 2, 1 / 2] 0 1 0 = 1 := by rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num
    have hm001 : moment3D (![vel3 0 2 (-2), 0] : Fin 2 → EuclideanSpace ℝ (Fin 3))
        ![1 / 2, 1 / 2] 0 0 1 = -1 := by rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num
    rw [hm010, Real.sign_one] at h1
    rw [hm001, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)] at h2
    linarith

/-- Inverted-fraction zeroth-weight expression
$M_{000} - (v_x / M_{100} + v_y / M_{010} + v_z / M_{001})$ contrasted against `weightsK1`. -/
def printedW0K1 (M000 M100 M010 M001 vx vy vz : ℝ) : ℝ :=
  M000 - (vx / M100 + vy / M010 + vz / M001)

lemma printedW0K1_def (M000 M100 M010 M001 vx vy vz : ℝ) :
    printedW0K1 M000 M100 M010 M001 vx vy vz =
      M000 - (vx / M100 + vy / M010 + vz / M001) := by rfl

/-- Counterexample on a positive-weight 2-particle 3D ensemble inside $\|\mathbf{v}\| \le 7$ with
sign-matched nonzero speeds $(v_x, v_y, v_z) = (1/4, 1/4, 1/4)$ for which `printedW0K1 > 0` holds,
yet the unique solution `wSol` of $\mathbf{P}\mathbf{w} = \boldsymbol{\mu}$ satisfies
`wSol 0 < 0`. -/
theorem erratum_k1_printed_w0_counterexample :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (w : Fin 2 → ℝ) (vx vy vz : ℝ),
      (∀ j, 0 < w j) ∧ (∀ j, ‖v j‖ ≤ 7) ∧
      vx ≠ 0 ∧ vy ≠ 0 ∧ vz ≠ 0 ∧
      Real.sign vx = Real.sign (moment3D v w 1 0 0) ∧
      Real.sign vy = Real.sign (moment3D v w 0 1 0) ∧
      Real.sign vz = Real.sign (moment3D v w 0 0 1) ∧
      0 < printedW0K1 (moment3D v w 0 0 0) (moment3D v w 1 0 0)
        (moment3D v w 0 1 0) (moment3D v w 0 0 1) vx vy vz ∧
      (∃! wSol : Fin 4 → ℝ,
        progenitorK1 vx vy vz *ᵥ wSol = momentVec momentsIdxK1 v w) ∧
      ∀ wSol : Fin 4 → ℝ,
        progenitorK1 vx vy vz *ᵥ wSol = momentVec momentsIdxK1 v w → wSol 0 < 0 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![vel3 2 2 2, 0]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hm000 : moment3D v w 0 0 0 = 1 := by rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num [v, w]
  have hm100 : moment3D v w 1 0 0 = 1 := by rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num [v, w]
  have hm010 : moment3D v w 0 1 0 = 1 := by rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num [v, w]
  have hm001 : moment3D v w 0 0 1 = 1 := by rw [moment3D_eq_sum, Fin.sum_univ_two]; norm_num [v, w]
  have hunit : IsUnit (progenitorK1 (1 / 4) (1 / 4) (1 / 4)) := by
    rw [isUnit_progenitorK1_iff]; norm_num
  have hex : ∃! wSol : Fin 4 → ℝ,
      progenitorK1 (1 / 4) (1 / 4) (1 / 4) *ᵥ wSol = momentVec momentsIdxK1 v w := by
    rw [progenitorK1_def]
    exact existsUnique_weights_of_isUnit_progenitorMatrix momentsIdxK1 v w _ hunit
  refine ⟨v, w, 1 / 4, 1 / 4, 1 / 4, fun j ↦ by fin_cases j <;> norm_num [w], ?_, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, hex, ?_⟩
  · intro j; fin_cases j
    · simpa [v] using norm_vel3_le (by norm_num) (by norm_num : (2 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2 ≤ 7 ^ 2)
    · simp [v]
  · rw [hm100, Real.sign_of_pos (by norm_num), Real.sign_one]
  · rw [hm010, Real.sign_of_pos (by norm_num), Real.sign_one]
  · rw [hm001, Real.sign_of_pos (by norm_num), Real.sign_one]
  · rw [hm000, hm100, hm010, hm001, printedW0K1_def]; norm_num
  · intro wSol hwSol
    have hknown : progenitorK1 (1 / 4) (1 / 4) (1 / 4) *ᵥ
        weightsK1 1 1 1 1 (1 / 4) (1 / 4) (1 / 4) = momentVec momentsIdxK1 v w := by
      rw [progenitorK1_mulVec_weightsK1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)]
      ext i; fin_cases i
      · simpa [moment3D_def] using hm000.symm
      · simpa [moment3D_def] using hm100.symm
      · simpa [moment3D_def] using hm010.symm
      · simpa [moment3D_def] using hm001.symm
    rw [hex.unique hwSol hknown, weightsK1_zero]; norm_num

/-- Sharp repaired positivity characterization for the $K = 1$ weight vector `weightsK1` when all
three first moments and axial speeds are nonzero. -/
theorem weightsK1_pos_iff {M000 M100 M010 M001 vx vy vz : ℝ}
    (hM100 : M100 ≠ 0) (hM010 : M010 ≠ 0) (hM001 : M001 ≠ 0)
    (hvx : vx ≠ 0) (hvy : vy ≠ 0) (hvz : vz ≠ 0) :
    (∀ i, 0 < weightsK1 M000 M100 M010 M001 vx vy vz i) ↔
      Real.sign vx = Real.sign M100 ∧ Real.sign vy = Real.sign M010 ∧
      Real.sign vz = Real.sign M001 ∧ M100 / vx + M010 / vy + M001 / vz < M000 := by
  refine ⟨fun h ↦ ⟨(div_pos_iff_sign_eq hM100 hvx).mp (h 1),
    (div_pos_iff_sign_eq hM010 hvy).mp (h 2), (div_pos_iff_sign_eq hM001 hvz).mp (h 3),
    sub_pos.mp (h 0)⟩, fun ⟨hx, hy, hz, h0⟩ i ↦ ?_⟩
  fin_cases i
  · exact sub_pos.mpr h0
  · exact (div_pos_iff_sign_eq hM100 hvx).mpr hx
  · exact (div_pos_iff_sign_eq hM010 hvy).mpr hy
  · exact (div_pos_iff_sign_eq hM001 hvz).mpr hz

/-- Whenever $M_{000} > 0$ and the three first moments $M_{100}, M_{010}, M_{001}$ are nonzero,
there exist nonzero axial velocities $(v_x, v_y, v_z)$ making all four weights in `weightsK1`
strictly positive. -/
theorem exists_velocities_weightsK1_pos {M000 M100 M010 M001 : ℝ}
    (hM000 : 0 < M000) (hM100 : M100 ≠ 0) (hM010 : M010 ≠ 0) (hM001 : M001 ≠ 0) :
    ∃ vx vy vz : ℝ, vx ≠ 0 ∧ vy ≠ 0 ∧ vz ≠ 0 ∧
      ∀ i, 0 < weightsK1 M000 M100 M010 M001 vx vy vz i := by
  have hM0 : M000 ≠ 0 := hM000.ne'
  refine ⟨4 * M100 / M000, 4 * M010 / M000, 4 * M001 / M000,
    div_ne_zero (mul_ne_zero (by norm_num) hM100) hM0,
    div_ne_zero (mul_ne_zero (by norm_num) hM010) hM0,
    div_ne_zero (mul_ne_zero (by norm_num) hM001) hM0, fun i ↦ ?_⟩
  have h1 : M100 / (4 * M100 / M000) = M000 / 4 := by field_simp
  have h2 : M010 / (4 * M010 / M000) = M000 / 4 := by field_simp
  have h3 : M001 / (4 * M001 / M000) = M000 / 4 := by field_simp
  fin_cases i
  · simp only [Fin.zero_eta, weightsK1_zero, h1, h2, h3]; linarith
  · simp only [Fin.mk_one, weightsK1_one, h1]; linarith
  · simp only [Fin.reduceFinMk, weightsK1_two, h2]; linarith
  · simp only [Fin.reduceFinMk, weightsK1_three, h3]; linarith

/-- Standardized single-particle 3D velocity ($v_0 = 0$) for case **K1**. -/
def velocitiesK1Std3D : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0

lemma velocitiesK1Std3D_def : velocitiesK1Std3D = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) := by rfl

@[simp, grind =] lemma velocitiesK1Std3D_apply (i : Fin 1) : velocitiesK1Std3D i = 0 := by rfl

/-- Standardized single-particle weight ($w_0 = 1$) for case **K1**. -/
def weightsK1Std3D : Fin 1 → ℝ := fun _ ↦ 1

lemma weightsK1Std3D_def : weightsK1Std3D = fun _ ↦ (1 : ℝ) := by rfl

@[simp, grind =] lemma weightsK1Std3D_apply (i : Fin 1) : weightsK1Std3D i = 1 := by rfl

/-- Strict positivity $0 < w_0$ of the single reduced weight in standardized case **K1**. -/
theorem weightsK1Std3D_zero_pos : 0 < weightsK1Std3D 0 := by simp

/-- In standardized coordinates ($M_{000} = 1$, $M_{100} = M_{010} = M_{001} = 0$), the
single-particle reduction `(velocitiesK1Std3D, weightsK1Std3D)` preserves all 3D moments up to
order $1$. -/
theorem preservesMomentsUpTo_one_k1Std3D {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    (h000 : moment3D vOrig wOrig 0 0 0 = 1)
    (h100 : moment3D vOrig wOrig 1 0 0 = 0)
    (h010 : moment3D vOrig wOrig 0 1 0 = 0)
    (h001 : moment3D vOrig wOrig 0 0 1 = 0) :
    PreservesMomentsUpTo 1 vOrig wOrig velocitiesK1Std3D weightsK1Std3D := by
  rw [preservesMomentsUpTo_three_iff_moment3D]
  intro kx ky kz hle
  have hcases : (kx = 0 ∧ ky = 0 ∧ kz = 0) ∨ (kx = 1 ∧ ky = 0 ∧ kz = 0) ∨
      (kx = 0 ∧ ky = 1 ∧ kz = 0) ∨ (kx = 0 ∧ ky = 0 ∧ kz = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rw [moment3D_eq_sum, Fin.sum_univ_one] <;> simp [*]

/-! ### 2. Order $K = 2$ general $10 \times 10$ progenitor matrix in $\mathbb{R}^3$ -/

/-- Block-ordered list of the 10 velocity moment multi-indices of order at most $2$ in
$\mathbb{R}^3$. -/
def momentsIdxK2 : Fin 10 → (Fin 3 → ℕ) :=
  ![![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 2, 0],
    ![0, 0, 1], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

lemma momentsIdxK2_def :
    momentsIdxK2 =
      ![![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 2, 0],
        ![0, 0, 1], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] := by rfl

/-- General 10-particle velocity family for order $K = 2$ in $\mathbb{R}^3$. -/
def velocitiesK2General
    (vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ) :
    Fin 10 → EuclideanSpace ℝ (Fin 3) :=
  ![0, vel3 vx2 0 0, vel3 vx3 0 0, vel3 0 vy4 0, vel3 0 vy5 0,
    vel3 0 0 vz6, vel3 0 0 vz7, vel3 vx8 vy8 0, vel3 vx9 0 vz9, vel3 0 vy10 vz10]

lemma velocitiesK2General_def
    (vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ) :
    velocitiesK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 =
      ![0, vel3 vx2 0 0, vel3 vx3 0 0, vel3 0 vy4 0, vel3 0 vy5 0,
        vel3 0 0 vz6, vel3 0 0 vz7, vel3 vx8 vy8 0, vel3 vx9 0 vz9, vel3 0 vy10 vz10] := by rfl

/-- General $10 \times 10$ block upper-triangular progenitor matrix for order $K = 2$ in
$\mathbb{R}^3$. -/
def progenitorK2General
    (vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  progenitorMatrix momentsIdxK2
    (velocitiesK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10)

lemma progenitorK2General_def
    (vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ) :
    progenitorK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 =
      progenitorMatrix momentsIdxK2
        (velocitiesK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10) := by rfl

private def blockIdxK2 : Fin 10 → Fin 7 := ![0, 1, 1, 2, 2, 3, 3, 4, 5, 6]

private lemma progenitorK2General_blockTriangular
    (vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ) :
    (progenitorK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10).BlockTriangular
      blockIdxK2 := by
  intro i j hij
  rw [progenitorK2General_def, progenitorMatrix_apply, momentsIdxK2_def, velocitiesK2General_def]
  fin_cases i <;> fin_cases j <;> simp [blockIdxK2] at hij ⊢

private lemma det_toSquareBlock_single (M : Matrix (Fin 10) (Fin 10) ℝ) (k : Fin 7)
    (i₀ : Fin 10) (h : ∀ i : Fin 10, blockIdxK2 i = k ↔ i = i₀) :
    (M.toSquareBlock blockIdxK2 k).det = M i₀ i₀ := by
  let e : Fin 1 ≃ {i : Fin 10 // blockIdxK2 i = k} :=
    { toFun := fun _ ↦ ⟨i₀, (h i₀).mpr rfl⟩
      invFun := fun _ ↦ 0
      left_inv := fun m ↦ by fin_cases m; rfl
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext ((h i).mp hi).symm }
  rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_one]; rfl

private lemma det_toSquareBlock_pair (M : Matrix (Fin 10) (Fin 10) ℝ) (k : Fin 7)
    (i₀ i₁ : Fin 10) (hne : i₀ ≠ i₁)
    (h : ∀ i : Fin 10, blockIdxK2 i = k ↔ i = i₀ ∨ i = i₁) :
    (M.toSquareBlock blockIdxK2 k).det = M i₀ i₀ * M i₁ i₁ - M i₀ i₁ * M i₁ i₀ := by
  let e : Fin 2 ≃ {i : Fin 10 // blockIdxK2 i = k} :=
    { toFun := ![⟨i₀, (h i₀).mpr (Or.inl rfl)⟩, ⟨i₁, (h i₁).mpr (Or.inr rfl)⟩]
      invFun := fun j ↦ if j.1 = i₀ then 0 else 1
      left_inv := fun m ↦ by
        fin_cases m
        · simp
        · simp [hne.symm]
      right_inv := fun ⟨i, hi⟩ ↦ by
        rcases (h i).mp hi with rfl | rfl
        · simp
        · simp [hne.symm] }
  rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]; rfl

/-- Exact factored determinant of the $10 \times 10$ order-$2$ progenitor matrix
`progenitorK2General`. -/
theorem det_progenitorK2General
    (vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ) :
    (progenitorK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10).det =
      (vx2 * vx3 * (vx3 - vx2)) * (vy4 * vy5 * (vy5 - vy4)) * (vz6 * vz7 * (vz7 - vz6)) *
        (vx8 * vy8) * (vx9 * vz9) * (vy10 * vz10) := by
  let P := progenitorK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10
  have hdet : P.det = ∏ k : Fin 7, (P.toSquareBlock blockIdxK2 k).det :=
    (progenitorK2General_blockTriangular
      vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10).det_fintype
  have h0 : (P.toSquareBlock blockIdxK2 0).det = P 0 0 :=
    det_toSquareBlock_single P 0 0 fun i ↦ by fin_cases i <;> decide
  have hx : (P.toSquareBlock blockIdxK2 1).det = P 1 1 * P 2 2 - P 1 2 * P 2 1 :=
    det_toSquareBlock_pair P 1 1 2 (by decide) fun i ↦ by fin_cases i <;> decide
  have hy : (P.toSquareBlock blockIdxK2 2).det = P 3 3 * P 4 4 - P 3 4 * P 4 3 :=
    det_toSquareBlock_pair P 2 3 4 (by decide) fun i ↦ by fin_cases i <;> decide
  have hz : (P.toSquareBlock blockIdxK2 3).det = P 5 5 * P 6 6 - P 5 6 * P 6 5 :=
    det_toSquareBlock_pair P 3 5 6 (by decide) fun i ↦ by fin_cases i <;> decide
  have hxy : (P.toSquareBlock blockIdxK2 4).det = P 7 7 :=
    det_toSquareBlock_single P 4 7 fun i ↦ by fin_cases i <;> decide
  have hxz : (P.toSquareBlock blockIdxK2 5).det = P 8 8 :=
    det_toSquareBlock_single P 5 8 fun i ↦ by fin_cases i <;> decide
  have hyz : (P.toSquareBlock blockIdxK2 6).det = P 9 9 :=
    det_toSquareBlock_single P 6 9 fun i ↦ by fin_cases i <;> decide
  change P.det = _
  rw [hdet, Fin.prod_univ_seven, h0, hx, hy, hz, hxy, hxz, hyz]
  simp only [P, progenitorK2General_def, progenitorMatrix_apply, momentsIdxK2_def,
    velocitiesK2General_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    monomialEval_fin3, vel3_apply_zero, vel3_apply_one, vel3_apply_two, pow_zero, pow_one]
  ring

/-- The $10 \times 10$ order-$2$ progenitor matrix `progenitorK2General` is invertible iff all
twelve active velocity parameters are nonzero and the three Vandermonde distinctness conditions
$v_{x,3} \neq v_{x,2}$, $v_{y,5} \neq v_{y,4}$, $v_{z,7} \neq v_{z,6}$ hold. -/
theorem isUnit_progenitorK2General_iff
    {vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10 : ℝ} :
    IsUnit (progenitorK2General vx2 vx3 vy4 vy5 vz6 vz7 vx8 vy8 vx9 vz9 vy10 vz10) ↔
      vx2 ≠ 0 ∧ vx3 ≠ 0 ∧ vy4 ≠ 0 ∧ vy5 ≠ 0 ∧ vz6 ≠ 0 ∧ vz7 ≠ 0 ∧
      vx8 ≠ 0 ∧ vy8 ≠ 0 ∧ vx9 ≠ 0 ∧ vz9 ≠ 0 ∧ vy10 ≠ 0 ∧ vz10 ≠ 0 ∧
      vx3 ≠ vx2 ∧ vy5 ≠ vy4 ∧ vz7 ≠ vz6 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_progenitorK2General]
  simp only [mul_ne_zero_iff, sub_ne_zero]; tauto

/-! ### 3. Standardized $K = 2$ positive-weight solution in $\mathbb{R}^2$ -/

/-- Ordered 5-particle velocity family $(0, (s, 0), (-s, 0), (0, s), (0, -s))$ for standardized
$K = 2$ reduction in $\mathbb{R}^2$. -/
def velocitiesK2Std2D (s : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![0, vel2 s 0, vel2 (-s) 0, vel2 0 s, vel2 0 (-s)]

lemma velocitiesK2Std2D_def (s : ℝ) :
    velocitiesK2Std2D s = ![0, vel2 s 0, vel2 (-s) 0, vel2 0 s, vel2 0 (-s)] := by rfl

/-- Explicit 5-particle weights $(1 - 2 / s^2, 1 / (2s^2), 1 / (2s^2), 1 / (2s^2), 1 / (2s^2))$
for standardized $K = 2$ reduction in $\mathbb{R}^2$. -/
def weightsK2Std2D (s : ℝ) : Fin 5 → ℝ :=
  ![1 - 2 / s ^ 2, 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2)]

lemma weightsK2Std2D_def (s : ℝ) :
    weightsK2Std2D s =
      ![1 - 2 / s ^ 2, 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2)] := by
  rfl

/-- Block-ordered list of the six 2D moment multi-indices of order at most $2$. -/
def momentsIdxK2Prog2D : Fin 6 → (Fin 2 → ℕ) :=
  ![![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1]]

lemma momentsIdxK2Prog2D_def :
    momentsIdxK2Prog2D = ![![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1]] := by rfl

/-- Augmented 6-particle 2D velocity family for order $K = 2$. -/
def velocitiesK2Prog2D (vx1 vx2 vy3 vy4 vx5 vy5 : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![0, vel2 vx1 0, vel2 vx2 0, vel2 0 vy3, vel2 0 vy4, vel2 vx5 vy5]

lemma velocitiesK2Prog2D_def (vx1 vx2 vy3 vy4 vx5 vy5 : ℝ) :
    velocitiesK2Prog2D vx1 vx2 vy3 vy4 vx5 vy5 =
      ![0, vel2 vx1 0, vel2 vx2 0, vel2 0 vy3, vel2 0 vy4, vel2 vx5 vy5] := by rfl

/-- Augmented $6 \times 6$ 2D order-$2$ progenitor matrix. -/
def progenitorK2Prog2D (vx1 vx2 vy3 vy4 vx5 vy5 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  progenitorMatrix momentsIdxK2Prog2D (velocitiesK2Prog2D vx1 vx2 vy3 vy4 vx5 vy5)

lemma progenitorK2Prog2D_def (vx1 vx2 vy3 vy4 vx5 vy5 : ℝ) :
    progenitorK2Prog2D vx1 vx2 vy3 vy4 vx5 vy5 =
      progenitorMatrix momentsIdxK2Prog2D (velocitiesK2Prog2D vx1 vx2 vy3 vy4 vx5 vy5) := by rfl

/-- Setting $w_5 = 0$ in the $6 \times 6$ 2D order-$2$ system decouples the sixth particle
$(v_{x,5}, v_{y,5})$ completely and reduces at $(v_{x,1}, v_{x,2}, v_{y,3}, v_{y,4}) =
(s, -s, s, -s)$ ($s \neq 0$) to the 5-particle standardized solution `weightsK2Std2D s`. -/
theorem progenitorK2Prog2D_mulVec {s : ℝ} (hs : s ≠ 0) (vx5 vy5 : ℝ) :
    progenitorK2Prog2D s (-s) s (-s) vx5 vy5 *ᵥ Fin.snoc (weightsK2Std2D s) 0 =
      ![1, 0, 1, 0, 1, 0] := by
  have hw : Fin.snoc (weightsK2Std2D s) 0 =
      ![1 - 2 / s ^ 2, 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 0] := by
    rw [weightsK2Std2D_def]; ext j; fin_cases j <;> rfl
  ext i
  rw [hw, progenitorK2Prog2D_def, progenitorMatrix_mulVec_apply, particleMoment_def,
    Fin.sum_univ_six]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, momentsIdxK2Prog2D_def,
      velocitiesK2Prog2D_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      monomialEval_fin2, PiLp.zero_apply, vel2_apply_zero, vel2_apply_one, pow_zero, pow_one] <;>
    field_simp <;> ring

/-- In standardized 2D coordinates ($M_{00} = 1$, $M_{10} = M_{01} = M_{11} = 0$,
$M_{20} = M_{02} = 1$), the 5-particle scheme `(velocitiesK2Std2D s, weightsK2Std2D s)` preserves
all 2D moments of order at most $2$ for every $s \neq 0$. -/
theorem preservesMomentsUpTo_two_k2Std2D {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 2)) (wOrig : ι → ℝ)
    (h00 : moment2D vOrig wOrig 0 0 = 1) (h10 : moment2D vOrig wOrig 1 0 = 0)
    (h01 : moment2D vOrig wOrig 0 1 = 0) (h20 : moment2D vOrig wOrig 2 0 = 1)
    (h11 : moment2D vOrig wOrig 1 1 = 0) (h02 : moment2D vOrig wOrig 0 2 = 1)
    {s : ℝ} (hs : s ≠ 0) :
    PreservesMomentsUpTo 2 vOrig wOrig (velocitiesK2Std2D s) (weightsK2Std2D s) := by
  rw [preservesMomentsUpTo_two_iff_moment2D]
  intro kx ky hle
  have hcases : (kx = 0 ∧ ky = 0) ∨ (kx = 1 ∧ ky = 0) ∨ (kx = 0 ∧ ky = 1) ∨
      (kx = 2 ∧ ky = 0) ∨ (kx = 1 ∧ ky = 1) ∨ (kx = 0 ∧ ky = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rw [moment2D_eq_sum, Fin.sum_univ_five]
    simp only [velocitiesK2Std2D_def, weightsK2Std2D_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.zero_apply, vel2_apply_zero, vel2_apply_one, pow_zero, pow_one,
      h00, h10, h01, h20, h11, h02]
    field_simp; ring

/-- For $s > 0$, all five weights in `weightsK2Std2D s` are strictly positive iff $\sqrt{2} < s$. -/
theorem weightsK2Std2D_pos_iff {s : ℝ} (hs : 0 < s) :
    (∀ i, 0 < weightsK2Std2D s i) ↔ √2 < s := by
  have hpos : 0 < 1 / (2 * s ^ 2) := by positivity
  rw [← one_sub_div_sq_pos_iff (by norm_num : (0 : ℝ) ≤ 2) hs]
  refine ⟨fun h ↦ ?_, fun h0 i ↦ ?_⟩
  · have h0 := h 0; rwa [weightsK2Std2D_def] at h0
  · rw [weightsK2Std2D_def]
    fin_cases i
    · exact h0
    all_goals exact hpos

/-! ### 4. Standardized $K = 2$ solution in $\mathbb{R}^3$ and $s = \sqrt{3}$ boundary -/

/-- Symmetric 7-particle velocity family for standardized $K = 2$ reduction (**K2**) in
$\mathbb{R}^3$. -/
def velocitiesK2Std3D (s : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![0, vel3 s 0 0, vel3 (-s) 0 0, vel3 0 s 0, vel3 0 (-s) 0, vel3 0 0 s, vel3 0 0 (-s)]

lemma velocitiesK2Std3D_def (s : ℝ) :
    velocitiesK2Std3D s =
      ![0, vel3 s 0 0, vel3 (-s) 0 0, vel3 0 s 0, vel3 0 (-s) 0, vel3 0 0 s, vel3 0 0 (-s)] := by
  rfl

/-- Explicit 7-particle weights for standardized $K = 2$ reduction (**K2**) in $\mathbb{R}^3$. -/
def weightsK2Std3D (s : ℝ) : Fin 7 → ℝ :=
  ![1 - 3 / s ^ 2, 1 / (2 * s ^ 2), 1 / (2 * s ^ 2),
    1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2)]

lemma weightsK2Std3D_def (s : ℝ) :
    weightsK2Std3D s =
      ![1 - 3 / s ^ 2, 1 / (2 * s ^ 2), 1 / (2 * s ^ 2),
        1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2), 1 / (2 * s ^ 2)] := by rfl

/-- In standardized 3D coordinates ($M_{000} = 1$, $M_{100} = M_{010} = M_{001} = 0$,
$M_{200} = M_{020} = M_{002} = 1$, $M_{110} = M_{101} = M_{011} = 0$), the 7-particle scheme
`(velocitiesK2Std3D s, weightsK2Std3D s)` preserves all 3D moments up to order $2$ for every
$s \neq 0$. -/
theorem preservesMomentsUpTo_two_k2Std3D {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    (h000 : moment3D vOrig wOrig 0 0 0 = 1) (h100 : moment3D vOrig wOrig 1 0 0 = 0)
    (h010 : moment3D vOrig wOrig 0 1 0 = 0) (h001 : moment3D vOrig wOrig 0 0 1 = 0)
    (h200 : moment3D vOrig wOrig 2 0 0 = 1) (h020 : moment3D vOrig wOrig 0 2 0 = 1)
    (h002 : moment3D vOrig wOrig 0 0 2 = 1) (h110 : moment3D vOrig wOrig 1 1 0 = 0)
    (h101 : moment3D vOrig wOrig 1 0 1 = 0) (h011 : moment3D vOrig wOrig 0 1 1 = 0)
    {s : ℝ} (hs : s ≠ 0) :
    PreservesMomentsUpTo 2 vOrig wOrig (velocitiesK2Std3D s) (weightsK2Std3D s) := by
  rw [preservesMomentsUpTo_three_iff_moment3D]
  intro kx ky kz hle
  rcases order_le_two_3D_cases hle with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    rw [moment3D_eq_sum, Fin.sum_univ_seven]
    simp only [velocitiesK2Std3D_def, weightsK2Std3D_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.zero_apply, vel3_apply_zero, vel3_apply_one, vel3_apply_two,
      pow_zero, pow_one, h000, h100, h010, h001, h200, h020, h002, h110, h101, h011]
    field_simp; ring

/-- For $s > 0$, all seven weights in `weightsK2Std3D s` are nonnegative iff $\sqrt{3} \le s$. -/
theorem weightsK2Std3D_nonneg_iff {s : ℝ} (hs : 0 < s) :
    (∀ i, 0 ≤ weightsK2Std3D s i) ↔ √3 ≤ s := by
  have hnn : 0 ≤ 1 / (2 * s ^ 2) := by positivity
  rw [← one_sub_div_sq_nonneg_iff (by norm_num : (0 : ℝ) ≤ 3) hs]
  refine ⟨fun h ↦ ?_, fun h0 i ↦ ?_⟩
  · have h0 := h 0; rwa [weightsK2Std3D_def] at h0
  · rw [weightsK2Std3D_def]
    fin_cases i
    · exact h0
    all_goals exact hnn

/-- For $s > 0$, all weights in `weightsK2Std3D s` are strictly positive iff $\sqrt{3} < s$. -/
theorem weightsK2Std3D_pos_iff {s : ℝ} (hs : 0 < s) :
    (∀ i, 0 < weightsK2Std3D s i) ↔ √3 < s := by
  have hpos : 0 < 1 / (2 * s ^ 2) := by positivity
  rw [← one_sub_div_sq_pos_iff (by norm_num : (0 : ℝ) ≤ 3) hs]
  refine ⟨fun h ↦ ?_, fun h0 i ↦ ?_⟩
  · have h0 := h 0; rwa [weightsK2Std3D_def] at h0
  · rw [weightsK2Std3D_def]
    fin_cases i
    · exact h0
    all_goals exact hpos

/-- Boundary witness at $s = \sqrt{3}$: the origin particle weight in `weightsK2Std3D (√3)`
vanishes. -/
theorem erratum_k2Std3D_sqrt_three_zero : weightsK2Std3D (√3) 0 = 0 := by
  rw [weightsK2Std3D_def, Matrix.cons_val_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- At the boundary $s = \sqrt{3}$, it is not the case that all seven weights in
`weightsK2Std3D (√3)` are strictly positive. -/
theorem erratum_k2Std3D_sqrt_three_not_pos : ¬ ∀ i, 0 < weightsK2Std3D (√3) i := by
  intro h; have h0 := h 0; rw [erratum_k2Std3D_sqrt_three_zero] at h0; exact lt_irrefl 0 h0

/-- Lama, Zweck, and Goeckner's 6-particle velocity family at $s = \sqrt{3}$, obtained from
`velocitiesK2Std3D (√3)` by omitting the zero-weight origin particle. -/
def velocitiesK2Lama3D : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![vel3 (√3) 0 0, vel3 (-√3) 0 0, vel3 0 (√3) 0, vel3 0 (-√3) 0,
    vel3 0 0 (√3), vel3 0 0 (-√3)]

lemma velocitiesK2Lama3D_def :
    velocitiesK2Lama3D =
      ![vel3 (√3) 0 0, vel3 (-√3) 0 0, vel3 0 (√3) 0, vel3 0 (-√3) 0,
        vel3 0 0 (√3), vel3 0 0 (-√3)] := by rfl

/-- Uniform strictly positive weights $w_i = 1 / 6$ of Lama et al.'s 6-particle standardized
$K = 2$ reduction at $s = \sqrt{3}$. -/
def weightsK2Lama3D : Fin 6 → ℝ := fun _ ↦ 1 / 6

lemma weightsK2Lama3D_def : weightsK2Lama3D = fun _ ↦ (1 / 6 : ℝ) := by rfl

@[simp, grind =] lemma weightsK2Lama3D_apply (i : Fin 6) : weightsK2Lama3D i = 1 / 6 := by rfl

/-- Every weight in Lama et al.'s 6-particle standardized $K = 2$ reduction is strictly positive. -/
theorem weightsK2Lama3D_pos (i : Fin 6) : 0 < weightsK2Lama3D i := by
  rw [weightsK2Lama3D_apply]; norm_num

private lemma particleMoment_k2Lama3D_eq (k : Fin 3 → ℕ) :
    particleMoment velocitiesK2Lama3D weightsK2Lama3D k =
      particleMoment (velocitiesK2Std3D (√3)) (weightsK2Std3D (√3)) k := by
  have hv : ∀ j : Fin 6, velocitiesK2Lama3D j = velocitiesK2Std3D (√3) j.succ := fun j ↦ by
    fin_cases j <;> rfl
  have hw : ∀ j : Fin 6, weightsK2Lama3D j = weightsK2Std3D (√3) j.succ := fun j ↦ by
    rw [weightsK2Lama3D_apply, weightsK2Std3D_def]
    fin_cases j <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  conv_lhs => rw [particleMoment_def]
  conv_rhs =>
    rw [particleMoment_def, Fin.sum_univ_succ, erratum_k2Std3D_sqrt_three_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hv j, hw j]

/-- Lama et al.'s 6-particle strictly positive ($1 / 6$) reduction preserves all 3D moments up to
order $2$ for any ensemble with standardized order-$\le 2$ moments. -/
theorem preservesMomentsUpTo_two_k2Lama3D {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    (h000 : moment3D vOrig wOrig 0 0 0 = 1) (h100 : moment3D vOrig wOrig 1 0 0 = 0)
    (h010 : moment3D vOrig wOrig 0 1 0 = 0) (h001 : moment3D vOrig wOrig 0 0 1 = 0)
    (h200 : moment3D vOrig wOrig 2 0 0 = 1) (h020 : moment3D vOrig wOrig 0 2 0 = 1)
    (h002 : moment3D vOrig wOrig 0 0 2 = 1) (h110 : moment3D vOrig wOrig 1 1 0 = 0)
    (h101 : moment3D vOrig wOrig 1 0 1 = 0) (h011 : moment3D vOrig wOrig 0 1 1 = 0) :
    PreservesMomentsUpTo 2 vOrig wOrig velocitiesK2Lama3D weightsK2Lama3D := by
  have hs : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hstd := preservesMomentsUpTo_two_k2Std3D vOrig wOrig
    h000 h100 h010 h001 h200 h020 h002 h110 h101 h011 hs
  rw [preservesMomentsUpTo_iff] at hstd ⊢
  intro k hk; rw [particleMoment_k2Lama3D_eq]; exact hstd k hk

/-! ### 5. Standardized case K2.5 (order $\le 2$ plus $M_{300}, M_{030}, M_{003}$) -/

/-- 10-particle pure-axis velocity family for standardized case **K2.5** in $\mathbb{R}^3$,
consisting of the origin particle plus three pure-$a$ particles
$(\beta_a s, -\beta_a s, \beta_a l_a s)$ along each coordinate axis $a \in \{x, y, z\}$. -/
def velocitiesK25Std3D (s lx ly lz βx βy βz : ℝ) : Fin 10 → EuclideanSpace ℝ (Fin 3) :=
  ![0, vel3 (βx * s) 0 0, vel3 (-βx * s) 0 0, vel3 (βx * lx * s) 0 0,
    vel3 0 (βy * s) 0, vel3 0 (-βy * s) 0, vel3 0 (βy * ly * s) 0,
    vel3 0 0 (βz * s), vel3 0 0 (-βz * s), vel3 0 0 (βz * lz * s)]

lemma velocitiesK25Std3D_def (s lx ly lz βx βy βz : ℝ) :
    velocitiesK25Std3D s lx ly lz βx βy βz =
      ![0, vel3 (βx * s) 0 0, vel3 (-βx * s) 0 0, vel3 (βx * lx * s) 0 0,
        vel3 0 (βy * s) 0, vel3 0 (-βy * s) 0, vel3 0 (βy * ly * s) 0,
        vel3 0 0 (βz * s), vel3 0 0 (-βz * s), vel3 0 0 (βz * lz * s)] := by rfl

/-- Explicit 10-particle weight vector for standardized case **K2.5** preserving all moments of
order at most $2$ together with $M_{300}$, $M_{030}$, and $M_{003}$. -/
def weightsK25Std3D (M300 M030 M003 s lx ly lz βx βy βz : ℝ) : Fin 10 → ℝ :=
  ![1 - 3 / s ^ 2 + (βx * M300 / lx + βy * M030 / ly + βz * M003 / lz) / s ^ 3,
    (s - βx * M300 / (lx - 1)) / (2 * s ^ 3), (s - βx * M300 / (lx + 1)) / (2 * s ^ 3),
    βx * M300 / ((lx ^ 2 - 1) * lx * s ^ 3),
    (s - βy * M030 / (ly - 1)) / (2 * s ^ 3), (s - βy * M030 / (ly + 1)) / (2 * s ^ 3),
    βy * M030 / ((ly ^ 2 - 1) * ly * s ^ 3),
    (s - βz * M003 / (lz - 1)) / (2 * s ^ 3), (s - βz * M003 / (lz + 1)) / (2 * s ^ 3),
    βz * M003 / ((lz ^ 2 - 1) * lz * s ^ 3)]

lemma weightsK25Std3D_def (M300 M030 M003 s lx ly lz βx βy βz : ℝ) :
    weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz =
      ![1 - 3 / s ^ 2 + (βx * M300 / lx + βy * M030 / ly + βz * M003 / lz) / s ^ 3,
        (s - βx * M300 / (lx - 1)) / (2 * s ^ 3), (s - βx * M300 / (lx + 1)) / (2 * s ^ 3),
        βx * M300 / ((lx ^ 2 - 1) * lx * s ^ 3),
        (s - βy * M030 / (ly - 1)) / (2 * s ^ 3), (s - βy * M030 / (ly + 1)) / (2 * s ^ 3),
        βy * M030 / ((ly ^ 2 - 1) * ly * s ^ 3),
        (s - βz * M003 / (lz - 1)) / (2 * s ^ 3), (s - βz * M003 / (lz + 1)) / (2 * s ^ 3),
        βz * M003 / ((lz ^ 2 - 1) * lz * s ^ 3)] := by rfl

private lemma k25_axis_moments (M3 : ℝ) {s l β : ℝ}
    (hs : s ≠ 0) (hl : l ∉ ({0, 1, -1} : Set ℝ)) (hβ : β ^ 2 = 1) :
    let w1 := (s - β * M3 / (l - 1)) / (2 * s ^ 3)
    let w2 := (s - β * M3 / (l + 1)) / (2 * s ^ 3)
    let w3 := β * M3 / ((l ^ 2 - 1) * l * s ^ 3)
    w1 + w2 + w3 = 1 / s ^ 2 - (β * M3 / l) / s ^ 3 ∧
      w1 * (β * s) + w2 * (-β * s) + w3 * (β * l * s) = 0 ∧
      w1 * (β * s) ^ 2 + w2 * (-β * s) ^ 2 + w3 * (β * l * s) ^ 2 = 1 ∧
      w1 * (β * s) ^ 3 + w2 * (-β * s) ^ 3 + w3 * (β * l * s) ^ 3 = M3 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
  rcases hl with ⟨hl0, hl1, hln1⟩
  have hlm1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hlp1 : l + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
  have hl2 : l ^ 2 - 1 ≠ 0 := by
    have hf : l ^ 2 - 1 = (l - 1) * (l + 1) := by ring
    rw [hf]; exact mul_ne_zero hlm1 hlp1
  dsimp only
  rcases sq_eq_one_iff.mp hβ with rfl | rfl <;>
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

private lemma sum_fin10_eq {f : Fin 10 → ℝ} :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + f 2 + f 3) + (f 4 + f 5 + f 6) + (f 7 + f 8 + f 9) := by
  have h : (∑ j : Fin 10, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [h]; ring

private lemma moment3D_k25_pure_x (M300 M030 M003 s lx ly lz βx βy βz : ℝ) {n : ℕ} (hn : n ≠ 0) :
    moment3D (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) n 0 0 =
      (s - βx * M300 / (lx - 1)) / (2 * s ^ 3) * (βx * s) ^ n +
        (s - βx * M300 / (lx + 1)) / (2 * s ^ 3) * (-βx * s) ^ n +
        βx * M300 / ((lx ^ 2 - 1) * lx * s ^ 3) * (βx * lx * s) ^ n := by
  rw [moment3D_eq_sum, sum_fin10_eq]
  simp [velocitiesK25Std3D_def, weightsK25Std3D_def, zero_pow hn]

private lemma moment3D_k25_pure_y (M300 M030 M003 s lx ly lz βx βy βz : ℝ) {n : ℕ} (hn : n ≠ 0) :
    moment3D (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) 0 n 0 =
      (s - βy * M030 / (ly - 1)) / (2 * s ^ 3) * (βy * s) ^ n +
        (s - βy * M030 / (ly + 1)) / (2 * s ^ 3) * (-βy * s) ^ n +
        βy * M030 / ((ly ^ 2 - 1) * ly * s ^ 3) * (βy * ly * s) ^ n := by
  rw [moment3D_eq_sum, sum_fin10_eq]
  simp [velocitiesK25Std3D_def, weightsK25Std3D_def, zero_pow hn]

private lemma moment3D_k25_pure_z (M300 M030 M003 s lx ly lz βx βy βz : ℝ) {n : ℕ} (hn : n ≠ 0) :
    moment3D (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) 0 0 n =
      (s - βz * M003 / (lz - 1)) / (2 * s ^ 3) * (βz * s) ^ n +
        (s - βz * M003 / (lz + 1)) / (2 * s ^ 3) * (-βz * s) ^ n +
        βz * M003 / ((lz ^ 2 - 1) * lz * s ^ 3) * (βz * lz * s) ^ n := by
  rw [moment3D_eq_sum, sum_fin10_eq]
  simp [velocitiesK25Std3D_def, weightsK25Std3D_def, zero_pow hn]

/-- Exact preservation of the axial third moment $M_{300}$ by the **K2.5** scheme. -/
theorem moment3D_k25Std3D_300 (M300 M030 M003 : ℝ)
    {s lx : ℝ} (hs : s ≠ 0) (hlx : lx ∉ ({0, 1, -1} : Set ℝ))
    (ly lz : ℝ) {βx : ℝ} (hβx : βx ^ 2 = 1) (βy βz : ℝ) :
    moment3D (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) 3 0 0 = M300 :=
  (moment3D_k25_pure_x M300 M030 M003 s lx ly lz βx βy βz (by decide)).trans
    (k25_axis_moments M300 hs hlx hβx).2.2.2

/-- Exact preservation of the axial third moment $M_{030}$ by the **K2.5** scheme. -/
theorem moment3D_k25Std3D_030 (M300 M030 M003 : ℝ)
    {s : ℝ} (hs : s ≠ 0) (lx : ℝ) {ly : ℝ} (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (lz βx : ℝ) {βy : ℝ} (hβy : βy ^ 2 = 1) (βz : ℝ) :
    moment3D (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) 0 3 0 = M030 :=
  (moment3D_k25_pure_y M300 M030 M003 s lx ly lz βx βy βz (by decide)).trans
    (k25_axis_moments M030 hs hly hβy).2.2.2

/-- Exact preservation of the axial third moment $M_{003}$ by the **K2.5** scheme. -/
theorem moment3D_k25Std3D_003 (M300 M030 M003 : ℝ)
    {s : ℝ} (hs : s ≠ 0) (lx ly : ℝ) {lz : ℝ} (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (βx βy : ℝ) {βz : ℝ} (hβz : βz ^ 2 = 1) :
    moment3D (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) 0 0 3 = M003 :=
  (moment3D_k25_pure_z M300 M030 M003 s lx ly lz βx βy βz (by decide)).trans
    (k25_axis_moments M003 hs hlz hβz).2.2.2

/-- In standardized 3D coordinates, the 10-particle **K2.5** scheme preserves all moments of order
at most $2$ whenever $s \neq 0$, $l_x, l_y, l_z \notin \{0, 1, -1\}$, and
$\beta_x^2 = \beta_y^2 = \beta_z^2 = 1$. -/
theorem preservesMomentsUpTo_two_k25Std3D {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    (h000 : moment3D vOrig wOrig 0 0 0 = 1) (h100 : moment3D vOrig wOrig 1 0 0 = 0)
    (h010 : moment3D vOrig wOrig 0 1 0 = 0) (h001 : moment3D vOrig wOrig 0 0 1 = 0)
    (h200 : moment3D vOrig wOrig 2 0 0 = 1) (h020 : moment3D vOrig wOrig 0 2 0 = 1)
    (h002 : moment3D vOrig wOrig 0 0 2 = 1) (h110 : moment3D vOrig wOrig 1 1 0 = 0)
    (h101 : moment3D vOrig wOrig 1 0 1 = 0) (h011 : moment3D vOrig wOrig 0 1 1 = 0)
    (M300 M030 M003 : ℝ)
    {s lx ly lz βx βy βz : ℝ} (hs : s ≠ 0)
    (hlx : lx ∉ ({0, 1, -1} : Set ℝ)) (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (hβx : βx ^ 2 = 1) (hβy : βy ^ 2 = 1) (hβz : βz ^ 2 = 1) :
    PreservesMomentsUpTo 2 vOrig wOrig
      (velocitiesK25Std3D s lx ly lz βx βy βz)
      (weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz) := by
  rcases k25_axis_moments M300 hs hlx hβx with ⟨hx0, hx1, hx2, -⟩
  rcases k25_axis_moments M030 hs hly hβy with ⟨hy0, hy1, hy2, -⟩
  rcases k25_axis_moments M003 hs hlz hβz with ⟨hz0, hz1, hz2, -⟩
  rw [preservesMomentsUpTo_three_iff_moment3D]
  intro kx ky kz hle
  rcases order_le_two_3D_cases hle with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [h000, moment3D_eq_sum, sum_fin10_eq]
    simp only [velocitiesK25Std3D_def, weightsK25Std3D_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one]
    rw [hx0, hy0, hz0]; ring
  · rw [h100, moment3D_k25_pure_x _ _ _ _ _ _ _ _ _ _ (by decide)]; simpa only [pow_one] using hx1
  · rw [h010, moment3D_k25_pure_y _ _ _ _ _ _ _ _ _ _ (by decide)]; simpa only [pow_one] using hy1
  · rw [h001, moment3D_k25_pure_z _ _ _ _ _ _ _ _ _ _ (by decide)]; simpa only [pow_one] using hz1
  · rw [h200, moment3D_k25_pure_x _ _ _ _ _ _ _ _ _ _ (by decide)]; exact hx2
  · rw [h020, moment3D_k25_pure_y _ _ _ _ _ _ _ _ _ _ (by decide)]; exact hy2
  · rw [h002, moment3D_k25_pure_z _ _ _ _ _ _ _ _ _ _ (by decide)]; exact hz2
  · rw [h110, moment3D_eq_sum, sum_fin10_eq]; simp [velocitiesK25Std3D_def]
  · rw [h101, moment3D_eq_sum, sum_fin10_eq]; simp [velocitiesK25Std3D_def]
  · rw [h011, moment3D_eq_sum, sum_fin10_eq]; simp [velocitiesK25Std3D_def]

private lemma k25_axis_pos_choice (M3 : ℝ) {l : ℝ} (hl_pos : 0 < l) (hl_ne : l ≠ 1) :
    ∃ β : ℝ, β ∈ ({1, -1} : Set ℝ) ∧
      ∀ s : ℝ, |M3 / (l - 1)| + |M3 / (l + 1)| < s →
        0 < (s - β * M3 / (l - 1)) / (2 * s ^ 3) ∧
        0 < (s - β * M3 / (l + 1)) / (2 * s ^ 3) ∧
        0 ≤ β * M3 / ((l ^ 2 - 1) * l * s ^ 3) ∧
        (M3 ≠ 0 → 0 < β * M3 / ((l ^ 2 - 1) * l * s ^ 3)) := by
  let x : ℝ := M3 / (l ^ 2 - 1)
  let β : ℝ := unitSign x
  have hβ_mem : β ∈ ({1, -1} : Set ℝ) := by
    rcases unitSign_eq_one_or_neg_one x with h | h <;> simp [β, h]
  have hβ_abs : |β| = 1 := by rcases hβ_mem with h1 | h1 <;> rw [h1] <;> norm_num
  have hl2_ne : l ^ 2 - 1 ≠ 0 := by intro h; rcases hl_ne.lt_or_gt with hlt | hgt <;> nlinarith
  have hβx : (β * M3) / (l ^ 2 - 1) = |x| := by
    rw [mul_div_assoc]; change unitSign x * x = |x|
    nth_rw 2 [← unitSign_mul_abs x]
    rw [← mul_assoc, ← sq, unitSign_sq, one_mul]
  refine ⟨β, hβ_mem, fun s hs_gt ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs_gt
  have h2s3 : 0 < 2 * s ^ 3 := by positivity
  have hls3 : 0 < l * s ^ 3 := by positivity
  have habs1 : |β * M3 / (l - 1)| = |M3 / (l - 1)| := by
    rw [mul_div_assoc, abs_mul, hβ_abs, one_mul]
  have habs2 : |β * M3 / (l + 1)| = |M3 / (l + 1)| := by
    rw [mul_div_assoc, abs_mul, hβ_abs, one_mul]
  have hw1 : 0 < (s - β * M3 / (l - 1)) / (2 * s ^ 3) :=
    div_pos (by linarith [le_abs_self (β * M3 / (l - 1)), abs_nonneg (M3 / (l + 1)), habs1]) h2s3
  have hw2 : 0 < (s - β * M3 / (l + 1)) / (2 * s ^ 3) :=
    div_pos (by linarith [le_abs_self (β * M3 / (l + 1)), abs_nonneg (M3 / (l - 1)), habs2]) h2s3
  have hw3_eq : β * M3 / ((l ^ 2 - 1) * l * s ^ 3) = |x| / (l * s ^ 3) := by
    rw [mul_assoc (l ^ 2 - 1) l (s ^ 3), ← div_div, hβx]
  exact ⟨hw1, hw2, hw3_eq ▸ div_nonneg (abs_nonneg x) hls3.le, fun hM3 ↦
    hw3_eq ▸ div_pos (abs_pos.mpr (div_ne_zero hM3 hl2_ne)) hls3⟩

/-- For any stretching parameters $0 < l_x, l_y, l_z \neq 1$ and any axial third moments
$M_{300}, M_{030}, M_{003} \in \mathbb{R}$, there exist $s > 0$ and unit signs
$\beta_x, \beta_y, \beta_z \in \{1, -1\}$ such that all 10 weights in `weightsK25Std3D` are
nonnegative, $w_0 > 0$, and all 10 weights are strictly positive whenever
$M_{300}, M_{030}, M_{003}$ are all nonzero. -/
theorem exists_speed_weightsK25Std3D_nonneg
    {lx ly lz : ℝ} (hlx_pos : 0 < lx) (hlx_ne : lx ≠ 1)
    (hly_pos : 0 < ly) (hly_ne : ly ≠ 1)
    (hlz_pos : 0 < lz) (hlz_ne : lz ≠ 1)
    (M300 M030 M003 : ℝ) :
    ∃ s βx βy βz : ℝ,
      0 < s ∧
      βx ∈ ({1, -1} : Set ℝ) ∧ βy ∈ ({1, -1} : Set ℝ) ∧ βz ∈ ({1, -1} : Set ℝ) ∧
      (∀ i, 0 ≤ weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz i) ∧
      0 < weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz 0 ∧
      (M300 ≠ 0 → M030 ≠ 0 → M003 ≠ 0 →
        ∀ i, 0 < weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz i) := by
  obtain ⟨βx, hβx, hx⟩ := k25_axis_pos_choice M300 hlx_pos hlx_ne
  obtain ⟨βy, hβy, hy⟩ := k25_axis_pos_choice M030 hly_pos hly_ne
  obtain ⟨βz, hβz, hz⟩ := k25_axis_pos_choice M003 hlz_pos hlz_ne
  let C := βx * M300 / lx + βy * M030 / ly + βz * M003 / lz
  let bx := |M300 / (lx - 1)| + |M300 / (lx + 1)|
  let by_ := |M030 / (ly - 1)| + |M030 / (ly + 1)|
  let bz := |M003 / (lz - 1)| + |M003 / (lz + 1)|
  let s := 3 + |C| + bx + by_ + bz
  have hbx_nn : 0 ≤ bx := by positivity
  have hby_nn : 0 ≤ by_ := by positivity
  have hbz_nn : 0 ≤ bz := by positivity
  have hC_nn : 0 ≤ |C| := abs_nonneg C
  have hs3 : 3 ≤ s := by dsimp [s]; linarith
  have hsC : |C| ≤ s := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  rcases hx s (by dsimp [s]; linarith) with ⟨hwx1, hwx2, hwx3_nn, hwx3_pos⟩
  rcases hy s (by dsimp [s]; linarith) with ⟨hwy1, hwy2, hwy3_nn, hwy3_pos⟩
  rcases hz s (by dsimp [s]; linarith) with ⟨hwz1, hwz2, hwz3_nn, hwz3_pos⟩
  have hw0 : 0 < weightsK25Std3D M300 M030 M003 s lx ly lz βx βy βz 0 := by
    rw [weightsK25Std3D_def, Matrix.cons_val_zero]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hmul : 1 - 3 / s ^ 2 + C / s ^ 3 = (s ^ 3 - 3 * s + C) / s ^ 3 := by field_simp
    change 0 < 1 - 3 / s ^ 2 + C / s ^ 3
    rw [hmul]; apply div_pos _ (pow_pos hs_pos 3)
    have hC_ge : -s ≤ C := by linarith [neg_abs_le C]
    nlinarith
  refine ⟨s, βx, βy, βz, hs_pos, hβx, hβy, hβz, fun i ↦ ?_, hw0, fun hMx hMy hMz i ↦ ?_⟩
  · fin_cases i
    exacts [hw0.le, hwx1.le, hwx2.le, hwx3_nn, hwy1.le, hwy2.le, hwy3_nn, hwz1.le, hwz2.le, hwz3_nn]
  · fin_cases i
    exacts [hw0, hwx1, hwx2, hwx3_pos hMx, hwy1, hwy2, hwy3_pos hMy, hwz1, hwz2, hwz3_pos hMz]

end Papers.arxiv_2509_13259

end

end
