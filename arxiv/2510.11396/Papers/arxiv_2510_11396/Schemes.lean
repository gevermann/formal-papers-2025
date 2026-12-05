module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11396.Defs

/-!
# Numerical LLF and Explicit Upwind Discretization for the WtE HJB Equation

Finite-difference grid discretization, Local Lax–Friedrichs (LLF) numerical Hamiltonian,
characteristic wave-speed bounds, CFL stability criterion, explicit upwind Hamilton–Jacobi
approximation, and obstacle projection update rules for the Waste-to-Energy (WtE) robust
reachability framework of Bouhmady and Cherkaoui Dekkaki (`arXiv:2510.11396`, Sections 4.1–4.4).

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

- **Computational grid and finite differences**:
  `gridPointZ`, `gridPoint`, `computationalGrid`, `computationalGrid_subset_feasibleDomain`,
  `GridFun`, `GridLE`, `GridFunZ`, `GridLEZ`, `gridExtend`, `diffPosX`, `diffNegX`, `diffPosK`,
  `diffNegK`, `diffPosE`, `diffNegE`, `forwardSlopes`, `backwardSlopes`.
- **General LLF numerical Hamiltonian**:
  `llfHamiltonian`, `llfHamiltonian_consistent`, `llfHamiltonian_mono_psiMinus`,
  `llfHamiltonian_anti_psiPlus`.
- **WtE characteristic speeds, CFL condition, and LLF obstacle scheme**:
  `wteSpeedBoundX`, `wteSpeedBoundK`, `wteSpeedBoundE`, `wteSpeedVec`, `wteMaxSpeedX`,
  `wteMaxSpeedK`, `wteMaxSpeedE`, `wteMaxSpeedVec`, `abs_wteHamiltonian_sub_le_coord`,
  `SatisfiesCFL`, `llfObstacleStep`, `gD_le_llfObstacleStep`, `llfObstacleStep_mono`,
  `llfObstacleStep_sub_le`.
- **Explicit upwind WtE Hamiltonian and bang-bang form**:
  `wteUpwindHam`, `wteUpwindHam_consistent_neg`,
  `wteUpwindHam_consistent_neg_of_mem_nonnegOrthant3`,
  `wteUpwindHam_ne_neg_wteHamiltonian_of_mul_neg`, `wteUpwindHam_mono_zetaMinus`,
  `wteUpwindHam_anti_zetaPlus`, `upwindBangBangQ`, `upwindBangBangI`, `wteUpwindHam_eq_bangBang`.
- **Discrete obstacle update, iteration, and numerical witnesses**:
  `wteInitialGrid`, `wteInitialGrid_eq_gQ`, `repairedUpdateStep`, `literalUpdateStep`,
  `gD_le_repairedUpdateStep`, `repairedUpdateStep_mono`, `repairedUpdateStep_sub_le`,
  `repairedIterate`, `gD_le_repairedIterate`, `table1_cfl_witness`,
  `table1_nominal_dt_not_satisfiesCFL`, `table2Params_literalUpdateStep_collapse`.

## Source correspondence

Formalizes `elsarticle-template-num.tex`, Section 4:
- Section 4.1: 3D uniform computational grid $\mathcal{G}_h$, CFL condition,
  and characteristic speed bounds over $\mathcal{D}$.
- Section 4.2: general Local Lax–Friedrichs numerical Hamiltonian, consistency,
  monotonicity, and $L^\infty$ non-expansiveness with obstacle enforcement.
- Section 4.3: explicit upwind numerical Hamiltonian $\widehat{H}^{\mathrm{LLF}}$ for the WtE
  dynamics and its analytical bang-bang control form $(q^*, I^*)$.
- Section 4.4 and Table 1: initial data
  $V^0 = \max\{g_Q, g_D\}$, fully discrete obstacle time stepping, and parameter CFL diagnostics.

## Formalization Notes

- In Section 4.4, the discrete obstacle projection is written as
  $\min\{V^n - \Delta t\,\widehat{H}^{\mathrm{LLF}}, g_D\}$. Because the constrained HJB equation
  requires $V \ge g_D$ (with $V^0 = \max\{g_Q, g_D\} \ge g_D$), the projection preserving
  obstacle admissibility is $\max\{\cdot, g_D\}$ (`repairedUpdateStep`), whereas
  `literalUpdateStep` ($\min\{\cdot, g_D\}$) collapses interior values outside $\mathcal{M}_Q$
  strictly below $0$ in a single step (`table2Params_literalUpdateStep_collapse`).
- In Section 4.2, $\widehat{H}^{\mathrm{LLF}}$ is written around $+H$,
  whereas Section 4.3's explicit upwind formula `wteUpwindHam` approximates $-H$ (matching backward
  time-to-go stepping $V^{n+1} = V^n - \Delta t\,\widehat{H}^{\mathrm{LLF}}$), and its consistency
  with $-H$ requires $0 \le x K$ (satisfied on $\mathbb{R}^3_+$ and $\mathcal{D}$).
- In Table 1 paired with Table 2, the
  reported explicit step $\Delta t = 30 / 4000$ at $h = 0.5$ exceeds the global box CFL bound
  across $\mathcal{D} = [0, 50]^3$ (`table1_nominal_dt_not_satisfiesCFL`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

open Set

/-! ### 1. Computational Grid and Finite-Difference Operators -/

/-- Integer-indexed grid point `(i * h, j * h, k * h)` in `State3`. -/
noncomputable def gridPointZ (h : ℝ) (i j k : ℤ) : State3 :=
  mkState3 (i * h) (j * h) (k * h)

/-- Definitional formula for `gridPointZ`. -/
theorem gridPointZ_def (h : ℝ) (i j k : ℤ) :
    gridPointZ h i j k = mkState3 (i * h) (j * h) (k * h) := rfl

@[simp, grind =]
theorem gridPointZ_zero (h : ℝ) (i j k : ℤ) : gridPointZ h i j k 0 = i * h := by
  rw [gridPointZ_def, mkState3_zero]

@[simp, grind =]
theorem gridPointZ_one (h : ℝ) (i j k : ℤ) : gridPointZ h i j k 1 = j * h := by
  rw [gridPointZ_def, mkState3_one]

@[simp, grind =]
theorem gridPointZ_two (h : ℝ) (i j k : ℤ) : gridPointZ h i j k 2 = k * h := by
  rw [gridPointZ_def, mkState3_two]

/-- Nonnegative-orthant membership of `gridPointZ h i j k` when `0 ≤ h` and `0 ≤ i, j, k`. -/
theorem gridPointZ_mem_nonnegOrthant3 {h : ℝ} (hh : 0 ≤ h) {i j k : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    gridPointZ h i j k ∈ nonnegOrthant3 := by
  rw [mem_nonnegOrthant3_iff, gridPointZ_zero, gridPointZ_one, gridPointZ_two]
  have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨mul_nonneg hi' hh, mul_nonneg hj' hh, mul_nonneg hk' hh⟩

/-- Natural-number indexed computational grid node `(i * h, j * h, k * h)` in `State3`. -/
noncomputable def gridPoint (h : ℝ) (i j k : ℕ) : State3 :=
  mkState3 (i * h) (j * h) (k * h)

/-- Definitional formula for `gridPoint`. -/
theorem gridPoint_def (h : ℝ) (i j k : ℕ) :
    gridPoint h i j k = mkState3 (i * h) (j * h) (k * h) := rfl

@[simp, grind =]
theorem gridPoint_zero (h : ℝ) (i j k : ℕ) : gridPoint h i j k 0 = i * h := by
  rw [gridPoint_def, mkState3_zero]

@[simp, grind =]
theorem gridPoint_one (h : ℝ) (i j k : ℕ) : gridPoint h i j k 1 = j * h := by
  rw [gridPoint_def, mkState3_one]

@[simp, grind =]
theorem gridPoint_two (h : ℝ) (i j k : ℕ) : gridPoint h i j k 2 = k * h := by
  rw [gridPoint_def, mkState3_two]

@[grind =]
theorem gridPoint_eq_gridPointZ (h : ℝ) (i j k : ℕ) :
    gridPoint h i j k = gridPointZ h i j k := by
  rw [gridPoint_def, gridPointZ_def]
  simp only [Int.cast_natCast]

/-- Every natural-number grid node `gridPoint h i j k` lies in `nonnegOrthant3` when `0 ≤ h`. -/
theorem gridPoint_mem_nonnegOrthant3 {h : ℝ} (hh : 0 ≤ h) (i j k : ℕ) :
    gridPoint h i j k ∈ nonnegOrthant3 := by
  rw [gridPoint_eq_gridPointZ]
  exact gridPointZ_mem_nonnegOrthant3 hh (Int.natCast_nonneg i) (Int.natCast_nonneg j)
    (Int.natCast_nonneg k)

/-- Finite uniform 3D computational grid `𝒢_h` with `Nx × NK × NE` nodes and spacing `h`. -/
def computationalGrid (h : ℝ) (Nx NK NE : ℕ) : Set State3 :=
  {z | ∃ i < Nx, ∃ j < NK, ∃ k < NE, z = gridPoint h i j k}

/-- Definitional formula for `computationalGrid`. -/
theorem computationalGrid_def (h : ℝ) (Nx NK NE : ℕ) :
    computationalGrid h Nx NK NE =
      {z : State3 | ∃ i < Nx, ∃ j < NK, ∃ k < NE, z = gridPoint h i j k} := rfl

@[simp, grind =]
theorem mem_computationalGrid_iff (h : ℝ) (Nx NK NE : ℕ) (z : State3) :
    z ∈ computationalGrid h Nx NK NE ↔
      ∃ i < Nx, ∃ j < NK, ∃ k < NE, z = gridPoint h i j k := Iff.rfl

/-- Inclusion of `gridPoint h i j k` in `computationalGrid h Nx NK NE`. -/
theorem gridPoint_mem_computationalGrid (h : ℝ) {i j k Nx NK NE : ℕ}
    (hi : i < Nx) (hj : j < NK) (hk : k < NE) :
    gridPoint h i j k ∈ computationalGrid h Nx NK NE :=
  ⟨i, hi, j, hj, k, hk, rfl⟩

/-- When `0 ≤ h` and `(Nx * h, NK * h, NE * h)` fits inside `(xMax, KMax, EMax)`, the finite
computational grid `computationalGrid h Nx NK NE` lies in `feasibleDomain p`. -/
theorem computationalGrid_subset_feasibleDomain (p : WteParams) {h : ℝ} (hh : 0 ≤ h)
    {Nx NK NE : ℕ} (hx : (Nx : ℝ) * h ≤ p.xMax) (hK : (NK : ℝ) * h ≤ p.KMax)
    (hE : (NE : ℝ) * h ≤ p.EMax) :
    computationalGrid h Nx NK NE ⊆ feasibleDomain p := by
  rintro z ⟨i, hi, j, hj, k, hk, rfl⟩
  rw [mem_feasibleDomain_iff, gridPoint_zero, gridPoint_one, gridPoint_two]
  have hi_le : (i : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast hi.le
  have hj_le : (j : ℝ) ≤ (NK : ℝ) := by exact_mod_cast hj.le
  have hk_le : (k : ℝ) ≤ (NE : ℝ) := by exact_mod_cast hk.le
  exact ⟨⟨mul_nonneg (Nat.cast_nonneg i) hh, (mul_le_mul_of_nonneg_right hi_le hh).trans hx⟩,
    ⟨mul_nonneg (Nat.cast_nonneg j) hh, (mul_le_mul_of_nonneg_right hj_le hh).trans hK⟩,
    ⟨mul_nonneg (Nat.cast_nonneg k) hh, (mul_le_mul_of_nonneg_right hk_le hh).trans hE⟩⟩

/-- Scalar value function on the natural-indexed 3D grid `ℕ × ℕ × ℕ`. -/
abbrev GridFun : Type := ℕ → ℕ → ℕ → ℝ

/-- Pointwise order on `GridFun`. -/
def GridLE (V W : GridFun) : Prop := ∀ i j k, V i j k ≤ W i j k

/-- Definitional formula for `GridLE`. -/
theorem gridLE_def (V W : GridFun) : GridLE V W = (∀ i j k, V i j k ≤ W i j k) := rfl

@[simp, grind =]
theorem gridLE_iff (V W : GridFun) : GridLE V W ↔ ∀ i j k, V i j k ≤ W i j k := Iff.rfl

/-- Scalar value function on the integer-indexed 3D lattice `ℤ × ℤ × ℤ`. -/
abbrev GridFunZ : Type := ℤ → ℤ → ℤ → ℝ

/-- Pointwise order on `GridFunZ`. -/
def GridLEZ (V W : GridFunZ) : Prop := ∀ i j k, V i j k ≤ W i j k

/-- Definitional formula for `GridLEZ`. -/
theorem gridLEZ_def (V W : GridFunZ) : GridLEZ V W = (∀ i j k, V i j k ≤ W i j k) := rfl

@[simp, grind =]
theorem gridLEZ_iff (V W : GridFunZ) : GridLEZ V W ↔ ∀ i j k, V i j k ≤ W i j k := Iff.rfl

/-- Constant zero-index extension of `V : GridFun` to `GridFunZ`. -/
noncomputable def gridExtend (V : GridFun) : GridFunZ :=
  fun i j k ↦ V i.toNat j.toNat k.toNat

/-- Definitional formula for `gridExtend`. -/
theorem gridExtend_def (V : GridFun) (i j k : ℤ) :
    gridExtend V i j k = V i.toNat j.toNat k.toNat := rfl

@[simp, grind =]
theorem gridExtend_natCast (V : GridFun) (i j k : ℕ) :
    gridExtend V i j k = V i j k := by
  rw [gridExtend_def, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

/-- `gridExtend` preserves pointwise grid ordering. -/
theorem gridExtend_mono {V W : GridFun} (hVW : GridLE V W) :
    GridLEZ (gridExtend V) (gridExtend W) := fun i j k ↦ by
  rw [gridExtend_def, gridExtend_def]
  exact hVW i.toNat j.toNat k.toNat

/-- Forward finite difference `(V(i+1, j, k) - V(i, j, k)) / h` in the `x` coordinate. -/
noncomputable def diffPosX (h : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  (V (i + 1) j k - V i j k) / h

/-- Definitional formula for `diffPosX`. -/
theorem diffPosX_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    diffPosX h V i j k = (V (i + 1) j k - V i j k) / h := rfl

/-- Backward finite difference `(V(i, j, k) - V(i-1, j, k)) / h` in the `x` coordinate. -/
noncomputable def diffNegX (h : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  (V i j k - V (i - 1) j k) / h

/-- Definitional formula for `diffNegX`. -/
theorem diffNegX_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    diffNegX h V i j k = (V i j k - V (i - 1) j k) / h := rfl

/-- Forward finite difference `(V(i, j+1, k) - V(i, j, k)) / h` in the `K` coordinate. -/
noncomputable def diffPosK (h : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  (V i (j + 1) k - V i j k) / h

/-- Definitional formula for `diffPosK`. -/
theorem diffPosK_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    diffPosK h V i j k = (V i (j + 1) k - V i j k) / h := rfl

/-- Backward finite difference `(V(i, j, k) - V(i, j-1, k)) / h` in the `K` coordinate. -/
noncomputable def diffNegK (h : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  (V i j k - V i (j - 1) k) / h

/-- Definitional formula for `diffNegK`. -/
theorem diffNegK_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    diffNegK h V i j k = (V i j k - V i (j - 1) k) / h := rfl

/-- Forward finite difference `(V(i, j, k+1) - V(i, j, k)) / h` in the `E` coordinate. -/
noncomputable def diffPosE (h : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  (V i j (k + 1) - V i j k) / h

/-- Definitional formula for `diffPosE`. -/
theorem diffPosE_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    diffPosE h V i j k = (V i j (k + 1) - V i j k) / h := rfl

/-- Backward finite difference `(V(i, j, k) - V(i, j, k-1)) / h` in the `E` coordinate. -/
noncomputable def diffNegE (h : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  (V i j k - V i j (k - 1)) / h

/-- Definitional formula for `diffNegE`. -/
theorem diffNegE_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    diffNegE h V i j k = (V i j k - V i j (k - 1)) / h := rfl

/-- Vector of forward slopes `(D^+_x V, D^+_K V, D^+_E V)` at `(i, j, k)`. -/
noncomputable def forwardSlopes (h : ℝ) (V : GridFunZ) (i j k : ℤ) : State3 :=
  mkState3 (diffPosX h V i j k) (diffPosK h V i j k) (diffPosE h V i j k)

/-- Definitional formula for `forwardSlopes`. -/
theorem forwardSlopes_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    forwardSlopes h V i j k =
      mkState3 (diffPosX h V i j k) (diffPosK h V i j k) (diffPosE h V i j k) := rfl

@[simp, grind =]
theorem forwardSlopes_zero (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    forwardSlopes h V i j k 0 = diffPosX h V i j k := by
  rw [forwardSlopes_def, mkState3_zero]

@[simp, grind =]
theorem forwardSlopes_one (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    forwardSlopes h V i j k 1 = diffPosK h V i j k := by
  rw [forwardSlopes_def, mkState3_one]

@[simp, grind =]
theorem forwardSlopes_two (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    forwardSlopes h V i j k 2 = diffPosE h V i j k := by
  rw [forwardSlopes_def, mkState3_two]

/-- Vector of backward slopes `(D^-_x V, D^-_K V, D^-_E V)` at `(i, j, k)`. -/
noncomputable def backwardSlopes (h : ℝ) (V : GridFunZ) (i j k : ℤ) : State3 :=
  mkState3 (diffNegX h V i j k) (diffNegK h V i j k) (diffNegE h V i j k)

/-- Definitional formula for `backwardSlopes`. -/
theorem backwardSlopes_def (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    backwardSlopes h V i j k =
      mkState3 (diffNegX h V i j k) (diffNegK h V i j k) (diffNegE h V i j k) := rfl

@[simp, grind =]
theorem backwardSlopes_zero (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    backwardSlopes h V i j k 0 = diffNegX h V i j k := by
  rw [backwardSlopes_def, mkState3_zero]

@[simp, grind =]
theorem backwardSlopes_one (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    backwardSlopes h V i j k 1 = diffNegK h V i j k := by
  rw [backwardSlopes_def, mkState3_one]

@[simp, grind =]
theorem backwardSlopes_two (h : ℝ) (V : GridFunZ) (i j k : ℤ) :
    backwardSlopes h V i j k 2 = diffNegE h V i j k := by
  rw [backwardSlopes_def, mkState3_two]

/-- Shifting a grid function by a constant leaves `forwardSlopes` invariant. -/
@[simp]
theorem forwardSlopes_add_const (h : ℝ) (V : GridFunZ) (M : ℝ) (i j k : ℤ) :
    forwardSlopes h (fun a b c ↦ V a b c + M) i j k = forwardSlopes h V i j k := by
  ext ℓ
  fin_cases ℓ <;> simp [diffPosX_def, diffPosK_def, diffPosE_def]

/-- Shifting a grid function by a constant leaves `backwardSlopes` invariant. -/
@[simp]
theorem backwardSlopes_add_const (h : ℝ) (V : GridFunZ) (M : ℝ) (i j k : ℤ) :
    backwardSlopes h (fun a b c ↦ V a b c + M) i j k = backwardSlopes h V i j k := by
  ext ℓ
  fin_cases ℓ <;> simp [diffNegX_def, diffNegK_def, diffNegE_def]

private lemma forwardSlopes_le_of_center_eq {h : ℝ} (hh : 0 < h) {U W : GridFunZ}
    {i j k : ℤ} (hcenter : U i j k = W i j k) (hUW : GridLEZ U W) :
    ∀ ℓ : Fin 3, forwardSlopes h U i j k ℓ ≤ forwardSlopes h W i j k ℓ := by
  intro ℓ
  fin_cases ℓ <;> dsimp
  · rw [forwardSlopes_zero, forwardSlopes_zero, diffPosX_def, diffPosX_def, hcenter]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hUW (i + 1) j k) (W i j k)) hh.le
  · rw [forwardSlopes_one, forwardSlopes_one, diffPosK_def, diffPosK_def, hcenter]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hUW i (j + 1) k) (W i j k)) hh.le
  · rw [forwardSlopes_two, forwardSlopes_two, diffPosE_def, diffPosE_def, hcenter]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hUW i j (k + 1)) (W i j k)) hh.le

private lemma backwardSlopes_le_of_center_eq {h : ℝ} (hh : 0 < h) {U W : GridFunZ}
    {i j k : ℤ} (hcenter : U i j k = W i j k) (hUW : GridLEZ U W) :
    ∀ ℓ : Fin 3, backwardSlopes h W i j k ℓ ≤ backwardSlopes h U i j k ℓ := by
  intro ℓ
  fin_cases ℓ <;> dsimp
  · rw [backwardSlopes_zero, backwardSlopes_zero, diffNegX_def, diffNegX_def, hcenter]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hUW (i - 1) j k) (W i j k)) hh.le
  · rw [backwardSlopes_one, backwardSlopes_one, diffNegK_def, diffNegK_def, hcenter]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hUW i (j - 1) k) (W i j k)) hh.le
  · rw [backwardSlopes_two, backwardSlopes_two, diffNegE_def, diffNegE_def, hcenter]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hUW i j (k - 1)) (W i j k)) hh.le

private lemma forwardSlopes_center_shift (h : ℝ) (V : GridFunZ) (i j k : ℤ) (δ : ℝ) :
    let U : GridFunZ := fun a b c ↦ if a = i ∧ b = j ∧ c = k then V i j k + δ else V a b c
    forwardSlopes h U i j k = forwardSlopes h V i j k - mkState3 (δ / h) (δ / h) (δ / h) := by
  intro U
  ext ℓ
  fin_cases ℓ <;> dsimp <;> simp [U, diffPosX_def, diffPosK_def, diffPosE_def] <;> ring

private lemma backwardSlopes_center_shift (h : ℝ) (V : GridFunZ) (i j k : ℤ) (δ : ℝ) :
    let U : GridFunZ := fun a b c ↦ if a = i ∧ b = j ∧ c = k then V i j k + δ else V a b c
    backwardSlopes h U i j k = backwardSlopes h V i j k + mkState3 (δ / h) (δ / h) (δ / h) := by
  intro U
  ext ℓ
  fin_cases ℓ <;> dsimp <;> simp [U, diffNegX_def, diffNegK_def, diffNegE_def] <;> ring

/-! ### 2. General Local Lax–Friedrichs Numerical Hamiltonian -/

/-- General 3D Local Lax–Friedrichs (LLF) numerical Hamiltonian with dissipation vector `C`. -/
noncomputable def llfHamiltonian (H : State3 → State3 → ℝ) (C z ψMinus ψPlus : State3) : ℝ :=
  H z ((1 / 2 : ℝ) • (ψPlus + ψMinus)) -
    (1 / 2 : ℝ) * ∑ ℓ : Fin 3, C ℓ * (ψPlus ℓ - ψMinus ℓ)

/-- Definitional formula for `llfHamiltonian`. -/
theorem llfHamiltonian_def (H : State3 → State3 → ℝ) (C z ψMinus ψPlus : State3) :
    llfHamiltonian H C z ψMinus ψPlus =
      H z ((1 / 2 : ℝ) • (ψPlus + ψMinus)) -
        (1 / 2 : ℝ) * ∑ ℓ : Fin 3, C ℓ * (ψPlus ℓ - ψMinus ℓ) := rfl

/-- Consistency of the LLF numerical Hamiltonian: evaluating at equal slopes recovers `H z p`. -/
theorem llfHamiltonian_consistent (H : State3 → State3 → ℝ) (C z p : State3) :
    llfHamiltonian H C z p p = H z p := by
  have havg : (1 / 2 : ℝ) • (p + p) = p := by
    ext ℓ
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [llfHamiltonian_def, havg]
  simp

private lemma abs_sub_le_sum_of_coord_lip {H : State3 → State3 → ℝ} {C z : State3}
    (hLip : ∀ (ℓ : Fin 3) (p q : State3),
      (∀ j ≠ ℓ, p j = q j) → |H z p - H z q| ≤ C ℓ * |p ℓ - q ℓ|)
    (p q : State3) :
    |H z p - H z q| ≤ ∑ ℓ : Fin 3, C ℓ * |p ℓ - q ℓ| := by
  let r₁ : State3 := mkState3 (q 0) (p 1) (p 2)
  let r₂ : State3 := mkState3 (q 0) (q 1) (p 2)
  have h0 : |H z p - H z r₁| ≤ C 0 * |p 0 - q 0| := by
    have ha : ∀ j ≠ (0 : Fin 3), p j = r₁ j := fun j hj ↦ by
      fin_cases j <;> [exact False.elim (hj rfl); simp [r₁]; simp [r₁]]
    simpa only [r₁, mkState3_zero] using hLip 0 p r₁ ha
  have h1 : |H z r₁ - H z r₂| ≤ C 1 * |p 1 - q 1| := by
    have ha : ∀ j ≠ (1 : Fin 3), r₁ j = r₂ j := fun j hj ↦ by
      fin_cases j <;> [simp [r₁, r₂]; exact False.elim (hj rfl); simp [r₁, r₂]]
    simpa only [r₁, r₂, mkState3_one] using hLip 1 r₁ r₂ ha
  have h2 : |H z r₂ - H z q| ≤ C 2 * |p 2 - q 2| := by
    have ha : ∀ j ≠ (2 : Fin 3), r₂ j = q j := fun j hj ↦ by
      fin_cases j <;> [simp [r₂]; simp [r₂]; exact False.elim (hj rfl)]
    simpa only [r₂, mkState3_two] using hLip 2 r₂ q ha
  have htri : |H z p - H z q| ≤ |H z p - H z r₁| + |H z r₁ - H z r₂| + |H z r₂ - H z q| :=
    calc |H z p - H z q|
        = |(H z p - H z r₁) + (H z r₁ - H z r₂) + (H z r₂ - H z q)| := by ring_nf
      _ ≤ |(H z p - H z r₁) + (H z r₁ - H z r₂)| + |H z r₂ - H z q| := abs_add_le _ _
      _ ≤ |H z p - H z r₁| + |H z r₁ - H z r₂| + |H z r₂ - H z q| :=
          add_le_add (abs_add_le _ _) le_rfl
  rw [Fin.sum_univ_three]
  exact htri.trans (add_le_add (add_le_add h0 h1) h2)

/-- Monotonicity of `llfHamiltonian` in the backward slope `ψMinus` under coordinatewise
Lipschitz speed bounds `C`. -/
theorem llfHamiltonian_mono_psiMinus {H : State3 → State3 → ℝ} {C z : State3}
    (hLip : ∀ (ℓ : Fin 3) (p q : State3),
      (∀ j ≠ ℓ, p j = q j) → |H z p - H z q| ≤ C ℓ * |p ℓ - q ℓ|)
    {ψMinus ψMinus' : State3} (hψ : ∀ ℓ : Fin 3, ψMinus ℓ ≤ ψMinus' ℓ) (ψPlus : State3) :
    llfHamiltonian H C z ψMinus ψPlus ≤ llfHamiltonian H C z ψMinus' ψPlus := by
  let m : State3 := (1 / 2 : ℝ) • (ψPlus + ψMinus)
  let m' : State3 := (1 / 2 : ℝ) • (ψPlus + ψMinus')
  have hm : H z m - H z m' ≤ (1 / 2 : ℝ) * ∑ ℓ : Fin 3, C ℓ * (ψMinus' ℓ - ψMinus ℓ) := by
    have hcoord : ∀ ℓ : Fin 3, |m ℓ - m' ℓ| = (1 / 2 : ℝ) * (ψMinus' ℓ - ψMinus ℓ) := fun ℓ ↦ by
      have hdiff : m ℓ - m' ℓ = -((1 / 2 : ℝ) * (ψMinus' ℓ - ψMinus ℓ)) := by
        simp only [m, m', PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hψ ℓ)))]
    calc H z m - H z m'
        ≤ |H z m - H z m'| := le_abs_self _
      _ ≤ ∑ ℓ : Fin 3, C ℓ * |m ℓ - m' ℓ| := abs_sub_le_sum_of_coord_lip hLip m m'
      _ = ∑ ℓ : Fin 3, (1 / 2 : ℝ) * (C ℓ * (ψMinus' ℓ - ψMinus ℓ)) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [hcoord ℓ]; ring
      _ = (1 / 2 : ℝ) * ∑ ℓ : Fin 3, C ℓ * (ψMinus' ℓ - ψMinus ℓ) := by rw [← Finset.mul_sum]
  rw [llfHamiltonian_def, llfHamiltonian_def]
  have hsum :
      ∑ ℓ : Fin 3, C ℓ * (ψPlus ℓ - ψMinus ℓ) - ∑ ℓ : Fin 3, C ℓ * (ψPlus ℓ - ψMinus' ℓ) =
        ∑ ℓ : Fin 3, C ℓ * (ψMinus' ℓ - ψMinus ℓ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  linarith [hm, hsum]

/-- Antitonicity of `llfHamiltonian` in the forward slope `ψPlus` under coordinatewise
Lipschitz speed bounds `C`. -/
theorem llfHamiltonian_anti_psiPlus {H : State3 → State3 → ℝ} {C z : State3}
    (hLip : ∀ (ℓ : Fin 3) (p q : State3),
      (∀ j ≠ ℓ, p j = q j) → |H z p - H z q| ≤ C ℓ * |p ℓ - q ℓ|)
    (ψMinus : State3) {ψPlus ψPlus' : State3} (hψ : ∀ ℓ : Fin 3, ψPlus ℓ ≤ ψPlus' ℓ) :
    llfHamiltonian H C z ψMinus ψPlus' ≤ llfHamiltonian H C z ψMinus ψPlus := by
  let n : State3 := (1 / 2 : ℝ) • (ψPlus + ψMinus)
  let n' : State3 := (1 / 2 : ℝ) • (ψPlus' + ψMinus)
  have hn : H z n' - H z n ≤ (1 / 2 : ℝ) * ∑ ℓ : Fin 3, C ℓ * (ψPlus' ℓ - ψPlus ℓ) := by
    have hcoord : ∀ ℓ : Fin 3, |n' ℓ - n ℓ| = (1 / 2 : ℝ) * (ψPlus' ℓ - ψPlus ℓ) := fun ℓ ↦ by
      have hdiff : n' ℓ - n ℓ = (1 / 2 : ℝ) * (ψPlus' ℓ - ψPlus ℓ) := by
        simp only [n, n', PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hψ ℓ)))]
    calc H z n' - H z n
        ≤ |H z n' - H z n| := le_abs_self _
      _ ≤ ∑ ℓ : Fin 3, C ℓ * |n' ℓ - n ℓ| := abs_sub_le_sum_of_coord_lip hLip n' n
      _ = ∑ ℓ : Fin 3, (1 / 2 : ℝ) * (C ℓ * (ψPlus' ℓ - ψPlus ℓ)) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [hcoord ℓ]; ring
      _ = (1 / 2 : ℝ) * ∑ ℓ : Fin 3, C ℓ * (ψPlus' ℓ - ψPlus ℓ) := by rw [← Finset.mul_sum]
  rw [llfHamiltonian_def, llfHamiltonian_def]
  have hsum :
      ∑ ℓ : Fin 3, C ℓ * (ψPlus' ℓ - ψMinus ℓ) - ∑ ℓ : Fin 3, C ℓ * (ψPlus ℓ - ψMinus ℓ) =
        ∑ ℓ : Fin 3, C ℓ * (ψPlus' ℓ - ψPlus ℓ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  linarith [hn, hsum]

private lemma llfHamiltonian_center_pert (H : State3 → State3 → ℝ) (C z ψMinus ψPlus : State3)
    (r : ℝ) :
    llfHamiltonian H C z (ψMinus + mkState3 r r r) (ψPlus - mkState3 r r r) =
      llfHamiltonian H C z ψMinus ψPlus + (C 0 + C 1 + C 2) * r := by
  have havg : (ψPlus - mkState3 r r r) + (ψMinus + mkState3 r r r) = ψPlus + ψMinus := by
    ext ℓ; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
  rw [llfHamiltonian_def, llfHamiltonian_def, havg, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.add_apply, mkState3_zero, mkState3_one, mkState3_two]
  ring

/-! ### 3. WtE Characteristic Speeds, CFL Condition, and LLF Obstacle Scheme -/

/-- Characteristic wave-speed bound along the waste stock coordinate `x` at state `z`. -/
noncomputable def wteSpeedBoundX (p : WteParams) (z : State3) : ℝ :=
  p.etaMax + p.beta * |z 0| + p.qMax * |z 1| * |z 0|

/-- Definitional formula for `wteSpeedBoundX`. -/
theorem wteSpeedBoundX_def (p : WteParams) (z : State3) :
    wteSpeedBoundX p z = p.etaMax + p.beta * |z 0| + p.qMax * |z 1| * |z 0| := rfl

/-- Characteristic wave-speed bound along the processing capital coordinate `K` at state `z`. -/
noncomputable def wteSpeedBoundK (p : WteParams) (z : State3) : ℝ :=
  p.IMax + p.gamma * |z 1|

/-- Definitional formula for `wteSpeedBoundK`. -/
theorem wteSpeedBoundK_def (p : WteParams) (z : State3) :
    wteSpeedBoundK p z = p.IMax + p.gamma * |z 1| := rfl

/-- Characteristic wave-speed bound along the cumulative energy coordinate `E` at state `z`. -/
noncomputable def wteSpeedBoundE (p : WteParams) (z : State3) : ℝ :=
  p.alpha * |z 2| + p.alphaK * |z 1| + p.mu * p.qMax * |z 1| * |z 0|

/-- Definitional formula for `wteSpeedBoundE`. -/
theorem wteSpeedBoundE_def (p : WteParams) (z : State3) :
    wteSpeedBoundE p z = p.alpha * |z 2| + p.alphaK * |z 1| + p.mu * p.qMax * |z 1| * |z 0| := rfl

/-- Vector of pointwise characteristic speed bounds `(C_x(z), C_K(z), C_E(z))` in `State3`. -/
noncomputable def wteSpeedVec (p : WteParams) (z : State3) : State3 :=
  mkState3 (wteSpeedBoundX p z) (wteSpeedBoundK p z) (wteSpeedBoundE p z)

/-- Definitional formula for `wteSpeedVec`. -/
theorem wteSpeedVec_def (p : WteParams) (z : State3) :
    wteSpeedVec p z = mkState3 (wteSpeedBoundX p z) (wteSpeedBoundK p z) (wteSpeedBoundE p z) :=
  rfl

@[simp, grind =]
theorem wteSpeedVec_zero (p : WteParams) (z : State3) :
    wteSpeedVec p z 0 = wteSpeedBoundX p z := by
  rw [wteSpeedVec_def, mkState3_zero]

@[simp, grind =]
theorem wteSpeedVec_one (p : WteParams) (z : State3) :
    wteSpeedVec p z 1 = wteSpeedBoundK p z := by
  rw [wteSpeedVec_def, mkState3_one]

@[simp, grind =]
theorem wteSpeedVec_two (p : WteParams) (z : State3) :
    wteSpeedVec p z 2 = wteSpeedBoundE p z := by
  rw [wteSpeedVec_def, mkState3_two]

/-- On `nonnegOrthant3`, `wteSpeedBoundX p z` simplifies by dropping absolute values. -/
theorem wteSpeedBoundX_of_mem_nonnegOrthant3 (p : WteParams) {z : State3}
    (hz : z ∈ nonnegOrthant3) :
    wteSpeedBoundX p z = p.etaMax + p.beta * z 0 + p.qMax * z 1 * z 0 := by
  rw [mem_nonnegOrthant3_iff] at hz
  rw [wteSpeedBoundX_def, abs_of_nonneg hz.1, abs_of_nonneg hz.2.1]

/-- On `nonnegOrthant3`, `wteSpeedBoundK p z` simplifies by dropping absolute values. -/
theorem wteSpeedBoundK_of_mem_nonnegOrthant3 (p : WteParams) {z : State3}
    (hz : z ∈ nonnegOrthant3) :
    wteSpeedBoundK p z = p.IMax + p.gamma * z 1 := by
  rw [mem_nonnegOrthant3_iff] at hz
  rw [wteSpeedBoundK_def, abs_of_nonneg hz.2.1]

/-- On `nonnegOrthant3`, `wteSpeedBoundE p z` simplifies by dropping absolute values. -/
theorem wteSpeedBoundE_of_mem_nonnegOrthant3 (p : WteParams) {z : State3}
    (hz : z ∈ nonnegOrthant3) :
    wteSpeedBoundE p z = p.alpha * z 2 + p.alphaK * z 1 + p.mu * p.qMax * z 1 * z 0 := by
  rw [mem_nonnegOrthant3_iff] at hz
  rw [wteSpeedBoundE_def, abs_of_nonneg hz.1, abs_of_nonneg hz.2.1, abs_of_nonneg hz.2.2]

/-- Global maximum wave-speed bound along `x` over `feasibleDomain p`. -/
noncomputable def wteMaxSpeedX (p : WteParams) : ℝ :=
  p.etaMax + p.beta * p.xMax + p.qMax * p.KMax * p.xMax

/-- Definitional formula for `wteMaxSpeedX`. -/
theorem wteMaxSpeedX_def (p : WteParams) :
    wteMaxSpeedX p = p.etaMax + p.beta * p.xMax + p.qMax * p.KMax * p.xMax := rfl

/-- Global maximum wave-speed bound along `K` over `feasibleDomain p`. -/
noncomputable def wteMaxSpeedK (p : WteParams) : ℝ :=
  p.IMax + p.gamma * p.KMax

/-- Definitional formula for `wteMaxSpeedK`. -/
theorem wteMaxSpeedK_def (p : WteParams) :
    wteMaxSpeedK p = p.IMax + p.gamma * p.KMax := rfl

/-- Global maximum wave-speed bound along `E` over `feasibleDomain p`. -/
noncomputable def wteMaxSpeedE (p : WteParams) : ℝ :=
  p.alpha * p.EMax + p.alphaK * p.KMax + p.mu * p.qMax * p.KMax * p.xMax

/-- Definitional formula for `wteMaxSpeedE`. -/
theorem wteMaxSpeedE_def (p : WteParams) :
    wteMaxSpeedE p = p.alpha * p.EMax + p.alphaK * p.KMax + p.mu * p.qMax * p.KMax * p.xMax :=
  rfl

/-- Vector of global maximum wave-speed bounds `(C_x, C_K, C_E)` over `feasibleDomain p`. -/
noncomputable def wteMaxSpeedVec (p : WteParams) : State3 :=
  mkState3 (wteMaxSpeedX p) (wteMaxSpeedK p) (wteMaxSpeedE p)

/-- Definitional formula for `wteMaxSpeedVec`. -/
theorem wteMaxSpeedVec_def (p : WteParams) :
    wteMaxSpeedVec p = mkState3 (wteMaxSpeedX p) (wteMaxSpeedK p) (wteMaxSpeedE p) := rfl

@[simp, grind =]
theorem wteMaxSpeedVec_zero (p : WteParams) : wteMaxSpeedVec p 0 = wteMaxSpeedX p := by
  rw [wteMaxSpeedVec_def, mkState3_zero]

@[simp, grind =]
theorem wteMaxSpeedVec_one (p : WteParams) : wteMaxSpeedVec p 1 = wteMaxSpeedK p := by
  rw [wteMaxSpeedVec_def, mkState3_one]

@[simp, grind =]
theorem wteMaxSpeedVec_two (p : WteParams) : wteMaxSpeedVec p 2 = wteMaxSpeedE p := by
  rw [wteMaxSpeedVec_def, mkState3_two]

/-- Strict positivity of `wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p`. -/
theorem wteMaxSpeed_sum_pos (p : WteParams) :
    0 < wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p := by
  have := p.etaMax_pos; have := p.beta_nonneg; have := p.qMax_nonneg
  have := p.xMax_pos; have := p.KMax_pos; have := p.IMax_nonneg
  have := p.gamma_pos; have := p.alpha_pos; have := p.EMax_pos
  have := p.alphaK_nonneg; have := p.mu_pos
  rw [wteMaxSpeedX_def, wteMaxSpeedK_def, wteMaxSpeedE_def]
  positivity

/-- On `feasibleDomain p`, `wteSpeedVec p z` is bounded coordinatewise by `wteMaxSpeedVec p`. -/
theorem wteSpeedVec_le_wteMaxSpeedVec (p : WteParams) {z : State3} (hz : z ∈ feasibleDomain p) :
    ∀ ℓ : Fin 3, wteSpeedVec p z ℓ ≤ wteMaxSpeedVec p ℓ := by
  have hz_nn := feasibleDomain_subset_nonnegOrthant3 p hz
  rw [mem_feasibleDomain_iff] at hz
  have hβ := p.beta_nonneg; have hq := p.qMax_nonneg; have hγ := p.gamma_pos.le
  have hα := p.alpha_pos.le; have hαK := p.alphaK_nonneg; have hμ := p.mu_pos.le
  have hz0 := hz.1.1; have hz1 := hz.2.1.1; have hz2 := hz.2.2.1
  intro ℓ
  fin_cases ℓ <;> dsimp
  · rw [wteSpeedVec_zero, wteMaxSpeedVec_zero, wteSpeedBoundX_of_mem_nonnegOrthant3 p hz_nn,
      wteMaxSpeedX_def]
    have h1 : p.beta * z 0 ≤ p.beta * p.xMax := mul_le_mul_of_nonneg_left hz.1.2 hβ
    have h2 : p.qMax * z 1 * z 0 ≤ p.qMax * p.KMax * p.xMax :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz.2.1.2 hq) hz.1.2 hz0 (mul_nonneg hq p.KMax_pos.le)
    linarith
  · rw [wteSpeedVec_one, wteMaxSpeedVec_one, wteSpeedBoundK_of_mem_nonnegOrthant3 p hz_nn,
      wteMaxSpeedK_def]
    linarith [mul_le_mul_of_nonneg_left hz.2.1.2 hγ]
  · rw [wteSpeedVec_two, wteMaxSpeedVec_two, wteSpeedBoundE_of_mem_nonnegOrthant3 p hz_nn,
      wteMaxSpeedE_def]
    have h1 : p.alpha * z 2 ≤ p.alpha * p.EMax := mul_le_mul_of_nonneg_left hz.2.2.2 hα
    have h2 : p.alphaK * z 1 ≤ p.alphaK * p.KMax := mul_le_mul_of_nonneg_left hz.2.1.2 hαK
    have h3 : p.mu * p.qMax * z 1 * z 0 ≤ p.mu * p.qMax * p.KMax * p.xMax := by
      rw [mul_assoc (p.mu * p.qMax), mul_assoc (p.mu * p.qMax)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hz.2.1.2 hz.1.2 hz0 p.KMax_pos.le) (mul_nonneg hμ hq)
    linarith

private lemma abs_max_eta_sub_le (p : WteParams) (a b : ℝ) :
    |max (p.etaMin * a) (p.etaMax * a) - max (p.etaMin * b) (p.etaMax * b)| ≤
      p.etaMax * |a - b| := by
  have hmin := p.etaMin_nonneg
  have hle := p.etaMin_le_etaMax
  have hstep : ∀ x y : ℝ,
      max (p.etaMin * x) (p.etaMax * x) - max (p.etaMin * y) (p.etaMax * y) ≤
        p.etaMax * |x - y| := fun x y ↦ by
    have h1 : p.etaMin * (x - y) ≤ p.etaMax * |x - y| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hmin).trans
        (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
    have h2 : p.etaMax * (x - y) ≤ p.etaMax * |x - y| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (hmin.trans hle)
    exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (p.etaMin * y) (p.etaMax * y)])
      (by linarith [le_max_right (p.etaMin * y) (p.etaMax * y)]))
  exact abs_sub_le_iff.mpr ⟨hstep a b, by rw [abs_sub_comm]; exact hstep b a⟩

private lemma abs_min_zero_sub_le (a b : ℝ) : |min 0 a - min 0 b| ≤ |a - b| := by
  have hstep : ∀ x y : ℝ, min 0 x - min 0 y ≤ |x - y| := fun x y ↦ by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · simp only [min_eq_left hx, min_eq_left hy, sub_self, abs_nonneg]
    · simp only [min_eq_left hx, min_eq_right hy, zero_sub]
      linarith [le_abs_self (x - y)]
    · simp only [min_eq_right hx, min_eq_left hy, sub_zero]
      linarith [neg_le_abs (x - y)]
    · simp only [min_eq_right hx, min_eq_right hy]
      exact le_abs_self (x - y)
  exact abs_sub_le_iff.mpr ⟨hstep a b, by rw [abs_sub_comm]; exact hstep b a⟩

/-- Coordinatewise Lipschitz bound of `wteHamiltonian p z` with wave speeds `wteSpeedVec p z`. -/
theorem abs_wteHamiltonian_sub_le_coord (p : WteParams) (z : State3) (ℓ : Fin 3)
    {q₁ q₂ : State3} (hq : ∀ j ≠ ℓ, q₁ j = q₂ j) :
    |wteHamiltonian p z q₁ - wteHamiltonian p z q₂| ≤ wteSpeedVec p z ℓ * |q₁ ℓ - q₂ ℓ| := by
  have hβ := p.beta_nonneg; have hqM := p.qMax_nonneg; have hγ := p.gamma_pos.le
  have hIM := p.IMax_nonneg; have hα := p.alpha_pos.le
  have hαK := p.alphaK_nonneg; have hμ := p.mu_pos.le
  fin_cases ℓ <;> dsimp
  · have h1 : q₁ 1 = q₂ 1 := hq 1 (by decide)
    have h2 : q₁ 2 = q₂ 2 := hq 2 (by decide)
    have hdiff : wteHamiltonian p z q₁ - wteHamiltonian p z q₂ =
        -(p.beta * z 0 * (q₁ 0 - q₂ 0)) +
          (max (p.etaMin * q₁ 0) (p.etaMax * q₁ 0) - max (p.etaMin * q₂ 0) (p.etaMax * q₂ 0)) +
          (min 0 ((p.mu * q₂ 2 - q₁ 0) * p.qMax * z 1 * z 0) -
            min 0 ((p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0)) := by
      rw [wteHamiltonian_eq_explicit, wteHamiltonian_eq_explicit, h1, h2]; ring
    have ha : |-(p.beta * z 0 * (q₁ 0 - q₂ 0))| = p.beta * |z 0| * |q₁ 0 - q₂ 0| := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hβ]
    have hc : |min 0 ((p.mu * q₂ 2 - q₁ 0) * p.qMax * z 1 * z 0) -
        min 0 ((p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0)| ≤
        p.qMax * |z 1| * |z 0| * |q₁ 0 - q₂ 0| := by
      refine (abs_min_zero_sub_le _ _).trans_eq ?_
      rw [show (p.mu * q₂ 2 - q₁ 0) * p.qMax * z 1 * z 0 -
          (p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0 =
          -(p.qMax * z 1 * z 0 * (q₁ 0 - q₂ 0)) by ring,
        abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hqM]
    rw [hdiff]
    calc _ ≤ |-(p.beta * z 0 * (q₁ 0 - q₂ 0))| +
          |max (p.etaMin * q₁ 0) (p.etaMax * q₁ 0) - max (p.etaMin * q₂ 0) (p.etaMax * q₂ 0)| +
          |min 0 ((p.mu * q₂ 2 - q₁ 0) * p.qMax * z 1 * z 0) -
            min 0 ((p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ p.beta * |z 0| * |q₁ 0 - q₂ 0| + p.etaMax * |q₁ 0 - q₂ 0| +
            p.qMax * |z 1| * |z 0| * |q₁ 0 - q₂ 0| :=
          add_le_add (add_le_add ha.le (abs_max_eta_sub_le p (q₁ 0) (q₂ 0))) hc
      _ = wteSpeedVec p z 0 * |q₁ 0 - q₂ 0| := by
          rw [wteSpeedVec_zero, wteSpeedBoundX_def]; ring
  · have h0 : q₁ 0 = q₂ 0 := hq 0 (by decide)
    have h2 : q₁ 2 = q₂ 2 := hq 2 (by decide)
    have hdiff : wteHamiltonian p z q₁ - wteHamiltonian p z q₂ =
        -(p.gamma * z 1 * (q₁ 1 - q₂ 1)) +
          (min 0 (p.IMax * q₁ 1) - min 0 (p.IMax * q₂ 1)) := by
      rw [wteHamiltonian_eq_explicit, wteHamiltonian_eq_explicit, h0, h2]; ring
    have ha : |-(p.gamma * z 1 * (q₁ 1 - q₂ 1))| = p.gamma * |z 1| * |q₁ 1 - q₂ 1| := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hγ]
    have hb : |min 0 (p.IMax * q₁ 1) - min 0 (p.IMax * q₂ 1)| ≤ p.IMax * |q₁ 1 - q₂ 1| := by
      refine (abs_min_zero_sub_le _ _).trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hIM]
    rw [hdiff]
    calc _ ≤ |-(p.gamma * z 1 * (q₁ 1 - q₂ 1))| +
          |min 0 (p.IMax * q₁ 1) - min 0 (p.IMax * q₂ 1)| := abs_add_le _ _
      _ ≤ p.gamma * |z 1| * |q₁ 1 - q₂ 1| + p.IMax * |q₁ 1 - q₂ 1| := add_le_add ha.le hb
      _ = wteSpeedVec p z 1 * |q₁ 1 - q₂ 1| := by
          rw [wteSpeedVec_one, wteSpeedBoundK_def]; ring
  · have h0 : q₁ 0 = q₂ 0 := hq 0 (by decide)
    have h1 : q₁ 1 = q₂ 1 := hq 1 (by decide)
    have hdiff : wteHamiltonian p z q₁ - wteHamiltonian p z q₂ =
        -(p.alpha * z 2 + p.alphaK * z 1) * (q₁ 2 - q₂ 2) +
          (min 0 ((p.mu * q₁ 2 - q₂ 0) * p.qMax * z 1 * z 0) -
            min 0 ((p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0)) := by
      rw [wteHamiltonian_eq_explicit, wteHamiltonian_eq_explicit, h0, h1]; ring
    have ha : |-(p.alpha * z 2 + p.alphaK * z 1) * (q₁ 2 - q₂ 2)| ≤
        (p.alpha * |z 2| + p.alphaK * |z 1|) * |q₁ 2 - q₂ 2| := by
      rw [abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hαK])
    have hb : |min 0 ((p.mu * q₁ 2 - q₂ 0) * p.qMax * z 1 * z 0) -
        min 0 ((p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0)| ≤
        p.mu * p.qMax * |z 1| * |z 0| * |q₁ 2 - q₂ 2| := by
      refine (abs_min_zero_sub_le _ _).trans_eq ?_
      rw [show (p.mu * q₁ 2 - q₂ 0) * p.qMax * z 1 * z 0 -
          (p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0 =
          p.mu * p.qMax * z 1 * z 0 * (q₁ 2 - q₂ 2) by ring,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ, abs_of_nonneg hqM]
    rw [hdiff]
    calc _ ≤ |-(p.alpha * z 2 + p.alphaK * z 1) * (q₁ 2 - q₂ 2)| +
          |min 0 ((p.mu * q₁ 2 - q₂ 0) * p.qMax * z 1 * z 0) -
            min 0 ((p.mu * q₂ 2 - q₂ 0) * p.qMax * z 1 * z 0)| := abs_add_le _ _
      _ ≤ (p.alpha * |z 2| + p.alphaK * |z 1|) * |q₁ 2 - q₂ 2| +
            p.mu * p.qMax * |z 1| * |z 0| * |q₁ 2 - q₂ 2| := add_le_add ha hb
      _ = wteSpeedVec p z 2 * |q₁ 2 - q₂ 2| := by
          rw [wteSpeedVec_two, wteSpeedBoundE_def]; ring

/-- On `feasibleDomain p`, `-wteHamiltonian p z` is coordinatewise Lipschitz with constant vector
`wteMaxSpeedVec p`. -/
theorem abs_neg_wteHamiltonian_sub_le_max_coord (p : WteParams) {z : State3}
    (hz : z ∈ feasibleDomain p) (ℓ : Fin 3) {q₁ q₂ : State3} (hq : ∀ j ≠ ℓ, q₁ j = q₂ j) :
    |(-wteHamiltonian p z q₁) - (-wteHamiltonian p z q₂)| ≤
      wteMaxSpeedVec p ℓ * |q₁ ℓ - q₂ ℓ| := by
  have hneg : |(-wteHamiltonian p z q₁) - (-wteHamiltonian p z q₂)| =
      |wteHamiltonian p z q₁ - wteHamiltonian p z q₂| := by
    rw [neg_sub_neg, abs_sub_comm]
  rw [hneg]
  exact (abs_wteHamiltonian_sub_le_coord p z ℓ hq).trans
    (mul_le_mul_of_nonneg_right (wteSpeedVec_le_wteMaxSpeedVec p hz ℓ) (abs_nonneg _))

/-- Courant–Friedrichs–Lewy (CFL) stability criterion `0 < h`, `0 ≤ dt`, and
`dt * (wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p) ≤ h`. -/
def SatisfiesCFL (p : WteParams) (h dt : ℝ) : Prop :=
  0 < h ∧ 0 ≤ dt ∧ dt * (wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p) ≤ h

/-- Definitional formula for `SatisfiesCFL`. -/
theorem satisfiesCFL_def (p : WteParams) (h dt : ℝ) :
    SatisfiesCFL p h dt =
      (0 < h ∧ 0 ≤ dt ∧ dt * (wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p) ≤ h) := rfl

@[simp, grind =]
theorem satisfiesCFL_iff (p : WteParams) (h dt : ℝ) :
    SatisfiesCFL p h dt ↔
      0 < h ∧ 0 ≤ dt ∧ dt * (wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p) ≤ h := Iff.rfl

/-- Equivalent division form of `SatisfiesCFL`: `dt ≤ h / (C_x + C_K + C_E)`. -/
theorem satisfiesCFL_iff_le_div (p : WteParams) (h dt : ℝ) :
    SatisfiesCFL p h dt ↔
      0 < h ∧ 0 ≤ dt ∧ dt ≤ h / (wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p) := by
  rw [satisfiesCFL_iff, le_div_iff₀ (wteMaxSpeed_sum_pos p)]

private lemma eulerMaxObstacle_mono (hnum : State3 → State3 → ℝ) (g : ℝ) {h dt Csum : ℝ}
    (hh : 0 < h) (hdt : 0 ≤ dt) (hcfl : dt * Csum ≤ h) {V W : GridFunZ} (hVW : GridLEZ V W)
    (i j k : ℤ)
    (hpert : ∀ (ζMinus ζPlus : State3) {r : ℝ}, 0 ≤ r →
      hnum (ζMinus + mkState3 r r r) (ζPlus - mkState3 r r r) - hnum ζMinus ζPlus ≤ Csum * r)
    (hmono : ∀ {ζMinus ζMinus' ζPlus : State3},
      (∀ ℓ : Fin 3, ζMinus ℓ ≤ ζMinus' ℓ) → hnum ζMinus ζPlus ≤ hnum ζMinus' ζPlus)
    (hanti : ∀ {ζMinus ζPlus ζPlus' : State3},
      (∀ ℓ : Fin 3, ζPlus ℓ ≤ ζPlus' ℓ) → hnum ζMinus ζPlus' ≤ hnum ζMinus ζPlus) :
    max (V i j k - dt * hnum (backwardSlopes h V i j k) (forwardSlopes h V i j k)) g ≤
      max (W i j k - dt * hnum (backwardSlopes h W i j k) (forwardSlopes h W i j k)) g := by
  let U : GridFunZ := fun a b c ↦ if a = i ∧ b = j ∧ c = k then W i j k else V a b c
  have hδ : 0 ≤ W i j k - V i j k := sub_nonneg.mpr (hVW i j k)
  have hUcenter : U i j k = W i j k := by simp [U]
  have hUW : GridLEZ U W := fun a b c ↦ by
    by_cases hijk : a = i ∧ b = j ∧ c = k
    · rcases hijk with ⟨rfl, rfl, rfl⟩; simp [U]
    · simp only [U, hijk, ↓reduceIte]; exact hVW a b c
  have hU_eq : U = fun a b c ↦
      if a = i ∧ b = j ∧ c = k then V i j k + (W i j k - V i j k) else V a b c := by
    ext a b c; dsimp only [U]; split_ifs <;> ring
  have hfwd : forwardSlopes h U i j k = forwardSlopes h V i j k -
      mkState3 ((W i j k - V i j k) / h) ((W i j k - V i j k) / h) ((W i j k - V i j k) / h) := by
    rw [hU_eq]; exact forwardSlopes_center_shift h V i j k (W i j k - V i j k)
  have hbwd : backwardSlopes h U i j k = backwardSlopes h V i j k +
      mkState3 ((W i j k - V i j k) / h) ((W i j k - V i j k) / h) ((W i j k - V i j k) / h) := by
    rw [hU_eq]; exact backwardSlopes_center_shift h V i j k (W i j k - V i j k)
  have h1_pert := hpert (backwardSlopes h V i j k) (forwardSlopes h V i j k) (div_nonneg hδ hh.le)
  rw [← hbwd, ← hfwd] at h1_pert
  have hcoeff : 0 ≤ 1 - dt * Csum / h := sub_nonneg.mpr ((div_le_one hh).mpr hcfl)
  have hlin : dt * (Csum * ((W i j k - V i j k) / h)) ≤ W i j k - V i j k := by
    have : (W i j k - V i j k) - dt * (Csum * ((W i j k - V i j k) / h)) =
        (1 - dt * Csum / h) * (W i j k - V i j k) := by ring
    linarith [mul_nonneg hcoeff hδ]
  have hstep1 :
      V i j k - dt * hnum (backwardSlopes h V i j k) (forwardSlopes h V i j k) ≤
        U i j k - dt * hnum (backwardSlopes h U i j k) (forwardSlopes h U i j k) := by
    rw [hUcenter]
    linarith [mul_le_mul_of_nonneg_left h1_pert hdt]
  have hham2 :
      hnum (backwardSlopes h W i j k) (forwardSlopes h W i j k) ≤
        hnum (backwardSlopes h U i j k) (forwardSlopes h U i j k) :=
    (hanti (forwardSlopes_le_of_center_eq hh hUcenter hUW)).trans
      (hmono (backwardSlopes_le_of_center_eq hh hUcenter hUW))
  have hstep2 :
      U i j k - dt * hnum (backwardSlopes h U i j k) (forwardSlopes h U i j k) ≤
        W i j k - dt * hnum (backwardSlopes h W i j k) (forwardSlopes h W i j k) := by
    rw [hUcenter]
    linarith [mul_le_mul_of_nonneg_left hham2 hdt]
  exact max_le_max (hstep1.trans hstep2) le_rfl

private lemma abs_sub_le_of_mono_shift (step : GridFunZ → ℝ) {V W : GridFunZ} {M : ℝ}
    (hVW : ∀ a b c, |V a b c - W a b c| ≤ M)
    (hmono : ∀ ⦃U₁ U₂ : GridFunZ⦄, GridLEZ U₁ U₂ → step U₁ ≤ step U₂)
    (hshift : ∀ (U : GridFunZ), 0 ≤ M → step (fun a b c ↦ U a b c + M) ≤ step U + M) :
    |step V - step W| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (V 0 0 0 - W 0 0 0)).trans (hVW 0 0 0)
  have hle1 : GridLEZ V (fun a b c ↦ W a b c + M) := fun a b c ↦ by
    linarith [(abs_le.mp (hVW a b c)).2]
  have hle2 : GridLEZ W (fun a b c ↦ V a b c + M) := fun a b c ↦ by
    linarith [(abs_le.mp (hVW a b c)).1]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [hmono hle1, hshift W hM]
  · linarith [hmono hle2, hshift V hM]

/-- One explicit Euler LLF obstacle update step using the general `llfHamiltonian` around
`-wteHamiltonian` with global speed vector `wteMaxSpeedVec p`. -/
noncomputable def llfObstacleStep (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  max (V i j k - dt * llfHamiltonian (fun z q ↦ -wteHamiltonian p z q) (wteMaxSpeedVec p)
    (gridPointZ h i j k) (backwardSlopes h V i j k) (forwardSlopes h V i j k))
    (gD p (gridPointZ h i j k))

/-- Definitional formula for `llfObstacleStep`. -/
theorem llfObstacleStep_def (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) :
    llfObstacleStep p h dt V i j k =
      max (V i j k - dt * llfHamiltonian (fun z q ↦ -wteHamiltonian p z q) (wteMaxSpeedVec p)
        (gridPointZ h i j k) (backwardSlopes h V i j k) (forwardSlopes h V i j k))
        (gD p (gridPointZ h i j k)) := rfl

/-- Obstacle admissibility: `gD p (gridPointZ h i j k) ≤ llfObstacleStep p h dt V i j k`. -/
theorem gD_le_llfObstacleStep (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) :
    gD p (gridPointZ h i j k) ≤ llfObstacleStep p h dt V i j k :=
  le_max_right _ _

/-- CFL monotonicity of `llfObstacleStep` at any grid node in `feasibleDomain p`. -/
theorem llfObstacleStep_mono (p : WteParams) {h dt : ℝ} (hcfl : SatisfiesCFL p h dt)
    {V W : GridFunZ} (hVW : GridLEZ V W) {i j k : ℤ}
    (hz : gridPointZ h i j k ∈ feasibleDomain p) :
    llfObstacleStep p h dt V i j k ≤ llfObstacleStep p h dt W i j k := by
  obtain ⟨hh, hdt, hcfl_le⟩ := (satisfiesCFL_iff p h dt).mp hcfl
  have hLip : ∀ (ℓ : Fin 3) (q₁ q₂ : State3), (∀ m ≠ ℓ, q₁ m = q₂ m) →
      |-wteHamiltonian p (gridPointZ h i j k) q₁ - -wteHamiltonian p (gridPointZ h i j k) q₂| ≤
        wteMaxSpeedVec p ℓ * |q₁ ℓ - q₂ ℓ| :=
    fun ℓ q₁ q₂ hq ↦ abs_neg_wteHamiltonian_sub_le_max_coord p hz ℓ hq
  rw [llfObstacleStep_def, llfObstacleStep_def]
  refine eulerMaxObstacle_mono _ (gD p (gridPointZ h i j k)) hh hdt hcfl_le hVW i j k ?_
    (fun {a b c} ha ↦ llfHamiltonian_mono_psiMinus hLip ha c)
    (fun {a b c} hb ↦ llfHamiltonian_anti_psiPlus hLip a hb)
  intro ζMinus ζPlus r _
  rw [llfHamiltonian_center_pert, wteMaxSpeedVec_zero, wteMaxSpeedVec_one, wteMaxSpeedVec_two]
  linarith

/-- CFL $L^\infty$ non-expansiveness of `llfObstacleStep` at any grid node in `feasibleDomain p`. -/
theorem llfObstacleStep_sub_le (p : WteParams) {h dt : ℝ} (hcfl : SatisfiesCFL p h dt)
    {V W : GridFunZ} {M : ℝ} (hVW : ∀ a b c, |V a b c - W a b c| ≤ M) {i j k : ℤ}
    (hz : gridPointZ h i j k ∈ feasibleDomain p) :
    |llfObstacleStep p h dt V i j k - llfObstacleStep p h dt W i j k| ≤ M := by
  refine abs_sub_le_of_mono_shift (fun U ↦ llfObstacleStep p h dt U i j k) hVW
    (fun _ _ hle ↦ llfObstacleStep_mono p hcfl hle hz) fun U hM ↦ ?_
  rw [llfObstacleStep_def, llfObstacleStep_def, forwardSlopes_add_const, backwardSlopes_add_const]
  refine max_le ?_ ?_
  · linarith [le_max_left (U i j k - dt * llfHamiltonian (fun z q ↦ -wteHamiltonian p z q)
      (wteMaxSpeedVec p) (gridPointZ h i j k) (backwardSlopes h U i j k)
      (forwardSlopes h U i j k)) (gD p (gridPointZ h i j k))]
  · linarith [le_max_right (U i j k - dt * llfHamiltonian (fun z q ↦ -wteHamiltonian p z q)
      (wteMaxSpeedVec p) (gridPointZ h i j k) (backwardSlopes h U i j k)
      (forwardSlopes h U i j k)) (gD p (gridPointZ h i j k))]

/-! ### 4. Explicit Upwind WtE Approximation and Bang-Bang Structure -/

/-- Explicit upwind LLF numerical Hamiltonian $\widehat{H}^{\mathrm{LLF}}$ for the WtE
dynamics. -/
noncomputable def wteUpwindHam (p : WteParams) (z ζMinus ζPlus : State3) : ℝ :=
  max 0 (p.beta * z 0) * ζMinus 0 + min 0 (p.beta * z 0) * ζPlus 0 +
  max 0 (p.gamma * z 1) * ζMinus 1 + min 0 (p.gamma * z 1) * ζPlus 1 +
  max 0 (p.alpha * z 2 + p.alphaK * z 1) * ζMinus 2 +
  min 0 (p.alpha * z 2 + p.alphaK * z 1) * ζPlus 2 +
  p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus 2) +
  max 0 (-ζPlus 1 * p.IMax) -
  max (p.etaMin * ζPlus 0) (p.etaMax * ζPlus 0)

/-- Definitional formula for `wteUpwindHam`. -/
theorem wteUpwindHam_def (p : WteParams) (z ζMinus ζPlus : State3) :
    wteUpwindHam p z ζMinus ζPlus =
      max 0 (p.beta * z 0) * ζMinus 0 + min 0 (p.beta * z 0) * ζPlus 0 +
      max 0 (p.gamma * z 1) * ζMinus 1 + min 0 (p.gamma * z 1) * ζPlus 1 +
      max 0 (p.alpha * z 2 + p.alphaK * z 1) * ζMinus 2 +
      min 0 (p.alpha * z 2 + p.alphaK * z 1) * ζPlus 2 +
      p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus 2) +
      max 0 (-ζPlus 1 * p.IMax) -
      max (p.etaMin * ζPlus 0) (p.etaMax * ζPlus 0) := rfl

/-- Consistency of `wteUpwindHam` with `-wteHamiltonian` whenever `0 ≤ z 0 * z 1`. -/
theorem wteUpwindHam_consistent_neg (p : WteParams) {z : State3} (hz : 0 ≤ z 0 * z 1)
    (cov : State3) :
    wteUpwindHam p z cov cov = -wteHamiltonian p z cov := by
  have hz' : 0 ≤ z 1 * z 0 := by rwa [mul_comm]
  have hq : 0 ≤ p.qMax * z 1 * z 0 := by rw [mul_assoc]; exact mul_nonneg p.qMax_nonneg hz'
  have hq_eq : p.qMax * z 1 * z 0 * max 0 (cov 0 - p.mu * cov 2) =
      -min 0 ((p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0) := by
    rcases le_total 0 (cov 0 - p.mu * cov 2) with h | h
    · have hle : (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 ≤ 0 := by
        rw [show (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 =
            -(cov 0 - p.mu * cov 2) * (p.qMax * z 1 * z 0) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hq
      rw [max_eq_right h, min_eq_right hle]; ring
    · have hge : 0 ≤ (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 := by
        rw [show (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 =
            (p.mu * cov 2 - cov 0) * (p.qMax * z 1 * z 0) by ring]
        exact mul_nonneg (by linarith) hq
      rw [max_eq_left h, min_eq_left hge, mul_zero, neg_zero]
  have hI_eq : max 0 (-cov 1 * p.IMax) = -min 0 (p.IMax * cov 1) := by
    rcases le_total 0 (cov 1) with h | h
    · have hle : -cov 1 * p.IMax ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) p.IMax_nonneg
      have hge : 0 ≤ p.IMax * cov 1 := mul_nonneg p.IMax_nonneg h
      rw [max_eq_left hle, min_eq_left hge, neg_zero]
    · have hge : 0 ≤ -cov 1 * p.IMax := mul_nonneg (by linarith) p.IMax_nonneg
      have hle : p.IMax * cov 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.IMax_nonneg h
      rw [max_eq_right hge, min_eq_right hle]; ring
  have hd0 : max 0 (p.beta * z 0) * cov 0 + min 0 (p.beta * z 0) * cov 0 =
      p.beta * z 0 * cov 0 := by
    rw [← add_mul, max_add_min, zero_add]
  have hd1 : max 0 (p.gamma * z 1) * cov 1 + min 0 (p.gamma * z 1) * cov 1 =
      p.gamma * z 1 * cov 1 := by
    rw [← add_mul, max_add_min, zero_add]
  have hd2 : max 0 (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
      min 0 (p.alpha * z 2 + p.alphaK * z 1) * cov 2 =
      (p.alpha * z 2 + p.alphaK * z 1) * cov 2 := by
    rw [← add_mul, max_add_min, zero_add]
  rw [wteUpwindHam_def, wteHamiltonian_eq_explicit]
  linarith [hd0, hd1, hd2, hq_eq, hI_eq]

/-- Specialization of `wteUpwindHam_consistent_neg` to `z ∈ nonnegOrthant3`. -/
theorem wteUpwindHam_consistent_neg_of_mem_nonnegOrthant3 (p : WteParams) {z : State3}
    (hz : z ∈ nonnegOrthant3) (cov : State3) :
    wteUpwindHam p z cov cov = -wteHamiltonian p z cov :=
  wteUpwindHam_consistent_neg p (mul_nonneg hz.1 hz.2.1) cov

/-- Sharpness of the `0 ≤ z 0 * z 1` guard in `wteUpwindHam_consistent_neg`: at
`z = (-1, 1, 0)` and `cov = (1, 0, 0)` on `table2Params`, `wteUpwindHam` differs from
`-wteHamiltonian`. -/
theorem wteUpwindHam_ne_neg_wteHamiltonian_of_mul_neg :
    wteUpwindHam table2Params (mkState3 (-1) 1 0) (mkState3 1 0 0) (mkState3 1 0 0) ≠
      -wteHamiltonian table2Params (mkState3 (-1) 1 0) (mkState3 1 0 0) := by
  rw [wteUpwindHam_def, wteHamiltonian_eq_explicit]
  simp only [mkState3_zero, mkState3_one, mkState3_two]
  change (max 0 ((0.2 : ℝ) * (-1)) * 1 + min 0 (0.2 * (-1)) * 1 +
      max 0 (0.2 * 1) * 0 + min 0 (0.2 * 1) * 0 +
      max 0 (0.2 * 0 + 0.2 * 1) * 0 + min 0 (0.2 * 0 + 0.2 * 1) * 0 +
      1 * 1 * (-1) * max 0 (1 - 0.8 * 0) + max 0 (-0 * 1) - max (22.5 * 1) (27.5 * 1)) ≠
    -(-(0.2 * (-1) * 1) - 0.2 * 1 * 0 - (0.2 * 0 + 0.2 * 1) * 0 +
      max (22.5 * 1) (27.5 * 1) + min 0 (1 * 0) + min 0 ((0.8 * 0 - 1) * 1 * 1 * (-1)))
  norm_num

/-- Monotonicity of `wteUpwindHam p z` in the backward slope `ζMinus` on `nonnegOrthant3`. -/
theorem wteUpwindHam_mono_zetaMinus (p : WteParams) {z : State3} (hz : z ∈ nonnegOrthant3)
    {ζMinus ζMinus' : State3} (hζ : ∀ ℓ : Fin 3, ζMinus ℓ ≤ ζMinus' ℓ) (ζPlus : State3) :
    wteUpwindHam p z ζMinus ζPlus ≤ wteUpwindHam p z ζMinus' ζPlus := by
  have hq : 0 ≤ p.qMax * z 1 * z 0 := mul_nonneg (mul_nonneg p.qMax_nonneg hz.2.1) hz.1
  rw [wteUpwindHam_def, wteUpwindHam_def]
  have h0 : max 0 (p.beta * z 0) * ζMinus 0 ≤ max 0 (p.beta * z 0) * ζMinus' 0 :=
    mul_le_mul_of_nonneg_left (hζ 0) (le_max_left _ _)
  have h1 : max 0 (p.gamma * z 1) * ζMinus 1 ≤ max 0 (p.gamma * z 1) * ζMinus' 1 :=
    mul_le_mul_of_nonneg_left (hζ 1) (le_max_left _ _)
  have h2 : max 0 (p.alpha * z 2 + p.alphaK * z 1) * ζMinus 2 ≤
      max 0 (p.alpha * z 2 + p.alphaK * z 1) * ζMinus' 2 :=
    mul_le_mul_of_nonneg_left (hζ 2) (le_max_left _ _)
  have hqterm : p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus 2) ≤
      p.qMax * z 1 * z 0 * max 0 (ζMinus' 0 - p.mu * ζPlus 2) :=
    mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_right (hζ 0) _)) hq
  linarith [h0, h1, h2, hqterm]

/-- Antitonicity of `wteUpwindHam p z` in the forward slope `ζPlus` on `nonnegOrthant3`. -/
theorem wteUpwindHam_anti_zetaPlus (p : WteParams) {z : State3} (hz : z ∈ nonnegOrthant3)
    (ζMinus : State3) {ζPlus ζPlus' : State3} (hζ : ∀ ℓ : Fin 3, ζPlus ℓ ≤ ζPlus' ℓ) :
    wteUpwindHam p z ζMinus ζPlus' ≤ wteUpwindHam p z ζMinus ζPlus := by
  have hq : 0 ≤ p.qMax * z 1 * z 0 := mul_nonneg (mul_nonneg p.qMax_nonneg hz.2.1) hz.1
  have hμ := p.mu_pos.le; have hIM := p.IMax_nonneg
  have hηmin := p.etaMin_nonneg; have hηmax := p.etaMax_nonneg
  rw [wteUpwindHam_def, wteUpwindHam_def]
  have h0 : min 0 (p.beta * z 0) * ζPlus' 0 ≤ min 0 (p.beta * z 0) * ζPlus 0 :=
    mul_le_mul_of_nonpos_left (hζ 0) (min_le_left _ _)
  have h1 : min 0 (p.gamma * z 1) * ζPlus' 1 ≤ min 0 (p.gamma * z 1) * ζPlus 1 :=
    mul_le_mul_of_nonpos_left (hζ 1) (min_le_left _ _)
  have h2 : min 0 (p.alpha * z 2 + p.alphaK * z 1) * ζPlus' 2 ≤
      min 0 (p.alpha * z 2 + p.alphaK * z 1) * ζPlus 2 :=
    mul_le_mul_of_nonpos_left (hζ 2) (min_le_left _ _)
  have hqterm : p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus' 2) ≤
      p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus 2) :=
    mul_le_mul_of_nonneg_left
      (max_le_max_left 0 (sub_le_sub_left (mul_le_mul_of_nonneg_left (hζ 2) hμ) _)) hq
  have hIterm : max 0 (-ζPlus' 1 * p.IMax) ≤ max 0 (-ζPlus 1 * p.IMax) :=
    max_le_max_left 0 (mul_le_mul_of_nonneg_right (neg_le_neg (hζ 1)) hIM)
  have heta : max (p.etaMin * ζPlus 0) (p.etaMax * ζPlus 0) ≤
      max (p.etaMin * ζPlus' 0) (p.etaMax * ζPlus' 0) :=
    max_le_max (mul_le_mul_of_nonneg_left (hζ 0) hηmin) (mul_le_mul_of_nonneg_left (hζ 0) hηmax)
  linarith [h0, h1, h2, hqterm, hIterm, heta]

/-- Upwind bang-bang processing control `q*` from finite-difference slopes `(ζMinus, ζPlus)`. -/
noncomputable def upwindBangBangQ (p : WteParams) (ζMinus ζPlus : State3) : ℝ :=
  if 0 < p.mu * ζPlus 2 - ζMinus 0 then 0 else p.qMax

/-- Definitional formula for `upwindBangBangQ`. -/
theorem upwindBangBangQ_def (p : WteParams) (ζMinus ζPlus : State3) :
    upwindBangBangQ p ζMinus ζPlus = if 0 < p.mu * ζPlus 2 - ζMinus 0 then 0 else p.qMax := rfl

/-- Upwind bang-bang investment control `I*` from forward slope `ζPlus`. -/
noncomputable def upwindBangBangI (p : WteParams) (ζPlus : State3) : ℝ :=
  if 0 < ζPlus 1 then 0 else p.IMax

/-- Definitional formula for `upwindBangBangI`. -/
theorem upwindBangBangI_def (p : WteParams) (ζPlus : State3) :
    upwindBangBangI p ζPlus = if 0 < ζPlus 1 then 0 else p.IMax := rfl

/-- The upwind bang-bang control pair `(upwindBangBangQ, upwindBangBangI)` lies in
`controlBox p`. -/
theorem upwindBangBangControl_mem_controlBox (p : WteParams) (ζMinus ζPlus : State3) :
    (upwindBangBangQ p ζMinus ζPlus, upwindBangBangI p ζPlus) ∈ controlBox p := by
  rw [mem_controlBox_iff]
  refine ⟨?_, ?_⟩
  · by_cases hq : 0 < p.mu * ζPlus 2 - ζMinus 0 <;>
      simp [upwindBangBangQ_def, hq, p.qMax_nonneg]
  · by_cases hI : 0 < ζPlus 1 <;>
      simp [upwindBangBangI_def, hI, p.IMax_nonneg]

@[simp, grind =]
theorem upwindBangBangQ_diag (p : WteParams) (cov : State3) :
    upwindBangBangQ p cov cov = bangBangQ p cov := by
  rw [upwindBangBangQ_def, bangBangQ_def]

/-- `upwindBangBangI p cov` coincides with `bangBangI p cov`. -/
theorem upwindBangBangI_diag (p : WteParams) (cov : State3) :
    upwindBangBangI p cov = bangBangI p cov := by
  rw [upwindBangBangI_def, bangBangI_def]

/-- Equivalence of `wteUpwindHam p z ζMinus ζPlus` on `nonnegOrthant3` with the explicit
analytical bang-bang control form using `upwindBangBangQ` and `upwindBangBangI`. -/
theorem wteUpwindHam_eq_bangBang (p : WteParams) {z : State3} (hz : z ∈ nonnegOrthant3)
    (ζMinus ζPlus : State3) :
    wteUpwindHam p z ζMinus ζPlus =
      p.beta * z 0 * ζMinus 0 + p.gamma * z 1 * ζMinus 1 +
      (p.alpha * z 2 + p.alphaK * z 1) * ζMinus 2 +
      (ζMinus 0 - p.mu * ζPlus 2) * z 1 * z 0 * upwindBangBangQ p ζMinus ζPlus -
      ζPlus 1 * upwindBangBangI p ζPlus -
      max (p.etaMin * ζPlus 0) (p.etaMax * ζPlus 0) := by
  rw [mem_nonnegOrthant3_iff] at hz
  have hbx : 0 ≤ p.beta * z 0 := mul_nonneg p.beta_nonneg hz.1
  have hgK : 0 ≤ p.gamma * z 1 := mul_nonneg p.gamma_pos.le hz.2.1
  have haE : 0 ≤ p.alpha * z 2 + p.alphaK * z 1 :=
    add_nonneg (mul_nonneg p.alpha_pos.le hz.2.2) (mul_nonneg p.alphaK_nonneg hz.2.1)
  have hq_eq : p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus 2) =
      (ζMinus 0 - p.mu * ζPlus 2) * z 1 * z 0 * upwindBangBangQ p ζMinus ζPlus := by
    by_cases hq : 0 < p.mu * ζPlus 2 - ζMinus 0
    · have hneg : ζMinus 0 - p.mu * ζPlus 2 ≤ 0 := by linarith
      simp [upwindBangBangQ_def, hq, max_eq_left hneg]
    · push Not at hq
      have hnonneg : 0 ≤ ζMinus 0 - p.mu * ζPlus 2 := by linarith
      simp only [upwindBangBangQ_def, hq.not_gt, ↓reduceIte, max_eq_right hnonneg]
      ring
  have hI_eq : max 0 (-ζPlus 1 * p.IMax) = -(ζPlus 1 * upwindBangBangI p ζPlus) := by
    rw [upwindBangBangI_def]
    by_cases hI : 0 < ζPlus 1
    · have hneg : -ζPlus 1 * p.IMax ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) p.IMax_nonneg
      simp only [hI, ↓reduceIte, max_eq_left hneg, mul_zero, neg_zero]
    · have hnonneg : 0 ≤ -(ζPlus 1 * p.IMax) :=
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hI) p.IMax_nonneg)
      simp only [hI, ↓reduceIte, neg_mul, max_eq_right hnonneg]
  rw [wteUpwindHam_def, max_eq_right hbx, min_eq_left hbx, max_eq_right hgK, min_eq_left hgK,
    max_eq_right haE, min_eq_left haE, hq_eq, hI_eq]
  ring

private lemma wteUpwindHam_center_pert_le (p : WteParams) {z : State3} (hz : z ∈ nonnegOrthant3)
    (ζMinus ζPlus : State3) {r : ℝ} (hr : 0 ≤ r) :
    wteUpwindHam p z (ζMinus + mkState3 r r r) (ζPlus - mkState3 r r r) -
      wteUpwindHam p z ζMinus ζPlus ≤
      (wteSpeedBoundX p z + wteSpeedBoundK p z + wteSpeedBoundE p z) * r := by
  have hz_nn := hz
  rw [mem_nonnegOrthant3_iff] at hz
  have hbx : 0 ≤ p.beta * z 0 := mul_nonneg p.beta_nonneg hz.1
  have hgK : 0 ≤ p.gamma * z 1 := mul_nonneg p.gamma_pos.le hz.2.1
  have haE : 0 ≤ p.alpha * z 2 + p.alphaK * z 1 :=
    add_nonneg (mul_nonneg p.alpha_pos.le hz.2.2) (mul_nonneg p.alphaK_nonneg hz.2.1)
  have hq : 0 ≤ p.qMax * z 1 * z 0 := mul_nonneg (mul_nonneg p.qMax_nonneg hz.2.1) hz.1
  have hq_inc :
      p.qMax * z 1 * z 0 * max 0 ((ζMinus 0 + r) - p.mu * (ζPlus 2 - r)) -
        p.qMax * z 1 * z 0 * max 0 (ζMinus 0 - p.mu * ζPlus 2) ≤
        (1 + p.mu) * p.qMax * z 1 * z 0 * r := by
    have hmax : max 0 ((ζMinus 0 + r) - p.mu * (ζPlus 2 - r)) - max 0 (ζMinus 0 - p.mu * ζPlus 2) ≤
        (1 + p.mu) * r := by
      have hlin : (ζMinus 0 + r) - p.mu * (ζPlus 2 - r) =
          (ζMinus 0 - p.mu * ζPlus 2) + (1 + p.mu) * r := by ring
      rw [hlin]
      exact sub_le_iff_le_add.mpr (max_le
        (by linarith [le_max_left (0 : ℝ) (ζMinus 0 - p.mu * ζPlus 2),
          mul_nonneg (add_nonneg zero_le_one p.mu_pos.le) hr])
        (by linarith [le_max_right (0 : ℝ) (ζMinus 0 - p.mu * ζPlus 2)]))
    calc _ = p.qMax * z 1 * z 0 * (max 0 ((ζMinus 0 + r) - p.mu * (ζPlus 2 - r)) -
            max 0 (ζMinus 0 - p.mu * ζPlus 2)) := by ring
      _ ≤ p.qMax * z 1 * z 0 * ((1 + p.mu) * r) := mul_le_mul_of_nonneg_left hmax hq
      _ = (1 + p.mu) * p.qMax * z 1 * z 0 * r := by ring
  have hI_inc : max 0 (-(ζPlus 1 - r) * p.IMax) - max 0 (-ζPlus 1 * p.IMax) ≤ p.IMax * r := by
    have hlin : -(ζPlus 1 - r) * p.IMax = -ζPlus 1 * p.IMax + p.IMax * r := by ring
    rw [hlin]
    exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (0 : ℝ) (-ζPlus 1 * p.IMax), mul_nonneg p.IMax_nonneg hr])
      (by linarith [le_max_right (0 : ℝ) (-ζPlus 1 * p.IMax)]))
  have heta_inc :
      max (p.etaMin * ζPlus 0) (p.etaMax * ζPlus 0) -
        max (p.etaMin * (ζPlus 0 - r)) (p.etaMax * (ζPlus 0 - r)) ≤ p.etaMax * r := by
    have hle := mul_le_mul_of_nonneg_right p.etaMin_le_etaMax hr
    exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (p.etaMin * (ζPlus 0 - r)) (p.etaMax * (ζPlus 0 - r))])
      (by linarith [le_max_right (p.etaMin * (ζPlus 0 - r)) (p.etaMax * (ζPlus 0 - r))]))
  rw [wteUpwindHam_def, wteUpwindHam_def,
    wteSpeedBoundX_of_mem_nonnegOrthant3 p hz_nn,
    wteSpeedBoundK_of_mem_nonnegOrthant3 p hz_nn,
    wteSpeedBoundE_of_mem_nonnegOrthant3 p hz_nn]
  simp only [PiLp.add_apply, PiLp.sub_apply, mkState3_zero, mkState3_one, mkState3_two,
    max_eq_right hbx, min_eq_left hbx, max_eq_right hgK, min_eq_left hgK,
    max_eq_right haE, min_eq_left haE, zero_mul, add_zero]
  linarith [hq_inc, hI_inc, heta_inc]

/-! ### 5. Fully Discrete Update Rule, Iteration, and Table 1 Diagnostics -/

/-- Terminal initial grid function `V⁰_{i,j,k} = max {g_Q(z_{i,j,k}), g_D(z_{i,j,k})}`. -/
noncomputable def wteInitialGrid (p : WteParams) (h : ℝ) (i j k : ℤ) : ℝ :=
  max (gQ p (gridPointZ h i j k)) (gD p (gridPointZ h i j k))

/-- Definitional formula for `wteInitialGrid`. -/
theorem wteInitialGrid_def (p : WteParams) (h : ℝ) (i j k : ℤ) :
    wteInitialGrid p h i j k = max (gQ p (gridPointZ h i j k)) (gD p (gridPointZ h i j k)) := rfl

/-- Because `targetRegion p ⊆ feasibleDomain p`, `wteInitialGrid` simplifies to `gQ`. -/
theorem wteInitialGrid_eq_gQ (p : WteParams) (h : ℝ) (i j k : ℤ) :
    wteInitialGrid p h i j k = gQ p (gridPointZ h i j k) :=
  max_eq_left (gD_le_gQ p (gridPointZ h i j k))

/-- Obstacle admissibility of `wteInitialGrid`: `gD ≤ wteInitialGrid` everywhere. -/
theorem gD_le_wteInitialGrid (p : WteParams) (h : ℝ) (i j k : ℤ) :
    gD p (gridPointZ h i j k) ≤ wteInitialGrid p h i j k :=
  le_max_right _ _

@[simp, grind =]
theorem wteInitialGrid_nonpos_iff (p : WteParams) (h : ℝ) (i j k : ℤ) :
    wteInitialGrid p h i j k ≤ 0 ↔ gridPointZ h i j k ∈ targetRegion p := by
  rw [wteInitialGrid_eq_gQ, gQ_nonpos_iff]

/-- Repaired explicit Euler upwind update step enforcing `V ≥ g_D` via `max {·, g_D}`. -/
noncomputable def repairedUpdateStep (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  max (V i j k - dt * wteUpwindHam p (gridPointZ h i j k) (backwardSlopes h V i j k)
    (forwardSlopes h V i j k)) (gD p (gridPointZ h i j k))

/-- Definitional formula for `repairedUpdateStep`. -/
theorem repairedUpdateStep_def (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) :
    repairedUpdateStep p h dt V i j k =
      max (V i j k - dt * wteUpwindHam p (gridPointZ h i j k) (backwardSlopes h V i j k)
        (forwardSlopes h V i j k)) (gD p (gridPointZ h i j k)) := rfl

/-- Literal discrete update rule `min {V^n - Δt Ĥ, g_D}` printed in the paper. -/
noncomputable def literalUpdateStep (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) : ℝ :=
  min (V i j k - dt * wteUpwindHam p (gridPointZ h i j k) (backwardSlopes h V i j k)
    (forwardSlopes h V i j k)) (gD p (gridPointZ h i j k))

/-- Definitional formula for `literalUpdateStep`. -/
theorem literalUpdateStep_def (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) :
    literalUpdateStep p h dt V i j k =
      min (V i j k - dt * wteUpwindHam p (gridPointZ h i j k) (backwardSlopes h V i j k)
        (forwardSlopes h V i j k)) (gD p (gridPointZ h i j k)) := rfl

/-- `literalUpdateStep` is always bounded above by `gD`, forcing `V^{n+1} ≤ gD`. -/
theorem literalUpdateStep_le_gD (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) :
    literalUpdateStep p h dt V i j k ≤ gD p (gridPointZ h i j k) :=
  min_le_right _ _

/-- Obstacle admissibility of `repairedUpdateStep`: `gD ≤ repairedUpdateStep` everywhere. -/
theorem gD_le_repairedUpdateStep (p : WteParams) (h dt : ℝ) (V : GridFunZ) (i j k : ℤ) :
    gD p (gridPointZ h i j k) ≤ repairedUpdateStep p h dt V i j k :=
  le_max_right _ _

/-- CFL monotonicity of `repairedUpdateStep` at any grid node in `feasibleDomain p`. -/
theorem repairedUpdateStep_mono (p : WteParams) {h dt : ℝ} (hcfl : SatisfiesCFL p h dt)
    {V W : GridFunZ} (hVW : GridLEZ V W) {i j k : ℤ}
    (hz : gridPointZ h i j k ∈ feasibleDomain p) :
    repairedUpdateStep p h dt V i j k ≤ repairedUpdateStep p h dt W i j k := by
  obtain ⟨hh, hdt, hcfl_le⟩ := (satisfiesCFL_iff p h dt).mp hcfl
  have hz_nn : gridPointZ h i j k ∈ nonnegOrthant3 := feasibleDomain_subset_nonnegOrthant3 p hz
  rw [repairedUpdateStep_def, repairedUpdateStep_def]
  refine eulerMaxObstacle_mono (wteUpwindHam p (gridPointZ h i j k))
    (gD p (gridPointZ h i j k)) hh hdt hcfl_le hVW i j k ?_
    (fun {a b c} ha ↦ wteUpwindHam_mono_zetaMinus p hz_nn ha c)
    (fun {a b c} hb ↦ wteUpwindHam_anti_zetaPlus p hz_nn a hb)
  intro ζMinus ζPlus r hr
  have hloc := wteUpwindHam_center_pert_le p hz_nn ζMinus ζPlus hr
  have hsp0 := wteSpeedVec_le_wteMaxSpeedVec p hz 0
  have hsp1 := wteSpeedVec_le_wteMaxSpeedVec p hz 1
  have hsp2 := wteSpeedVec_le_wteMaxSpeedVec p hz 2
  rw [wteSpeedVec_zero, wteMaxSpeedVec_zero] at hsp0
  rw [wteSpeedVec_one, wteMaxSpeedVec_one] at hsp1
  rw [wteSpeedVec_two, wteMaxSpeedVec_two] at hsp2
  have hsum_le : wteSpeedBoundX p (gridPointZ h i j k) +
      wteSpeedBoundK p (gridPointZ h i j k) + wteSpeedBoundE p (gridPointZ h i j k) ≤
      wteMaxSpeedX p + wteMaxSpeedK p + wteMaxSpeedE p := by
    linarith [hsp0, hsp1, hsp2]
  exact hloc.trans (mul_le_mul_of_nonneg_right hsum_le hr)

/-- CFL $L^\infty$ non-expansiveness of `repairedUpdateStep` at any grid node in
`feasibleDomain p`. -/
theorem repairedUpdateStep_sub_le (p : WteParams) {h dt : ℝ} (hcfl : SatisfiesCFL p h dt)
    {V W : GridFunZ} {M : ℝ} (hVW : ∀ a b c, |V a b c - W a b c| ≤ M) {i j k : ℤ}
    (hz : gridPointZ h i j k ∈ feasibleDomain p) :
    |repairedUpdateStep p h dt V i j k - repairedUpdateStep p h dt W i j k| ≤ M := by
  refine abs_sub_le_of_mono_shift (fun U ↦ repairedUpdateStep p h dt U i j k) hVW
    (fun _ _ hle ↦ repairedUpdateStep_mono p hcfl hle hz) fun U hM ↦ ?_
  rw [repairedUpdateStep_def, repairedUpdateStep_def, forwardSlopes_add_const,
    backwardSlopes_add_const]
  refine max_le ?_ ?_
  · linarith [le_max_left (U i j k - dt * wteUpwindHam p (gridPointZ h i j k)
      (backwardSlopes h U i j k) (forwardSlopes h U i j k)) (gD p (gridPointZ h i j k))]
  · linarith [le_max_right (U i j k - dt * wteUpwindHam p (gridPointZ h i j k)
      (backwardSlopes h U i j k) (forwardSlopes h U i j k)) (gD p (gridPointZ h i j k))]

/-- `n`-step explicit Euler upwind time-marching iterate starting from `wteInitialGrid p h`. -/
noncomputable def repairedIterate (p : WteParams) (h dt : ℝ) : ℕ → GridFunZ
  | 0 => wteInitialGrid p h
  | n + 1 => repairedUpdateStep p h dt (repairedIterate p h dt n)

@[simp, grind =]
theorem repairedIterate_zero (p : WteParams) (h dt : ℝ) (i j k : ℤ) :
    repairedIterate p h dt 0 i j k = wteInitialGrid p h i j k := rfl

@[simp, grind =]
theorem repairedIterate_succ (p : WteParams) (h dt : ℝ) (n : ℕ) (i j k : ℤ) :
    repairedIterate p h dt (n + 1) i j k =
      repairedUpdateStep p h dt (repairedIterate p h dt n) i j k := rfl

/-- Obstacle admissibility holds across all discrete time steps `n ≥ 0`. -/
theorem gD_le_repairedIterate (p : WteParams) (h dt : ℝ) (n : ℕ) (i j k : ℤ) :
    gD p (gridPointZ h i j k) ≤ repairedIterate p h dt n i j k := by
  cases n with
  | zero => exact gD_le_wteInitialGrid p h i j k
  | succ m => exact gD_le_repairedUpdateStep p h dt (repairedIterate p h dt m) i j k

private lemma table2Params_speed_sum_eq :
    wteMaxSpeedX table2Params + wteMaxSpeedK table2Params + wteMaxSpeedE table2Params =
      (4568.5 : ℝ) := by
  have hX : wteMaxSpeedX table2Params = (2537.5 : ℝ) := by
    rw [wteMaxSpeedX_def]
    change (27.5 : ℝ) + 0.2 * 50 + 1 * 50 * 50 = 2537.5
    norm_num
  have hK : wteMaxSpeedK table2Params = (11 : ℝ) := by
    rw [wteMaxSpeedK_def]
    change (1 : ℝ) + 0.2 * 50 = 11
    norm_num
  have hE : wteMaxSpeedE table2Params = (2020 : ℝ) := by
    rw [wteMaxSpeedE_def]
    change (0.2 : ℝ) * 50 + 0.2 * 50 + 0.8 * 1 * 50 * 50 = 2020
    norm_num
  rw [hX, hK, hE]
  norm_num

/-- Positive CFL and grid-containment witness on `table2Params` with Table 1 spatial spacing
`h = 0.5`, grid resolution `100³`, and CFL-admissible time step `dt = 1 / 10000`. -/
theorem table1_cfl_witness :
    let h : ℝ := 1 / 2
    let dt : ℝ := 1 / 10000
    wteMaxSpeedX table2Params + wteMaxSpeedK table2Params + wteMaxSpeedE table2Params = 4568.5 ∧
      SatisfiesCFL table2Params h dt ∧
      computationalGrid h 100 100 100 ⊆ feasibleDomain table2Params ∧
      gridPointZ h 20 10 100 ∈ feasibleDomain table2Params ∧
      (∀ n : ℕ, gD table2Params (gridPointZ h 20 10 100) ≤
        repairedIterate table2Params h dt n 20 10 100) := by
  intro h dt
  have hsum : wteMaxSpeedX table2Params + wteMaxSpeedK table2Params +
      wteMaxSpeedE table2Params = 4568.5 := table2Params_speed_sum_eq
  have hcfl : SatisfiesCFL table2Params h dt := by
    rw [satisfiesCFL_iff, hsum]
    norm_num [h, dt]
  have hgrid : computationalGrid h 100 100 100 ⊆ feasibleDomain table2Params := by
    refine computationalGrid_subset_feasibleDomain table2Params (by norm_num [h]) ?_ ?_ ?_
    · change (100 : ℝ) * (1 / 2) ≤ 50; norm_num
    · change (100 : ℝ) * (1 / 2) ≤ 50; norm_num
    · change (100 : ℝ) * (1 / 2) ≤ 50; norm_num
  have hz : gridPointZ h 20 10 100 ∈ feasibleDomain table2Params := by
    rw [mem_feasibleDomain_iff, gridPointZ_zero, gridPointZ_one, gridPointZ_two]
    change (0 ≤ (20 : ℝ) * (1 / 2) ∧ (20 : ℝ) * (1 / 2) ≤ 50) ∧
      (0 ≤ (10 : ℝ) * (1 / 2) ∧ (10 : ℝ) * (1 / 2) ≤ 50) ∧
      (0 ≤ (100 : ℝ) * (1 / 2) ∧ (100 : ℝ) * (1 / 2) ≤ 50)
    norm_num
  exact ⟨hsum, hcfl, hgrid, hz, fun n ↦ gD_le_repairedIterate table2Params h dt n 20 10 100⟩

/-- Table 1's nominal time step `dt = 30 / 4000` with `h = 0.5` exceeds the global box CFL
bound on `table2Params`. -/
theorem table1_nominal_dt_not_satisfiesCFL :
    ¬ SatisfiesCFL table2Params (1 / 2) (30 / 4000) := by
  rw [satisfiesCFL_iff, table2Params_speed_sum_eq]
  norm_num

/-- At the interior feasible grid point `(20, 5, 10) = gridPointZ 0.5 40 10 20` outside
`targetRegion table2Params`, `wteInitialGrid > 0` while `literalUpdateStep` collapses strictly
below `0` in one step for every time step `dt : ℝ` and every grid function `V`. -/
theorem table2Params_literalUpdateStep_collapse (dt : ℝ) (V : GridFunZ) :
    let z := gridPointZ (1 / 2) 40 10 20
    z ∈ feasibleDomain table2Params ∧
      z ∉ targetRegion table2Params ∧
      0 < wteInitialGrid table2Params (1 / 2) 40 10 20 ∧
      literalUpdateStep table2Params (1 / 2) dt V 40 10 20 < 0 := by
  intro z
  have hmem : z ∈ feasibleDomain table2Params := by
    rw [mem_feasibleDomain_iff]
    simp only [z, gridPointZ_zero, gridPointZ_one, gridPointZ_two]
    change (0 ≤ ((40 : ℤ) : ℝ) * (1 / 2) ∧ ((40 : ℤ) : ℝ) * (1 / 2) ≤ 50) ∧
      (0 ≤ ((10 : ℤ) : ℝ) * (1 / 2) ∧ ((10 : ℤ) : ℝ) * (1 / 2) ≤ 50) ∧
      (0 ≤ ((20 : ℤ) : ℝ) * (1 / 2) ∧ ((20 : ℤ) : ℝ) * (1 / 2) ≤ 50)
    norm_num
  have hnotM : z ∉ targetRegion table2Params := by
    intro hm
    have hx : z 0 ≤ table2Params.Q := ((mem_targetRegion_iff table2Params z).mp hm).2.1
    simp only [z, gridPointZ_zero] at hx
    change ((40 : ℤ) : ℝ) * (1 / 2) ≤ 15 at hx
    norm_num at hx
  have hinit : 0 < wteInitialGrid table2Params (1 / 2) 40 10 20 := by
    rw [wteInitialGrid_eq_gQ]
    by_contra hle
    push Not at hle
    exact hnotM ((gQ_nonpos_iff table2Params z).mp hle)
  have hint : z ∈ interior (feasibleDomain table2Params) := by
    refine mem_interior.mpr ⟨Metric.ball z 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hcoord : ∀ ℓ : Fin 3, |w ℓ - z ℓ| ≤ 1 := fun ℓ ↦ by
      have hle : |w ℓ - z ℓ| ≤ ‖w - z‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) ℓ
      exact hle.trans hw.le
    obtain ⟨hlo0, hhi0⟩ := abs_le.mp (hcoord 0)
    obtain ⟨hlo1, hhi1⟩ := abs_le.mp (hcoord 1)
    obtain ⟨hlo2, hhi2⟩ := abs_le.mp (hcoord 2)
    have hz0 : z 0 = 20 := by simp only [z, gridPointZ_zero]; norm_num
    have hz1 : z 1 = 5 := by simp only [z, gridPointZ_one]; norm_num
    have hz2 : z 2 = 10 := by simp only [z, gridPointZ_two]; norm_num
    rw [mem_feasibleDomain_iff]
    change (0 ≤ w 0 ∧ w 0 ≤ 50) ∧ (0 ≤ w 1 ∧ w 1 ≤ 50) ∧ (0 ≤ w 2 ∧ w 2 ≤ 50)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hgD_neg : gD table2Params z < 0 := by
    rw [gD_def,
      Metric.orientedDist_lt_zero_iff_mem_interior (nonempty_compl_feasibleDomain table2Params)]
    exact hint
  have hcol : literalUpdateStep table2Params (1 / 2) dt V 40 10 20 < 0 :=
    (literalUpdateStep_le_gD table2Params (1 / 2) dt V 40 10 20).trans_lt hgD_neg
  exact ⟨hmem, hnotM, hinit, hcol⟩

end Papers.arxiv_2510_11396
