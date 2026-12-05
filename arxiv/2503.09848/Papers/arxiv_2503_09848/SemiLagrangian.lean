module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, "A
   second-order numerical scheme for optimal control of non-linear Fokker-Planck equations and
   applications in social dynamics", arXiv:2503.09848, https://arxiv.org/abs/2503.09848.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Semi-Lagrangian Scheme for the Backward Hamilton–Jacobi–Bellman Equation

This module formalizes Section 3.1 and Remark 3 of Giacomo Albi and
Elisa Calzola, *A second-order numerical scheme for optimal control of non-linear Fokker--Planck
equations and applications in social dynamics* (`arXiv:2503.09848v2`), establishing the discrete
spatial grid, piecewise polynomial interpolation operators, the 9-point second-order stochastic
characteristic stencil and its weak Itô–Taylor consistency, orthogonal boundary projection and
inward characteristic reflection, the smooth-domain-of-dependence compatibility parameter, and
discrete $L^\infty$ stability of the backward semi-Lagrangian scheme under standard Lean axioms.

## Main declarations

- **2D uniform cell-centered grid (`\eqref{eq:grid}`)**: `gridCoord1D`, `gridPoint2D`,
  `gridCoord1D_mem_Ioo`, `gridCoord1D_mem_Icc`, `gridPoint2D_mem_rect`, `gridPoint2D_mem_rect_Icc`.
- **Piecewise polynomial interpolation $\mathbb{I}^r$**:
  `GridInterp2D`, `IsMonotoneInterp`, `linearInterp1D`, `bilinearInterp2DEval`,
  `bilinearInterp2D`, `isMonotoneInterp_bilinearInterp2D`.
- **9-point second-order stochastic characteristic stencil (`\eqref{eq:numchar}`)**:
  `slDirection`, `slWeight`, `slWeight_pos`, `sum_slWeight_eq_one`,
  `sum_slWeight_mul_e1_eq_zero`, `sum_slWeight_mul_e2_eq_zero`,
  `sum_slWeight_mul_e1_sq_eq_one`, `sum_slWeight_mul_e2_sq_eq_one`,
  `sum_slWeight_mul_e1_e2_eq_zero`, `sum_slWeight_mul_e1_cube_eq_zero`,
  `sum_slWeight_mul_e2_cube_eq_zero`, `sum_slWeight_mul_e1_fourth_eq_three`,
  `sum_slWeight_mul_e2_fourth_eq_three`, `sum_slWeight_mul_e1_sq_e2_sq_eq_one`,
  `slDiscreteChar`, `slCharacteristicStep`, `slQuadrature_ito_taylor_polynomial`.
- **Boundary projection and inward reflection (`\eqref{eq:reflchar}`)**:
  `clamp1D`, `rectClamp2D`, `linftyVecNorm`, `rectDistLinfty`, `reflectCoord1D`,
  `reflectedChar2D`, `reflectedChar2D_eq_self_of_mem`, `reflectedChar2D_mem_rect`,
  `reflectedChar2D_dist_bound`.
- **Backward semi-Lagrangian step and $L^\infty$ stability (`\eqref{eq:sl_hj}`, Remark 3)**:
  `hjReaction2D`, `semiLagrangianStep2D`, `terminalAdjointGrid2D`,
  `smoothDomainOfDependenceParam`, `gridLInfNorm2D`, `semiLagrangianStep2D_linfty_le`,
  `semiLagrangianBackward_linfty_iterate_le`.

## Source correspondence

- `opinion_control_arxiv_v2.tex`:
  - `\eqref{eq:grid}` (lines 298–304): `gridCoord1D`, `gridPoint2D`, `gridCoord1D_mem_Ioo`,
    `gridPoint2D_mem_rect`.
  - `\label{sec:secondordersl}` (lines 311–323): `GridInterp2D`, `IsMonotoneInterp`,
    `linearInterp1D`, `bilinearInterp2DEval`, `bilinearInterp2D`,
    `isMonotoneInterp_bilinearInterp2D`.
  - `\eqref{eq:charsde}`–`\eqref{eq:numchar}` (lines 324–363): `slDirection`, `slWeight`,
    moment identities, `slDiscreteChar`, `slCharacteristicStep`,
    `slQuadrature_ito_taylor_polynomial`.
  - `\eqref{eq:reflchar}` (lines 364–373): `clamp1D`, `rectClamp2D`, `linftyVecNorm`,
    `rectDistLinfty`, `reflectCoord1D`, `reflectedChar2D`, `reflectedChar2D_mem_rect`,
    `reflectedChar2D_dist_bound`.
  - `\eqref{eq:sl_hj}` and Remark 3 (lines 374–388, 519–525): `hjReaction2D`,
    `semiLagrangianStep2D`, `terminalAdjointGrid2D`, `smoothDomainOfDependenceParam`,
    `gridLInfNorm2D`, `semiLagrangianStep2D_linfty_le`,
    `semiLagrangianBackward_linfty_iterate_le`.

## Formalization Notes

- In `\eqref{eq:grid}` (line 301), the printed formula writes $v_{k,i} = a_1 + \Delta v_k(i + 1/2)$
  for both axes $k \in \{1, 2\}$, using $a_1$ instead of the axis-specific left endpoint $a_k$
  when $\Omega_1 = [a_1, b_1]$ and $\Omega_2 = [a_2, b_2]$ have $a_1 \neq a_2$. Here `gridPoint2D`
  uses `gridCoord1D a₁ dv₁ i` and `gridCoord1D a₂ dv₂ j` so all grid nodes lie in
  $(a_1, b_1) \times (a_2, b_2)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09848

section UniformCellCenteredGrid

/-- Cell-centered 1D grid coordinate $v_{k,i} = a + \Delta v\,(i + 1/2)$ on $[a, b]$. -/
@[expose] def gridCoord1D (a dv : ℝ) (i : ℕ) : ℝ :=
  a + dv * ((i : ℝ) + 1 / 2)

lemma gridCoord1D_def (a dv : ℝ) :
    gridCoord1D a dv = fun i : ℕ ↦ a + dv * ((i : ℝ) + 1 / 2) := rfl

@[simp]
lemma gridCoord1D_apply (a dv : ℝ) (i : ℕ) :
    gridCoord1D a dv i = a + dv * ((i : ℝ) + 1 / 2) := rfl

/-- Advancing by one cell index shifts `gridCoord1D` by `dv`. -/
lemma gridCoord1D_succ (a dv : ℝ) (i : ℕ) :
    gridCoord1D a dv (i + 1) = gridCoord1D a dv i + dv := by
  simp only [gridCoord1D_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- When `0 < dv`, `i < N`, and `b - a = N * dv`, the cell center `gridCoord1D a dv i` lies in
`(a, b)`. -/
theorem gridCoord1D_mem_Ioo {a b dv : ℝ} {N i : ℕ}
    (hdv : 0 < dv) (hi : i < N) (hb : b - a = (N : ℝ) * dv) :
    a < gridCoord1D a dv i ∧ gridCoord1D a dv i < b := by
  simp only [gridCoord1D_apply]
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi_succ_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  constructor
  · have hpos : 0 < dv * ((i : ℝ) + 1 / 2) := mul_pos hdv (by linarith)
    linarith
  · have hlt : dv * ((i : ℝ) + 1 / 2) < dv * (N : ℝ) :=
      mul_lt_mul_of_pos_left (by linarith) hdv
    linarith

/-- Closed-interval containment `gridCoord1D a dv i ∈ Set.Icc a b` under `gridCoord1D_mem_Ioo`
hypotheses. -/
theorem gridCoord1D_mem_Icc {a b dv : ℝ} {N i : ℕ}
    (hdv : 0 < dv) (hi : i < N) (hb : b - a = (N : ℝ) * dv) :
    gridCoord1D a dv i ∈ Set.Icc a b := by
  obtain ⟨h1, h2⟩ := gridCoord1D_mem_Ioo hdv hi hb
  exact ⟨h1.le, h2.le⟩

/-- 2D uniform cell-centered grid point $\mathbf{v}_{i,j} = (v_{1,i}, v_{2,j})$ from
`\eqref{eq:grid}`. -/
@[expose] def gridPoint2D (a₁ a₂ dv₁ dv₂ : ℝ) (i j : ℕ) : ℝ × ℝ :=
  (gridCoord1D a₁ dv₁ i, gridCoord1D a₂ dv₂ j)

lemma gridPoint2D_def (a₁ a₂ dv₁ dv₂ : ℝ) :
    gridPoint2D a₁ a₂ dv₁ dv₂ =
      fun i j : ℕ ↦ (gridCoord1D a₁ dv₁ i, gridCoord1D a₂ dv₂ j) := rfl

@[simp]
lemma gridPoint2D_apply (a₁ a₂ dv₁ dv₂ : ℝ) (i j : ℕ) :
    gridPoint2D a₁ a₂ dv₁ dv₂ i j = (gridCoord1D a₁ dv₁ i, gridCoord1D a₂ dv₂ j) := rfl

/-- Every cell-centered node $\mathbf{v}_{i,j}$ with $i < N_1$, $j < N_2$ lies strictly inside
the open rectangle $(a_1, b_1) \times (a_2, b_2)$. -/
theorem gridPoint2D_mem_rect {a₁ b₁ a₂ b₂ dv₁ dv₂ : ℝ} {N₁ N₂ i j : ℕ}
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hi : i < N₁) (hj : j < N₂)
    (hb₁ : b₁ - a₁ = (N₁ : ℝ) * dv₁) (hb₂ : b₂ - a₂ = (N₂ : ℝ) * dv₂) :
    gridPoint2D a₁ a₂ dv₁ dv₂ i j ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ :=
  ⟨gridCoord1D_mem_Ioo hdv₁ hi hb₁, gridCoord1D_mem_Ioo hdv₂ hj hb₂⟩

/-- Every cell-centered node $\mathbf{v}_{i,j}$ with $i < N_1$, $j < N_2$ lies inside the closed
computational domain $[a_1, b_1] \times [a_2, b_2]$. -/
theorem gridPoint2D_mem_rect_Icc {a₁ b₁ a₂ b₂ dv₁ dv₂ : ℝ} {N₁ N₂ i j : ℕ}
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hi : i < N₁) (hj : j < N₂)
    (hb₁ : b₁ - a₁ = (N₁ : ℝ) * dv₁) (hb₂ : b₂ - a₂ = (N₂ : ℝ) * dv₂) :
    gridPoint2D a₁ a₂ dv₁ dv₂ i j ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ :=
  ⟨gridCoord1D_mem_Icc hdv₁ hi hb₁, gridCoord1D_mem_Icc hdv₂ hj hb₂⟩

end UniformCellCenteredGrid

section GridInterpolation

/-- Linear nodal interpolation operator $\mathbb{I}^r$ on the 2D uniform cell-centered grid
$G_{\Delta v_1, \Delta v_2}$. -/
structure GridInterp2D (a₁ a₂ dv₁ dv₂ : ℝ) (N₁ N₂ : ℕ) where
  /-- Evaluation of the interpolant $\mathbb{I}^r[\mathbf{g}](\mathbf{x})$. -/
  eval : (Fin N₁ → Fin N₂ → ℝ) → (ℝ × ℝ) → ℝ
  /-- Exactness at every grid node: $\mathbb{I}^r[\mathbf{g}](\mathbf{v}_{i,j}) = g_{i,j}$. -/
  nodal_exact : ∀ (g : Fin N₁ → Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂),
    eval g (gridPoint2D a₁ a₂ dv₁ dv₂ i j) = g i j
  /-- Linearity in the nodal grid values:
  $\mathbb{I}^r[\alpha \mathbf{g} + \beta \mathbf{h}](\mathbf{x}) =
   \alpha \mathbb{I}^r[\mathbf{g}](\mathbf{x}) + \beta \mathbb{I}^r[\mathbf{h}](\mathbf{x})$. -/
  linear_comb : ∀ (α β : ℝ) (g h : Fin N₁ → Fin N₂ → ℝ) (x : ℝ × ℝ),
    eval (fun i j ↦ α * g i j + β * h i j) x = α * eval g x + β * eval h x

/-- Monotonicity (discrete maximum/minimum principle) of a 2D grid interpolation operator:
if $m \le g_{i,j} \le M$ for all $(i,j)$, then $m \le \mathbb{I}^r[\mathbf{g}](\mathbf{x}) \le M$
for every $\mathbf{x} \in \mathbb{R}^2$. -/
@[expose] def IsMonotoneInterp {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) : Prop :=
  ∀ (g : Fin N₁ → Fin N₂ → ℝ) (m M : ℝ),
    (∀ i j, m ≤ g i j ∧ g i j ≤ M) → ∀ x : ℝ × ℝ, m ≤ interp.eval g x ∧ interp.eval g x ≤ M

lemma isMonotoneInterp_def {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) :
    IsMonotoneInterp interp =
      (∀ (g : Fin N₁ → Fin N₂ → ℝ) (m M : ℝ),
        (∀ i j, m ≤ g i j ∧ g i j ≤ M) →
        ∀ x : ℝ × ℝ, m ≤ interp.eval g x ∧ interp.eval g x ≤ M) := rfl

@[simp]
lemma isMonotoneInterp_iff {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) :
    IsMonotoneInterp interp ↔
      ∀ (g : Fin N₁ → Fin N₂ → ℝ) (m M : ℝ),
        (∀ i j, m ≤ g i j ∧ g i j ≤ M) →
        ∀ x : ℝ × ℝ, m ≤ interp.eval g x ∧ interp.eval g x ≤ M := Iff.rfl

/-- Evaluating a linear `GridInterp2D` at the zero grid function yields `0`. -/
lemma GridInterp2D.eval_zero {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) (x : ℝ × ℝ) :
    interp.eval (fun _ _ ↦ 0) x = 0 := by
  have h := interp.linear_comb 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) x
  simpa using h

/-- Evaluating a linear `GridInterp2D` commutes with scalar multiplication. -/
lemma GridInterp2D.eval_smul {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) (c : ℝ) (g : Fin N₁ → Fin N₂ → ℝ) (x : ℝ × ℝ) :
    interp.eval (fun i j ↦ c * g i j) x = c * interp.eval g x := by
  have h := interp.linear_comb c 0 g (fun _ _ ↦ 0) x
  simpa using h

/-- A monotone `GridInterp2D` preserves uniform absolute-value bounds. -/
theorem IsMonotoneInterp.abs_eval_le {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    {interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂} (hmono : IsMonotoneInterp interp)
    {g : Fin N₁ → Fin N₂ → ℝ} {M : ℝ} (hg : ∀ i j, |g i j| ≤ M) (x : ℝ × ℝ) :
    |interp.eval g x| ≤ M := by
  have hb : ∀ i j, -M ≤ g i j ∧ g i j ≤ M := fun i j ↦ abs_le.mp (hg i j)
  exact abs_le.mpr (hmono g (-M) M hb x)

private def cellCenterCoord (a dv x : ℝ) : ℝ :=
  (x - a) / dv - 1 / 2

private lemma cellCenterCoord_gridCoord1D (a : ℝ) {dv : ℝ} (hdv : 0 < dv) (i : ℕ) :
    cellCenterCoord a dv (gridCoord1D a dv i) = (i : ℝ) := by
  simp only [cellCenterCoord, gridCoord1D_apply]
  have hdv_ne : dv ≠ 0 := hdv.ne'
  field_simp
  ring

/-- 1D piecewise-linear interpolation on cell centers `gridCoord1D a dv i` (`0 ≤ i < N`),
clamped continuously to `g 0` for `x ≤ v_0` and `g (N - 1)` for `x ≥ v_{N-1}`. -/
def linearInterp1D (a dv : ℝ) {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) (x : ℝ) : ℝ :=
  let ξ := cellCenterCoord a dv x
  if hle : ξ ≤ 0 then
    g ⟨0, hN⟩
  else if hge : (N - 1 : ℝ) ≤ ξ then
    g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  else
    let k : ℤ := ⌊ξ⌋
    let i₀ : ℕ := k.toNat
    have hi₀ : i₀ < N := by
      have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (le_of_not_ge hle)
      have hk_lt : (k : ℝ) < (N : ℝ) - 1 :=
        lt_of_le_of_lt (Int.floor_le ξ) (lt_of_not_ge hge)
      have h1 : (i₀ : ℝ) < (N : ℝ) := by
        dsimp [i₀]
        rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left hk_nonneg]
        linarith
      exact_mod_cast h1
    have hi₁ : i₀ + 1 < N := by
      have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (le_of_not_ge hle)
      have hk_lt : (k : ℝ) < (N : ℝ) - 1 :=
        lt_of_le_of_lt (Int.floor_le ξ) (lt_of_not_ge hge)
      have h1 : (i₀ : ℝ) < (N : ℝ) - 1 := by
        dsimp [i₀]
        rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left hk_nonneg]
        exact hk_lt
      have h2 : (i₀ : ℝ) + 1 < (N : ℝ) := by linarith
      exact_mod_cast h2
    let θ : ℝ := ξ - (i₀ : ℝ)
    (1 - θ) * g ⟨i₀, hi₀⟩ + θ * g ⟨i₀ + 1, hi₁⟩

private lemma linearInterp1D_nodal (a : ℝ) {dv : ℝ} (hdv : 0 < dv) {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ) (i : Fin N) :
    linearInterp1D a dv hN g (gridCoord1D a dv i) = g i := by
  dsimp only [linearInterp1D]
  split_ifs with hle hge
  · rw [cellCenterCoord_gridCoord1D a hdv i] at hle
    have hi0 : (i : ℕ) = 0 := by
      have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have heq : ((i : ℕ) : ℝ) = 0 := le_antisymm hle h0
      exact_mod_cast heq
    congr 1
    exact Fin.ext hi0.symm
  · rw [cellCenterCoord_gridCoord1D a hdv i] at hge
    have hi_last : (i : ℕ) = N - 1 := by
      have hle_last : (i : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt i.isLt
      have hle_cast : ((i : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_last
      rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one] at hle_cast
      have heq : ((i : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
        exact le_antisymm hle_cast hge
      exact_mod_cast heq
    congr 1
    exact Fin.ext hi_last.symm
  · simp only [cellCenterCoord_gridCoord1D a hdv i]
    have hfloor : ⌊((i : ℕ) : ℝ)⌋ = ((i : ℕ) : ℤ) := Int.floor_natCast (i : ℕ)
    have htoNat : ⌊((i : ℕ) : ℝ)⌋.toNat = (i : ℕ) := by
      rw [hfloor, Int.toNat_natCast]
    simp only [htoNat, sub_self, sub_zero, one_mul, zero_mul, add_zero]

private lemma linearInterp1D_linear_comb (a dv : ℝ) {N : ℕ} (hN : 0 < N)
    (α β : ℝ) (g h : Fin N → ℝ) (x : ℝ) :
    linearInterp1D a dv hN (fun i ↦ α * g i + β * h i) x =
      α * linearInterp1D a dv hN g x + β * linearInterp1D a dv hN h x := by
  dsimp only [linearInterp1D]
  split_ifs with hle hge
  · rfl
  · rfl
  · ring

private lemma linearInterp1D_bounds (a dv : ℝ) {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ) (m M : ℝ) (hg : ∀ i : Fin N, m ≤ g i ∧ g i ≤ M) (x : ℝ) :
    m ≤ linearInterp1D a dv hN g x ∧ linearInterp1D a dv hN g x ≤ M := by
  dsimp only [linearInterp1D]
  split_ifs with hle hge
  · exact hg ⟨0, hN⟩
  · exact hg ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  · set ξ := cellCenterCoord a dv x
    set k : ℤ := ⌊ξ⌋
    have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (le_of_not_ge hle)
    have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left hk_nonneg]
    have hθ_nonneg : 0 ≤ ξ - ((k.toNat : ℕ) : ℝ) := by
      rw [hk_cast]
      exact sub_nonneg.mpr (Int.floor_le ξ)
    have hθ_le_one : ξ - ((k.toNat : ℕ) : ℝ) ≤ 1 := by
      rw [hk_cast]
      linarith [Int.lt_floor_add_one ξ]
    obtain ⟨hm₀, hM₀⟩ := hg ⟨k.toNat, _⟩
    obtain ⟨hm₁, hM₁⟩ := hg ⟨k.toNat + 1, _⟩
    constructor <;> nlinarith

/-- Tensor-product piecewise-bilinear interpolation evaluation on the 2D uniform cell-centered
grid. -/
@[expose] def bilinearInterp2DEval (a₁ a₂ dv₁ dv₂ : ℝ) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (g : Fin N₁ → Fin N₂ → ℝ) (x : ℝ × ℝ) : ℝ :=
  linearInterp1D a₁ dv₁ hN₁ (fun i ↦ linearInterp1D a₂ dv₂ hN₂ (g i) x.2) x.1

lemma bilinearInterp2DEval_def (a₁ a₂ dv₁ dv₂ : ℝ) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    bilinearInterp2DEval a₁ a₂ dv₁ dv₂ hN₁ hN₂ =
      fun g x ↦ linearInterp1D a₁ dv₁ hN₁ (fun i ↦ linearInterp1D a₂ dv₂ hN₂ (g i) x.2) x.1 :=
  rfl

@[simp]
lemma bilinearInterp2DEval_apply (a₁ a₂ dv₁ dv₂ : ℝ) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (g : Fin N₁ → Fin N₂ → ℝ) (x : ℝ × ℝ) :
    bilinearInterp2DEval a₁ a₂ dv₁ dv₂ hN₁ hN₂ g x =
      linearInterp1D a₁ dv₁ hN₁ (fun i ↦ linearInterp1D a₂ dv₂ hN₂ (g i) x.2) x.1 := rfl

/-- Concrete piecewise-bilinear `GridInterp2D` operator on `[a₁, b₁] × [a₂, b₂]`. -/
def bilinearInterp2D (a₁ a₂ dv₁ dv₂ : ℝ) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂ where
  eval := bilinearInterp2DEval a₁ a₂ dv₁ dv₂ hN₁ hN₂
  nodal_exact g i j := by
    simp only [bilinearInterp2DEval_apply, gridPoint2D_apply]
    have hinner : (fun i' : Fin N₁ ↦ linearInterp1D a₂ dv₂ hN₂ (g i') (gridCoord1D a₂ dv₂ j)) =
        fun i' : Fin N₁ ↦ g i' j := by
      ext i'
      exact linearInterp1D_nodal a₂ hdv₂ hN₂ (g i') j
    rw [hinner]
    exact linearInterp1D_nodal a₁ hdv₁ hN₁ (fun i' ↦ g i' j) i
  linear_comb α β g h x := by
    simp only [bilinearInterp2DEval_apply]
    have hinner :
        (fun i : Fin N₁ ↦ linearInterp1D a₂ dv₂ hN₂ (fun j ↦ α * g i j + β * h i j) x.2) =
        fun i : Fin N₁ ↦
          α * linearInterp1D a₂ dv₂ hN₂ (g i) x.2 + β * linearInterp1D a₂ dv₂ hN₂ (h i) x.2 := by
      ext i
      exact linearInterp1D_linear_comb a₂ dv₂ hN₂ α β (g i) (h i) x.2
    rw [hinner]
    exact linearInterp1D_linear_comb a₁ dv₁ hN₁ α β
      (fun i ↦ linearInterp1D a₂ dv₂ hN₂ (g i) x.2)
      (fun i ↦ linearInterp1D a₂ dv₂ hN₂ (h i) x.2) x.1

/-- Piecewise-bilinear grid interpolation is monotone (preserves upper and lower bounds). -/
theorem isMonotoneInterp_bilinearInterp2D (a₁ a₂ dv₁ dv₂ : ℝ) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    IsMonotoneInterp (bilinearInterp2D a₁ a₂ dv₁ dv₂ hdv₁ hdv₂ hN₁ hN₂) := by
  intro g m M hg x
  have hinner : ∀ i : Fin N₁,
      m ≤ linearInterp1D a₂ dv₂ hN₂ (g i) x.2 ∧ linearInterp1D a₂ dv₂ hN₂ (g i) x.2 ≤ M :=
    fun i ↦ linearInterp1D_bounds a₂ dv₂ hN₂ (g i) m M (hg i) x.2
  exact linearInterp1D_bounds a₁ dv₁ hN₁
    (fun i ↦ linearInterp1D a₂ dv₂ hN₂ (g i) x.2) m M hinner x.1

end GridInterpolation

section StochasticCharacteristicStencil

/-- The 9 discrete stochastic characteristic directions $\mathbf{e}^\ell \in \mathbb{R}^2$
($\ell = 0, \dots, 8$ corresponding to $\ell = 1, \dots, 9$ in Section 3.1). -/
def slDirection (ℓ : Fin 9) : ℝ × ℝ :=
  match ℓ with
  | 0 => (0, 0)
  | 1 => (Real.sqrt 3, 0)
  | 2 => (-Real.sqrt 3, 0)
  | 3 => (0, Real.sqrt 3)
  | 4 => (0, -Real.sqrt 3)
  | 5 => (Real.sqrt 3, Real.sqrt 3)
  | 6 => (-Real.sqrt 3, Real.sqrt 3)
  | 7 => (Real.sqrt 3, -Real.sqrt 3)
  | 8 => (-Real.sqrt 3, -Real.sqrt 3)

/-- The 9 Gauss–Hermite cubature weights $\omega^1 = 4/9$, $\omega^{2..5} = 1/9$,
$\omega^{6..9} = 1/36$ from `\eqref{eq:sl_hj}`. -/
def slWeight (ℓ : Fin 9) : ℝ :=
  match ℓ with
  | 0 => 4 / 9
  | 1 => 1 / 9
  | 2 => 1 / 9
  | 3 => 1 / 9
  | 4 => 1 / 9
  | 5 => 1 / 36
  | 6 => 1 / 36
  | 7 => 1 / 36
  | 8 => 1 / 36

/-- Every 9-point cubature weight $\omega^\ell$ is strictly positive. -/
theorem slWeight_pos (ℓ : Fin 9) : 0 < slWeight ℓ := by
  fin_cases ℓ <;> norm_num [slWeight]

/-- Every 9-point cubature weight $\omega^\ell$ is nonnegative. -/
theorem slWeight_nonneg (ℓ : Fin 9) : 0 ≤ slWeight ℓ :=
  (slWeight_pos ℓ).le

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    ∑ ℓ : Fin 9, f ℓ =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The cubature weights sum to $1$: $\sum_{\ell=1}^9 \omega^\ell = 1$. -/
theorem sum_slWeight_eq_one : ∑ ℓ : Fin 9, slWeight ℓ = 1 := by
  rw [sum_fin9]
  norm_num [slWeight]

/-- Zero first moment in the first coordinate: $\sum_{\ell=1}^9 \omega^\ell e_1^\ell = 0$. -/
theorem sum_slWeight_mul_e1_eq_zero :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).1 = 0 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  ring

/-- Zero first moment in the second coordinate: $\sum_{\ell=1}^9 \omega^\ell e_2^\ell = 0$. -/
theorem sum_slWeight_mul_e2_eq_zero :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).2 = 0 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  ring

/-- Unit second moment in the first coordinate: $\sum_{\ell=1}^9 \omega^\ell (e_1^\ell)^2 = 1$. -/
theorem sum_slWeight_mul_e1_sq_eq_one :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).1 ^ 2 = 1 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection, neg_sq, sq_sqrt_three]
  norm_num

/-- Unit second moment in the second coordinate: $\sum_{\ell=1}^9 \omega^\ell (e_2^\ell)^2 = 1$. -/
theorem sum_slWeight_mul_e2_sq_eq_one :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).2 ^ 2 = 1 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection, neg_sq, sq_sqrt_three]
  norm_num

/-- Zero cross second moment: $\sum_{\ell=1}^9 \omega^\ell e_1^\ell e_2^\ell = 0$. -/
theorem sum_slWeight_mul_e1_e2_eq_zero :
    ∑ ℓ : Fin 9, slWeight ℓ * ((slDirection ℓ).1 * (slDirection ℓ).2) = 0 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  ring

/-- Zero third moment in the first coordinate: $\sum_{\ell=1}^9 \omega^\ell (e_1^\ell)^3 = 0$. -/
theorem sum_slWeight_mul_e1_cube_eq_zero :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).1 ^ 3 = 0 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  ring

/-- Zero third moment in the second coordinate: $\sum_{\ell=1}^9 \omega^\ell (e_2^\ell)^3 = 0$. -/
theorem sum_slWeight_mul_e2_cube_eq_zero :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).2 ^ 3 = 0 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  ring

/-- Exact fourth moment in the first coordinate: $\sum_{\ell=1}^9 \omega^\ell (e_1^\ell)^4 = 3$. -/
theorem sum_slWeight_mul_e1_fourth_eq_three :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).1 ^ 4 = 3 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  have hneg4 : (-Real.sqrt 3) ^ 4 = Real.sqrt 3 ^ 4 := by ring
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [sq_sqrt_three]
      _ = 9 := by norm_num
  rw [hneg4, h4]
  norm_num

/-- Exact fourth moment in the second coordinate: $\sum_{\ell=1}^9 \omega^\ell (e_2^\ell)^4 = 3$. -/
theorem sum_slWeight_mul_e2_fourth_eq_three :
    ∑ ℓ : Fin 9, slWeight ℓ * (slDirection ℓ).2 ^ 4 = 3 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection]
  have hneg4 : (-Real.sqrt 3) ^ 4 = Real.sqrt 3 ^ 4 := by ring
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [sq_sqrt_three]
      _ = 9 := by norm_num
  rw [hneg4, h4]
  norm_num

/-- Exact mixed fourth moment: $\sum_{\ell=1}^9 \omega^\ell (e_1^\ell)^2 (e_2^\ell)^2 = 1$. -/
theorem sum_slWeight_mul_e1_sq_e2_sq_eq_one :
    ∑ ℓ : Fin 9, slWeight ℓ * ((slDirection ℓ).1 ^ 2 * (slDirection ℓ).2 ^ 2) = 1 := by
  rw [sum_fin9]
  simp only [slWeight, slDirection, neg_sq, sq_sqrt_three]
  norm_num

/-- Discrete stochastic characteristic foot
$y^\ell = (v_1 + \Delta t\,b_1 + \sqrt{2\Delta t D_1}\,e_1^\ell,\,
 v_2 + \Delta t\,b_2 + \sqrt{2\Delta t D_2}\,e_2^\ell)$. -/
@[expose] def slDiscreteChar (v₁ v₂ b₁ b₂ D₁ D₂ dt : ℝ) (ℓ : Fin 9) : ℝ × ℝ :=
  (v₁ + dt * b₁ + Real.sqrt (2 * dt * D₁) * (slDirection ℓ).1,
   v₂ + dt * b₂ + Real.sqrt (2 * dt * D₂) * (slDirection ℓ).2)

lemma slDiscreteChar_def (v₁ v₂ b₁ b₂ D₁ D₂ dt : ℝ) :
    slDiscreteChar v₁ v₂ b₁ b₂ D₁ D₂ dt = fun ℓ : Fin 9 ↦
      (v₁ + dt * b₁ + Real.sqrt (2 * dt * D₁) * (slDirection ℓ).1,
       v₂ + dt * b₂ + Real.sqrt (2 * dt * D₂) * (slDirection ℓ).2) := rfl

@[simp]
lemma slDiscreteChar_apply (v₁ v₂ b₁ b₂ D₁ D₂ dt : ℝ) (ℓ : Fin 9) :
    slDiscreteChar v₁ v₂ b₁ b₂ D₁ D₂ dt ℓ =
      (v₁ + dt * b₁ + Real.sqrt (2 * dt * D₁) * (slDirection ℓ).1,
       v₂ + dt * b₂ + Real.sqrt (2 * dt * D₂) * (slDirection ℓ).2) := rfl

/-- Predictor–corrector discrete characteristic step `\eqref{eq:numchar}` with trapezoidal drift
average $\frac{1}{2}(\mathbf{g}_0 + \mathbf{g}_1)$. -/
@[expose] def slCharacteristicStep (v g₀ g₁ : ℝ × ℝ) (D₁ D₂ dt : ℝ) (ℓ : Fin 9) : ℝ × ℝ :=
  slDiscreteChar v.1 v.2 ((g₀.1 + g₁.1) / 2) ((g₀.2 + g₁.2) / 2) D₁ D₂ dt ℓ

lemma slCharacteristicStep_def (v g₀ g₁ : ℝ × ℝ) (D₁ D₂ dt : ℝ) :
    slCharacteristicStep v g₀ g₁ D₁ D₂ dt =
      fun ℓ ↦ slDiscreteChar v.1 v.2 ((g₀.1 + g₁.1) / 2) ((g₀.2 + g₁.2) / 2) D₁ D₂ dt ℓ := rfl

@[simp]
lemma slCharacteristicStep_apply (v g₀ g₁ : ℝ × ℝ) (D₁ D₂ dt : ℝ) (ℓ : Fin 9) :
    slCharacteristicStep v g₀ g₁ D₁ D₂ dt ℓ =
      slDiscreteChar v.1 v.2 ((g₀.1 + g₁.1) / 2) ((g₀.2 + g₁.2) / 2) D₁ D₂ dt ℓ := rfl

/-- Second-order weak Itô–Taylor consistency of the 9-point cubature stencil on all quadratic
test functions $\phi(v_1, v_2) = c_0 + c_1 v_1 + c_2 v_2 + c_{11} v_1^2 + c_{12} v_1 v_2 +
c_{22} v_2^2$:
$$\sum_{\ell=1}^9 \omega^\ell \phi(y^\ell) =
  \phi(v_1, v_2) + \Delta t(b_1 \partial_1 \phi + b_2 \partial_2 \phi +
  D_1 \partial_1^2 \phi + D_2 \partial_2^2 \phi) +
  \Delta t^2(c_{11} b_1^2 + c_{12} b_1 b_2 + c_{22} b_2^2).$$ -/
theorem slQuadrature_ito_taylor_polynomial
    (c₀ c₁ c₂ c₁₁ c₁₂ c₂₂ v₁ v₂ b₁ b₂ D₁ D₂ dt : ℝ)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hdt : 0 ≤ dt) :
    let ϕ : ℝ × ℝ → ℝ := fun x ↦
      c₀ + c₁ * x.1 + c₂ * x.2 + c₁₁ * x.1 ^ 2 + c₁₂ * x.1 * x.2 + c₂₂ * x.2 ^ 2
    ∑ ℓ : Fin 9, slWeight ℓ * ϕ (slDiscreteChar v₁ v₂ b₁ b₂ D₁ D₂ dt ℓ) =
      ϕ (v₁, v₂) +
        dt * (b₁ * (c₁ + 2 * c₁₁ * v₁ + c₁₂ * v₂) +
              b₂ * (c₂ + c₁₂ * v₁ + 2 * c₂₂ * v₂) +
              D₁ * (2 * c₁₁) + D₂ * (2 * c₂₂)) +
        dt ^ 2 * (c₁₁ * b₁ ^ 2 + c₁₂ * b₁ * b₂ + c₂₂ * b₂ ^ 2) := by
  intro ϕ
  have hσ₁ : Real.sqrt (2 * dt * D₁) ^ 2 = 2 * dt * D₁ :=
    Real.sq_sqrt (by positivity)
  have hσ₂ : Real.sqrt (2 * dt * D₂) ^ 2 = 2 * dt * D₂ :=
    Real.sq_sqrt (by positivity)
  have hexp : ∀ ℓ : Fin 9,
      slWeight ℓ * ϕ (slDiscreteChar v₁ v₂ b₁ b₂ D₁ D₂ dt ℓ) =
        slWeight ℓ *
          (ϕ (v₁, v₂) + dt * (b₁ * (c₁ + 2 * c₁₁ * v₁ + c₁₂ * v₂) +
            b₂ * (c₂ + c₁₂ * v₁ + 2 * c₂₂ * v₂)) +
            dt ^ 2 * (c₁₁ * b₁ ^ 2 + c₁₂ * b₁ * b₂ + c₂₂ * b₂ ^ 2)) +
        Real.sqrt (2 * dt * D₁) * (c₁ + 2 * c₁₁ * (v₁ + dt * b₁) + c₁₂ * (v₂ + dt * b₂)) *
          (slWeight ℓ * (slDirection ℓ).1) +
        Real.sqrt (2 * dt * D₂) * (c₂ + 2 * c₂₂ * (v₂ + dt * b₂) + c₁₂ * (v₁ + dt * b₁)) *
          (slWeight ℓ * (slDirection ℓ).2) +
        c₁₁ * Real.sqrt (2 * dt * D₁) ^ 2 * (slWeight ℓ * (slDirection ℓ).1 ^ 2) +
        c₂₂ * Real.sqrt (2 * dt * D₂) ^ 2 * (slWeight ℓ * (slDirection ℓ).2 ^ 2) +
        c₁₂ * Real.sqrt (2 * dt * D₁) * Real.sqrt (2 * dt * D₂) *
          (slWeight ℓ * ((slDirection ℓ).1 * (slDirection ℓ).2)) := by
    intro ℓ
    simp only [ϕ, slDiscreteChar_apply]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_slWeight_eq_one, sum_slWeight_mul_e1_eq_zero, sum_slWeight_mul_e2_eq_zero,
    sum_slWeight_mul_e1_sq_eq_one, sum_slWeight_mul_e2_sq_eq_one, sum_slWeight_mul_e1_e2_eq_zero,
    hσ₁, hσ₂]
  ring

end StochasticCharacteristicStencil

section BoundaryReflection

/-- 1D orthogonal clamping onto the closed interval `[a, b]`. -/
@[expose] def clamp1D (a b z : ℝ) : ℝ :=
  max a (min b z)

lemma clamp1D_def (a b : ℝ) : clamp1D a b = fun z ↦ max a (min b z) := rfl

@[simp]
lemma clamp1D_apply (a b z : ℝ) : clamp1D a b z = max a (min b z) := rfl

/-- Orthogonal boundary projection $\pi^{\vec{n}}$ onto the rectangle
$[a_1, b_1] \times [a_2, b_2]$. -/
@[expose] def rectClamp2D (a₁ b₁ a₂ b₂ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (clamp1D a₁ b₁ y.1, clamp1D a₂ b₂ y.2)

lemma rectClamp2D_def (a₁ b₁ a₂ b₂ : ℝ) :
    rectClamp2D a₁ b₁ a₂ b₂ = fun y ↦ (clamp1D a₁ b₁ y.1, clamp1D a₂ b₂ y.2) := rfl

@[simp]
lemma rectClamp2D_apply (a₁ b₁ a₂ b₂ : ℝ) (y : ℝ × ℝ) :
    rectClamp2D a₁ b₁ a₂ b₂ y = (clamp1D a₁ b₁ y.1, clamp1D a₂ b₂ y.2) := rfl

/-- When `a ≤ b`, `clamp1D a b z` always lies in `[a, b]`. -/
theorem clamp1D_mem_Icc {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    clamp1D a b z ∈ Set.Icc a b := by
  simp only [clamp1D_apply, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff]
  exact ⟨Or.inl le_rfl, hab, Or.inl le_rfl⟩

/-- When `a₁ ≤ b₁` and `a₂ ≤ b₂`, `rectClamp2D` maps into `[a₁, b₁] × [a₂, b₂]`. -/
theorem rectClamp2D_mem_rect {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (y : ℝ × ℝ) :
    rectClamp2D a₁ b₁ a₂ b₂ y ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ :=
  ⟨clamp1D_mem_Icc hab₁ y.1, clamp1D_mem_Icc hab₂ y.2⟩

/-- `rectClamp2D` fixes points already inside `[a₁, b₁] × [a₂, b₂]`. -/
theorem rectClamp2D_eq_self_of_mem {a₁ b₁ a₂ b₂ : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :
    rectClamp2D a₁ b₁ a₂ b₂ y = y := by
  rcases hy with ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩
  simp only [rectClamp2D_apply, clamp1D_apply, min_eq_right hb₁, max_eq_right ha₁,
    min_eq_right hb₂, max_eq_right ha₂]

/-- Coordinatewise $\ell^\infty$ norm $\|u\|_\infty = \max(|u_1|, |u_2|)$ on $\mathbb{R}^2$. -/
@[expose] def linftyVecNorm (u : ℝ × ℝ) : ℝ :=
  max |u.1| |u.2|

lemma linftyVecNorm_def : linftyVecNorm = fun u : ℝ × ℝ ↦ max |u.1| |u.2| := rfl

@[simp]
lemma linftyVecNorm_apply (u : ℝ × ℝ) : linftyVecNorm u = max |u.1| |u.2| := rfl

/-- $\ell^\infty$ distance $\mathrm{dist}_\infty(y, [a_1, b_1] \times [a_2, b_2])$ from $y$ to its
orthogonal projection `rectClamp2D a₁ b₁ a₂ b₂ y`. -/
@[expose] def rectDistLinfty (a₁ b₁ a₂ b₂ : ℝ) (y : ℝ × ℝ) : ℝ :=
  linftyVecNorm (rectClamp2D a₁ b₁ a₂ b₂ y - y)

lemma rectDistLinfty_def (a₁ b₁ a₂ b₂ : ℝ) :
    rectDistLinfty a₁ b₁ a₂ b₂ = fun y ↦ linftyVecNorm (rectClamp2D a₁ b₁ a₂ b₂ y - y) := rfl

@[simp]
lemma rectDistLinfty_apply (a₁ b₁ a₂ b₂ : ℝ) (y : ℝ × ℝ) :
    rectDistLinfty a₁ b₁ a₂ b₂ y = linftyVecNorm (rectClamp2D a₁ b₁ a₂ b₂ y - y) := rfl

/-- 1D inward boundary reflection along the violated endpoint of `[a, b]` by distance `δ`. -/
@[expose] def reflectCoord1D (a b δ z : ℝ) : ℝ :=
  if z < a then a + δ else if b < z then b - δ else z

lemma reflectCoord1D_def (a b δ : ℝ) :
    reflectCoord1D a b δ = fun z ↦ if z < a then a + δ else if b < z then b - δ else z := rfl

@[simp]
lemma reflectCoord1D_apply (a b δ z : ℝ) :
    reflectCoord1D a b δ z = if z < a then a + δ else if b < z then b - δ else z := rfl

/-- Inward boundary-reflected discrete characteristic $\tilde{y}$ (`\eqref{eq:reflchar}`),
projecting each violated coordinate onto $\partial([a_1, b_1] \times [a_2, b_2])$ and shifting
inward along $-\vec{n}$ by $\overline{c}\sqrt{\Delta t}$. -/
@[expose] def reflectedChar2D (a₁ b₁ a₂ b₂ cBar dt : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let δ := cBar * Real.sqrt dt
  (reflectCoord1D a₁ b₁ δ y.1, reflectCoord1D a₂ b₂ δ y.2)

lemma reflectedChar2D_def (a₁ b₁ a₂ b₂ cBar dt : ℝ) :
    reflectedChar2D a₁ b₁ a₂ b₂ cBar dt = fun y ↦
      let δ := cBar * Real.sqrt dt
      (reflectCoord1D a₁ b₁ δ y.1, reflectCoord1D a₂ b₂ δ y.2) := rfl

@[simp]
lemma reflectedChar2D_apply (a₁ b₁ a₂ b₂ cBar dt : ℝ) (y : ℝ × ℝ) :
    reflectedChar2D a₁ b₁ a₂ b₂ cBar dt y =
      (reflectCoord1D a₁ b₁ (cBar * Real.sqrt dt) y.1,
       reflectCoord1D a₂ b₂ (cBar * Real.sqrt dt) y.2) := rfl

/-- When $y \in [a_1, b_1] \times [a_2, b_2]$, the reflected characteristic coincides with $y$. -/
theorem reflectedChar2D_eq_self_of_mem {a₁ b₁ a₂ b₂ cBar dt : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :
    reflectedChar2D a₁ b₁ a₂ b₂ cBar dt y = y := by
  rcases hy with ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩
  simp only [reflectedChar2D_apply, reflectCoord1D_apply, not_lt.mpr ha₁, not_lt.mpr hb₁,
    not_lt.mpr ha₂, not_lt.mpr hb₂, ↓reduceIte]

private lemma reflectCoord1D_mem_Icc {a b δ : ℝ} (hδ0 : 0 ≤ δ) (hδab : δ ≤ b - a) (z : ℝ) :
    reflectCoord1D a b δ z ∈ Set.Icc a b := by
  simp only [reflectCoord1D_apply, Set.mem_Icc]
  split_ifs with hlt hgt
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩

/-- Whenever $0 < \overline{c}\sqrt{\Delta t} \le \min(b_1 - a_1, b_2 - a_2)$, the reflected
characteristic $\tilde{y}$ stays inside $[a_1, b_1] \times [a_2, b_2]$. -/
theorem reflectedChar2D_mem_rect {a₁ b₁ a₂ b₂ cBar dt : ℝ}
    (hpos : 0 < cBar * Real.sqrt dt)
    (hle : cBar * Real.sqrt dt ≤ min (b₁ - a₁) (b₂ - a₂)) (y : ℝ × ℝ) :
    reflectedChar2D a₁ b₁ a₂ b₂ cBar dt y ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := by
  have h1 : cBar * Real.sqrt dt ≤ b₁ - a₁ := le_trans hle (min_le_left _ _)
  have h2 : cBar * Real.sqrt dt ≤ b₂ - a₂ := le_trans hle (min_le_right _ _)
  exact ⟨reflectCoord1D_mem_Icc hpos.le h1 y.1, reflectCoord1D_mem_Icc hpos.le h2 y.2⟩

private lemma abs_reflectCoord1D_sub_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (z : ℝ) :
    |reflectCoord1D a b δ z - z| ≤ |clamp1D a b z - z| + δ := by
  simp only [reflectCoord1D_apply, clamp1D_apply]
  split_ifs with hlt hgt
  · have hbz : z ≤ b := le_trans hlt.le hab
    rw [min_eq_right hbz, max_eq_left hlt.le, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_left hgt.le, max_eq_right hab, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · have haz : a ≤ z := le_of_not_gt hlt
    have hbz : z ≤ b := le_of_not_gt hgt
    rw [min_eq_right hbz, max_eq_right haz, sub_self, abs_zero]
    linarith

/-- Reflection displacement bound: $\|\tilde{y} - y\|_\infty \le \mathrm{dist}_\infty(y,
[a_1, b_1] \times [a_2, b_2]) + \overline{c}\sqrt{\Delta t}$. -/
theorem reflectedChar2D_dist_bound {a₁ b₁ a₂ b₂ cBar dt : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hc : 0 ≤ cBar) (y : ℝ × ℝ) :
    linftyVecNorm (reflectedChar2D a₁ b₁ a₂ b₂ cBar dt y - y) ≤
      rectDistLinfty a₁ b₁ a₂ b₂ y + cBar * Real.sqrt dt := by
  have hδ : 0 ≤ cBar * Real.sqrt dt := mul_nonneg hc (Real.sqrt_nonneg dt)
  have h1 : |reflectCoord1D a₁ b₁ (cBar * Real.sqrt dt) y.1 - y.1| ≤
      |clamp1D a₁ b₁ y.1 - y.1| + cBar * Real.sqrt dt :=
    abs_reflectCoord1D_sub_le hab₁ hδ y.1
  have h2 : |reflectCoord1D a₂ b₂ (cBar * Real.sqrt dt) y.2 - y.2| ≤
      |clamp1D a₂ b₂ y.2 - y.2| + cBar * Real.sqrt dt :=
    abs_reflectCoord1D_sub_le hab₂ hδ y.2
  simp only [linftyVecNorm_apply, rectDistLinfty_apply, reflectedChar2D_apply, rectClamp2D_apply,
    Prod.fst_sub, Prod.snd_sub, max_le_iff]
  have hm1 : |clamp1D a₁ b₁ y.1 - y.1| ≤
      max |clamp1D a₁ b₁ y.1 - y.1| |clamp1D a₂ b₂ y.2 - y.2| := le_max_left _ _
  have hm2 : |clamp1D a₂ b₂ y.2 - y.2| ≤
      max |clamp1D a₁ b₁ y.1 - y.1| |clamp1D a₂ b₂ y.2 - y.2| := le_max_right _ _
  exact ⟨by linarith, by linarith⟩

end BoundaryReflection

section BackwardSemiLagrangianScheme

/-- Reaction term $\mathcal{R}[f, \psi, \mathbf{u}](\mathbf{v}, t)$ in the backward
Hamilton–Jacobi–Bellman equation `\eqref{eq:hj}` (line 377). -/
@[expose] def hjReaction2D (Q₁ Q₂ : ℝ × ℝ → ℝ → ℝ) (vbar₁ vbar₂ γ : ℝ)
    (s₁ s₂ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) : ℝ :=
  Q₁ v t + Q₂ v t + (1 / 2) *
    ((v.1 - vbar₁) ^ 2 * s₁ v + (v.2 - vbar₂) ^ 2 * s₂ v +
      γ * ((u v t).1 ^ 2 + (u v t).2 ^ 2))

lemma hjReaction2D_def (Q₁ Q₂ : ℝ × ℝ → ℝ → ℝ) (vbar₁ vbar₂ γ : ℝ)
    (s₁ s₂ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ → ℝ × ℝ) :
    hjReaction2D Q₁ Q₂ vbar₁ vbar₂ γ s₁ s₂ u = fun v t ↦
      Q₁ v t + Q₂ v t + (1 / 2) *
        ((v.1 - vbar₁) ^ 2 * s₁ v + (v.2 - vbar₂) ^ 2 * s₂ v +
          γ * ((u v t).1 ^ 2 + (u v t).2 ^ 2)) := rfl

@[simp]
lemma hjReaction2D_apply (Q₁ Q₂ : ℝ × ℝ → ℝ → ℝ) (vbar₁ vbar₂ γ : ℝ)
    (s₁ s₂ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    hjReaction2D Q₁ Q₂ vbar₁ vbar₂ γ s₁ s₂ u v t =
      Q₁ v t + Q₂ v t + (1 / 2) *
        ((v.1 - vbar₁) ^ 2 * s₁ v + (v.2 - vbar₂) ^ 2 * s₂ v +
          γ * ((u v t).1 ^ 2 + (u v t).2 ^ 2)) := rfl

/-- Backward semi-Lagrangian time step `\eqref{eq:sl_hj}`:
$$\psi_{i,j}^n = \sum_{\ell=1}^9 \omega^\ell
  \left(\mathbb{I}^r[\pmb{\psi}^{n+1}](\tilde{y}_{i,j}^{n,\ell}) +
  \frac{\Delta t}{2} \mathbb{I}^r[\mathcal{R}^{n+1}](\tilde{y}_{i,j}^{n,\ell})\right) +
  \frac{\Delta t}{2} \mathcal{R}^n_{i,j}.$$ -/
@[expose] def semiLagrangianStep2D {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) (dt : ℝ)
    (ytilde : Fin N₁ → Fin N₂ → Fin 9 → ℝ × ℝ)
    (psiNext RNext RCurr : Fin N₁ → Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) : ℝ :=
  (∑ ℓ : Fin 9, slWeight ℓ *
    (interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ))) +
  (dt / 2) * RCurr i j

lemma semiLagrangianStep2D_def {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) (dt : ℝ)
    (ytilde : Fin N₁ → Fin N₂ → Fin 9 → ℝ × ℝ)
    (psiNext RNext RCurr : Fin N₁ → Fin N₂ → ℝ) :
    semiLagrangianStep2D interp dt ytilde psiNext RNext RCurr = fun i j ↦
      (∑ ℓ : Fin 9, slWeight ℓ *
        (interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ))) +
      (dt / 2) * RCurr i j := rfl

@[simp]
lemma semiLagrangianStep2D_apply {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    (interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂) (dt : ℝ)
    (ytilde : Fin N₁ → Fin N₂ → Fin 9 → ℝ × ℝ)
    (psiNext RNext RCurr : Fin N₁ → Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) :
    semiLagrangianStep2D interp dt ytilde psiNext RNext RCurr i j =
      (∑ ℓ : Fin 9, slWeight ℓ *
        (interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ))) +
      (dt / 2) * RCurr i j := rfl

/-- Terminal adjoint grid datum $\pmb{\psi}^{N_T} = \mathbf{0}$ from $\psi(\mathbf{v}, T) = 0$
(line 274). -/
@[expose] def terminalAdjointGrid2D (N₁ N₂ : ℕ) : Fin N₁ → Fin N₂ → ℝ :=
  fun _ _ ↦ 0

lemma terminalAdjointGrid2D_def (N₁ N₂ : ℕ) :
    terminalAdjointGrid2D N₁ N₂ = fun _ _ ↦ 0 := rfl

@[simp]
lemma terminalAdjointGrid2D_apply (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) :
    terminalAdjointGrid2D N₁ N₂ i j = 0 := rfl

/-- Smooth-domain-of-dependence compatibility parameter from Remark 3 (line 522):
$\frac{(\max \mathcal{D})^{1/3} \Delta t}{T^{2/3} \Delta x^{2/3}}$. -/
@[expose] def smoothDomainOfDependenceParam (Dmax dt T dx : ℝ) : ℝ :=
  Dmax ^ ((1 : ℝ) / 3) * dt / (T ^ ((2 : ℝ) / 3) * dx ^ ((2 : ℝ) / 3))

lemma smoothDomainOfDependenceParam_def :
    smoothDomainOfDependenceParam = fun Dmax dt T dx ↦
      Dmax ^ ((1 : ℝ) / 3) * dt / (T ^ ((2 : ℝ) / 3) * dx ^ ((2 : ℝ) / 3)) := rfl

@[simp]
lemma smoothDomainOfDependenceParam_apply (Dmax dt T dx : ℝ) :
    smoothDomainOfDependenceParam Dmax dt T dx =
      Dmax ^ ((1 : ℝ) / 3) * dt / (T ^ ((2 : ℝ) / 3) * dx ^ ((2 : ℝ) / 3)) := rfl

/-- The smooth-domain-of-dependence compatibility parameter is nonnegative whenever `0 ≤ Dmax`,
`0 ≤ dt`, `0 < T`, and `0 < dx`. -/
theorem smoothDomainOfDependenceParam_nonneg {Dmax dt T dx : ℝ}
    (hD : 0 ≤ Dmax) (hdt : 0 ≤ dt) (hT : 0 < T) (hdx : 0 < dx) :
    0 ≤ smoothDomainOfDependenceParam Dmax dt T dx := by
  simp only [smoothDomainOfDependenceParam_apply]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hD _) hdt)
    (mul_nonneg (Real.rpow_pos_of_pos hT _).le (Real.rpow_pos_of_pos hdx _).le)

/-- Discrete $L^\infty$ grid norm $\|\mathbf{g}\|_\infty = \max_{i,j} |g_{i,j}|$ on a nonempty
2D grid `Fin N₁ → Fin N₂ → ℝ`. -/
@[expose] def gridLInfNorm2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (g : Fin N₁ → Fin N₂ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N₁ × Fin N₂ ↦ |g p.1 p.2|

lemma gridLInfNorm2D_def {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] :
    gridLInfNorm2D (N₁ := N₁) (N₂ := N₂) = fun g ↦
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin N₁ × Fin N₂ ↦ |g p.1 p.2| := rfl

/-- Pointwise bound $|g_{i,j}| \le \|\mathbf{g}\|_\infty$. -/
theorem abs_apply_le_gridLInfNorm2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (g : Fin N₁ → Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) :
    |g i j| ≤ gridLInfNorm2D g :=
  Finset.le_sup' (f := fun p : Fin N₁ × Fin N₂ ↦ |g p.1 p.2|) (Finset.mem_univ (i, j))

/-- `gridLInfNorm2D` is nonnegative. -/
theorem gridLInfNorm2D_nonneg {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (g : Fin N₁ → Fin N₂ → ℝ) :
    0 ≤ gridLInfNorm2D g :=
  le_trans (abs_nonneg _)
    (abs_apply_le_gridLInfNorm2D g ⟨0, NeZero.pos N₁⟩ ⟨0, NeZero.pos N₂⟩)

/-- Characterization `gridLInfNorm2D g ≤ M ↔ ∀ i j, |g i j| ≤ M`. -/
theorem gridLInfNorm2D_le_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (g : Fin N₁ → Fin N₂ → ℝ) (M : ℝ) :
    gridLInfNorm2D g ≤ M ↔ ∀ i j, |g i j| ≤ M := by
  simp only [gridLInfNorm2D, Finset.sup'_le_iff, Finset.mem_univ, Prod.forall, forall_true_left]

/-- The terminal adjoint grid $\pmb{\psi}^{N_T} = \mathbf{0}$ has zero $L^\infty$ norm. -/
@[simp]
theorem gridLInfNorm2D_terminalAdjointGrid2D (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    gridLInfNorm2D (terminalAdjointGrid2D N₁ N₂) = 0 := by
  apply le_antisymm _ (gridLInfNorm2D_nonneg _)
  rw [gridLInfNorm2D_le_iff]
  intro i j
  simp

/-- Discrete $L^\infty$ stability of one backward semi-Lagrangian step `\eqref{eq:sl_hj}` when the
interpolation operator $\mathbb{I}^r$ is monotone and $\Delta t \ge 0$:
$$\|\pmb{\psi}^n\|_\infty \le \|\pmb{\psi}^{n+1}\|_\infty +
  \frac{\Delta t}{2}\bigl(\|\mathcal{R}^{n+1}\|_\infty + \|\mathcal{R}^n\|_\infty\bigr),$$
holding unconditionally without any parabolic CFL restriction. -/
theorem semiLagrangianStep2D_linfty_le {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂} (hmono : IsMonotoneInterp interp)
    {dt : ℝ} (hdt : 0 ≤ dt) (ytilde : Fin N₁ → Fin N₂ → Fin 9 → ℝ × ℝ)
    (psiNext RNext RCurr : Fin N₁ → Fin N₂ → ℝ) :
    gridLInfNorm2D (semiLagrangianStep2D interp dt ytilde psiNext RNext RCurr) ≤
      gridLInfNorm2D psiNext + (dt / 2) * (gridLInfNorm2D RNext + gridLInfNorm2D RCurr) := by
  rw [gridLInfNorm2D_le_iff]
  intro i j
  have hdt2 : 0 ≤ dt / 2 := div_nonneg hdt (by norm_num)
  have hpsi_eval : ∀ ℓ : Fin 9,
      |interp.eval psiNext (ytilde i j ℓ)| ≤ gridLInfNorm2D psiNext := fun ℓ ↦
    hmono.abs_eval_le (abs_apply_le_gridLInfNorm2D psiNext) (ytilde i j ℓ)
  have hRNext_eval : ∀ ℓ : Fin 9,
      |interp.eval RNext (ytilde i j ℓ)| ≤ gridLInfNorm2D RNext := fun ℓ ↦
    hmono.abs_eval_le (abs_apply_le_gridLInfNorm2D RNext) (ytilde i j ℓ)
  have hRCurr : |RCurr i j| ≤ gridLInfNorm2D RCurr := abs_apply_le_gridLInfNorm2D RCurr i j
  have hterm : ∀ ℓ : Fin 9,
      slWeight ℓ *
        |interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ)| ≤
      slWeight ℓ * (gridLInfNorm2D psiNext + (dt / 2) * gridLInfNorm2D RNext) := by
    intro ℓ
    refine mul_le_mul_of_nonneg_left ?_ (slWeight_nonneg ℓ)
    calc
      |interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ)|
          ≤ |interp.eval psiNext (ytilde i j ℓ)| + |(dt / 2) * interp.eval RNext (ytilde i j ℓ)| :=
        abs_add_le _ _
      _ = |interp.eval psiNext (ytilde i j ℓ)| + (dt / 2) * |interp.eval RNext (ytilde i j ℓ)| := by
        rw [abs_mul, abs_of_nonneg hdt2]
      _ ≤ gridLInfNorm2D psiNext + (dt / 2) * gridLInfNorm2D RNext :=
        add_le_add (hpsi_eval ℓ) (mul_le_mul_of_nonneg_left (hRNext_eval ℓ) hdt2)
  have hsum_bound :
      (∑ ℓ : Fin 9,
        slWeight ℓ *
          |interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ)|) ≤
      gridLInfNorm2D psiNext + (dt / 2) * gridLInfNorm2D RNext := by
    calc
      (∑ ℓ : Fin 9,
          slWeight ℓ *
            |interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ)|)
          ≤ ∑ ℓ : Fin 9, slWeight ℓ * (gridLInfNorm2D psiNext + (dt / 2) * gridLInfNorm2D RNext) :=
        Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
      _ = (∑ ℓ : Fin 9, slWeight ℓ) *
            (gridLInfNorm2D psiNext + (dt / 2) * gridLInfNorm2D RNext) := by
        rw [Finset.sum_mul]
      _ = gridLInfNorm2D psiNext + (dt / 2) * gridLInfNorm2D RNext := by
        rw [sum_slWeight_eq_one, one_mul]
  have hrcurr_bound : (dt / 2) * |RCurr i j| ≤ (dt / 2) * gridLInfNorm2D RCurr :=
    mul_le_mul_of_nonneg_left hRCurr hdt2
  calc
    |semiLagrangianStep2D interp dt ytilde psiNext RNext RCurr i j|
        ≤ |∑ ℓ : Fin 9, slWeight ℓ *
            (interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ))| +
          |(dt / 2) * RCurr i j| := by
      simp only [semiLagrangianStep2D_apply]
      exact abs_add_le _ _
    _ ≤ (∑ ℓ : Fin 9,
          |slWeight ℓ *
            (interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ))|) +
          (dt / 2) * |RCurr i j| := by
      rw [abs_mul, abs_of_nonneg hdt2]
      linarith [Finset.abs_sum_le_sum_abs
        (fun ℓ : Fin 9 ↦ slWeight ℓ *
          (interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ)))
        Finset.univ]
    _ = (∑ ℓ : Fin 9,
          slWeight ℓ *
            |interp.eval psiNext (ytilde i j ℓ) + (dt / 2) * interp.eval RNext (ytilde i j ℓ)|) +
          (dt / 2) * |RCurr i j| := by
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (slWeight_nonneg ℓ)]
    _ ≤ gridLInfNorm2D psiNext + (dt / 2) * (gridLInfNorm2D RNext + gridLInfNorm2D RCurr) := by
      linarith

/-- Multi-step backward $L^\infty$ bound over $k$ backward steps starting from the terminal
condition $\pmb{\psi}^0_{\mathrm{back}} = \mathbf{0}$ when $\|\mathcal{R}^m\|_\infty \le M_R$. -/
theorem semiLagrangianBackward_linfty_iterate_le {a₁ a₂ dv₁ dv₂ : ℝ} {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] {interp : GridInterp2D a₁ a₂ dv₁ dv₂ N₁ N₂}
    (hmono : IsMonotoneInterp interp) {dt M_R : ℝ} (hdt : 0 ≤ dt)
    (ytilde : ℕ → Fin N₁ → Fin N₂ → Fin 9 → ℝ × ℝ)
    (R : ℕ → Fin N₁ → Fin N₂ → ℝ) (hR : ∀ m, gridLInfNorm2D (R m) ≤ M_R)
    (psi : ℕ → Fin N₁ → Fin N₂ → ℝ)
    (hinit : psi 0 = terminalAdjointGrid2D N₁ N₂)
    (hstep : ∀ k, psi (k + 1) = semiLagrangianStep2D interp dt (ytilde k) (psi k) (R k) (R (k + 1)))
    (k : ℕ) :
    gridLInfNorm2D (psi k) ≤ (k : ℝ) * dt * M_R := by
  induction k with
  | zero =>
    rw [hinit, gridLInfNorm2D_terminalAdjointGrid2D]
    simp
  | succ k ih =>
    rw [hstep k]
    have h1 := semiLagrangianStep2D_linfty_le hmono hdt (ytilde k) (psi k) (R k) (R (k + 1))
    have hRk := hR k
    have hRk1 := hR (k + 1)
    have hdt2 : 0 ≤ dt / 2 := div_nonneg hdt (by norm_num)
    have hsum : (dt / 2) * (gridLInfNorm2D (R k) + gridLInfNorm2D (R (k + 1))) ≤ dt * M_R := by
      calc
        (dt / 2) * (gridLInfNorm2D (R k) + gridLInfNorm2D (R (k + 1)))
            ≤ (dt / 2) * (M_R + M_R) := mul_le_mul_of_nonneg_left (add_le_add hRk hRk1) hdt2
        _ = dt * M_R := by ring
    calc
      gridLInfNorm2D (semiLagrangianStep2D interp dt (ytilde k) (psi k) (R k) (R (k + 1)))
          ≤ gridLInfNorm2D (psi k) +
              (dt / 2) * (gridLInfNorm2D (R k) + gridLInfNorm2D (R (k + 1))) := h1
      _ ≤ (k : ℝ) * dt * M_R + dt * M_R := add_le_add ih hsum
      _ = ((k + 1 : ℕ) : ℝ) * dt * M_R := by
        rw [Nat.cast_add, Nat.cast_one]
        ring

end BackwardSemiLagrangianScheme

end Papers.arxiv_2503_09848
