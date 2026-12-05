module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.ConservativeAndAdaptive
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Appendix B SBP Upwind Schemes and Section 4.4 Vlasov--Poisson Discretization

Formalization of Appendix B (`\label{sec:A2}`, spatial periodic and velocity SBP(2,1) upwind
operators) and Section 4.4 (1D1V Vlasov--Poisson two-stream instability, window function,
semi-discrete advection, boundary flux, and conservative RK-BUG mass/momentum conservation) of
*High-order BUG dynamical low-rank integrators based on explicit Runge--Kutta methods*
(`arXiv:2502.07040v7`).

## Main definitions

- Spatial periodic SBP upwind operators: `sbpPeriodicUpwindPlus`, `sbpPeriodicUpwindMinus`,
  `sbpPeriodicWeight`.
- Velocity SBP(2,1) upwind operators: `sbpUpwindQPlus`, `sbpUpwindQMinus`, `sbpUpwindBoundary`,
  `sbpUpwindWeightVec`, `sbpUpwindWeight`, `sbpUpwindDPlus`, `sbpUpwindDMinus`.
- Section 4.4 Vlasov--Poisson discretization: `vlasovSmoothWindow`, `vlasovTwoStreamInit`,
  `vlasovGridPt`, `vlasovConsMatrix`, `vlasovAdvectionRHS`, `vlasovTotalMass`,
  `vlasovTotalMomentum`.

## Main results

- `sbpPeriodic_sbp_eq`, `sbpPeriodicUpwindPlus_mulVec_one`,
  `sbpPeriodicUpwindMinus_mulVec_one`, `sbpPeriodic_sum_mulVec_eq_zero`.
- `sbpUpwind_sbp_eq`, `sbpUpwindDPlus_mulVec_one`, `sbpUpwindDMinus_mulVec_one`,
  `sbpUpwind_discrete_ibp`, `sbpUpwind_sum_mulVec_eq_boundary`.
- `vlasovAdvectionRHS_mass_rate_eq_boundary`,
  `vlasovAdvectionRHS_mass_rate_eq_zero_of_boundary_zero`, `vlasov_consRkBug_mass_conservation`,
  `vlasov_consRkBug_momentum_conservation`, `rank_vlasovConsMatrix_eq_two`, and
  `vlasov_consRkBug_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2502.07040v7`):
  - Appendix B (`\label{sec:A2}`, lines 1660--1720): spatial and velocity SBP upwind operators.
  - Section 4.4 (lines 1444--1554): Vlasov--Poisson two-stream data, window `w(v)`, basis
    `W = H_v [1, v]`, and conservative RK-BUG discrete conservation.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2502_07040

open NumericalAnalysis.SummationByParts

/-! ### 1. Sum Helpers for Sparse `Fin n` Stencil Sums -/

private lemma sum_fin_val_eq {n : ℕ} (a : ℕ) (ha : a < n) (c : ℝ) :
    ∑ j : Fin n, (if j.1 = a then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro j _ hj; simp [show j.1 ≠ a from fun h ↦ hj (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_fin_ite2 {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) (c₁ c₂ : ℝ) :
    ∑ j : Fin n, (if j.1 = a then c₁ else if j.1 = b then c₂ else 0) = c₁ + c₂ := by
  have hfn : (fun j : Fin n ↦ if j.1 = a then c₁ else if j.1 = b then c₂ else 0) =
      fun j : Fin n ↦ (if j.1 = a then c₁ else 0) + (if j.1 = b then c₂ else 0) := by
    ext j; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hab | simp
  rw [hfn, Finset.sum_add_distrib, sum_fin_val_eq a ha, sum_fin_val_eq b hb]

private lemma sum_fin_ite3 {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (c₁ c₂ c₃ : ℝ) :
    ∑ j : Fin n, (if j.1 = a then c₁ else if j.1 = b then c₂
      else if j.1 = c then c₃ else 0) = c₁ + c₂ + c₃ := by
  have hfn : (fun j : Fin n ↦ if j.1 = a then c₁ else if j.1 = b then c₂
      else if j.1 = c then c₃ else 0) = fun j : Fin n ↦ (if j.1 = a then c₁ else 0) +
        (if j.1 = b then c₂ else if j.1 = c then c₃ else 0) := by
    ext j; split_ifs with h1 h2 h3 <;>
      first | exact absurd (h1.symm.trans h2) hab | exact absurd (h1.symm.trans h3) hac | simp
  rw [hfn, Finset.sum_add_distrib, sum_fin_val_eq a ha, sum_fin_ite2 hb hc hbc, add_assoc]

private lemma sum_fin_ite4 {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (c₁ c₂ c₃ c₄ : ℝ) :
    ∑ j : Fin n, (if j.1 = a then c₁ else if j.1 = b then c₂
      else if j.1 = c then c₃ else if j.1 = d then c₄ else 0) = c₁ + c₂ + c₃ + c₄ := by
  have hfn : (fun j : Fin n ↦ if j.1 = a then c₁ else if j.1 = b then c₂
      else if j.1 = c then c₃ else if j.1 = d then c₄ else 0) =
      fun j : Fin n ↦ (if j.1 = a then c₁ else 0) +
        (if j.1 = b then c₂ else if j.1 = c then c₃ else if j.1 = d then c₄ else 0) := by
    ext j; by_cases h1 : j.1 = a
    · simp [h1, hab, hac, had]
    · simp [h1]
  rw [hfn, Finset.sum_add_distrib, sum_fin_val_eq a ha, sum_fin_ite3 hb hc hd hbc hbd hcd]
  ring

/-! ### 2. Appendix B: Spatial Periodic Second-Order SBP Upwind Operators -/

section SpatialPeriodicSBP

/-- Spatial periodic second-order forward-biased SBP upwind differentiation matrix
`D_x^+ = (2 Δx)⁻¹ circ(-3, 4, -1, 0, ..., 0)` (`main.tex:1672-1680`). -/
noncomputable def sbpPeriodicUpwindPlus (dx : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 * dx)⁻¹ • Matrix.of fun i j : Fin n ↦
    if j.1 = i.1 then -3
    else if j.1 = (i.1 + 1) % n then 4
    else if j.1 = (i.1 + 2) % n then -1
    else 0

/-- Spatial periodic second-order backward-biased SBP upwind differentiation matrix
`D_x^- = -(D_x^+)ᵀ` (`main.tex:1682`). -/
noncomputable def sbpPeriodicUpwindMinus (dx : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -(sbpPeriodicUpwindPlus dx n)ᵀ

/-- Spatial periodic diagonal SBP norm matrix `H_x = Δx I` (`main.tex:1688`). -/
def sbpPeriodicWeight (dx : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  dx • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem sbpPeriodicUpwindPlus_apply (dx : ℝ) (n : ℕ) (i j : Fin n) :
    sbpPeriodicUpwindPlus dx n i j = (2 * dx)⁻¹ *
      (if j.1 = i.1 then -3 else if j.1 = (i.1 + 1) % n then 4
        else if j.1 = (i.1 + 2) % n then -1 else 0) := by
  simp [sbpPeriodicUpwindPlus]

theorem sbpPeriodicUpwindMinus_apply (dx : ℝ) (n : ℕ) (i j : Fin n) :
    sbpPeriodicUpwindMinus dx n i j = -sbpPeriodicUpwindPlus dx n j i := by
  simp [sbpPeriodicUpwindMinus]

theorem sbpPeriodicWeight_apply (dx : ℝ) (n : ℕ) (i j : Fin n) :
    sbpPeriodicWeight dx n i j = if i = j then dx else 0 := by
  simp [sbpPeriodicWeight, Matrix.one_apply]

theorem sbpPeriodicWeight_mulVec (dx : ℝ) (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (sbpPeriodicWeight dx n *ᵥ u) i = dx * u i := by
  simp [sbpPeriodicWeight, Matrix.smul_mulVec]

/-- Spatial periodic SBP identity `H_x D_x^+ + (H_x D_x^-)ᵀ = 0` (`main.tex:1686`). -/
theorem sbpPeriodic_sbp_eq (dx : ℝ) (n : ℕ) :
    sbpPeriodicWeight dx n * sbpPeriodicUpwindPlus dx n +
      (sbpPeriodicWeight dx n * sbpPeriodicUpwindMinus dx n)ᵀ = 0 := by
  rw [sbpPeriodicWeight, sbpPeriodicUpwindMinus, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_neg,
    Matrix.transpose_transpose, smul_neg, add_neg_cancel]

private lemma mod_succ_eq_ite {n a k : ℕ} (ha : a < n) (hk : k ≤ n) :
    (a + k) % n = if a + k < n then a + k else a + k - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma cyclic_shift_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (k : ℕ) (hk : k ≤ 2) :
    j.1 = (i.1 + k) % n ↔ i.1 = (j.1 + (n - k)) % n := by
  rw [mod_succ_eq_ite i.2 (by omega), mod_succ_eq_ite j.2 (by omega)]; split_ifs <;> omega

/-- Exactness of `D_x^+` on constants: `D_x^+ 1 = 0` for `n ≥ 3`. -/
theorem sbpPeriodicUpwindPlus_mulVec_one {dx : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    sbpPeriodicUpwindPlus dx n *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; have hi := i.2
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, sbpPeriodicUpwindPlus_apply,
    ← Finset.mul_sum]
  rw [sum_fin_ite3 hi (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (by rw [mod_succ_eq_ite hi (by omega)]; split_ifs <;> omega)
    (by rw [mod_succ_eq_ite hi (by omega)]; split_ifs <;> omega)
    (by rw [mod_succ_eq_ite hi (by omega), mod_succ_eq_ite hi (by omega)]; split_ifs <;> omega)]
  ring

/-- Column-sum vanishing of `D_x^+`: `∑ i, D_x^+ i j = 0` for `n ≥ 3`. -/
theorem sbpPeriodicUpwindPlus_col_sum {dx : ℝ} {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∑ i : Fin n, sbpPeriodicUpwindPlus dx n i j = 0 := by
  have hj := j.2
  have hfn : (fun i : Fin n ↦ sbpPeriodicUpwindPlus dx n i j) =
      fun i : Fin n ↦ (2 * dx)⁻¹ *
        (if i.1 = j.1 then -3 else if i.1 = (j.1 + (n - 1)) % n then 4
          else if i.1 = (j.1 + (n - 2)) % n then -1 else 0) := by
    ext i; rw [sbpPeriodicUpwindPlus_apply]
    simp_rw [eq_comm (a := j.1) (b := i.1),
      cyclic_shift_iff hn i j 1 (by omega), cyclic_shift_iff hn i j 2 (by omega)]
  rw [hfn, ← Finset.mul_sum]
  rw [sum_fin_ite3 hj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (by rw [mod_succ_eq_ite hj (by omega)]; split_ifs <;> omega)
    (by rw [mod_succ_eq_ite hj (by omega)]; split_ifs <;> omega)
    (by rw [mod_succ_eq_ite hj (by omega), mod_succ_eq_ite hj (by omega)]; split_ifs <;> omega)]
  ring

/-- Exactness of `D_x^-` on constants: `D_x^- 1 = 0` for `n ≥ 3`. -/
theorem sbpPeriodicUpwindMinus_mulVec_one {dx : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    sbpPeriodicUpwindMinus dx n *ᵥ (fun _ ↦ 1) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, sbpPeriodicUpwindMinus_apply,
    Finset.sum_neg_distrib, sbpPeriodicUpwindPlus_col_sum hn j, neg_zero]

/-- Discrete periodic integration by parts:
`uᵀ (H_x D_x^+ v) + (D_x^- u)ᵀ (H_x v) = 0`. -/
theorem sbpPeriodic_discrete_ibp (dx : ℝ) (n : ℕ) (u v : Fin n → ℝ) :
    u ⬝ᵥ (sbpPeriodicWeight dx n *ᵥ (sbpPeriodicUpwindPlus dx n *ᵥ v)) +
      (sbpPeriodicUpwindMinus dx n *ᵥ u) ⬝ᵥ (sbpPeriodicWeight dx n *ᵥ v) = 0 := by
  have hsymm : (sbpPeriodicWeight dx n)ᵀ = sbpPeriodicWeight dx n := by
    rw [sbpPeriodicWeight, Matrix.transpose_smul, Matrix.transpose_one]
  calc u ⬝ᵥ (sbpPeriodicWeight dx n *ᵥ (sbpPeriodicUpwindPlus dx n *ᵥ v)) +
        (sbpPeriodicUpwindMinus dx n *ᵥ u) ⬝ᵥ (sbpPeriodicWeight dx n *ᵥ v)
      = u ⬝ᵥ ((sbpPeriodicWeight dx n * sbpPeriodicUpwindPlus dx n +
          (sbpPeriodicWeight dx n * sbpPeriodicUpwindMinus dx n)ᵀ) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose (sbpPeriodicUpwindMinus dx n) u,
          ← Matrix.dotProduct_mulVec, Matrix.transpose_mul, hsymm, Matrix.mulVec_mulVec,
          Matrix.add_mulVec, dotProduct_add]
    _ = 0 := by rw [sbpPeriodic_sbp_eq, Matrix.zero_mulVec, dotProduct_zero]

/-- Periodic weighted sum of `D_x^+ u` vanishes for `n ≥ 3`. -/
theorem sbpPeriodic_sum_mulVec_plus_eq_zero {dx : ℝ} {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    ∑ i : Fin n, (sbpPeriodicWeight dx n *ᵥ (sbpPeriodicUpwindPlus dx n *ᵥ u)) i = 0 := by
  simp_rw [sbpPeriodicWeight_mulVec, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sbpPeriodicUpwindPlus_col_sum hn, zero_mul, Finset.sum_const_zero,
    mul_zero]

/-- Periodic weighted sum of `D_x^- u` vanishes for `n ≥ 3`. -/
theorem sbpPeriodic_sum_mulVec_minus_eq_zero {dx : ℝ} {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    ∑ i : Fin n, (sbpPeriodicWeight dx n *ᵥ (sbpPeriodicUpwindMinus dx n *ᵥ u)) i = 0 := by
  simp_rw [sbpPeriodicWeight_mulVec, ← Finset.mul_sum, Matrix.mulVec, dotProduct,
    sbpPeriodicUpwindMinus_apply]
  rw [Finset.sum_comm]
  have hrow : ∀ j : Fin n, ∑ i : Fin n, -sbpPeriodicUpwindPlus dx n j i = 0 := fun j ↦ by
    have := congr_fun (sbpPeriodicUpwindPlus_mulVec_one (dx := dx) hn) j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using this
  simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero, mul_zero]

/-- Combined periodic conservation of weighted sums for both `D_x^+` and `D_x^-` (`n ≥ 3`). -/
theorem sbpPeriodic_sum_mulVec_eq_zero {dx : ℝ} {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    (∑ i : Fin n, (sbpPeriodicWeight dx n *ᵥ (sbpPeriodicUpwindPlus dx n *ᵥ u)) i = 0) ∧
      (∑ i : Fin n, (sbpPeriodicWeight dx n *ᵥ (sbpPeriodicUpwindMinus dx n *ᵥ u)) i = 0) :=
  ⟨sbpPeriodic_sum_mulVec_plus_eq_zero hn u, sbpPeriodic_sum_mulVec_minus_eq_zero hn u⟩

end SpatialPeriodicSBP

/-! ### 3. Appendix B: Velocity SBP(2,1) Upwind Operators -/

section VelocityUpwindSBP

/-- Velocity SBP(2,1) forward stiffness matrix `Q_v^+` (`main.tex:1690-1700`). -/
noncomputable def sbpUpwindQPlus (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun i j : Fin n ↦
    if i.1 = 0 then
      if j.1 = 0 then -1 else if j.1 = 1 then 5 else if j.1 = 2 then -2 else 0
    else if i.1 = 1 then
      if j.1 = 0 then -1 else if j.1 = 1 then -5 else if j.1 = 2 then 8
      else if j.1 = 3 then -2 else 0
    else if i.1 = n - 2 then
      if j.1 = n - 2 then -5 else if j.1 = n - 1 then 5 else 0
    else if i.1 = n - 1 then
      if j.1 = n - 2 then -1 else if j.1 = n - 1 then -1 else 0
    else
      if j.1 = i.1 then -6 else if j.1 = i.1 + 1 then 8 else if j.1 = i.1 + 2 then -2 else 0

/-- Velocity SBP(2,1) backward stiffness matrix `Q_v^- = -(Q_v^+)ᵀ` (`main.tex:1702`). -/
noncomputable def sbpUpwindQMinus (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -(sbpUpwindQPlus n)ᵀ

/-- Velocity SBP boundary operator `B_v = Rᵀ B R = diag(-1, 0, ..., 0, 1)` reusing
`NumericalAnalysis.SummationByParts.sbpBoundaryOp` (`main.tex:1714`). -/
def sbpUpwindBoundary (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  sbpBoundaryOp n

theorem sbpUpwindBoundary_eq_diagonal {n : ℕ} (hn : 2 ≤ n) :
    sbpUpwindBoundary n =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 then -1 else if i.1 = n - 1 then 1 else 0) :=
  sbpBoundaryOp_eq_diagonal hn

/-- Diagonal quadrature weight vector `Δv · (1/4, 5/4, 1, ..., 1, 5/4, 1/4)`
(`main.tex:1712`). -/
noncomputable def sbpUpwindWeightVec (dv : ℝ) (n : ℕ) : Fin n → ℝ := fun i ↦
  dv *
    if i.1 = 0 ∨ i.1 = n - 1 then 1 / 4
    else if i.1 = 1 ∨ i.1 = n - 2 then 5 / 4
    else 1

/-- Velocity SBP(2,1) diagonal norm matrix `H_v = diag(sbpUpwindWeightVec dv n)`
(`main.tex:1712`). -/
noncomputable def sbpUpwindWeight (dv : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (sbpUpwindWeightVec dv n)

/-- Velocity SBP(2,1) forward upwind differentiation matrix
`D_v^+ = H_v⁻¹ (Q_v^+ + (1/2) B_v)` (`main.tex:1706`). -/
noncomputable def sbpUpwindDPlus (dv : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (sbpUpwindWeightVec dv n i)⁻¹) *
    (sbpUpwindQPlus n + (1 / 2 : ℝ) • sbpUpwindBoundary n)

/-- Velocity SBP(2,1) backward upwind differentiation matrix
`D_v^- = H_v⁻¹ (Q_v^- + (1/2) B_v)` (`main.tex:1708`). -/
noncomputable def sbpUpwindDMinus (dv : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (sbpUpwindWeightVec dv n i)⁻¹) *
    (sbpUpwindQMinus n + (1 / 2 : ℝ) • sbpUpwindBoundary n)

theorem sbpUpwindWeightVec_ne_zero {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) (i : Fin n) :
    sbpUpwindWeightVec dv n i ≠ 0 := by
  dsimp only [sbpUpwindWeightVec]; split_ifs <;> positivity

theorem sbpUpwindWeight_mul_inv {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    sbpUpwindWeight dv n * Matrix.diagonal (fun i ↦ (sbpUpwindWeightVec dv n i)⁻¹) = 1 := by
  rw [sbpUpwindWeight, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact mul_inv_cancel₀ (sbpUpwindWeightVec_ne_zero hdv n i)

theorem sbpUpwindWeight_inv {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    (sbpUpwindWeight dv n)⁻¹ = Matrix.diagonal (fun i ↦ (sbpUpwindWeightVec dv n i)⁻¹) :=
  Matrix.inv_eq_right_inv (sbpUpwindWeight_mul_inv hdv n)

theorem sbpUpwindDPlus_eq_inv_mul {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    sbpUpwindDPlus dv n =
      (sbpUpwindWeight dv n)⁻¹ * (sbpUpwindQPlus n + (1 / 2 : ℝ) • sbpUpwindBoundary n) := by
  rw [sbpUpwindDPlus, sbpUpwindWeight_inv hdv n]

theorem sbpUpwindDMinus_eq_inv_mul {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    sbpUpwindDMinus dv n =
      (sbpUpwindWeight dv n)⁻¹ * (sbpUpwindQMinus n + (1 / 2 : ℝ) • sbpUpwindBoundary n) := by
  rw [sbpUpwindDMinus, sbpUpwindWeight_inv hdv n]

theorem sbpUpwindWeight_mul_DPlus {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    sbpUpwindWeight dv n * sbpUpwindDPlus dv n =
      sbpUpwindQPlus n + (1 / 2 : ℝ) • sbpUpwindBoundary n := by
  rw [sbpUpwindDPlus, ← Matrix.mul_assoc, sbpUpwindWeight_mul_inv hdv n, Matrix.one_mul]

theorem sbpUpwindWeight_mul_DMinus {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    sbpUpwindWeight dv n * sbpUpwindDMinus dv n =
      sbpUpwindQMinus n + (1 / 2 : ℝ) • sbpUpwindBoundary n := by
  rw [sbpUpwindDMinus, ← Matrix.mul_assoc, sbpUpwindWeight_mul_inv hdv n, Matrix.one_mul]

private lemma sbpUpwindBoundary_transpose (n : ℕ) :
    (sbpUpwindBoundary n)ᵀ = sbpUpwindBoundary n := by
  rw [sbpUpwindBoundary, sbpBoundaryOp_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, boundaryMatrix_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Velocity SBP(2,1) summation-by-parts identity `H_v D_v^+ + (H_v D_v^-)ᵀ = B_v`
(`main.tex:1718`). -/
theorem sbpUpwind_sbp_eq {dv : ℝ} (hdv : dv ≠ 0) (n : ℕ) :
    sbpUpwindWeight dv n * sbpUpwindDPlus dv n +
      (sbpUpwindWeight dv n * sbpUpwindDMinus dv n)ᵀ = sbpUpwindBoundary n := by
  rw [sbpUpwindWeight_mul_DPlus hdv n, sbpUpwindWeight_mul_DMinus hdv n,
    sbpUpwindQMinus, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_smul, sbpUpwindBoundary_transpose, add_assoc,
    add_left_comm ((1 / 2 : ℝ) • sbpUpwindBoundary n) (-sbpUpwindQPlus n),
    ← two_smul ℝ ((1 / 2 : ℝ) • sbpUpwindBoundary n), smul_smul]
  norm_num

private lemma sbpUpwindQPlus_row_sum {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    ∑ j : Fin n, sbpUpwindQPlus n i j =
      if i.1 = 0 then 1 / 2 else if i.1 = n - 1 then -(1 / 2) else 0 := by
  simp only [sbpUpwindQPlus, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]
    rw [sum_fin_ite3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; norm_num
  · by_cases hi1 : i.1 = 1
    · simp only [hi1, one_ne_zero, show (1 : ℕ) ≠ n - 1 by omega, ↓reduceIte]
      rw [sum_fin_ite4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; norm_num
    · by_cases hi2 : i.1 = n - 2
      · simp only [hi2, show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
          show n - 2 ≠ n - 1 by omega, ↓reduceIte]
        rw [sum_fin_ite2 (by omega) (by omega) (by omega)]; norm_num
      · by_cases hi3 : i.1 = n - 1
        · simp only [hi3, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
            show n - 1 ≠ n - 2 by omega, ↓reduceIte]
          rw [sum_fin_ite2 (by omega) (by omega) (by omega)]; norm_num
        · simp only [hi0, hi1, hi2, hi3, ↓reduceIte]
          rw [sum_fin_ite3 i.2 (by omega) (by omega) (by omega) (by omega) (by omega)]; norm_num

private lemma sbpUpwindQPlus_col_eq {n : ℕ} {j : Fin n} (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, 4 * sbpUpwindQPlus n i j = f i) :
    ∑ i : Fin n, sbpUpwindQPlus n i j = (1 / 4 : ℝ) * ∑ i : Fin n, f i := by
  calc ∑ i : Fin n, sbpUpwindQPlus n i j
      = ∑ i : Fin n, (1 / 4 : ℝ) * f i := Finset.sum_congr rfl fun i _ ↦ by rw [← hf i]; ring
    _ = (1 / 4 : ℝ) * ∑ i : Fin n, f i := (Finset.mul_sum _ _ _).symm

private lemma sbpUpwindQPlus_col_sum {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    ∑ i : Fin n, sbpUpwindQPlus n i j =
      if j.1 = 0 then -(1 / 2) else if j.1 = n - 1 then 1 / 2 else 0 := by
  have hj := j.2
  by_cases hj0 : j.1 = 0
  · rw [sbpUpwindQPlus_col_eq (fun i : Fin n ↦ if i.1 = 0 then -1 else if i.1 = 1 then -1 else 0)
      fun i ↦ by have hi := i.2; dsimp only [sbpUpwindQPlus, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; split_ifs <;> first | (norm_num; done) | omega]
    rw [sum_fin_ite2 (by omega) (by omega) (by omega), hj0]; norm_num
  · by_cases hj1 : j.1 = 1
    · rw [sbpUpwindQPlus_col_eq (fun i : Fin n ↦ if i.1 = 0 then 5 else if i.1 = 1 then -5 else 0)
        fun i ↦ by have hi := i.2; dsimp only [sbpUpwindQPlus, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]; split_ifs <;> first | (norm_num; done) | omega]
      rw [sum_fin_ite2 (by omega) (by omega) (by omega)]
      simp only [hj1, one_ne_zero, show (1 : ℕ) ≠ n - 1 by omega, ↓reduceIte]; norm_num
    · by_cases hj2 : j.1 = n - 2
      · rw [sbpUpwindQPlus_col_eq (fun i : Fin n ↦ if i.1 = n - 4 then -2
            else if i.1 = n - 3 then 8 else if i.1 = n - 2 then -5
            else if i.1 = n - 1 then -1 else 0) fun i ↦ by
          have hi := i.2; dsimp only [sbpUpwindQPlus, Matrix.smul_apply, Matrix.of_apply,
            smul_eq_mul]; split_ifs <;> first | (norm_num; done) | omega]
        rw [sum_fin_ite4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        simp only [hj2, show n - 2 ≠ 0 by omega, show n - 2 ≠ n - 1 by omega, ↓reduceIte]; norm_num
      · by_cases hj3 : j.1 = n - 1
        · rw [sbpUpwindQPlus_col_eq (fun i : Fin n ↦ if i.1 = n - 3 then -2
              else if i.1 = n - 2 then 5 else if i.1 = n - 1 then -1 else 0) fun i ↦ by
            have hi := i.2; dsimp only [sbpUpwindQPlus, Matrix.smul_apply, Matrix.of_apply,
              smul_eq_mul]; split_ifs <;> first | (norm_num; done) | omega]
          rw [sum_fin_ite3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          simp only [hj3, show n - 1 ≠ 0 by omega, ↓reduceIte]; norm_num
        · rw [sbpUpwindQPlus_col_eq (fun i : Fin n ↦ if i.1 = j.1 - 2 then -2
              else if i.1 = j.1 - 1 then 8 else if i.1 = j.1 then -6 else 0) fun i ↦ by
            have hi := i.2; dsimp only [sbpUpwindQPlus, Matrix.smul_apply, Matrix.of_apply,
              smul_eq_mul]; split_ifs <;> first | (norm_num; done) | omega]
          rw [sum_fin_ite3 (by omega) (by omega) hj (by omega) (by omega) (by omega)]
          simp only [hj0, hj3, ↓reduceIte]; norm_num

private lemma sbpUpwindBoundary_row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, sbpUpwindBoundary n i j =
      if i.1 = 0 then -1 else if i.1 = n - 1 then 1 else 0 := by
  rw [sbpUpwindBoundary_eq_diagonal hn]; simp [Matrix.diagonal_apply]

/-- Exactness of `D_v^+` on constants: `D_v^+ 1 = 0` for `n ≥ 5`. -/
theorem sbpUpwindDPlus_mulVec_one (dv : ℝ) {n : ℕ} (hn : 5 ≤ n) :
    sbpUpwindDPlus dv n *ᵥ (fun _ ↦ 1) = 0 := by
  rw [sbpUpwindDPlus, ← Matrix.mulVec_mulVec]
  suffices h : (sbpUpwindQPlus n + (1 / 2 : ℝ) • sbpUpwindBoundary n) *ᵥ (fun _ ↦ 1) = 0 by
    rw [h, Matrix.mulVec_zero]
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.zero_apply]
  rw [sbpUpwindQPlus_row_sum hn i, sbpUpwindBoundary_row_sum (by omega) i]; split_ifs <;> norm_num

/-- Exactness of `D_v^-` on constants: `D_v^- 1 = 0` for `n ≥ 5`. -/
theorem sbpUpwindDMinus_mulVec_one (dv : ℝ) {n : ℕ} (hn : 5 ≤ n) :
    sbpUpwindDMinus dv n *ᵥ (fun _ ↦ 1) = 0 := by
  rw [sbpUpwindDMinus, ← Matrix.mulVec_mulVec]
  suffices h : (sbpUpwindQMinus n + (1 / 2 : ℝ) • sbpUpwindBoundary n) *ᵥ (fun _ ↦ 1) = 0 by
    rw [h, Matrix.mulVec_zero]
  ext j
  simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sbpUpwindQMinus, Matrix.neg_apply,
    Matrix.transpose_apply, Finset.sum_neg_distrib, Pi.zero_apply]
  rw [sbpUpwindQPlus_col_sum hn j, sbpUpwindBoundary_row_sum (by omega) j]; split_ifs <;> norm_num

/-- Discrete velocity integration by parts (`D_v^+` on `f`, `D_v^-` on `u`):
`uᵀ H_v D_v^+ f + (D_v^- u)ᵀ H_v f = u_{n-1} f_{n-1} - u_0 f_0` (`n ≥ 5`, `dv ≠ 0`). -/
theorem sbpUpwind_discrete_ibp {dv : ℝ} (hdv : dv ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    (u f : Fin n → ℝ) :
    u ⬝ᵥ (sbpUpwindWeight dv n *ᵥ (sbpUpwindDPlus dv n *ᵥ f)) +
      (sbpUpwindDMinus dv n *ᵥ u) ⬝ᵥ (sbpUpwindWeight dv n *ᵥ f) =
      u ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ - u ⟨0, by omega⟩ * f ⟨0, by omega⟩ := by
  calc u ⬝ᵥ (sbpUpwindWeight dv n *ᵥ (sbpUpwindDPlus dv n *ᵥ f)) +
        (sbpUpwindDMinus dv n *ᵥ u) ⬝ᵥ (sbpUpwindWeight dv n *ᵥ f)
      = u ⬝ᵥ ((sbpUpwindWeight dv n * sbpUpwindDPlus dv n +
          (sbpUpwindWeight dv n * sbpUpwindDMinus dv n)ᵀ) *ᵥ f) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose (sbpUpwindDMinus dv n) u,
          ← Matrix.dotProduct_mulVec, Matrix.transpose_mul, sbpUpwindWeight,
          Matrix.diagonal_transpose, Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]
    _ = u ⬝ᵥ (sbpBoundaryOp n *ᵥ f) := by rw [sbpUpwind_sbp_eq hdv n, sbpUpwindBoundary]
    _ = u ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ - u ⟨0, by omega⟩ * f ⟨0, by omega⟩ := by
        rw [sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq (by omega)]

/-- Dual discrete velocity integration by parts (`D_v^-` on `f`, `D_v^+` on `u`). -/
theorem sbpUpwind_discrete_ibp_minus {dv : ℝ} (hdv : dv ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    (u f : Fin n → ℝ) :
    u ⬝ᵥ (sbpUpwindWeight dv n *ᵥ (sbpUpwindDMinus dv n *ᵥ f)) +
      (sbpUpwindDPlus dv n *ᵥ u) ⬝ᵥ (sbpUpwindWeight dv n *ᵥ f) =
      u ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ - u ⟨0, by omega⟩ * f ⟨0, by omega⟩ := by
  have htrans : (sbpUpwindWeight dv n * sbpUpwindDPlus dv n)ᵀ +
      sbpUpwindWeight dv n * sbpUpwindDMinus dv n = sbpUpwindBoundary n := by
    simpa only [Matrix.transpose_add, Matrix.transpose_transpose,
      sbpUpwindBoundary_transpose] using congrArg Matrix.transpose (sbpUpwind_sbp_eq hdv n)
  calc u ⬝ᵥ (sbpUpwindWeight dv n *ᵥ (sbpUpwindDMinus dv n *ᵥ f)) +
        (sbpUpwindDPlus dv n *ᵥ u) ⬝ᵥ (sbpUpwindWeight dv n *ᵥ f)
      = u ⬝ᵥ ((sbpUpwindWeight dv n * sbpUpwindDMinus dv n +
          (sbpUpwindWeight dv n * sbpUpwindDPlus dv n)ᵀ) *ᵥ f) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose (sbpUpwindDPlus dv n) u,
          ← Matrix.dotProduct_mulVec, Matrix.transpose_mul, sbpUpwindWeight,
          Matrix.diagonal_transpose, Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]
    _ = u ⬝ᵥ (sbpBoundaryOp n *ᵥ f) := by rw [add_comm, htrans, sbpUpwindBoundary]
    _ = u ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ - u ⟨0, by omega⟩ * f ⟨0, by omega⟩ := by
        rw [sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq (by omega)]

/-- Telescoping sum-to-boundary identity for `D_v^+`:
`∑ j, (H_v D_v^+ f)_j = f_{n-1} - f_0`. -/
theorem sbpUpwind_sum_mulVec_plus_eq_boundary {dv : ℝ} (hdv : dv ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    (f : Fin n → ℝ) :
    ∑ j : Fin n, (sbpUpwindWeight dv n *ᵥ (sbpUpwindDPlus dv n *ᵥ f)) j =
      f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ := by
  have h := sbpUpwind_discrete_ibp hdv hn (fun _ ↦ 1) f
  rw [sbpUpwindDMinus_mulVec_one dv hn, zero_dotProduct, add_zero] at h
  simpa only [dotProduct, one_mul] using h

/-- Telescoping sum-to-boundary identity for `D_v^-`:
`∑ j, (H_v D_v^- f)_j = f_{n-1} - f_0`. -/
theorem sbpUpwind_sum_mulVec_minus_eq_boundary {dv : ℝ} (hdv : dv ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    (f : Fin n → ℝ) :
    ∑ j : Fin n, (sbpUpwindWeight dv n *ᵥ (sbpUpwindDMinus dv n *ᵥ f)) j =
      f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ := by
  have h := sbpUpwind_discrete_ibp_minus hdv hn (fun _ ↦ 1) f
  rw [sbpUpwindDPlus_mulVec_one dv hn, zero_dotProduct, add_zero] at h
  simpa only [dotProduct, one_mul] using h

/-- Combined sum-to-boundary identity for both `D_v^+` and `D_v^-` (`n ≥ 5`, `dv ≠ 0`). -/
theorem sbpUpwind_sum_mulVec_eq_boundary {dv : ℝ} (hdv : dv ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    (f : Fin n → ℝ) :
    (∑ j : Fin n, (sbpUpwindWeight dv n *ᵥ (sbpUpwindDPlus dv n *ᵥ f)) j =
        f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩) ∧
      (∑ j : Fin n, (sbpUpwindWeight dv n *ᵥ (sbpUpwindDMinus dv n *ᵥ f)) j =
        f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩) :=
  ⟨sbpUpwind_sum_mulVec_plus_eq_boundary hdv hn f,
    sbpUpwind_sum_mulVec_minus_eq_boundary hdv hn f⟩

end VelocityUpwindSBP

/-! ### 4. Section 4.4: Vlasov--Poisson Discretization and Conservation -/

section VlasovPoisson

/-- Smooth velocity window function `w(v)` used in charge-density evaluation
(`main.tex:1480-1486`). -/
noncomputable def vlasovSmoothWindow (v : ℝ) : ℝ :=
  if v < -7 then Real.exp (Real.log (((10 : ℝ) ^ 16)⁻¹) * ((v + 7) / 2) ^ 2)
  else if v ≤ 7 then 1
  else Real.exp (Real.log (((10 : ℝ) ^ 16)⁻¹) * ((v - 7) / 2) ^ 2)

theorem vlasovSmoothWindow_pos (v : ℝ) : 0 < vlasovSmoothWindow v := by
  dsimp only [vlasovSmoothWindow]; split_ifs <;> first | exact Real.exp_pos _ | exact zero_lt_one

theorem vlasovSmoothWindow_eq_one_of_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (-7) 7) :
    vlasovSmoothWindow v = 1 := by
  dsimp only [vlasovSmoothWindow]; simp only [not_lt.mpr hv.1, hv.2, ↓reduceIte]

theorem vlasovSmoothWindow_le_one (v : ℝ) : vlasovSmoothWindow v ≤ 1 := by
  have hlog : Real.log (((10 : ℝ) ^ 16)⁻¹) ≤ 0 := by
    rw [Real.log_inv, neg_nonpos]; exact Real.log_nonneg (by norm_num)
  dsimp only [vlasovSmoothWindow]; split_ifs
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlog (sq_nonneg _))
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlog (sq_nonneg _))

/-- Two-stream instability initial condition `f(x, v, 0)` (`main.tex:1475-1476`). -/
noncomputable def vlasovTwoStreamInit (x v : ℝ) : ℝ :=
  (1 + (1 / 1000 : ℝ) * Real.cos ((1 / 5 : ℝ) * x)) *
    (1 / (2 * Real.sqrt (2 * Real.pi))) *
      (Real.exp (-((v - 12 / 5) ^ 2 / 2)) + Real.exp (-((v + 12 / 5) ^ 2 / 2)))

theorem vlasovTwoStreamInit_nonneg (x v : ℝ) : 0 ≤ vlasovTwoStreamInit x v := by
  have hcos : 0 ≤ 1 + (1 / 1000 : ℝ) * Real.cos ((1 / 5 : ℝ) * x) := by
    linarith [Real.neg_one_le_cos ((1 / 5 : ℝ) * x)]
  have hnorm : 0 ≤ 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  have hexp : 0 ≤ Real.exp (-((v - 12 / 5) ^ 2 / 2)) + Real.exp (-((v + 12 / 5) ^ 2 / 2)) := by
    positivity
  exact mul_nonneg (mul_nonneg hcos hnorm) hexp

/-- Uniform grid point `a + (b - a) * i / n` on `[a, b]`. -/
noncomputable def vlasovGridPt (a b : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  a + (b - a) * (i.1 : ℝ) / (n : ℝ)

/-- Conservative velocity basis matrix `W = H_v [1, v] ∈ ℝ^{n × 2}` (`main.tex:1495`). -/
noncomputable def vlasovConsMatrix (dv : ℝ) (n : ℕ) (vGrid : Fin n → ℝ) :
    Matrix (Fin n) (Fin 2) ℝ :=
  sbpUpwindWeight dv n * Matrix.of fun i k ↦ if k.1 = 0 then 1 else vGrid i

theorem vlasovConsMatrix_apply (dv : ℝ) (n : ℕ) (vGrid : Fin n → ℝ) (i : Fin n) (k : Fin 2) :
    vlasovConsMatrix dv n vGrid i k =
      sbpUpwindWeightVec dv n i * (if k.1 = 0 then 1 else vGrid i) := by
  simp [vlasovConsMatrix, sbpUpwindWeight, Matrix.diagonal_mul]

/-- Semi-discrete 1D1V Vlasov--Poisson upwind advection operator
`∂_t X = -(v^+ D_x^- X + v^- D_x^+ X) - ((-E)^+ X (D_v^-)ᵀ + (-E)^- X (D_v^+)ᵀ)`
(`main.tex:1450, 1664-1668`). -/
noncomputable def vlasovAdvectionRHS (dx dv : ℝ) {nx nv : ℕ} (vGrid : Fin nv → ℝ)
    (EField : Matrix (Fin nx) (Fin nv) ℝ → Fin nx → ℝ) :
    ℝ → Matrix (Fin nx) (Fin nv) ℝ → Matrix (Fin nx) (Fin nv) ℝ :=
  fun _ X ↦
    let DxPlus := sbpPeriodicUpwindPlus dx nx
    let DxMinus := sbpPeriodicUpwindMinus dx nx
    let DvPlus := sbpUpwindDPlus dv nv
    let DvMinus := sbpUpwindDMinus dv nv
    let E := EField X
    Matrix.of fun i j ↦
      -(max (vGrid j) 0 * (DxMinus * X) i j + min (vGrid j) 0 * (DxPlus * X) i j) -
        (max (-E i) 0 * (X * DvMinusᵀ) i j + min (-E i) 0 * (X * DvPlusᵀ) i j)

/-- Discrete total mass `(1ᵀ H_x) X (H_v 1) = ∑ i, ∑ j, dx * w_j * X_{i,j}`. -/
noncomputable def vlasovTotalMass (dx dv : ℝ) {nx nv : ℕ} (X : Matrix (Fin nx) (Fin nv) ℝ) : ℝ :=
  ∑ i : Fin nx, ∑ j : Fin nv, dx * sbpUpwindWeightVec dv nv j * X i j

/-- Discrete total momentum `(1ᵀ H_x) X (H_v v) = ∑ i, ∑ j, dx * w_j * v_j * X_{i,j}`
(`main.tex:1462, 1469`). -/
noncomputable def vlasovTotalMomentum (dx dv : ℝ) {nx nv : ℕ} (vGrid : Fin nv → ℝ)
    (X : Matrix (Fin nx) (Fin nv) ℝ) : ℝ :=
  ∑ i : Fin nx, ∑ j : Fin nv, dx * sbpUpwindWeightVec dv nv j * vGrid j * X i j

theorem vlasovTotalMass_eq_bilinear (dx dv : ℝ) {nx nv : ℕ} (X : Matrix (Fin nx) (Fin nv) ℝ) :
    vlasovTotalMass dx dv X =
      (fun _ : Fin nx ↦ (1 : ℝ)) ⬝ᵥ
        (sbpPeriodicWeight dx nx *ᵥ (X *ᵥ (sbpUpwindWeight dv nv *ᵥ fun _ ↦ 1))) := by
  rw [vlasovTotalMass, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul, sbpPeriodicWeight_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sbpUpwindWeight, Matrix.mulVec_diagonal, mul_one]; ring

private lemma weighted_sum_eq_matrix_entry {nx nv : ℕ} (dx : ℝ) (w : Fin nv → ℝ)
    (X : Matrix (Fin nx) (Fin nv) ℝ) :
    (∑ i : Fin nx, ∑ j : Fin nv, dx * w j * X i j) =
      ((Matrix.of fun (_ : Fin nx) (_ : Fin 1) ↦ dx)ᵀ *
        (X * Matrix.of fun j (_ : Fin 1) ↦ w j)) 0 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_periodic_mul_eq_mulVec {dx : ℝ} {nx nv : ℕ}
    (M : Matrix (Fin nx) (Fin nx) ℝ) (X : Matrix (Fin nx) (Fin nv) ℝ) (j : Fin nv) :
    ∑ i : Fin nx, dx * (M * X) i j =
      ∑ i : Fin nx, (sbpPeriodicWeight dx nx *ᵥ (M *ᵥ fun i' ↦ X i' j)) i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sbpPeriodicWeight_mulVec]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma sum_upwind_mul_eq_mulVec {dv : ℝ} {nx nv : ℕ}
    (M : Matrix (Fin nv) (Fin nv) ℝ) (X : Matrix (Fin nx) (Fin nv) ℝ) (i : Fin nx) :
    ∑ j : Fin nv, sbpUpwindWeightVec dv nv j * (X * Mᵀ) i j =
      ∑ j : Fin nv, (sbpUpwindWeight dv nv *ᵥ (M *ᵥ X i)) j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sbpUpwindWeight, Matrix.mulVec_diagonal]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- **Exact discrete mass rate equals velocity boundary flux**:
for `3 ≤ nx`, `5 ≤ nv`, and `dv ≠ 0`, the spatial periodic upwind terms cancel identically and
the total discrete mass rate of `vlasovAdvectionRHS` equals the velocity boundary flux
`∑ i, dx * (E_i * (X_{i, nv-1} - X_{i, 0}))`. -/
theorem vlasovAdvectionRHS_mass_rate_eq_boundary (dx dv : ℝ) {nx nv : ℕ}
    (hnx : 3 ≤ nx) (hnv : 5 ≤ nv) (hdv : dv ≠ 0) (vGrid : Fin nv → ℝ)
    (EField : Matrix (Fin nx) (Fin nv) ℝ → Fin nx → ℝ) (t : ℝ)
    (X : Matrix (Fin nx) (Fin nv) ℝ) :
    ∑ i : Fin nx, ∑ j : Fin nv, dx * sbpUpwindWeightVec dv nv j *
        vlasovAdvectionRHS dx dv vGrid EField t X i j =
      ∑ i : Fin nx, dx * (EField X i * (X i ⟨nv - 1, by omega⟩ - X i ⟨0, by omega⟩)) := by
  dsimp only [vlasovAdvectionRHS, Matrix.of_apply]
  have hterm : ∀ i j, dx * sbpUpwindWeightVec dv nv j *
        (-(max (vGrid j) 0 * (sbpPeriodicUpwindMinus dx nx * X) i j +
            min (vGrid j) 0 * (sbpPeriodicUpwindPlus dx nx * X) i j) -
          (max (-EField X i) 0 * (X * (sbpUpwindDMinus dv nv)ᵀ) i j +
            min (-EField X i) 0 * (X * (sbpUpwindDPlus dv nv)ᵀ) i j)) =
      (-(sbpUpwindWeightVec dv nv j * max (vGrid j) 0 *
          (dx * (sbpPeriodicUpwindMinus dx nx * X) i j)) +
        -(sbpUpwindWeightVec dv nv j * min (vGrid j) 0 *
          (dx * (sbpPeriodicUpwindPlus dx nx * X) i j))) +
      (-(dx * max (-EField X i) 0 * (sbpUpwindWeightVec dv nv j *
          (X * (sbpUpwindDMinus dv nv)ᵀ) i j)) +
        -(dx * min (-EField X i) 0 * (sbpUpwindWeightVec dv nv j *
          (X * (sbpUpwindDPlus dv nv)ᵀ) i j))) := fun i j ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hx1 : ∑ i : Fin nx, ∑ j : Fin nv, sbpUpwindWeightVec dv nv j * max (vGrid j) 0 *
      (dx * (sbpPeriodicUpwindMinus dx nx * X) i j) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_periodic_mul_eq_mulVec,
      sbpPeriodic_sum_mulVec_minus_eq_zero hnx, mul_zero]
  have hx2 : ∑ i : Fin nx, ∑ j : Fin nv, sbpUpwindWeightVec dv nv j * min (vGrid j) 0 *
      (dx * (sbpPeriodicUpwindPlus dx nx * X) i j) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_periodic_mul_eq_mulVec,
      sbpPeriodic_sum_mulVec_plus_eq_zero hnx, mul_zero]
  rw [hx1, hx2, neg_zero, add_zero, zero_add, ← neg_add, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_upwind_mul_eq_mulVec, sum_upwind_mul_eq_mulVec,
    sbpUpwind_sum_mulVec_minus_eq_boundary hdv hnv (X i),
    sbpUpwind_sum_mulVec_plus_eq_boundary hdv hnv (X i)]
  have hmaxmin := (max_add_min (-EField X i) 0).trans (add_zero _)
  calc -(dx * max (-EField X i) 0 * (X i ⟨nv - 1, by omega⟩ - X i ⟨0, by omega⟩) +
          dx * min (-EField X i) 0 * (X i ⟨nv - 1, by omega⟩ - X i ⟨0, by omega⟩))
      = dx * -((max (-EField X i) 0 + min (-EField X i) 0) *
          (X i ⟨nv - 1, by omega⟩ - X i ⟨0, by omega⟩)) := by ring
    _ = dx * (EField X i * (X i ⟨nv - 1, by omega⟩ - X i ⟨0, by omega⟩)) := by rw [hmaxmin]; ring

/-- When the distribution vanishes at the velocity boundaries `j = 0` and `j = nv - 1`, the
semi-discrete Vlasov--Poisson advection operator preserves total discrete mass identically. -/
theorem vlasovAdvectionRHS_mass_rate_eq_zero_of_boundary_zero (dx dv : ℝ) {nx nv : ℕ}
    (hnx : 3 ≤ nx) (hnv : 5 ≤ nv) (hdv : dv ≠ 0) (vGrid : Fin nv → ℝ)
    (EField : Matrix (Fin nx) (Fin nv) ℝ → Fin nx → ℝ) (t : ℝ)
    (X : Matrix (Fin nx) (Fin nv) ℝ) (h0 : ∀ i, X i ⟨0, by omega⟩ = 0)
    (h1 : ∀ i, X i ⟨nv - 1, by omega⟩ = 0) :
    vlasovTotalMass dx dv (vlasovAdvectionRHS dx dv vGrid EField t X) = 0 := by
  rw [vlasovTotalMass, vlasovAdvectionRHS_mass_rate_eq_boundary dx dv hnx hnv hdv vGrid EField t X]
  simp [h0, h1]

private lemma range_massWeight_le_consBasis (dv : ℝ) (nv : ℕ) (vGrid : Fin nv → ℝ) :
    LinearMap.range (Matrix.of fun j (_ : Fin 1) ↦ sbpUpwindWeightVec dv nv j).mulVecLin ≤
      LinearMap.range (vlasovConsMatrix dv nv vGrid).orthoCols.mulVecLin := by
  rw [(Matrix.isOrthonormalRangeBasis_orthoCols (vlasovConsMatrix dv nv vGrid)).2]
  rintro _ ⟨c, rfl⟩; refine ⟨![c 0, 0], ?_⟩; ext j
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vlasovConsMatrix_apply]

private lemma range_momWeight_le_consBasis (dv : ℝ) (nv : ℕ) (vGrid : Fin nv → ℝ) :
    LinearMap.range
        (Matrix.of fun j (_ : Fin 1) ↦ sbpUpwindWeightVec dv nv j * vGrid j).mulVecLin ≤
      LinearMap.range (vlasovConsMatrix dv nv vGrid).orthoCols.mulVecLin := by
  rw [(Matrix.isOrthonormalRangeBasis_orthoCols (vlasovConsMatrix dv nv vGrid)).2]
  rintro _ ⟨c, rfl⟩; refine ⟨![0, c 0], ?_⟩; ext j
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vlasovConsMatrix_apply]

private lemma vlasov_consRkBug_col_invariant (dx dv : ℝ) {nx nv s r : ℕ}
    (vGrid : Fin nv → ℝ) (w : Fin nv → ℝ)
    (hw : LinearMap.range (Matrix.of fun j (_ : Fin 1) ↦ w j).mulVecLin ≤
      LinearMap.range (vlasovConsMatrix dv nv vGrid).orthoCols.mulVecLin)
    (T : ButcherTableau s) (F : ℝ → Matrix (Fin nx) (Fin nv) ℝ → Matrix (Fin nx) (Fin nv) ℝ)
    (hF : ∀ t Z, ∑ i : Fin nx, ∑ j : Fin nv, dx * w j * F t Z i j = 0) (h : ℝ)
    (X₀ : ConsFactoredState (Fin nx) (Fin nv) r (vlasovConsMatrix dv nv vGrid).rank
      (vlasovConsMatrix dv nv vGrid).orthoCols)
    (k : ℕ) :
    (∑ i : Fin nx, ∑ j : Fin nv, dx * w j *
        ((consRkBugRollout (Matrix.isUnitaryCols_orthoCols (vlasovConsMatrix dv nv vGrid))
          T F h X₀ k).toMatrix (vlasovConsMatrix dv nv vGrid).orthoCols) i j) =
      ∑ i : Fin nx, ∑ j : Fin nv, dx * w j *
        (X₀.toMatrix (vlasovConsMatrix dv nv vGrid).orthoCols) i j := by
  let w_x : Matrix (Fin nx) (Fin 1) ℝ := Matrix.of fun _ _ ↦ dx
  let W_col : Matrix (Fin nv) (Fin 1) ℝ := Matrix.of fun j _ ↦ w j
  have hcons := consRkBugRollout_invariant_eq
    (Matrix.isUnitaryCols_orthoCols (vlasovConsMatrix dv nv vGrid)) hw w_x T F
    (fun t Z ↦ by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.zero_apply, Matrix.mul_assoc]
      dsimp only [w_x, W_col]
      exact (weighted_sum_eq_matrix_entry dx w (F t Z)).symm.trans (hF t Z))
    h X₀ k
  have h00 := congr_fun₂ hcons 0 0; dsimp only [w_x, W_col] at h00
  rw [weighted_sum_eq_matrix_entry, weighted_sum_eq_matrix_entry]; exact h00

/-- **Discrete mass conservation of Conservative RK-BUG (Algorithm 3)** (`main.tex:1495`):
if `F` preserves total discrete mass `vlasovTotalMass dx dv (F t Z) = 0`, then enriching the
velocity basis with `V_cons = (vlasovConsMatrix dv nv vGrid).orthoCols` preserves total discrete
mass identically at every step `k` of `consRkBugRollout`. -/
theorem vlasov_consRkBug_mass_conservation (dx dv : ℝ) {nx nv s r : ℕ}
    (vGrid : Fin nv → ℝ) (T : ButcherTableau s)
    (F : ℝ → Matrix (Fin nx) (Fin nv) ℝ → Matrix (Fin nx) (Fin nv) ℝ)
    (hMass : ∀ t Z, vlasovTotalMass dx dv (F t Z) = 0) (h : ℝ)
    (X₀ : ConsFactoredState (Fin nx) (Fin nv) r (vlasovConsMatrix dv nv vGrid).rank
      (vlasovConsMatrix dv nv vGrid).orthoCols)
    (k : ℕ) :
    vlasovTotalMass dx dv
        ((consRkBugRollout (Matrix.isUnitaryCols_orthoCols (vlasovConsMatrix dv nv vGrid))
          T F h X₀ k).toMatrix (vlasovConsMatrix dv nv vGrid).orthoCols) =
      vlasovTotalMass dx dv (X₀.toMatrix (vlasovConsMatrix dv nv vGrid).orthoCols) :=
  vlasov_consRkBug_col_invariant dx dv vGrid (sbpUpwindWeightVec dv nv)
    (range_massWeight_le_consBasis dv nv vGrid) T F hMass h X₀ k

/-- **Discrete momentum conservation of Conservative RK-BUG (Algorithm 3)** (`main.tex:1495`):
if `F` preserves total discrete momentum `vlasovTotalMomentum dx dv vGrid (F t Z) = 0`, then
`consRkBugRollout` with `V_cons = (vlasovConsMatrix dv nv vGrid).orthoCols` preserves total
discrete momentum identically at every step `k`. -/
theorem vlasov_consRkBug_momentum_conservation (dx dv : ℝ) {nx nv s r : ℕ}
    (vGrid : Fin nv → ℝ) (T : ButcherTableau s)
    (F : ℝ → Matrix (Fin nx) (Fin nv) ℝ → Matrix (Fin nx) (Fin nv) ℝ)
    (hMom : ∀ t Z, vlasovTotalMomentum dx dv vGrid (F t Z) = 0) (h : ℝ)
    (X₀ : ConsFactoredState (Fin nx) (Fin nv) r (vlasovConsMatrix dv nv vGrid).rank
      (vlasovConsMatrix dv nv vGrid).orthoCols)
    (k : ℕ) :
    vlasovTotalMomentum dx dv vGrid
        ((consRkBugRollout (Matrix.isUnitaryCols_orthoCols (vlasovConsMatrix dv nv vGrid))
          T F h X₀ k).toMatrix (vlasovConsMatrix dv nv vGrid).orthoCols) =
      vlasovTotalMomentum dx dv vGrid
        (X₀.toMatrix (vlasovConsMatrix dv nv vGrid).orthoCols) :=
  by simpa only [vlasovTotalMomentum, mul_assoc] using
    vlasov_consRkBug_col_invariant dx dv vGrid (fun j ↦ sbpUpwindWeightVec dv nv j * vGrid j)
      (range_momWeight_le_consBasis dv nv vGrid) T F
      (fun t Z ↦ by simpa only [vlasovTotalMomentum, mul_assoc] using hMom t Z) h X₀ k

/-- Whenever `dv ≠ 0` and `vGrid` takes at least two distinct values, `W = H_v [1, v]` has exact
rank `r_cons = 2` (`main.tex:1495`). -/
theorem rank_vlasovConsMatrix_eq_two {dv : ℝ} (hdv : dv ≠ 0) {n : ℕ} (vGrid : Fin n → ℝ)
    {j₁ j₂ : Fin n} (hj : vGrid j₁ ≠ vGrid j₂) :
    (vlasovConsMatrix dv n vGrid).rank = 2 := by
  refine le_antisymm ((vlasovConsMatrix dv n vGrid).rank_le_card_width.trans_eq
    (Fintype.card_fin 2)) ?_
  let S : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j ↦
    if k.1 = 0 then (if j = j₁ then 1 else 0) else (if j = j₂ then 1 else 0)
  have hdet : (S * vlasovConsMatrix dv n vGrid).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [S, Matrix.mul_apply, vlasovConsMatrix_apply, Matrix.of_apply, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte, mul_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    have hfac : sbpUpwindWeightVec dv n j₁ * (sbpUpwindWeightVec dv n j₂ * vGrid j₂) -
        sbpUpwindWeightVec dv n j₁ * vGrid j₁ * sbpUpwindWeightVec dv n j₂ =
        sbpUpwindWeightVec dv n j₁ * sbpUpwindWeightVec dv n j₂ * (vGrid j₂ - vGrid j₁) := by
      ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (sbpUpwindWeightVec_ne_zero hdv n j₁)
      (sbpUpwindWeightVec_ne_zero hdv n j₂)) (sub_ne_zero.mpr hj.symm)
  have hrM : (S * vlasovConsMatrix dv n vGrid).rank = 2 :=
    (Matrix.rank_of_isUnit (S * vlasovConsMatrix dv n vGrid)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))).trans
      (Fintype.card_fin 2)
  exact hrM.symm.trans_le (Matrix.rank_mul_le_right S (vlasovConsMatrix dv n vGrid))

/-- **Non-vacuity witness for Section 4.4 Vlasov--Poisson conservative RK-BUG**:
on a `3 × 5` grid with `V_cons = (vlasovConsMatrix 1 5 vGrid).orthoCols` (rank `2`),
boundary-zeroed semi-discrete Vlasov advection `F`, and Heun's method (`heunTableau`), the
conservative RK-BUG rollout has `r_cons = 2`, nonzero RHS `F 0 Y₀ ≠ 0`, nonzero initial mass
`1`, and exact mass conservation `1` for every step `k`. -/
theorem vlasov_consRkBug_nonvacuous :
    let vGrid : Fin 5 → ℝ := fun j ↦ (j.1 : ℝ) - 2
    let Vcons := (vlasovConsMatrix 1 5 vGrid).orthoCols
    let EField : Matrix (Fin 3) (Fin 5) ℝ → Fin 3 → ℝ := fun _ _ ↦ 1
    let zeroBdry : Matrix (Fin 3) (Fin 5) ℝ → Matrix (Fin 3) (Fin 5) ℝ :=
      fun Z ↦ Matrix.of fun i j ↦ if j.1 = 0 ∨ j.1 = 4 then 0 else Z i j
    let F : ℝ → Matrix (Fin 3) (Fin 5) ℝ → Matrix (Fin 3) (Fin 5) ℝ :=
      fun t Z ↦ vlasovAdvectionRHS 1 1 vGrid EField t (zeroBdry Z)
    let Y₀ : Matrix (Fin 3) (Fin 5) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 2 then 1 else 0
    ∃ (hVcons : Vcons.IsUnitaryCols),
      (vlasovConsMatrix 1 5 vGrid).rank = 2 ∧
      let X₀ := consRkBugInit (r := 1) hVcons (by decide) (by
        rw [rank_vlasovConsMatrix_eq_two one_ne_zero vGrid
          (show vGrid 0 ≠ vGrid 1 by norm_num [vGrid])]; decide) Y₀
      vlasovTotalMass 1 1 (X₀.toMatrix Vcons) = 1 ∧ F 0 Y₀ ≠ 0 ∧
      (∀ k : ℕ, vlasovTotalMass 1 1
        ((consRkBugRollout hVcons _root_.heunTableau F (1 / 2) X₀ k).toMatrix Vcons) = 1) := by
  intro vGrid Vcons EField zeroBdry F Y₀
  have hVcons : Vcons.IsUnitaryCols := Matrix.isUnitaryCols_orthoCols _
  have hrank : (vlasovConsMatrix 1 5 vGrid).rank = 2 :=
    rank_vlasovConsMatrix_eq_two one_ne_zero vGrid (show vGrid 0 ≠ vGrid 1 by norm_num [vGrid])
  have hinit_mass : ∀ (hr3 : 1 ≤ Fintype.card (Fin 3))
        (hrc : 1 + (vlasovConsMatrix 1 5 vGrid).rank ≤ Fintype.card (Fin 5)),
        vlasovTotalMass 1 1 ((consRkBugInit (r := 1) hVcons hr3 hrc Y₀).toMatrix Vcons) = 1 :=
    fun hr3 hrc ↦ by
      let W_mass : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun j _ ↦ sbpUpwindWeightVec 1 5 j
      obtain ⟨C, hWC⟩ := (Matrix.range_mulVecLin_le_iff_exists_mul W_mass Vcons).mp
        (range_massWeight_le_consBasis 1 5 vGrid)
      have hmul : (consRkBugInit (r := 1) hVcons hr3 hrc Y₀).toMatrix Vcons * W_mass =
          Y₀ * W_mass := by
        rw [hWC, ← Matrix.mul_assoc, consRkBugInit_mul_consBasis, Matrix.mul_assoc]
      dsimp only [W_mass] at hmul
      rw [vlasovTotalMass, weighted_sum_eq_matrix_entry, hmul, ← weighted_sum_eq_matrix_entry]
      simp [Y₀, sbpUpwindWeightVec, Fin.sum_univ_five]
  refine ⟨hVcons, hrank, hinit_mass _ _, ?_, ?_⟩
  · intro h0
    have h02 : F 0 Y₀ 0 2 = 0 := by rw [h0, Matrix.zero_apply]
    have hZ0 : zeroBdry Y₀ = Y₀ := by ext i j; fin_cases j <;> simp [zeroBdry, Y₀]
    have hDv22 : sbpUpwindDPlus 1 5 2 2 = -(3 / 2 : ℝ) := by
      have hB : sbpUpwindBoundary 5 2 2 = 0 :=
        sbpBoundaryOp_apply_interior (N := 5) (by decide) (by decide) (by decide)
      have hw2 : sbpUpwindWeightVec 1 5 2 = 1 := by simp [sbpUpwindWeightVec]
      simp [sbpUpwindDPlus, Matrix.diagonal_mul, sbpUpwindQPlus, hw2, hB]; norm_num
    have hDvT : (Y₀ * (sbpUpwindDPlus 1 5)ᵀ) 0 2 = -(3 / 2 : ℝ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (2 : Fin 5)]
      · simp [Y₀, Matrix.transpose_apply, hDv22]
      · intro k _ hk; simp [Y₀, show k.1 ≠ 2 from fun h ↦ hk (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hF02 : F 0 Y₀ 0 2 = -(3 / 2 : ℝ) := by
      dsimp only [F, vlasovAdvectionRHS, Matrix.of_apply]
      rw [hZ0, show vGrid 2 = 0 by norm_num [vGrid]]
      simp only [EField, max_self, zero_mul, min_self, add_zero, neg_zero]
      rw [show max (-(1 : ℝ)) 0 = 0 by norm_num, show min (-(1 : ℝ)) 0 = -1 by norm_num,
        zero_mul, zero_add, hDvT]; norm_num
    linarith
  · intro k
    have hMass : ∀ t Z, vlasovTotalMass 1 1 (F t Z) = 0 := fun t Z ↦
      vlasovAdvectionRHS_mass_rate_eq_zero_of_boundary_zero 1 1 (by decide) (by decide) one_ne_zero
        vGrid EField t (zeroBdry Z) (fun i ↦ by simp [zeroBdry]) (fun i ↦ by simp [zeroBdry])
    rw [vlasov_consRkBug_mass_conservation 1 1 vGrid _root_.heunTableau F hMass]
    exact hinit_mass _ _

end VlasovPoisson

end Papers.arxiv_2502_07040
