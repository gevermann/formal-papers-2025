module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2504_02475.Discretization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic System of Nonlinear Equations for the Fully Discrete Problem

Formalization of Section 4 (`\section{System of nonlinear equations}`) and Appendix A
(`\appendix \section{Derivation of (\ref{Manip:Q})}`) of David Hötten, Jenny Niebsch,
Ronny Ramlau, and Walter Zulehner, *"Heat Conduction with Phase Change in Permafrost Modules
of Vegetation Models"* (`arXiv:2504.02475v1`).

## Main declarations

- `tildeMassMatrix`, `tildeMassMatrix_apply_zero_col`, `tildeMassMatrix_apply_succ_col`: the
  rectangular lumped mass matrix `\tilde{M}_h ∈ ℝ^{κ × (κ + 1)}` (`lines 384–421`).
- `massMatrix`, `massMatrix_apply_eq_tildeMassMatrix`, `massMatrix_diag_pos`,
  `massMatrix_mulVec_apply`, `isUnit_massMatrix`, `lumpedInner_diff_hatBasis_eq_massMatrix`: the
  invertible diagonal lumped mass matrix `M_h ∈ ℝ^{κ × κ}` (`eq:sol_to_disc_first_Scalprod`,
  `lines 423–426`).
- `elementFlux`, `integral_elemThermalCond_mul_deriv_eq`,
  `integral_elemThermalCond_mul_deriv_hatBasis_eq`: elementwise discrete heat flux `Q_j(γ)` and its
  exact integral representation across phase changes (`Def:Q`, `Manip:Q`, `eq:sol_to_discr_weight`,
  `lines 434–455`, `lines 884–924`).
- `fluxOp`, `integral_spatialThermalCond_mul_deriv_hatBasis_eq`, `nodalBeta`, `stepFluxOp`,
  `p1Expand_eq_interpVh_discreteEnthalpyTemp_iff`: assembled nonlinear flux operators `F`, `F^n`,
  and nodal enthalpy-to-temperature map `\mathcal{B}` (`eq:alg_F_def`, `eq:alg_F^n`,
  `lines 456–501`).
- `isFullyDiscreteStep_iff_nonlinearSystem`: equivalence between `IsFullyDiscreteStep` and the
  nonlinear algebraic system (`Proposition` on `line 503`, `eq:fully_disc_implicit`).
- `boundaryEnthalpy`, `explicitEulerInterior`, `explicitEulerEnthalpy`, `explicitEulerTemp`,
  `explicitEuler_isFullyDiscreteStep`, `explicitEuler_unique`: explicit Euler update for `θ = 0`
  and uniqueness of interior enthalpy and temperature (`Remark expl:alg`, `lines 511–520`).

## Source correspondence

- Lumped mass matrix & temporal term (`\mathbf{A}`, `eq:sol_to_disc_first_Scalprod`):
  `main.tex` (lines 364–431).
- Element flux & Appendix A derivation (`\mathbf{B}`, `\mathbf{C}`, `Def:Q`, `Manip:Q`,
  `eq:sol_to_discr_weight`, `fig:ill_w`): `main.tex`
  (lines 434–472, 884–924).
- Nonlinear algebraic system & explicit Euler (`eq:alg_F_def`, `eq:alg_F^n`,
  `eq:fully_disc_implicit`, `Remark expl:alg`): `main.tex`
  (lines 473–520).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02475

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval Matrix

/-! ### 1. Lumped Mass Matrices `\tilde{M}_h` and `M_h` -/

/-- Rectangular lumped mass matrix `\tilde{M}_h ∈ ℝ^{κ × (κ + 1)}` with entries
`(\tilde{M}_h)_{ij} := (φ_{i+1}, φ_j)_h` (`lines 384–391`). -/
noncomputable def tildeMassMatrix {κ : ℕ} (m : SpatialMesh κ) : Matrix (Fin κ) (Fin (κ + 1)) ℝ :=
  Matrix.of fun i j ↦ lumpedInner m (hatBasis m i.succ) (hatBasis m j)

/-- Definitional entry formula for `tildeMassMatrix`. -/
theorem tildeMassMatrix_apply {κ : ℕ} (m : SpatialMesh κ) (i : Fin κ) (j : Fin (κ + 1)) :
    tildeMassMatrix m i j = lumpedInner m (hatBasis m i.succ) (hatBasis m j) := rfl

/-- Lumped inner product `(φ_a, φ_b)_h` of two nodal hat basis functions vanishes whenever
`a ≠ b`. -/
theorem lumpedInner_hatBasis_of_ne {κ : ℕ} (m : SpatialMesh κ) {a b : Fin (κ + 1)} (hab : a ≠ b) :
    lumpedInner m (hatBasis m a) (hatBasis m b) = 0 := by
  rw [lumpedInner_eq_trapezoid]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : hatBasis m a (m.x k.castSucc) * hatBasis m b (m.x k.castSucc) = 0 := by
    rw [hatBasis_node, hatBasis_node]
    split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · simp
    · simp
    · simp
  have h1 : hatBasis m a (m.x k.succ) * hatBasis m b (m.x k.succ) = 0 := by
    rw [hatBasis_node, hatBasis_node]
    split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · simp
    · simp
    · simp
  rw [h0, h1, add_zero, mul_zero]

/-- Lumped inner product `(φ_{i+1}, φ_{i+1})_h` of an interior/right hat basis function
equals `(h_{i+1} + h_{i+2}) / 2` for `i + 1 < κ` and `h_{i+1} / 2` for `i + 1 = κ`
(`lines 401–421`). -/
theorem lumpedInner_hatBasis_succ_self {κ : ℕ} (m : SpatialMesh κ) (i : Fin κ) :
    lumpedInner m (hatBasis m i.succ) (hatBasis m i.succ) =
      if h : i.val + 1 < κ then (m.elemSize i + m.elemSize ⟨i.val + 1, h⟩) / 2
      else m.elemSize i / 2 := by
  rw [lumpedInner_eq_trapezoid]
  have hterm : ∀ k : Fin κ,
      (m.elemSize k / 2) *
        (hatBasis m i.succ (m.x k.castSucc) * hatBasis m i.succ (m.x k.castSucc) +
          hatBasis m i.succ (m.x k.succ) * hatBasis m i.succ (m.x k.succ)) =
      (if i.succ = k.castSucc then m.elemSize k / 2 else 0) +
        (if i.succ = k.succ then m.elemSize k / 2 else 0) := by
    intro k
    rw [hatBasis_node, hatBasis_node]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hright : (∑ k : Fin κ, if i.succ = k.succ then m.elemSize k / 2 else 0) =
      m.elemSize i / 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : i.succ ≠ k.succ := fun h ↦ hki (Fin.succ_inj.mp h).symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hright]
  by_cases hlt : i.val + 1 < κ
  · rw [dite_eq_left hlt]
    let k₁ : Fin κ := ⟨i.val + 1, hlt⟩
    have hleft : (∑ k : Fin κ, if i.succ = k.castSucc then m.elemSize k / 2 else 0) =
        m.elemSize k₁ / 2 := by
      rw [Finset.sum_eq_single k₁]
      · have heq : i.succ = k₁.castSucc := Fin.ext rfl
        simp [heq]
      · intro k _ hkk₁
        have hne : i.succ ≠ k.castSucc := by
          intro h
          apply hkk₁
          ext
          exact (congrArg Fin.val h).symm
        simp [hne]
      · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
    rw [hleft]
    dsimp only [k₁]
    ring
  · rw [dite_eq_right hlt]
    have hleft : (∑ k : Fin κ, if i.succ = k.castSucc then m.elemSize k / 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : i.succ ≠ k.castSucc := by
        intro h
        have hval : i.val + 1 = k.val := congrArg Fin.val h
        omega
      simp [hne]
    rw [hleft, zero_add]

/-- The zeroth column of `\tilde{M}_h` vanishes identically (`lines 414, 423`). -/
@[simp]
theorem tildeMassMatrix_apply_zero_col {κ : ℕ} (m : SpatialMesh κ) (i : Fin κ) :
    tildeMassMatrix m i 0 = 0 :=
  lumpedInner_hatBasis_of_ne m (Fin.succ_ne_zero i)

/-- Explicit diagonal entries of `\tilde{M}_h` on columns `1, …, κ` (`lines 410–421`). -/
theorem tildeMassMatrix_apply_succ_col {κ : ℕ} (m : SpatialMesh κ) (i j : Fin κ) :
    tildeMassMatrix m i j.succ =
      if i = j then
        if h : i.val + 1 < κ then (m.elemSize i + m.elemSize ⟨i.val + 1, h⟩) / 2
        else m.elemSize i / 2
      else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [tildeMassMatrix_apply, lumpedInner_hatBasis_succ_self, ite_eq_left rfl]
  · rw [tildeMassMatrix_apply, lumpedInner_hatBasis_of_ne m (Fin.succ_inj.ne.mpr hij),
      ite_eq_right hij]

/-- Square lumped mass matrix `M_h ∈ ℝ^{κ × κ}` obtained by deleting the zero first column of
`\tilde{M}_h` (`lines 423–426`). -/
noncomputable def massMatrix {κ : ℕ} (m : SpatialMesh κ) : Matrix (Fin κ) (Fin κ) ℝ :=
  Matrix.diagonal fun i : Fin κ ↦
    if h : i.val + 1 < κ then (m.elemSize i + m.elemSize ⟨i.val + 1, h⟩) / 2
    else m.elemSize i / 2

/-- Definitional unfolding of `massMatrix`. -/
theorem massMatrix_def {κ : ℕ} (m : SpatialMesh κ) :
    massMatrix m =
      Matrix.diagonal fun i : Fin κ ↦
        if h : i.val + 1 < κ then (m.elemSize i + m.elemSize ⟨i.val + 1, h⟩) / 2
        else m.elemSize i / 2 :=
  rfl

/-- Entries of `M_h` equal columns `1, …, κ` of `\tilde{M}_h`. -/
theorem massMatrix_apply_eq_tildeMassMatrix {κ : ℕ} (m : SpatialMesh κ) (i j : Fin κ) :
    massMatrix m i j = tildeMassMatrix m i j.succ := by
  rw [massMatrix, Matrix.diagonal_apply, tildeMassMatrix_apply_succ_col]

/-- Strict positivity of every diagonal entry of `M_h`. -/
theorem massMatrix_diag_pos {κ : ℕ} (m : SpatialMesh κ) (i : Fin κ) :
    0 < massMatrix m i i := by
  simp only [massMatrix, Matrix.diagonal_apply_eq]
  split_ifs with h
  · linarith [m.elemSize_pos i, m.elemSize_pos ⟨i.val + 1, h⟩]
  · linarith [m.elemSize_pos i]

/-- Componentwise matrix-vector product `(M_h v)_i = (M_h)_{ii} v_i`. -/
theorem massMatrix_mulVec_apply {κ : ℕ} (m : SpatialMesh κ) (v : Fin κ → ℝ) (i : Fin κ) :
    (massMatrix m *ᵥ v) i = massMatrix m i i * v i := by
  simp only [massMatrix, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

/-- Invertibility (`IsUnit`) of the diagonal lumped mass matrix `M_h`. -/
theorem isUnit_massMatrix {κ : ℕ} (m : SpatialMesh κ) : IsUnit (massMatrix m) := by
  rw [massMatrix, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  rw [isUnit_iff_ne_zero]
  have hpos : 0 < massMatrix m i i := massMatrix_diag_pos m i
  simp only [massMatrix, Matrix.diagonal_apply_eq] at hpos
  exact hpos.ne'

/-- Left multiplication by `A⁻¹` cancels `A *ᵥ x` whenever `IsUnit A`. -/
theorem inv_mulVec_mulVec {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) (x : n → ℝ) : A⁻¹ *ᵥ (A *ᵥ x) = x := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul hdet, Matrix.one_mulVec]

/-- Left multiplication by `A` cancels `A⁻¹ *ᵥ y` whenever `IsUnit A`. -/
theorem mulVec_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) (y : n → ℝ) : A *ᵥ (A⁻¹ *ᵥ y) = y := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv hdet, Matrix.one_mulVec]

/-- Temporal term identity `\mathbf{A}` (`eq:sol_to_disc_first_Scalprod`, `lines 374–426`):
`((e^{n+1} - e^n) / Δt, φ_{i+1})_h = (1 / Δt) (M_h (η^{n+1} - η^n))_i`. -/
theorem lumpedInner_diff_hatBasis_eq_massMatrix {κ : ℕ} (m : SpatialMesh κ) (Δt : ℝ)
    (η_prev η_next : Fin (κ + 1) → ℝ) (i : Fin κ) :
    lumpedInner m (fun x ↦ (p1Expand m η_next x - p1Expand m η_prev x) / Δt)
        (hatBasis m i.succ) =
      (1 / Δt) * (massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev)) i := by
  let c : Fin (κ + 1) → ℝ := fun j ↦ (η_next j - η_prev j) / Δt
  have hlin : lumpedInner m (fun x ↦ (p1Expand m η_next x - p1Expand m η_prev x) / Δt)
      (hatBasis m i.succ) =
      ∑ j : Fin (κ + 1), c j * tildeMassMatrix m i j := by
    rw [lumpedInner_eq_trapezoid]
    have hcoeff : ∀ x : ℝ, (p1Expand m η_next x - p1Expand m η_prev x) / Δt =
        ∑ j : Fin (κ + 1), c j * hatBasis m j x := by
      intro x
      simp only [p1Expand_def, c, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hcoeff, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tildeMassMatrix_apply, lumpedInner_comm, lumpedInner_eq_trapezoid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hlin, Fin.sum_univ_succ, tildeMassMatrix_apply_zero_col, mul_zero, zero_add]
  simp_rw [← massMatrix_apply_eq_tildeMassMatrix]
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [c, Pi.sub_apply, Fin.tail]
  ring

/-! ### 2. Element Heat Flux `Q_j` and Appendix A Derivation -/

/-- Elementwise discrete negative heat flux `Q_j(γ) := (k_j(γ_j) γ_j - k_j(γ_{j-1}) γ_{j-1}) / h_j`
(`Def:Q`, `Manip:Q`, `lines 446–454`). -/
noncomputable def elementFlux {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (γ : Fin (κ + 1) → ℝ) (j : Fin κ) : ℝ :=
  (elemThermalCond d j (γ j.succ) * γ j.succ -
    elemThermalCond d j (γ j.castSucc) * γ j.castSucc) / m.elemSize j

/-- Definitional unfolding of `elementFlux`. -/
theorem elementFlux_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (γ : Fin (κ + 1) → ℝ) (j : Fin κ) :
    elementFlux m d γ j =
      (elemThermalCond d j (γ j.succ) * γ j.succ -
        elemThermalCond d j (γ j.castSucc) * γ j.castSucc) / m.elemSize j := rfl

private lemma ae_Ioo_of_Ioc {a b : ℝ} :
    ∀ᵐ x ∂(volume.restrict (Ioc a b)), x ∈ Ioo a b := by
  have hb : ({b} : Set ℝ)ᶜ ∈ ae volume :=
    (Set.finite_singleton b).countable.ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hb] with x hx hxb
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma integral_elemThermalCond_const_of_lt {κ : ℕ} (d : DiscreteSoilData κ) (j : Fin κ)
    {L : ℝ → ℝ} {p q s : ℝ} (hpq : p ≤ q) (hneg : ∀ x ∈ Ioo p q, L x < 0) :
    IntervalIntegrable (fun x ↦ elemThermalCond d j (L x) * s) volume p q ∧
      (∫ x in p..q, elemThermalCond d j (L x) * s) = (q - p) * (d.k_f j * s) := by
  have hae : (fun x ↦ elemThermalCond d j (L x) * s) =ᶠ[ae (volume.restrict (uIoc p q))]
      fun _ ↦ d.k_f j * s := by
    rw [uIoc_of_le hpq]
    filter_upwards [ae_Ioo_of_Ioc] with x hxoo
    rw [elemThermalCond_def, thermalCond_of_neg (hneg x hxoo)]
  refine ⟨intervalIntegrable_const.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma integral_elemThermalCond_const_of_pos {κ : ℕ} (d : DiscreteSoilData κ) (j : Fin κ)
    {L : ℝ → ℝ} {p q s : ℝ} (hpq : p ≤ q) (hpos : ∀ x ∈ Ioo p q, 0 < L x) :
    IntervalIntegrable (fun x ↦ elemThermalCond d j (L x) * s) volume p q ∧
      (∫ x in p..q, elemThermalCond d j (L x) * s) = (q - p) * (d.k_u j * s) := by
  have hae : (fun x ↦ elemThermalCond d j (L x) * s) =ᶠ[ae (volume.restrict (uIoc p q))]
      fun _ ↦ d.k_u j * s := by
    rw [uIoc_of_le hpq]
    filter_upwards [ae_Ioo_of_Ioc] with x hxoo
    rw [elemThermalCond_def, thermalCond_of_pos (hpos x hxoo)]
  refine ⟨intervalIntegrable_const.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
    intervalIntegral.integral_const, smul_eq_mul]

/-- Exact element integral identity (`eq:sol_to_discr_weight`, `Manip:Q`,
Appendix A `lines 884–924`) together with interval integrability on `[x_{j-1}, x_j]`:
`∫_{x_{j-1}}^{x_j} k_j(u_h(x)) u_h'(x) dx = k_j(γ_j) γ_j - k_j(γ_{j-1}) γ_{j-1}`,
valid across all sign combinations (same strict sign, zero boundary values, and interior phase
change). -/
theorem intervalIntegrable_and_integral_elemThermalCond_mul_deriv {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ) (j : Fin κ) :
    IntervalIntegrable
        (fun x ↦ elemThermalCond d j (p1Expand m γ x) * deriv (p1Expand m γ) x)
        volume (m.x j.castSucc) (m.x j.succ) ∧
      (∫ x in m.x j.castSucc..m.x j.succ,
        elemThermalCond d j (p1Expand m γ x) * deriv (p1Expand m γ) x) =
        elemThermalCond d j (γ j.succ) * γ j.succ -
          elemThermalCond d j (γ j.castSucc) * γ j.castSucc := by
  let a : ℝ := m.x j.castSucc
  let b : ℝ := m.x j.succ
  let h : ℝ := m.elemSize j
  let u₀ : ℝ := γ j.castSucc
  let u₁ : ℝ := γ j.succ
  let slope : ℝ := (u₁ - u₀) / h
  let L : ℝ → ℝ := fun x ↦ u₀ + ((x - a) / h) * (u₁ - u₀)
  have hab : a ≤ b := (m.hx_mono j.castSucc_lt_succ).le
  have hh_pos : 0 < h := m.elemSize_pos j
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hba : b - a = h := rfl
  have hae : (fun x ↦ elemThermalCond d j (p1Expand m γ x) * deriv (p1Expand m γ) x) =ᶠ[
      ae (volume.restrict (uIoc a b))] fun x ↦ elemThermalCond d j (L x) * slope := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_Ioo_of_Ioc] with x hxoo
    rw [p1Expand_eq_on_elem m γ j (Ioo_subset_Icc_self hxoo),
      (hasDerivAt_p1Expand_elem m γ j hxoo).deriv]
  suffices hgoal :
      IntervalIntegrable (fun x ↦ elemThermalCond d j (L x) * slope) volume a b ∧
        (∫ x in a..b, elemThermalCond d j (L x) * slope) =
          elemThermalCond d j u₁ * u₁ - elemThermalCond d j u₀ * u₀ by
    refine ⟨hgoal.1.congr_ae hae.symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae), hgoal.2]
  by_cases heq : u₀ = u₁
  · have hsl : slope = 0 := by simp [slope, heq]
    have hfun : (fun x ↦ elemThermalCond d j (L x) * slope) = fun _ ↦ 0 := by
      ext x; simp [hsl]
    rw [hfun, heq, sub_self]
    exact ⟨intervalIntegrable_const, by simp⟩
  · by_cases hnonpos : u₀ ≤ 0 ∧ u₁ ≤ 0
    · have hL_neg : ∀ x ∈ Ioo a b, L x < 0 := by
        intro x hx
        have ht0 : 0 < (x - a) / h := div_pos (sub_pos.mpr hx.1) hh_pos
        have ht1 : (x - a) / h < 1 := (div_lt_one hh_pos).mpr (sub_lt_sub_right hx.2 a)
        dsimp only [L]
        rcases lt_or_eq_of_le hnonpos.1 with hu₀ | hu₀_eq
        · nlinarith [hnonpos.2]
        · have hu₁ : u₁ < 0 := lt_of_le_of_ne hnonpos.2 fun h1 ↦ heq (hu₀_eq.trans h1.symm)
          nlinarith
      obtain ⟨hint, hval⟩ := integral_elemThermalCond_const_of_lt d j hab hL_neg
      refine ⟨hint, ?_⟩
      rw [hval, hba]
      have hk0 : elemThermalCond d j u₀ * u₀ = d.k_f j * u₀ := by
        rcases lt_or_eq_of_le hnonpos.1 with hu₀ | hu₀_eq
        · rw [elemThermalCond_def, thermalCond_of_neg hu₀]
        · simp only [hu₀_eq, mul_zero]
      have hk1 : elemThermalCond d j u₁ * u₁ = d.k_f j * u₁ := by
        rcases lt_or_eq_of_le hnonpos.2 with hu₁ | hu₁_eq
        · rw [elemThermalCond_def, thermalCond_of_neg hu₁]
        · simp only [hu₁_eq, mul_zero]
      rw [hk0, hk1]
      dsimp only [slope]
      field_simp [hh_ne]
    · by_cases hnonneg : 0 ≤ u₀ ∧ 0 ≤ u₁
      · have hL_pos : ∀ x ∈ Ioo a b, 0 < L x := by
          intro x hx
          have ht0 : 0 < (x - a) / h := div_pos (sub_pos.mpr hx.1) hh_pos
          have ht1 : (x - a) / h < 1 := (div_lt_one hh_pos).mpr (sub_lt_sub_right hx.2 a)
          dsimp only [L]
          rcases lt_or_eq_of_le hnonneg.1 with hu₀ | hu₀_eq
          · nlinarith [hnonneg.2]
          · have hu₁ : 0 < u₁ := lt_of_le_of_ne hnonneg.2 fun h1 ↦ heq (hu₀_eq.symm.trans h1)
            nlinarith
        obtain ⟨hint, hval⟩ := integral_elemThermalCond_const_of_pos d j hab hL_pos
        refine ⟨hint, ?_⟩
        rw [hval, hba]
        have hk0 : elemThermalCond d j u₀ * u₀ = d.k_u j * u₀ := by
          rcases lt_or_eq_of_le hnonneg.1 with hu₀ | hu₀_eq
          · rw [elemThermalCond_def, thermalCond_of_pos hu₀]
          · simp only [← hu₀_eq, mul_zero]
        have hk1 : elemThermalCond d j u₁ * u₁ = d.k_u j * u₁ := by
          rcases lt_or_eq_of_le hnonneg.2 with hu₁ | hu₁_eq
          · rw [elemThermalCond_def, thermalCond_of_pos hu₁]
          · simp only [← hu₁_eq, mul_zero]
        rw [hk0, hk1]
        dsimp only [slope]
        field_simp [hh_ne]
      · let c : ℝ := a + h * (-u₀ / (u₁ - u₀))
        have hdiff_ne : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        have hca : c - a = h * (-u₀ / (u₁ - u₀)) := by dsimp only [c]; ring
        have hbc : b - c = h * (u₁ / (u₁ - u₀)) := by
          have : b = a + h := by dsimp only [h, a, b]; rw [SpatialMesh.elemSize_def]; ring
          rw [this]
          dsimp only [c]
          field_simp [hdiff_ne]
          ring
        rcases lt_or_ge u₀ 0 with hu₀_neg | hu₀_nonneg
        · have hu₁_pos : 0 < u₁ := by
            by_contra hle; push Not at hle; exact hnonpos ⟨hu₀_neg.le, hle⟩
          have hdiff_pos : 0 < u₁ - u₀ := sub_pos.mpr (hu₀_neg.trans hu₁_pos)
          have hac_lt : a < c := by
            have hfrac : 0 < -u₀ / (u₁ - u₀) := div_pos (neg_pos.mpr hu₀_neg) hdiff_pos
            linarith [mul_pos hh_pos hfrac]
          have hcb_lt : c < b := by
            have hfrac : 0 < u₁ / (u₁ - u₀) := div_pos hu₁_pos hdiff_pos
            linarith [mul_pos hh_pos hfrac]
          have hL_left : ∀ x ∈ Ioo a c, L x < 0 := by
            intro x hx
            have hx_lt : (x - a) / h < -u₀ / (u₁ - u₀) := by
              rw [div_lt_iff₀ hh_pos]
              have : x - a < c - a := sub_lt_sub_right hx.2 a
              rw [hca] at this
              linarith
            have hmul : ((x - a) / h) * (u₁ - u₀) < (-u₀ / (u₁ - u₀)) * (u₁ - u₀) :=
              mul_lt_mul_of_pos_right hx_lt hdiff_pos
            rw [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
            dsimp only [L]; linarith
          have hL_right : ∀ x ∈ Ioo c b, 0 < L x := by
            intro x hx
            have hx_gt : -u₀ / (u₁ - u₀) < (x - a) / h := by
              rw [lt_div_iff₀ hh_pos]
              have : c - a < x - a := sub_lt_sub_right hx.1 a
              rw [hca] at this
              linarith
            have hmul : (-u₀ / (u₁ - u₀)) * (u₁ - u₀) < ((x - a) / h) * (u₁ - u₀) :=
              mul_lt_mul_of_pos_right hx_gt hdiff_pos
            rw [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
            dsimp only [L]; linarith
          obtain ⟨hint1, hval1⟩ := integral_elemThermalCond_const_of_lt d j hac_lt.le hL_left
          obtain ⟨hint2, hval2⟩ := integral_elemThermalCond_const_of_pos d j hcb_lt.le hL_right
          refine ⟨hint1.trans hint2, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2,
            hca, hbc]
          simp only [elemThermalCond_def]
          rw [thermalCond_of_neg hu₀_neg, thermalCond_of_pos hu₁_pos]
          dsimp only [slope]
          field_simp [hh_ne, hdiff_pos.ne']
          ring
        · have hu₁_neg : u₁ < 0 := by
            by_contra hle; push Not at hle; exact hnonneg ⟨hu₀_nonneg, hle⟩
          have hu₀_pos : 0 < u₀ :=
            lt_of_le_of_ne hu₀_nonneg fun h0 ↦ hnonpos ⟨h0.ge, hu₁_neg.le⟩
          have hdiff_neg : u₁ - u₀ < 0 := sub_neg.mpr (hu₁_neg.trans hu₀_pos)
          have hac_lt : a < c := by
            have hfrac : 0 < -u₀ / (u₁ - u₀) :=
              div_pos_of_neg_of_neg (neg_neg_of_pos hu₀_pos) hdiff_neg
            linarith [mul_pos hh_pos hfrac]
          have hcb_lt : c < b := by
            have hfrac : 0 < u₁ / (u₁ - u₀) := div_pos_of_neg_of_neg hu₁_neg hdiff_neg
            linarith [mul_pos hh_pos hfrac]
          have hL_left : ∀ x ∈ Ioo a c, 0 < L x := by
            intro x hx
            have hx_lt : (x - a) / h < -u₀ / (u₁ - u₀) := by
              rw [div_lt_iff₀ hh_pos]
              have : x - a < c - a := sub_lt_sub_right hx.2 a
              rw [hca] at this
              linarith
            have hmul : (-u₀ / (u₁ - u₀)) * (u₁ - u₀) < ((x - a) / h) * (u₁ - u₀) :=
              mul_lt_mul_of_neg_right hx_lt hdiff_neg
            rw [div_mul_cancel₀ _ hdiff_neg.ne] at hmul
            dsimp only [L]; linarith
          have hL_right : ∀ x ∈ Ioo c b, L x < 0 := by
            intro x hx
            have hx_gt : -u₀ / (u₁ - u₀) < (x - a) / h := by
              rw [lt_div_iff₀ hh_pos]
              have : c - a < x - a := sub_lt_sub_right hx.1 a
              rw [hca] at this
              linarith
            have hmul : ((x - a) / h) * (u₁ - u₀) < (-u₀ / (u₁ - u₀)) * (u₁ - u₀) :=
              mul_lt_mul_of_neg_right hx_gt hdiff_neg
            rw [div_mul_cancel₀ _ hdiff_neg.ne] at hmul
            dsimp only [L]; linarith
          obtain ⟨hint1, hval1⟩ := integral_elemThermalCond_const_of_pos d j hac_lt.le hL_left
          obtain ⟨hint2, hval2⟩ := integral_elemThermalCond_const_of_lt d j hcb_lt.le hL_right
          refine ⟨hint1.trans hint2, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2,
            hca, hbc]
          simp only [elemThermalCond_def]
          rw [thermalCond_of_pos hu₀_pos, thermalCond_of_neg hu₁_neg]
          dsimp only [slope]
          field_simp [hh_ne, hdiff_neg.ne]
          ring

/-- Exact element integral identity (`eq:sol_to_discr_weight`, `Manip:Q`,
Appendix A `lines 884–924`):
`∫_{x_{j-1}}^{x_j} k_j(u_h(x)) u_h'(x) dx = k_j(γ_j) γ_j - k_j(γ_{j-1}) γ_{j-1}`. -/
theorem integral_elemThermalCond_mul_deriv_eq {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ) (j : Fin κ) :
    (∫ x in m.x j.castSucc..m.x j.succ,
      elemThermalCond d j (p1Expand m γ x) * deriv (p1Expand m γ) x) =
      elemThermalCond d j (γ j.succ) * γ j.succ -
        elemThermalCond d j (γ j.castSucc) * γ j.castSucc :=
  (intervalIntegrable_and_integral_elemThermalCond_mul_deriv m d γ j).2

private noncomputable def elemBasisCoeff {κ : ℕ} (m : SpatialMesh κ) (i j : Fin κ) : ℝ :=
  ((if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0)) / m.elemSize j

private lemma spatialThermalCond_mul_deriv_hatBasis_eq_on_elemOpen {κ : ℕ}
    (m : SpatialMesh κ) (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ)
    (i j : Fin κ) {x : ℝ} (hxoo : x ∈ m.elemOpen j) :
    spatialThermalCond m d (p1Expand m γ x) x *
        deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x =
      elemBasisCoeff m i j *
        (elemThermalCond d j (p1Expand m γ x) * deriv (p1Expand m γ) x) := by
  rw [spatialThermalCond_eq_of_mem_elemOpen m d _ hxoo,
    (hasDerivAt_hatBasis_elem m i.succ j hxoo).deriv]
  have hsucc : (j.succ = i.succ) ↔ (j = i) := Fin.succ_inj
  have hcast : (j.castSucc = i.succ) ↔ (j.val = i.val + 1) := by simp [Fin.ext_iff]
  simp only [elemBasisCoeff, hsucc, hcast]
  ring

private lemma ae_spatialThermalCond_mul_deriv_hatBasis_elem {κ : ℕ}
    (m : SpatialMesh κ) (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ) (i j : Fin κ) :
    (fun x ↦ spatialThermalCond m d (p1Expand m γ x) x *
        deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x) =ᶠ[
      ae (volume.restrict (uIoc (m.x j.castSucc) (m.x j.succ)))]
    fun x ↦ elemBasisCoeff m i j *
      (elemThermalCond d j (p1Expand m γ x) * deriv (p1Expand m γ) x) := by
  rw [uIoc_of_le (m.hx_mono j.castSucc_lt_succ).le]
  filter_upwards [ae_Ioo_of_Ioc] with x hxoo
  exact spatialThermalCond_mul_deriv_hatBasis_eq_on_elemOpen m d γ i j hxoo

private lemma intervalIntegrable_spatialThermalCond_mul_deriv_hatBasis_elem {κ : ℕ}
    (m : SpatialMesh κ) (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ) (i j : Fin κ) :
    IntervalIntegrable
      (fun x ↦ spatialThermalCond m d (p1Expand m γ x) x *
        deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x)
      volume (m.x j.castSucc) (m.x j.succ) :=
  ((intervalIntegrable_and_integral_elemThermalCond_mul_deriv m d γ j).1.const_mul
    (elemBasisCoeff m i j)).congr_ae (ae_spatialThermalCond_mul_deriv_hatBasis_elem m d γ i j).symm

/-- Elementwise flux contribution against a test basis derivative `(φ_{i+1})_x`
(`eq:sol_to_disc_secScal`, `lines 434–455`):
`∫_{T_j} k(u_h) (u_h)_x (φ_{i+1})_x dx = (δ_{j, i} - δ_{j, i+1}) Q_j(γ)`. -/
theorem integral_elemThermalCond_mul_deriv_hatBasis_eq {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ) (i j : Fin κ) :
    (∫ x in m.x j.castSucc..m.x j.succ,
      spatialThermalCond m d (p1Expand m γ x) x *
        deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x) =
      ((if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0)) *
        elementFlux m d γ j := by
  rw [intervalIntegral.integral_congr_ae
        (ae_imp_of_ae_restrict (ae_spatialThermalCond_mul_deriv_hatBasis_elem m d γ i j)),
    intervalIntegral.integral_const_mul, integral_elemThermalCond_mul_deriv_eq]
  dsimp only [elemBasisCoeff, elementFlux]
  ring

/-! ### 3. Nonlinear Flux Operators `F`, `F^n`, and Nodal Map `\mathcal{B}` -/

/-- Assembled spatial flux operator `F : ℝ^{κ + 1} → ℝ^κ` (`eq:alg_F_def`, `lines 462–481`):
`F_i(γ) = Q_i(γ) - Q_{i+1}(γ)` for `i + 1 < κ`, and `F_κ(γ) = Q_κ(γ)`. -/
noncomputable def fluxOp {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (γ : Fin (κ + 1) → ℝ) (i : Fin κ) : ℝ :=
  if h : i.val + 1 < κ then elementFlux m d γ i - elementFlux m d γ ⟨i.val + 1, h⟩
  else elementFlux m d γ i

/-- Global spatial integral `(k(u_h)(u_h)_x, (φ_{i+1})_x)_{L²(0, D)} = F_i(γ)` (`eq:alg_F_def`,
`lines 456–468`). -/
theorem integral_spatialThermalCond_mul_deriv_hatBasis_eq {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (γ : Fin (κ + 1) → ℝ) (i : Fin κ) :
    (∫ x in (0 : ℝ)..m.D,
      spatialThermalCond m d (p1Expand m γ x) x *
        deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x) =
      fluxOp m d γ i := by
  let g : ℝ → ℝ := fun x ↦
    spatialThermalCond m d (p1Expand m γ x) x *
      deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x
  let a : ℕ → ℝ := fun r ↦ if hr : r < κ + 1 then m.x ⟨r, hr⟩ else m.D
  have ha : ∀ r (hr : r < κ + 1), a r = m.x ⟨r, hr⟩ := fun r hr ↦ dite_eq_left hr
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := g) (n := κ)
    fun r hr ↦ by
      rw [ha r (by omega), ha (r + 1) (by omega)]
      exact intervalIntegrable_spatialThermalCond_mul_deriv_hatBasis_elem m d γ i ⟨r, hr⟩
  rw [ha 0 (by omega), ha κ (by omega)] at hsum
  have h0 : (⟨0, by omega⟩ : Fin (κ + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨κ, by omega⟩ : Fin (κ + 1)) = Fin.last κ := Fin.ext rfl
  rw [h0, hlast, m.hx0, m.hxD] at hsum
  let ft : ℕ → ℝ := fun r ↦ if hr : r < κ then
    ((if (⟨r, hr⟩ : Fin κ) = i then 1 else 0) -
      (if r = i.val + 1 then 1 else 0)) * elementFlux m d γ ⟨r, hr⟩ else 0
  have hft :
      (∑ j : Fin κ, ((if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0)) *
        elementFlux m d γ j) = ∑ j : Fin κ, ft j.val :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp only [ft]; rw [dite_eq_left j.isLt]
  have hdecomp : (∫ x in (0 : ℝ)..m.D, g x) =
      ∑ j : Fin κ, ((if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0)) *
        elementFlux m d γ j := by
    rw [← hsum, hft, Fin.sum_univ_eq_sum_range ft κ]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    dsimp only [ft]
    rw [dite_eq_left hr]
    have heq : (∫ x in a r..a (r + 1), g x) =
        ∫ x in m.x (⟨r, hr⟩ : Fin κ).castSucc..m.x (⟨r, hr⟩ : Fin κ).succ, g x := by
      rw [ha r (by omega), ha (r + 1) (by omega)]; rfl
    rw [heq]
    exact integral_elemThermalCond_mul_deriv_hatBasis_eq m d γ i ⟨r, hr⟩
  rw [hdecomp]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hfirst : (∑ j : Fin κ, (if j = i then (1 : ℝ) else 0) * elementFlux m d γ j) =
      elementFlux m d γ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hfirst, fluxOp]
  by_cases hlt : i.val + 1 < κ
  · rw [dite_eq_left hlt]
    let j₁ : Fin κ := ⟨i.val + 1, hlt⟩
    have hsecond : (∑ j : Fin κ, (if j.val = i.val + 1 then (1 : ℝ) else 0) *
        elementFlux m d γ j) = elementFlux m d γ j₁ := by
      rw [Finset.sum_eq_single j₁]
      · simp [j₁]
      · intro j _ hjj₁
        have hne : j.val ≠ i.val + 1 := fun h ↦ hjj₁ (Fin.ext h)
        simp [hne]
      · intro hj₁; exact absurd (Finset.mem_univ j₁) hj₁
    rw [hsecond]
  · rw [dite_eq_right hlt]
    have hsecond : (∑ j : Fin κ, (if j.val = i.val + 1 then (1 : ℝ) else 0) *
        elementFlux m d γ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.val ≠ i.val + 1 := by omega
      simp [hne]
    rw [hsecond, sub_zero]

/-- Nodal enthalpy-to-temperature operator `\mathcal{B}(η)_i := β(η_i, x_{i+1})` at interior/right
nodes `i ∈ {0, …, κ - 1}` (`line 490`). -/
noncomputable def nodalBeta {κ : ℕ} (d : DiscreteSoilData κ) (η : Fin κ → ℝ) (i : Fin κ) : ℝ :=
  enthalpyTemp (d.c_f i.succ) (d.c_u i.succ) (d.L i.succ) (η i)

/-- Time-step boundary-coupled flux operator `F^n(x) := F([s^n; x])` (`eq:alg_F^n`,
`lines 497–500`). -/
noncomputable def stepFluxOp {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (s : ℝ) (x : Fin κ → ℝ) : Fin κ → ℝ :=
  fluxOp m d (Fin.cons s x)

/-- Node-wise equivalence for the constitutive and Dirichlet conditions (`eq:fully_discr_beta`,
`lines 492–496`): `u_h(0) = s` and `u_h = Π_h(β_h(e_h))` hold if and only if
`γ = [s; \mathcal{B}(η)]` and `β(η_0, x_0) = s`. -/
theorem p1Expand_eq_interpVh_discreteEnthalpyTemp_iff {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (s : ℝ) (γ η_full : Fin (κ + 1) → ℝ) (η : Fin κ → ℝ)
    (hη : Fin.tail η_full = η) :
    p1Expand m γ 0 = s ∧
        p1Expand m γ =
          interpVh m (fun x ↦ discreteEnthalpyTemp m d (p1Expand m η_full x) x) ↔
      γ = Fin.cons s (nodalBeta d η) ∧
        enthalpyTemp (d.c_f 0) (d.c_u 0) (d.L 0) (η_full 0) = s := by
  constructor
  · rintro ⟨h0, heq⟩
    have hγ0 : γ 0 = s := by rwa [← m.hx0, p1Expand_node] at h0
    have hnode0 : γ 0 = enthalpyTemp (d.c_f 0) (d.c_u 0) (d.L 0) (η_full 0) := by
      have h := congr_fun heq (m.x 0)
      simpa [p1Expand_node, interpVh_node, discreteEnthalpyTemp_node] using h
    refine ⟨?_, hnode0.symm.trans hγ0⟩
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [hγ0]
    · intro i
      have hi := congr_fun heq (m.x i.succ)
      simp only [p1Expand_node, interpVh_node, discreteEnthalpyTemp_node] at hi
      have htail : η_full i.succ = η i := congr_fun hη i
      simp [nodalBeta, hi, htail]
  · rintro ⟨hγ, hbdry⟩
    refine ⟨?_, ?_⟩
    · rw [← m.hx0, p1Expand_node, hγ, Fin.cons_zero]
    · refine p1Expand_eq_of_node_eq m fun j ↦ ?_
      refine Fin.cases ?_ ?_ j
      · simp [p1Expand_node, discreteEnthalpyTemp_node, hγ, hbdry]
      · intro i
        have htail : η_full i.succ = η i := congr_fun hη i
        simp [p1Expand_node, discreteEnthalpyTemp_node, hγ, nodalBeta, htail]

/-! ### 4. Algebraic System Equivalence and Explicit Euler (`θ = 0`) -/

private lemma intervalIntegrable_zero_D_of_elem {κ : ℕ} (m : SpatialMesh κ) {f : ℝ → ℝ}
    (hf : ∀ j : Fin κ, IntervalIntegrable f volume (m.x j.castSucc) (m.x j.succ)) :
    IntervalIntegrable f volume (0 : ℝ) m.D := by
  let a : ℕ → ℝ := fun r ↦ if hr : r < κ + 1 then m.x ⟨r, hr⟩ else m.D
  have ha : ∀ r (hr : r < κ + 1), a r = m.x ⟨r, hr⟩ := fun r hr ↦ dite_eq_left hr
  have h0 : (⟨0, by omega⟩ : Fin (κ + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨κ, by omega⟩ : Fin (κ + 1)) = Fin.last κ := Fin.ext rfl
  rw [← m.hx0, ← m.hxD, ← h0, ← hlast, ← ha 0 (by omega), ← ha κ (by omega)]
  refine IntervalIntegrable.trans_iterate fun r hr ↦ ?_
  rw [ha r (by omega), ha (r + 1) (by omega)]
  exact hf ⟨r, hr⟩

private lemma ae_mul_deriv_p1ZeroExpand_elem {κ : ℕ} (m : SpatialMesh κ)
    (W : ℝ → ℝ) (c_φ : Fin κ → ℝ) (j : Fin κ) :
    (fun x ↦ W x * deriv (p1ZeroExpand m c_φ) x) =ᶠ[
      ae (volume.restrict (uIoc (m.x j.castSucc) (m.x j.succ)))]
    fun x ↦ ∑ i : Fin κ, c_φ i * (W x * deriv (hatBasis m i.succ) x) := by
  rw [uIoc_of_le (m.hx_mono j.castSucc_lt_succ).le]
  filter_upwards [ae_Ioo_of_Ioc] with x hxoo
  have hsum_hd : HasDerivAt (p1ZeroExpand m c_φ)
      (∑ i : Fin κ, c_φ i * deriv (hatBasis m i.succ) x) x := by
    have hfn : p1ZeroExpand m c_φ = fun y ↦ ∑ i : Fin κ, c_φ i * hatBasis m i.succ y := by
      ext y; simp [p1ZeroExpand_def]
    rw [hfn]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    rw [(hasDerivAt_hatBasis_elem m i.succ j hxoo).deriv]
    exact (hasDerivAt_hatBasis_elem m i.succ j hxoo).const_mul (c_φ i)
  rw [hsum_hd.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Elementwise integral linearity for testing against `p1ZeroExpand m c_φ` (`line 364`). -/
private theorem integral_weighted_deriv_p1ZeroExpand {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (θ : ℝ) (γ_prev γ_next : Fin (κ + 1) → ℝ) (c_φ : Fin κ → ℝ) :
    (∫ x in (0 : ℝ)..m.D,
      ((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
          deriv (p1Expand m γ_prev) x +
        θ * spatialThermalCond m d (p1Expand m γ_next x) x *
          deriv (p1Expand m γ_next) x) * deriv (p1ZeroExpand m c_φ) x) =
      ∑ i : Fin κ, c_φ i *
        (∫ x in (0 : ℝ)..m.D,
          ((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
              deriv (p1Expand m γ_prev) x +
            θ * spatialThermalCond m d (p1Expand m γ_next x) x *
              deriv (p1Expand m γ_next) x) * deriv (hatBasis m i.succ) x) := by
  let W : ℝ → ℝ := fun x ↦
    (1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
        deriv (p1Expand m γ_prev) x +
      θ * spatialThermalCond m d (p1Expand m γ_next x) x *
        deriv (p1Expand m γ_next) x
  have hint_elem : ∀ (i : Fin κ) (j : Fin κ),
      IntervalIntegrable (fun x ↦ c_φ i * (W x * deriv (hatBasis m i.succ) x))
        volume (m.x j.castSucc) (m.x j.succ) := by
    intro i j
    have hae :
        (fun x ↦ (c_φ i * elemBasisCoeff m i j) *
          ((1 - θ) * (elemThermalCond d j (p1Expand m γ_prev x) *
              deriv (p1Expand m γ_prev) x) +
            θ * (elemThermalCond d j (p1Expand m γ_next x) *
              deriv (p1Expand m γ_next) x))) =ᶠ[
          ae (volume.restrict (uIoc (m.x j.castSucc) (m.x j.succ)))]
        fun x ↦ c_φ i * (W x * deriv (hatBasis m i.succ) x) := by
      rw [uIoc_of_le (m.hx_mono j.castSucc_lt_succ).le]
      filter_upwards [ae_Ioo_of_Ioc] with x hxoo
      have hp := spatialThermalCond_mul_deriv_hatBasis_eq_on_elemOpen m d γ_prev i j hxoo
      have hn := spatialThermalCond_mul_deriv_hatBasis_eq_on_elemOpen m d γ_next i j hxoo
      dsimp only [W] at hp hn ⊢
      calc (c_φ i * elemBasisCoeff m i j) *
            ((1 - θ) * (elemThermalCond d j (p1Expand m γ_prev x) *
                deriv (p1Expand m γ_prev) x) +
              θ * (elemThermalCond d j (p1Expand m γ_next x) *
                deriv (p1Expand m γ_next) x))
          = c_φ i * ((1 - θ) * (elemBasisCoeff m i j *
                (elemThermalCond d j (p1Expand m γ_prev x) * deriv (p1Expand m γ_prev) x)) +
              θ * (elemBasisCoeff m i j *
                (elemThermalCond d j (p1Expand m γ_next x) * deriv (p1Expand m γ_next) x))) := by
            ring
        _ = c_φ i * (((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
                deriv (p1Expand m γ_prev) x +
              θ * spatialThermalCond m d (p1Expand m γ_next x) x *
                deriv (p1Expand m γ_next) x) * deriv (hatBasis m i.succ) x) := by
            rw [← hp, ← hn]
            ring
    have h1 := (intervalIntegrable_and_integral_elemThermalCond_mul_deriv m d γ_prev j).1
    have h2 := (intervalIntegrable_and_integral_elemThermalCond_mul_deriv m d γ_next j).1
    exact (((h1.const_mul (1 - θ)).add (h2.const_mul θ)).const_mul
      (c_φ i * elemBasisCoeff m i j)).congr_ae hae
  have hint_full : ∀ i : Fin κ,
      IntervalIntegrable (fun x ↦ c_φ i * (W x * deriv (hatBasis m i.succ) x))
        volume (0 : ℝ) m.D :=
    fun i ↦ intervalIntegrable_zero_D_of_elem m fun j ↦ hint_elem i j
  have hint_sum_elem : ∀ j : Fin κ,
      IntervalIntegrable
        (fun x ↦ ∑ i : Fin κ, c_φ i * (W x * deriv (hatBasis m i.succ) x))
        volume (m.x j.castSucc) (m.x j.succ) := by
    intro j
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_elem i j using 1
    ext x
    simp
  let a : ℕ → ℝ := fun r ↦ if hr : r < κ + 1 then m.x ⟨r, hr⟩ else m.D
  have ha : ∀ r (hr : r < κ + 1), a r = m.x ⟨r, hr⟩ := fun r hr ↦ dite_eq_left hr
  have h0 : (⟨0, by omega⟩ : Fin (κ + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨κ, by omega⟩ : Fin (κ + 1)) = Fin.last κ := Fin.ext rfl
  have hcongr_full :
      (∫ x in (0 : ℝ)..m.D, W x * deriv (p1ZeroExpand m c_φ) x) =
      ∫ x in (0 : ℝ)..m.D, ∑ i : Fin κ, c_φ i * (W x * deriv (hatBasis m i.succ) x) := by
    have hsplit_lhs := intervalIntegral.sum_integral_adjacent_intervals (a := a)
      (f := fun x ↦ W x * deriv (p1ZeroExpand m c_φ) x) (n := κ)
      fun r hr ↦ by
        rw [ha r (by omega), ha (r + 1) (by omega)]
        exact (hint_sum_elem ⟨r, hr⟩).congr_ae
          (ae_mul_deriv_p1ZeroExpand_elem m W c_φ ⟨r, hr⟩).symm
    have hsplit_rhs := intervalIntegral.sum_integral_adjacent_intervals (a := a)
      (f := fun x ↦ ∑ i : Fin κ, c_φ i * (W x * deriv (hatBasis m i.succ) x)) (n := κ)
      fun r hr ↦ by
        rw [ha r (by omega), ha (r + 1) (by omega)]
        exact hint_sum_elem ⟨r, hr⟩
    rw [ha 0 (by omega), ha κ (by omega), h0, hlast, m.hx0, m.hxD] at hsplit_lhs hsplit_rhs
    rw [← hsplit_lhs, ← hsplit_rhs]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [ha r (by omega), ha (r + 1) (by omega)]
    exact intervalIntegral.integral_congr_ae
      (ae_imp_of_ae_restrict (ae_mul_deriv_p1ZeroExpand_elem m W c_φ ⟨r, hr⟩))
  change (∫ x in (0 : ℝ)..m.D, W x * deriv (p1ZeroExpand m c_φ) x) =
    ∑ i : Fin κ, c_φ i * ∫ x in (0 : ℝ)..m.D, W x * deriv (hatBasis m i.succ) x
  rw [hcongr_full,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint_full i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact intervalIntegral.integral_const_mul _ _

/-- Equivalence between `IsFullyDiscreteStep` (`eq:space_time_discretized`,
`eq:fully_discr_beta`) and the nonlinear algebraic system (`Proposition` on `line 503`,
`eq:fully_disc_implicit`). -/
theorem isFullyDiscreteStep_iff_nonlinearSystem {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (θ Δt s_prev s_next : ℝ)
    (η_prev γ_prev η_next γ_next : Fin (κ + 1) → ℝ) :
    IsFullyDiscreteStep m d θ Δt s_prev s_next η_prev γ_prev η_next γ_next ↔
      0 ≤ θ ∧ θ ≤ 1 ∧ 0 < Δt ∧
        γ_prev = Fin.cons s_prev (nodalBeta d (Fin.tail η_prev)) ∧
        enthalpyTemp (d.c_f 0) (d.c_u 0) (d.L 0) (η_prev 0) = s_prev ∧
        γ_next = Fin.cons s_next (nodalBeta d (Fin.tail η_next)) ∧
        enthalpyTemp (d.c_f 0) (d.c_u 0) (d.L 0) (η_next 0) = s_next ∧
        (1 / Δt) • (massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev)) =
          -((1 - θ) • stepFluxOp m d s_prev (nodalBeta d (Fin.tail η_prev)) +
            θ • stepFluxOp m d s_next (nodalBeta d (Fin.tail η_next))) := by
  have hprev_iff := p1Expand_eq_interpVh_discreteEnthalpyTemp_iff m d s_prev γ_prev η_prev
    (Fin.tail η_prev) rfl
  have hnext_iff := p1Expand_eq_interpVh_discreteEnthalpyTemp_iff m d s_next γ_next η_next
    (Fin.tail η_next) rfl
  have hvar_iff :
      (∀ c_φ : Fin κ → ℝ,
        lumpedInner m (fun x ↦ (p1Expand m η_next x - p1Expand m η_prev x) / Δt)
          (p1ZeroExpand m c_φ) =
        - ∫ x in (0 : ℝ)..m.D,
          ((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
              deriv (p1Expand m γ_prev) x +
            θ * spatialThermalCond m d (p1Expand m γ_next x) x *
              deriv (p1Expand m γ_next) x) * deriv (p1ZeroExpand m c_φ) x) ↔
      (1 / Δt) • (massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev)) =
        -((1 - θ) • fluxOp m d γ_prev + θ • fluxOp m d γ_next) := by
    have hbasis_eq : ∀ i : Fin κ,
        lumpedInner m (fun x ↦ (p1Expand m η_next x - p1Expand m η_prev x) / Δt)
          (hatBasis m i.succ) =
        - ∫ x in (0 : ℝ)..m.D,
          ((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
              deriv (p1Expand m γ_prev) x +
            θ * spatialThermalCond m d (p1Expand m γ_next x) x *
              deriv (p1Expand m γ_next) x) * deriv (hatBasis m i.succ) x ↔
        ((1 / Δt) • (massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev))) i =
          (-((1 - θ) • fluxOp m d γ_prev + θ • fluxOp m d γ_next)) i := by
      intro i
      rw [lumpedInner_diff_hatBasis_eq_massMatrix]
      have hsplit :
          (∫ x in (0 : ℝ)..m.D,
            ((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
                deriv (p1Expand m γ_prev) x +
              θ * spatialThermalCond m d (p1Expand m γ_next x) x *
                deriv (p1Expand m γ_next) x) * deriv (hatBasis m i.succ) x) =
          (1 - θ) * fluxOp m d γ_prev i + θ * fluxOp m d γ_next i := by
        let f₁ : ℝ → ℝ := fun x ↦
          spatialThermalCond m d (p1Expand m γ_prev x) x *
            deriv (p1Expand m γ_prev) x * deriv (hatBasis m i.succ) x
        let f₂ : ℝ → ℝ := fun x ↦
          spatialThermalCond m d (p1Expand m γ_next x) x *
            deriv (p1Expand m γ_next) x * deriv (hatBasis m i.succ) x
        have hint_single : ∀ γ : Fin (κ + 1) → ℝ,
            IntervalIntegrable
              (fun x ↦ spatialThermalCond m d (p1Expand m γ x) x *
                deriv (p1Expand m γ) x * deriv (hatBasis m i.succ) x)
              volume (0 : ℝ) m.D :=
          fun γ ↦ intervalIntegrable_zero_D_of_elem m
            (intervalIntegrable_spatialThermalCond_mul_deriv_hatBasis_elem m d γ i)
        have hcongr :
            (∫ x in (0 : ℝ)..m.D,
              ((1 - θ) * spatialThermalCond m d (p1Expand m γ_prev x) x *
                  deriv (p1Expand m γ_prev) x +
                θ * spatialThermalCond m d (p1Expand m γ_next x) x *
                  deriv (p1Expand m γ_next) x) * deriv (hatBasis m i.succ) x) =
            ∫ x in (0 : ℝ)..m.D, ((1 - θ) * f₁ x + θ * f₂ x) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp only [f₁, f₂]
          ring
        rw [hcongr,
          intervalIntegral.integral_add ((hint_single γ_prev).const_mul (1 - θ))
            ((hint_single γ_next).const_mul θ),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_spatialThermalCond_mul_deriv_hatBasis_eq,
          integral_spatialThermalCond_mul_deriv_hatBasis_eq]
      rw [hsplit]
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    constructor
    · intro hall
      ext i
      rw [← hbasis_eq i]
      have hi := hall (Pi.single i 1)
      have hphi : p1ZeroExpand m (Pi.single i (1 : ℝ)) = hatBasis m i.succ := by
        ext x
        rw [p1ZeroExpand_def, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
      simpa [hphi] using hi
    · intro hvec c_φ
      have hlhs_lin :
          lumpedInner m (fun x ↦ (p1Expand m η_next x - p1Expand m η_prev x) / Δt)
            (p1ZeroExpand m c_φ) =
          ∑ i : Fin κ, c_φ i *
            lumpedInner m (fun x ↦ (p1Expand m η_next x - p1Expand m η_prev x) / Δt)
              (hatBasis m i.succ) := by
        simp_rw [lumpedInner_eq_trapezoid, p1ZeroExpand_def, Finset.mul_sum,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hlhs_lin, integral_weighted_deriv_p1ZeroExpand, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hbasis_eq i).mpr (congr_fun hvec i), mul_neg]
  constructor
  · rintro ⟨hθ0, hθ1, hΔt, hprev0, hprev_eq, hnext0, hnext_eq, hvar⟩
    obtain ⟨hγ_prev, hb_prev⟩ := hprev_iff.mp ⟨hprev0, hprev_eq⟩
    obtain ⟨hγ_next, hb_next⟩ := hnext_iff.mp ⟨hnext0, hnext_eq⟩
    have hsys := hvar_iff.mp hvar
    rw [hγ_prev, hγ_next] at hsys
    exact ⟨hθ0, hθ1, hΔt, hγ_prev, hb_prev, hγ_next, hb_next, hsys⟩
  · rintro ⟨hθ0, hθ1, hΔt, hγ_prev, hb_prev, hγ_next, hb_next, hsys⟩
    obtain ⟨hprev0, hprev_eq⟩ := hprev_iff.mpr ⟨hγ_prev, hb_prev⟩
    obtain ⟨hnext0, hnext_eq⟩ := hnext_iff.mpr ⟨hγ_next, hb_next⟩
    have hsys' :
        (1 / Δt) • (massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev)) =
          -((1 - θ) • fluxOp m d γ_prev + θ • fluxOp m d γ_next) := by
      simpa [stepFluxOp, hγ_prev, hγ_next] using hsys
    exact ⟨hθ0, hθ1, hΔt, hprev0, hprev_eq, hnext0, hnext_eq, hvar_iff.mpr hsys'⟩

/-- Canonical right-inverse of `enthalpyTemp cf cu L` for the Dirichlet boundary enthalpy `η_0`:
returns `s * cf` when `s < 0`, `0` when `s = 0`, and `L + s * cu` when `0 < s`. -/
noncomputable def boundaryEnthalpy (cf cu L s : ℝ) : ℝ :=
  if s < 0 then s * cf else if s = 0 then 0 else L + s * cu

/-- For positive capacities and latent heat, `enthalpyTemp cf cu L (boundaryEnthalpy cf cu L s) = s`
for every boundary temperature `s ∈ ℝ`. -/
@[simp]
theorem enthalpyTemp_boundaryEnthalpy {cf cu L : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L)
    (s : ℝ) :
    enthalpyTemp cf cu L (boundaryEnthalpy cf cu L s) = s := by
  unfold boundaryEnthalpy
  split_ifs with hs0 hseq
  · have hneg : s * cf ≤ 0 := (mul_neg_of_neg_of_pos hs0 hcf).le
    rw [enthalpyTemp_of_nonpos hneg, mul_div_cancel_right₀ s hcf.ne']
  · subst hseq; simp
  · have hspos : 0 < s := lt_of_le_of_ne (not_lt.mp hs0) (Ne.symm hseq)
    have hge : L ≤ L + s * cu := le_add_of_nonneg_right (mul_pos hspos hcu).le
    rw [enthalpyTemp_of_ge hL hge, add_sub_cancel_left, mul_div_cancel_right₀ s hcu.ne']

/-- Explicit Euler (`θ = 0`) interior enthalpy update (`Remark expl:alg`, `line 515`):
`η^{n+1} = η^n - Δt M_h^{-1} F(γ^n)`. -/
noncomputable def explicitEulerInterior {κ : ℕ} (m : SpatialMesh κ) (Δt : ℝ)
    (η_prev : Fin κ → ℝ) (γ_prev : Fin (κ + 1) → ℝ) (d : DiscreteSoilData κ) : Fin κ → ℝ :=
  η_prev - Δt • ((massMatrix m)⁻¹ *ᵥ fluxOp m d γ_prev)

/-- Explicit Euler (`θ = 0`) full enthalpy vector `[η_0^{n+1}; η^{n+1}]` in `ℝ^{κ + 1}`. -/
noncomputable def explicitEulerEnthalpy {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (Δt s_next : ℝ) (η_prev : Fin κ → ℝ) (γ_prev : Fin (κ + 1) → ℝ) : Fin (κ + 1) → ℝ :=
  Fin.cons (boundaryEnthalpy (d.c_f 0) (d.c_u 0) (d.L 0) s_next)
    (explicitEulerInterior m Δt η_prev γ_prev d)

/-- Explicit Euler (`θ = 0`) nodal temperature vector
`γ^{n+1} = [s^{n+1}; \mathcal{B}(η^{n+1})]` (`Remark expl:alg`, `line 516`). -/
noncomputable def explicitEulerTemp {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (Δt s_next : ℝ) (η_prev : Fin κ → ℝ) (γ_prev : Fin (κ + 1) → ℝ) : Fin (κ + 1) → ℝ :=
  Fin.cons s_next (nodalBeta d (explicitEulerInterior m Δt η_prev γ_prev d))

/-- Correctness of the explicit Euler update (`Remark expl:alg`, `lines 511–520`): when `θ = 0` and
`(η_prev, γ_prev)` satisfies the discrete boundary and constitutive relations,
`(explicitEulerEnthalpy, explicitEulerTemp)` solves `IsFullyDiscreteStep`. -/
theorem explicitEuler_isFullyDiscreteStep {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {Δt : ℝ} (hΔt : 0 < Δt) (s_prev s_next : ℝ) (η_prev γ_prev : Fin (κ + 1) → ℝ)
    (hprev0 : p1Expand m γ_prev 0 = s_prev)
    (hprev_eq : p1Expand m γ_prev =
      interpVh m (fun x ↦ discreteEnthalpyTemp m d (p1Expand m η_prev x) x)) :
    IsFullyDiscreteStep m d 0 Δt s_prev s_next η_prev γ_prev
      (explicitEulerEnthalpy m d Δt s_next (Fin.tail η_prev) γ_prev)
      (explicitEulerTemp m d Δt s_next (Fin.tail η_prev) γ_prev) := by
  obtain ⟨hγ_prev, hb_prev⟩ :=
    (p1Expand_eq_interpVh_discreteEnthalpyTemp_iff m d s_prev γ_prev η_prev
      (Fin.tail η_prev) rfl).mp ⟨hprev0, hprev_eq⟩
  rw [isFullyDiscreteStep_iff_nonlinearSystem]
  have htail_next :
      Fin.tail (explicitEulerEnthalpy m d Δt s_next (Fin.tail η_prev) γ_prev) =
        explicitEulerInterior m Δt (Fin.tail η_prev) γ_prev d :=
    Fin.tail_cons _ _
  have hhead_next :
      explicitEulerEnthalpy m d Δt s_next (Fin.tail η_prev) γ_prev 0 =
        boundaryEnthalpy (d.c_f 0) (d.c_u 0) (d.L 0) s_next :=
    Fin.cons_zero _ _
  refine ⟨le_rfl, zero_le_one, hΔt, hγ_prev, hb_prev, ?_, ?_, ?_⟩
  · simp [explicitEulerTemp, htail_next]
  · simp [hhead_next, enthalpyTemp_boundaryEnthalpy (d.hc_f 0) (d.hc_u 0) (d.hL 0)]
  · rw [htail_next]
    have hdiff :
        explicitEulerInterior m Δt (Fin.tail η_prev) γ_prev d - Fin.tail η_prev =
          -(Δt • ((massMatrix m)⁻¹ *ᵥ fluxOp m d γ_prev)) := by
      dsimp only [explicitEulerInterior]
      abel
    rw [hdiff, Matrix.mulVec_neg, Matrix.mulVec_smul,
      mulVec_inv_mulVec (isUnit_massMatrix m)]
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul, stepFluxOp, ← hγ_prev]
    field_simp [hΔt.ne']
    ring

/-- Uniqueness of the explicit Euler (`θ = 0`) interior enthalpy and temperature vectors
(`Remark expl:alg`, `lines 511–520`). -/
theorem explicitEuler_unique {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {Δt s_prev s_next : ℝ} {η_prev γ_prev η_next γ_next : Fin (κ + 1) → ℝ}
    (hstep : IsFullyDiscreteStep m d 0 Δt s_prev s_next η_prev γ_prev η_next γ_next) :
    Fin.tail η_next = explicitEulerInterior m Δt (Fin.tail η_prev) γ_prev d ∧
      γ_next = explicitEulerTemp m d Δt s_next (Fin.tail η_prev) γ_prev := by
  obtain ⟨_, _, hΔt, hγ_prev, _, hγ_next, _, hsys⟩ :=
    (isFullyDiscreteStep_iff_nonlinearSystem m d 0 Δt s_prev s_next
      η_prev γ_prev η_next γ_next).mp hstep
  have hsys' :
      (1 / Δt) • (massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev)) =
        -fluxOp m d γ_prev := by
    simpa [stepFluxOp, ← hγ_prev] using hsys
  have hmul :
      massMatrix m *ᵥ (Fin.tail η_next - Fin.tail η_prev) =
        -(Δt • fluxOp m d γ_prev) := by
    have h1 := congrArg (fun v : Fin κ → ℝ ↦ Δt • v) hsys'
    rw [smul_smul, mul_one_div_cancel hΔt.ne', one_smul, smul_neg] at h1
    exact h1
  have hinv :
      Fin.tail η_next - Fin.tail η_prev =
        -(Δt • ((massMatrix m)⁻¹ *ᵥ fluxOp m d γ_prev)) := by
    have h2 := congrArg (fun v : Fin κ → ℝ ↦ (massMatrix m)⁻¹ *ᵥ v) hmul
    rw [inv_mulVec_mulVec (isUnit_massMatrix m), Matrix.mulVec_neg, Matrix.mulVec_smul] at h2
    exact h2
  have htail : Fin.tail η_next = explicitEulerInterior m Δt (Fin.tail η_prev) γ_prev d := by
    ext i
    have hi := congr_fun hinv i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    dsimp only [explicitEulerInterior]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨htail, ?_⟩
  rw [hγ_next, htail, explicitEulerTemp]

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-vacuity check: on `sampleSpatialMesh` (`h₁ = 3, h₂ = 10`), the diagonal entries of
`massMatrix sampleSpatialMesh` are `(3 + 10) / 2 = 13 / 2` and `10 / 2 = 5`. -/
theorem sampleSpatialMesh_massMatrix_diag :
    massMatrix sampleSpatialMesh 0 0 = 13 / 2 ∧ massMatrix sampleSpatialMesh 1 1 = 5 := by
  have hx0 : sampleSpatialMesh.x 0 = 0 := rfl
  have hx1 : sampleSpatialMesh.x 1 = 3 := rfl
  have hx2 : sampleSpatialMesh.x 2 = 13 := rfl
  have he0 : sampleSpatialMesh.elemSize 0 = 3 := by
    rw [SpatialMesh.elemSize_def]
    norm_num [hx1, hx0]
  have he1 : sampleSpatialMesh.elemSize 1 = 10 := by
    rw [SpatialMesh.elemSize_def]
    norm_num [hx2, hx1]
  constructor
  · simp only [massMatrix, Matrix.diagonal_apply_eq,
      dite_eq_left (by decide : (0 : Fin 2).val + 1 < 2)]
    change (sampleSpatialMesh.elemSize 0 + sampleSpatialMesh.elemSize 1) / 2 = 13 / 2
    rw [he0, he1]
    norm_num
  · simp only [massMatrix, Matrix.diagonal_apply_eq,
      dite_eq_right (by decide : ¬((1 : Fin 2).val + 1 < 2)), he1]
    norm_num

/-- Non-vacuity check: `explicitEuler_isFullyDiscreteStep` produces a valid explicit time step
on `sampleSpatialMesh` and `sampleDiscreteSoilData` with non-zero boundary forcing `s_next = -2`. -/
theorem samplePermafrost_explicitEuler_nonempty :
    ∃ η_next γ_next,
      IsFullyDiscreteStep sampleSpatialMesh sampleDiscreteSoilData 0 1 0 (-2)
        ![75000000, 60000000, 45000000] ![0, 0, 0] η_next γ_next := by
  let η_prev : Fin 3 → ℝ := ![75000000, 60000000, 45000000]
  let γ_prev : Fin 3 → ℝ := ![0, 0, 0]
  have hcf : ∀ j : Fin 3, sampleDiscreteSoilData.c_f j = ![1900000, 1750000, 1600000] j :=
    fun _ ↦ rfl
  have hcu : ∀ j : Fin 3, sampleDiscreteSoilData.c_u j = ![2900000, 2650000, 2400000] j :=
    fun _ ↦ rfl
  have hL : ∀ j : Fin 3, sampleDiscreteSoilData.L j = ![150000000, 120000000, 90000000] j :=
    fun _ ↦ rfl
  have hconst : p1Expand sampleSpatialMesh γ_prev =
      interpVh sampleSpatialMesh
        (fun x ↦ discreteEnthalpyTemp sampleSpatialMesh sampleDiscreteSoilData
          (p1Expand sampleSpatialMesh η_prev x) x) := by
    refine p1Expand_eq_of_node_eq sampleSpatialMesh fun j ↦ ?_
    simp only [discreteEnthalpyTemp_node, p1Expand_node, hcf, hcu, hL]
    fin_cases j <;>
      · dsimp only [η_prev, γ_prev]
        rw [enthalpyTemp_of_pos_of_lt (by norm_num) (by norm_num)]
        norm_num
  exact ⟨_, _, explicitEuler_isFullyDiscreteStep sampleSpatialMesh sampleDiscreteSoilData
    zero_lt_one 0 (-2) η_prev γ_prev
    (by rw [← sampleSpatialMesh.hx0, p1Expand_node]; rfl) hconst⟩

end Papers.arxiv_2504_02475
