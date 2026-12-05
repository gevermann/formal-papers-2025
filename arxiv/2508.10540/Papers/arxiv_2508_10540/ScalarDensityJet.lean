module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.DiffeoCanonicalCurrents
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.TensorFieldCurrents
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Papers.arxiv_2508_10540.CanonicalCurrents
import Papers.arxiv_2508_10540.GaugeMetricCouplings

/-!
# Section 5 (Supporting Theory): `2D` Scalar Density `L_m = (1/2) √|det g| (div_g V)^2`

Defines the smooth `ContDiffBump`-extended `2 × 2` metric determinant, Levi-Civita vector-field
divergence scalar density `scalarDensityLagrangian` (`D = 2, N_m = 2, m = 1, n = 1`), its `2 × 2`
curve calculus (`hasDerivAt_mat2Inv`, `hasDerivAt_sqrt_posDet_mat2Det`), the vector-field
diffeomorphism symmetry coefficients `vecFieldMatCoeff`, and the exact Fréchet derivative formula
`fderiv_scalarDensityLagrangian_apply`, under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open Topology Filter
open scoped ContDiff

/-! ### 1. Smooth `2 × 2` Metric Determinant Extension and Scalar Density `L_m` -/

/-- Smooth unit bump function centered at `4` with inner radius `1` and outer radius `2`. -/
def bump4 : ContDiffBump (4 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Smooth positive extension of `t ↦ t` on `[3, 5]`, satisfying `1 ≤ posDet t` everywhere. -/
noncomputable def posDet (t : ℝ) : ℝ :=
  1 + bump4 t * (t - 1)

private theorem contDiff_top_posDet : ContDiff ℝ ∞ posDet :=
  contDiff_const.add ((bump4.contDiff (n := (⊤ : ℕ∞))).mul (contDiff_id.sub contDiff_const))

private theorem one_le_posDet (t : ℝ) : 1 ≤ posDet t := by
  by_cases ht : t < 1
  · have hnout : t ∉ Metric.ball (4 : ℝ) bump4.rOut := by
      simp only [Metric.mem_ball, Real.dist_eq, bump4]
      intro habs
      linarith [abs_lt.mp habs]
    have hb0 : bump4 t = 0 := by
      by_contra hne
      exact hnout (bump4.support_eq ▸ Function.mem_support.mpr hne)
    simp [posDet, hb0]
  · have hle : 0 ≤ bump4 t * (t - 1) := mul_nonneg bump4.nonneg (by linarith)
    dsimp only [posDet]
    linarith

/-- On `[3, 5]`, `posDet t` agrees identically with `t`. -/
theorem posDet_eq_of_mem {t : ℝ} (ht3 : 3 ≤ t) (ht5 : t ≤ 5) : posDet t = t := by
  have hmem : t ∈ Metric.closedBall (4 : ℝ) bump4.rIn := by
    simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, bump4]
    constructor <;> linarith
  rw [posDet, bump4.one_of_mem_closedBall hmem]
  ring

/-- Metric component index `(ν₂, ν₃)` inside `Fin (2 * 2 + 2)`. -/
def dmIdx (ν₂ ν₃ : Fin 2) : Fin (2 * 2 + 2) :=
  Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃))

/-- Unfolding equation for `dmIdx`. -/
theorem dmIdx_apply (ν₂ ν₃ : Fin 2) :
    dmIdx ν₂ ν₃ = Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃)) := rfl

/-- Vector-field component index `I` inside `Fin (2 * 2 + 2)`. -/
def dvIdx (I : Fin 2) : Fin (2 * 2 + 2) :=
  Fin.natAdd (2 * 2) I

/-- Unfolding equation for `dvIdx`. -/
theorem dvIdx_apply (I : Fin 2) : dvIdx I = Fin.natAdd (2 * 2) I := rfl

/-- Continuous linear coordinate projection on `JetFiber 2 (2 * 2 + 2) 1`. -/
noncomputable def dJetProjCLM (K : Fin (2 * 2 + 2)) (k : Fin 2) (α : Fin k → Fin 2) :
    JetFiber 2 (2 * 2 + 2) 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ w K k α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Determinant of a `2 × 2` matrix. -/
def mat2Det (M : Fin 2 → Fin 2 → ℝ) : ℝ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Evaluation equation for `mat2Det`. -/
theorem mat2Det_apply (M : Fin 2 → Fin 2 → ℝ) :
    mat2Det M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl

/-- Adjugate of a `2 × 2` matrix. -/
def mat2Adj (M : Fin 2 → Fin 2 → ℝ) (α γ : Fin 2) : ℝ :=
  if α = 0 ∧ γ = 0 then M 1 1
  else if α = 0 ∧ γ = 1 then -M 0 1
  else if α = 1 ∧ γ = 0 then -M 1 0
  else M 0 0

/-- Evaluation equation for `mat2Adj`. -/
theorem mat2Adj_apply (M : Fin 2 → Fin 2 → ℝ) (α γ : Fin 2) :
    mat2Adj M α γ =
      if α = 0 ∧ γ = 0 then M 1 1
      else if α = 0 ∧ γ = 1 then -M 0 1
      else if α = 1 ∧ γ = 0 then -M 1 0
      else M 0 0 := rfl

/-- Zeroth-order `2 × 2` metric block extracted from a `1`-jet fiber. -/
def jetMetricMat (j : JetFiber 2 (2 * 2 + 2) 1) (α γ : Fin 2) : ℝ :=
  j (dmIdx α γ) 0 Fin.elim0

/-- Evaluation equation for `jetMetricMat`. -/
theorem jetMetricMat_apply (j : JetFiber 2 (2 * 2 + 2) 1) (α γ : Fin 2) :
    jetMetricMat j α γ = j (dmIdx α γ) 0 Fin.elim0 := rfl

/-- Smoothly extended `2 × 2` inverse metric on `JetFiber`. -/
noncomputable def jetPosInv (j : JetFiber 2 (2 * 2 + 2) 1) (α γ : Fin 2) : ℝ :=
  (posDet (mat2Det (jetMetricMat j)))⁻¹ * mat2Adj (jetMetricMat j) α γ

/-- Evaluation equation for `jetPosInv`. -/
theorem jetPosInv_apply (j : JetFiber 2 (2 * 2 + 2) 1) (α γ : Fin 2) :
    jetPosInv j α γ =
      (posDet (mat2Det (jetMetricMat j)))⁻¹ * mat2Adj (jetMetricMat j) α γ := rfl

/-- Covariant vector-field divergence `div_g V = ∂_α V^α + Γ^α_{α β} V^β` on `JetFiber`. -/
noncomputable def jetDivV (j : JetFiber 2 (2 * 2 + 2) 1) : ℝ :=
  (∑ α : Fin 2, j (dvIdx α) 1 (fun _ ↦ α)) +
    (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
      jetPosInv j α γ *
        (j (dmIdx β γ) 1 (fun _ ↦ α) + j (dmIdx α γ) 1 (fun _ ↦ β) -
          j (dmIdx α β) 1 (fun _ ↦ γ)) *
        j (dvIdx β) 0 Fin.elim0

/-- Evaluation equation for `jetDivV`. -/
theorem jetDivV_apply (j : JetFiber 2 (2 * 2 + 2) 1) :
    jetDivV j =
      (∑ α : Fin 2, j (dvIdx α) 1 (fun _ ↦ α)) +
        (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
          jetPosInv j α γ *
            (j (dmIdx β γ) 1 (fun _ ↦ α) + j (dmIdx α γ) 1 (fun _ ↦ β) -
              j (dmIdx α β) 1 (fun _ ↦ γ)) *
            j (dvIdx β) 0 Fin.elim0 := rfl

/-- Smooth scalar density `L_m = (1/2) √(posDet (det g)) (div_g V)^2`. -/
noncomputable def scalarDensityLagrangian (j : JetFiber 2 (2 * 2 + 2) 1) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (posDet (mat2Det (jetMetricMat j))) * (jetDivV j) ^ 2

/-- Evaluation equation for `scalarDensityLagrangian`. -/
theorem scalarDensityLagrangian_apply (j : JetFiber 2 (2 * 2 + 2) 1) :
    scalarDensityLagrangian j =
      (1 / 2 : ℝ) * Real.sqrt (posDet (mat2Det (jetMetricMat j))) * (jetDivV j) ^ 2 := rfl

private theorem contDiff_top_jetMetricDet :
    ContDiff ℝ ∞ (fun j ↦ mat2Det (jetMetricMat j)) :=
  ((dJetProjCLM (dmIdx 0 0) 0 Fin.elim0).contDiff.mul
      (dJetProjCLM (dmIdx 1 1) 0 Fin.elim0).contDiff).sub
    ((dJetProjCLM (dmIdx 0 1) 0 Fin.elim0).contDiff.mul
      (dJetProjCLM (dmIdx 1 0) 0 Fin.elim0).contDiff)

private theorem contDiff_top_posDet_jetMetricDet :
    ContDiff ℝ ∞ (fun j ↦ posDet (mat2Det (jetMetricMat j))) :=
  contDiff_top_posDet.comp contDiff_top_jetMetricDet

private theorem contDiff_top_jetPosInv (α γ : Fin 2) :
    ContDiff ℝ ∞ (fun j ↦ jetPosInv j α γ) := by
  have hinv : ContDiff ℝ ∞ (fun j ↦ (posDet (mat2Det (jetMetricMat j)))⁻¹) :=
    contDiff_top_posDet_jetMetricDet.inv fun j ↦ by
      linarith [one_le_posDet (mat2Det (jetMetricMat j))]
  have hadj : ContDiff ℝ ∞ (fun j ↦ mat2Adj (jetMetricMat j) α γ) := by
    fin_cases α <;> fin_cases γ
    · exact (dJetProjCLM (dmIdx 1 1) 0 Fin.elim0).contDiff
    · exact (dJetProjCLM (dmIdx 0 1) 0 Fin.elim0).contDiff.neg
    · exact (dJetProjCLM (dmIdx 1 0) 0 Fin.elim0).contDiff.neg
    · exact (dJetProjCLM (dmIdx 0 0) 0 Fin.elim0).contDiff
  exact hinv.mul hadj

private theorem contDiff_top_jetDivV : ContDiff ℝ ∞ jetDivV := by
  refine (ContDiff.sum fun α _ ↦ (dJetProjCLM (dvIdx α) 1 (fun _ ↦ α)).contDiff).add ?_
  refine contDiff_const.mul (ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦ ContDiff.sum fun γ _ ↦
    ?_)
  have hchr : ContDiff ℝ ∞ (fun j : JetFiber 2 (2 * 2 + 2) 1 ↦
      j (dmIdx β γ) 1 (fun _ ↦ α) + j (dmIdx α γ) 1 (fun _ ↦ β) -
        j (dmIdx α β) 1 (fun _ ↦ γ)) :=
    ((dJetProjCLM (dmIdx β γ) 1 (fun _ ↦ α)).contDiff.add
      (dJetProjCLM (dmIdx α γ) 1 (fun _ ↦ β)).contDiff).sub
      (dJetProjCLM (dmIdx α β) 1 (fun _ ↦ γ)).contDiff
  exact ((contDiff_top_jetPosInv α γ).mul hchr).mul
    (dJetProjCLM (dvIdx β) 0 Fin.elim0).contDiff

/-- `scalarDensityLagrangian` is `C^∞` on the full `1`-jet fiber. -/
theorem contDiff_top_scalarDensityLagrangian :
    ContDiff ℝ ∞ scalarDensityLagrangian := by
  have hsqrt : ContDiff ℝ ∞ (fun j ↦ Real.sqrt (posDet (mat2Det (jetMetricMat j)))) :=
    contDiff_top_posDet_jetMetricDet.sqrt fun j ↦ by
      linarith [one_le_posDet (mat2Det (jetMetricMat j))]
  exact (contDiff_const.mul hsqrt).mul (contDiff_top_jetDivV.pow 2)

/-! ### 2. `2 × 2` Curve Calculus for `√(det M)` and `M⁻¹` -/

/-- Exact `2 × 2` inverse matrix via adjugate over determinant. -/
noncomputable def mat2Inv (M : Fin 2 → Fin 2 → ℝ) (α γ : Fin 2) : ℝ :=
  (mat2Det M)⁻¹ * mat2Adj M α γ

/-- Dichotomy for indices of `Fin 2`. -/
theorem fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private theorem mat2Adj_00 (M : Fin 2 → Fin 2 → ℝ) : mat2Adj M 0 0 = M 1 1 := by simp [mat2Adj]
private theorem mat2Adj_01 (M : Fin 2 → Fin 2 → ℝ) : mat2Adj M 0 1 = -M 0 1 := by simp [mat2Adj]
private theorem mat2Adj_10 (M : Fin 2 → Fin 2 → ℝ) : mat2Adj M 1 0 = -M 1 0 := by simp [mat2Adj]
private theorem mat2Adj_11 (M : Fin 2 → Fin 2 → ℝ) : mat2Adj M 1 1 = M 0 0 := by simp [mat2Adj]

/-- Left inverse identity `M⁻¹ M = I` for non-singular `2 × 2` matrices. -/
theorem mat2_mul_inv_left {M : Fin 2 → Fin 2 → ℝ} (hdet : mat2Det M ≠ 0)
    (α γ : Fin 2) :
    (∑ σ : Fin 2, mat2Inv M α σ * M σ γ) = if α = γ then 1 else 0 := by
  have h00 : (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 := by simp
  have h01 : (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0 := by simp
  have h10 : (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 := by simp
  have h11 : (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1 := by simp
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq γ with rfl | rfl
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_00, mat2Adj_01, h00]
    field_simp [hdet]; dsimp only [mat2Det]; ring
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_00, mat2Adj_01, h01]
    field_simp [hdet]; dsimp only [mat2Det]; ring
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_10, mat2Adj_11, h10]
    field_simp [hdet]; dsimp only [mat2Det]; ring
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_10, mat2Adj_11, h11]
    field_simp [hdet]; dsimp only [mat2Det]; ring

/-- Right inverse identity `M M⁻¹ = I` for non-singular `2 × 2` matrices. -/
theorem mat2_mul_inv_right {M : Fin 2 → Fin 2 → ℝ} (hdet : mat2Det M ≠ 0)
    (α γ : Fin 2) :
    (∑ σ : Fin 2, M α σ * mat2Inv M σ γ) = if α = γ then 1 else 0 := by
  have h00 : (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 := by simp
  have h01 : (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0 := by simp
  have h10 : (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 := by simp
  have h11 : (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1 := by simp
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq γ with rfl | rfl
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_00, mat2Adj_10, h00]
    field_simp [hdet]; dsimp only [mat2Det]; ring
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_01, mat2Adj_11, h01]
    field_simp [hdet]; dsimp only [mat2Det]; ring
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_00, mat2Adj_10, h10]
    field_simp [hdet]; dsimp only [mat2Det]; ring
  · rw [Fin.sum_univ_two, mat2Inv, mat2Inv, mat2Adj_01, mat2Adj_11, h11]
    field_simp [hdet]; dsimp only [mat2Det]; ring

/-- Symmetry of `mat2Inv` for symmetric `2 × 2` matrices. -/
theorem mat2Inv_symm {M : Fin 2 → Fin 2 → ℝ} (hs : ∀ α γ, M α γ = M γ α)
    (α γ : Fin 2) : mat2Inv M α γ = mat2Inv M γ α := by
  fin_cases α <;> fin_cases γ <;> simp [mat2Inv, mat2Adj, hs 0 1]

private theorem hasDerivAt_mat2Det {M M' : ℝ → Fin 2 → Fin 2 → ℝ} {t₀ : ℝ}
    (hM : ∀ α γ, HasDerivAt (fun t ↦ M t α γ) (M' t₀ α γ) t₀) :
    HasDerivAt (fun t ↦ mat2Det (M t))
      (∑ α : Fin 2, ∑ γ : Fin 2, mat2Adj (M t₀) γ α * M' t₀ α γ) t₀ := by
  have hd := (((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0)))
  refine hd.congr_deriv ?_
  simp [Fin.sum_univ_two, mat2Adj]; ring

private theorem hasDerivAt_mat2Inv {M M' : ℝ → Fin 2 → Fin 2 → ℝ} {t₀ : ℝ}
    (hM : ∀ α γ, HasDerivAt (fun t ↦ M t α γ) (M' t₀ α γ) t₀) (hdet : mat2Det (M t₀) ≠ 0)
    (α γ : Fin 2) :
    HasDerivAt (fun t ↦ mat2Inv (M t) α γ)
      (-(∑ σ : Fin 2, ∑ τ : Fin 2, mat2Inv (M t₀) α σ * M' t₀ σ τ * mat2Inv (M t₀) τ γ)) t₀ := by
  have hd := hasDerivAt_mat2Det hM
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq γ with rfl | rfl
  · have hadj : HasDerivAt (fun t ↦ mat2Adj (M t) 0 0) (M' t₀ 1 1) t₀ :=
      (hM 1 1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ mat2Adj_00 (M t))
    refine ((hd.inv hdet).mul hadj).congr_deriv ?_
    simp_rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.inv_apply, mat2Inv, mat2Adj_00, mat2Adj_01, mat2Adj_10, mat2Adj_11]
    dsimp only [mat2Det]; field_simp [hdet]; ring
  · have hadj : HasDerivAt (fun t ↦ mat2Adj (M t) 0 1) (-M' t₀ 0 1) t₀ :=
      (hM 0 1).neg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ mat2Adj_01 (M t))
    refine ((hd.inv hdet).mul hadj).congr_deriv ?_
    simp_rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.inv_apply, mat2Inv, mat2Adj_00, mat2Adj_01, mat2Adj_10, mat2Adj_11]
    dsimp only [mat2Det]; field_simp [hdet]; ring
  · have hadj : HasDerivAt (fun t ↦ mat2Adj (M t) 1 0) (-M' t₀ 1 0) t₀ :=
      (hM 1 0).neg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ mat2Adj_10 (M t))
    refine ((hd.inv hdet).mul hadj).congr_deriv ?_
    simp_rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.inv_apply, mat2Inv, mat2Adj_00, mat2Adj_01, mat2Adj_10, mat2Adj_11]
    dsimp only [mat2Det]; field_simp [hdet]; ring
  · have hadj : HasDerivAt (fun t ↦ mat2Adj (M t) 1 1) (M' t₀ 0 0) t₀ :=
      (hM 0 0).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ mat2Adj_11 (M t))
    refine ((hd.inv hdet).mul hadj).congr_deriv ?_
    simp_rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.inv_apply, mat2Inv, mat2Adj_00, mat2Adj_01, mat2Adj_10, mat2Adj_11]
    dsimp only [mat2Det]; field_simp [hdet]; ring

private theorem hasDerivAt_sqrt_posDet_mat2Det {M M' : ℝ → Fin 2 → Fin 2 → ℝ} {t₀ : ℝ}
    (hM : ∀ α γ, HasDerivAt (fun t ↦ M t α γ) (M' t₀ α γ) t₀)
    (hs : ∀ α γ, M t₀ α γ = M t₀ γ α)
    (h3 : 3 < mat2Det (M t₀)) (h5 : mat2Det (M t₀) < 5) :
    HasDerivAt (fun t ↦ Real.sqrt (posDet (mat2Det (M t))))
      ((1 / 2 : ℝ) * Real.sqrt (mat2Det (M t₀)) *
        ∑ α : Fin 2, ∑ γ : Fin 2, mat2Inv (M t₀) α γ * M' t₀ α γ) t₀ := by
  have hd := hasDerivAt_mat2Det hM
  have hev : (fun t ↦ Real.sqrt (posDet (mat2Det (M t)))) =ᶠ[𝓝 t₀]
      fun t ↦ Real.sqrt (mat2Det (M t)) := by
    have hcont : ContinuousAt (fun t ↦ mat2Det (M t)) t₀ := hd.continuousAt
    have hmem : ∀ᶠ t in 𝓝 t₀, 3 ≤ mat2Det (M t) ∧ mat2Det (M t) ≤ 5 :=
      (hcont.eventually (Ioo_mem_nhds h3 h5)).mono fun t ht ↦ ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    filter_upwards [hmem] with t ht
    rw [posDet_eq_of_mem ht.1 ht.2]
  have hpos : 0 < mat2Det (M t₀) := by linarith
  have hsq : HasDerivAt (fun t ↦ Real.sqrt (mat2Det (M t)))
      ((∑ α : Fin 2, ∑ γ : Fin 2, mat2Adj (M t₀) γ α * M' t₀ α γ) /
        (2 * Real.sqrt (mat2Det (M t₀)))) t₀ := hd.sqrt (ne_of_gt hpos)
  refine (hsq.congr_of_eventuallyEq hev).congr_deriv ?_
  have hinv : ∀ α γ, mat2Inv (M t₀) α γ = (mat2Det (M t₀))⁻¹ * mat2Adj (M t₀) γ α := by
    intro α γ; fin_cases α <;> fin_cases γ <;> simp [mat2Inv, mat2Adj, hs 0 1]
  have hsq3 : Real.sqrt (mat2Det (M t₀)) ^ 2 = mat2Det (M t₀) :=
    Real.sq_sqrt (le_of_lt hpos)
  have hsq_ne : Real.sqrt (mat2Det (M t₀)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hd_ne : mat2Det (M t₀) ≠ 0 := ne_of_gt hpos
  simp_rw [hinv, Fin.sum_univ_two]
  field_simp [hsq_ne, hd_ne]
  rw [hsq3]

/-! ### 3. Vector-Field Symmetry Coefficients and Jet-Space Fréchet Derivative -/

/-- Diffeomorphism symmetry coefficients for a `(1, 0)`-vector field `V`. -/
noncomputable def vecFieldMatCoeff (V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) :
    SymCoeff 2 2 2 1 :=
  fun I ν₁ k μ y ↦
    if hk : k.1 = 0 then
      tensorDiffeoCoeff0 (s := 1) (r := 0) (fun β _ z ↦ V (β 0) z)
        (fun _ : Fin 1 ↦ I) Fin.elim0 ν₁ y
    else
      tensorDiffeoCoeff1 (s := 1) (r := 0) (fun β _ z ↦ V (β 0) z)
        (fun _ : Fin 1 ↦ I) Fin.elim0 ν₁ (μ ⟨0, by have := k.2; omega⟩) y

/-- Order-0 evaluation equation for `vecFieldMatCoeff`. -/
theorem vecFieldMatCoeff_apply_zero (V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (I ν₁ : Fin 2) (μ : Fin 0 → Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    vecFieldMatCoeff V I ν₁ 0 μ y =
      tensorDiffeoCoeff0 (s := 1) (r := 0) (fun β _ z ↦ V (β 0) z)
        (fun _ : Fin 1 ↦ I) Fin.elim0 ν₁ y := rfl

/-- Order-1 evaluation equation for `vecFieldMatCoeff`. -/
theorem vecFieldMatCoeff_apply_one (V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (I ν₁ : Fin 2) (μ : Fin ((1 : Fin 2) : ℕ) → Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    vecFieldMatCoeff V I ν₁ 1 μ y =
      tensorDiffeoCoeff1 (s := 1) (r := 0) (fun β _ z ↦ V (β 0) z)
        (fun _ : Fin 1 ↦ I) Fin.elim0 ν₁ (μ ⟨0, by simp⟩) y := rfl

/-- `vecFieldMatCoeff` is `C^∞` for smooth `V`. -/
theorem contDiff_top_vecFieldMatCoeff
    {V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ∀ I, ContDiff ℝ ∞ (V I))
    (I a : Fin 2) (k : Fin 2) (μ : Fin k → Fin 2) :
    ContDiff ℝ ∞ (vecFieldMatCoeff V I a k μ) := by
  by_cases hk : k.1 = 0
  · have hfn : vecFieldMatCoeff V I a k μ = fun y ↦
        tensorDiffeoCoeff0 (s := 1) (r := 0) (fun β _ z ↦ V (β 0) z)
          (fun _ : Fin 1 ↦ I) Fin.elim0 a y := funext fun y ↦ by simp [vecFieldMatCoeff, hk]
    rw [hfn]
    exact contDiff_top_tensorDiffeoCoeff0 (s := 1) (r := 0) (fun β _ ↦ hV (β 0)) _ _ _
  · have hfn : vecFieldMatCoeff V I a k μ = fun y ↦
        tensorDiffeoCoeff1 (s := 1) (r := 0) (fun β _ z ↦ V (β 0) z)
          (fun _ : Fin 1 ↦ I) Fin.elim0 a (μ ⟨0, by have := k.2; omega⟩) y :=
      funext fun y ↦ by simp [vecFieldMatCoeff, hk]
    rw [hfn]
    exact contDiff_top_tensorDiffeoCoeff1 (s := 1) (r := 0) (fun β _ ↦ hV (β 0)) _ _ _ _

/-- `vecFieldMatCoeff` is totally symmetric in its derivative indices. -/
theorem isTotallySymmetric_vecFieldMatCoeff
    (V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (I a : Fin 2) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsTotallySymmetric (fun α ↦ vecFieldMatCoeff V I a k α x) := by
  intro σ α
  have hperm : α ∘ σ = α := funext fun i ↦ congrArg α (Fin.ext (by
    have h1 := (σ i).2; have h2 := i.2; omega))
  rw [hperm]

/-- Evaluation of `localSymmetryVariation` on the vector-field component `dvIdx I`. -/
theorem localSymmetryVariation_diffeoMatterSymCoeff_vec
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (V ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (I : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    localSymmetryVariation (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) ξ (dvIdx I) x =
      -(∑ ρ : Fin 2, ξ ρ x * partialDeriv ρ (V I) x) +
        ∑ ρ : Fin 2, V ρ x * partialDeriv ρ (ξ I) x := by
  rw [localSymmetryVariation_apply]
  have hterm : ∀ ν₁ : Fin 2,
      (∑ k : Fin (max 1 1 + 1), ∑ μ : Fin k.1 → Fin 2,
        diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ k μ x *
          iteratedPartial μ (ξ ν₁) x) =
      -partialDeriv ν₁ (V I) x * ξ ν₁ x +
        ∑ ρ : Fin 2, (if I = ν₁ then V ρ x else 0) * partialDeriv ρ (ξ ν₁) x := fun ν₁ ↦ by
    rw [show (∑ k : Fin (max 1 1 + 1), ∑ μ : Fin k.1 → Fin 2,
          diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ k μ x *
            iteratedPartial μ (ξ ν₁) x) =
        (∑ μ : Fin ((0 : Fin 2) : ℕ) → Fin 2,
          diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ 0 μ x *
            iteratedPartial μ (ξ ν₁) x) +
        (∑ μ : Fin ((1 : Fin 2) : ℕ) → Fin 2,
          diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ 1 μ x *
            iteratedPartial μ (ξ ν₁) x) from Fin.sum_univ_two _]
    have h0 : (∑ μ : Fin ((0 : Fin 2) : ℕ) → Fin 2,
          diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ 0 μ x *
            iteratedPartial μ (ξ ν₁) x) =
        -partialDeriv ν₁ (V I) x * ξ ν₁ x := by
      have hμ0 : ∀ μ : Fin 0 → Fin 2, μ = Fin.elim0 :=
        fun μ ↦ funext fun t ↦ absurd t.2 (by omega)
      change (∑ μ : Fin 0 → Fin 2, diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I)
        ν₁ 0 μ x * iteratedPartial μ (ξ ν₁) x) = _
      rw [Finset.sum_eq_single Fin.elim0 (fun μ _ h ↦ absurd (hμ0 μ) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [dvIdx_apply, diffeoMatterSymCoeff_matter]
      have hlt : (0 : Fin (max 1 1 + 1)).1 < 1 + 1 := by decide
      simp only [hlt, ↓reduceDIte]
      change vecFieldMatCoeff V I ν₁ 0 Fin.elim0 x *
          iteratedPartial (Fin.elim0 : Fin 0 → Fin 2) (ξ ν₁) x = _
      rw [vecFieldMatCoeff_apply_zero, tensorDiffeoCoeff0_apply, iteratedPartial_zero_order]
    have h1 : (∑ μ : Fin ((1 : Fin 2) : ℕ) → Fin 2,
          diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ 1 μ x *
            iteratedPartial μ (ξ ν₁) x) =
        ∑ ρ : Fin 2, (if I = ν₁ then V ρ x else 0) * partialDeriv ρ (ξ ν₁) x := by
      let e : Fin 2 ≃ (Fin ((1 : Fin 2) : ℕ) → Fin 2) :=
        ⟨fun ρ _ ↦ ρ, fun μ ↦ μ ⟨0, by omega⟩, fun _ ↦ rfl,
          fun μ ↦ funext fun t ↦ congrArg μ (Fin.ext (by have := t.2; omega))⟩
      rw [(Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hdm : diffeoMatterSymCoeff g (vecFieldMatCoeff V) (dvIdx I) ν₁ 1 (e ρ) x =
          if I = ν₁ then V ρ x else 0 := by
        rw [dvIdx_apply, diffeoMatterSymCoeff_matter]
        have hlt : (1 : Fin (max 1 1 + 1)).1 < 1 + 1 := by decide
        simp only [hlt, ↓reduceDIte]
        change vecFieldMatCoeff V I ν₁ 1 (e ρ) x = _
        rw [vecFieldMatCoeff_apply_one, tensorDiffeoCoeff1_apply]
        simp [e]
      have hit : iteratedPartial (e ρ) (ξ ν₁) x = partialDeriv ρ (ξ ν₁) x := by
        change iteratedPartial (fun _ : Fin 1 ↦ ρ) (ξ ν₁) x = _
        rw [iteratedPartial_one]
      rw [hdm, hit]
    rw [h0, h1]
  simp_rw [hterm, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  congr 1
  · refine congrArg Neg.neg (Finset.sum_congr rfl fun ρ _ ↦ by ring)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Finset.sum_eq_single I (fun ν₁ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp

private theorem sym_jetDivV_eq {j : JetFiber 2 (2 * 2 + 2) 1}
    (hs0 : ∀ α β, j (dmIdx α β) 0 Fin.elim0 = j (dmIdx β α) 0 Fin.elim0)
    (hs1 : ∀ α β ρ, j (dmIdx α β) 1 (fun _ ↦ ρ) = j (dmIdx β α) 1 (fun _ ↦ ρ)) :
    jetDivV j =
      (∑ α : Fin 2, j (dvIdx α) 1 (fun _ ↦ α)) +
        (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
          jetPosInv j α γ * j (dmIdx α γ) 1 (fun _ ↦ β) * j (dvIdx β) 0 Fin.elim0 := by
  rw [jetDivV]
  congr 1; congr 1
  have heach : ∀ β : Fin 2,
      (∑ α : Fin 2, ∑ γ : Fin 2, jetPosInv j α γ *
        (j (dmIdx β γ) 1 (fun _ ↦ α) + j (dmIdx α γ) 1 (fun _ ↦ β) -
          j (dmIdx α β) 1 (fun _ ↦ γ)) * j (dvIdx β) 0 Fin.elim0) =
      ∑ α : Fin 2, ∑ γ : Fin 2,
        jetPosInv j α γ * j (dmIdx α γ) 1 (fun _ ↦ β) * j (dvIdx β) 0 Fin.elim0 := by
    intro β
    have hinv : ∀ α γ, jetPosInv j α γ = jetPosInv j γ α := fun α γ ↦ by
      fin_cases α <;> fin_cases γ <;> simp [jetPosInv, mat2Adj, jetMetricMat, hs0 0 1]
    have h13 : (∑ α : Fin 2, ∑ γ : Fin 2,
          jetPosInv j α γ * j (dmIdx β γ) 1 (fun _ ↦ α) * j (dvIdx β) 0 Fin.elim0) =
        ∑ α : Fin 2, ∑ γ : Fin 2,
          jetPosInv j α γ * j (dmIdx α β) 1 (fun _ ↦ γ) * j (dvIdx β) 0 Fin.elim0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hinv α γ, hs1 β γ α]
    simp only [add_sub_assoc, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [h13]; ring
  rw [Finset.sum_comm]
  simp_rw [heach]
  exact Finset.sum_comm

/-- Symmetrized trace form of `div_g V` using `mat2Inv` on symmetric jets. -/
noncomputable def symDiv (j : JetFiber 2 (2 * 2 + 2) 1) : ℝ :=
  (∑ α : Fin 2, j (dvIdx α) 1 (fun _ ↦ α)) +
    (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
      mat2Inv (jetMetricMat j) α γ * j (dmIdx α γ) 1 (fun _ ↦ β) * j (dvIdx β) 0 Fin.elim0

/-- Directional derivative of `symDiv` at `j₀` along `j'`. -/
noncomputable def symDivDeriv (j₀ j' : JetFiber 2 (2 * 2 + 2) 1) : ℝ :=
  (∑ α : Fin 2, j' (dvIdx α) 1 (fun _ ↦ α)) +
    (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
      (-(∑ σ : Fin 2, ∑ τ : Fin 2,
          mat2Inv (jetMetricMat j₀) α σ * j' (dmIdx σ τ) 0 Fin.elim0 *
            mat2Inv (jetMetricMat j₀) τ γ) *
          j₀ (dmIdx α γ) 1 (fun _ ↦ β) * j₀ (dvIdx β) 0 Fin.elim0 +
        mat2Inv (jetMetricMat j₀) α γ * j' (dmIdx α γ) 1 (fun _ ↦ β) *
          j₀ (dvIdx β) 0 Fin.elim0 +
        mat2Inv (jetMetricMat j₀) α γ * j₀ (dmIdx α γ) 1 (fun _ ↦ β) *
          j' (dvIdx β) 0 Fin.elim0)

/-- Evaluation equation for `symDivDeriv`. -/
theorem symDivDeriv_apply (j₀ j' : JetFiber 2 (2 * 2 + 2) 1) :
    symDivDeriv j₀ j' =
      (∑ α : Fin 2, j' (dvIdx α) 1 (fun _ ↦ α)) +
        (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
          (-(∑ σ : Fin 2, ∑ τ : Fin 2,
              mat2Inv (jetMetricMat j₀) α σ * j' (dmIdx σ τ) 0 Fin.elim0 *
                mat2Inv (jetMetricMat j₀) τ γ) *
              j₀ (dmIdx α γ) 1 (fun _ ↦ β) * j₀ (dvIdx β) 0 Fin.elim0 +
            mat2Inv (jetMetricMat j₀) α γ * j' (dmIdx α γ) 1 (fun _ ↦ β) *
              j₀ (dvIdx β) 0 Fin.elim0 +
            mat2Inv (jetMetricMat j₀) α γ * j₀ (dmIdx α γ) 1 (fun _ ↦ β) *
              j' (dvIdx β) 0 Fin.elim0) := rfl

/-- Equality `jetDivV j = symDiv j` for symmetric jets with `det g ∈ [3, 5]`. -/
theorem symDiv_eq_jetDivV {j : JetFiber 2 (2 * 2 + 2) 1}
    (hs0 : ∀ α β, j (dmIdx α β) 0 Fin.elim0 = j (dmIdx β α) 0 Fin.elim0)
    (hs1 : ∀ α β ρ, j (dmIdx α β) 1 (fun _ ↦ ρ) = j (dmIdx β α) 1 (fun _ ↦ ρ))
    (h3 : 3 ≤ mat2Det (jetMetricMat j)) (h5 : mat2Det (jetMetricMat j) ≤ 5) :
    jetDivV j = symDiv j := by
  rw [sym_jetDivV_eq hs0 hs1, symDiv]
  have hinv : ∀ α γ, jetPosInv j α γ = mat2Inv (jetMetricMat j) α γ := fun α γ ↦ by
    simp only [jetPosInv, mat2Inv, posDet_eq_of_mem h3 h5]
  simp_rw [hinv]

/-- Exact Fréchet derivative of `scalarDensityLagrangian` on symmetric jets with
`det g ∈ (3, 5)`. -/
theorem fderiv_scalarDensityLagrangian_apply {j₀ j' : JetFiber 2 (2 * 2 + 2) 1}
    (h0s0 : ∀ α β, j₀ (dmIdx α β) 0 Fin.elim0 = j₀ (dmIdx β α) 0 Fin.elim0)
    (h0s1 : ∀ α β ρ, j₀ (dmIdx α β) 1 (fun _ ↦ ρ) = j₀ (dmIdx β α) 1 (fun _ ↦ ρ))
    (h1s0 : ∀ α β, j' (dmIdx α β) 0 Fin.elim0 = j' (dmIdx β α) 0 Fin.elim0)
    (h1s1 : ∀ α β ρ, j' (dmIdx α β) 1 (fun _ ↦ ρ) = j' (dmIdx β α) 1 (fun _ ↦ ρ))
    (h3 : 3 < mat2Det (jetMetricMat j₀)) (h5 : mat2Det (jetMetricMat j₀) < 5) :
    fderiv ℝ scalarDensityLagrangian j₀ j' =
      (1 / 4 : ℝ) * Real.sqrt (mat2Det (jetMetricMat j₀)) *
          (∑ α : Fin 2, ∑ γ : Fin 2,
            mat2Inv (jetMetricMat j₀) α γ * j' (dmIdx α γ) 0 Fin.elim0) *
          (symDiv j₀) ^ 2 +
        Real.sqrt (mat2Det (jetMetricMat j₀)) * symDiv j₀ * symDivDeriv j₀ j' := by
  let M : ℝ → Fin 2 → Fin 2 → ℝ := fun t α γ ↦ jetMetricMat (j₀ + t • j') α γ
  have hM : ∀ α γ, HasDerivAt (fun t : ℝ ↦ M t α γ) (jetMetricMat j' α γ) (0 : ℝ) := fun α γ ↦ by
    have heq : (fun t : ℝ ↦ M t α γ) =
        fun t : ℝ ↦ jetMetricMat j₀ α γ + t * jetMetricMat j' α γ := rfl
    rw [heq]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (jetMetricMat j' α γ)).const_add
      (jetMetricMat j₀ α γ))
  have hM0 : M 0 = jetMetricMat j₀ := by ext α γ; simp [M]
  have hdet0 : mat2Det (M 0) ≠ 0 := by rw [hM0]; linarith
  have h3' : 3 < mat2Det (M 0) := by rwa [hM0]
  have h5' : mat2Det (M 0) < 5 := by rwa [hM0]
  have hsqrt := hasDerivAt_sqrt_posDet_mat2Det (M' := fun _ ↦ jetMetricMat j') hM
    (fun α β ↦ by rw [hM0]; exact h0s0 α β) h3' h5'
  rw [hM0] at hsqrt
  have hlin : ∀ (I : Fin 6) (k : Fin 2) (μ : Fin k → Fin 2),
      HasDerivAt (fun t : ℝ ↦ (j₀ + t • j') I k μ) (j' I k μ) (0 : ℝ) := fun I k μ ↦ by
    change HasDerivAt (fun t : ℝ ↦ j₀ I k μ + t * j' I k μ) (j' I k μ) (0 : ℝ)
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (j' I k μ)).const_add (j₀ I k μ))
  have hdiv : HasDerivAt (fun t : ℝ ↦ symDiv (j₀ + t • j')) (symDivDeriv j₀ j') (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ∑ α : Fin 2, (j₀ + t • j') (dvIdx α) 1 (fun _ ↦ α))
        (∑ α : Fin 2, j' (dvIdx α) 1 (fun _ ↦ α)) (0 : ℝ) :=
      HasDerivAt.fun_sum fun α _ ↦ hlin (dvIdx α) 1 (fun _ ↦ α)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
          mat2Inv (M t) α γ * (j₀ + t • j') (dmIdx α γ) 1 (fun _ ↦ β) *
            (j₀ + t • j') (dvIdx β) 0 Fin.elim0)
        ((1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
          (-(∑ σ : Fin 2, ∑ τ : Fin 2,
              mat2Inv (jetMetricMat j₀) α σ * jetMetricMat j' σ τ *
                mat2Inv (jetMetricMat j₀) τ γ) *
              j₀ (dmIdx α γ) 1 (fun _ ↦ β) * j₀ (dvIdx β) 0 Fin.elim0 +
            mat2Inv (jetMetricMat j₀) α γ * j' (dmIdx α γ) 1 (fun _ ↦ β) *
              j₀ (dvIdx β) 0 Fin.elim0 +
            mat2Inv (jetMetricMat j₀) α γ * j₀ (dmIdx α γ) 1 (fun _ ↦ β) *
              j' (dvIdx β) 0 Fin.elim0)) (0 : ℝ) := by
      refine HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_sum fun α _ ↦
        HasDerivAt.fun_sum fun β _ ↦ HasDerivAt.fun_sum fun γ _ ↦ ?_)
      have hi := hasDerivAt_mat2Inv (M' := fun _ ↦ jetMetricMat j') hM hdet0 α γ
      rw [hM0] at hi
      have hdm := hlin (dmIdx α γ) 1 (fun _ ↦ β)
      have hdv := hlin (dvIdx β) 0 Fin.elim0
      have hm1 := hi.mul hdm
      have hm2 := hm1.mul hdv
      refine hm2.congr_deriv ?_
      have hz0 : (j₀ + (0 : ℝ) • j') = j₀ := by simp
      have hzM : M 0 = jetMetricMat j₀ := hM0
      simp only [Pi.mul_apply, hz0, hzM]; ring
    exact (h1.add h2).congr_deriv rfl
  have hev : (fun t : ℝ ↦ scalarDensityLagrangian (j₀ + t • j')) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sqrt (posDet (mat2Det (M t))) *
        (symDiv (j₀ + t • j')) ^ 2 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ mat2Det (M t)) (0 : ℝ) :=
      (hasDerivAt_mat2Det (M' := fun _ ↦ jetMetricMat j') hM).continuousAt
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), 3 ≤ mat2Det (M t) ∧ mat2Det (M t) ≤ 5 :=
      (hcont.eventually (Ioo_mem_nhds h3' h5')).mono fun t ht ↦ ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    filter_upwards [hmem] with t ht
    have hts0 : ∀ α β, (j₀ + t • j') (dmIdx α β) 0 Fin.elim0 =
        (j₀ + t • j') (dmIdx β α) 0 Fin.elim0 := fun α β ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0s0 α β, h1s0 α β]
    have hts1 : ∀ α β ρ, (j₀ + t • j') (dmIdx α β) 1 (fun _ ↦ ρ) =
        (j₀ + t • j') (dmIdx β α) 1 (fun _ ↦ ρ) := fun α β ρ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0s1 α β ρ, h1s1 α β ρ]
    rw [scalarDensityLagrangian, symDiv_eq_jetDivV hts0 hts1 ht.1 ht.2]
  have hd_curve : HasDerivAt (fun t : ℝ ↦ scalarDensityLagrangian (j₀ + t • j'))
      ((1 / 4 : ℝ) * Real.sqrt (mat2Det (jetMetricMat j₀)) *
          (∑ α : Fin 2, ∑ γ : Fin 2,
            mat2Inv (jetMetricMat j₀) α γ * j' (dmIdx α γ) 0 Fin.elim0) *
          (symDiv j₀) ^ 2 +
        Real.sqrt (mat2Det (jetMetricMat j₀)) * symDiv j₀ * symDivDeriv j₀ j') (0 : ℝ) := by
    have hprod := ((hsqrt.const_mul (1 / 2 : ℝ)).mul (hdiv.fun_pow 2)).congr_of_eventuallyEq hev
    refine hprod.congr_deriv ?_
    have hz0 : (j₀ + (0 : ℝ) • j') = j₀ := by simp
    have hpos : posDet (mat2Det (jetMetricMat j₀)) = mat2Det (jetMetricMat j₀) :=
      posDet_eq_of_mem (le_of_lt h3) (le_of_lt h5)
    rw [hz0, hM0, hpos]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (mat2Det (jetMetricMat j₀)) *
        ∑ α, ∑ γ, mat2Inv (jetMetricMat j₀) α γ * j' (dmIdx α γ) 0 Fin.elim0) *
        (symDiv j₀) ^ 2 +
      (1 / 2 : ℝ) * Real.sqrt (mat2Det (jetMetricMat j₀)) *
        (2 * (symDiv j₀) ^ (2 - 1) * symDivDeriv j₀ j') = _
    ring
  have hcomp : HasDerivAt (fun t : ℝ ↦ scalarDensityLagrangian (j₀ + t • j'))
      (fderiv ℝ scalarDensityLagrangian j₀ j') (0 : ℝ) := by
    have hline : HasDerivAt (fun t : ℝ ↦ j₀ + t • j') j' (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const j').const_add j₀
    have hfd : HasFDerivAt scalarDensityLagrangian
        (fderiv ℝ scalarDensityLagrangian j₀) j₀ :=
      (contDiff_top_scalarDensityLagrangian.differentiable (by simp) j₀).hasFDerivAt
    have hcomp' := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hfd hline (by simp)
    exact hcomp'
  exact hcomp.unique hd_curve

end Papers.arxiv_2508_10540
