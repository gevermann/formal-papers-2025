module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_04197.ChapmanEnskogDiscrete
public import Papers.arxiv_2510_04197.DiscreteQuasiEq
public import Papers.arxiv_2510_04197.GradHermite
public import Papers.arxiv_2510_04197.GradHermiteEquilibria
public import Papers.arxiv_2510_04197.Model
public import Papers.arxiv_2510_04197.QuadratureLattices

import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Discrete Equilibrium Moment Producers and Low-Order Lattice Populations

Producers of `HasEquilibriumQuadMoments` on the D2Q16 and D2Q25 Gauss--Hermite velocity sets and
prescribed low-order symmetric Grad--Hermite moment families (`arXiv:2510.04197v2`, Section
2.3.3--2.3.4 `_main.tex:791-1056`, Appendix B `_main.tex:1889-2365`, Appendix E
`_main.tex:2655-2716`):

- `d2q16ScaledNodes`, `d2q25ScaledNodes`: scaled D2Q16 and D2Q25 discrete velocity sets.
- `eqGradPop`, `gEqGradPop`: discrete Grad--Hermite equilibrium population expansions.
- `hasEquilibriumQuadMoments_d2q16_totalEnergy`: exact recovery of `HasEquilibriumQuadMoments`
  under `.totalEnergy` from the order-3 `fEq` and order-2 `gEq` Grad--Hermite expansions on
  `d2q16ScaledNodes R Tref`.
- `hasEquilibriumQuadMoments_d2q25_internalNonTranslational`: exact recovery of
  `HasEquilibriumQuadMoments` under `.internalNonTranslational` from the order-4 `fEq` and
  order-2 `gEq` Grad--Hermite expansions on `d2q25ScaledNodes R Tref`.
- `momentFamily23`, `latticeGradPop23`, `d2q16_latticeGradPop23_moments`,
  `d2q25_latticeGradPop23_moments`: prescribed low-order symmetric moment families and their
  exact realization on D2Q16 and D2Q25.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_04197

/-! ### 1. Scaled D2Q16 / D2Q25 lattices and `HasEquilibriumQuadMoments` producers -/

/-- Scaled D2Q16 discrete velocity nodes `v_i = √(R * Tref) • d2q16Nodes i`. -/
def d2q16ScaledNodes (R Tref : ℝ) (i : Fin 16) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (R * Tref) • d2q16Nodes i

theorem d2q16ScaledNodes_def (R Tref : ℝ) :
    d2q16ScaledNodes R Tref = fun i ↦ Real.sqrt (R * Tref) • d2q16Nodes i :=
  funext fun _ ↦ d2q16ScaledNodes.eq_1 R Tref _

@[simp, grind =]
theorem d2q16ScaledNodes_apply (R Tref : ℝ) (i : Fin 16) :
    d2q16ScaledNodes R Tref i = Real.sqrt (R * Tref) • d2q16Nodes i :=
  d2q16ScaledNodes.eq_1 R Tref i

@[simp]
theorem d2q16ScaledNodes_one : d2q16ScaledNodes 1 1 = d2q16Nodes := by
  ext i c; simp

/-- Scaled D2Q25 discrete velocity nodes `v_i = √(R * Tref) • d2q25Nodes i`. -/
def d2q25ScaledNodes (R Tref : ℝ) (i : Fin 25) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (R * Tref) • d2q25Nodes i

theorem d2q25ScaledNodes_def (R Tref : ℝ) :
    d2q25ScaledNodes R Tref = fun i ↦ Real.sqrt (R * Tref) • d2q25Nodes i :=
  funext fun _ ↦ d2q25ScaledNodes.eq_1 R Tref _

@[simp, grind =]
theorem d2q25ScaledNodes_apply (R Tref : ℝ) (i : Fin 25) :
    d2q25ScaledNodes R Tref i = Real.sqrt (R * Tref) • d2q25Nodes i :=
  d2q25ScaledNodes.eq_1 R Tref i

@[simp]
theorem d2q25ScaledNodes_one : d2q25ScaledNodes 1 1 = d2q25Nodes := by
  ext i c; simp

/-- Order-`N` discrete Grad--Hermite equilibrium population for `fEq` at reference variance
`R * Tref`. -/
def eqGradPop (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (w : Fin Q → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (R T Tref : ℝ) (i : Fin Q) : ℝ :=
  gradHermiteExpansion N
    (fun n idx ↦ hermiteCoeffFromMoments (eqMomentTensor 2 ρ u R T) n idx (R * Tref))
    (R * Tref) (w i) (v i)

theorem eqGradPop_def (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (w : Fin Q → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (R T Tref : ℝ) :
    eqGradPop N v w ρ u R T Tref = fun i ↦ gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (eqMomentTensor 2 ρ u R T) n idx (R * Tref))
      (R * Tref) (w i) (v i) :=
  funext fun _ ↦ eqGradPop.eq_1 N v w ρ u R T Tref _

@[simp, grind =]
theorem eqGradPop_apply (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (w : Fin Q → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (R T Tref : ℝ) (i : Fin Q) :
    eqGradPop N v w ρ u R T Tref i = gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (eqMomentTensor 2 ρ u R T) n idx (R * Tref))
      (R * Tref) (w i) (v i) :=
  eqGradPop.eq_1 N v w ρ u R T Tref i

/-- Order-`N` discrete Grad--Hermite equilibrium population for `gEq split` at reference variance
`R * Tref`. -/
def gEqGradPop (split : EnergySplit) (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (w : Fin Q → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (R Cᵥ T Tref : ℝ) (i : Fin Q) : ℝ :=
  gradHermiteExpansion N
    (fun n idx ↦ hermiteCoeffFromMoments (gEqMomentTensor split 2 ρ u R Cᵥ T) n idx (R * Tref))
    (R * Tref) (w i) (v i)

theorem gEqGradPop_def (split : EnergySplit) (N : ℕ) {Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (w : Fin Q → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (R Cᵥ T Tref : ℝ) :
    gEqGradPop split N v w ρ u R Cᵥ T Tref = fun i ↦ gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (gEqMomentTensor split 2 ρ u R Cᵥ T) n idx (R * Tref))
      (R * Tref) (w i) (v i) :=
  funext fun _ ↦ gEqGradPop.eq_1 split N v w ρ u R Cᵥ T Tref _

@[simp, grind =]
theorem gEqGradPop_apply (split : EnergySplit) (N : ℕ) {Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin 2)) (w : Fin Q → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (R Cᵥ T Tref : ℝ) (i : Fin Q) :
    gEqGradPop split N v w ρ u R Cᵥ T Tref i = gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (gEqMomentTensor split 2 ρ u R Cᵥ T) n idx (R * Tref))
      (R * Tref) (w i) (v i) :=
  gEqGradPop.eq_1 split N v w ρ u R Cᵥ T Tref i

private def finTwoProdEquiv (q : ℕ) :
    Fin q × Fin q ≃ ((c : Fin 2) → Fin (![q, q] c)) where
  toFun p c := match c with | 0 => p.1 | 1 => p.2
  invFun idx := (idx 0, idx 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv idx := by funext c; fin_cases c <;> rfl

private lemma lattice_sum_eq_gh {q n : ℕ} (eQ : Fin n ≃ Fin q × Fin q)
    {v : Fin n → EuclideanSpace ℝ (Fin 2)} {w : Fin n → ℝ} {R Tref : ℝ}
    (hv : ∀ i, v i = Real.sqrt (R * Tref) •
      !₂[Quadrature.gaussHermiteNodes q (eQ i).1, Quadrature.gaussHermiteNodes q (eQ i).2])
    (hw : ∀ i, w i = Quadrature.gaussHermiteWeight q (eQ i).1 *
      Quadrature.gaussHermiteWeight q (eQ i).2)
    (N m : ℕ) (a : (k : ℕ) → (Fin k → Fin 2) → ℝ) (mIdx : Fin m → Fin 2) :
    ∑ i : Fin n, (∏ j : Fin m, v i (mIdx j)) *
        gradHermiteExpansion N a (R * Tref) (w i) (v i) =
      ∑ qIdx : (c : Fin 2) → Fin (![q, q] c),
        (∏ j : Fin m, (scaledGaussHermiteVel ![q, q] (R * Tref) qIdx) (mIdx j)) *
          gradHermiteExpansion N a (R * Tref) (tensorGHWeight ![q, q] qIdx)
            (scaledGaussHermiteVel ![q, q] (R * Tref) qIdx) := by
  let e : Fin n ≃ ((c : Fin 2) → Fin (![q, q] c)) := eQ.trans (finTwoProdEquiv q)
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  have hvi : v i = scaledGaussHermiteVel ![q, q] (R * Tref) (e i) := by
    ext c; rw [hv i, PiLp.smul_apply, smul_eq_mul, scaledGaussHermiteVel_apply]
    fin_cases c <;> rfl
  have hwi : w i = tensorGHWeight ![q, q] (e i) := by
    rw [hw i, tensorGHWeight_apply, Fin.prod_univ_two]; rfl
  rw [hvi, hwi]

/-- Rewrites a D2Q16 Grad--Hermite weighted moment sum as the corresponding 2D tensor
Gauss--Hermite quadrature sum over `![4, 4]`. -/
theorem d2q16_sum_eq_gh {R Tref : ℝ} (N m : ℕ) (a : (k : ℕ) → (Fin k → Fin 2) → ℝ)
    (mIdx : Fin m → Fin 2) :
    ∑ i : Fin 16, (∏ j : Fin m, d2q16ScaledNodes R Tref i (mIdx j)) *
        gradHermiteExpansion N a (R * Tref) (d2q16Weights i) (d2q16ScaledNodes R Tref i) =
      ∑ qIdx : (c : Fin 2) → Fin (![4, 4] c),
        (∏ j : Fin m, (scaledGaussHermiteVel ![4, 4] (R * Tref) qIdx) (mIdx j)) *
          gradHermiteExpansion N a (R * Tref) (tensorGHWeight ![4, 4] qIdx)
            (scaledGaussHermiteVel ![4, 4] (R * Tref) qIdx) :=
  lattice_sum_eq_gh d2q16Equiv (fun i ↦ by rw [d2q16ScaledNodes_apply, d2q16Nodes_eq_gaussHermite])
    d2q16Weights_eq_gaussHermite N m a mIdx

/-- Rewrites a D2Q25 Grad--Hermite weighted moment sum as the corresponding 2D tensor
Gauss--Hermite quadrature sum over `![5, 5]`. -/
theorem d2q25_sum_eq_gh {R Tref : ℝ} (N m : ℕ) (a : (k : ℕ) → (Fin k → Fin 2) → ℝ)
    (mIdx : Fin m → Fin 2) :
    ∑ i : Fin 25, (∏ j : Fin m, d2q25ScaledNodes R Tref i (mIdx j)) *
        gradHermiteExpansion N a (R * Tref) (d2q25Weights i) (d2q25ScaledNodes R Tref i) =
      ∑ qIdx : (c : Fin 2) → Fin (![5, 5] c),
        (∏ j : Fin m, (scaledGaussHermiteVel ![5, 5] (R * Tref) qIdx) (mIdx j)) *
          gradHermiteExpansion N a (R * Tref) (tensorGHWeight ![5, 5] qIdx)
            (scaledGaussHermiteVel ![5, 5] (R * Tref) qIdx) :=
  lattice_sum_eq_gh d2q25Equiv (fun i ↦ by rw [d2q25ScaledNodes_apply, d2q25Nodes_eq_gaussHermite])
    d2q25Weights_eq_gaussHermite N m a mIdx

/-- **Producer (`HasEquilibriumQuadMoments` on D2Q16, Split `I`)**: for all `0 < R, T, Tref`,
the order-3 Grad--Hermite expansion of `fEq` and order-2 Grad--Hermite expansion of
`gEq .totalEnergy` on `d2q16ScaledNodes R Tref` satisfy `HasEquilibriumQuadMoments .totalEnergy`. -/
theorem hasEquilibriumQuadMoments_d2q16_totalEnergy (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T Tref : ℝ} (hT : 0 < T) (hTref : 0 < Tref) :
    HasEquilibriumQuadMoments .totalEnergy (d2q16ScaledNodes R Tref) ρ u R Cᵥ T
      (eqGradPop 3 (d2q16ScaledNodes R Tref) d2q16Weights ρ u R T Tref)
      (gEqGradPop .totalEnergy 2 (d2q16ScaledNodes R Tref) d2q16Weights ρ u R Cᵥ T Tref) := by
  let v := d2q16ScaledNodes R Tref
  let f₀ := eqGradPop 3 v d2q16Weights ρ u R T Tref
  let g₀ := gEqGradPop .totalEnergy 2 v d2q16Weights ρ u R Cᵥ T Tref
  have hQ : ∀ c : Fin 2, 1 ≤ ![4, 4] c := fun c ↦ by fin_cases c <;> decide
  have hf_ex : ∀ {m : ℕ} (hm : m ≤ 3) (mIdx : Fin m → Fin 2),
      ∑ i : Fin 16, (∏ j : Fin m, v i (mIdx j)) * f₀ i = eqMomentTensor 2 ρ u R T m mIdx := by
    intro m hm mIdx
    have hdeg : ∀ c : Fin 2, m + 3 ≤ 2 * ![4, 4] c - 1 :=
      fun c ↦ by fin_cases c <;> dsimp <;> omega
    simpa only [f₀, eqGradPop_apply] using (d2q16_sum_eq_gh 3 m _ mIdx).trans
      (eq_gradHermiteExpansion_moment_exact ![4, 4] hm hQ hdeg ρ u hR hTref mIdx)
  have hg_ex : ∀ {m : ℕ} (hm : m ≤ 2) (mIdx : Fin m → Fin 2),
      ∑ i : Fin 16, (∏ j : Fin m, v i (mIdx j)) * g₀ i =
        gEqMomentTensor .totalEnergy 2 ρ u R Cᵥ T m mIdx := by
    intro m hm mIdx
    have hdeg : ∀ c : Fin 2, m + 2 ≤ 2 * ![4, 4] c - 1 :=
      fun c ↦ by fin_cases c <;> dsimp <;> omega
    simpa only [g₀, gEqGradPop_apply] using (d2q16_sum_eq_gh 2 m _ mIdx).trans
      (gEq_gradHermiteExpansion_moment_exact .totalEnergy ![4, 4] hm hQ hdeg ρ u hR Cᵥ T hTref
        mIdx)
  rw [hasEquilibriumQuadMoments_iff]
  refine ⟨?_, fun α ↦ ?_, fun α β ↦ ?_, fun α β γ ↦ ?_, ?_, fun α ↦ ?_, fun α β ↦ ?_⟩
  · rw [discM0_def]; simpa only [Fin.prod_univ_zero, one_mul] using
      (hf_ex (by decide) Fin.elim0).trans (eqMomentTensor_zero 2 ρ u hR hT Fin.elim0)
  · rw [discM1_apply]; simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using
      (hf_ex (by decide) ![α]).trans (eqMomentTensor_one 2 ρ u hR hT α)
  · rw [discM2_def]
    simpa only [Fin.prod_univ_two, mul_assoc, pressure_def, Matrix.cons_val_zero,
      Matrix.cons_val_one] using
      (hf_ex (by decide) ![α, β]).trans (eqMomentTensor_two 2 ρ u hR hT α β)
  · rw [discM3_def]
    simpa only [Fin.prod_univ_three, mul_assoc, pressure_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      (hf_ex (by decide) ![α, β, γ]).trans (eqMomentTensor_three 2 ρ u hR hT α β γ)
  · rw [discEnergy_totalEnergy, discM0_def]; simpa only [Fin.prod_univ_zero, one_mul] using
      (hg_ex (by decide) Fin.elim0).trans
        (gEqMomentTensor_totalEnergy_zero 2 ρ u hR Cᵥ hT Fin.elim0)
  · rw [discEnergyFlux_totalEnergy_apply, discM1_apply]
    simpa only [Fin.prod_univ_one, pressure_def, Matrix.cons_val_zero] using
      (hg_ex (by decide) ![α]).trans (gEqMomentTensor_totalEnergy_one 2 ρ u hR Cᵥ hT α)
  · rw [discMoment2Energy_totalEnergy, discM2_def]
    simpa only [Fin.prod_univ_two, mul_assoc, pressure_def, Matrix.cons_val_zero,
      Matrix.cons_val_one] using
      (hg_ex (by decide) ![α, β]).trans (gEqMomentTensor_totalEnergy_two 2 ρ u hR Cᵥ hT α β)

/-- **Producer (`HasEquilibriumQuadMoments` on D2Q25, Split `II`)**: for all `0 < R, T, Tref`,
the order-4 Grad--Hermite expansion of `fEq` and order-2 Grad--Hermite expansion of
`gEq .internalNonTranslational` on `d2q25ScaledNodes R Tref` satisfy
`HasEquilibriumQuadMoments .internalNonTranslational`. -/
theorem hasEquilibriumQuadMoments_d2q25_internalNonTranslational (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T Tref : ℝ} (hT : 0 < T)
    (hTref : 0 < Tref) :
    HasEquilibriumQuadMoments .internalNonTranslational (d2q25ScaledNodes R Tref) ρ u R Cᵥ T
      (eqGradPop 4 (d2q25ScaledNodes R Tref) d2q25Weights ρ u R T Tref)
      (gEqGradPop .internalNonTranslational 2 (d2q25ScaledNodes R Tref) d2q25Weights ρ u R Cᵥ T
        Tref) := by
  let v := d2q25ScaledNodes R Tref
  let f₀ := eqGradPop 4 v d2q25Weights ρ u R T Tref
  let g₀ := gEqGradPop .internalNonTranslational 2 v d2q25Weights ρ u R Cᵥ T Tref
  have hQ : ∀ c : Fin 2, 1 ≤ ![5, 5] c := fun c ↦ by fin_cases c <;> decide
  have hf_ex : ∀ {m : ℕ} (hm : m ≤ 4) (mIdx : Fin m → Fin 2),
      ∑ i : Fin 25, (∏ j : Fin m, v i (mIdx j)) * f₀ i = eqMomentTensor 2 ρ u R T m mIdx := by
    intro m hm mIdx
    have hdeg : ∀ c : Fin 2, m + 4 ≤ 2 * ![5, 5] c - 1 :=
      fun c ↦ by fin_cases c <;> dsimp <;> omega
    simpa only [f₀, eqGradPop_apply] using (d2q25_sum_eq_gh 4 m _ mIdx).trans
      (eq_gradHermiteExpansion_moment_exact ![5, 5] hm hQ hdeg ρ u hR hTref mIdx)
  have hg_ex : ∀ {m : ℕ} (hm : m ≤ 2) (mIdx : Fin m → Fin 2),
      ∑ i : Fin 25, (∏ j : Fin m, v i (mIdx j)) * g₀ i =
        gEqMomentTensor .internalNonTranslational 2 ρ u R Cᵥ T m mIdx := by
    intro m hm mIdx
    have hdeg : ∀ c : Fin 2, m + 2 ≤ 2 * ![5, 5] c - 1 :=
      fun c ↦ by fin_cases c <;> dsimp <;> omega
    simpa only [g₀, gEqGradPop_apply] using (d2q25_sum_eq_gh 2 m _ mIdx).trans
      (gEq_gradHermiteExpansion_moment_exact .internalNonTranslational ![5, 5] hm hQ hdeg ρ u hR
        Cᵥ T hTref mIdx)
  have hf2 : ∀ α β : Fin 2,
      discM2 v f₀ α β = ρ * u α * u β + pressure ρ R T * (if α = β then 1 else 0) :=
    fun α β ↦ by
      rw [discM2_def]
      simpa only [Fin.prod_univ_two, mul_assoc, pressure_def, Matrix.cons_val_zero,
        Matrix.cons_val_one] using
        (hf_ex (by decide) ![α, β]).trans (eqMomentTensor_two 2 ρ u hR hT α β)
  have hf3 : ∀ α β γ : Fin 2,
      discM3 v f₀ α β γ = ρ * u α * u β * u γ + pressure ρ R T * cyc3 u α β γ :=
    fun α β γ ↦ by
      rw [discM3_def]
      simpa only [Fin.prod_univ_three, mul_assoc, pressure_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
        (hf_ex (by decide) ![α, β, γ]).trans (eqMomentTensor_three 2 ρ u hR hT α β γ)
  have htr : discTraceM2 v f₀ = ρ * ‖u‖ ^ 2 + 2 * ρ * R * T := by
    rw [discTraceM2_def, Fin.sum_univ_two, hf2 0 0, hf2 1 1, pressure_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [↓reduceIte, mul_one]; ring
  rw [hasEquilibriumQuadMoments_iff]
  refine ⟨?_, fun α ↦ ?_, hf2, hf3, ?_, fun α ↦ ?_, fun α β ↦ ?_⟩
  · rw [discM0_def]; simpa only [Fin.prod_univ_zero, one_mul] using
      (hf_ex (by decide) Fin.elim0).trans (eqMomentTensor_zero 2 ρ u hR hT Fin.elim0)
  · rw [discM1_apply]; simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using
      (hf_ex (by decide) ![α]).trans (eqMomentTensor_one 2 ρ u hR hT α)
  · have hg0 : discM0 g₀ = ρ * (Cᵥ * T - R * T * ((2 : ℕ) / 2)) := by
      rw [discM0_def]; simpa only [Fin.prod_univ_zero, one_mul] using
        (hg_ex (by decide) Fin.elim0).trans
          (gEqMomentTensor_internalNonTranslational_zero 2 ρ u hR Cᵥ hT Fin.elim0)
    rw [discEnergy_internalNonTranslational, hg0, htr, totalEnergy_def]; norm_num; ring
  · have hg1 : discM1 v g₀ α = ρ * (Cᵥ * T - R * T * ((2 : ℕ) / 2)) * u α := by
      rw [discM1_apply]; simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using
        (hg_ex (by decide) ![α]).trans
          (gEqMomentTensor_internalNonTranslational_one 2 ρ u hR Cᵥ hT α)
    have hm3c : discM3Contracted v f₀ α =
        ρ * u α * ‖u‖ ^ 2 + ρ * (R * T) * (u α * ((2 : ℕ) + 2)) := by
      rw [discM3Contracted_eq_sum_diag]; simp_rw [hf3, cyc3_apply]
      rw [Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pressure_def]
      fin_cases α <;> simp <;> ring
    rw [discEnergyFlux_internalNonTranslational_apply, hg1, hm3c, totalEnergy_def, pressure_def]
    norm_num; ring
  · have hg2 : discM2 v g₀ α β =
        ρ * (Cᵥ * T - R * T * ((2 : ℕ) / 2)) *
          (u α * u β + R * T * (if α = β then 1 else 0)) := by
      rw [discM2_def]
      simpa only [Fin.prod_univ_two, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one] using
        (hg_ex (by decide) ![α, β]).trans
          (gEqMomentTensor_internalNonTranslational_two 2 ρ u hR Cᵥ hT α β)
    have hm4c : ∑ γ : Fin 2, discM4 v f₀ α β γ γ =
        ρ * u α * u β * ‖u‖ ^ 2 +
          ρ * (R * T) * (u α * u β * ((2 : ℕ) + 4) + ‖u‖ ^ 2 * (if α = β then 1 else 0)) +
          ρ * (R * T) ^ 2 * ((if α = β then 1 else 0) * ((2 : ℕ) + 2)) := by
      have hf4 : ∀ γ, discM4 v f₀ α β γ γ = eqMomentTensor 2 ρ u R T 4 ![α, β, γ, γ] := fun γ ↦ by
        rw [discM4_def]
        simpa only [Fin.prod_univ_four, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] using
          hf_ex (by decide) ![α, β, γ, γ]
      simp_rw [hf4]; exact sum_eqMomentTensor_four_contract 2 ρ u hR hT α β
    rw [discMoment2Energy_internalNonTranslational, hg2, hm4c, totalEnergy_def, pressure_def]
    by_cases h : α = β <;> simp [h] <;> norm_num <;> ring

/-! ### 2. Prescribed low-order symmetric moment families on D2Q16 and D2Q25 -/

/-- Symmetric moment family prescribed at orders `1` (`m1`), `2` (`m2`), and `3`
(`(1 / 2) * symmDelta3 w`), vanishing at order `0` and orders `≥ 4`. -/
def momentFamily23 (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    (k : ℕ) → (Fin k → Fin 2) → ℝ
  | 0, _ => 0
  | 1, idx => m1 (idx 0)
  | 2, idx => m2 (idx 0) (idx 1)
  | 3, idx => (1 / 2 : ℝ) * symmDelta3 w (idx 0) (idx 1) (idx 2)
  | _ + 4, _ => 0

@[simp, grind =]
theorem momentFamily23_zero (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (idx : Fin 0 → Fin 2) : momentFamily23 m1 m2 w 0 idx = 0 :=
  momentFamily23.eq_1 m1 m2 w idx

@[simp, grind =]
theorem momentFamily23_one (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (idx : Fin 1 → Fin 2) : momentFamily23 m1 m2 w 1 idx = m1 (idx 0) :=
  momentFamily23.eq_2 m1 m2 w idx

@[simp, grind =]
theorem momentFamily23_two (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (idx : Fin 2 → Fin 2) : momentFamily23 m1 m2 w 2 idx = m2 (idx 0) (idx 1) :=
  momentFamily23.eq_3 m1 m2 w idx

@[simp, grind =]
theorem momentFamily23_three (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (idx : Fin 3 → Fin 2) :
    momentFamily23 m1 m2 w 3 idx = (1 / 2 : ℝ) * symmDelta3 w (idx 0) (idx 1) (idx 2) :=
  momentFamily23.eq_4 m1 m2 w idx

@[simp, grind =]
theorem momentFamily23_add_four (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (k : ℕ) (idx : Fin (k + 4) → Fin 2) : momentFamily23 m1 m2 w (k + 4) idx = 0 :=
  momentFamily23.eq_5 m1 m2 w k idx

/-- Order-`N` discrete Grad--Hermite population on nodes `v` and weights `wQ` realizing
`momentFamily23 m1 m2 w` at reference variance `θref = 1`. -/
def latticeGradPop23 (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (wQ : Fin Q → ℝ) (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (i : Fin Q) : ℝ :=
  gradHermiteExpansion N
    (fun n idx ↦ hermiteCoeffFromMoments (momentFamily23 m1 m2 w) n idx 1) 1 (wQ i) (v i)

theorem latticeGradPop23_def (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (wQ : Fin Q → ℝ) (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    latticeGradPop23 N v wQ m1 m2 w = fun i ↦ gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (momentFamily23 m1 m2 w) n idx 1) 1 (wQ i) (v i) :=
  funext fun _ ↦ latticeGradPop23.eq_1 N v wQ m1 m2 w _

@[simp, grind =]
theorem latticeGradPop23_apply (N : ℕ) {Q : ℕ} (v : Fin Q → EuclideanSpace ℝ (Fin 2))
    (wQ : Fin Q → ℝ) (m1 : Fin 2 → ℝ) (m2 : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (i : Fin Q) : latticeGradPop23 N v wQ m1 m2 w i = gradHermiteExpansion N
      (fun n idx ↦ hermiteCoeffFromMoments (momentFamily23 m1 m2 w) n idx 1) 1 (wQ i) (v i) :=
  latticeGradPop23.eq_1 N v wQ m1 m2 w i

private lemma symmDelta3_swap_left (w : Fin 2 → ℝ) (a b c : Fin 2) :
    symmDelta3 w a b c = symmDelta3 w b a c := by
  simp only [symmDelta3_def, eq_comm (a := b) (b := a)]; ring

private lemma symmDelta3_swap_right (w : Fin 2 → ℝ) (a b c : Fin 2) :
    symmDelta3 w a b c = symmDelta3 w a c b := by
  simp only [symmDelta3_def, eq_comm (a := c) (b := b)]; ring

private lemma isSymmetricMoments_momentFamily23 (m1 : Fin 2 → ℝ)
    {m2 : Fin 2 → Fin 2 → ℝ} (hm2 : ∀ α β, m2 α β = m2 β α) (w : Fin 2 → ℝ) (N : ℕ) :
    IsSymmetricMoments (momentFamily23 m1 m2 w) N := by
  rw [IsSymmetricMoments_def]
  intro k _ σ idx
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ ∃ k', k = k' + 4 := by
    rcases lt_or_ge k 4 with hk | hk
    · omega
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨k - 4, by omega⟩
  rcases hk_cases with rfl | rfl | rfl | rfl | ⟨k', rfl⟩
  · simp only [momentFamily23_zero]
  · simp only [momentFamily23_one, Function.comp_apply, Subsingleton.elim (σ 0) 0]
  · have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    simp only [momentFamily23_two, Function.comp_apply]
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rw [h0, h1]
    · rw [h0, h1]; exact hm2 _ _
    · exact absurd (h0.trans h1.symm) h01
  · simp only [momentFamily23_three, Function.comp_apply]; congr 1
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 (σ 0) with h0 | h0 | h0 <;>
    rcases hfin3 (σ 1) with h1 | h1 | h1 <;>
    rcases hfin3 (σ 2) with h2 | h2 | h2 <;>
      first
      | exact absurd (h0.trans h1.symm) h01
      | exact absurd (h0.trans h2.symm) h02
      | exact absurd (h1.trans h2.symm) h12
      | rw [h0, h1, h2]
    · rw [symmDelta3_swap_right]
    · rw [symmDelta3_swap_left]
    · rw [symmDelta3_swap_right, symmDelta3_swap_left]
    · rw [symmDelta3_swap_left, symmDelta3_swap_right]
    · rw [symmDelta3_swap_left, symmDelta3_swap_right, symmDelta3_swap_left]
  · simp only [momentFamily23_add_four]

/-- Exact low-order moments (`discM0`, `discM1`, `discM2`, and `discM3` when `N = 3`) of
`latticeGradPop23 N d2q16Nodes d2q16Weights m1 m2 w`. -/
theorem d2q16_latticeGradPop23_moments {N : ℕ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3)
    (m1 : Fin 2 → ℝ) {m2 : Fin 2 → Fin 2 → ℝ} (hm2 : ∀ α β, m2 α β = m2 β α) (w : Fin 2 → ℝ) :
    let f := latticeGradPop23 N d2q16Nodes d2q16Weights m1 m2 w
    discM0 f = 0 ∧ (∀ α : Fin 2, discM1 d2q16Nodes f α = m1 α) ∧
    (∀ α β : Fin 2, discM2 d2q16Nodes f α β = m2 α β) ∧
    (N = 3 → ∀ α β γ : Fin 2,
      discM3 d2q16Nodes f α β γ = (1 / 2 : ℝ) * symmDelta3 w α β γ) := by
  intro f
  have hM := isSymmetricMoments_momentFamily23 m1 hm2 w N
  have hex : ∀ {m : ℕ} (hm : m ≤ N) (idx : Fin m → Fin 2),
      ∑ i : Fin 16, (∏ j : Fin m, d2q16Nodes i (idx j)) * f i = momentFamily23 m1 m2 w m idx :=
    fun hm idx ↦ by simpa only [f, latticeGradPop23_apply] using
      d2q16_gradHermite_moment_exact hN3 hm hM idx
  refine ⟨?_, fun α ↦ ?_, fun α β ↦ ?_, fun hN3' α β γ ↦ ?_⟩
  · rw [discM0_def]; simpa only [Fin.prod_univ_zero, one_mul, momentFamily23_zero] using
      hex (Nat.zero_le _) Fin.elim0
  · rw [discM1_apply]
    simpa only [Fin.prod_univ_one, momentFamily23_one, Matrix.cons_val_zero] using
      hex (by omega) ![α]
  · rw [discM2_def]
    simpa only [Fin.prod_univ_two, mul_assoc, momentFamily23_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hex hN2 ![α, β]
  · rw [discM3_def]
    simpa only [Fin.prod_univ_three, mul_assoc, momentFamily23_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      hex (by omega) ![α, β, γ]

/-- Exact low-order moments (`discM0`, `discM1`, `discM2`, and contracted `discM3Contracted` plus
vanishing `discM4` when `N = 4`) of `latticeGradPop23 N d2q25Nodes d2q25Weights m1 m2 w`. -/
theorem d2q25_latticeGradPop23_moments {N : ℕ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4)
    (m1 : Fin 2 → ℝ) {m2 : Fin 2 → Fin 2 → ℝ} (hm2 : ∀ α β, m2 α β = m2 β α) (w : Fin 2 → ℝ) :
    let f := latticeGradPop23 N d2q25Nodes d2q25Weights m1 m2 w
    discM0 f = 0 ∧ (∀ α : Fin 2, discM1 d2q25Nodes f α = m1 α) ∧
    (∀ α β : Fin 2, discM2 d2q25Nodes f α β = m2 α β) ∧
    (N = 4 → (∀ α : Fin 2, discM3Contracted d2q25Nodes f α = 2 * w α) ∧
      (∀ α β γ δ : Fin 2, discM4 d2q25Nodes f α β γ δ = 0)) := by
  intro f
  have hM := isSymmetricMoments_momentFamily23 m1 hm2 w N
  have hex : ∀ {m : ℕ} (hm : m ≤ N) (idx : Fin m → Fin 2),
      ∑ i : Fin 25, (∏ j : Fin m, d2q25Nodes i (idx j)) * f i = momentFamily23 m1 m2 w m idx :=
    fun hm idx ↦ by simpa only [f, latticeGradPop23_apply] using
      d2q25_gradHermite_moment_exact hN4 hm hM idx
  refine ⟨?_, fun α ↦ ?_, fun α β ↦ ?_, fun hN4' ↦ ⟨fun α ↦ ?_, fun α β γ δ ↦ ?_⟩⟩
  · rw [discM0_def]; simpa only [Fin.prod_univ_zero, one_mul, momentFamily23_zero] using
      hex (Nat.zero_le _) Fin.elim0
  · rw [discM1_apply]
    simpa only [Fin.prod_univ_one, momentFamily23_one, Matrix.cons_val_zero] using
      hex (by omega) ![α]
  · rw [discM2_def]
    simpa only [Fin.prod_univ_two, mul_assoc, momentFamily23_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hex hN2 ![α, β]
  · rw [discM3Contracted_eq_sum_diag]
    have hm3 : ∀ β : Fin 2, discM3 d2q25Nodes f α β β = (1 / 2 : ℝ) * symmDelta3 w α β β :=
      fun β ↦ by
        rw [discM3_def]
        simpa only [Fin.prod_univ_three, mul_assoc, momentFamily23_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
          hex (by omega) ![α, β, β]
    simp_rw [hm3, symmDelta3_def, Fin.sum_univ_two]
    fin_cases α <;> norm_num <;> ring
  · rw [discM4_def]
    simpa only [Fin.prod_univ_four, mul_assoc, momentFamily23_add_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val] using hex (by omega) ![α, β, γ, δ]

end Papers.arxiv_2510_04197
