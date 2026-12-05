module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. Taylor, "Convex Pollution Control
   of Wastewater Treatment Systems", arXiv:2510.03918, https://arxiv.org/abs/2510.03918.
   Original paper copyright (c) 2025 Joshua A. Taylor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2510_03918.TrajectorySOCP

/-!
# Biochemical Process Model and Simulation Horizon Setup

This module formalizes the 5-species, 4-reaction Contois biochemical treatment model, the
stoichiometric matrix `\kappa_i \in \mathbb{R}^{5 \times 4}`, the Table I
reaction parameters for Plants 1, 2, and 3, and the third-order Adams–Moulton discretization and
horizon parameters of Section 4 in
`PollutionControlTCST.tex`.

## Main declarations

* `Papers.arxiv_2510_03918.PlantBiochemParams`: Contois maximum growth rates, scaled
  half-saturation constants, and stoichiometric yield coefficients for the 5-species (`BOD`,
  `\mathrm{NH}_4^+`, `\mathrm{NO}_2^-`, `\mathrm{NO}_3^-`, `X`), 4-reaction plant model.
* `Papers.arxiv_2510_03918.parisPlant1Params`, `Papers.arxiv_2510_03918.parisPlant2Params`,
  `Papers.arxiv_2510_03918.parisPlant3Params`: Table I reaction
  parameters for Plants 1, 2, and 3.
* `Papers.arxiv_2510_03918.parisStoichMatrix`: the `5 \times 4` stoichiometric matrix `\kappa_i`,
  together with substrate consumption sign theorems and internal nitrification nitrogen-balance
  conservation (`parisStoichMatrix_nitrification_nitrogen_conserved`).
* `Papers.arxiv_2510_03918.parisContoisRates`,
  `Papers.arxiv_2510_03918.parisContoisRates_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2510_03918.concaveOn_parisContoisRates`: exact Lorentz second-order cone
  reformulation and joint concavity of all four Contois reaction rates across Plants 1, 2, and 3.
* `Papers.arxiv_2510_03918.parisHorizon_parameters_consistent`: arithmetic verification of the
  Section 4 control period (`15` min), discretization step (`3` min), hold ratio (`5`), horizon
  (`H = 160`, `8` hours), `50`-hour simulation (`200` periods), third-order Adams–Moulton
  consistency (`adamsMoulton2`), and lookback sufficiency (`2 + dMax ≤ τIC`).

## Source correspondence

* `\label{sec:simulations}`, `\label{GrowthPar}`: `PlantBiochemParams`, `parisPlant1Params`,
  `parisPlant2Params`, `parisPlant3Params`, `parisStoichMatrix`, `parisContoisRates`,
  `parisContoisRates_le_iff_mem_secondOrderCone`, `concaveOn_parisContoisRates`,
  `parisHorizon_parameters_consistent`.

## Formalization Notes

* In `\label{sec:simulations}`, the stoichiometric matrix `\kappa_i` is introduced "for each plant
  `i \in \mathcal{S}`" (a typographical slip for `i \in \mathcal{T}`), and row 5 of `\kappa_i` is
  printed as `y_i^{X,\mathrm{BOD}} & y_i^{X,\mathrm{NH}_4^+} 0 & 0 & 0` (missing `&` between
  `y_i^{X,\mathrm{NH}_4^+}` and `0`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03918

open scoped Matrix

section PlantBiochemModel

/-- Biochemical kinetic and stoichiometric parameters for a treatment plant modeling four
substrates (`0 = BOD`, `1 = NH₄⁺`, `2 = NO₂⁻`, `3 = NO₃⁻`) and one biomass (`4 = X`) under four
Contois reactions. -/
@[ext]
structure PlantBiochemParams where
  /-- Maximum Contois growth rate `\mu^{\mathrm{BOD}}` (`\mathrm{day}^{-1}`). -/
  muBOD : ℝ
  /-- Maximum Contois growth rate `\mu^{\mathrm{NH}_4^+}` (`\mathrm{day}^{-1}`). -/
  muNH4 : ℝ
  /-- Maximum Contois growth rate `\mu^{\mathrm{NO}_2^-}` (`\mathrm{day}^{-1}`). -/
  muNO2 : ℝ
  /-- Maximum Contois growth rate `\mu^{\mathrm{NO}_3^-}` (`\mathrm{day}^{-1}`). -/
  muNO3 : ℝ
  /-- Scaled Contois half-saturation constant `K^{\mathrm{BOD}}`. -/
  kBOD : ℝ
  /-- Scaled Contois half-saturation constant `K^{\mathrm{NH}_4^+}`. -/
  kNH4 : ℝ
  /-- Scaled Contois half-saturation constant `K^{\mathrm{NO}_2^-}`. -/
  kNO2 : ℝ
  /-- Scaled Contois half-saturation constant `K^{\mathrm{NO}_3^-}`. -/
  kNO3 : ℝ
  /-- Stoichiometric yield `y^{\mathrm{NH}_4^+, \mathrm{NO}_2^-}`. -/
  yNH4NO2 : ℝ
  /-- Stoichiometric yield `y^{\mathrm{NO}_2^-, \mathrm{NO}_3^-}`. -/
  yNO2NO3 : ℝ
  /-- Stoichiometric biomass yield `y^{X, \mathrm{BOD}}`. -/
  yXBOD : ℝ
  /-- Stoichiometric biomass yield `y^{X, \mathrm{NH}_4^+}`. -/
  yXNH4 : ℝ
  /-- Positivity of `\mu^{\mathrm{BOD}}`. -/
  muBOD_pos : 0 < muBOD
  /-- Positivity of `\mu^{\mathrm{NH}_4^+}`. -/
  muNH4_pos : 0 < muNH4
  /-- Positivity of `\mu^{\mathrm{NO}_2^-}`. -/
  muNO2_pos : 0 < muNO2
  /-- Positivity of `\mu^{\mathrm{NO}_3^-}`. -/
  muNO3_pos : 0 < muNO3
  /-- Positivity of `K^{\mathrm{BOD}}`. -/
  kBOD_pos : 0 < kBOD
  /-- Positivity of `K^{\mathrm{NH}_4^+}`. -/
  kNH4_pos : 0 < kNH4
  /-- Positivity of `K^{\mathrm{NO}_2^-}`. -/
  kNO2_pos : 0 < kNO2
  /-- Positivity of `K^{\mathrm{NO}_3^-}`. -/
  kNO3_pos : 0 < kNO3
  /-- Positivity of `y^{\mathrm{NH}_4^+, \mathrm{NO}_2^-}`. -/
  yNH4NO2_pos : 0 < yNH4NO2
  /-- Positivity of `y^{\mathrm{NO}_2^-, \mathrm{NO}_3^-}`. -/
  yNO2NO3_pos : 0 < yNO2NO3
  /-- Positivity of `y^{X, \mathrm{BOD}}`. -/
  yXBOD_pos : 0 < yXBOD
  /-- Positivity of `y^{X, \mathrm{NH}_4^+}`. -/
  yXNH4_pos : 0 < yXNH4

namespace PlantBiochemParams

/-- Vector of maximum Contois growth rates `(\mu^{\mathrm{BOD}}, \mu^{\mathrm{NH}_4^+},
\mu^{\mathrm{NO}_2^-}, \mu^{\mathrm{NO}_3^-})`. -/
noncomputable def muVec (p : PlantBiochemParams) : Fin 4 → ℝ :=
  ![p.muBOD, p.muNH4, p.muNO2, p.muNO3]

/-- Definitional unfolding of `PlantBiochemParams.muVec`. -/
theorem muVec_def (p : PlantBiochemParams) :
    p.muVec = (![p.muBOD, p.muNH4, p.muNO2, p.muNO3] : Fin 4 → ℝ) := rfl

@[simp, grind =] theorem muVec_apply (p : PlantBiochemParams) (k : Fin 4) :
    p.muVec k = (![p.muBOD, p.muNH4, p.muNO2, p.muNO3] : Fin 4 → ℝ) k := rfl

/-- Vector of scaled Contois half-saturation constants `(K^{\mathrm{BOD}}, K^{\mathrm{NH}_4^+},
K^{\mathrm{NO}_2^-}, K^{\mathrm{NO}_3^-})`. -/
noncomputable def kVec (p : PlantBiochemParams) : Fin 4 → ℝ :=
  ![p.kBOD, p.kNH4, p.kNO2, p.kNO3]

/-- Definitional unfolding of `PlantBiochemParams.kVec`. -/
theorem kVec_def (p : PlantBiochemParams) :
    p.kVec = (![p.kBOD, p.kNH4, p.kNO2, p.kNO3] : Fin 4 → ℝ) := rfl

@[simp, grind =] theorem kVec_apply (p : PlantBiochemParams) (k : Fin 4) :
    p.kVec k = (![p.kBOD, p.kNH4, p.kNO2, p.kNO3] : Fin 4 → ℝ) k := rfl

/-- Every reaction in `PlantBiochemParams` has strictly positive maximum growth rate. -/
theorem muVec_pos (p : PlantBiochemParams) (k : Fin 4) : 0 < p.muVec k := by
  fin_cases k
  · exact p.muBOD_pos
  · exact p.muNH4_pos
  · exact p.muNO2_pos
  · exact p.muNO3_pos

/-- Every reaction in `PlantBiochemParams` has strictly positive half-saturation constant. -/
theorem kVec_pos (p : PlantBiochemParams) (k : Fin 4) : 0 < p.kVec k := by
  fin_cases k
  · exact p.kBOD_pos
  · exact p.kNH4_pos
  · exact p.kNO2_pos
  · exact p.kNO3_pos

end PlantBiochemParams

/-- Table I biochemical parameters for Plant 1 (with `K` scaled by `10⁻³`). -/
noncomputable def parisPlant1Params : PlantBiochemParams where
  muBOD := 399 / 100
  muNH4 := 84 / 100
  muNO2 := 168 / 100
  muNO3 := 121 / 100
  kBOD := 1367 / 100000
  kNH4 := 659 / 100000
  kNO2 := 246 / 100000
  kNO3 := 140 / 100000
  yNH4NO2 := 28 / 100
  yNO2NO3 := 68 / 100
  yXBOD := 67 / 100
  yXNH4 := 24 / 100
  muBOD_pos := by norm_num
  muNH4_pos := by norm_num
  muNO2_pos := by norm_num
  muNO3_pos := by norm_num
  kBOD_pos := by norm_num
  kNH4_pos := by norm_num
  kNO2_pos := by norm_num
  kNO3_pos := by norm_num
  yNH4NO2_pos := by norm_num
  yNO2NO3_pos := by norm_num
  yXBOD_pos := by norm_num
  yXNH4_pos := by norm_num

/-- Table I biochemical parameters for Plant 2 (with `K` scaled by `10⁻³`). -/
noncomputable def parisPlant2Params : PlantBiochemParams where
  muBOD := 256 / 100
  muNH4 := 83 / 100
  muNO2 := 127 / 100
  muNO3 := 138 / 100
  kBOD := 1165 / 100000
  kNH4 := 1498 / 100000
  kNO2 := 115 / 100000
  kNO3 := 269 / 100000
  yNH4NO2 := 25 / 100
  yNO2NO3 := 64 / 100
  yXBOD := 67 / 100
  yXNH4 := 24 / 100
  muBOD_pos := by norm_num
  muNH4_pos := by norm_num
  muNO2_pos := by norm_num
  muNO3_pos := by norm_num
  kBOD_pos := by norm_num
  kNH4_pos := by norm_num
  kNO2_pos := by norm_num
  kNO3_pos := by norm_num
  yNH4NO2_pos := by norm_num
  yNO2NO3_pos := by norm_num
  yXBOD_pos := by norm_num
  yXNH4_pos := by norm_num

/-- Table I biochemical parameters for Plant 3 (with `K` scaled by `10⁻³`). -/
noncomputable def parisPlant3Params : PlantBiochemParams where
  muBOD := 193 / 100
  muNH4 := 89 / 100
  muNO2 := 92 / 100
  muNO3 := 85 / 100
  kBOD := 1426 / 100000
  kNH4 := 853 / 100000
  kNO2 := 255 / 100000
  kNO3 := 420 / 100000
  yNH4NO2 := 27 / 100
  yNO2NO3 := 70 / 100
  yXBOD := 67 / 100
  yXNH4 := 24 / 100
  muBOD_pos := by norm_num
  muNH4_pos := by norm_num
  muNO2_pos := by norm_num
  muNO3_pos := by norm_num
  kBOD_pos := by norm_num
  kNH4_pos := by norm_num
  kNO2_pos := by norm_num
  kNO3_pos := by norm_num
  yNH4NO2_pos := by norm_num
  yNO2NO3_pos := by norm_num
  yXBOD_pos := by norm_num
  yXNH4_pos := by norm_num

/-- Exact `5 × 4` stoichiometric matrix `\kappa_i` (`\label{sec:simulations}`, lines 470–478)
relating the four reaction rates to `(BOD, NH₄⁺, NO₂⁻, NO₃⁻, X)`. -/
noncomputable def parisStoichMatrix (p : PlantBiochemParams) : Matrix (Fin 5) (Fin 4) ℝ :=
  !![-1, 0, 0, 0;
      0, -1, 0, 0;
      0, 1 / p.yNH4NO2, -1, 0;
      0, 0, 1 / p.yNO2NO3, -1;
      p.yXBOD, p.yXNH4, 0, 0]

/-- Definitional unfolding of `parisStoichMatrix`. -/
theorem parisStoichMatrix_def (p : PlantBiochemParams) :
    parisStoichMatrix p =
      !![-1, 0, 0, 0;
          0, -1, 0, 0;
          0, 1 / p.yNH4NO2, -1, 0;
          0, 0, 1 / p.yNO2NO3, -1;
          p.yXBOD, p.yXNH4, 0, 0] := rfl

/-- Each reaction `k : Fin 4` consumes its primary substrate `k.castSucc : Fin 5` with
stoichiometric coefficient `-1`. -/
theorem parisStoichMatrix_diag_eq_neg_one (p : PlantBiochemParams) (k : Fin 4) :
    parisStoichMatrix p k.castSucc k = -1 := by
  fin_cases k <;> simp [parisStoichMatrix]

/-- Internal nitrification steps (`k = 1, 2`) conserve yield-weighted inorganic nitrogen
`\xi_{\mathrm{NH}_4^+} + y^{\mathrm{NH}_4^+,\mathrm{NO}_2^-} \xi_{\mathrm{NO}_2^-} +
y^{\mathrm{NH}_4^+,\mathrm{NO}_2^-} y^{\mathrm{NO}_2^-,\mathrm{NO}_3^-} \xi_{\mathrm{NO}_3^-}`:
for any reaction-rate vector `T : Fin 4 → ℝ`, the weighted nitrogen production rate equals
`-y^{\mathrm{NH}_4^+,\mathrm{NO}_2^-} y^{\mathrm{NO}_2^-,\mathrm{NO}_3^-} T 3` (only denitrification
`k = 3` removes aqueous inorganic nitrogen). -/
theorem parisStoichMatrix_nitrification_nitrogen_conserved
    (p : PlantBiochemParams) (T : Fin 4 → ℝ) :
    (parisStoichMatrix p *ᵥ T) 1 +
        p.yNH4NO2 * (parisStoichMatrix p *ᵥ T) 2 +
        (p.yNH4NO2 * p.yNO2NO3) * (parisStoichMatrix p *ᵥ T) 3 =
      -(p.yNH4NO2 * p.yNO2NO3) * T 3 := by
  have hy1 : p.yNH4NO2 ≠ 0 := p.yNH4NO2_pos.ne'
  have hy2 : p.yNO2NO3 ≠ 0 := p.yNO2NO3_pos.ne'
  simp [parisStoichMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  field_simp [hy1, hy2]
  ring

/-- Four-reaction Contois kinetics vector `\phi_i(\xi)` for the 5-species plant model, where
reaction `k : Fin 4` consumes substrate `k.castSucc` and depends on biomass `4`. -/
noncomputable def parisContoisRates (p : PlantBiochemParams) (ξ : Fin 5 → ℝ) (k : Fin 4) : ℝ :=
  contoisRate (p.muVec k) (p.kVec k) (ξ k.castSucc) (ξ 4)

/-- Definitional unfolding of `parisContoisRates`. -/
theorem parisContoisRates_def (p : PlantBiochemParams) (ξ : Fin 5 → ℝ) (k : Fin 4) :
    parisContoisRates p ξ k = contoisRate (p.muVec k) (p.kVec k) (ξ k.castSucc) (ξ 4) := rfl

@[simp, grind =] theorem parisContoisRates_apply (p : PlantBiochemParams) (ξ : Fin 5 → ℝ)
    (k : Fin 4) :
    parisContoisRates p ξ k = contoisRate (p.muVec k) (p.kVec k) (ξ k.castSucc) (ξ 4) := rfl

/-- Nonnegativity of `parisContoisRates p ξ` on `nonnegOrthantSet 5`. -/
theorem parisContoisRates_nonneg (p : PlantBiochemParams) {ξ : Fin 5 → ℝ}
    (hξ : ξ ∈ nonnegOrthantSet 5) (k : Fin 4) :
    0 ≤ parisContoisRates p ξ k :=
  contoisRate_nonneg (p.muVec_pos k).le (p.kVec_pos k).le (hξ k.castSucc) (hξ 4)

/-- Exact 3D Lorentz second-order cone equivalence for every reaction `k : Fin 4` in
`parisContoisRates p`. -/
theorem parisContoisRates_le_iff_mem_secondOrderCone (p : PlantBiochemParams) {ξ : Fin 5 → ℝ}
    (hξ : ξ ∈ nonnegOrthantSet 5) (k : Fin 4) (T : ℝ) :
    T ≤ parisContoisRates p ξ k ↔
      contoisSocVec (p.muVec k) (p.kVec k) (ξ k.castSucc) (ξ 4) T ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) :=
  contois_le_iff_mem_secondOrderCone (p.muVec_pos k) (p.kVec_pos k) (hξ k.castSucc) (hξ 4) T

/-- Joint concavity of each Contois reaction rate `ξ ↦ parisContoisRates p ξ k` on
`nonnegOrthantSet 5`. -/
theorem concaveOn_parisContoisRates (p : PlantBiochemParams) (k : Fin 4) :
    ConcaveOn ℝ (nonnegOrthantSet 5) (fun ξ ↦ parisContoisRates p ξ k) := by
  have h2d := concaveOn_contoisRate (p.muVec_pos k).le (p.kVec_pos k)
  refine ⟨convex_nonnegOrthantSet 5, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  have h1 : (ξ₁ k.castSucc, ξ₁ 4) ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := ⟨hξ₁ _, hξ₁ _⟩
  have h2 : (ξ₂ k.castSucc, ξ₂ 4) ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := ⟨hξ₂ _, hξ₂ _⟩
  exact h2d.2 h1 h2 ha hb hab

/-- Exact Lorentz cone equivalence specialized to all three Paris plants (`parisPlant1Params`,
`parisPlant2Params`, `parisPlant3Params`). -/
theorem parisPlants_contois_soc_valid {ξ : Fin 5 → ℝ} (hξ : ξ ∈ nonnegOrthantSet 5)
    (k : Fin 4) (T : ℝ) :
    (T ≤ parisContoisRates parisPlant1Params ξ k ↔
      contoisSocVec (parisPlant1Params.muVec k) (parisPlant1Params.kVec k)
        (ξ k.castSucc) (ξ 4) T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) ∧
    (T ≤ parisContoisRates parisPlant2Params ξ k ↔
      contoisSocVec (parisPlant2Params.muVec k) (parisPlant2Params.kVec k)
        (ξ k.castSucc) (ξ 4) T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) ∧
    (T ≤ parisContoisRates parisPlant3Params ξ k ↔
      contoisSocVec (parisPlant3Params.muVec k) (parisPlant3Params.kVec k)
        (ξ k.castSucc) (ξ 4) T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) :=
  ⟨parisContoisRates_le_iff_mem_secondOrderCone parisPlant1Params hξ k T,
   parisContoisRates_le_iff_mem_secondOrderCone parisPlant2Params hξ k T,
   parisContoisRates_le_iff_mem_secondOrderCone parisPlant3Params hξ k T⟩

/-- Consistency of the Section 4 simulation and trajectory-optimization horizon parameters:
control period `15` min `= 5 × 3` min, `200` control periods `= 3000` min (`50` hours),
trajectory horizon `H = 160` steps `= 480` min (`8` hours), third-order Adams–Moulton
(`adamsMoulton2`, `K = 2`), and lookback sufficiency `2 + dMax ≤ τIC`. -/
theorem parisHorizon_parameters_consistent {dMax τIC : ℕ} (hIC : 2 + dMax ≤ τIC) :
    15 = 5 * 3 ∧
    200 * 15 = 50 * 60 ∧
    160 * 3 = 8 * 60 ∧
    adamsMoulton2.IsConsistentOfOrder 3 ∧
    ∀ {S : Type*} {pipeDelay : S × S → ℕ},
      (∀ e, pipeDelay e ≤ dMax) →
      ∀ {n : ℤ}, n ∈ windowHorizon 160 → ∀ (k : Fin 3) (e : S × S),
        n - (k : ℤ) - (pipeDelay e : ℤ) ∈ Finset.Icc (-(τIC : ℤ)) (160 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, isConsistentOfOrder_adamsMoulton2, ?_⟩
  intro S pipeDelay hDelay n hn k e
  exact sub_sub_pipeDelay_mem_timeWindow hIC hDelay hn k e

end PlantBiochemModel

end Papers.arxiv_2510_03918
