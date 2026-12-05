module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Oswald Knoth, Peter
   Spichtinger, Hendrik Ranocha, "Structure-Preserving High-Order Methods for the Compressible
   Euler Equations in Potential Temperature Formulation for Atmospheric Flows",
   arXiv:2509.10311, https://arxiv.org/abs/2509.10311, DOI:
   https://doi.org/10.1016/j.jcp.2026.115221. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10311.Section5WellBalanced3D
import Papers.arxiv_2509_10311.Section5Conservation3D
import Papers.arxiv_2509_10311.Section5EnergyKPEP3D

/-!
# Section 5: 3D Curvilinear GLL `P = 2` Metric and Non-Vacuity Witnesses

Concrete 3D curvilinear GLL `P = 2` warped metric (`curvilinearMetric3D`) and non-vacuity
witnesses on top of `Papers.arxiv_2509_10311.Section5WellBalanced3D`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `curvilinearMetric3D`, `curvilinearMetric3D_nonconst`,
  `satisfiesMetricIdentities_curvilinearMetric3D`,
  `satisfiesFreeStreamPreservation_curvilinearMetric3D`.
- `kepBlockFluxEnergy3D`, `isConsistentFlux_kepBlockFluxEnergy3D`,
  `isSymmetricFlux_kepBlockFluxEnergy3D`, `isKEPBlockFlux3D_kepBlockFluxEnergy3D`:
  kinetic-energy-preserving two-point flux block for total-energy variables `(ρ, ρu, ρv, ρw, ρE)`.
- `gll_two_section5_curvilinear3d_witness`: joint dry-air witness instantiating Theorems 5.1, 5.2,
  5.3, 5.4, and 5.5 in potential-temperature and total-energy formulations.
- `gll_two_section5_energy_wb_witness`: non-vacuity witness instantiating Theorems 5.4 and 5.5
  (`dgsem3d_well_balanced_isothermal`, `dgsem3d_well_balanced_isothermal_twoPoint`,
  `dgsem3d_well_balanced_isentropic`, `dgsem3d_well_balanced_isentropic_twoPoint`) on the
  total-energy closure `(ρ, ρu, ρv, ρw, ρE)` using `pressureEnergy3D (7 / 5)` and
  `eulerFluxEnergy3D (7 / 5)`.
-/

@[expose] public section

open scoped Matrix
open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-! ### 1. At-Rest Flux Helpers and Total-Energy KEP Two-Point Block Flux -/

section Helpers

private lemma geopotentialBlockFlux3D_mom
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l d : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB ⟨d.1 + 1, by omega⟩ =
      if d = l then rhoMean a b * jump phiA phiB else 0 := by
  fin_cases l <;> fin_cases d <;>
    simp [geopotentialBlockFlux3D_one, geopotentialBlockFlux3D_two, geopotentialBlockFlux3D_three]

private lemma tecBlockFluxTheta3D_at_rest (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) {a b : Fin 5 → ℝ}
    (ha : ∀ d : Fin 3, velocityComp3D a d = 0) (hb : ∀ d : Fin 3, velocityComp3D b d = 0) :
    tecBlockFluxTheta3D K γ rhoMean l a b 0 = 0 ∧
      (∀ d : Fin 3, tecBlockFluxTheta3D K γ rhoMean l a b ⟨d.1 + 1, by omega⟩ =
        if d = l then arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b) else 0) ∧
      tecBlockFluxTheta3D K γ rhoMean l a b 4 = 0 := by
  have h0 : tecBlockFluxTheta3D K γ rhoMean l a b 0 = 0 := by
    rw [tecBlockFluxTheta3D_zero, ha l, hb l, arithMean_self, mul_zero]
  refine ⟨h0, fun d ↦ ?_, by rw [tecBlockFluxTheta3D_four, ha l, hb l, arithMean_self, mul_zero]⟩
  fin_cases d
  · rw [show (⟨0 + 1, _⟩ : Fin 5) = 1 from rfl, tecBlockFluxTheta3D_one, h0, zero_mul, zero_add]
    by_cases hl : l = 0 <;> simp [hl, eq_comm]
  · rw [show (⟨1 + 1, _⟩ : Fin 5) = 2 from rfl, tecBlockFluxTheta3D_two, h0, zero_mul, zero_add]
    by_cases hl : l = 1 <;> simp [hl, eq_comm]
  · rw [show (⟨2 + 1, _⟩ : Fin 5) = 3 from rfl, tecBlockFluxTheta3D_three, h0, zero_mul, zero_add]
    by_cases hl : l = 2 <;> simp [hl, eq_comm]

private lemma eulerFluxTheta3D_at_rest (K γ : ℝ) (l : Fin 3) {a : Fin 5 → ℝ}
    (ha0 : 0 < a 0) (ha : ∀ d : Fin 3, velocityComp3D a d = 0) :
    eulerFluxTheta3D K γ l a 0 = 0 ∧
      (∀ d : Fin 3, eulerFluxTheta3D K γ l a ⟨d.1 + 1, by omega⟩ =
        if d = l then pressureTheta3D K γ a else 0) ∧
      eulerFluxTheta3D K γ l a 4 = 0 := by
  have hmom : ∀ d : Fin 3, a ⟨d.1 + 1, by omega⟩ = 0 := fun d ↦
    (div_eq_zero_iff.mp (by simpa [velocityComp3D_apply] using ha d)).resolve_right ha0.ne'
  refine ⟨by rw [eulerFluxTheta3D_zero, hmom l], fun d ↦ ?_, by rw [eulerFluxTheta3D_four, ha l,
    mul_zero]⟩
  fin_cases d
  · rw [show (⟨0 + 1, _⟩ : Fin 5) = 1 from rfl, eulerFluxTheta3D_one, hmom l, zero_mul, zero_add]
    by_cases hl : l = 0 <;> simp [hl, Ne.symm]
  · rw [show (⟨1 + 1, _⟩ : Fin 5) = 2 from rfl, eulerFluxTheta3D_two, hmom l, zero_mul, zero_add]
    by_cases hl : l = 1 <;> simp [hl, Ne.symm]
  · rw [show (⟨2 + 1, _⟩ : Fin 5) = 3 from rfl, eulerFluxTheta3D_three, hmom l, zero_mul, zero_add]
    by_cases hl : l = 2 <;> simp [hl, Ne.symm]

private lemma euler0 (K γ : ℝ) (l : Fin 3) (a : Fin 5 → ℝ)
    (h0 : 0 < a 0) (ha : ∀ d, velocityComp3D a d = 0) : eulerFluxTheta3D K γ l a 0 = 0 :=
  (eulerFluxTheta3D_at_rest K γ l h0 ha).1
private lemma eulerMom (K γ : ℝ) (l d : Fin 3) (a : Fin 5 → ℝ)
    (h0 : 0 < a 0) (ha : ∀ k, velocityComp3D a k = 0) :
    eulerFluxTheta3D K γ l a ⟨d.1 + 1, by omega⟩ = if d = l then pressureTheta3D K γ a else 0 :=
  (eulerFluxTheta3D_at_rest K γ l h0 ha).2.1 d
private lemma euler4 (K γ : ℝ) (l : Fin 3) (a : Fin 5 → ℝ)
    (h0 : 0 < a 0) (ha : ∀ d, velocityComp3D a d = 0) : eulerFluxTheta3D K γ l a 4 = 0 :=
  (eulerFluxTheta3D_at_rest K γ l h0 ha).2.2
private lemma tec0 (K γ : ℝ) (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3)
    (a b : Fin 5 → ℝ) (ha : ∀ d, velocityComp3D a d = 0) (hb : ∀ d, velocityComp3D b d = 0) :
    tecBlockFluxTheta3D K γ rm l a b 0 = 0 := (tecBlockFluxTheta3D_at_rest K γ rm l ha hb).1
private lemma tecMom (K γ : ℝ) (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l d : Fin 3)
    (a b : Fin 5 → ℝ) (ha : ∀ k, velocityComp3D a k = 0) (hb : ∀ k, velocityComp3D b k = 0) :
    tecBlockFluxTheta3D K γ rm l a b ⟨d.1 + 1, by omega⟩ =
      if d = l then arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b) else 0 :=
  (tecBlockFluxTheta3D_at_rest K γ rm l ha hb).2.1 d
private lemma tec4 (K γ : ℝ) (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3)
    (a b : Fin 5 → ℝ) (ha : ∀ d, velocityComp3D a d = 0) (hb : ∀ d, velocityComp3D b d = 0) :
    tecBlockFluxTheta3D K γ rm l a b 4 = 0 := (tecBlockFluxTheta3D_at_rest K γ rm l ha hb).2.2

end Helpers

/-- Kinetic-energy-preserving (KEP) two-point flux block in direction `l : Fin 3` for the 3D
total-energy Euler variables `(ρ, ρu, ρv, ρw, ρE)`, using `arithMean` for pressure. -/
noncomputable def kepBlockFluxEnergy3D (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let fRho := rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l)
  let pMean := arithMean (pressureEnergy3D γ a) (pressureEnergy3D γ b)
  ![fRho,
    fRho * arithMean (velocityComp3D a 0) (velocityComp3D b 0) + (if l = 0 then pMean else 0),
    fRho * arithMean (velocityComp3D a 1) (velocityComp3D b 1) + (if l = 1 then pMean else 0),
    fRho * arithMean (velocityComp3D a 2) (velocityComp3D b 2) + (if l = 2 then pMean else 0),
    arithMean (a 4 + pressureEnergy3D γ a) (b 4 + pressureEnergy3D γ b) *
      arithMean (velocityComp3D a l) (velocityComp3D b l)]

theorem kepBlockFluxEnergy3D_def (γ : ℝ) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) :
    kepBlockFluxEnergy3D γ rhoMean l a b =
      let fRho := rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l)
      let pMean := arithMean (pressureEnergy3D γ a) (pressureEnergy3D γ b)
      ![fRho,
        fRho * arithMean (velocityComp3D a 0) (velocityComp3D b 0) +
          (if l = 0 then pMean else 0),
        fRho * arithMean (velocityComp3D a 1) (velocityComp3D b 1) +
          (if l = 1 then pMean else 0),
        fRho * arithMean (velocityComp3D a 2) (velocityComp3D b 2) +
          (if l = 2 then pMean else 0),
        arithMean (a 4 + pressureEnergy3D γ a) (b 4 + pressureEnergy3D γ b) *
          arithMean (velocityComp3D a l) (velocityComp3D b l)] := rfl

@[simp, grind =] theorem kepBlockFluxEnergy3D_zero (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    kepBlockFluxEnergy3D γ rhoMean l a b 0 =
      rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l) := rfl

@[simp, grind =] theorem kepBlockFluxEnergy3D_one (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    kepBlockFluxEnergy3D γ rhoMean l a b 1 =
      kepBlockFluxEnergy3D γ rhoMean l a b 0 *
          arithMean (velocityComp3D a 0) (velocityComp3D b 0) +
        (if l = 0 then arithMean (pressureEnergy3D γ a) (pressureEnergy3D γ b) else 0) := rfl

@[simp, grind =] theorem kepBlockFluxEnergy3D_two (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    kepBlockFluxEnergy3D γ rhoMean l a b 2 =
      kepBlockFluxEnergy3D γ rhoMean l a b 0 *
          arithMean (velocityComp3D a 1) (velocityComp3D b 1) +
        (if l = 1 then arithMean (pressureEnergy3D γ a) (pressureEnergy3D γ b) else 0) := rfl

@[simp, grind =] theorem kepBlockFluxEnergy3D_three (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    kepBlockFluxEnergy3D γ rhoMean l a b 3 =
      kepBlockFluxEnergy3D γ rhoMean l a b 0 *
          arithMean (velocityComp3D a 2) (velocityComp3D b 2) +
        (if l = 2 then arithMean (pressureEnergy3D γ a) (pressureEnergy3D γ b) else 0) := rfl

@[simp, grind =] theorem kepBlockFluxEnergy3D_four (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    kepBlockFluxEnergy3D γ rhoMean l a b 4 =
      arithMean (a 4 + pressureEnergy3D γ a) (b 4 + pressureEnergy3D γ b) *
        arithMean (velocityComp3D a l) (velocityComp3D b l) := rfl

/-- `kepBlockFluxEnergy3D` is consistent with `eulerFluxEnergy3D` on `{U | 0 < U 0}` whenever
`rhoMean U U = U 0`. -/
theorem isConsistentFlux_kepBlockFluxEnergy3D (γ : ℝ) {Ω : Set (Fin 5 → ℝ)}
    (hΩ : ∀ U ∈ Ω, 0 < U 0) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ Ω, rhoMean U U = U 0) (l : Fin 3) :
    IsConsistentFlux Ω (eulerFluxEnergy3D γ l) (kepBlockFluxEnergy3D γ rhoMean l) := by
  intro U hU
  have hU0 : U 0 ≠ 0 := (hΩ U hU).ne'
  ext c; fin_cases c <;> fin_cases l <;>
    simp [hrhoCons U hU, velocityComp3D_apply, mul_div_cancel₀ _ hU0]

/-- `kepBlockFluxEnergy3D` is symmetric on `Ω` whenever `rhoMean` is symmetric. -/
theorem isSymmetricFlux_kepBlockFluxEnergy3D (γ : ℝ) (Ω : Set (Fin 5 → ℝ))
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a)
    (l : Fin 3) :
    IsSymmetricFlux Ω (kepBlockFluxEnergy3D γ rhoMean l) := by
  intro a _ b _
  ext c; fin_cases c <;>
    simp [hrhoSym a b, mul_comm, add_comm]

/-- `kepBlockFluxEnergy3D` satisfies `IsKEPBlockFlux3D (pressureEnergy3D γ)`. -/
theorem isKEPBlockFlux3D_kepBlockFluxEnergy3D (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) :
    IsKEPBlockFlux3D (pressureEnergy3D γ) (kepBlockFluxEnergy3D γ rhoMean) := by
  intro l d a b
  fin_cases d <;> fin_cases l <;> simp <;> ring

private lemma eulerFluxEnergy3D_at_rest (γ : ℝ) (l : Fin 3) {a : Fin 5 → ℝ}
    (ha0 : 0 < a 0) (ha : ∀ d : Fin 3, velocityComp3D a d = 0) :
    eulerFluxEnergy3D γ l a 0 = 0 ∧
      (∀ d : Fin 3, eulerFluxEnergy3D γ l a ⟨d.1 + 1, by omega⟩ =
        if d = l then pressureEnergy3D γ a else 0) ∧
      eulerFluxEnergy3D γ l a 4 = 0 := by
  have hmom : ∀ d : Fin 3, a ⟨d.1 + 1, by omega⟩ = 0 := fun d ↦
    (div_eq_zero_iff.mp (by simpa [velocityComp3D_apply] using ha d)).resolve_right ha0.ne'
  refine ⟨by rw [eulerFluxEnergy3D_zero, hmom l], fun d ↦ ?_,
    by rw [eulerFluxEnergy3D_four, ha l, mul_zero]⟩
  fin_cases d
  · rw [show (⟨0 + 1, _⟩ : Fin 5) = 1 from rfl, eulerFluxEnergy3D_one, hmom l, zero_mul, zero_add]
    by_cases hl : l = 0 <;> simp [hl, Ne.symm]
  · rw [show (⟨1 + 1, _⟩ : Fin 5) = 2 from rfl, eulerFluxEnergy3D_two, hmom l, zero_mul, zero_add]
    by_cases hl : l = 1 <;> simp [hl, Ne.symm]
  · rw [show (⟨2 + 1, _⟩ : Fin 5) = 3 from rfl, eulerFluxEnergy3D_three, hmom l, zero_mul, zero_add]
    by_cases hl : l = 2 <;> simp [hl, Ne.symm]

private lemma kepBlockFluxEnergy3D_at_rest (γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) {a b : Fin 5 → ℝ}
    (ha : ∀ d : Fin 3, velocityComp3D a d = 0) (hb : ∀ d : Fin 3, velocityComp3D b d = 0) :
    kepBlockFluxEnergy3D γ rhoMean l a b 0 = 0 ∧
      (∀ d : Fin 3, kepBlockFluxEnergy3D γ rhoMean l a b ⟨d.1 + 1, by omega⟩ =
        if d = l then arithMean (pressureEnergy3D γ a) (pressureEnergy3D γ b) else 0) ∧
      kepBlockFluxEnergy3D γ rhoMean l a b 4 = 0 := by
  have h0 : kepBlockFluxEnergy3D γ rhoMean l a b 0 = 0 := by
    rw [kepBlockFluxEnergy3D_zero, ha l, hb l, arithMean_self, mul_zero]
  refine ⟨h0, fun d ↦ ?_,
    by rw [kepBlockFluxEnergy3D_four, ha l, hb l, arithMean_self, mul_zero]⟩
  fin_cases d
  · rw [show (⟨0 + 1, _⟩ : Fin 5) = 1 from rfl, kepBlockFluxEnergy3D_one, h0, zero_mul, zero_add]
    by_cases hl : l = 0 <;> simp [hl, eq_comm]
  · rw [show (⟨1 + 1, _⟩ : Fin 5) = 2 from rfl, kepBlockFluxEnergy3D_two, h0, zero_mul, zero_add]
    by_cases hl : l = 1 <;> simp [hl, eq_comm]
  · rw [show (⟨2 + 1, _⟩ : Fin 5) = 3 from rfl, kepBlockFluxEnergy3D_three, h0, zero_mul, zero_add]
    by_cases hl : l = 2 <;> simp [hl, eq_comm]

/-! ### 2. Concrete 3D Curvilinear GLL `P = 2` Metric and Non-Vacuity Witnesses -/

section Witnesses

/-- Exact analytical contravariant metric `J a^α = ∂_{ξ^β} x × ∂_{ξ^γ} x` of the warped 3D
mapping `(x, y, z) = (ξ₁ + (1/10) ξ₂², ξ₂ + (1/10) ξ₃², ξ₃)` evaluated on `gllRefNodes 2`. -/
noncomputable def curvilinearMetric3D (α l : Fin 3) (idx : Fin 3 → Fin 3) : ℝ :=
  ![![1, -(1 / 5 : ℝ) * gllRefNodes 2 (idx 1),
      (1 / 25 : ℝ) * gllRefNodes 2 (idx 1) * gllRefNodes 2 (idx 2)],
    ![0, 1, -(1 / 5 : ℝ) * gllRefNodes 2 (idx 2)], ![0, 0, 1]] α l

theorem curvilinearMetric3D_def (α l : Fin 3) (idx : Fin 3 → Fin 3) :
    curvilinearMetric3D α l idx = ![![1, -(1 / 5 : ℝ) * gllRefNodes 2 (idx 1),
        (1 / 25 : ℝ) * gllRefNodes 2 (idx 1) * gllRefNodes 2 (idx 2)],
      ![0, 1, -(1 / 5 : ℝ) * gllRefNodes 2 (idx 2)], ![0, 0, 1]] α l := rfl

@[simp, grind =]
theorem curvilinearMetric3D_apply (α l : Fin 3) (idx : Fin 3 → Fin 3) :
    curvilinearMetric3D α l idx = ![![1, -(1 / 5 : ℝ) * gllRefNodes 2 (idx 1),
        (1 / 25 : ℝ) * gllRefNodes 2 (idx 1) * gllRefNodes 2 (idx 2)],
      ![0, 1, -(1 / 5 : ℝ) * gllRefNodes 2 (idx 2)], ![0, 0, 1]] α l := rfl

private lemma curvilinearMetric3D_zero_zero (idx : Fin 3 → Fin 3) :
    curvilinearMetric3D 0 0 idx = 1 := rfl

/-- `curvilinearMetric3D` is spatially non-constant across the 3D GLL `P = 2` grid. -/
theorem curvilinearMetric3D_nonconst :
    curvilinearMetric3D 0 1 ![0, 0, 0] ≠ curvilinearMetric3D 0 1 ![0, 2, 0] := by
  simp only [curvilinearMetric3D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    gllRefNodes_zero 2, show (2 : Fin 3) = Fin.last 2 from rfl,
    gllRefNodes_last (P := 2) (by decide)]
  norm_num

/-- `curvilinearMetric3D` satisfies `SatisfiesMetricIdentities (gllDiffMatrix 2)` on `P = 2`. -/
theorem satisfiesMetricIdentities_curvilinearMetric3D :
    SatisfiesMetricIdentities (gllDiffMatrix 2) curvilinearMetric3D := by
  rw [satisfiesMetricIdentities_iff]; intro l idx
  have hconst : ∀ α l : Fin 3, ∀ idx : Fin 3 → Fin 3, ∀ r : Fin 3,
      curvilinearMetric3D α l (Function.update idx α r) = curvilinearMetric3D α l idx :=
    fun α l idx r ↦ by fin_cases α <;> fin_cases l <;> simp [curvilinearMetric3D_apply]
  simp only [tensorDiff_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  simp_rw [hconst α l idx, ← Finset.sum_mul, sum_gllDiffMatrix_row 2 (idx α), zero_mul]

/-- `curvilinearMetric3D` satisfies
`SatisfiesFreeStreamPreservation (gllDiffMatrix 2) curvilinearMetric3D`. -/
theorem satisfiesFreeStreamPreservation_curvilinearMetric3D :
    SatisfiesFreeStreamPreservation (gllDiffMatrix 2) curvilinearMetric3D :=
  satisfiesFreeStreamPreservation_of_metricIdentities isFSBPOperator_gll_two
    (const_mem_polySubmodule 2 1) satisfiesMetricIdentities_curvilinearMetric3D

private lemma dryAirIsoState3D_pressure (phi : ℝ) :
    pressureTheta3D (eosConst 100000 287 (7 / 5)) (7 / 5)
      ![(100000 / (287 * 300)) * Real.exp (-phi / (287 * 300)), 0, 0, 0,
        ((100000 * Real.exp (-phi / (287 * 300))) / eosConst 100000 287 (7 / 5)) ^
          ((1 : ℝ) / (7 / 5))] = 100000 * Real.exp (-phi / (287 * 300)) := by
  have hK : 0 < eosConst 100000 287 (7 / 5) := eosConst_pos (by norm_num) (by norm_num)
  have hpos : 0 < 100000 * Real.exp (-phi / (287 * 300)) / eosConst 100000 287 (7 / 5) :=
    div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hK
  rw [pressureTheta3D_apply]
  change eosConst 100000 287 (7 / 5) * (((100000 * Real.exp (-phi / (287 * 300))) /
    eosConst 100000 287 (7 / 5)) ^ ((1 : ℝ) / (7 / 5))) ^ (7 / 5 : ℝ) = _
  rw [← Real.rpow_mul hpos.le, one_div_mul_cancel (by norm_num), Real.rpow_one,
    mul_div_cancel₀ _ hK.ne']

private lemma dryAirIsenDensity3D_hydro {phi : ℝ} (hphi : phi ≤ 3000) :
    (((100000 / (287 * 300 : ℝ)) *
        (1 - ((7 / 5 - 1) / (7 / 5 * 287 * 300)) * phi) ^ ((1 : ℝ) / (7 / 5 - 1))) ^
        (7 / 5 - 1 : ℝ) -
      (100000 / (287 * 300 : ℝ)) ^ (7 / 5 - 1 : ℝ)) / (7 / 5 - 1 : ℝ) =
    -(phi - 0) / (eosConst 100000 287 (7 / 5) * (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ)) := by
  set ρ₀ : ℝ := 100000 / (287 * 300)
  have hρ₀ : 0 < ρ₀ := by norm_num [ρ₀]
  have hb : 0 < 1 - ((7 / 5 - 1) / (7 / 5 * 287 * 300)) * phi := by linarith
  have hKId : eosConst 100000 287 (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) *
      ρ₀ ^ ((7 / 5 : ℝ) - 1) = 287 * 300 := by
    rw [eosConst_apply, Real.rpow_sub_one hρ₀.ne']
    have hpow : (300 : ℝ) ^ (7 / 5 : ℝ) * ρ₀ ^ (7 / 5 : ℝ) = (100000 / 287 : ℝ) ^ (7 / 5 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hρ₀.le, show (300 : ℝ) * ρ₀ = 100000 / 287 by norm_num [ρ₀]]
    have hne : ((100000 / 287 : ℝ) ^ (7 / 5 : ℝ)) ≠ 0 := by positivity
    have hinv : (287 / 100000 : ℝ) ^ (7 / 5 : ℝ) = ((100000 / 287 : ℝ) ^ (7 / 5 : ℝ))⁻¹ := by
      rw [show (287 / 100000 : ℝ) = (100000 / 287 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    calc _ = (100000 / (100000 / 287 : ℝ) ^ (7 / 5 : ℝ)) *
          (((300 : ℝ) ^ (7 / 5 : ℝ) * ρ₀ ^ (7 / 5 : ℝ)) / ρ₀) := by rw [hinv]; ring
      _ = 287 * 300 := by rw [hpow]; field_simp [hne, hρ₀.ne']; norm_num [ρ₀]
  rw [Real.mul_rpow hρ₀.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
    show ((1 : ℝ) / (7 / 5 - 1)) * (7 / 5 - 1) = 1 by norm_num, Real.rpow_one]
  have hKpos : 0 < eosConst 100000 287 (7 / 5) := eosConst_pos (by norm_num) (by norm_num)
  have hden : eosConst 100000 287 (7 / 5) * (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) ≠ 0 := by positivity
  rw [show (ρ₀ ^ ((7 / 5 : ℝ) - 1) * (1 - ((7 / 5 : ℝ) - 1) / (7 / 5 * 287 * 300) * phi) -
        ρ₀ ^ ((7 / 5 : ℝ) - 1)) / ((7 / 5 : ℝ) - 1) =
      -(ρ₀ ^ ((7 / 5 : ℝ) - 1) * phi) / (7 / 5 * 287 * 300) by ring,
    div_eq_div_iff (by norm_num) hden]
  linear_combination -(phi * (7 / 5)) * hKId

/-- Concrete 3D curvilinear GLL `P = 2` (`N = 3` LGL nodes, `isFSBPOperator_gll_two`,
`const_mem_polySubmodule 2 1`, `curvilinearMetric3D`) non-vacuity witness on dry-air parameters
(`γ = 7 / 5`, `R = 287`, `p₀ = 100000`, `T = 300`, `θ₀ = 300`) instantiating Theorems 5.1
(TEC & ETEC), 5.2, 5.3, 5.4, and 5.5 (both interior and genuine two-point exterior-state boundary
fluxes with discontinuous and continuous interface geopotentials) jointly with non-constant 3D
states and non-constant 3D geopotentials. -/
theorem gll_two_section5_curvilinear3d_witness :
    let γ : ℝ := 7 / 5; let R : ℝ := 287; let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ; let T : ℝ := 300; let θ₀ : ℝ := 300
    let ω := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let D := gllDiffMatrix 2; let Ja := curvilinearMetric3D
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let u3D : (Fin 3 → Fin 3) → (Fin 5 → ℝ) := fun idx ↦
      ![1 + ((idx 0).1 : ℝ) / 10 + ((idx 1).1 : ℝ) / 20 + ((idx 2).1 : ℝ) / 30,
        2 + ((idx 0).1 : ℝ) / 5, 3 + ((idx 1).1 : ℝ) / 5, 4 + ((idx 2).1 : ℝ) / 5,
        300 + 10 * ((idx 0).1 : ℝ) + 5 * ((idx 1).1 : ℝ) + 2 * ((idx 2).1 : ℝ)]
    let u3DE : (Fin 3 → Fin 3) → (Fin 5 → ℝ) := fun idx ↦
      ![u3D idx 0, u3D idx 1, u3D idx 2, u3D idx 3, totalEnergyTheta3D K γ (u3D idx)]
    let phi3D : (Fin 3 → Fin 3) → ℝ := fun idx ↦
      200 * ((idx 0).1 : ℝ) + 300 * ((idx 1).1 : ℝ) + 500 * ((idx 2).1 : ℝ)
    let fTEC := tecBlockFluxTheta3D K γ rhoLog
    let fETEC := tecBlockFluxTheta3D K γ (etecRhoMean3D γ)
    let fE l := arithmeticMeanFlux (eulerFluxEnergy3D γ l)
    let bndFlux : ℝ := ∑ α : Fin 3, ∑ idx : Fin 3 → Fin 3,
      (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
        ((if (idx α).1 = 0 then
            -∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u3D idx) l else 0) -
         (if (idx α).1 = 2 then
            -∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u3D idx) l else 0))
    let uIsoFn : ℝ → Fin 5 → ℝ := fun φ ↦
      ![(p₀ / (R * T)) * Real.exp (-φ / (R * T)), 0, 0, 0,
        ((p₀ * Real.exp (-φ / (R * T))) / K) ^ ((1 : ℝ) / γ)]
    let uIso (i : Fin 3 → Fin 3) := uIsoFn (phi3D i)
    let fSurfIso α i c := ∑ l : Fin 3, Ja α l i * eulerFluxTheta3D K γ l (uIso i) c
    let gBIso l i j := geopotentialBlockFlux3D rhoLog l (uIso i) (uIso j) (phi3D i) (phi3D j)
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let ρIsen : ℝ → ℝ :=
      fun phi ↦ (p₀ / (R * θ₀)) * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ ((1 : ℝ) / (γ - 1))
    let uIsenFn : ℝ → Fin 5 → ℝ := fun φ ↦ ![ρIsen φ, 0, 0, 0, ρIsen φ * θ₀]
    let uIsen (i : Fin 3 → Fin 3) := uIsenFn (phi3D i)
    let fSurfIsen α i c := ∑ l : Fin 3, Ja α l i * eulerFluxTheta3D K γ l (uIsen i) c
    let gBIsen l i j := geopotentialBlockFlux3D rhoStol l (uIsen i) (uIsen j) (phi3D i) (phi3D j)
    let phiExtL : Fin 3 → (Fin 3 → Fin 3) → ℝ := fun _ i ↦ phi3D i - 250
    let phiExtR : Fin 3 → (Fin 3 → Fin 3) → ℝ := fun _ i ↦ phi3D i + 350
    let JaSurf α l (i : Fin 3 → Fin 3) := arithMean (Ja α l i) (Ja α l i)
    let uIsoExtL α i := uIsoFn (phiExtL α i)
    let uIsoExtR α i := uIsoFn (phiExtR α i)
    let fSurfIsoTECL α i c := ∑ l, JaSurf α l i * fTEC l (uIsoExtL α i) (uIso i) c
    let fSurfIsoTECR α i c := ∑ l, JaSurf α l i * fTEC l (uIso i) (uIsoExtR α i) c
    let fSurfIsoETECL α i c := ∑ l, JaSurf α l i * fETEC l (uIsoExtL α i) (uIso i) c
    let fSurfIsoETECR α i c := ∑ l, JaSurf α l i * fETEC l (uIso i) (uIsoExtR α i) c
    let gIso := geopotentialBlockFlux3D rhoLog; let gIsen := geopotentialBlockFlux3D rhoStol
    let gSurf (g : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → Fin 5 → ℝ)
        (uA : (Fin 3 → Fin 3) → Fin 5 → ℝ) (uB : Fin 3 → (Fin 3 → Fin 3) → Fin 5 → ℝ)
        (pA : (Fin 3 → Fin 3) → ℝ) (pB : Fin 3 → (Fin 3 → Fin 3) → ℝ) α i c :=
      ∑ l, JaSurf α l i * g l (uA i) (uB α i) (pA i) (pB α i) c
    let gSurfIsoExtL := gSurf gIso uIso uIsoExtL phi3D phiExtL
    let gSurfIsoExtR := gSurf gIso uIso uIsoExtR phi3D phiExtR
    let uIsenExtL α i := uIsenFn (phiExtL α i)
    let uIsenExtR α i := uIsenFn (phiExtR α i)
    let fStol := tecBlockFluxTheta3D K γ rhoStol
    let fSurfIsenStolL α i c := ∑ l, JaSurf α l i * fStol l (uIsenExtL α i) (uIsen i) c
    let fSurfIsenStolR α i c := ∑ l, JaSurf α l i * fStol l (uIsen i) (uIsenExtR α i) c
    let fSurfIsenETECL α i c := ∑ l, JaSurf α l i * fETEC l (uIsenExtL α i) (uIsen i) c
    let fSurfIsenETECR α i c := ∑ l, JaSurf α l i * fETEC l (uIsen i) (uIsenExtR α i) c
    let gSurfIsenExtL := gSurf gIsen uIsen uIsenExtL phi3D phiExtL
    let gSurfIsenExtR := gSurf gIsen uIsen uIsenExtR phi3D phiExtR
    let phiExtCont : Fin 3 → (Fin 3 → Fin 3) → ℝ := fun _ i ↦ phi3D i
    let uIsoExtCont (_ : Fin 3) i := uIso i
    let fSurfIsoContL α i c := ∑ l, JaSurf α l i * fTEC l (uIsoExtCont α i) (uIso i) c
    let fSurfIsoContR α i c := ∑ l, JaSurf α l i * fTEC l (uIso i) (uIsoExtCont α i) c
    let gSurfIsoContL := gSurf gIso uIso uIsoExtCont phi3D phiExtCont
    let gSurfIsoContR := gSurf gIso uIso uIsoExtCont phi3D phiExtCont
    let uIsenExtCont (_ : Fin 3) i := uIsen i
    let fSurfIsenContL α i c := ∑ l, JaSurf α l i * fStol l (uIsenExtCont α i) (uIsen i) c
    let fSurfIsenContR α i c := ∑ l, JaSurf α l i * fStol l (uIsen i) (uIsenExtCont α i) c
    let gSurfIsenContL := gSurf gIsen uIsen uIsenExtCont phi3D phiExtCont
    let gSurfIsenContR := gSurf gIsen uIsen uIsenExtCont phi3D phiExtCont
    (Ja 0 1 ![0, 0, 0] ≠ Ja 0 1 ![0, 2, 0] ∧ u3D ![0, 0, 0] ≠ u3D ![1, 0, 0] ∧
        phi3D ![0, 0, 0] ≠ phi3D ![0, 0, 1] ∧ uIso ![0, 0, 0] ≠ uIso ![0, 0, 1] ∧
        uIsen ![0, 0, 0] ≠ uIsen ![0, 0, 1]) ∧
      (∑ idx, tensorWeight ω idx * (totalEntropyVarEnergyTheta3D K γ (u3D idx) (phi3D idx) ⬝ᵥ
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fTEC
          (fun l i j ↦ geopotentialBlockFlux3D rhoLog l (u3D i) (u3D j) (phi3D i) (phi3D j))
          0 0 0 0 u3D idx) = bndFlux) ∧
      (∑ idx, tensorWeight ω idx * (totalEntropyVarEnergyTheta3D K γ (u3D idx) (phi3D idx) ⬝ᵥ
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC
          (fun l i j ↦ geopotentialBlockFlux3D (etecRhoMean3D γ) l
            (u3D i) (u3D j) (phi3D i) (phi3D j)) 0 0 0 0 u3D idx) = bndFlux) ∧
      (∑ idx, tensorWeight ω idx * (totalEntropyVarEnergy3D (u3DE idx) (phi3D idx) ⬝ᵥ
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxEnergy3D γ) fE
          (fun l i j ↦ geopotentialEnergyBlockFlux3D rhoLog fE l
            (u3DE i) (u3DE j) (phi3D i) (phi3D j)) 0 0 0 0 u3DE idx) = 0) ∧
      (∑ idx, tensorWeight ω idx * (kpEntropyVar3D (u3D idx) (phi3D idx) ⬝ᵥ
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fTEC
          (fun l i j ↦ geopotentialBlockFlux3D rhoLog l (u3D i) (u3D j) (phi3D i) (phi3D j))
          0 0 0 0 u3D idx) =
        ∑ idx, tensorWeight ω idx * (pressureTheta3D K γ (u3D idx) * ∑ α : Fin 3, ∑ m : Fin 3,
          D (idx α) m * ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
            velocityComp3D (u3D (Function.update idx α m)) l)) ∧
      (∀ idx : Fin 3 → Fin 3, curvilinearNonconsVolRHS3D D Ja fTEC gBIso uIso idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fTEC gBIso
          fSurfIso fSurfIso 0 0 uIso idx = 0 ∧
        curvilinearNonconsVolRHS3D D Ja fETEC gBIso uIso idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC gBIso
          fSurfIso fSurfIso 0 0 uIso idx = 0) ∧
      (∀ idx : Fin 3 → Fin 3,
        curvilinearNonconsVolRHS3D D Ja (tecBlockFluxTheta3D K γ rhoStol) gBIsen uIsen idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
          (tecBlockFluxTheta3D K γ rhoStol) gBIsen fSurfIsen fSurfIsen 0 0 uIsen idx = 0 ∧
        curvilinearNonconsVolRHS3D D Ja fETEC gBIsen uIsen idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC gBIsen
          fSurfIsen fSurfIsen 0 0 uIsen idx = 0) ∧
      (phiExtL 0 ![0, 0, 0] ≠ phi3D ![0, 0, 0] ∧ phiExtR 0 ![2, 0, 0] ≠ phi3D ![2, 0, 0] ∧
        gSurfIsoExtL 0 ![0, 0, 0] ≠ 0 ∧ gSurfIsenExtL 0 ![0, 0, 0] ≠ 0) ∧
      (∀ idx : Fin 3 → Fin 3,
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fTEC gBIso
          fSurfIsoTECL fSurfIsoTECR gSurfIsoExtL gSurfIsoExtR uIso idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC gBIso
          fSurfIsoETECL fSurfIsoETECR gSurfIsoExtL gSurfIsoExtR uIso idx = 0) ∧
      (∀ idx : Fin 3 → Fin 3,
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fStol gBIsen
          fSurfIsenStolL fSurfIsenStolR gSurfIsenExtL gSurfIsenExtR uIsen idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC gBIsen
          fSurfIsenETECL fSurfIsenETECR gSurfIsenExtL gSurfIsenExtR uIsen idx = 0) ∧
      ((∀ α idx, (idx α).1 = 0 → gSurfIsoContL α idx = 0) ∧
        (∀ α idx, (idx α).1 = 2 → gSurfIsoContR α idx = 0) ∧
        (∀ α idx, (idx α).1 = 0 → fSurfIsoContL α idx =
          fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (uIso idx) c) ∧
        (∀ α idx, (idx α).1 = 2 → fSurfIsoContR α idx =
          fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (uIso idx) c) ∧
        ∀ idx : Fin 3 → Fin 3,
          curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fTEC gBIso
            fSurfIsoContL fSurfIsoContR gSurfIsoContL gSurfIsoContR uIso idx = 0) ∧
      ((∀ α idx, (idx α).1 = 0 → gSurfIsenContL α idx = 0) ∧
        (∀ α idx, (idx α).1 = 2 → gSurfIsenContR α idx = 0) ∧
        (∀ α idx, (idx α).1 = 0 → fSurfIsenContL α idx =
          fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (uIsen idx) c) ∧
        (∀ α idx, (idx α).1 = 2 → fSurfIsenContR α idx =
          fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (uIsen idx) c) ∧
        ∀ idx : Fin 3 → Fin 3,
          curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fStol gBIsen
            fSurfIsenContL fSurfIsenContR gSurfIsenContL gSurfIsenContR uIsen idx = 0) := by
  dsimp only
  obtain ⟨hγ, hR, hp₀, hT, hθ₀⟩ :
      (1 : ℝ) < 7 / 5 ∧ (0 : ℝ) < 287 ∧ (0 : ℝ) < 100000 ∧ (0 : ℝ) < 300 ∧ (0 : ℝ) < 300 := by
    norm_num
  have hK : 0 < eosConst 100000 287 (7 / 5) := eosConst_pos hp₀ hR
  have hfs := satisfiesFreeStreamPreservation_curvilinearMetric3D
  let ω₂ := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
  let D₂ := gllDiffMatrix 2; let K₂ := eosConst 100000 287 (7 / 5)
  let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
  let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ :=
    fun a b ↦ Real.stolarskyDiffMean (7 / 5) (a 0) (b 0)
  have hrhoLogCons : ∀ U ∈ admissibleSetTheta3D, rhoLog U U = U 0 :=
    fun _ hU ↦ Real.logarithmicMean_self hU.1.le
  have hrhoLogSym : ∀ a b, rhoLog a b = rhoLog b a :=
    fun a b ↦ Real.logarithmicMean_comm (a 0) (b 0)
  let phi3D : (Fin 3 → Fin 3) → ℝ := fun idx ↦
    200 * ((idx 0).1 : ℝ) + 300 * ((idx 1).1 : ℝ) + 500 * ((idx 2).1 : ℝ)
  let u3D : (Fin 3 → Fin 3) → (Fin 5 → ℝ) := fun idx ↦
    ![1 + ((idx 0).1 : ℝ) / 10 + ((idx 1).1 : ℝ) / 20 + ((idx 2).1 : ℝ) / 30,
      2 + ((idx 0).1 : ℝ) / 5, 3 + ((idx 1).1 : ℝ) / 5, 4 + ((idx 2).1 : ℝ) / 5,
      300 + 10 * ((idx 0).1 : ℝ) + 5 * ((idx 1).1 : ℝ) + 2 * ((idx 2).1 : ℝ)]
  let u3DE : (Fin 3 → Fin 3) → (Fin 5 → ℝ) := fun idx ↦
    ![u3D idx 0, u3D idx 1, u3D idx 2, u3D idx 3, totalEnergyTheta3D K₂ (7 / 5) (u3D idx)]
  have hu3D : ∀ idx, u3D idx ∈ admissibleSetTheta3D := fun idx ↦ by
    rw [mem_admissibleSetTheta3D_iff]
    exact ⟨by change 0 < 1 + _ + _ + _; positivity, by change 0 < 300 + _ + _ + _; positivity⟩
  have hphiLe : ∀ idx' : Fin 3 → Fin 3, phi3D idx' ≤ 2000 := fun idx' ↦ by
    have hle : ∀ i : Fin 3, ((idx' i).1 : ℝ) ≤ 2 :=
      fun i ↦ by exact_mod_cast Nat.lt_succ_iff.mp (idx' i).2
    dsimp only [phi3D]; linarith [hle 0, hle 1, hle 2]
  let uIsoAt : ℝ → Fin 5 → ℝ := fun φ ↦
    ![(100000 / (287 * 300)) * Real.exp (-φ / (287 * 300)), 0, 0, 0,
      ((100000 * Real.exp (-φ / (287 * 300))) / K₂) ^ ((1 : ℝ) / (7 / 5))]
  let ρIsenAt : ℝ → ℝ := fun φ ↦
    (100000 / (287 * 300)) * (1 - ((7 / 5 - 1) / (7 / 5 * 287 * 300)) * φ) ^ ((1 : ℝ) / (7 / 5 - 1))
  let uIsenAt : ℝ → Fin 5 → ℝ := fun φ ↦ ![ρIsenAt φ, 0, 0, 0, ρIsenAt φ * 300]
  have hIsoVel : ∀ φ l, velocityComp3D (uIsoAt φ) l = 0 := fun φ l ↦ by
    fin_cases l <;> simp [uIsoAt, velocityComp3D_apply]
  have hIsenVel : ∀ φ l, velocityComp3D (uIsenAt φ) l = 0 := fun φ l ↦ by
    fin_cases l <;> simp [uIsenAt, velocityComp3D_apply]
  have hIsenPos : ∀ {φ : ℝ}, φ ≤ 3000 → 0 < ρIsenAt φ := fun hφ ↦
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hIsoInt (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isothermal ω₂ D₂ curvilinearMetric3D 100000 287 300 hp₀ hR hT hfs
      (pressureTheta3D K₂ (7 / 5)) (eulerFluxTheta3D K₂ (7 / 5))
      (tecBlockFluxTheta3D K₂ (7 / 5) rm) (fun l i j ↦ geopotentialBlockFlux3D rhoLog l
        (uIsoAt (phi3D i)) (uIsoAt (phi3D j)) (phi3D i) (phi3D j)) _ _ 0 0
      (fun i ↦ uIsoAt (phi3D i)) phi3D (fun i ↦ hIsoVel _) (fun _ ↦ rfl)
      (fun _ ↦ dryAirIsoState3D_pressure _) (tec0 K₂ (7 / 5) rm) (tecMom K₂ (7 / 5) rm)
      (tec4 K₂ (7 / 5) rm) (fun _ _ _ ↦ rfl)
      (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoLog l d _ _ _ _) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx
  have hIsenInt (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isentropic ω₂ D₂ curvilinearMetric3D K₂ (7 / 5) 300
      (100000 / (287 * 300)) 0 hγ hK hθ₀ hfs (pressureTheta3D K₂ (7 / 5))
      (eulerFluxTheta3D K₂ (7 / 5)) (tecBlockFluxTheta3D K₂ (7 / 5) rm)
      (fun l i j ↦ geopotentialBlockFlux3D rhoStol l (uIsenAt (phi3D i)) (uIsenAt (phi3D j))
        (phi3D i) (phi3D j)) _ _ 0 0 (fun i ↦ uIsenAt (phi3D i)) phi3D (fun i ↦ hIsenVel _)
      (fun i ↦ hIsenPos (by linarith [hphiLe i])) (fun _ ↦ rfl)
      (fun i ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (tec0 K₂ (7 / 5) rm) (tecMom K₂ (7 / 5) rm) (tec4 K₂ (7 / 5) rm) (fun _ _ _ ↦ rfl)
      (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoStol l d _ _ _ _) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx
  have hIsoTP (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isothermal_twoPoint ω₂ D₂ curvilinearMetric3D curvilinearMetric3D
      curvilinearMetric3D 100000 287 300 hp₀ hR hT hfs (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (pressureTheta3D K₂ (7 / 5)) (eulerFluxTheta3D K₂ (7 / 5)) (tecBlockFluxTheta3D K₂ (7 / 5) rm)
      (fun i ↦ uIsoAt (phi3D i)) phi3D (fun _ i ↦ uIsoAt (phi3D i - 250))
      (fun _ i ↦ uIsoAt (phi3D i + 350)) (fun _ i ↦ phi3D i - 250) (fun _ i ↦ phi3D i + 350)
      (fun i ↦ hIsoVel _) (fun _ ↦ rfl) (fun _ ↦ dryAirIsoState3D_pressure _)
      (fun _ i _ ↦ hIsoVel _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ dryAirIsoState3D_pressure _)
      (fun _ i _ ↦ hIsoVel _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ dryAirIsoState3D_pressure _)
      (euler0 K₂ (7 / 5)) (eulerMom K₂ (7 / 5)) (euler4 K₂ (7 / 5))
      (tec0 K₂ (7 / 5) rm) (tecMom K₂ (7 / 5) rm) (tec4 K₂ (7 / 5) rm) idx
  have hIsenTP (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isentropic_twoPoint ω₂ D₂ curvilinearMetric3D curvilinearMetric3D
      curvilinearMetric3D K₂ (7 / 5) 300 (100000 / (287 * 300)) 0 hγ hK hθ₀ hfs
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (pressureTheta3D K₂ (7 / 5))
      (eulerFluxTheta3D K₂ (7 / 5)) (tecBlockFluxTheta3D K₂ (7 / 5) rm)
      (fun i ↦ uIsenAt (phi3D i)) phi3D (fun _ i ↦ uIsenAt (phi3D i - 250))
      (fun _ i ↦ uIsenAt (phi3D i + 350)) (fun _ i ↦ phi3D i - 250) (fun _ i ↦ phi3D i + 350)
      (fun i ↦ hIsenVel _) (fun i ↦ hIsenPos (by linarith [hphiLe i])) (fun _ ↦ rfl)
      (fun i ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (fun _ i _ ↦ hIsenVel _) (fun _ i _ ↦ hIsenPos (by linarith [hphiLe i])) (fun _ _ _ ↦ rfl)
      (fun _ i _ ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (fun _ i _ ↦ hIsenVel _) (fun _ i _ ↦ hIsenPos (by linarith [hphiLe i])) (fun _ _ _ ↦ rfl)
      (fun _ i _ ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i])) (euler0 K₂ (7 / 5))
      (eulerMom K₂ (7 / 5)) (euler4 K₂ (7 / 5)) (tec0 K₂ (7 / 5) rm) (tecMom K₂ (7 / 5) rm)
      (tec4 K₂ (7 / 5) rm) idx
  refine ⟨⟨curvilinearMetric3D_nonconst, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · norm_num
  · intro h; have h0 := congr_fun h 0; simp only [Matrix.cons_val_zero] at h0
    have harg := Real.exp_injective (mul_left_cancel₀ (div_pos hp₀ (mul_pos hR hT)).ne' h0)
    norm_num at harg
  · intro h; have h0 := congr_fun h 0; simp only [Matrix.cons_val_zero] at h0
    have harg := congrArg (· ^ ((7 / 5 : ℝ) - 1))
      (mul_left_cancel₀ (div_pos hp₀ (mul_pos hR hθ₀)).ne' h0)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (by norm_num), Real.rpow_one, Real.rpow_one] at harg
    norm_num at harg
  · have ht := dgsem3d_tec_theta (K := K₂) hγ (by decide : 2 ≤ 3) isFSBPOperator_gll_two
      (const_mem_polySubmodule 2 1) curvilinearMetric3D rhoLog hrhoLogCons hrhoLogSym
      satisfiesMetricIdentities_curvilinearMetric3D 0 0 0 0 hu3D phi3D
    simpa only [Pi.zero_apply, dotProduct_zero, zero_sub, mul_zero, add_zero] using ht
  · have ht := dgsem3d_tec_etec (K := K₂) hγ (by decide : 2 ≤ 3) isFSBPOperator_gll_two
      (const_mem_polySubmodule 2 1) curvilinearMetric3D
      satisfiesMetricIdentities_curvilinearMetric3D 0 0 0 0 hu3D phi3D
    simpa only [Pi.zero_apply, dotProduct_zero, zero_sub, mul_zero, add_zero] using ht
  · have ht := dgsem3d_tec_energy (by decide : 2 ≤ 3) isFSBPOperator_gll_two curvilinearMetric3D
      (7 / 5) (Ω := {U : Fin 5 → ℝ | 0 < U 0}) rhoLog
      (fun l ↦ arithmeticMeanFlux (eulerFluxEnergy3D (7 / 5) l))
      (fun l ↦ isConsistentFlux_arithmeticMeanFlux _ _)
      (fun l ↦ isSymmetricFlux_arithmeticMeanFlux _ _) 0 0 0 0
      (u := u3DE) (fun idx ↦ (hu3D idx).1) phi3D
    simpa only [Pi.zero_apply, dotProduct_zero, mul_zero, add_zero, ite_self, sub_self,
      Finset.sum_const_zero] using ht
  · have ht := dgsem3d_kpep (by decide : 2 ≤ 3) isFSBPOperator_gll_two
      (const_mem_polySubmodule 2 1) curvilinearMetric3D
      satisfiesMetricIdentities_curvilinearMetric3D (pressureTheta3D K₂ (7 / 5))
      (Ω := admissibleSetTheta3D) (eulerFluxTheta3D K₂ (7 / 5)) rhoLog
      (tecBlockFluxTheta3D K₂ (7 / 5) rhoLog)
      (isKEPBlockFlux3D_tecBlockFluxTheta3D K₂ (7 / 5) rhoLog) (fun _ _ _ _ _ ↦ rfl) hrhoLogCons
      (fun a _ b _ ↦ hrhoLogSym a b) (fun _ _ _ _ ↦ rfl)
      (fun l d _ _ _ ↦ by fin_cases l <;> fin_cases d <;> rfl)
      0 0 0 0 hu3D (fun idx ↦ (hu3D idx).1.ne') phi3D
    simpa only [Pi.zero_apply, dotProduct_zero, mul_zero, add_zero, ite_self, sub_self,
      Finset.sum_const_zero, zero_add] using ht
  · intro idx
    exact ⟨(hIsoInt rhoLog idx).1, (hIsoInt rhoLog idx).2,
      (hIsoInt (etecRhoMean3D (7 / 5)) idx).1, (hIsoInt (etecRhoMean3D (7 / 5)) idx).2⟩
  · intro idx
    exact ⟨(hIsenInt rhoStol idx).1, (hIsenInt rhoStol idx).2,
      (hIsenInt (etecRhoMean3D (7 / 5)) idx).1, (hIsenInt (etecRhoMean3D (7 / 5)) idx).2⟩
  · norm_num
  · norm_num
  · intro h; have h1 := congr_fun h 1
    simp only [sum_fin3_eq, arithMean_self, curvilinearMetric3D_zero_zero, one_mul,
      geopotentialBlockFlux3D_one, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero, jump_apply, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with hlm | hnz
    · exact (Real.logarithmicMean_pos (mul_pos (by norm_num) (Real.exp_pos _))
        (mul_pos (by norm_num) (Real.exp_pos _))).ne' hlm
    · norm_num at hnz
  · intro h; have h1 := congr_fun h 1
    simp only [sum_fin3_eq, arithMean_self, curvilinearMetric3D_zero_zero, one_mul,
      geopotentialBlockFlux3D_one, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero, jump_apply, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with hsm | hnz
    · refine (Real.stolarskyDiffMean_pos hγ
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos ?_ _))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos ?_ _))).ne' hsm <;>
        · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · norm_num at hnz
  · intro idx; exact ⟨(hIsoTP rhoLog idx).2, (hIsoTP (etecRhoMean3D (7 / 5)) idx).2⟩
  · intro idx; exact ⟨(hIsenTP rhoStol idx).2, (hIsenTP (etecRhoMean3D (7 / 5)) idx).2⟩
  · have hc := fun idx ↦ dgsem3d_well_balanced_isothermal_continuousInterface ω₂ D₂
      curvilinearMetric3D curvilinearMetric3D curvilinearMetric3D 100000 287 300 hp₀ hR hT hfs
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (pressureTheta3D K₂ (7 / 5))
      (eulerFluxTheta3D K₂ (7 / 5)) (tecBlockFluxTheta3D K₂ (7 / 5) rhoLog)
      (fun i ↦ uIsoAt (phi3D i)) phi3D (fun _ i ↦ uIsoAt (phi3D i)) (fun _ i ↦ uIsoAt (phi3D i))
      (fun _ i ↦ phi3D i) (fun _ i ↦ phi3D i) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun i ↦ hIsoVel _) (fun _ ↦ rfl) (fun _ ↦ dryAirIsoState3D_pressure _)
      (fun _ i _ ↦ hIsoVel _) (fun _ _ _ ↦ dryAirIsoState3D_pressure _)
      (fun _ i _ ↦ hIsoVel _) (fun _ _ _ ↦ dryAirIsoState3D_pressure _)
      ⟨euler0 K₂ (7 / 5), eulerMom K₂ (7 / 5), euler4 K₂ (7 / 5),
        tec0 K₂ (7 / 5) rhoLog, tecMom K₂ (7 / 5) rhoLog, tec4 K₂ (7 / 5) rhoLog⟩ idx
    have hc0 := hc ![0, 0, 0]
    exact ⟨hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2.1, fun idx ↦ (hc idx).2.2.2.2.2⟩
  · have hc := fun idx ↦ dgsem3d_well_balanced_isentropic_continuousInterface ω₂ D₂
      curvilinearMetric3D curvilinearMetric3D curvilinearMetric3D K₂ (7 / 5) 300
      (100000 / (287 * 300)) 0 hγ hK hθ₀ hfs (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (pressureTheta3D K₂ (7 / 5)) (eulerFluxTheta3D K₂ (7 / 5))
      (tecBlockFluxTheta3D K₂ (7 / 5) rhoStol) (fun i ↦ uIsenAt (phi3D i)) phi3D
      (fun _ i ↦ uIsenAt (phi3D i)) (fun _ i ↦ uIsenAt (phi3D i))
      (fun _ i ↦ phi3D i) (fun _ i ↦ phi3D i) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun i ↦ hIsenVel _) (fun i ↦ hIsenPos (by linarith [hphiLe i])) (fun _ ↦ rfl)
      (fun i ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (fun _ i _ ↦ hIsenVel _) (fun _ i _ ↦ hIsenPos (by linarith [hphiLe i]))
      (fun _ _ _ ↦ rfl) (fun _ i _ ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (fun _ i _ ↦ hIsenVel _) (fun _ i _ ↦ hIsenPos (by linarith [hphiLe i]))
      (fun _ _ _ ↦ rfl) (fun _ i _ ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      ⟨euler0 K₂ (7 / 5), eulerMom K₂ (7 / 5), euler4 K₂ (7 / 5),
        tec0 K₂ (7 / 5) rhoStol, tecMom K₂ (7 / 5) rhoStol, tec4 K₂ (7 / 5) rhoStol⟩ idx
    have hc0 := hc ![0, 0, 0]
    exact ⟨hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2.1, fun idx ↦ (hc idx).2.2.2.2.2⟩

private lemma dryAirIsoEnergy3D_pressure (phi : ℝ) :
    pressureEnergy3D (7 / 5)
      ![(100000 / (287 * 300)) * Real.exp (-phi / (287 * 300)), 0, 0, 0,
        (100000 * Real.exp (-phi / (287 * 300))) / (7 / 5 - 1)] =
      100000 * Real.exp (-phi / (287 * 300)) := by
  rw [pressureEnergy3D_apply]
  change (7 / 5 - 1 : ℝ) *
    ((100000 * Real.exp (-phi / (287 * 300))) / (7 / 5 - 1) -
      (0 ^ 2 + 0 ^ 2 + 0 ^ 2) / (2 * ((100000 / (287 * 300)) * Real.exp (-phi / (287 * 300))))) = _
  ring

private lemma dryAirIsenEnergy3D_pressure (rho : ℝ) :
    pressureEnergy3D (7 / 5)
      ![rho, 0, 0, 0, eosConst 100000 287 (7 / 5) * (rho * 300) ^ (7 / 5 : ℝ) / (7 / 5 - 1)] =
      eosConst 100000 287 (7 / 5) * (rho * 300) ^ (7 / 5 : ℝ) := by
  rw [pressureEnergy3D_apply]
  change (7 / 5 - 1 : ℝ) *
    (eosConst 100000 287 (7 / 5) * (rho * 300) ^ (7 / 5 : ℝ) / (7 / 5 - 1) -
      (0 ^ 2 + 0 ^ 2 + 0 ^ 2) / (2 * rho)) = _
  ring

/-- Concrete 3D curvilinear GLL `P = 2` non-vacuity witness instantiating **Theorem 5.4**
(`dgsem3d_well_balanced_isothermal` and `dgsem3d_well_balanced_isothermal_twoPoint`) and
**Theorem 5.5** (`dgsem3d_well_balanced_isentropic` and `dgsem3d_well_balanced_isentropic_twoPoint`)
on the **total-energy** closure `(ρ, ρu, ρv, ρw, ρE)` (`section5.tex:193, 250`) using
`pressureEnergy3D (7 / 5)`, `eulerFluxEnergy3D (7 / 5)`, and `kepBlockFluxEnergy3D (7 / 5)` on
`curvilinearMetric3D` with dry-air parameters (`γ = 7 / 5`, `R = 287`, `p₀ = 100000`, `T = 300`,
`θ₀ = 300`). -/
theorem gll_two_section5_energy_wb_witness :
    let γ : ℝ := 7 / 5; let R : ℝ := 287; let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ; let T : ℝ := 300; let θ₀ : ℝ := 300
    let ω := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let D := gllDiffMatrix 2; let Ja := curvilinearMetric3D
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ :=
      fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let phi3D : (Fin 3 → Fin 3) → ℝ := fun idx ↦
      200 * ((idx 0).1 : ℝ) + 300 * ((idx 1).1 : ℝ) + 500 * ((idx 2).1 : ℝ)
    let uIsoEFn : ℝ → Fin 5 → ℝ := fun φ ↦
      ![(p₀ / (R * T)) * Real.exp (-φ / (R * T)), 0, 0, 0,
        (p₀ * Real.exp (-φ / (R * T))) / (γ - 1)]
    let uIsoE (i : Fin 3 → Fin 3) := uIsoEFn (phi3D i)
    let fEnergyIso := kepBlockFluxEnergy3D γ rhoLog
    let fSurfIso α i c := ∑ l : Fin 3, Ja α l i * eulerFluxEnergy3D γ l (uIsoE i) c
    let gBIso l i j := geopotentialBlockFlux3D rhoLog l (uIsoE i) (uIsoE j) (phi3D i) (phi3D j)
    let ρIsen : ℝ → ℝ :=
      fun phi ↦ (p₀ / (R * θ₀)) * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ ((1 : ℝ) / (γ - 1))
    let uIsenEFn : ℝ → Fin 5 → ℝ := fun φ ↦
      ![ρIsen φ, 0, 0, 0, K * (ρIsen φ * θ₀) ^ γ / (γ - 1)]
    let uIsenE (i : Fin 3 → Fin 3) := uIsenEFn (phi3D i)
    let fEnergyIsen := kepBlockFluxEnergy3D γ rhoStol
    let fSurfIsen α i c := ∑ l : Fin 3, Ja α l i * eulerFluxEnergy3D γ l (uIsenE i) c
    let gBIsen l i j :=
      geopotentialBlockFlux3D rhoStol l (uIsenE i) (uIsenE j) (phi3D i) (phi3D j)
    let phiExtL : Fin 3 → (Fin 3 → Fin 3) → ℝ := fun _ i ↦ phi3D i - 250
    let phiExtR : Fin 3 → (Fin 3 → Fin 3) → ℝ := fun _ i ↦ phi3D i + 350
    let JaSurf α l (i : Fin 3 → Fin 3) := arithMean (Ja α l i) (Ja α l i)
    let uIsoExtL α i := uIsoEFn (phiExtL α i)
    let uIsoExtR α i := uIsoEFn (phiExtR α i)
    let fSurfIsoTPL α i c := ∑ l, JaSurf α l i * fEnergyIso l (uIsoExtL α i) (uIsoE i) c
    let fSurfIsoTPR α i c := ∑ l, JaSurf α l i * fEnergyIso l (uIsoE i) (uIsoExtR α i) c
    let gIso := geopotentialBlockFlux3D rhoLog; let gIsen := geopotentialBlockFlux3D rhoStol
    let gSurf (g : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → Fin 5 → ℝ)
        (uA : (Fin 3 → Fin 3) → Fin 5 → ℝ) (uB : Fin 3 → (Fin 3 → Fin 3) → Fin 5 → ℝ)
        (pA : (Fin 3 → Fin 3) → ℝ) (pB : Fin 3 → (Fin 3 → Fin 3) → ℝ) α i c :=
      ∑ l, JaSurf α l i * g l (uA i) (uB α i) (pA i) (pB α i) c
    let gSurfIsoExtL := gSurf gIso uIsoE uIsoExtL phi3D phiExtL
    let gSurfIsoExtR := gSurf gIso uIsoE uIsoExtR phi3D phiExtR
    let uIsenExtL α i := uIsenEFn (phiExtL α i)
    let uIsenExtR α i := uIsenEFn (phiExtR α i)
    let fSurfIsenTPL α i c := ∑ l, JaSurf α l i * fEnergyIsen l (uIsenExtL α i) (uIsenE i) c
    let fSurfIsenTPR α i c := ∑ l, JaSurf α l i * fEnergyIsen l (uIsenE i) (uIsenExtR α i) c
    let gSurfIsenExtL := gSurf gIsen uIsenE uIsenExtL phi3D phiExtL
    let gSurfIsenExtR := gSurf gIsen uIsenE uIsenExtR phi3D phiExtR
    (Ja 0 1 ![0, 0, 0] ≠ Ja 0 1 ![0, 2, 0] ∧ phi3D ![0, 0, 0] ≠ phi3D ![0, 0, 1] ∧
        uIsoE ![0, 0, 0] ≠ uIsoE ![0, 0, 1] ∧ uIsenE ![0, 0, 0] ≠ uIsenE ![0, 0, 1]) ∧
      ((∀ l : Fin 3, IsConsistentFlux {U : Fin 5 → ℝ | 0 < U 0}
          (eulerFluxEnergy3D γ l) (fEnergyIso l) ∧
        IsSymmetricFlux {U : Fin 5 → ℝ | 0 < U 0} (fEnergyIso l)) ∧
        IsKEPBlockFlux3D (pressureEnergy3D γ) fEnergyIso) ∧
      ((∀ l : Fin 3, IsConsistentFlux {U : Fin 5 → ℝ | 0 < U 0}
          (eulerFluxEnergy3D γ l) (fEnergyIsen l) ∧
        IsSymmetricFlux {U : Fin 5 → ℝ | 0 < U 0} (fEnergyIsen l)) ∧
        IsKEPBlockFlux3D (pressureEnergy3D γ) fEnergyIsen) ∧
      (∀ idx : Fin 3 → Fin 3, curvilinearNonconsVolRHS3D D Ja fEnergyIso gBIso uIsoE idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxEnergy3D γ) fEnergyIso gBIso
          fSurfIso fSurfIso 0 0 uIsoE idx = 0) ∧
      (∀ idx : Fin 3 → Fin 3,
        curvilinearNonconsVolRHS3D D Ja fEnergyIsen gBIsen uIsenE idx = 0 ∧
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxEnergy3D γ) fEnergyIsen gBIsen
          fSurfIsen fSurfIsen 0 0 uIsenE idx = 0) ∧
      (phiExtL 0 ![0, 0, 0] ≠ phi3D ![0, 0, 0] ∧ phiExtR 0 ![2, 0, 0] ≠ phi3D ![2, 0, 0] ∧
        gSurfIsoExtL 0 ![0, 0, 0] ≠ 0 ∧ gSurfIsenExtL 0 ![0, 0, 0] ≠ 0) ∧
      (∀ idx : Fin 3 → Fin 3,
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxEnergy3D γ) fEnergyIso gBIso
          fSurfIsoTPL fSurfIsoTPR gSurfIsoExtL gSurfIsoExtR uIsoE idx = 0) ∧
      (∀ idx : Fin 3 → Fin 3,
        curvilinearDGSEMRHS3D ω D Ja (eulerFluxEnergy3D γ) fEnergyIsen gBIsen
          fSurfIsenTPL fSurfIsenTPR gSurfIsenExtL gSurfIsenExtR uIsenE idx = 0) := by
  dsimp only
  obtain ⟨hγ, hR, hp₀, hT, hθ₀⟩ :
      (1 : ℝ) < 7 / 5 ∧ (0 : ℝ) < 287 ∧ (0 : ℝ) < 100000 ∧ (0 : ℝ) < 300 ∧ (0 : ℝ) < 300 := by
    norm_num
  have hK : 0 < eosConst 100000 287 (7 / 5) := eosConst_pos hp₀ hR
  have hfs := satisfiesFreeStreamPreservation_curvilinearMetric3D
  let ω₂ := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
  let D₂ := gllDiffMatrix 2; let K₂ := eosConst 100000 287 (7 / 5)
  let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
  let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ :=
    fun a b ↦ Real.stolarskyDiffMean (7 / 5) (a 0) (b 0)
  let phi3D : (Fin 3 → Fin 3) → ℝ := fun idx ↦
    200 * ((idx 0).1 : ℝ) + 300 * ((idx 1).1 : ℝ) + 500 * ((idx 2).1 : ℝ)
  have hphiLe : ∀ idx' : Fin 3 → Fin 3, phi3D idx' ≤ 2000 := fun idx' ↦ by
    have hle : ∀ i : Fin 3, ((idx' i).1 : ℝ) ≤ 2 :=
      fun i ↦ by exact_mod_cast Nat.lt_succ_iff.mp (idx' i).2
    dsimp only [phi3D]; linarith [hle 0, hle 1, hle 2]
  let uIsoEFn : ℝ → Fin 5 → ℝ := fun φ ↦
    ![(100000 / (287 * 300)) * Real.exp (-φ / (287 * 300)), 0, 0, 0,
      (100000 * Real.exp (-φ / (287 * 300))) / (7 / 5 - 1)]
  let ρIsenAt : ℝ → ℝ := fun φ ↦
    (100000 / (287 * 300)) * (1 - ((7 / 5 - 1) / (7 / 5 * 287 * 300)) * φ) ^ ((1 : ℝ) / (7 / 5 - 1))
  let uIsenEFn : ℝ → Fin 5 → ℝ := fun φ ↦
    ![ρIsenAt φ, 0, 0, 0, K₂ * (ρIsenAt φ * 300) ^ (7 / 5 : ℝ) / (7 / 5 - 1)]
  have hIsoVel : ∀ φ l, velocityComp3D (uIsoEFn φ) l = 0 := fun φ l ↦ by
    fin_cases l <;> simp [uIsoEFn, velocityComp3D_apply]
  have hIsenVel : ∀ φ l, velocityComp3D (uIsenEFn φ) l = 0 := fun φ l ↦ by
    fin_cases l <;> simp [uIsenEFn, velocityComp3D_apply]
  have hIsenPos : ∀ {φ : ℝ}, φ ≤ 3000 → 0 < ρIsenAt φ := fun hφ ↦
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hE0 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) →
      eulerFluxEnergy3D (7 / 5) l a 0 = 0 :=
    fun l a ha0 ha ↦ (eulerFluxEnergy3D_at_rest (7 / 5) l ha0 ha).1
  have hEMom : ∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
      eulerFluxEnergy3D (7 / 5) l a ⟨d.1 + 1, by omega⟩ =
        if d = l then pressureEnergy3D (7 / 5) a else 0 :=
    fun l d a ha0 ha ↦ (eulerFluxEnergy3D_at_rest (7 / 5) l ha0 ha).2.1 d
  have hE4 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) →
      eulerFluxEnergy3D (7 / 5) l a 4 = 0 :=
    fun l a ha0 ha ↦ (eulerFluxEnergy3D_at_rest (7 / 5) l ha0 ha).2.2
  have hKEP0 (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) :
      ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
        kepBlockFluxEnergy3D (7 / 5) rm l a b 0 = 0 :=
    fun l a b ha hb ↦ (kepBlockFluxEnergy3D_at_rest (7 / 5) rm l ha hb).1
  have hKEPMom (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) :
      ∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
        kepBlockFluxEnergy3D (7 / 5) rm l a b ⟨d.1 + 1, by omega⟩ =
          if d = l then arithMean (pressureEnergy3D (7 / 5) a)
            (pressureEnergy3D (7 / 5) b) else 0 :=
    fun l d a b ha hb ↦ (kepBlockFluxEnergy3D_at_rest (7 / 5) rm l ha hb).2.1 d
  have hKEP4 (rm : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) :
      ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
        kepBlockFluxEnergy3D (7 / 5) rm l a b 4 = 0 :=
    fun l a b ha hb ↦ (kepBlockFluxEnergy3D_at_rest (7 / 5) rm l ha hb).2.2
  have hIsoInt (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isothermal ω₂ D₂ curvilinearMetric3D 100000 287 300 hp₀ hR hT hfs
      (pressureEnergy3D (7 / 5)) (eulerFluxEnergy3D (7 / 5)) (kepBlockFluxEnergy3D (7 / 5) rhoLog)
      (fun l i j ↦ geopotentialBlockFlux3D rhoLog l
        (uIsoEFn (phi3D i)) (uIsoEFn (phi3D j)) (phi3D i) (phi3D j)) _ _ 0 0
      (fun i ↦ uIsoEFn (phi3D i)) phi3D (fun i ↦ hIsoVel _) (fun _ ↦ rfl)
      (fun _ ↦ dryAirIsoEnergy3D_pressure _) (hKEP0 rhoLog) (hKEPMom rhoLog) (hKEP4 rhoLog)
      (fun _ _ _ ↦ rfl) (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoLog l d _ _ _ _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      idx
  have hIsenInt (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isentropic ω₂ D₂ curvilinearMetric3D K₂ (7 / 5) 300
      (100000 / (287 * 300)) 0 hγ hK hθ₀ hfs (pressureEnergy3D (7 / 5))
      (eulerFluxEnergy3D (7 / 5)) (kepBlockFluxEnergy3D (7 / 5) rhoStol)
      (fun l i j ↦ geopotentialBlockFlux3D rhoStol l
        (uIsenEFn (phi3D i)) (uIsenEFn (phi3D j)) (phi3D i) (phi3D j)) _ _ 0 0
      (fun i ↦ uIsenEFn (phi3D i)) phi3D (fun i ↦ hIsenVel _)
      (fun i ↦ hIsenPos (by linarith [hphiLe i])) (fun _ ↦ dryAirIsenEnergy3D_pressure _)
      (fun i ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (hKEP0 rhoStol) (hKEPMom rhoStol) (hKEP4 rhoStol)
      (fun _ _ _ ↦ rfl) (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoStol l d _ _ _ _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      idx
  have hIsoTP (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isothermal_twoPoint ω₂ D₂ curvilinearMetric3D curvilinearMetric3D
      curvilinearMetric3D 100000 287 300 hp₀ hR hT hfs (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (pressureEnergy3D (7 / 5)) (eulerFluxEnergy3D (7 / 5)) (kepBlockFluxEnergy3D (7 / 5) rhoLog)
      (fun i ↦ uIsoEFn (phi3D i)) phi3D (fun _ i ↦ uIsoEFn (phi3D i - 250))
      (fun _ i ↦ uIsoEFn (phi3D i + 350)) (fun _ i ↦ phi3D i - 250) (fun _ i ↦ phi3D i + 350)
      (fun i ↦ hIsoVel _) (fun _ ↦ rfl) (fun _ ↦ dryAirIsoEnergy3D_pressure _)
      (fun _ i _ ↦ hIsoVel _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ dryAirIsoEnergy3D_pressure _)
      (fun _ i _ ↦ hIsoVel _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ dryAirIsoEnergy3D_pressure _)
      hE0 hEMom hE4 (hKEP0 rhoLog) (hKEPMom rhoLog) (hKEP4 rhoLog) idx
  have hIsenTP (idx : Fin 3 → Fin 3) :=
    dgsem3d_well_balanced_isentropic_twoPoint ω₂ D₂ curvilinearMetric3D curvilinearMetric3D
      curvilinearMetric3D K₂ (7 / 5) 300 (100000 / (287 * 300)) 0 hγ hK hθ₀ hfs
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (pressureEnergy3D (7 / 5))
      (eulerFluxEnergy3D (7 / 5)) (kepBlockFluxEnergy3D (7 / 5) rhoStol)
      (fun i ↦ uIsenEFn (phi3D i)) phi3D (fun _ i ↦ uIsenEFn (phi3D i - 250))
      (fun _ i ↦ uIsenEFn (phi3D i + 350)) (fun _ i ↦ phi3D i - 250) (fun _ i ↦ phi3D i + 350)
      (fun i ↦ hIsenVel _) (fun i ↦ hIsenPos (by linarith [hphiLe i]))
      (fun _ ↦ dryAirIsenEnergy3D_pressure _)
      (fun i ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (fun _ i _ ↦ hIsenVel _) (fun _ i _ ↦ hIsenPos (by linarith [hphiLe i]))
      (fun _ _ _ ↦ dryAirIsenEnergy3D_pressure _)
      (fun _ i _ ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      (fun _ i _ ↦ hIsenVel _) (fun _ i _ ↦ hIsenPos (by linarith [hphiLe i]))
      (fun _ _ _ ↦ dryAirIsenEnergy3D_pressure _)
      (fun _ i _ ↦ dryAirIsenDensity3D_hydro (by linarith [hphiLe i]))
      hE0 hEMom hE4 (hKEP0 rhoStol) (hKEPMom rhoStol) (hKEP4 rhoStol) idx
  refine ⟨⟨curvilinearMetric3D_nonconst, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    hIsoInt, hIsenInt, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · norm_num
  · intro h; have h0 := congr_fun h 0; simp only [Matrix.cons_val_zero] at h0
    have harg := Real.exp_injective (mul_left_cancel₀ (div_pos hp₀ (mul_pos hR hT)).ne' h0)
    norm_num at harg
  · intro h; have h0 := congr_fun h 0; simp only [Matrix.cons_val_zero] at h0
    have harg := congrArg (· ^ ((7 / 5 : ℝ) - 1))
      (mul_left_cancel₀ (div_pos hp₀ (mul_pos hR hθ₀)).ne' h0)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (by norm_num), Real.rpow_one, Real.rpow_one] at harg
    norm_num at harg
  · intro l
    exact ⟨isConsistentFlux_kepBlockFluxEnergy3D (7 / 5) (Ω := {U : Fin 5 → ℝ | 0 < U 0})
        (fun _ hU ↦ hU) rhoLog (fun _ hU ↦ Real.logarithmicMean_self hU.le) l,
      isSymmetricFlux_kepBlockFluxEnergy3D (7 / 5) _ rhoLog
        (fun a b ↦ Real.logarithmicMean_comm (a 0) (b 0)) l⟩
  · exact isKEPBlockFlux3D_kepBlockFluxEnergy3D (7 / 5) rhoLog
  · intro l
    exact ⟨isConsistentFlux_kepBlockFluxEnergy3D (7 / 5) (Ω := {U : Fin 5 → ℝ | 0 < U 0})
        (fun _ hU ↦ hU) rhoStol (fun _ hU ↦ Real.stolarskyDiffMean_self hγ hU.le) l,
      isSymmetricFlux_kepBlockFluxEnergy3D (7 / 5) _ rhoStol
        (fun a b ↦ Real.stolarskyDiffMean_comm (7 / 5) (a 0) (b 0)) l⟩
  · exact isKEPBlockFlux3D_kepBlockFluxEnergy3D (7 / 5) rhoStol
  · norm_num
  · norm_num
  · intro h; have h1 := congr_fun h 1
    simp only [sum_fin3_eq, arithMean_self, curvilinearMetric3D_zero_zero, one_mul,
      geopotentialBlockFlux3D_one, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero, jump_apply, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with hlm | hnz
    · exact (Real.logarithmicMean_pos (mul_pos (by norm_num) (Real.exp_pos _))
        (mul_pos (by norm_num) (Real.exp_pos _))).ne' hlm
    · norm_num at hnz
  · intro h; have h1 := congr_fun h 1
    simp only [sum_fin3_eq, arithMean_self, curvilinearMetric3D_zero_zero, one_mul,
      geopotentialBlockFlux3D_one, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero, jump_apply, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with hsm | hnz
    · refine (Real.stolarskyDiffMean_pos hγ
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos ?_ _))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos ?_ _))).ne' hsm <;>
        · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · norm_num at hnz
  · intro idx; exact (hIsoTP idx).2
  · intro idx; exact (hIsenTP idx).2

end Witnesses

end Papers.arxiv_2509_10311
