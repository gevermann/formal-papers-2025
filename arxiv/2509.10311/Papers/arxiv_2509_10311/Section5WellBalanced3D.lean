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

public import Papers.arxiv_2509_10311.Section5Curvilinear3D

/-!
# Section 5: 3D Curvilinear Hydrostatic Well-Balancedness

Formalization of **Theorem 5.4** and **Theorem 5.5** (`section5.tex`,
lines 192–262) on top of `Section5Curvilinear3D` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- **Theorem 5.4** (`dgsem3d_well_balanced_isothermal`, `_tec`, `_etec`, `_twoPoint`,
  `_tec_twoPoint`, `_etec_twoPoint`, `_continuousInterface`)
- **Theorem 5.5** (`dgsem3d_well_balanced_isentropic`, `_tec`, `_etec`, `_twoPoint`,
  `_tec_twoPoint`, `_etec_twoPoint`, `_continuousInterface`)

Concrete 3D curvilinear GLL `P = 2` metrics and non-vacuity witnesses (for both
potential-temperature and total-energy closures) are formalized in
`Papers/arxiv_2509_10311/Section5Witness3D.lean`.
-/

public section

open scoped Matrix
open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-! ### 1. Shared Hydrostatic Balance and Curvilinear Operator Helpers -/
/-- At-rest (`V = 0`) physical and two-point block flux compatibility: vanishing mass and
closure components, and pressure / arithmetic-mean-pressure momentum components. -/
@[expose] def IsAtRestFluxPair3D (pState : (Fin 5 → ℝ) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) : Prop :=
  (∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0) ∧
  (∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
    fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0) ∧
  (∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0) ∧
  (∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
    fBlock l a b 0 = 0) ∧
  (∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
    fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0) ∧
  (∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
    fBlock l a b 4 = 0)

theorem isAtRestFluxPair3D_def (pState : (Fin 5 → ℝ) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :
    IsAtRestFluxPair3D pState fPhys fBlock =
      ((∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0) ∧
      (∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
        fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0) ∧
      (∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0) ∧
      (∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
        fBlock l a b 0 = 0) ∧
      (∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
        fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0) ∧
      (∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
        fBlock l a b 4 = 0)) := rfl

@[simp, grind =]
theorem isAtRestFluxPair3D_iff (pState : (Fin 5 → ℝ) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :
    IsAtRestFluxPair3D pState fPhys fBlock ↔
      (∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0) ∧
      (∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
        fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0) ∧
      (∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0) ∧
      (∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
        fBlock l a b 0 = 0) ∧
      (∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
        fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0) ∧
      (∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
        fBlock l a b 4 = 0) := Iff.rfl


section Helpers

private lemma curvilinear_hydrostatic_vol_eq_zero {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hfs : SatisfiesFreeStreamPreservation D Ja) (pState : (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (hvel : ∀ idx l, velocityComp3D (u idx) l = 0)
    (hfBlock0 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 0 = 0)
    (hfBlock4 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 4 = 0)
    (hgBlock0 : ∀ l i j, gBlock l i j 0 = 0)
    (hpairMom : ∀ l d i j, 2 * fBlock l (u i) (u j) ⟨d.1 + 1, by omega⟩ +
      gBlock l i j ⟨d.1 + 1, by omega⟩ = if d = l then 2 * pState (u i) else 0)
    (hgBlock4 : ∀ l i j, gBlock l i j 4 = 0) (idx : Fin 3 → Fin N) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 := by
  have hmom : ∀ d : Fin 3,
      curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx ⟨d.1 + 1, by omega⟩ = 0 := by
    intro d; rw [curvilinearNonconsVolRHS3D_eq_sub_double_sum]; dsimp only
    have hline : ∀ α : Fin 3, ∀ m : Fin N, let j := Function.update idx α m
        D (idx α) m * (∑ l, (Ja α l idx + Ja α l j) *
            fBlock l (u idx) (u j) ⟨d.1 + 1, by omega⟩) +
          D (idx α) m * (∑ l, arithMean (Ja α l idx) (Ja α l j) *
            gBlock l idx j ⟨d.1 + 1, by omega⟩) =
          2 * pState (u idx) * (D (idx α) m * arithMean (Ja α d idx) (Ja α d j)) := by
      intro α m j
      have hterm : ∀ l : Fin 3, (Ja α l idx + Ja α l j) *
            fBlock l (u idx) (u j) ⟨d.1 + 1, by omega⟩ +
          arithMean (Ja α l idx) (Ja α l j) * gBlock l idx j ⟨d.1 + 1, by omega⟩ =
          arithMean (Ja α l idx) (Ja α l j) * (if d = l then 2 * pState (u idx) else 0) :=
        fun l ↦ by
          have hp := hpairMom l d idx j
          rw [show Ja α l idx + Ja α l j = 2 * arithMean (Ja α l idx) (Ja α l j) by
            simp only [arithMean_apply]; ring]
          linear_combination arithMean (Ja α l idx) (Ja α l j) * hp
      have hsum : (∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l j) *
          (if d = l then 2 * pState (u idx) else 0)) =
          2 * pState (u idx) * arithMean (Ja α d idx) (Ja α d j) := by
        fin_cases d <;> rw [sum_fin3_eq] <;> simp <;> ring
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ ↦ hterm l, hsum]; ring
    have hfs_d := (satisfiesFreeStreamPreservation_iff D Ja).mp hfs d idx
    rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hline, ← Finset.mul_sum, hfs_d, mul_zero, neg_zero]
  ext c; fin_cases c
  · rw [curvilinearNonconsVolRHS3D_eq_sub_double_sum]; simp [hfBlock0 _ _ _ (hvel _) (hvel _),
    hgBlock0]
  · exact hmom 0
  · exact hmom 1
  · exact hmom 2
  · rw [curvilinearNonconsVolRHS3D_eq_sub_double_sum]; simp [hfBlock4 _ _ _ (hvel _) (hvel _),
    hgBlock4]

private lemma curvilinear_surface_eq_zero {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (hfSurfL : ∀ α i, (i α).1 = 0 → fSurfL α i = fun c ↦ ∑ l, Ja α l i * fPhys l (u i) c)
    (hfSurfR : ∀ α i, (i α).1 = N - 1 → fSurfR α i = fun c ↦ ∑ l, Ja α l i * fPhys l (u i) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0)
    (idx : Fin 3 → Fin N) (hvol : curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0) :
    curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  ext c; rw [curvilinearDGSEMRHS3D_apply, congr_fun hvol c, Pi.zero_apply, zero_add]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hL : (if (idx α).1 = 0 then (fSurfL α idx c - ∑ l, Ja α l idx * fPhys l (u idx) c) +
      (2⁻¹ : ℝ) * gSurfL α idx c else 0) = 0 := by
    split_ifs with h0; · rw [hfSurfL α idx h0, hgSurfL α idx h0]; simp
    · rfl
  have hR : (if (idx α).1 = N - 1 then (fSurfR α idx c - ∑ l, Ja α l idx * fPhys l (u idx) c) +
      (2⁻¹ : ℝ) * gSurfR α idx c else 0) = 0 := by
    split_ifs with hN1; · rw [hfSurfR α idx hN1, hgSurfR α idx hN1]; simp
    · rfl
  rw [hL, hR, sub_zero, mul_zero]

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

private lemma geopotentialBlockFlux3D_mom
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l d : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB ⟨d.1 + 1, by omega⟩ =
      if d = l then rhoMean a b * jump phiA phiB else 0 := by
  fin_cases l <;> fin_cases d <;>
    simp [geopotentialBlockFlux3D_one, geopotentialBlockFlux3D_two, geopotentialBlockFlux3D_three]

private lemma isothermal_logMean_jump_phi_eq {p₀ R T ρA ρB pA pB phiA phiB : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T)
    (hρA : ρA = (p₀ / (R * T)) * Real.exp (-phiA / (R * T)))
    (hρB : ρB = (p₀ / (R * T)) * Real.exp (-phiB / (R * T)))
    (hpA : pA = p₀ * Real.exp (-phiA / (R * T))) (hpB : pB = p₀ * Real.exp (-phiB / (R * T))) :
    2 * arithMean pA pB + Real.logarithmicMean ρA ρB * jump phiA phiB = 2 * pA := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hc : 0 < p₀ / (R * T) := div_pos hp₀ (mul_pos hR hT)
  have hposA : 0 < ρA := hρA ▸ mul_pos hc (Real.exp_pos _)
  have hposB : 0 < ρB := hρB ▸ mul_pos hc (Real.exp_pos _)
  have hlogA : Real.log ρA = Real.log (p₀ / (R * T)) + (-phiA / (R * T)) := by
    rw [hρA, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogB : Real.log ρB = Real.log (p₀ / (R * T)) + (-phiB / (R * T)) := by
    rw [hρB, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hjump : jump phiA phiB = (R * T) * (Real.log ρA - Real.log ρB) := by
    rw [jump_apply, hlogA, hlogB]; field_simp [hRT]; ring
  rw [hjump, ← mul_assoc, mul_comm (Real.logarithmicMean ρA ρB) (R * T), mul_assoc,
    Real.logarithmicMean_mul_sub_log hposA hposB]
  simp only [arithMean_apply]
  linear_combination (by rw [hρA, hpA]; field_simp [hRT] : R * T * ρA = pA) -
    (by rw [hρB, hpB]; field_simp [hRT] : R * T * ρB = pB)

private lemma isentropic_stolarsky_jump_phi_eq
    {K γ θ₀ ρ₀ phi₀ ρA ρB pA pB phiA phiB : ℝ}
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hρA : 0 < ρA) (hρB : 0 < ρB)
    (hpA : pA = K * (ρA * θ₀) ^ γ) (hpB : pB = K * (ρB * θ₀) ^ γ)
    (hBalA : (ρA ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiA - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalB : (ρB ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiB - phi₀) / (K * γ * θ₀ ^ γ)) :
    2 * arithMean pA pB + Real.stolarskyDiffMean γ ρA ρB * jump phiA phiB = 2 * pA := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hden : K * γ * θ₀ ^ γ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK.ne' hγ0) (Real.rpow_pos_of_pos hθ₀ γ).ne'
  have hjump : jump phiA phiB = (K * γ * θ₀ ^ γ / (γ - 1)) * (ρA ^ (γ - 1) - ρB ^ (γ - 1)) := by
    have hDiv : jump phiA phiB / (K * γ * θ₀ ^ γ) = (ρA ^ (γ - 1) - ρB ^ (γ - 1)) / (γ - 1) := by
      rw [jump_apply]
      calc (phiB - phiA) / (K * γ * θ₀ ^ γ)
        _ = -(phiA - phi₀) / (K * γ * θ₀ ^ γ) - -(phiB - phi₀) / (K * γ * θ₀ ^ γ) := by
            field_simp [hden]; ring
        _ = (ρA ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) -
              (ρB ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) := by rw [hBalA, hBalB]
        _ = (ρA ^ (γ - 1) - ρB ^ (γ - 1)) / (γ - 1) := by field_simp [hγ1]; ring
    have hMul := congrArg (· * (K * γ * θ₀ ^ γ)) hDiv
    rw [div_mul_cancel₀ _ hden] at hMul; rw [hMul]; field_simp [hγ1]
  rw [hjump, ← mul_assoc, mul_comm (Real.stolarskyDiffMean γ ρA ρB) _, mul_assoc,
    Real.stolarskyDiffMean_mul_sub_rpow hγ hρA.le hρB.le, hpA, hpB,
    Real.mul_rpow hρA.le hθ₀.le, Real.mul_rpow hρB.le hθ₀.le]
  simp only [arithMean_apply]; field_simp [hγ0, hγ1]; ring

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

private lemma twoPoint_face_balance (Ja JaSurf : Fin 3 → ℝ) (hJa : ∀ l, JaSurf l = Ja l)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (u uA uB uExt : Fin 5 → ℝ) (phi phiExt : ℝ) (hu0 : 0 < u 0)
    (hvel : ∀ l, velocityComp3D u l = 0)
    (hvelA : ∀ l, velocityComp3D uA l = 0) (hvelB : ∀ l, velocityComp3D uB l = 0)
    (hpAB : arithMean (pState uA) (pState uB) = arithMean (pState u) (pState uExt))
    (hf : IsAtRestFluxPair3D pState fPhys fBlock)
    (hpair : 2 * arithMean (pState u) (pState uExt) +
      rhoMean u uExt * jump phi phiExt = 2 * pState u) (c : Fin 5) :
    ((∑ l : Fin 3, JaSurf l * fBlock l uA uB c) - ∑ l : Fin 3, Ja l * fPhys l u c) +
      (2⁻¹ : ℝ) * ∑ l : Fin 3,
        JaSurf l * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt c = 0 := by
  have hsum : ((∑ l, JaSurf l * fBlock l uA uB c) - ∑ l, Ja l * fPhys l u c) +
      (2⁻¹ : ℝ) * ∑ l, JaSurf l * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt c =
      ∑ l, Ja l * ((fBlock l uA uB c - fPhys l u c) +
        (2⁻¹ : ℝ) * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt c) := by
    simp_rw [hJa, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]; refine Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ ?_
  have hmom : ∀ d : Fin 3, (fBlock l uA uB ⟨d.1 + 1, by omega⟩ - fPhys l u ⟨d.1 + 1, by omega⟩) +
      (2⁻¹ : ℝ) * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt ⟨d.1 + 1, by omega⟩ = 0 :=
    fun d ↦ by
      rw [hf.2.2.2.2.1 l d uA uB hvelA hvelB, hf.2.1 l d u hu0 hvel,
        geopotentialBlockFlux3D_mom rhoMean l d u uExt phi phiExt, hpAB]
      by_cases hdl : d =
        l <;> [simp only [hdl, ↓reduceIte]; simp only [hdl, ↓reduceIte]] <;> linarith
  fin_cases c
  · change fBlock l uA uB 0 - fPhys l u 0 +
        (2⁻¹ : ℝ) * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt 0 = 0
    rw [hf.2.2.2.1 l uA uB hvelA hvelB, hf.1 l u hu0 hvel, geopotentialBlockFlux3D_zero]; ring
  · exact hmom 0
  · exact hmom 1
  · exact hmom 2
  · change fBlock l uA uB 4 - fPhys l u 4 +
        (2⁻¹ : ℝ) * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt 4 = 0
    rw [hf.2.2.2.2.2 l uA uB hvelA hvelB, hf.2.2.1 l u hu0 hvel, geopotentialBlockFlux3D_four]; ring

private lemma curvilinear_surface_twoPoint_eq_zero {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaL JaR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hJaL : ∀ α l i, (i α).1 = 0 → JaL α l i = Ja α l i)
    (hJaR : ∀ α l i, (i α).1 = N - 1 → JaR α l i = Ja α l i)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hu0 : ∀ i, 0 < u i 0) (hvel : ∀ i l, velocityComp3D (u i) l = 0)
    (hvelExtL : ∀ α i, (i α).1 = 0 → ∀ l, velocityComp3D (uExtL α i) l = 0)
    (hvelExtR : ∀ α i, (i α).1 = N - 1 → ∀ l, velocityComp3D (uExtR α i) l = 0)
    (hf : IsAtRestFluxPair3D pState fPhys fBlock)
    (hfSurfL : ∀ α i c, fSurfL α i c = ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c)
    (hfSurfR : ∀ α i c, fSurfR α i c = ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c)
    (hgSurfL : ∀ α i c, gSurfL α i c =
      ∑ l : Fin 3, JaL α l i * geopotentialBlockFlux3D rhoMean l (u i) (uExtL α i)
        (phi i) (phiExtL α i) c)
    (hgSurfR : ∀ α i c, gSurfR α i c =
      ∑ l : Fin 3, JaR α l i * geopotentialBlockFlux3D rhoMean l (u i) (uExtR α i)
        (phi i) (phiExtR α i) c)
    (hpairL : ∀ α i, (i α).1 = 0 → 2 * arithMean (pState (u i)) (pState (uExtL α i)) +
      rhoMean (u i) (uExtL α i) * jump (phi i) (phiExtL α i) = 2 * pState (u i))
    (hpairR : ∀ α i, (i α).1 = N - 1 → 2 * arithMean (pState (u i)) (pState (uExtR α i)) +
      rhoMean (u i) (uExtR α i) * jump (phi i) (phiExtR α i) = 2 * pState (u i))
    (idx : Fin 3 → Fin N) (hvol : curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0) :
    curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  ext c; rw [curvilinearDGSEMRHS3D_apply, congr_fun hvol c, Pi.zero_apply, zero_add]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hL : (if (idx α).1 = 0 then (fSurfL α idx c -
      ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) + (2⁻¹ : ℝ) * gSurfL α idx c else 0) = 0 := by
    split_ifs with h0
    · rw [hfSurfL α idx c, hgSurfL α idx c]
      exact twoPoint_face_balance (Ja α · idx) (JaL α · idx) (fun l ↦ hJaL α l idx h0)
        pState fPhys fBlock rhoMean (u idx) (uExtL α idx) (u idx) (uExtL α idx) (phi idx)
        (phiExtL α idx) (hu0 idx) (hvel idx) (hvelExtL α idx h0) (hvel idx)
        (arithMean_comm _ _) hf (hpairL α idx h0) c
    · rfl
  have hR : (if (idx α).1 = N - 1 then (fSurfR α idx c -
      ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) + (2⁻¹ : ℝ) * gSurfR α idx c else 0) = 0 := by
    split_ifs with hN1
    · rw [hfSurfR α idx c, hgSurfR α idx c]
      exact twoPoint_face_balance (Ja α · idx) (JaR α · idx) (fun l ↦ hJaR α l idx hN1)
        pState fPhys fBlock rhoMean (u idx) (u idx) (uExtR α idx) (uExtR α idx) (phi idx)
        (phiExtR α idx) (hu0 idx) (hvel idx) (hvel idx) (hvelExtR α idx hN1) rfl hf
        (hpairR α idx hN1) c
    · rfl
  rw [hL, hR, sub_zero, mul_zero]

private lemma continuousInterface_flux_eq (Ja JaSurf : Fin 3 → ℝ) (hJa : ∀ l, JaSurf l = Ja l)
    {pState fPhys fBlock} (u uA uB : Fin 5 → ℝ) (hu0 : 0 < u 0)
    (hvel : ∀ l, velocityComp3D u l = 0) (hvelA : ∀ l, velocityComp3D uA l = 0)
    (hvelB : ∀ l, velocityComp3D uB l = 0) (hpAB : arithMean (pState uA) (pState uB) = pState u)
    (hf : IsAtRestFluxPair3D pState fPhys fBlock) :
    (fun c ↦ ∑ l : Fin 3, JaSurf l * fBlock l uA uB c) =
      fun c ↦ ∑ l : Fin 3, Ja l * fPhys l u c := by
  ext c; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hJa l]; congr 1
  fin_cases c
  · change fBlock l uA uB 0 = fPhys l u 0
    rw [hf.2.2.2.1 l uA uB hvelA hvelB, hf.1 l u hu0 hvel]
  · change fBlock l uA uB ⟨(0 : Fin 3).1 + 1, by omega⟩ =
        fPhys l u ⟨(0 : Fin 3).1 + 1, by omega⟩
    rw [hf.2.2.2.2.1 l 0 uA uB hvelA hvelB, hf.2.1 l 0 u hu0 hvel, hpAB]
  · change fBlock l uA uB ⟨(1 : Fin 3).1 + 1, by omega⟩ =
        fPhys l u ⟨(1 : Fin 3).1 + 1, by omega⟩
    rw [hf.2.2.2.2.1 l 1 uA uB hvelA hvelB, hf.2.1 l 1 u hu0 hvel, hpAB]
  · change fBlock l uA uB ⟨(2 : Fin 3).1 + 1, by omega⟩ =
        fPhys l u ⟨(2 : Fin 3).1 + 1, by omega⟩
    rw [hf.2.2.2.2.1 l 2 uA uB hvelA hvelB, hf.2.1 l 2 u hu0 hvel, hpAB]
  · change fBlock l uA uB 4 = fPhys l u 4
    rw [hf.2.2.2.2.2 l uA uB hvelA hvelB, hf.2.2.1 l u hu0 hvel]

private lemma continuousInterface_geopotential_eq_zero
    (JaSurf : Fin 3 → ℝ) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (u uExt : Fin 5 → ℝ) {phi phiExt : ℝ} (hphi : phiExt = phi) :
    (fun c ↦ ∑ l : Fin 3, JaSurf l * geopotentialBlockFlux3D rhoMean l u uExt phi phiExt c) =
      0 := by
  ext c; refine Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ ?_
  fin_cases c <;> simp [hphi]

private lemma isentropic_density_eq_of_phi_eq
    {K γ θ₀ ρ₀ phi₀ ρA ρB phiA phiB : ℝ} (hγ : 1 < γ) (hρA : 0 < ρA) (hρB : 0 < ρB)
    (hphi : phiA = phiB)
    (hBalA : (ρA ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiA - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalB : (ρB ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiB - phi₀) / (K * γ * θ₀ ^ γ)) :
    ρA = ρB := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  rw [hphi] at hBalA
  have hmul := congrArg (· * (γ - 1)) (hBalA.trans hBalB.symm)
  rw [div_mul_cancel₀ _ hγ1, div_mul_cancel₀ _ hγ1] at hmul
  have hpow : ρA ^ (γ - 1) = ρB ^ (γ - 1) := by linarith
  have hr := congrArg (· ^ ((1 : ℝ) / (γ - 1))) hpow
  rw [← Real.rpow_mul hρA.le, ← Real.rpow_mul hρB.le, mul_one_div_cancel hγ1,
    Real.rpow_one, Real.rpow_one] at hr
  exact hr

end Helpers

/-! ### 2. Theorem 5.4: Isothermal Hydrostatic Well-Balancedness in 3D -/

section Theorem54

/-- **Theorem 5.4 (`section5.tex:192-248`, isothermal hydrostatic well-balancedness)**: on any 3D
curvilinear grid satisfying `SatisfiesFreeStreamPreservation D Ja` and for any closure variable `X`
in `(ρ, ρu, ρv, ρw, X)`, an isothermal hydrostatic state at rest (`V = 0`) has zero RHS. -/
theorem dgsem3d_well_balanced_isothermal {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (p₀ R T : ℝ) (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T)
    (hfs : SatisfiesFreeStreamPreservation D Ja) (pState : (Fin 5 → ℝ) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pState (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hfBlock0 : ∀ l : Fin 3, ∀ a b : Fin 5 → ℝ,
      (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) → fBlock l a b 0 = 0)
    (hfBlockMom : ∀ l d : Fin 3, ∀ a b : Fin 5 → ℝ,
      (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
      fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0)
    (hfBlock4 : ∀ l : Fin 3, ∀ a b : Fin 5 → ℝ,
      (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) → fBlock l a b 4 = 0)
    (hgBlock0 : ∀ l : Fin 3, ∀ i j : Fin 3 → Fin N, gBlock l i j 0 = 0)
    (hgBlockMom : ∀ l d : Fin 3, ∀ i j : Fin 3 → Fin N, gBlock l i j ⟨d.1 + 1, by omega⟩ =
        if d = l then Real.logarithmicMean (u i 0) (u j 0) * jump (phi i) (phi j) else 0)
    (hgBlock4 : ∀ l : Fin 3, ∀ i j : Fin 3 → Fin N, gBlock l i j 4 = 0)
    (hfSurfL : ∀ α idx, (idx α).1 = 0 →
      fSurfL α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c)
    (hfSurfR : ∀ α idx, (idx α).1 = N - 1 →
      fSurfR α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0) (idx : Fin 3 → Fin N) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  have hvol := curvilinear_hydrostatic_vol_eq_zero D Ja hfs pState fBlock gBlock u hvel
    hfBlock0 hfBlock4 hgBlock0 (fun l d i j ↦ by
      rw [hfBlockMom l d (u i) (u j) (hvel i) (hvel j), hgBlockMom l d i j]
      split_ifs
      · exact isothermal_logMean_jump_phi_eq hp₀ hR hT (hrho i) (hrho j) (hp i) (hp j)
      · ring) hgBlock4 idx
  exact ⟨hvol, curvilinear_surface_eq_zero ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR
    u hfSurfL hfSurfR hgSurfL hgSurfR idx hvol⟩

/-- **Theorem 5.4 (3D TEC specialization, `section5.tex:192-248`)**. -/
theorem dgsem3d_well_balanced_isothermal_tec {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (K γ p₀ R T : ℝ) (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T)
    (hfs : SatisfiesFreeStreamPreservation D Ja)
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pressureTheta3D K γ (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hfSurfL : ∀ α idx, (idx α).1 = 0 →
      fSurfL α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hfSurfR : ∀ α idx, (idx α).1 = N - 1 →
      fSurfR α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0) (idx : Fin 3 → Fin N) :
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let gBlock l i j := geopotentialBlockFlux3D rhoLog l (u i) (u j) (phi i) (phi j)
    curvilinearNonconsVolRHS3D D Ja (tecBlockFluxTheta3D K γ rhoLog) gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
        (tecBlockFluxTheta3D K γ rhoLog) gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoLog gBlock
  exact dgsem3d_well_balanced_isothermal ω D Ja p₀ R T hp₀ hR hT hfs (pressureTheta3D K γ)
    (eulerFluxTheta3D K γ) (tecBlockFluxTheta3D K γ rhoLog) (fun l i j ↦ geopotentialBlockFlux3D
      rhoLog l (u i) (u j) (phi i) (phi j)) fSurfL fSurfR gSurfL gSurfR u phi hvel hrho hp
    (tec0 K γ rhoLog) (tecMom K γ rhoLog) (tec4 K γ rhoLog) (fun _ _ _ ↦ rfl)
    (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoLog l d (u i) (u j) (phi i) (phi j))
    (fun _ _ _ ↦ rfl) hfSurfL hfSurfR hgSurfL hgSurfR idx

/-- **Theorem 5.4 (3D ETEC specialization, `section5.tex:192-248`)**. -/
theorem dgsem3d_well_balanced_isothermal_etec {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (K γ p₀ R T : ℝ) (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T)
    (hfs : SatisfiesFreeStreamPreservation D Ja)
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pressureTheta3D K γ (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hfSurfL : ∀ α idx, (idx α).1 = 0 →
      fSurfL α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hfSurfR : ∀ α idx, (idx α).1 = N - 1 →
      fSurfR α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0) (idx : Fin 3 → Fin N) :
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let gBlock l i j := geopotentialBlockFlux3D rhoLog l (u i) (u j) (phi i) (phi j)
    curvilinearNonconsVolRHS3D D Ja (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
        (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) gBlock fSurfL fSurfR gSurfL gSurfR u idx =
          0 := by
  intro rhoLog gBlock
  exact dgsem3d_well_balanced_isothermal ω D Ja p₀ R T hp₀ hR hT hfs (pressureTheta3D K γ)
    (eulerFluxTheta3D K γ) (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) (fun l i j ↦
      geopotentialBlockFlux3D rhoLog l (u i) (u j) (phi i)
        (phi j)) fSurfL fSurfR gSurfL gSurfR u phi
    hvel hrho hp (tec0 K γ (etecRhoMean3D γ)) (tecMom K γ (etecRhoMean3D γ))
    (tec4 K γ (etecRhoMean3D γ)) (fun _ _ _ ↦ rfl)
    (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoLog l d (u i) (u j) (phi i) (phi j))
    (fun _ _ _ ↦ rfl) hfSurfL hfSurfR hgSurfL hgSurfR idx

private lemma isothermal_twoPoint_core {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaL JaR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (p₀ R T : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaL : ∀ α l idx, (idx α).1 = 0 → JaL α l idx = Ja α l idx)
    (hJaR : ∀ α l idx, (idx α).1 = N - 1 → JaR α l idx = Ja α l idx)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoLog : ∀ a b, rhoLog a b = Real.logarithmicMean (a 0) (b 0))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pState (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL : ∀ α idx, (idx α).1 = 0 →
      uExtL α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtL α idx / (R * T)))
    (hpExtL : ∀ α i, (i α).1 = 0 → pState (uExtL α i) = p₀ * Real.exp (-phiExtL α i / (R * T)))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR : ∀ α idx, (idx α).1 = N - 1 →
      uExtR α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtR α idx / (R * T)))
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 →
      pState (uExtR α idx) = p₀ * Real.exp (-phiExtR α idx / (R * T)))
    (hfPhys0 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0)
    (hfPhysMom : ∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
      fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0)
    (hfPhys4 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0)
    (hfBlock0 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 0 = 0)
    (hfBlockMom : ∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
      fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0)
    (hfBlock4 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 4 = 0)
    (hgBlock : ∀ l i j, gBlock l i j = geopotentialBlockFlux3D rhoLog l (u i) (u j) (phi i) (phi j))
    (hfSurfL : ∀ α i c, fSurfL α i c = ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c)
    (hfSurfR : ∀ α i c, fSurfR α i c = ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c)
    (hgSurfL : ∀ α i c, gSurfL α i c =
      ∑ l : Fin 3, JaL α l i * geopotentialBlockFlux3D rhoLog l (u i) (uExtL α i)
        (phi i) (phiExtL α i) c)
    (hgSurfR : ∀ α i c, gSurfR α i c =
      ∑ l : Fin 3, JaR α l i * geopotentialBlockFlux3D rhoLog l (u i) (uExtR α i)
        (phi i) (phiExtR α i) c)
    (idx : Fin 3 → Fin N) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  have hu0 : ∀ i, 0 < u i 0 := fun i ↦ by
    rw [hrho i]; exact mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _)
  have hvol : curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 :=
    curvilinear_hydrostatic_vol_eq_zero D Ja hfs pState fBlock gBlock u hvel hfBlock0 hfBlock4
      (fun l i j ↦ by rw [hgBlock l i j, geopotentialBlockFlux3D_zero])
      (fun l d i j ↦ by
        rw [hfBlockMom l d (u i) (u j) (hvel i) (hvel j), hgBlock l i j,
          geopotentialBlockFlux3D_mom rhoLog l d (u i) (u j) (phi i) (phi j), hrhoLog]
        by_cases hdl : d = l <;> simp only [hdl, ↓reduceIte]
        · exact isothermal_logMean_jump_phi_eq hp₀ hR hT (hrho i) (hrho j) (hp i) (hp j)
        · ring)
      (fun l i j ↦ by rw [hgBlock l i j, geopotentialBlockFlux3D_four]) idx
  refine ⟨hvol, curvilinear_surface_twoPoint_eq_zero ω D Ja JaL JaR hJaL hJaR
    pState fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR rhoLog u phi uExtL uExtR phiExtL
    phiExtR hu0 hvel hvelExtL hvelExtR ⟨hfPhys0, hfPhysMom, hfPhys4, hfBlock0, hfBlockMom,
    hfBlock4⟩ hfSurfL hfSurfR hgSurfL hgSurfR
    (fun α i h0 ↦ by
      rw [hrhoLog]
      exact isothermal_logMean_jump_phi_eq hp₀ hR hT (hrho i) (hrhoExtL α i h0)
        (hp i) (hpExtL α i h0))
    (fun α i hN1 ↦ by
      rw [hrhoLog]
      exact isothermal_logMean_jump_phi_eq hp₀ hR hT (hrho i) (hrhoExtR α i hN1)
        (hp i) (hpExtR α i hN1)) idx hvol⟩

/-- **Theorem 5.4 (two-point exterior-state boundary fluxes)**: for any 3D curvilinear grid
satisfying `SatisfiesFreeStreamPreservation D Ja`, continuous face metrics `JaExtL = Ja` on
`(idx α).1 = 0` and `JaExtR = Ja` on `(idx α).1 = N - 1`, and exterior isothermal hydrostatic
states `(uExtL, phiExtL)` and `(uExtR, phiExtR)`, the full semi-discrete residual with two-point
surface fluxes `fSurfL`, `fSurfR`, `gSurfL`, `gSurfR` vanishes identically even when
`phiExtL ≠ phi` or `phiExtR ≠ phi`. -/
theorem dgsem3d_well_balanced_isothermal_twoPoint {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (p₀ R T : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pState (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL : ∀ α idx, (idx α).1 = 0 →
      uExtL α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtL α idx / (R * T)))
    (hpExtL : ∀ α i, (i α).1 = 0 → pState (uExtL α i) = p₀ * Real.exp (-phiExtL α i / (R * T)))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR : ∀ α idx, (idx α).1 = N - 1 →
      uExtR α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtR α idx / (R * T)))
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 →
      pState (uExtR α idx) = p₀ * Real.exp (-phiExtR α idx / (R * T)))
    (hfPhys0 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0)
    (hfPhysMom : ∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
      fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0)
    (hfPhys4 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0)
    (hfBlock0 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 0 = 0)
    (hfBlockMom : ∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
      fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0)
    (hfBlock4 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 4 = 0) (idx : Fin 3 → Fin N) :
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let gIso := geopotentialBlockFlux3D rhoLog
    let gBlock l i j := gIso l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * gIso l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * gIso l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoLog JaL JaR gIso gBlock fSurfL fSurfR gSurfL gSurfR
  exact isothermal_twoPoint_core ω D Ja JaL JaR p₀ R T hp₀ hR hT hfs
    (fun α l i h0 ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
    (fun α l i hN1 ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
    pState fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR rhoLog (fun _ _ ↦ rfl) u phi uExtL uExtR
    phiExtL phiExtR hvel hrho hp hvelExtL hrhoExtL hpExtL hvelExtR hrhoExtR hpExtR hfPhys0
    hfPhysMom hfPhys4 hfBlock0 hfBlockMom hfBlock4 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx

/-- **Theorem 5.4 (3D TEC specialization with two-point boundary fluxes)**. -/
theorem dgsem3d_well_balanced_isothermal_tec_twoPoint {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ p₀ R T : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pressureTheta3D K γ (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL : ∀ α idx, (idx α).1 = 0 →
      uExtL α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtL α idx / (R * T)))
    (hpExtL : ∀ α idx, (idx α).1 = 0 →
      pressureTheta3D K γ (uExtL α idx) = p₀ * Real.exp (-phiExtL α idx / (R * T)))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR : ∀ α idx, (idx α).1 = N - 1 →
      uExtR α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtR α idx / (R * T)))
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 →
      pressureTheta3D K γ (uExtR α idx) = p₀ * Real.exp (-phiExtR α idx / (R * T)))
    (idx : Fin 3 → Fin N) :
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let g := geopotentialBlockFlux3D rhoLog; let fTEC := tecBlockFluxTheta3D K γ rhoLog
    let gBlock l i j := g l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fTEC l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fTEC l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * g l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * g l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    curvilinearNonconsVolRHS3D D Ja fTEC gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fTEC gBlock
        fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoLog JaL JaR _g _fTEC gBlock fSurfL fSurfR gSurfL gSurfR
  exact isothermal_twoPoint_core ω D Ja JaL JaR p₀ R T hp₀ hR hT hfs
    (fun α l i h0 ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
    (fun α l i hN1 ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
    (pressureTheta3D K γ) (eulerFluxTheta3D K γ) (tecBlockFluxTheta3D K γ rhoLog) gBlock
    fSurfL fSurfR gSurfL gSurfR rhoLog (fun _ _ ↦ rfl) u phi uExtL uExtR phiExtL phiExtR
    hvel hrho hp hvelExtL hrhoExtL hpExtL hvelExtR hrhoExtR hpExtR
    (euler0 K γ) (eulerMom K γ) (euler4 K γ)
    (tec0 K γ rhoLog) (tecMom K γ rhoLog) (tec4 K γ rhoLog)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx

/-- **Theorem 5.4 (3D ETEC specialization with two-point boundary fluxes)**. -/
theorem dgsem3d_well_balanced_isothermal_etec_twoPoint {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ p₀ R T : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pressureTheta3D K γ (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL : ∀ α idx, (idx α).1 = 0 →
      uExtL α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtL α idx / (R * T)))
    (hpExtL : ∀ α idx, (idx α).1 = 0 →
      pressureTheta3D K γ (uExtL α idx) = p₀ * Real.exp (-phiExtL α idx / (R * T)))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR : ∀ α idx, (idx α).1 = N - 1 →
      uExtR α idx 0 = (p₀ / (R * T)) * Real.exp (-phiExtR α idx / (R * T)))
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 →
      pressureTheta3D K γ (uExtR α idx) = p₀ * Real.exp (-phiExtR α idx / (R * T)))
    (idx : Fin 3 → Fin N) :
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let g := geopotentialBlockFlux3D rhoLog
    let fETEC := tecBlockFluxTheta3D K γ (etecRhoMean3D γ)
    let gBlock l i j := g l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fETEC l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fETEC l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * g l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * g l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    curvilinearNonconsVolRHS3D D Ja fETEC gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC gBlock
        fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoLog JaL JaR g fETEC gBlock fSurfL fSurfR gSurfL gSurfR
  exact isothermal_twoPoint_core ω D Ja JaL JaR p₀ R T hp₀ hR hT hfs
    (fun α l i h0 ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
    (fun α l i hN1 ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
    (pressureTheta3D K γ) (eulerFluxTheta3D K γ) fETEC gBlock fSurfL fSurfR gSurfL gSurfR rhoLog
    (fun _ _ ↦ rfl) u phi uExtL uExtR phiExtL phiExtR hvel hrho hp hvelExtL hrhoExtL hpExtL
    hvelExtR hrhoExtR hpExtR (euler0 K γ) (eulerMom K γ) (euler4 K γ)
    (tec0 K γ (etecRhoMean3D γ)) (tecMom K γ (etecRhoMean3D γ)) (tec4 K γ (etecRhoMean3D γ))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx

/-- **Theorem 5.4 (continuous interface specialization)**: when `phiExtL = phi` on `(idx α).1 = 0`
and `phiExtR = phi` on `(idx α).1 = N - 1`, the two-point boundary non-conservative fluxes vanish,
the two-point conservative surface fluxes reduce to the physical flux, and the full residual
vanishes identically. -/
theorem dgsem3d_well_balanced_isothermal_continuousInterface {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (p₀ R T : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hphiExtL : ∀ α idx, (idx α).1 = 0 → phiExtL α idx = phi idx)
    (hphiExtR : ∀ α idx, (idx α).1 = N - 1 → phiExtR α idx = phi idx)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho : ∀ idx, u idx 0 = (p₀ / (R * T)) * Real.exp (-phi idx / (R * T)))
    (hp : ∀ idx, pState (u idx) = p₀ * Real.exp (-phi idx / (R * T)))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hpExtL : ∀ α i, (i α).1 = 0 → pState (uExtL α i) = p₀ * Real.exp (-phiExtL α i / (R * T)))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 →
      pState (uExtR α idx) = p₀ * Real.exp (-phiExtR α idx / (R * T)))
    (hf : IsAtRestFluxPair3D pState fPhys fBlock) (idx : Fin 3 → Fin N) :
    let rhoLog : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let gIso := geopotentialBlockFlux3D rhoLog
    let gBlockIso l i j := gIso l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * gIso l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * gIso l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    (∀ α idx', (idx' α).1 = 0 → gSurfL α idx' = 0) ∧
      (∀ α idx', (idx' α).1 = N - 1 → gSurfR α idx' = 0) ∧
      (∀ α i, (i α).1 = 0 → fSurfL α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c) ∧
      (∀ α i, (i α).1 = N - 1 → fSurfR α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c) ∧
      curvilinearNonconsVolRHS3D D Ja fBlock gBlockIso u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlockIso fSurfL fSurfR gSurfL gSurfR u idx =
        0 := by
  intro rhoLog JaL JaR gIso gBlockIso fSurfL fSurfR gSurfL gSurfR
  have hu0 : ∀ i, 0 < u i 0 := fun i ↦ by
    rw [hrho i]; exact mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _)
  have hgL : ∀ α idx', (idx' α).1 = 0 → gSurfL α idx' = 0 :=
    fun α i h0 ↦ continuousInterface_geopotential_eq_zero (JaL α · i) rhoLog
      (u i) (uExtL α i) (hphiExtL α i h0)
  have hgR : ∀ α idx', (idx' α).1 = N - 1 → gSurfR α idx' = 0 :=
    fun α i hN1 ↦ continuousInterface_geopotential_eq_zero (JaR α · i) rhoLog
      (u i) (uExtR α i) (hphiExtR α i hN1)
  have hfL : ∀ α i, (i α).1 = 0 →
      fSurfL α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c :=
    fun α i h0 ↦ continuousInterface_flux_eq (Ja α · i) (JaL α · i)
      (fun l ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
      (u i) (uExtL α i) (u i) (hu0 i) (hvel i) (hvelExtL α i h0) (hvel i)
      (by rw [hpExtL α i h0, hp i, hphiExtL α i h0, arithMean_self]) hf
  have hfR : ∀ α i, (i α).1 = N - 1 →
      fSurfR α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c :=
    fun α i hN1 ↦ continuousInterface_flux_eq (Ja α · i) (JaR α · i)
      (fun l ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
      (u i) (u i) (uExtR α i) (hu0 i) (hvel i) (hvel i) (hvelExtR α i hN1)
      (by rw [hpExtR α i hN1, hp i, hphiExtR α i hN1, arithMean_self]) hf
  have hwb := dgsem3d_well_balanced_isothermal ω D Ja p₀ R T hp₀ hR hT hfs pState fPhys fBlock
    gBlockIso fSurfL fSurfR gSurfL gSurfR u phi hvel hrho hp
    hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2
    (fun _ _ _ ↦ rfl)
    (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoLog l d (u i) (u j) (phi i) (phi j))
    (fun _ _ _ ↦ rfl) hfL hfR hgL hgR idx
  exact ⟨hgL, hgR, hfL, hfR, hwb.1, hwb.2⟩

end Theorem54

/-! ### 3. Theorem 5.5: Isentropic Hydrostatic Well-Balancedness in 3D -/

section Theorem55

/-- **Theorem 5.5 (`section5.tex:249-262`, constant-potential-temperature hydrostatic
well-balancedness)**: on any 3D curvilinear grid satisfying `SatisfiesFreeStreamPreservation D Ja`
and for any closure variable `X` in `(ρ, ρu, ρv, ρw, X)`, a constant-`θ₀` state has zero RHS. -/
theorem dgsem3d_well_balanced_isentropic {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hp : ∀ idx, pState (u idx) = K * (u idx 0 * θ₀) ^ γ)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hfBlock0 : ∀ l : Fin 3, ∀ a b : Fin 5 → ℝ,
      (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) → fBlock l a b 0 = 0)
    (hfBlockMom : ∀ l d : Fin 3, ∀ a b : Fin 5 → ℝ,
      (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
      fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0)
    (hfBlock4 : ∀ l : Fin 3, ∀ a b : Fin 5 → ℝ,
      (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) → fBlock l a b 4 = 0)
    (hgBlock0 : ∀ l : Fin 3, ∀ i j : Fin 3 → Fin N, gBlock l i j 0 = 0)
    (hgBlockMom : ∀ l d : Fin 3, ∀ i j : Fin 3 → Fin N, gBlock l i j ⟨d.1 + 1, by omega⟩ =
        if d = l then Real.stolarskyDiffMean γ (u i 0) (u j 0) * jump (phi i) (phi j) else 0)
    (hgBlock4 : ∀ l : Fin 3, ∀ i j : Fin 3 → Fin N, gBlock l i j 4 = 0)
    (hfSurfL : ∀ α idx, (idx α).1 = 0 →
      fSurfL α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c)
    (hfSurfR : ∀ α idx, (idx α).1 = N - 1 →
      fSurfR α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0) (idx : Fin 3 → Fin N) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  have hvol := curvilinear_hydrostatic_vol_eq_zero D Ja hfs pState fBlock gBlock u hvel
    hfBlock0 hfBlock4 hgBlock0 (fun l d i j ↦ by
      rw [hfBlockMom l d (u i) (u j) (hvel i) (hvel j), hgBlockMom l d i j]
      split_ifs
      · exact isentropic_stolarsky_jump_phi_eq hγ hK hθ₀ (hrho_pos i) (hrho_pos j)
          (hp i) (hp j) (hhydro i) (hhydro j)
      · ring) hgBlock4 idx
  exact ⟨hvol, curvilinear_surface_eq_zero ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR
    u hfSurfL hfSurfR hgSurfL hgSurfR idx hvol⟩

/-- **Theorem 5.5 (3D TEC specialization, `section5.tex:249-262`)**. -/
theorem dgsem3d_well_balanced_isentropic_tec {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hrhotheta : ∀ idx, u idx 4 = u idx 0 * θ₀)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hfSurfL : ∀ α idx, (idx α).1 = 0 →
      fSurfL α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hfSurfR : ∀ α idx, (idx α).1 = N - 1 →
      fSurfR α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0) (idx : Fin 3 → Fin N) :
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let gBlock l i j := geopotentialBlockFlux3D rhoStol l (u i) (u j) (phi i) (phi j)
    curvilinearNonconsVolRHS3D D Ja (tecBlockFluxTheta3D K γ rhoStol) gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
        (tecBlockFluxTheta3D K γ rhoStol) gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoStol gBlock
  exact dgsem3d_well_balanced_isentropic ω D Ja K γ θ₀ ρ₀ phi₀ hγ hK hθ₀ hfs
    (pressureTheta3D K γ) (eulerFluxTheta3D K γ) (tecBlockFluxTheta3D K γ rhoStol)
    (fun l i j ↦ geopotentialBlockFlux3D rhoStol l (u i) (u j) (phi i) (phi j))
    fSurfL fSurfR gSurfL gSurfR u phi hvel hrho_pos
    (fun idx' ↦ by rw [pressureTheta3D_apply, hrhotheta idx']) hhydro
    (tec0 K γ rhoStol) (tecMom K γ rhoStol) (tec4 K γ rhoStol) (fun _ _ _ ↦ rfl)
    (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoStol l d (u i) (u j) (phi i) (phi j))
    (fun _ _ _ ↦ rfl) hfSurfL hfSurfR hgSurfL hgSurfR idx

/-- **Theorem 5.5 (3D ETEC specialization, `section5.tex:249-262`)**. -/
theorem dgsem3d_well_balanced_isentropic_etec {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hrhotheta : ∀ idx, u idx 4 = u idx 0 * θ₀)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hfSurfL : ∀ α idx, (idx α).1 = 0 →
      fSurfL α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hfSurfR : ∀ α idx, (idx α).1 = N - 1 →
      fSurfR α idx = fun c ↦ ∑ l : Fin 3, Ja α l idx * eulerFluxTheta3D K γ l (u idx) c)
    (hgSurfL : ∀ α idx, (idx α).1 = 0 → gSurfL α idx = 0)
    (hgSurfR : ∀ α idx, (idx α).1 = N - 1 → gSurfR α idx = 0) (idx : Fin 3 → Fin N) :
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let gBlock l i j := geopotentialBlockFlux3D rhoStol l (u i) (u j) (phi i) (phi j)
    curvilinearNonconsVolRHS3D D Ja (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
        (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) gBlock fSurfL fSurfR gSurfL gSurfR u idx =
          0 := by
  intro rhoStol gBlock
  exact dgsem3d_well_balanced_isentropic ω D Ja K γ θ₀ ρ₀ phi₀ hγ hK hθ₀ hfs
    (pressureTheta3D K γ) (eulerFluxTheta3D K γ) (tecBlockFluxTheta3D K γ (etecRhoMean3D γ))
    (fun l i j ↦ geopotentialBlockFlux3D rhoStol l (u i) (u j) (phi i) (phi j))
    fSurfL fSurfR gSurfL gSurfR u phi
    hvel hrho_pos (fun idx' ↦ by rw [pressureTheta3D_apply, hrhotheta idx']) hhydro
    (tec0 K γ (etecRhoMean3D γ)) (tecMom K γ (etecRhoMean3D γ)) (tec4 K γ (etecRhoMean3D γ))
    (fun _ _ _ ↦ rfl) (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoStol l d (u i) (u j) (phi i)
      (phi j)) (fun _ _ _ ↦ rfl) hfSurfL hfSurfR hgSurfL hgSurfR idx

private lemma isentropic_twoPoint_core {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaL JaR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaL : ∀ α l idx, (idx α).1 = 0 → JaL α l idx = Ja α l idx)
    (hJaR : ∀ α l idx, (idx α).1 = N - 1 → JaR α l idx = Ja α l idx)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoStol : ∀ a b, rhoStol a b = Real.stolarskyDiffMean γ (a 0) (b 0))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hp : ∀ idx, pState (u idx) = K * (u idx 0 * θ₀) ^ γ)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL_pos : ∀ α idx, (idx α).1 = 0 → 0 < uExtL α idx 0)
    (hpExtL : ∀ α idx, (idx α).1 = 0 → pState (uExtL α idx) = K * (uExtL α idx 0 * θ₀) ^ γ)
    (hhydroExtL : ∀ α i, (i α).1 = 0 → ((uExtL α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtL α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR_pos : ∀ α idx, (idx α).1 = N - 1 → 0 < uExtR α idx 0)
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 → pState (uExtR α idx) = K * (uExtR α idx 0 * θ₀) ^ γ)
    (hhydroExtR : ∀ α i, (i α).1 = N - 1 → ((uExtR α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtR α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hfPhys0 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0)
    (hfPhysMom : ∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
      fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0)
    (hfPhys4 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0)
    (hfBlock0 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 0 = 0)
    (hfBlockMom : ∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
      fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0)
    (hfBlock4 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 4 = 0)
    (hgBlock : ∀ l i j, gBlock l i j =
      geopotentialBlockFlux3D rhoStol l (u i) (u j) (phi i) (phi j))
    (hfSurfL : ∀ α i c, fSurfL α i c = ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c)
    (hfSurfR : ∀ α i c, fSurfR α i c = ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c)
    (hgSurfL : ∀ α i c, gSurfL α i c =
      ∑ l : Fin 3, JaL α l i * geopotentialBlockFlux3D rhoStol l (u i) (uExtL α i)
        (phi i) (phiExtL α i) c)
    (hgSurfR : ∀ α i c, gSurfR α i c =
      ∑ l : Fin 3, JaR α l i * geopotentialBlockFlux3D rhoStol l (u i) (uExtR α i)
        (phi i) (phiExtR α i) c)
    (idx : Fin 3 → Fin N) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  have hvol : curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 :=
    curvilinear_hydrostatic_vol_eq_zero D Ja hfs pState fBlock gBlock u hvel hfBlock0 hfBlock4
      (fun l i j ↦ by rw [hgBlock l i j, geopotentialBlockFlux3D_zero])
      (fun l d i j ↦ by
        rw [hfBlockMom l d (u i) (u j) (hvel i) (hvel j), hgBlock l i j,
          geopotentialBlockFlux3D_mom rhoStol l d (u i) (u j) (phi i) (phi j), hrhoStol]
        by_cases hdl : d = l <;> simp only [hdl, ↓reduceIte]
        · exact isentropic_stolarsky_jump_phi_eq hγ hK hθ₀ (hrho_pos i) (hrho_pos j)
            (hp i) (hp j) (hhydro i) (hhydro j)
        · ring)
      (fun l i j ↦ by rw [hgBlock l i j, geopotentialBlockFlux3D_four]) idx
  refine ⟨hvol, curvilinear_surface_twoPoint_eq_zero ω D Ja JaL JaR hJaL hJaR
    pState fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR rhoStol u phi uExtL uExtR phiExtL
    phiExtR hrho_pos hvel hvelExtL hvelExtR ⟨hfPhys0, hfPhysMom, hfPhys4, hfBlock0, hfBlockMom,
    hfBlock4⟩ hfSurfL hfSurfR hgSurfL hgSurfR
    (fun α i h0 ↦ by
      rw [hrhoStol]
      exact isentropic_stolarsky_jump_phi_eq hγ hK hθ₀ (hrho_pos i) (hrhoExtL_pos α i h0)
        (hp i) (hpExtL α i h0) (hhydro i) (hhydroExtL α i h0))
    (fun α i hN1 ↦ by
      rw [hrhoStol]
      exact isentropic_stolarsky_jump_phi_eq hγ hK hθ₀ (hrho_pos i) (hrhoExtR_pos α i hN1)
        (hp i) (hpExtR α i hN1) (hhydro i) (hhydroExtR α i hN1)) idx hvol⟩

/-- **Theorem 5.5 (two-point exterior-state boundary fluxes)**: for any 3D curvilinear grid
satisfying `SatisfiesFreeStreamPreservation D Ja`, continuous face metrics `JaExtL = Ja` on
`(idx α).1 = 0` and `JaExtR = Ja` on `(idx α).1 = N - 1`, and exterior constant-`θ₀` hydrostatic
states `(uExtL, phiExtL)` and `(uExtR, phiExtR)`, the full semi-discrete residual with two-point
surface fluxes `fSurfL`, `fSurfR`, `gSurfL`, `gSurfR` vanishes identically even when
`phiExtL ≠ phi` or `phiExtR ≠ phi`. -/
theorem dgsem3d_well_balanced_isentropic_twoPoint {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hp : ∀ idx, pState (u idx) = K * (u idx 0 * θ₀) ^ γ)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL_pos : ∀ α idx, (idx α).1 = 0 → 0 < uExtL α idx 0)
    (hpExtL : ∀ α idx, (idx α).1 = 0 → pState (uExtL α idx) = K * (uExtL α idx 0 * θ₀) ^ γ)
    (hhydroExtL : ∀ α i, (i α).1 = 0 → ((uExtL α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtL α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR_pos : ∀ α idx, (idx α).1 = N - 1 → 0 < uExtR α idx 0)
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 → pState (uExtR α idx) = K * (uExtR α idx 0 * θ₀) ^ γ)
    (hhydroExtR : ∀ α i, (i α).1 = N - 1 → ((uExtR α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtR α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hfPhys0 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 0 = 0)
    (hfPhysMom : ∀ l d a, 0 < a 0 → (∀ k, velocityComp3D a k = 0) →
      fPhys l a ⟨d.1 + 1, by omega⟩ = if d = l then pState a else 0)
    (hfPhys4 : ∀ l a, 0 < a 0 → (∀ d, velocityComp3D a d = 0) → fPhys l a 4 = 0)
    (hfBlock0 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 0 = 0)
    (hfBlockMom : ∀ l d a b, (∀ k, velocityComp3D a k = 0) → (∀ k, velocityComp3D b k = 0) →
      fBlock l a b ⟨d.1 + 1, by omega⟩ = if d = l then arithMean (pState a) (pState b) else 0)
    (hfBlock4 : ∀ l a b, (∀ d, velocityComp3D a d = 0) → (∀ d, velocityComp3D b d = 0) →
      fBlock l a b 4 = 0) (idx : Fin 3 → Fin N) :
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let gIsen := geopotentialBlockFlux3D rhoStol
    let gBlock l i j := gIsen l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * gIsen l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * gIsen l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoStol JaL JaR gIsen gBlock fSurfL fSurfR gSurfL gSurfR
  exact isentropic_twoPoint_core ω D Ja JaL JaR K γ θ₀ ρ₀ phi₀ hγ hK hθ₀ hfs
    (fun α l i h0 ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
    (fun α l i hN1 ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
    pState fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR rhoStol (fun _ _ ↦ rfl) u phi uExtL
    uExtR phiExtL phiExtR hvel hrho_pos hp hhydro hvelExtL hrhoExtL_pos hpExtL hhydroExtL hvelExtR
    hrhoExtR_pos hpExtR hhydroExtR hfPhys0 hfPhysMom hfPhys4 hfBlock0 hfBlockMom hfBlock4
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx

/-- **Theorem 5.5 (3D TEC specialization with two-point boundary fluxes)**. -/
theorem dgsem3d_well_balanced_isentropic_tec_twoPoint {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hrhotheta : ∀ idx, u idx 4 = u idx 0 * θ₀)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL_pos : ∀ α idx, (idx α).1 = 0 → 0 < uExtL α idx 0)
    (hrhothetaExtL : ∀ α idx, (idx α).1 = 0 → uExtL α idx 4 = uExtL α idx 0 * θ₀)
    (hhydroExtL : ∀ α i, (i α).1 = 0 → ((uExtL α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtL α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR_pos : ∀ α idx, (idx α).1 = N - 1 → 0 < uExtR α idx 0)
    (hrhothetaExtR : ∀ α idx, (idx α).1 = N - 1 → uExtR α idx 4 = uExtR α idx 0 * θ₀)
    (hhydroExtR : ∀ α i, (i α).1 = N - 1 → ((uExtR α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtR α i - phi₀) / (K * γ * θ₀ ^ γ))
    (idx : Fin 3 → Fin N) :
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let g := geopotentialBlockFlux3D rhoStol; let fStol := tecBlockFluxTheta3D K γ rhoStol
    let gBlock l i j := g l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fStol l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fStol l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * g l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * g l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    curvilinearNonconsVolRHS3D D Ja fStol gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fStol gBlock
        fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoStol JaL JaR _g _fStol gBlock fSurfL fSurfR gSurfL gSurfR
  exact isentropic_twoPoint_core ω D Ja JaL JaR K γ θ₀ ρ₀ phi₀ hγ hK hθ₀ hfs
    (fun α l i h0 ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
    (fun α l i hN1 ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
    (pressureTheta3D K γ) (eulerFluxTheta3D K γ) (tecBlockFluxTheta3D K γ rhoStol) gBlock
    fSurfL fSurfR gSurfL gSurfR rhoStol (fun _ _ ↦ rfl) u phi uExtL uExtR phiExtL phiExtR
    hvel hrho_pos (fun idx' ↦ by rw [pressureTheta3D_apply, hrhotheta idx']) hhydro hvelExtL
    hrhoExtL_pos (fun α idx' h0 ↦ by rw [pressureTheta3D_apply, hrhothetaExtL α idx' h0])
    hhydroExtL hvelExtR hrhoExtR_pos
    (fun α idx' hN1 ↦ by rw [pressureTheta3D_apply, hrhothetaExtR α idx' hN1]) hhydroExtR
    (euler0 K γ) (eulerMom K γ) (euler4 K γ) (tec0 K γ rhoStol) (tecMom K γ rhoStol)
    (tec4 K γ rhoStol) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx

/-- **Theorem 5.5 (3D ETEC specialization with two-point boundary fluxes)**. -/
theorem dgsem3d_well_balanced_isentropic_etec_twoPoint {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hrhotheta : ∀ idx, u idx 4 = u idx 0 * θ₀)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL_pos : ∀ α idx, (idx α).1 = 0 → 0 < uExtL α idx 0)
    (hrhothetaExtL : ∀ α idx, (idx α).1 = 0 → uExtL α idx 4 = uExtL α idx 0 * θ₀)
    (hhydroExtL : ∀ α i, (i α).1 = 0 → ((uExtL α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtL α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR_pos : ∀ α idx, (idx α).1 = N - 1 → 0 < uExtR α idx 0)
    (hrhothetaExtR : ∀ α idx, (idx α).1 = N - 1 → uExtR α idx 4 = uExtR α idx 0 * θ₀)
    (hhydroExtR : ∀ α i, (i α).1 = N - 1 → ((uExtR α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtR α i - phi₀) / (K * γ * θ₀ ^ γ))
    (idx : Fin 3 → Fin N) :
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let g := geopotentialBlockFlux3D rhoStol
    let fETEC := tecBlockFluxTheta3D K γ (etecRhoMean3D γ)
    let gBlock l i j := g l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fETEC l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fETEC l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * g l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * g l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    curvilinearNonconsVolRHS3D D Ja fETEC gBlock u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ) fETEC gBlock
        fSurfL fSurfR gSurfL gSurfR u idx = 0 := by
  intro rhoStol JaL JaR g fETEC gBlock fSurfL fSurfR gSurfL gSurfR
  exact isentropic_twoPoint_core ω D Ja JaL JaR K γ θ₀ ρ₀ phi₀ hγ hK hθ₀ hfs
    (fun α l i h0 ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
    (fun α l i hN1 ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
    (pressureTheta3D K γ) (eulerFluxTheta3D K γ) fETEC gBlock fSurfL fSurfR gSurfL gSurfR rhoStol
    (fun _ _ ↦ rfl) u phi uExtL uExtR phiExtL phiExtR hvel hrho_pos
    (fun idx' ↦ by rw [pressureTheta3D_apply, hrhotheta idx']) hhydro hvelExtL hrhoExtL_pos
    (fun α idx' h0 ↦ by rw [pressureTheta3D_apply, hrhothetaExtL α idx' h0]) hhydroExtL hvelExtR
    hrhoExtR_pos (fun α idx' hN1 ↦ by rw [pressureTheta3D_apply, hrhothetaExtR α idx' hN1])
    hhydroExtR (euler0 K γ) (eulerMom K γ) (euler4 K γ) (tec0 K γ (etecRhoMean3D γ))
    (tecMom K γ (etecRhoMean3D γ)) (tec4 K γ (etecRhoMean3D γ)) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) idx

/-- **Theorem 5.5 (continuous interface specialization)**: when `phiExtL = phi` on `(idx α).1 = 0`
and `phiExtR = phi` on `(idx α).1 = N - 1`, the two-point boundary non-conservative fluxes vanish,
the two-point conservative surface fluxes reduce to the physical flux, and the full residual
vanishes identically. -/
theorem dgsem3d_well_balanced_isentropic_continuousInterface {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja JaExtL JaExtR : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (K γ θ₀ ρ₀ phi₀ : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hfs : SatisfiesFreeStreamPreservation D Ja)
    (hJaExtL : ∀ α l idx, (idx α).1 = 0 → JaExtL α l idx = Ja α l idx)
    (hJaExtR : ∀ α l idx, (idx α).1 = N - 1 → JaExtR α l idx = Ja α l idx)
    (pState : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : (Fin 3 → Fin N) → ℝ)
    (uExtL uExtR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (phiExtL phiExtR : Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hphiExtL : ∀ α idx, (idx α).1 = 0 → phiExtL α idx = phi idx)
    (hphiExtR : ∀ α idx, (idx α).1 = N - 1 → phiExtR α idx = phi idx)
    (hvel : ∀ idx (l : Fin 3), velocityComp3D (u idx) l = 0)
    (hrho_pos : ∀ idx, 0 < u idx 0) (hp : ∀ idx, pState (u idx) = K * (u idx 0 * θ₀) ^ γ)
    (hhydro : ∀ idx,
      ((u idx 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi idx - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtL : ∀ α idx, (idx α).1 = 0 → ∀ l : Fin 3, velocityComp3D (uExtL α idx) l = 0)
    (hrhoExtL_pos : ∀ α idx, (idx α).1 = 0 → 0 < uExtL α idx 0)
    (hpExtL : ∀ α idx, (idx α).1 = 0 → pState (uExtL α idx) = K * (uExtL α idx 0 * θ₀) ^ γ)
    (hhydroExtL : ∀ α i, (i α).1 = 0 → ((uExtL α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtL α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelExtR : ∀ α idx, (idx α).1 = N - 1 → ∀ l : Fin 3, velocityComp3D (uExtR α idx) l = 0)
    (hrhoExtR_pos : ∀ α idx, (idx α).1 = N - 1 → 0 < uExtR α idx 0)
    (hpExtR : ∀ α idx, (idx α).1 = N - 1 → pState (uExtR α idx) = K * (uExtR α idx 0 * θ₀) ^ γ)
    (hhydroExtR : ∀ α i, (i α).1 = N - 1 → ((uExtR α i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
      -(phiExtR α i - phi₀) / (K * γ * θ₀ ^ γ))
    (hf : IsAtRestFluxPair3D pState fPhys fBlock) (idx : Fin 3 → Fin N) :
    let rhoStol : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let JaL α l i := arithMean (JaExtL α l i) (Ja α l i)
    let JaR α l i := arithMean (Ja α l i) (JaExtR α l i)
    let gIsen := geopotentialBlockFlux3D rhoStol
    let gBlockIsen l i j := gIsen l (u i) (u j) (phi i) (phi j)
    let fSurfL α i c := ∑ l : Fin 3, JaL α l i * fBlock l (uExtL α i) (u i) c
    let fSurfR α i c := ∑ l : Fin 3, JaR α l i * fBlock l (u i) (uExtR α i) c
    let gSurfL α i c := ∑ l : Fin 3, JaL α l i * gIsen l (u i) (uExtL α i) (phi i) (phiExtL α i) c
    let gSurfR α i c := ∑ l : Fin 3, JaR α l i * gIsen l (u i) (uExtR α i) (phi i) (phiExtR α i) c
    (∀ α idx', (idx' α).1 = 0 → gSurfL α idx' = 0) ∧
      (∀ α idx', (idx' α).1 = N - 1 → gSurfR α idx' = 0) ∧
      (∀ α i, (i α).1 = 0 → fSurfL α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c) ∧
      (∀ α i, (i α).1 = N - 1 → fSurfR α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c) ∧
      curvilinearNonconsVolRHS3D D Ja fBlock gBlockIsen u idx = 0 ∧
      curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlockIsen fSurfL fSurfR gSurfL gSurfR u idx =
        0 := by
  intro rhoStol JaL JaR gIsen gBlockIsen fSurfL fSurfR gSurfL gSurfR
  have hgL : ∀ α idx', (idx' α).1 = 0 → gSurfL α idx' = 0 :=
    fun α i h0 ↦ continuousInterface_geopotential_eq_zero (JaL α · i) rhoStol
      (u i) (uExtL α i) (hphiExtL α i h0)
  have hgR : ∀ α idx', (idx' α).1 = N - 1 → gSurfR α idx' = 0 :=
    fun α i hN1 ↦ continuousInterface_geopotential_eq_zero (JaR α · i) rhoStol
      (u i) (uExtR α i) (hphiExtR α i hN1)
  have hfL : ∀ α i, (i α).1 = 0 →
      fSurfL α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c :=
    fun α i h0 ↦ continuousInterface_flux_eq (Ja α · i) (JaL α · i)
      (fun l ↦ by simp only [JaL, hJaExtL α l i h0, arithMean_self])
      (u i) (uExtL α i) (u i) (hrho_pos i) (hvel i) (hvelExtL α i h0) (hvel i)
      (by rw [hpExtL α i h0, hp i, isentropic_density_eq_of_phi_eq hγ
        (hrhoExtL_pos α i h0) (hrho_pos i) (hphiExtL α i h0) (hhydroExtL α i h0) (hhydro i),
        arithMean_self]) hf
  have hfR : ∀ α i, (i α).1 = N - 1 →
      fSurfR α i = fun c ↦ ∑ l : Fin 3, Ja α l i * fPhys l (u i) c :=
    fun α i hN1 ↦ continuousInterface_flux_eq (Ja α · i) (JaR α · i)
      (fun l ↦ by simp only [JaR, hJaExtR α l i hN1, arithMean_self])
      (u i) (u i) (uExtR α i) (hrho_pos i) (hvel i) (hvel i) (hvelExtR α i hN1)
      (by rw [hpExtR α i hN1, hp i, isentropic_density_eq_of_phi_eq hγ
        (hrhoExtR_pos α i hN1) (hrho_pos i) (hphiExtR α i hN1) (hhydroExtR α i hN1) (hhydro i),
        arithMean_self]) hf
  have hwb := dgsem3d_well_balanced_isentropic ω D Ja K γ θ₀ ρ₀ phi₀ hγ hK hθ₀ hfs pState
    fPhys fBlock gBlockIsen fSurfL fSurfR gSurfL gSurfR u phi hvel hrho_pos hp hhydro
    hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2 (fun _ _ _ ↦ rfl)
    (fun l d i j ↦ geopotentialBlockFlux3D_mom rhoStol l d (u i) (u j) (phi i) (phi j))
    (fun _ _ _ ↦ rfl) hfL hfR hgL hgR idx
  exact ⟨hgL, hgR, hfL, hfR, hwb.1, hwb.2⟩

end Theorem55

end Papers.arxiv_2509_10311
