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

public import Papers.arxiv_2509_10311.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Source Discrepancy Counterexamples for `arXiv:2509.10311`

Compiling genuine-carrier counterexamples on `admissibleSet1D` and direct negated universal
refutations for statement discrepancies and regularity hypotheses in
`section2.tex` (`\label{TECconstantvp}`, Lemma 2.8 at `section2.tex:130-167`, `\label{lemma58}` /
`\label{tecformv}`, and Corollary 2.12),
`section3.tex` (`section3.tex:47, 52, 72, 209, 255`), and
`section4.tex` (`\label{DGSEM1D}` at
`section4.tex:40-41, 152-153`), as documented in `Papers/arxiv_2509_10311/README.md`
(`## Formalization Notes`).

## Main declarations

- `counterexample_lemma2_5_not_kep_at_const_pv`, `refuted_lemma2_5_const_pv_not_always_kep`:
  a consistent, symmetric two-point flux that violates `IsKEPFlux` at constant `(p, v)` and
  direct negation of Lemma 2.5's unguarded universal KEP claim.
- `counterexample_lemma2_7_ec_kep_not_logMean`, `refuted_lemma2_7_ec_kep_not_logMean`: the
  consistent, symmetric arithmetic-mean EC flux (`ecFlux1D`) satisfies `IsECFlux` and `IsKEPFlux`
  yet violates `f^{num}_ρ = ⦃ρ⦄_{log} v` at constant `(p, v)`, and direct negation of Lemma 2.7's
  `"or KEP"` claim.
- `nonKEPPerturbedFlux1D`, `counterexample_lemma2_8_lemma2_10_requires_kep`,
  `geomPressECFlux1D`, and `counterexample_lemma2_8_geom_pressure_not_arith`: continuous,
  consistent, symmetric counterexamples on `admissibleSet1D` showing that the statements of
  Lemma 2.8 (`section2.tex:130-141`) and Lemma 2.10 (`\label{lemma58}`, `section2.tex:199-213`)
  omit `IsKEPFlux` and diagonal continuity while Lemma 2.8's proof explicitly adopts
  `φ₁ = ⦃p⦄` from KEP (`section2.tex:162`), which is genuinely necessary for
  `f^{num}_{ρv} = f^{num}_ρ v + ⦃p⦄`.
- `nonContConstVFlux` and `counterexample_discontinuous_const_v_ne_etec`: a consistent, symmetric
  flux on `admissibleSet1D` that satisfies `IsECFlux`, `IsTECFlux`, `IsKEPFlux`, and `IsPEPFlux`
  yet differs from `etecFlux1D 1 2` on constant-velocity states sharing `θ_L = θ_R` when
  continuity on the diagonal `θ_L = θ_R` is omitted.
- `counterexample_lemma2_10_stolarsky_rho_vs_rhotheta`,
  `refuted_lemma2_10_stolarsky_rho_eq`: separation witness and direct refutation of the literal
  `⦃ρ⦄_γ v` index in `section2.tex:205, 207`.
- `counterexample_lemma2_11_stolarsky_vs_logMean`,
  `refuted_lemma2_11_stolarsky_rho_eq`, `counterexample_lemma2_11_extra_vel_chi_not_kep`:
  separation witness and direct refutations of the literal `⦃ρ⦄_γ ⦃v⦄` leading term in
  `section2.tex:248-250, 260` and the double-counted `+ ⦃v⦄ χ` momentum
  flux in the Lemma 2.11 statement (`section2.tex:249`; `v4` fixed `section2.tex:261, 267`).
- `counterexample_corollary2_12_gamma_gt_two`, `refuted_corollary2_12_gamma_gt_two`,
  `counterexample_corollary2_12_fv_positivity_gamma_gt_two`,
  `refuted_corollary2_12_fv_positivity_gamma_gt_two`: failure of `⦃a⦄_γ ≤ ⦃a⦄` and direct
  statement-level finite-volume positivity refutation when `γ > 2`.
- `counterexample_section3_positive_source_sign`: isothermal hydrostatic witness separating the
  `+⦃ρ⦄_{log} ⟦φ⟧` and `-⦃ρ⦄_{log} ⟦φ⟧` source conventions in `section3.tex`.
- `counterexample_section4_dgsem1d_vol_sign`: exact identification of `section4.tex:152-153`
  with `nonconsFluxDiffRHS` and GLL `P = 2` isothermal hydrostatic separation from the flipped
  volume non-conservative sign `+∑_j Q_{ij} g^{vol}_{(i,j)}` in `section4.tex:40-41`.

## Source correspondence

- `section2.tex` (`\label{TECconstantvp}` L84–94,
  `\label{Lemma55}` L107–127, Lemma 2.8 L130–167, `\label{theorem1}` L70–75,
  `\label{lemma58}` / `\label{tecformv}` L199–235, Lemma 2.11 / `\label{ETECperturbed}` L243–267
  [L248–250, L260 `⦃ρ⦄_γ ⦃v⦄`, L249 `+ ⦃v⦄ χ`; `v4` fixed L261, L267], and Corollary 2.12
  L287–311).
- `section3.tex` (`\label{FVmethod1Dsource}` L47–52,
  `\label{lemmathetatpec}` L72, `\label{nonconservativeT}` L209, L229, and L255).
- `section4.tex` (`\label{DGSEM1D}` L40–41 and L152–153).

## Formalization notes

See `Papers/arxiv_2509_10311/README.md` (`## Formalization Notes`) for full narrative explanations.
-/

@[expose] public section

namespace Papers.arxiv_2509_10311

open scoped Topology

private lemma continuousAt_stolarskyDiffMean_right {γ a b : ℝ}
    (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun x : ℝ ↦ Real.stolarskyDiffMean γ a x) b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [ContinuousAt, Real.stolarskyDiffMean_self hγ ha.le]
    have hle : (fun x : ℝ ↦ min a x) ≤ᶠ[𝓝 a] fun x ↦ Real.stolarskyDiffMean γ a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.min_le_stolarskyDiffMean hγ ha.le hx.le
    have hge : (fun x : ℝ ↦ Real.stolarskyDiffMean γ a x) ≤ᶠ[𝓝 a] fun x ↦ max a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.stolarskyDiffMean_le_max hγ ha.le hx.le
    have hmin : Filter.Tendsto (fun x : ℝ ↦ min a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).min continuous_id).tendsto a
    have hmax : Filter.Tendsto (fun x : ℝ ↦ max a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).max continuous_id).tendsto a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax hle hge
  · have hden_ne : a ^ (γ - 1) - b ^ (γ - 1) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hab ((Real.rpow_left_inj ha.le hb.le (by linarith)).mp h))
    have hcont : ContinuousAt
        (fun x : ℝ ↦ ((γ - 1) / γ) * ((a ^ γ - x ^ γ) / (a ^ (γ - 1) - x ^ (γ - 1)))) b := by
      refine continuousAt_const.mul ((continuousAt_const.sub
        (continuousAt_id.rpow_const (Or.inl hb.ne'))).div
        (continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl hb.ne'))) hden_ne)
    refine hcont.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hb, isOpen_ne.mem_nhds hab.symm] with x hx hxa
    exact (Real.stolarskyDiffMean_of_ne hγ ha.le hx.le (Ne.symm hxa)).symm

private lemma continuousAt_logarithmicMean_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun x : ℝ ↦ Real.logarithmicMean a x) b := by
  have hcont : ContinuousAt (Function.uncurry Real.logarithmicMean) (a, b) :=
    Real.continuousOn_logarithmicMean.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha, hb⟩)
  exact hcont.comp (continuousAt_const.prodMk continuousAt_id)

private lemma logarithmicMean_one_two_ne_three_halves :
    Real.logarithmicMean 1 2 ≠ 3 / 2 := by
  have hlt :=
    Real.logarithmicMean_lt_stolarskyDiffMean (b := 2) (by norm_num : (1 : ℝ) < 2) zero_le_one
      (by norm_num) (by norm_num)
  rw [Real.stolarskyDiffMean_two zero_le_one (by norm_num)] at hlt
  linarith

/-- Consistent, symmetric two-point flux used to test Lemma 2.5:
uses logarithmic density flux `⦃ρ⦄_{log} ⦃v⦄` and arithmetic-mean momentum flux
`⦃ρ v²⦄ + ⦃p⦄`. -/
noncomputable def nonKEPConstPVFlux (K γ : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR),
    arithMean ((uL 1) ^ 2 / uL 0) ((uR 1) ^ 2 / uR 0) +
      arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
    arithMean (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)]

/-- Counterexample to the KEP clause of Lemma 2.5 (`\label{TECconstantvp}`, `section2.tex:86`):
`nonKEPConstPVFlux 1 2` is consistent and symmetric on `admissibleSet1D`, and states
`uL = (1, 1, 1)` and `uR = (2, 2, 1)` share `p = 1` and `v = 1`, yet KEP fails at `(uL, uR)` and
hence `¬ IsKEPFlux 1 2 (nonKEPConstPVFlux 1 2)`. -/
theorem counterexample_lemma2_5_not_kep_at_const_pv :
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![2, 2, 1]
    (∀ u ∈ admissibleSet1D, nonKEPConstPVFlux 1 2 u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D,
        nonKEPConstPVFlux 1 2 u₁ u₂ = nonKEPConstPVFlux 1 2 u₂ u₁) ∧
      uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      pressureTheta1D 1 2 uL = pressureTheta1D 1 2 uR ∧
      velocity1D uL = velocity1D uR ∧
      nonKEPConstPVFlux 1 2 uL uR 1 ≠
        arithMean (velocity1D uL) (velocity1D uR) * nonKEPConstPVFlux 1 2 uL uR 0 +
          arithMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR) ∧
      ¬ IsKEPFlux 1 2 (nonKEPConstPVFlux 1 2) := by
  dsimp only
  have huL : (![1, 1, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have huR : (![2, 2, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have hpt :
      nonKEPConstPVFlux 1 2 ![1, 1, 1] ![2, 2, 1] 1 ≠
        arithMean (velocity1D ![1, 1, 1]) (velocity1D ![2, 2, 1]) *
            nonKEPConstPVFlux 1 2 ![1, 1, 1] ![2, 2, 1] 0 +
          arithMean (pressureTheta1D 1 2 ![1, 1, 1]) (pressureTheta1D 1 2 ![2, 2, 1]) := by
    intro h
    simp only [nonKEPConstPVFlux, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      velocity1D_apply, pressureTheta1D_apply, arithMean_apply] at h
    norm_num at h
    apply logarithmicMean_one_two_ne_three_halves
    linarith
  refine ⟨?_, ?_, huL, huR, ?_, ?_, hpt, fun hkep ↦ hpt (hkep _ huL _ huR)⟩
  · intro u hu
    ext i; fin_cases i <;> dsimp [nonKEPConstPVFlux]
    · rw [Real.logarithmicMean_self hu.1.le]
      field_simp [hu.1.ne']
      ring
    · ring
    · ring
  · intro u₁ _ u₂ _
    ext i; fin_cases i <;> dsimp [nonKEPConstPVFlux]
    · rw [Real.logarithmicMean_comm]
      ring
    · ring
    · ring
  · simp [pressureTheta1D_apply]
  · simp [velocity1D_apply]

/-- Counterexample to the `"or KEP"` disjunct of Lemma 2.7 (`\label{Lemma55}`, `section2.tex:109`):
the EC flux `ecFlux1D 1 2` with arithmetic density mean `⦃ρ⦄ ⦃v⦄` is consistent, symmetric,
`IsECFlux`, and `IsKEPFlux` on `admissibleSet1D`, yet at constant `p = 1, v = 1`
(`uL = (1, 1, 1)`, `uR = (2, 2, 1)`), its density flux equals `3 / 2 ≠ ⦃ρ⦄_{log} v`. -/
theorem counterexample_lemma2_7_ec_kep_not_logMean :
    let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun a b ↦ arithMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)
    let fNum := ecFlux1D 1 2 fRho
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![2, 2, 1]
    (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D, fNum u₁ u₂ = fNum u₂ u₁) ∧
      IsECFlux fNum ∧ IsKEPFlux 1 2 fNum ∧
      uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      pressureTheta1D 1 2 uL = pressureTheta1D 1 2 uR ∧
      velocity1D uL = velocity1D uR ∧
      fNum uL uR 0 ≠ Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hpos : 0 < u 0 / u 2 := div_pos hu.1 hu.2
    ext i; fin_cases i
    · simp [ecFlux1D_zero, velocity1D_apply, mul_div_cancel₀ _ hu.1.ne']
    · simp [ecFlux1D_one, velocity1D_apply, mul_div_cancel₀ _ hu.1.ne', sq]; ring
    · simp only [Fin.reduceFinMk, ecFlux1D_two, eulerFluxTheta1D_two, arithMean_self,
        Real.logarithmicMean_self hpos.le, velocity1D_apply]
      field_simp [hu.1.ne', hu.2.ne']
  · intro u₁ _ u₂ _
    ext i; fin_cases i
    · change ecFlux1D 1 2 _ u₁ u₂ 0 = ecFlux1D 1 2 _ u₂ u₁ 0
      simp only [ecFlux1D_zero, arithMean_apply]; ring
    · change ecFlux1D 1 2 _ u₁ u₂ 1 = ecFlux1D 1 2 _ u₂ u₁ 1
      simp only [ecFlux1D_one, arithMean_apply]; ring
    · change ecFlux1D 1 2 _ u₁ u₂ 2 = ecFlux1D 1 2 _ u₂ u₁ 2
      simp only [ecFlux1D_two, arithMean_apply]
      rw [Real.logarithmicMean_comm (u₁ 0 / u₁ 2)]
      ring
  · intro a ha b hb
    simp only [ecFlux1D_zero, ecFlux1D_two, jump_apply]
    have ha_pos : 0 < a 0 / a 2 := div_pos ha.1 ha.2
    have hb_pos : 0 < b 0 / b 2 := div_pos hb.1 hb.2
    have hlm_pos : 0 < Real.logarithmicMean (a 0 / a 2) (b 0 / b 2) :=
      Real.logarithmicMean_pos ha_pos hb_pos
    have hlm := Real.logarithmicMean_mul_sub_log ha_pos hb_pos
    field_simp [hlm_pos.ne']
    have h1 : (Real.log (b 0 / b 2) - Real.log (a 0 / a 2)) *
        Real.logarithmicMean (a 0 / a 2) (b 0 / b 2) = -(a 0 / a 2 - b 0 / b 2) := by
      calc (Real.log (b 0 / b 2) - Real.log (a 0 / a 2)) *
            Real.logarithmicMean (a 0 / a 2) (b 0 / b 2)
        _ = -(Real.logarithmicMean (a 0 / a 2) (b 0 / b 2) *
            (Real.log (a 0 / a 2) - Real.log (b 0 / b 2))) := by ring
        _ = -(a 0 / a 2 - b 0 / b 2) := by rw [hlm]
    rw [h1]
    ring
  · intro a _ b _
    simp only [ecFlux1D_zero, ecFlux1D_one, mul_comm]
  · simp [admissibleSet1D_def]
  · simp [admissibleSet1D_def]
  · simp [pressureTheta1D_apply]
  · simp [velocity1D_apply]
  · simp only [ecFlux1D_zero, Matrix.cons_val_zero, Matrix.cons_val_one, velocity1D_apply,
      arithMean_apply]
    norm_num
    exact logarithmicMean_one_two_ne_three_halves.symm

/-- Perturbed ETEC two-point flux (`K = 1`, `γ = 2`) used to test Lemma 2.8
(`section2.tex:130-167`) and Lemma 2.10 (`\label{lemma58}`, `section2.tex:199-235`):
adds `(Δ0, Δ1, Δ2)` to `etecFlux1D 1 2 uL uR`, preserving consistency, symmetry, `IsECFlux`,
`IsTECFlux 1 2`, `IsPEPFlux 1 2`, and continuity on `admissibleSet1D` while violating `IsKEPFlux`
whenever `p_L ≠ p_R`. -/
noncomputable def nonKEPPerturbedFlux1D (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let Δ2 : ℝ :=
    -(1 / 2 : ℝ) * (velocity1D uR - velocity1D uL) * (uL 2 + uR 2) ^ 2 * (uR 2 - uL 2)
  let Δ0 : ℝ := Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * Δ2
  let Δ1 : ℝ :=
    arithMean (velocity1D uL) (velocity1D uR) * Δ0 +
      (pressureTheta1D 1 2 uL - pressureTheta1D 1 2 uR) ^ 2
  etecFlux1D 1 2 uL uR + ![Δ0, Δ1, Δ2]

theorem nonKEPPerturbedFlux1D_def (uL uR : Fin 3 → ℝ) :
    nonKEPPerturbedFlux1D uL uR =
      let Δ2 : ℝ :=
        -(1 / 2 : ℝ) * (velocity1D uR - velocity1D uL) * (uL 2 + uR 2) ^ 2 * (uR 2 - uL 2)
      let Δ0 : ℝ := Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * Δ2
      let Δ1 : ℝ :=
        arithMean (velocity1D uL) (velocity1D uR) * Δ0 +
          (pressureTheta1D 1 2 uL - pressureTheta1D 1 2 uR) ^ 2
      etecFlux1D 1 2 uL uR + ![Δ0, Δ1, Δ2] := rfl

@[simp, grind =]
theorem nonKEPPerturbedFlux1D_zero (uL uR : Fin 3 → ℝ) :
    nonKEPPerturbedFlux1D uL uR 0 =
      etecFlux1D 1 2 uL uR 0 +
        Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) *
          (-(1 / 2 : ℝ) * (velocity1D uR - velocity1D uL) *
            (uL 2 + uR 2) ^ 2 * (uR 2 - uL 2)) := rfl

@[simp, grind =]
theorem nonKEPPerturbedFlux1D_one (uL uR : Fin 3 → ℝ) :
    nonKEPPerturbedFlux1D uL uR 1 =
      nonKEPPerturbedFlux1D uL uR 0 * arithMean (velocity1D uL) (velocity1D uR) +
        arithMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR) +
        (pressureTheta1D 1 2 uL - pressureTheta1D 1 2 uR) ^ 2 := by
  simp only [nonKEPPerturbedFlux1D, etecFlux1D_one, Pi.add_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  ring

@[simp, grind =]
theorem nonKEPPerturbedFlux1D_two (uL uR : Fin 3 → ℝ) :
    nonKEPPerturbedFlux1D uL uR 2 =
      etecFlux1D 1 2 uL uR 2 -
        (1 / 2 : ℝ) * (velocity1D uR - velocity1D uL) * (uL 2 + uR 2) ^ 2 * (uR 2 - uL 2) := by
  change etecFlux1D 1 2 uL uR 2 +
      (-(1 / 2 : ℝ) * (velocity1D uR - velocity1D uL) * (uL 2 + uR 2) ^ 2 * (uR 2 - uL 2)) =
    etecFlux1D 1 2 uL uR 2 -
      (1 / 2 : ℝ) * (velocity1D uR - velocity1D uL) * (uL 2 + uR 2) ^ 2 * (uR 2 - uL 2)
  ring

/-- Counterexample showing why `IsKEPFlux` (invoked via `φ₁ = ⦃p⦄` at `section2.tex:162`) is
genuinely necessary for the momentum equation `f^{num}_{ρv} = f^{num}_ρ v + ⦃p⦄` in Lemma 2.8
(`section2.tex:130-167`) and Lemma 2.10 (`\label{lemma58}`, `section2.tex:199-235`):
`nonKEPPerturbedFlux1D` is consistent, symmetric, `IsECFlux`, `IsTECFlux 1 2`, `IsPEPFlux 1 2`,
and continuous on `admissibleSet1D`, yet at `uL = ![1, 1, 1]`, `uR = ![1, 1, 2]` (`v_L = v_R = 1`),
it violates `f^{num}_{ρv} = f^{num}_ρ v + ⦃p⦄` and `¬ IsKEPFlux 1 2 nonKEPPerturbedFlux1D`. -/
theorem counterexample_lemma2_8_lemma2_10_requires_kep :
    let fNum := nonKEPPerturbedFlux1D
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![1, 1, 2]
    (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D, fNum u₁ u₂ = fNum u₂ u₁) ∧
      IsECFlux fNum ∧ IsTECFlux 1 2 fNum ∧ IsPEPFlux 1 2 fNum ∧
      (∀ u ∈ admissibleSet1D, ContinuousOn (fun y ↦ fNum u y) admissibleSet1D) ∧
      uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      velocity1D uL = 1 ∧ velocity1D uR = 1 ∧
      fNum uL uR 1 ≠
        fNum uL uR 0 * velocity1D uL +
          arithMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR) ∧
      ¬ IsKEPFlux 1 2 fNum := by
  dsimp only
  have huL : (![1, 1, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have huR : (![1, 1, 2] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have hvL : velocity1D (![1, 1, 1] : Fin 3 → ℝ) = 1 := by simp [velocity1D_apply]
  have hvR : velocity1D (![1, 1, 2] : Fin 3 → ℝ) = 1 := by simp [velocity1D_apply]
  have hMomNe :
      nonKEPPerturbedFlux1D ![1, 1, 1] ![1, 1, 2] 1 ≠
        nonKEPPerturbedFlux1D ![1, 1, 1] ![1, 1, 2] 0 * velocity1D (![1, 1, 1] : Fin 3 → ℝ) +
          arithMean (pressureTheta1D 1 2 ![1, 1, 1]) (pressureTheta1D 1 2 ![1, 1, 2]) := by
    rw [nonKEPPerturbedFlux1D_one, hvL, hvR, arithMean_self]
    have hp : (pressureTheta1D 1 2 (![1, 1, 1] : Fin 3 → ℝ) -
        pressureTheta1D 1 2 ![1, 1, 2]) ^ 2 = 9 := by
      norm_num [pressureTheta1D_apply]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huL, huR, hvL, hvR, hMomNe, fun hkep ↦ ?_⟩
  · intro u hu
    have hpos : 0 < u 0 / u 2 := div_pos hu.1 hu.2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, nonKEPPerturbedFlux1D_zero, sub_self, mul_zero, zero_mul, add_zero,
        etecFlux1D_zero, Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hu.2.le,
        arithMean_self, Real.logarithmicMean_self hpos.le, velocity1D_apply, eulerFluxTheta1D_zero]
      field_simp [hu.1.ne', hu.2.ne']
    · simp only [Fin.mk_one, nonKEPPerturbedFlux1D_one, nonKEPPerturbedFlux1D_zero, sub_self,
        mul_zero, zero_mul, add_zero, etecFlux1D_zero,
        Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hu.2.le, arithMean_self,
        Real.logarithmicMean_self hpos.le, velocity1D_apply, eulerFluxTheta1D_one]
      field_simp [hu.1.ne', hu.2.ne']
      ring
    · simp only [Fin.reduceFinMk, nonKEPPerturbedFlux1D_two, sub_self, mul_zero, sub_zero,
        etecFlux1D_two, Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hu.2.le,
        arithMean_self, eulerFluxTheta1D_two]
  · intro u₁ _ u₂ _
    have hΔ2 :
        -(1 / 2 : ℝ) * (velocity1D u₂ - velocity1D u₁) * (u₁ 2 + u₂ 2) ^ 2 * (u₂ 2 - u₁ 2) =
          -(1 / 2 : ℝ) * (velocity1D u₁ - velocity1D u₂) *
            (u₂ 2 + u₁ 2) ^ 2 * (u₁ 2 - u₂ 2) := by
      ring
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, nonKEPPerturbedFlux1D_zero, etecFlux1D_zero]
      rw [Real.stolarskyDiffMean_comm, arithMean_comm (velocity1D u₁),
        Real.logarithmicMean_comm (u₁ 0 / u₁ 2), hΔ2]
    · simp only [Fin.mk_one, nonKEPPerturbedFlux1D_one, nonKEPPerturbedFlux1D_zero,
        etecFlux1D_zero]
      rw [Real.stolarskyDiffMean_comm, arithMean_comm (velocity1D u₁),
        Real.logarithmicMean_comm (u₁ 0 / u₁ 2), hΔ2,
        arithMean_comm (pressureTheta1D 1 2 u₁), sub_sq_comm]
    · simp only [Fin.reduceFinMk, nonKEPPerturbedFlux1D_two, etecFlux1D_two]
      rw [Real.stolarskyDiffMean_comm, arithMean_comm]
      linarith [hΔ2]
  · intro a ha b hb
    have hlog := Real.logarithmicMean_mul_sub_log (div_pos ha.1 ha.2) (div_pos hb.1 hb.2)
    simp only [nonKEPPerturbedFlux1D_zero, nonKEPPerturbedFlux1D_two, etecFlux1D_zero,
      etecFlux1D_two, jump_apply]
    linear_combination
      -(Real.stolarskyDiffMean 2 (a 2) (b 2) * arithMean (velocity1D a) (velocity1D b) -
        (1 / 2 : ℝ) * (velocity1D b - velocity1D a) * (a 2 + b 2) ^ 2 * (b 2 - a 2)) * hlog
  · intro a ha b hb
    have hrpow2a : (a 2) ^ (2 : ℝ) = (a 2) ^ 2 := Real.rpow_two (a 2)
    have hrpow2b : (b 2) ^ (2 : ℝ) = (b 2) ^ 2 := Real.rpow_two (b 2)
    have hrpow1a : (a 2) ^ ((2 : ℝ) - 1) = a 2 := by norm_num
    have hrpow1b : (b 2) ^ ((2 : ℝ) - 1) = b 2 := by norm_num
    simp only [nonKEPPerturbedFlux1D_one, nonKEPPerturbedFlux1D_zero, nonKEPPerturbedFlux1D_two,
      etecFlux1D_zero, etecFlux1D_two, Real.stolarskyDiffMean_two ha.2.le hb.2.le,
      pressureTheta1D_apply, velocity1D_apply, jump_apply, arithMean_apply, hrpow2a, hrpow2b,
      hrpow1a, hrpow1b]
    ring
  · intro a ha b hb hv hp
    have h2 : a 2 = b 2 := by
      simp only [pressureTheta1D_apply, one_mul] at hp
      exact (sq_eq_sq₀ ha.2.le hb.2.le).mp (by simpa using hp)
    refine ⟨?_, ?_⟩
    · simp only [nonKEPPerturbedFlux1D_one, hv, hp, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, arithMean_self]
      ring
    · simp only [nonKEPPerturbedFlux1D_two, etecFlux1D_two, hv, h2, sub_self, mul_zero,
        sub_zero, arithMean_self, Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hb.2.le]
  · intro u₁ hu₁ u₂ hu₂
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_pi]
    have hc0 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 0) u₂ :=
      (continuous_apply (0 : Fin 3)).continuousAt
    have hc1 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 1) u₂ :=
      (continuous_apply (1 : Fin 3)).continuousAt
    have hc2 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 2) u₂ :=
      (continuous_apply (2 : Fin 3)).continuousAt
    have hvel : ContinuousAt velocity1D u₂ := hc1.div hc0 hu₂.1.ne'
    have hpress : ContinuousAt (pressureTheta1D 1 2) u₂ :=
      continuousAt_const.mul (hc2.rpow_const (Or.inl hu₂.2.ne'))
    have harithVel : ContinuousAt (fun y ↦ arithMean (velocity1D u₁) (velocity1D y)) u₂ :=
      (continuousAt_const.add hvel).div_const 2
    have harithPress :
        ContinuousAt (fun y ↦ arithMean (pressureTheta1D 1 2 u₁) (pressureTheta1D 1 2 y)) u₂ :=
      (continuousAt_const.add hpress).div_const 2
    have hstol : ContinuousAt (fun y ↦ Real.stolarskyDiffMean 2 (u₁ 2) (y 2)) u₂ :=
      ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 2)
        (continuousAt_stolarskyDiffMean_right (by norm_num) hu₁.2 hu₂.2) hc2
    have hlog :
        ContinuousAt (fun y ↦ Real.logarithmicMean (u₁ 0 / u₁ 2) (y 0 / y 2)) u₂ :=
      ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 0 / y 2)
        (continuousAt_logarithmicMean_right (div_pos hu₁.1 hu₁.2) (div_pos hu₂.1 hu₂.2))
        (hc0.div hc2 hu₂.2.ne')
    have hΔ2 : ContinuousAt (fun y : Fin 3 → ℝ ↦
        -(1 / 2 : ℝ) * (velocity1D y - velocity1D u₁) *
          (u₁ 2 + y 2) ^ 2 * (y 2 - u₁ 2)) u₂ :=
      ((continuousAt_const.mul (hvel.sub continuousAt_const)).mul
        ((continuousAt_const.add hc2).pow 2)).mul (hc2.sub continuousAt_const)
    have hEtec0 : ContinuousAt (fun y ↦ etecFlux1D 1 2 u₁ y 0) u₂ :=
      (hstol.mul harithVel).mul hlog
    intro i
    fin_cases i
    · exact hEtec0.add (hlog.mul hΔ2)
    · exact ((hEtec0.mul harithVel).add harithPress).add
        ((harithVel.mul (hlog.mul hΔ2)).add ((continuousAt_const.sub hpress).pow 2))
    · exact (hstol.mul harithVel).add hΔ2
  · have h := hkep _ huL _ huR
    rw [hvL, hvR, arithMean_self, one_mul] at h
    rw [hvL, mul_one] at hMomNe
    exact hMomNe h

/-- Consistent, symmetric, continuous EC and PEP two-point flux (`K = 1`, `γ = 2`) with
pressure-independent density flux `⦃ρ⦄_{log} ⦃v⦄` and geometric-mean pressure average
`⦃p⦄_{geo}` in the momentum component instead of `⦃p⦄`. -/
noncomputable def geomPressECFlux1D (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR)
  ![fRho,
    fRho * arithMean (velocity1D uL) (velocity1D uR) +
      geomMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR),
    fRho / Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)]

theorem geomPressECFlux1D_def (uL uR : Fin 3 → ℝ) :
    geomPressECFlux1D uL uR =
      let fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR)
      ![fRho,
        fRho * arithMean (velocity1D uL) (velocity1D uR) +
          geomMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR),
        fRho / Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)] := rfl

@[simp, grind =]
theorem geomPressECFlux1D_zero (uL uR : Fin 3 → ℝ) :
    geomPressECFlux1D uL uR 0 =
      Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR) := rfl

@[simp, grind =]
theorem geomPressECFlux1D_one (uL uR : Fin 3 → ℝ) :
    geomPressECFlux1D uL uR 1 =
      geomPressECFlux1D uL uR 0 * arithMean (velocity1D uL) (velocity1D uR) +
        geomMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR) := rfl

@[simp, grind =]
theorem geomPressECFlux1D_two (uL uR : Fin 3 → ℝ) :
    geomPressECFlux1D uL uR 2 =
      geomPressECFlux1D uL uR 0 / Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) := rfl

/-- Counterexample showing why Lemma 2.8 (`section2.tex:130-167`) requires `IsKEPFlux` (i.e.,
`φ₁ = ⦃p⦄` at `section2.tex:162`): `geomPressECFlux1D` is consistent, symmetric, `IsECFlux`,
`IsPEPFlux 1 2`, continuous on `admissibleSet1D`, and has pressure-independent density flux
`⦃ρ⦄_{log} ⦃v⦄`, yet at `uL = ![1, 1, 1]`, `uR = ![2, 2, 2]` (`velocity1D uL = velocity1D uR = 1`,
`pressureTheta1D 1 2 uL = 1 ≠ 4 = pressureTheta1D 1 2 uR`), it violates
`fNum uL uR 1 = fNum uL uR 0 * velocity1D uL + arithMean (pressureTheta1D 1 2 uL)
(pressureTheta1D 1 2 uR)` (and `¬ IsKEPFlux 1 2 geomPressECFlux1D`). -/
theorem counterexample_lemma2_8_geom_pressure_not_arith :
    let fNum := geomPressECFlux1D
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![2, 2, 2]
    (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D, fNum u₁ u₂ = fNum u₂ u₁) ∧
      IsECFlux fNum ∧ IsPEPFlux 1 2 fNum ∧
      (∀ u ∈ admissibleSet1D, ContinuousOn (fun y ↦ fNum u y) admissibleSet1D) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D,
        ∀ u₁' ∈ admissibleSet1D, ∀ u₂' ∈ admissibleSet1D,
        u₁' 0 = u₁ 0 → u₂' 0 = u₂ 0 →
        velocity1D u₁' = velocity1D u₁ → velocity1D u₂' = velocity1D u₂ →
        fNum u₁ u₂ 0 = fNum u₁' u₂' 0) ∧
      uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      velocity1D uL = 1 ∧ velocity1D uR = 1 ∧
      pressureTheta1D 1 2 uL = 1 ∧ pressureTheta1D 1 2 uR = 4 ∧
      pressureTheta1D 1 2 uL ≠ pressureTheta1D 1 2 uR ∧
      fNum uL uR 1 ≠
        fNum uL uR 0 * velocity1D uL +
          arithMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR) ∧
      ¬ IsKEPFlux 1 2 fNum := by
  dsimp only
  have huL : (![1, 1, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have huR : (![2, 2, 2] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have hvL : velocity1D (![1, 1, 1] : Fin 3 → ℝ) = 1 := by simp [velocity1D_apply]
  have hvR : velocity1D (![2, 2, 2] : Fin 3 → ℝ) = 1 := by simp [velocity1D_apply]
  have hpL : pressureTheta1D 1 2 (![1, 1, 1] : Fin 3 → ℝ) = 1 := by
    norm_num [pressureTheta1D_apply]
  have hpR : pressureTheta1D 1 2 (![2, 2, 2] : Fin 3 → ℝ) = 4 := by
    norm_num [pressureTheta1D_apply]
  have hpNe : pressureTheta1D 1 2 (![1, 1, 1] : Fin 3 → ℝ) ≠
      pressureTheta1D 1 2 (![2, 2, 2] : Fin 3 → ℝ) := by
    rw [hpL, hpR]
    norm_num
  have hMomNe :
      geomPressECFlux1D ![1, 1, 1] ![2, 2, 2] 1 ≠
        geomPressECFlux1D ![1, 1, 1] ![2, 2, 2] 0 * velocity1D (![1, 1, 1] : Fin 3 → ℝ) +
          arithMean (pressureTheta1D 1 2 ![1, 1, 1]) (pressureTheta1D 1 2 ![2, 2, 2]) := by
    rw [geomPressECFlux1D_one, hvL, hvR, arithMean_self, hpL, hpR]
    simp only [geomMean_apply, arithMean_apply]
    have hsqrt : Real.sqrt (1 * 4) = 2 := by
      rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsqrt]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huL, huR, hvL, hvR, hpL, hpR, hpNe, hMomNe, fun hkep ↦ ?_⟩
  · intro u hu
    have hpNonneg : 0 ≤ pressureTheta1D 1 2 u := by
      rw [pressureTheta1D_apply, one_mul, Real.rpow_two]
      exact sq_nonneg (u 2)
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, geomPressECFlux1D_zero, Real.logarithmicMean_self hu.1.le,
        arithMean_self, velocity1D_apply, eulerFluxTheta1D_zero]
      exact mul_div_cancel₀ _ hu.1.ne'
    · simp only [Fin.mk_one, geomPressECFlux1D_one, geomPressECFlux1D_zero,
        Real.logarithmicMean_self hu.1.le, arithMean_self, velocity1D_apply, geomMean_apply,
        eulerFluxTheta1D_one]
      rw [Real.sqrt_mul_self hpNonneg, mul_div_cancel₀ _ hu.1.ne']
      ring
    · simp only [Fin.reduceFinMk, geomPressECFlux1D_two, geomPressECFlux1D_zero,
        Real.logarithmicMean_self hu.1.le,
        Real.logarithmicMean_self (div_pos hu.1 hu.2).le, arithMean_self, velocity1D_apply,
        eulerFluxTheta1D_two]
      field_simp [hu.1.ne', hu.2.ne']
  · intro u₁ _ u₂ _
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, geomPressECFlux1D_zero, Real.logarithmicMean_comm, arithMean_comm]
    · simp only [Fin.mk_one, geomPressECFlux1D_one, geomPressECFlux1D_zero,
        Real.logarithmicMean_comm, arithMean_comm, geomMean_apply,
        mul_comm (pressureTheta1D 1 2 u₁)]
    · simp only [Fin.reduceFinMk, geomPressECFlux1D_two, geomPressECFlux1D_zero,
        Real.logarithmicMean_comm, arithMean_comm]
  · intro a ha b hb
    have haPos : 0 < a 0 / a 2 := div_pos ha.1 ha.2
    have hbPos : 0 < b 0 / b 2 := div_pos hb.1 hb.2
    have hpos := Real.logarithmicMean_pos haPos hbPos
    have hlog := Real.logarithmicMean_mul_sub_log haPos hbPos
    simp only [geomPressECFlux1D_zero, geomPressECFlux1D_two, jump_apply]
    field_simp [hpos.ne']
    linear_combination
      -(Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)) * hlog
  · intro a ha b hb hv hp
    have hpNonneg : 0 ≤ pressureTheta1D 1 2 b := by
      rw [pressureTheta1D_apply, one_mul, Real.rpow_two]
      exact sq_nonneg (b 2)
    have h2 : a 2 = b 2 := by
      simp only [pressureTheta1D_apply, one_mul] at hp
      exact (sq_eq_sq₀ ha.2.le hb.2.le).mp (by simpa using hp)
    refine ⟨?_, ?_⟩
    · simp only [geomPressECFlux1D_one, hv, hp, arithMean_self, geomMean_apply]
      rw [Real.sqrt_mul_self hpNonneg]
      ring
    · simp only [geomPressECFlux1D_two, geomPressECFlux1D_zero, hv, arithMean_self, ← h2]
      have hdivL : a 0 / a 2 = (a 2)⁻¹ * a 0 := by ring
      have hdivR : b 0 / a 2 = (a 2)⁻¹ * b 0 := by ring
      rw [hdivL, hdivR, Real.logarithmicMean_smul (inv_nonneg.mpr ha.2.le)]
      have hlogNe : Real.logarithmicMean (a 0) (b 0) ≠ 0 :=
        (Real.logarithmicMean_pos ha.1 hb.1).ne'
      have h2ne : a 2 ≠ 0 := ha.2.ne'
      field_simp
  · intro u₁ hu₁ u₂ hu₂
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_pi]
    have hc0 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 0) u₂ :=
      (continuous_apply (0 : Fin 3)).continuousAt
    have hc1 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 1) u₂ :=
      (continuous_apply (1 : Fin 3)).continuousAt
    have hc2 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 2) u₂ :=
      (continuous_apply (2 : Fin 3)).continuousAt
    have hvel : ContinuousAt velocity1D u₂ := hc1.div hc0 hu₂.1.ne'
    have hpress : ContinuousAt (pressureTheta1D 1 2) u₂ :=
      continuousAt_const.mul (hc2.rpow_const (Or.inl hu₂.2.ne'))
    have harithVel : ContinuousAt (fun y ↦ arithMean (velocity1D u₁) (velocity1D y)) u₂ :=
      (continuousAt_const.add hvel).div_const 2
    have hlogRho : ContinuousAt (fun y ↦ Real.logarithmicMean (u₁ 0) (y 0)) u₂ :=
      ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 0)
        (continuousAt_logarithmicMean_right hu₁.1 hu₂.1) hc0
    have hlogTheta :
        ContinuousAt (fun y ↦ Real.logarithmicMean (u₁ 0 / u₁ 2) (y 0 / y 2)) u₂ :=
      ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 0 / y 2)
        (continuousAt_logarithmicMean_right (div_pos hu₁.1 hu₁.2) (div_pos hu₂.1 hu₂.2))
        (hc0.div hc2 hu₂.2.ne')
    have h0 : ContinuousAt (fun y ↦ geomPressECFlux1D u₁ y 0) u₂ :=
      hlogRho.mul harithVel
    have hgeom :
        ContinuousAt (fun y ↦ geomMean (pressureTheta1D 1 2 u₁) (pressureTheta1D 1 2 y)) u₂ := by
      change ContinuousAt
        (fun y ↦ Real.sqrt (pressureTheta1D 1 2 u₁ * pressureTheta1D 1 2 y)) u₂
      exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hpress)
    have hlogThetaNe : Real.logarithmicMean (u₁ 0 / u₁ 2) (u₂ 0 / u₂ 2) ≠ 0 :=
      (Real.logarithmicMean_pos (div_pos hu₁.1 hu₁.2) (div_pos hu₂.1 hu₂.2)).ne'
    intro i
    fin_cases i
    · exact h0
    · exact (h0.mul harithVel).add hgeom
    · exact h0.div hlogTheta hlogThetaNe
  · intro u₁ _ u₂ _ u₁' _ u₂' _ h01 h02 hv1 hv2
    simp only [geomPressECFlux1D_zero, h01, h02, hv1, hv2]
  · have h := hkep _ huL _ huR
    rw [hvL, hvR, arithMean_self, one_mul] at h
    rw [hvL, mul_one] at hMomNe
    exact hMomNe h

/-- Discontinuous two-point flux agreeing with `etecFlux1D K γ` off the diagonal `θ_L = θ_R`
(`uL 0 / uL 2 ≠ uR 0 / uR 2`) and replacing the density component on `θ_L = θ_R` by
`⦃ρ⦄_{log} ⦃v⦄` while preserving the TEC potential-temperature flux `⦃ρθ⦄_γ ⦃v⦄` and KEP
momentum flux. -/
noncomputable def nonContConstVFlux (K γ : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  tecFlux1D K γ
    (fun a b ↦
      if a 0 / a 2 = b 0 / b 2 then
        Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)
      else etecFlux1D K γ a b 0)
    uL uR

theorem nonContConstVFlux_def (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    nonContConstVFlux K γ uL uR =
      tecFlux1D K γ
        (fun a b ↦
          if a 0 / a 2 = b 0 / b 2 then
            Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)
          else etecFlux1D K γ a b 0)
        uL uR := rfl

@[simp, grind =]
theorem nonContConstVFlux_zero (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    nonContConstVFlux K γ uL uR 0 =
      if uL 0 / uL 2 = uR 0 / uR 2 then
        Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR)
      else etecFlux1D K γ uL uR 0 := rfl

@[simp, grind =]
theorem nonContConstVFlux_one (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    nonContConstVFlux K γ uL uR 1 =
      nonContConstVFlux K γ uL uR 0 * arithMean (velocity1D uL) (velocity1D uR) +
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := rfl

@[simp, grind =]
theorem nonContConstVFlux_two (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    nonContConstVFlux K γ uL uR 2 =
      Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR) := rfl

/-- Counterexample showing that continuity on the diagonal `θ_L = θ_R` (`uL 0 / uL 2 = uR 0 / uR 2`)
is essential for uniqueness of the ETEC flux at constant velocity (`\label{theorem1}` /
`\label{lemma58}`): `nonContConstVFlux 1 2` is consistent, symmetric, `IsECFlux`, `IsTECFlux`,
`IsKEPFlux`, and `IsPEPFlux` on `admissibleSet1D`, yet differs from `etecFlux1D 1 2` at
`uL = (1, 1, 1)`, `uR = (2, 2, 2)` (where `velocity1D uL = velocity1D uR = 1` and
`θ_L = θ_R = 1`). -/
theorem counterexample_discontinuous_const_v_ne_etec :
    let fNum := nonContConstVFlux 1 2
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![2, 2, 2]
    (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D, fNum u₁ u₂ = fNum u₂ u₁) ∧
      IsECFlux fNum ∧ IsTECFlux 1 2 fNum ∧ IsKEPFlux 1 2 fNum ∧ IsPEPFlux 1 2 fNum ∧
      uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      velocity1D uL = 1 ∧ velocity1D uR = 1 ∧
      uL 0 / uL 2 = uR 0 / uR 2 ∧
      fNum uL uR ≠ etecFlux1D 1 2 uL uR := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    ext i; fin_cases i
    · change nonContConstVFlux 1 2 u u 0 = eulerFluxTheta1D 1 2 u 0
      simp only [nonContConstVFlux_zero, ↓reduceIte, Real.logarithmicMean_self hu.1.le,
        arithMean_self, velocity1D_apply, eulerFluxTheta1D_zero]
      exact mul_div_cancel₀ _ hu.1.ne'
    · change nonContConstVFlux 1 2 u u 1 = eulerFluxTheta1D 1 2 u 1
      simp only [nonContConstVFlux_one, nonContConstVFlux_zero, ↓reduceIte,
        Real.logarithmicMean_self hu.1.le, arithMean_self, velocity1D_apply, eulerFluxTheta1D_one]
      rw [mul_div_cancel₀ _ hu.1.ne']
      ring
    · change nonContConstVFlux 1 2 u u 2 = eulerFluxTheta1D 1 2 u 2
      simp only [nonContConstVFlux_two,
        Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hu.2.le, arithMean_self,
        eulerFluxTheta1D_two]
  · intro u₁ _ u₂ _
    have hf0 : nonContConstVFlux 1 2 u₁ u₂ 0 = nonContConstVFlux 1 2 u₂ u₁ 0 := by
      rw [nonContConstVFlux_zero, nonContConstVFlux_zero]
      split_ifs with h₁ h₂ h₂
      · rw [Real.logarithmicMean_comm, arithMean_comm]
      · exact absurd h₁.symm h₂
      · exact absurd h₂.symm h₁
      · rw [etecFlux1D_zero, etecFlux1D_zero, Real.stolarskyDiffMean_comm, arithMean_comm,
          Real.logarithmicMean_comm]
    ext i; fin_cases i
    · exact hf0
    · change nonContConstVFlux 1 2 u₁ u₂ 1 = nonContConstVFlux 1 2 u₂ u₁ 1
      simp only [nonContConstVFlux_one, hf0]
      rw [arithMean_comm (velocity1D u₁), arithMean_comm (pressureTheta1D 1 2 u₁)]
    · change nonContConstVFlux 1 2 u₁ u₂ 2 = nonContConstVFlux 1 2 u₂ u₁ 2
      simp only [nonContConstVFlux_two]
      rw [Real.stolarskyDiffMean_comm, arithMean_comm]
  · intro a ha b hb
    by_cases h : a 0 / a 2 = b 0 / b 2
    · simp only [h, jump_self]
      ring
    · have ha_pos : 0 < a 0 / a 2 := div_pos ha.1 ha.2
      have hb_pos : 0 < b 0 / b 2 := div_pos hb.1 hb.2
      have hlm := Real.logarithmicMean_mul_sub_log ha_pos hb_pos
      simp only [nonContConstVFlux_zero, nonContConstVFlux_two, etecFlux1D_zero, h, ↓reduceIte,
        jump_apply]
      linear_combination
        (Real.stolarskyDiffMean 2 (a 2) (b 2) * arithMean (velocity1D a) (velocity1D b)) * (-hlm)
  · intro a ha b hb
    simp only [nonContConstVFlux_one, nonContConstVFlux_two,
      Real.stolarskyDiffMean_two ha.2.le hb.2.le, pressureTheta1D_apply, velocity1D_apply,
      jump_apply, arithMean_apply]
    norm_num
    split_ifs <;> ring
  · intro a _ b _
    simp only [nonContConstVFlux_one]
    ring
  · intro a ha b hb hv hp
    have ha2b : a 2 = b 2 := by
      simp only [pressureTheta1D_apply, one_mul] at hp
      have hsq : (a 2) ^ 2 = (b 2) ^ 2 := by simpa using hp
      exact (sq_eq_sq₀ ha.2.le hb.2.le).mp hsq
    refine ⟨?_, ?_⟩
    · simp only [nonContConstVFlux_one, hv, hp, arithMean_self]
      ring
    · simp only [nonContConstVFlux_two, ha2b, hv, arithMean_self,
        Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hb.2.le]
  · simp [admissibleSet1D_def]
  · simp [admissibleSet1D_def]
  · simp [velocity1D_apply]
  · simp [velocity1D_apply]
  · norm_num
  · intro hEq
    have h0 := congr_fun hEq 0
    simp only [nonContConstVFlux_zero, etecFlux1D_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, velocity1D_apply] at h0
    norm_num at h0
    rw [Real.stolarskyDiffMean_two zero_le_one (by norm_num)] at h0
    norm_num at h0
    exact logarithmicMean_one_two_ne_three_halves h0

/-- Separation witness for the `⦃ρ⦄_γ` vs `⦃ρθ⦄_γ` index typo in Lemma 2.10 (`\label{tecformv}`,
`section2.tex:205, 207`): when `θ = 2` (`uL = (1, 1, 2)`, `uR = (2, 2, 4)`),
`Real.stolarskyDiffMean 2 (uL 0) (uR 0) ≠ Real.stolarskyDiffMean 2 (uL 2) (uR 2)`. -/
theorem counterexample_lemma2_10_stolarsky_rho_vs_rhotheta :
    let uL : Fin 3 → ℝ := ![1, 1, 2]
    let uR : Fin 3 → ℝ := ![2, 2, 4]
    uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      velocity1D uL = velocity1D uR ∧
      Real.stolarskyDiffMean 2 (uL 0) (uR 0) ≠ Real.stolarskyDiffMean 2 (uL 2) (uR 2) := by
  dsimp only
  refine ⟨by simp [admissibleSet1D_def], by simp [admissibleSet1D_def],
    by simp [velocity1D_apply], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  rw [Real.stolarskyDiffMean_two (by norm_num) (by norm_num),
    Real.stolarskyDiffMean_two (by norm_num) (by norm_num)]
  norm_num

/-- Separation witness for the `⦃ρ⦄_γ` vs `⦃ρ⦄_{log}` typo in Lemma 2.11 (`\label{ETECperturbed}`,
`section2.tex:248`): for `γ = 2`, `ρ_L = 1`, `ρ_R = 2`, `Real.stolarskyDiffMean 2 1 2 ≠
Real.logarithmicMean 1 2`. -/
theorem counterexample_lemma2_11_stolarsky_vs_logMean :
    Real.stolarskyDiffMean 2 1 2 ≠ Real.logarithmicMean 1 2 := by
  rw [Real.stolarskyDiffMean_two zero_le_one (by norm_num)]
  norm_num
  exact logarithmicMean_one_two_ne_three_halves.symm

/-- Counterexample showing Corollary 2.12's bound `⦃a⦄_γ ≤ ⦃a⦄` (`section2.tex:304`) requires
`1 < γ ≤ 2`: at `γ = 3 > 2`, `arithMean 1 2 < Real.stolarskyDiffMean 3 1 2`. -/
theorem counterexample_corollary2_12_gamma_gt_two :
    arithMean 1 2 < Real.stolarskyDiffMean 3 1 2 := by
  rw [arithMean_apply]
  norm_num
  exact Real.arithMean_lt_stolarskyDiffMean_three_one_two

/-- Direct negated universal statement for Lemma 2.5 (`\label{TECconstantvp}`, `section2.tex:86`):
consistency and symmetry on `admissibleSet1D` do not guarantee KEP at constant `(p, v)`. -/
theorem refuted_lemma2_5_const_pv_not_always_kep :
    ¬ ∀ (K γ : ℝ), 0 < K → 1 < γ →
      ∀ (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ),
        (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u) →
        (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D, fNum u₁ u₂ = fNum u₂ u₁) →
        ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
          pressureTheta1D K γ uL = pressureTheta1D K γ uR →
          velocity1D uL = velocity1D uR →
          fNum uL uR 1 =
            arithMean (velocity1D uL) (velocity1D uR) * fNum uL uR 0 +
              arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := by
  intro hAll
  rcases counterexample_lemma2_5_not_kep_at_const_pv with
    ⟨hCons, hSym, huL, huR, hp, hv, hNe, _⟩
  exact hNe (hAll 1 2 zero_lt_one one_lt_two (nonKEPConstPVFlux 1 2) hCons hSym _ huL _ huR hp hv)

/-- Direct negated universal statement for the `"or KEP"` disjunct of Lemma 2.7
(`\label{Lemma55}`, `section2.tex:109`): an EC, consistent, symmetric, KEP flux on
`admissibleSet1D` need not have density component `⦃ρ⦄_{log} v` at constant `(p, v)`. -/
theorem refuted_lemma2_7_ec_kep_not_logMean :
    ¬ ∀ (K γ : ℝ), 0 < K → 1 < γ →
      ∀ (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ),
        (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u) →
        (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D, fNum u₁ u₂ = fNum u₂ u₁) →
        IsECFlux fNum →
        (IsPEPFlux K γ fNum ∨ IsKEPFlux K γ fNum) →
        ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
          pressureTheta1D K γ uL = pressureTheta1D K γ uR →
          velocity1D uL = velocity1D uR →
          fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL := by
  intro hAll
  rcases counterexample_lemma2_7_ec_kep_not_logMean with
    ⟨hCons, hSym, hEC, hKEP, huL, huR, hp, hv, hNe⟩
  exact hNe (hAll 1 2 zero_lt_one one_lt_two _ hCons hSym hEC (Or.inr hKEP) _ huL _ huR hp hv)

/-- Direct negated universal statement for Corollary 2.12 (`section2.tex:304`): the Stolarsky
mean inequality `⦃a⦄_γ ≤ ⦃a⦄` fails for general `γ > 1` (specifically when `γ > 2`). -/
theorem refuted_corollary2_12_gamma_gt_two :
    ¬ ∀ (γ a b : ℝ), 1 < γ → 0 < a → 0 < b →
      Real.stolarskyDiffMean γ a b ≤ arithMean a b := by
  intro hAll
  have hle := hAll 3 1 2 (by norm_num) zero_lt_one (by norm_num)
  linarith [counterexample_corollary2_12_gamma_gt_two]

/-- Direct refutation of the literal `⦃ρ⦄_γ v` potential-temperature flux index in
`section2.tex:205, 207`: for `K = 1`, `γ = 2`, the consistent, symmetric,
EC, TEC, KEP, and PEP flux `etecFlux1D 1 2` does not satisfy
`etecFlux1D 1 2 uL uR 2 = Real.stolarskyDiffMean 2 (uL 0) (uR 0) * velocity1D uL` across all
constant-velocity admissible states `uL, uR ∈ admissibleSet1D`. -/
theorem refuted_lemma2_10_stolarsky_rho_eq :
    (∀ u ∈ admissibleSet1D, etecFlux1D 1 2 u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D,
        etecFlux1D 1 2 u₁ u₂ = etecFlux1D 1 2 u₂ u₁) ∧
      IsECFlux (etecFlux1D 1 2) ∧ IsTECFlux 1 2 (etecFlux1D 1 2) ∧
      IsKEPFlux 1 2 (etecFlux1D 1 2) ∧ IsPEPFlux 1 2 (etecFlux1D 1 2) ∧
      ¬ (∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
          velocity1D uL = velocity1D uR →
          etecFlux1D 1 2 uL uR 2 =
            Real.stolarskyDiffMean 2 (uL 0) (uR 0) * velocity1D uL) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hpos : 0 < u 0 / u 2 := div_pos hu.1 hu.2
    have h0 : etecFlux1D 1 2 u u 0 = u 1 := by
      simp only [etecFlux1D_zero,
        Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hu.2.le, arithMean_self,
        Real.logarithmicMean_self hpos.le, velocity1D_apply]
      field_simp [hu.1.ne', hu.2.ne']
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one, etecFlux1D_one, h0, arithMean_self, eulerFluxTheta1D_one,
        velocity1D_apply, sq]
      field_simp [hu.1.ne']
    · simp only [Fin.reduceFinMk, etecFlux1D_two,
        Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) hu.2.le, arithMean_self,
        eulerFluxTheta1D_two]
  · intro u₁ _ u₂ _
    have h0 : etecFlux1D 1 2 u₁ u₂ 0 = etecFlux1D 1 2 u₂ u₁ 0 := by
      simp only [etecFlux1D_zero, Real.stolarskyDiffMean_comm, arithMean_comm,
        Real.logarithmicMean_comm]
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one, etecFlux1D_one, h0]
      rw [arithMean_comm (velocity1D u₁), arithMean_comm (pressureTheta1D 1 2 u₁)]
    · simp only [Fin.reduceFinMk, etecFlux1D_two, Real.stolarskyDiffMean_comm, arithMean_comm]
  · intro uL huL uR huR
    have hlog := Real.logarithmicMean_mul_sub_log (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)
    simp only [etecFlux1D_zero, etecFlux1D_two, jump_apply]
    linear_combination
      -(Real.stolarskyDiffMean 2 (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)) * hlog
  · intro uL huL uR huR
    have hsub : Real.stolarskyDiffMean 2 (uL 2) (uR 2) *
        ((uR 2) ^ ((2 : ℝ) - 1) - (uL 2) ^ ((2 : ℝ) - 1)) =
        ((2 - 1) / (2 : ℝ)) * ((uR 2) ^ (2 : ℝ) - (uL 2) ^ (2 : ℝ)) := by
      linear_combination -(Real.stolarskyDiffMean_mul_sub_rpow
        (by norm_num : (1 : ℝ) < 2) huL.2.le huR.2.le)
    simp only [etecFlux1D_zero, etecFlux1D_one, etecFlux1D_two, velocity1D_apply,
      pressureTheta1D_apply, jump_apply, arithMean_apply]
    have hmul : (2 : ℝ) / (2 - 1) * 1 * ((uR 2) ^ ((2 : ℝ) - 1) - (uL 2) ^ ((2 : ℝ) - 1)) *
        (Real.stolarskyDiffMean 2 (uL 2) (uR 2) * ((uL 1 / uL 0 + uR 1 / uR 0) / 2)) =
        (2 : ℝ) * ((uL 1 / uL 0 + uR 1 / uR 0) / 2) *
          (Real.stolarskyDiffMean 2 (uL 2) (uR 2) *
            ((uR 2) ^ ((2 : ℝ) - 1) - (uL 2) ^ ((2 : ℝ) - 1))) := by
      ring
    rw [hmul, hsub]
    ring
  · intro uL _ uR _
    simp only [etecFlux1D_one]
    ring
  · intro uL huL uR huR hv hp
    have h2 : uL 2 = uR 2 := by
      simp only [pressureTheta1D_apply, one_mul] at hp
      have hsq : (uL 2) ^ 2 = (uR 2) ^ 2 := by simpa using hp
      exact (sq_eq_sq₀ huL.2.le huR.2.le).mp hsq
    refine ⟨?_, ?_⟩
    · simp only [etecFlux1D_zero, etecFlux1D_one, hv, hp, arithMean_self]
      ring
    · simp only [etecFlux1D_two, h2, hv, arithMean_self,
        Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) huR.2.le]
  · intro hAll
    rcases counterexample_lemma2_10_stolarsky_rho_vs_rhotheta with ⟨huL, huR, hv, hNe⟩
    have hEq := hAll _ huL _ huR hv
    simp only [etecFlux1D_two, hv, arithMean_self, velocity1D_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hEq
    norm_num at hEq
    exact hNe hEq.symm

/-- Direct refutation of the literal `⦃ρ⦄_γ ⦃v⦄` leading density-flux term in
`section2.tex:248`: for `K = 1`, `γ = 2`, at constant pressure `p = 1`
(`uL = ![1, 1, 1]`, `uR = ![2, 2, 1]`), `etecFlux1D 1 2` is consistent, symmetric, EC, TEC, KEP,
and PEP on `admissibleSet1D` with zero perturbation `χ = 0`, yet
`etecFlux1D 1 2 uL uR 0 ≠ Real.stolarskyDiffMean 2 (uL 0) (uR 0) * arithMean (velocity1D uL)
(velocity1D uR)`. -/
theorem refuted_lemma2_11_stolarsky_rho_eq :
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![2, 2, 1]
    (∀ u ∈ admissibleSet1D, etecFlux1D 1 2 u u = eulerFluxTheta1D 1 2 u) ∧
      (∀ u₁ ∈ admissibleSet1D, ∀ u₂ ∈ admissibleSet1D,
        etecFlux1D 1 2 u₁ u₂ = etecFlux1D 1 2 u₂ u₁) ∧
      IsECFlux (etecFlux1D 1 2) ∧ IsTECFlux 1 2 (etecFlux1D 1 2) ∧
      IsKEPFlux 1 2 (etecFlux1D 1 2) ∧ IsPEPFlux 1 2 (etecFlux1D 1 2) ∧
      uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      pressureTheta1D 1 2 uL = pressureTheta1D 1 2 uR ∧
      etecFlux1D 1 2 uL uR 0 =
        Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR) ∧
      etecFlux1D 1 2 uL uR 0 ≠
        Real.stolarskyDiffMean 2 (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR) := by
  dsimp only
  rcases refuted_lemma2_10_stolarsky_rho_eq with ⟨hCons, hSym, hEC, hTEC, hKEP, hPEP, _⟩
  refine ⟨hCons, hSym, hEC, hTEC, hKEP, hPEP,
    by simp [admissibleSet1D_def], by simp [admissibleSet1D_def],
    by simp [pressureTheta1D_apply], ?_, ?_⟩
  · simp only [etecFlux1D_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) zero_le_one, velocity1D_apply,
      arithMean_apply]
    norm_num
  · simp only [etecFlux1D_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.stolarskyDiffMean_self (by norm_num : (1 : ℝ) < 2) zero_le_one, velocity1D_apply,
      arithMean_apply]
    norm_num
    exact counterexample_lemma2_11_stolarsky_vs_logMean.symm

/-- Counterexample for the double-counted `+ ⦃v⦄ χ` term in the printed momentum flux of
Lemma 2.11 (`section2.tex:249`): when `f^{num}_ρ = ⦃ρ⦄_{log} ⦃v⦄ + χ` already includes the
perturbation `χ`, the printed formula `f^{num}_{ρv} = f^{num}_ρ ⦃v⦄ + ⦃p⦄ + ⦃v⦄ χ` equals
`⦃v⦄ f^{num}_ρ + ⦃p⦄ + ⦃v⦄ χ` and violates `IsKEPFlux K γ` whenever `⦃v⦄ ≠ 0` and `χ ≠ 0`.
Concretely, for `K = 1`, `γ = 2`, `uL = ![1, 1, 1]`, `uR = ![2, 4, 1]` (constant pressure
`p = 1`, `⦃v⦄ = 3 / 2 ≠ 0`), and symmetric `χ a b = (a 0 + b 0) * (velocity1D a - velocity1D b)^2`
(`χ u u = 0`, `χ uL uR = 3 ≠ 0`), the printed flux fails `IsKEPFlux 1 2` while the un-doubled flux
`ecFlux1D 1 2 (fun a b ↦ ⦃ρ⦄_{log} ⦃v⦄ + χ a b)` satisfies `IsKEPFlux 1 2`. -/
theorem counterexample_lemma2_11_extra_vel_chi_not_kep :
    (∀ (K γ : ℝ) (χ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (uL uR : Fin 3 → ℝ),
      uL ∈ admissibleSet1D → uR ∈ admissibleSet1D →
      arithMean (velocity1D uL) (velocity1D uR) ≠ 0 → χ uL uR ≠ 0 →
      let fPrinted : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun a b ↦
        let fRho :=
          Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b) + χ a b
        ![fRho,
          fRho * arithMean (velocity1D a) (velocity1D b) +
            arithMean (pressureTheta1D K γ a) (pressureTheta1D K γ b) +
            arithMean (velocity1D a) (velocity1D b) * χ a b,
          a 2 * arithMean (velocity1D a) (velocity1D b) +
            (a 2 / Real.logarithmicMean (a 0) (b 0)) * χ a b]
      fPrinted uL uR 1 ≠
        arithMean (velocity1D uL) (velocity1D uR) * fPrinted uL uR 0 +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) ∧
        ¬ IsKEPFlux K γ fPrinted) ∧
    (let uL : Fin 3 → ℝ := ![1, 1, 1]
     let uR : Fin 3 → ℝ := ![2, 4, 1]
     let χ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
       fun a b ↦ (a 0 + b 0) * (velocity1D a - velocity1D b) ^ 2
     let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦
       Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b) + χ a b
     let fPrinted : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun a b ↦
       ![fRho a b,
         fRho a b * arithMean (velocity1D a) (velocity1D b) +
           arithMean (pressureTheta1D 1 2 a) (pressureTheta1D 1 2 b) +
           arithMean (velocity1D a) (velocity1D b) * χ a b,
         a 2 * arithMean (velocity1D a) (velocity1D b) +
           (a 2 / Real.logarithmicMean (a 0) (b 0)) * χ a b]
     uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
       pressureTheta1D 1 2 uL = pressureTheta1D 1 2 uR ∧
       (∀ u ∈ admissibleSet1D, χ u u = 0) ∧
       (∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, χ a b = χ b a) ∧
       arithMean (velocity1D uL) (velocity1D uR) = 3 / 2 ∧
       χ uL uR = 3 ∧
       fPrinted uL uR 1 ≠
         arithMean (velocity1D uL) (velocity1D uR) * fPrinted uL uR 0 +
           arithMean (pressureTheta1D 1 2 uL) (pressureTheta1D 1 2 uR) ∧
       ¬ IsKEPFlux 1 2 fPrinted ∧
       IsKEPFlux 1 2 (ecFlux1D 1 2 fRho)) := by
  have hgen :
      ∀ (K γ : ℝ) (χ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (uL uR : Fin 3 → ℝ),
        uL ∈ admissibleSet1D → uR ∈ admissibleSet1D →
        arithMean (velocity1D uL) (velocity1D uR) ≠ 0 → χ uL uR ≠ 0 →
        let fPrinted : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun a b ↦
          let fRho :=
            Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b) + χ a b
          ![fRho,
            fRho * arithMean (velocity1D a) (velocity1D b) +
              arithMean (pressureTheta1D K γ a) (pressureTheta1D K γ b) +
              arithMean (velocity1D a) (velocity1D b) * χ a b,
            a 2 * arithMean (velocity1D a) (velocity1D b) +
              (a 2 / Real.logarithmicMean (a 0) (b 0)) * χ a b]
        fPrinted uL uR 1 ≠
          arithMean (velocity1D uL) (velocity1D uR) * fPrinted uL uR 0 +
            arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) ∧
          ¬ IsKEPFlux K γ fPrinted := by
    intro K γ χ uL uR huL huR hv hχ
    dsimp only
    have hne :
        (Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR) +
            χ uL uR) * arithMean (velocity1D uL) (velocity1D uR) +
            arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) +
            arithMean (velocity1D uL) (velocity1D uR) * χ uL uR ≠
          arithMean (velocity1D uL) (velocity1D uR) *
            (Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR) +
              χ uL uR) +
            arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := by
      intro hEq
      have hmul : arithMean (velocity1D uL) (velocity1D uR) * χ uL uR = 0 := by linarith
      exact (mul_ne_zero hv hχ) hmul
    exact ⟨hne, fun hkep ↦ hne (hkep uL huL uR huR)⟩
  refine ⟨hgen, ?_⟩
  dsimp only
  have huL : (![1, 1, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have huR : (![2, 4, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by simp [admissibleSet1D_def]
  have hv : arithMean (velocity1D ![1, 1, 1]) (velocity1D ![2, 4, 1]) = 3 / 2 := by
    simp [velocity1D_apply, arithMean_apply]; norm_num
  have hχ : ((![1, 1, 1] : Fin 3 → ℝ) 0 + (![2, 4, 1] : Fin 3 → ℝ) 0) *
      (velocity1D ![1, 1, 1] - velocity1D ![2, 4, 1]) ^ 2 = 3 := by
    simp [velocity1D_apply]; norm_num
  have hfail := hgen 1 2
    (fun a b ↦ (a 0 + b 0) * (velocity1D a - velocity1D b) ^ 2)
    ![1, 1, 1] ![2, 4, 1] huL huR (by rw [hv]; norm_num) (by rw [hχ]; norm_num)
  refine ⟨huL, huR, by simp [pressureTheta1D_apply], fun u _ ↦ by ring,
    fun a _ b _ ↦ by ring, hv, hχ, hfail.1, hfail.2,
    fun a _ b _ ↦ by simp only [ecFlux1D_one, ecFlux1D_zero, mul_comm]⟩

/-- Concrete isothermal hydrostatic witness (`p₀ = 1`, `R = 1`, `T = 1`, `K = 1`, `γ = 2`, `dx = 1`,
`φ_L = 0`, `φ_C = 1`, `φ_R = 2`) separating the two source-sign conventions in
`section3.tex`: when the semi-discrete finite-volume tendency is
written `∂_t u_C = -(f_{i+1/2} - f_{i-1/2})/Δx + (S_{i+1/2} + S_{i-1/2})/(2Δx)`, taking
`S^{ρv}(a, b, φ_a, φ_b) = +Real.logarithmicMean (a 0) (b 0) * jump φ_a φ_b` (as printed in
`section3.tex:47, 52, 72, 209, 255`) produces a strictly nonzero momentum tendency (`≠ 0`),
whereas `-Real.logarithmicMean (a 0) (b 0) * jump φ_a φ_b` (matching `section3.tex:99, 229`)
yields exact hydrostatic balance (`= 0`). -/
theorem counterexample_section3_positive_source_sign :
    let K : ℝ := 1
    let γ : ℝ := 2
    let p₀ : ℝ := 1
    let R : ℝ := 1
    let T : ℝ := 1
    let dx : ℝ := 1
    let phiL : ℝ := 0
    let phiC : ℝ := 1
    let phiR : ℝ := 2
    let pIso : ℝ → ℝ := fun phi ↦ p₀ * Real.exp (-phi / (R * T))
    let rhoIso : ℝ → ℝ := fun phi ↦ (p₀ / (R * T)) * Real.exp (-phi / (R * T))
    let uIso : ℝ → Fin 3 → ℝ := fun phi ↦ ![rhoIso phi, 0, (pIso phi / K) ^ (1 / γ)]
    let uL := uIso phiL
    let uC := uIso phiC
    let uR := uIso phiR
    let fNum :=
      tecFlux1D K γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0) *
        arithMean (velocity1D a) (velocity1D b))
    let sPos : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ :=
      fun a b phiA phiB ↦ Real.logarithmicMean (a 0) (b 0) * jump phiA phiB
    let sNeg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ :=
      fun a b phiA phiB ↦ -Real.logarithmicMean (a 0) (b 0) * jump phiA phiB
    let rhsMom := fun (sMom : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ) ↦
      -(fNum uC uR 1 - fNum uL uC 1) / dx +
        (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx)
    uL ∈ admissibleSet1D ∧ uC ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      pressureTheta1D K γ uL = pIso phiL ∧
      pressureTheta1D K γ uC = pIso phiC ∧
      pressureTheta1D K γ uR = pIso phiR ∧
      rhsMom sPos ≠ 0 ∧ rhsMom sNeg = 0 := by
  intro K γ p₀ R T dx phiL phiC phiR pIso rhoIso uIso uL uC uR fNum sPos sNeg rhsMom
  have huAdm : ∀ phi : ℝ, uIso phi ∈ admissibleSet1D := fun phi ↦ by
    simp only [mem_admissibleSet1D_iff, uIso, rhoIso, pIso, K, γ, p₀, R, T,
      Matrix.cons_val_zero, Matrix.cons_val]
    exact ⟨by positivity, Real.rpow_pos_of_pos (by positivity) _⟩
  have hpIso : ∀ phi : ℝ, pressureTheta1D K γ (uIso phi) = pIso phi := fun phi ↦ by
    have hpos : 0 ≤ pIso phi / K := by dsimp only [pIso, K]; positivity
    simp only [pressureTheta1D_apply, uIso, Matrix.cons_val]
    rw [← Real.rpow_mul hpos, one_div_mul_cancel (by norm_num [γ]), Real.rpow_one,
      mul_div_cancel₀ _ (by norm_num [K])]
  have hLogPair : ∀ a b : ℝ,
      Real.logarithmicMean (rhoIso a) (rhoIso b) * jump a b = -(pIso b - pIso a) := by
    intro a b
    have hha : 0 < rhoIso a := by dsimp only [rhoIso, p₀, R, T]; positivity
    have hhb : 0 < rhoIso b := by dsimp only [rhoIso, p₀, R, T]; positivity
    have hmul := Real.logarithmicMean_mul_sub_log hha hhb
    have hlog : Real.log (rhoIso a) - Real.log (rhoIso b) = jump a b := by
      simp only [rhoIso, p₀, R, T, one_mul, div_one, Real.log_exp, jump_apply]
      ring
    rw [hlog] at hmul
    simp only [rhoIso, pIso, p₀, R, T, one_mul, div_one] at hmul ⊢
    linarith
  have hFluxDiff :
      -(fNum uC uR 1 - fNum uL uC 1) / dx =
        (Real.logarithmicMean (rhoIso phiC) (rhoIso phiR) * jump phiC phiR +
          Real.logarithmicMean (rhoIso phiL) (rhoIso phiC) * jump phiL phiC) / 2 := by
    have hv : ∀ phi : ℝ, velocity1D (uIso phi) = 0 := fun phi ↦ by
      simp [velocity1D_apply, uIso]
    simp only [fNum, tecFlux1D_one, uL, uC, uR, hv, arithMean_self, mul_zero, zero_add,
      hpIso phiL, hpIso phiC, hpIso phiR, dx, div_one]
    rw [hLogPair phiC phiR, hLogPair phiL phiC]
    simp only [arithMean_apply]
    ring
  have hNegZero : rhsMom sNeg = 0 := by
    dsimp only [rhsMom]
    rw [hFluxDiff]
    simp only [sNeg, uL, uC, uR, uIso, Matrix.cons_val_zero, dx]
    ring
  refine ⟨huAdm phiL, huAdm phiC, huAdm phiR, hpIso phiL, hpIso phiC, hpIso phiR, ?_, hNegZero⟩
  have hPosId :
      rhsMom sPos =
        Real.logarithmicMean (rhoIso phiC) (rhoIso phiR) * jump phiC phiR +
          Real.logarithmicMean (rhoIso phiL) (rhoIso phiC) * jump phiL phiC := by
    dsimp only [rhsMom]
    rw [hFluxDiff]
    simp only [sPos, uL, uC, uR, uIso, Matrix.cons_val_zero, dx]
    ring
  rw [hPosId]
  have hp1 : 0 < Real.logarithmicMean (rhoIso phiC) (rhoIso phiR) :=
    Real.logarithmicMean_pos (by dsimp only [rhoIso, p₀, R, T]; positivity)
      (by dsimp only [rhoIso, p₀, R, T]; positivity)
  have hp2 : 0 < Real.logarithmicMean (rhoIso phiL) (rhoIso phiC) :=
    Real.logarithmicMean_pos (by dsimp only [rhoIso, p₀, R, T]; positivity)
      (by dsimp only [rhoIso, p₀, R, T]; positivity)
  have hj1 : jump phiC phiR = 1 := by norm_num [jump_apply, phiC, phiR]
  have hj2 : jump phiL phiC = 1 := by norm_num [jump_apply, phiL, phiC]
  rw [hj1, hj2]
  linarith

/-- Concrete statement-level counterexample to Corollary 2.12 (`section2.tex:287-305`) for
`γ = 3 > 2`: with `K = 1`, `dx = 2`, `dt = 1`, `lamL = lamR = lam = 1`, and admissible states
`uL = ![1, 1, 1]`, `uC = ![1, 1, 1]`, `uR = ![1, 1, 15]` (all having velocity `v = 1`), the CFL
condition `dt ≤ dx / (2 * lam)` and wave-speed bounds hold, yet
`Real.stolarskyDiffMean 3 1 15 = 241 / 24`, giving `fR = 73 / 24`, `fL = 1`, updated
potential-temperature density `uC 2 - (dt / dx) * (fR - fL) = -1 / 48 < 0`, and negative updated
pressure `K * (uC 2 - (dt / dx) * (fR - fL)) ^ γ < 0`. -/
theorem counterexample_corollary2_12_fv_positivity_gamma_gt_two :
    let K : ℝ := 1
    let γ : ℝ := 3
    let dx : ℝ := 2
    let dt : ℝ := 1
    let lamL : ℝ := 1
    let lamR : ℝ := 1
    let lam : ℝ := 1
    let uL : Fin 3 → ℝ := ![1, 1, 1]
    let uC : Fin 3 → ℝ := ![1, 1, 1]
    let uR : Fin 3 → ℝ := ![1, 1, 15]
    let fR := Real.stolarskyDiffMean γ (uC 2) (uR 2) *
      arithMean (velocity1D uC) (velocity1D uR) - (lamR / 2) * jump (uC 2) (uR 2)
    let fL := Real.stolarskyDiffMean γ (uL 2) (uC 2) *
      arithMean (velocity1D uL) (velocity1D uC) - (lamL / 2) * jump (uL 2) (uC 2)
    1 < γ ∧ 0 < K ∧ 0 < dx ∧ 0 ≤ dt ∧
      uL ∈ admissibleSet1D ∧ uC ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧
      max |velocity1D uL| |velocity1D uC| ≤ lamL ∧
      max |velocity1D uC| |velocity1D uR| ≤ lamR ∧
      max lamL lamR ≤ lam ∧ 0 < lam ∧ dt ≤ dx / (2 * lam) ∧
      Real.stolarskyDiffMean γ (uC 2) (uR 2) = 241 / 24 ∧
      uC 2 - (dt / dx) * (fR - fL) = -1 / 48 ∧
      uC 2 - (dt / dx) * (fR - fL) < 0 ∧
      K * (uC 2 - (dt / dx) * (fR - fL)) ^ γ < 0 := by
  dsimp only
  have hS : Real.stolarskyDiffMean 3 1 15 = 241 / 24 := by
    rw [Real.stolarskyDiffMean_of_ne (by norm_num) zero_le_one (by norm_num) (by norm_num)]
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    have h2 : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, h3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hS1 : Real.stolarskyDiffMean 3 1 1 = 1 :=
    Real.stolarskyDiffMean_self (by norm_num) zero_le_one
  have hvL : velocity1D ![1, 1, 1] = 1 := by simp [velocity1D_apply]
  have hvR : velocity1D ![1, 1, 15] = 1 := by simp [velocity1D_apply]
  have hupd :
      (![1, 1, 1] : Fin 3 → ℝ) 2 - (1 / 2 : ℝ) *
        ((Real.stolarskyDiffMean 3 ((![1, 1, 1] : Fin 3 → ℝ) 2) ((![1, 1, 15] : Fin 3 → ℝ) 2) *
          arithMean (velocity1D ![1, 1, 1]) (velocity1D ![1, 1, 15]) -
            (1 / 2 : ℝ) * jump ((![1, 1, 1] : Fin 3 → ℝ) 2) ((![1, 1, 15] : Fin 3 → ℝ) 2)) -
          (Real.stolarskyDiffMean 3 ((![1, 1, 1] : Fin 3 → ℝ) 2) ((![1, 1, 1] : Fin 3 → ℝ) 2) *
            arithMean (velocity1D ![1, 1, 1]) (velocity1D ![1, 1, 1]) -
              (1 / 2 : ℝ) * jump ((![1, 1, 1] : Fin 3 → ℝ) 2) ((![1, 1, 1] : Fin 3 → ℝ) 2))) =
      -1 / 48 := by
    simp only [Matrix.cons_val, hvL, hvR, arithMean_self, jump_apply, hS, hS1]; norm_num
  have hpNeg : (1 : ℝ) * (-1 / 48 : ℝ) ^ (3 : ℝ) < 0 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨by norm_num, zero_lt_one, by norm_num, zero_le_one,
    by simp [admissibleSet1D_def], by simp [admissibleSet1D_def], by simp [admissibleSet1D_def],
    by rw [hvL]; norm_num, by rw [hvL, hvR]; norm_num, by norm_num, zero_lt_one, by norm_num,
    by simpa using hS, hupd, by linarith, by rw [hupd]; exact hpNeg⟩

/-- Direct negated universal statement for Corollary 2.12 (`section2.tex:287-305`): without
restricting `γ ≤ 2`, the first-order finite-volume update with local Lax–Friedrichs dissipation
and the Stolarsky potential-temperature flux `f^{num}_{ρθ} = ⦃ρθ⦄_γ ⦃v⦄ - (λ / 2) ⟦ρθ⟧` fails
to preserve non-negativity of `(ρθ)_i^{n+1}` and `K ((ρθ)_i^{n+1}) ^ γ` under `Δt ≤ Δx / (2λ)`.
-/
theorem refuted_corollary2_12_fv_positivity_gamma_gt_two :
    ¬ ∀ (K γ dx dt lamL lamR lam : ℝ) (uL uC uR : Fin 3 → ℝ),
      1 < γ → 0 < K → 0 < dx → 0 ≤ dt →
      uL ∈ admissibleSet1D → uC ∈ admissibleSet1D → uR ∈ admissibleSet1D →
      max |velocity1D uL| |velocity1D uC| ≤ lamL →
      max |velocity1D uC| |velocity1D uR| ≤ lamR →
      max lamL lamR ≤ lam → 0 < lam →
      dt ≤ dx / (2 * lam) →
      let fR := Real.stolarskyDiffMean γ (uC 2) (uR 2) *
        arithMean (velocity1D uC) (velocity1D uR) - (lamR / 2) * jump (uC 2) (uR 2)
      let fL := Real.stolarskyDiffMean γ (uL 2) (uC 2) *
        arithMean (velocity1D uL) (velocity1D uC) - (lamL / 2) * jump (uL 2) (uC 2)
      0 ≤ uC 2 - (dt / dx) * (fR - fL) ∧ 0 ≤ K * (uC 2 - (dt / dx) * (fR - fL)) ^ γ := by
  intro hAll
  rcases counterexample_corollary2_12_fv_positivity_gamma_gt_two with
    ⟨hγ, hK, hdx, hdt, huL, huC, huR, hlamL, hlamR, hlam, hlamPos, hcfl, _, _, hNeg, _⟩
  have hPos := hAll 1 3 2 1 1 1 1 ![1, 1, 1] ![1, 1, 1] ![1, 1, 15]
    hγ hK hdx hdt huL huC huR hlamL hlamR hlam hlamPos hcfl
  linarith [hPos.1]

open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin in
private lemma gllDiffMatrix_two_row_one :
    gllDiffMatrix 2 1 0 = -(1 / 2 : ℝ) ∧ gllDiffMatrix 2 1 1 = 0 ∧
      gllDiffMatrix 2 1 2 = (1 / 2 : ℝ) := by
  have hdiag : stiffnessMatrix (gllRefWeights 2) (gllDiffMatrix 2) 1 1 = 0 :=
    isFSBPOperator_gll_two.stiffness_diag_interior (by decide) (by decide) (by decide)
  rw [stiffnessMatrix_apply] at hdiag
  have h11 : gllDiffMatrix 2 1 1 = 0 :=
    (mul_eq_zero.mp hdiag).resolve_left (isFSBPOperator_gll_two.weight_pos 1).ne'
  have hrow : ∑ j : Fin 3, gllDiffMatrix 2 1 j = 0 := sum_gllDiffMatrix_row 2 1
  rw [Fin.sum_univ_three] at hrow
  have hex := congr_fun
    (isFSBPOperator_gll_two.exact (id_mem_polySubmodule (by decide : 1 ≤ 2))) 1
  have hx2 : gllRefNodes 2 2 = 1 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl]
    exact gllRefNodes_last (P := 2) (by decide)
  rw [nodalDeriv_id] at hex
  change Matrix.mulVec (gllDiffMatrix 2) (nodalEval (gllRefNodes 2) (fun t ↦ t)) 1 = 1 at hex
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hex
  simp only [nodalEval_apply, gllRefNodes_zero, gllRefNodes_two_one, hx2] at hex
  exact ⟨by linarith, h11, by linarith⟩

open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin in
/-- Separation theorem for the remaining volume non-conservative sign discrepancy between
`section4.tex:40-41` and `section4.tex:152-153` (matching `section5.tex:18`):
1. Dividing `section4.tex:152-153` (`rhsLine152`) by `ω i` (`ω i ≠ 0`) reproduces
   `nonconsFluxDiffRHS` identically for every `(N, m)`, weights `ω`, matrix `D`, fluxes, and nodal
   states.
2. On the 3-node GLL `P = 2` operator (`ω = gllRefWeights 2`, `D = gllDiffMatrix 2`) with the
   isothermal hydrostatic state (`K = 1`, `γ = 2`, `p₀ = 1`, `R = 1`, `T = 1`, `φ = ![0, 0, 1]`,
   `u_i = ![exp(-φ_i), 0, exp(-φ_i)^(1/2)]`, `w_i = ![u_i 0, u_i 1, u_i 2, φ_i]`), augmented
   Euler/TEC fluxes with `Real.logarithmicMean`, `gVol = ![0, ⦃ρ⦄_{log} ⟦φ⟧, 0, 0]`,
   `fSurfL = f (w 0)`, `fSurfR = f (w 2)`, and `gSurfL = gSurfR = 0`, every `u i ∈ admissibleSet1D`
   and `nonconsFluxDiffRHS` (`rhsLine152`) vanishes identically (`= 0`, exact hydrostatic
   well-balancedness), whereas `rhsLine40` (`section4.tex:40-41`) equals
   `Real.logarithmicMean 1 (Real.exp (-1)) ≠ 0` at the interior momentum component `(1, 1)`. -/
theorem counterexample_section4_dgsem1d_vol_sign :
    let rhsLine40 :
        ∀ {N m : ℕ}, (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ →
          ((Fin m → ℝ) → (Fin m → ℝ)) →
          ((Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) →
          ((Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) →
          (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) →
          (Fin N → Fin m → ℝ) → Fin N → Fin m → ℝ :=
      fun {N _} ω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c ↦
        (ω i)⁻¹ * (-∑ j : Fin N, 2 * (ω i * D i j) * fVol (u i) (u j) c +
          (if i.1 = N - 1 then f (u i) c else 0) - (if i.1 = 0 then f (u i) c else 0) +
          ∑ j : Fin N, (ω i * D i j) * gVol (u i) (u j) c -
          (if i.1 = N - 1 then fSurfR c else 0) + (if i.1 = 0 then fSurfL c else 0) -
          (if i.1 = N - 1 then gSurfR c / 2 else 0) + (if i.1 = 0 then gSurfL c / 2 else 0))
    let rhsLine152 :
        ∀ {N m : ℕ}, (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ →
          ((Fin m → ℝ) → (Fin m → ℝ)) →
          ((Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) →
          ((Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) →
          (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) →
          (Fin N → Fin m → ℝ) → Fin N → Fin m → ℝ :=
      fun {N _} ω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c ↦
        (ω i)⁻¹ * (-(∑ j : Fin N, 2 * (ω i * D i j) * fVol (u i) (u j) c -
            (if i.1 = N - 1 then f (u i) c else 0) + (if i.1 = 0 then f (u i) c else 0) +
            ∑ j : Fin N, (ω i * D i j) * gVol (u i) (u j) c) -
          ((if i.1 = N - 1 then fSurfR c else 0) - (if i.1 = 0 then fSurfL c else 0) +
            (if i.1 = N - 1 then gSurfR c / 2 else 0) - (if i.1 = 0 then gSurfL c / 2 else 0)))
    (∀ {N m : ℕ} (ω : Fin N → ℝ) (_ : ∀ i, ω i ≠ 0) (D : Matrix (Fin N) (Fin N) ℝ)
      (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol gVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
      (fSurfL fSurfR gSurfL gSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ)
      (i : Fin N) (c : Fin m),
      rhsLine152 ω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c =
        nonconsFluxDiffRHS ω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c) ∧
    (let ω : Fin 3 → ℝ := gllRefWeights 2
     let D : Matrix (Fin 3) (Fin 3) ℝ := gllDiffMatrix 2
     let phi : Fin 3 → ℝ := ![0, 0, 1]
     let u : Fin 3 → Fin 3 → ℝ :=
       fun i ↦ ![Real.exp (-phi i), 0, (Real.exp (-phi i)) ^ (1 / 2 : ℝ)]
     let w : Fin 3 → Fin 4 → ℝ := fun i ↦ ![u i 0, u i 1, u i 2, phi i]
     let proj : (Fin 4 → ℝ) → Fin 3 → ℝ := fun a ↦ ![a 0, a 1, a 2]
     let f : (Fin 4 → ℝ) → Fin 4 → ℝ := fun a ↦
       let f3 := eulerFluxTheta1D 1 2 (proj a)
       ![f3 0, f3 1, f3 2, 0]
     let fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := fun a b ↦
       let f3 := tecFlux1D 1 2
         (fun x y ↦ Real.logarithmicMean (x 0) (y 0) * arithMean (velocity1D x) (velocity1D y))
         (proj a) (proj b)
       ![f3 0, f3 1, f3 2, 0]
     let gVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := fun wL wR ↦
       ![0, Real.logarithmicMean (wL 0) (wR 0) * jump (wL 3) (wR 3), 0, 0]
     (∀ i : Fin 3, u i ∈ admissibleSet1D) ∧
       (∀ i : Fin 3, ∀ c : Fin 4,
         nonconsFluxDiffRHS ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w i c = 0) ∧
       rhsLine40 ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1 =
         Real.logarithmicMean 1 (Real.exp (-1)) ∧
       rhsLine40 ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1 ≠ 0) := by
  intro rhsLine40 rhsLine152
  have hEq152 :
      ∀ {N m : ℕ} (ω : Fin N → ℝ) (_ : ∀ i, ω i ≠ 0) (D : Matrix (Fin N) (Fin N) ℝ)
        (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol gVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
        (fSurfL fSurfR gSurfL gSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ)
        (i : Fin N) (c : Fin m),
        rhsLine152 ω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c =
          nonconsFluxDiffRHS ω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c := by
    intro N m ω hω D f fVol gVol fSurfL fSurfR gSurfL gSurfR u i c
    have hN : 0 < N := Fin.pos i
    have hvol : ∑ j : Fin N, 2 * (ω i * D i j) * fVol (u i) (u j) c =
        ω i * ∑ j : Fin N, 2 * D i j * fVol (u i) (u j) c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hgvol : ∑ j : Fin N, (ω i * D i j) * gVol (u i) (u j) c =
        ω i * ∑ j : Fin N, D i j * gVol (u i) (u j) c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbp : boundaryPenalty ω f fSurfL fSurfR u i c =
        (ω i)⁻¹ * ((if i.1 = N - 1 then f (u i) c else 0) - (if i.1 = 0 then f (u i) c else 0) -
          (if i.1 = N - 1 then fSurfR c else 0) + (if i.1 = 0 then fSurfL c else 0)) := by
      rw [boundaryPenalty_apply]; congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, boundaryMatrix_zero_zero, boundaryMatrix_zero_one,
        boundaryMatrix_one_zero, boundaryMatrix_one_one, boundaryRestriction_apply, Fin.isValue,
        surfaceDiffVec_zero_of_pos hN, surfaceDiffVec_one_of_pos hN, one_ne_zero, ↓reduceIte]
      split_ifs with h0 hN1 hN1
      · rw [show (⟨0, hN⟩ : Fin N) = i from Fin.ext h0.symm,
          show (⟨N - 1, by omega⟩ : Fin N) = i from Fin.ext hN1.symm]; ring
      · rw [show (⟨0, hN⟩ : Fin N) = i from Fin.ext h0.symm]; ring
      · rw [show (⟨N - 1, by omega⟩ : Fin N) = i from Fin.ext hN1.symm]; ring
      · ring
    have hnbp : nonconsBoundaryPenalty ω gSurfL gSurfR i c =
        (ω i)⁻¹ * ((if i.1 = 0 then gSurfL c / 2 else 0) -
          (if i.1 = N - 1 then gSurfR c / 2 else 0)) := by
      simp only [nonconsBoundaryPenalty_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      congr 1; split_ifs <;> simp [div_eq_inv_mul]
    dsimp only [rhsLine152]
    rw [nonconsFluxDiffRHS_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      fluxDiffVolume_apply_coord, nonconsFluxDiffVolume_apply_coord, hbp, hnbp, hvol, hgvol]
    have hwi : (ω i)⁻¹ * ω i = 1 := inv_mul_cancel₀ (hω i)
    linear_combination -(∑ j : Fin N, 2 * D i j * fVol (u i) (u j) c) * hwi -
      (∑ j : Fin N, D i j * gVol (u i) (u j) c) * hwi
  refine ⟨hEq152, ?_⟩
  intro ω D phi u w proj f fVol gVol
  have hωPos : ∀ i : Fin 3, 0 < ω i := isFSBPOperator_gll_two.weight_pos
  have hωNe : ∀ i : Fin 3, ω i ≠ 0 := fun i ↦ (hωPos i).ne'
  have hrow : ∀ i : Fin 3, ∑ j : Fin 3, D i j = 0 := sum_gllDiffMatrix_row 2
  have hD12 : D 1 2 = 1 / 2 := gllDiffMatrix_two_row_one.2.2
  have huAdm : ∀ i : Fin 3, u i ∈ admissibleSet1D := fun i ↦
    (mem_admissibleSet1D_iff (u i)).mpr ⟨Real.exp_pos _, Real.rpow_pos_of_pos (Real.exp_pos _) _⟩
  have hp : ∀ i : Fin 3, pressureTheta1D 1 2 (u i) = Real.exp (-phi i) := fun i ↦ by
    change 1 * ((Real.exp (-phi i)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Real.exp (-phi i)
    rw [one_mul, ← Real.rpow_mul (Real.exp_pos _).le, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one]
  have hfVol_eq : ∀ i j : Fin 3,
      fVol (w i) (w j) = ![0, (Real.exp (-phi i) + Real.exp (-phi j)) / 2, 0, 0] := fun i j ↦ by
    have hv : ∀ k : Fin 3, velocity1D (proj (w k)) = 0 := fun k ↦ by
      change (0 : ℝ) / Real.exp (-phi k) = 0; exact zero_div _
    let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun x y ↦ Real.logarithmicMean (x 0) (y 0) * arithMean (velocity1D x) (velocity1D y)
    have h0 : fVol (w i) (w j) 0 = 0 := (tecFlux1D_zero 1 2 fRho (proj (w i)) (proj (w j))).trans
      (by dsimp only [fRho]; rw [hv i, hv j, arithMean_self, mul_zero])
    have h1 : fVol (w i) (w j) 1 = (Real.exp (-phi i) + Real.exp (-phi j)) / 2 := by
      refine (tecFlux1D_one 1 2 fRho (proj (w i)) (proj (w j))).trans ?_
      dsimp only [fRho]; rw [hv i, hv j, arithMean_self, mul_zero, zero_add]
      change arithMean (pressureTheta1D 1 2 (u i)) (pressureTheta1D 1 2 (u j)) = _
      rw [hp i, hp j, arithMean_apply]
    have h2 : fVol (w i) (w j) 2 = 0 := (tecFlux1D_two 1 2 fRho (proj (w i)) (proj (w j))).trans
      (by rw [hv i, hv j, arithMean_self, mul_zero])
    ext c; rcases c with ⟨_ | _ | _ | _ | k, hk⟩
    · exact h0
    · exact h1
    · exact h2
    · rfl
    · omega
  have hgVol_one : ∀ i j : Fin 3,
      gVol (w i) (w j) 1 = Real.exp (-phi i) - Real.exp (-phi j) := fun i j ↦ by
    change Real.logarithmicMean (Real.exp (-phi i)) (Real.exp (-phi j)) * jump (phi i) (phi j) = _
    have hmul := Real.logarithmicMean_mul_sub_log (Real.exp_pos (-phi i)) (Real.exp_pos (-phi j))
    rw [Real.log_exp, Real.log_exp, show -phi i - -phi j = phi j - phi i by ring] at hmul
    rw [jump_apply]; exact hmul
  have hWB : ∀ i : Fin 3, ∀ c : Fin 4,
      nonconsFluxDiffRHS ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w i c = 0 := by
    intro i c
    rw [← hEq152 ω hωNe D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w i c]
    dsimp only [rhsLine152]
    have hbdy :
        (if i.1 = 3 - 1 then f (w i) c else 0) - (if i.1 = 0 then f (w i) c else 0) -
          (if i.1 = 3 - 1 then f (w 2) c else 0) + (if i.1 = 0 then f (w 0) c else 0) -
          (if i.1 = 3 - 1 then (0 : Fin 4 → ℝ) c / 2 else 0) +
          (if i.1 = 0 then (0 : Fin 4 → ℝ) c / 2 else 0) = 0 := by
      rw [show (0 : Fin 4 → ℝ) c / 2 = 0 by simp]
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl]; simp
      · simp
      · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl]; simp
      · omega
    have hvolSum :
        ∑ j : Fin 3, 2 * (ω i * D i j) * fVol (w i) (w j) c +
          ∑ j : Fin 3, (ω i * D i j) * gVol (w i) (w j) c = 0 := by
      rw [← Finset.sum_add_distrib]
      fin_cases c
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hfVol_eq i j]; change 2 * (ω i * D i j) * 0 + (ω i * D i j) * 0 = 0; ring
      · change ∑ j : Fin 3,
            (2 * (ω i * D i j) * fVol (w i) (w j) 1 + (ω i * D i j) * gVol (w i) (w j) 1) = 0
        have hterm : ∀ j : Fin 3,
            2 * (ω i * D i j) * fVol (w i) (w j) 1 + (ω i * D i j) * gVol (w i) (w j) 1 =
              (2 * ω i * Real.exp (-phi i)) * D i j := fun j ↦ by
          rw [hfVol_eq i j, hgVol_one i j]
          change 2 * (ω i * D i j) * ((Real.exp (-phi i) + Real.exp (-phi j)) / 2) +
            (ω i * D i j) * (Real.exp (-phi i) - Real.exp (-phi j)) = _
          ring
        simp_rw [hterm, ← Finset.mul_sum, hrow i, mul_zero]
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hfVol_eq i j]; change 2 * (ω i * D i j) * 0 + (ω i * D i j) * 0 = 0; ring
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hfVol_eq i j]; change 2 * (ω i * D i j) * 0 + (ω i * D i j) * 0 = 0; ring
    linear_combination -(ω i)⁻¹ * hvolSum + (ω i)⁻¹ * hbdy
  have h152_11 : rhsLine152 ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1 = 0 := by
    rw [hEq152 ω hωNe D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1]; exact hWB 1 1
  have hdiff :
      rhsLine40 ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1 -
        rhsLine152 ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1 =
      2 * ∑ j : Fin 3, D 1 j * gVol (w 1) (w j) 1 := by
    dsimp only [rhsLine40, rhsLine152]
    have hgvol : ∑ j : Fin 3, (ω 1 * D 1 j) * gVol (w 1) (w j) 1 =
        ω 1 * ∑ j : Fin 3, D 1 j * gVol (w 1) (w j) 1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hgvol]
    linear_combination (2 * ∑ j : Fin 3, D 1 j * gVol (w 1) (w j) 1) * inv_mul_cancel₀ (hωNe 1)
  have hg0 : gVol (w 1) (w 0) 1 = 0 := by
    change Real.logarithmicMean (w 1 0) (w 0 0) * jump 0 0 = 0; rw [jump_self, mul_zero]
  have hg1 : gVol (w 1) (w 1) 1 = 0 := by
    change Real.logarithmicMean (w 1 0) (w 1 0) * jump 0 0 = 0; rw [jump_self, mul_zero]
  have hg2 : gVol (w 1) (w 2) 1 = Real.logarithmicMean 1 (Real.exp (-1)) := by
    change Real.logarithmicMean (Real.exp (-0)) (Real.exp (-1)) * jump 0 1 = _
    rw [neg_zero, Real.exp_zero, jump_apply, sub_zero, mul_one]
  have h40_eq : rhsLine40 ω D f fVol gVol (f (w 0)) (f (w 2)) 0 0 w 1 1 =
      Real.logarithmicMean 1 (Real.exp (-1)) := by
    have hsum : 2 * ∑ j : Fin 3, D 1 j * gVol (w 1) (w j) 1 =
        Real.logarithmicMean 1 (Real.exp (-1)) := by
      rw [Fin.sum_univ_three, hg0, hg1, hg2, mul_zero, mul_zero, zero_add, zero_add, hD12]; ring
    linarith [hdiff, h152_11, hsum]
  exact ⟨huAdm, hWB, h40_eq, by rw [h40_eq]; exact (Real.logarithmicMean_pos zero_lt_one
    (Real.exp_pos _)).ne'⟩

end Papers.arxiv_2509_10311
