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

public import Papers.arxiv_2509_10311.Section2Properties

/-!
# Section 2 Summary: Continuous Lemma 2.8, Dry-Air Witness, and Table 1

Continuation of Section 2 (`section2.tex`) of Artiano, Knoth,
Spichtinger, and Ranocha (`arXiv:2509.10311`) under standard Lean axioms:

- **Continuous diagonal extensions of Lemmas 2.8 and 2.10** (`section2.tex:130-167, 199-235`):
  `ec_pep_no_pressure_density_of_const_v_continuous`,
  `ec_pep_kep_no_pressure_density_of_const_v_continuous`, and `ec_tec_pep_of_const_v_continuous`,
  extending the constant-velocity flux formulas across the diagonal `θ_L = θ_R` via continuity
  within `admissibleSet1D`.
- **Atmospheric dry-air non-vacuity witness**: `dryAir_section2_fluxes_witness`.
- **Table 1 separation and classification**:
  `not_isTECFlux_ecFlux1D_logMean`, `not_isECFlux_tecFlux1D_logMean`,
  `etecFlux1D_density_depends_on_pressure`, `not_isPEPFlux_ecFlux1D_arithMean`, and
  `table1_summary_fluxes`.
-/

public section

open NumericalAnalysis.SummationByParts
open scoped Topology

namespace Papers.arxiv_2509_10311

/-! ### 1. Continuous Diagonal Extension of Lemma 2.8 -/

section ContinuousLemma28

private lemma continuousAt_logarithmicMean_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun x : ℝ ↦ Real.logarithmicMean a x) b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [ContinuousAt, Real.logarithmicMean_self ha.le]
    have hle : (fun x : ℝ ↦ min a x) ≤ᶠ[𝓝 a] fun x ↦ Real.logarithmicMean a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.min_le_logarithmicMean ha.le hx.le
    have hge : (fun x : ℝ ↦ Real.logarithmicMean a x) ≤ᶠ[𝓝 a] fun x ↦ max a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.logarithmicMean_le_max ha.le hx.le
    have hmin : Filter.Tendsto (fun x : ℝ ↦ min a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).min continuous_id).tendsto a
    have hmax : Filter.Tendsto (fun x : ℝ ↦ max a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).max continuous_id).tendsto a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax hle hge
  · have hden_ne : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hab (Real.log_injOn_pos ha hb h))
    have hcont : ContinuousAt
        (fun x : ℝ ↦ (a - x) / (Real.log a - Real.log x)) b :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub (Real.continuousAt_log hb.ne')) hden_ne
    refine hcont.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hb, isOpen_ne.mem_nhds hab.symm] with x hx hxa
    exact (Real.logarithmicMean_of_pos_ne ha hx (Ne.symm hxa)).symm

/-- **Lemma 2.8** (full continuous form, `section2.tex:130-167`): for `1 < γ`, `0 < K`, and
ALL admissible states `uL, uR ∈ admissibleSet1D` with constant velocity `v_L = v_R` (including
the diagonal `θ_L = θ_R`), any consistent EC and PEP numerical flux continuous within
`admissibleSet1D` at `uR` whose density flux depends only on `(ρ_L, ρ_R, v)` satisfies
`f_ρ = ⦃ρ⦄_{log} v` and `f_{ρθ} = (⦃ρ⦄_{log} / ⦃1 / θ⦄_{log}) v`. -/
theorem ec_pep_no_pressure_density_of_const_v_continuous {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hPEP : IsPEPFlux K γ fNum)
    (hNoP : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      ∀ uL' ∈ admissibleSet1D, ∀ uR' ∈ admissibleSet1D,
      uL' 0 = uL 0 → uR' 0 = uR 0 →
      velocity1D uL = velocity1D uR →
      velocity1D uL' = velocity1D uL → velocity1D uR' = velocity1D uR →
      fNum uL uR 0 = fNum uL' uR' 0)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hCont : ContinuousWithinAt (fun y ↦ fNum uL y) admissibleSet1D uR) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL ∧
      fNum uL uR 2 =
        (Real.logarithmicMean (uL 0) (uR 0) /
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) * velocity1D uL := by
  have hBase := ec_pep_no_pressure_density_of_const_v hK hγ hCons hEC hPEP hNoP huL huR hv
  refine ⟨hBase.1, ?_⟩
  by_cases hne : uL 0 / uL 2 ≠ uR 0 / uR 2
  · exact hBase.2 hne
  · push Not at hne
    let uSeq : ℕ → Fin 3 → ℝ :=
      fun n ↦ ![uR 0 + 1 / ((n : ℝ) + 1), (uR 0 + 1 / ((n : ℝ) + 1)) * velocity1D uR, uR 2]
    have huSeqAdm : ∀ n : ℕ, uSeq n ∈ admissibleSet1D := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [uSeq]; linarith [huR.1], huR.2⟩
    have huSeqVel : ∀ n : ℕ, velocity1D uL = velocity1D (uSeq n) := by
      intro n
      have hpos : uR 0 + 1 / ((n : ℝ) + 1) ≠ 0 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith [huR.1]
      simp only [velocity1D_apply, uSeq, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_div_cancel_left₀ _ hpos]
      simpa only [velocity1D_apply] using hv
    have huSeqNe : ∀ n : ℕ, uL 0 / uL 2 ≠ uSeq n 0 / uSeq n 2 := by
      intro n hEq
      rw [hne] at hEq
      have h0Eq := (div_left_inj₀ huR.2.ne').mp hEq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [uSeq] at h0Eq
      linarith
    have huSeqLim : Filter.Tendsto uSeq Filter.atTop (𝓝 uR) := by
      rw [tendsto_pi_nhds]
      have h0Lim : Filter.Tendsto (fun n : ℕ ↦ uR 0 + 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (uR 0)) := by
        simpa using (tendsto_const_nhds (x := uR 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
      intro i
      fin_cases i
      · exact h0Lim
      · have h1Eq : uR 0 * velocity1D uR = uR 1 := by
          simp only [velocity1D_apply]
          exact mul_div_cancel₀ _ huR.1.ne'
        have h1Lim : Filter.Tendsto
            (fun n : ℕ ↦ (uR 0 + 1 / ((n : ℝ) + 1)) * velocity1D uR)
            Filter.atTop (𝓝 (uR 1)) := by
          rw [← h1Eq]
          exact h0Lim.mul tendsto_const_nhds
        exact h1Lim
      · exact tendsto_const_nhds
    have huSeqWithin : Filter.Tendsto uSeq Filter.atTop (𝓝[admissibleSet1D] uR) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uSeq huSeqLim
        (Filter.Eventually.of_forall huSeqAdm)
    have hLimF : Filter.Tendsto (fun n ↦ fNum uL (uSeq n)) Filter.atTop (𝓝 (fNum uL uR)) :=
      hCont.tendsto.comp huSeqWithin
    have hLim2 :
        Filter.Tendsto (fun n ↦ fNum uL (uSeq n) 2) Filter.atTop (𝓝 (fNum uL uR 2)) :=
      (continuous_apply (2 : Fin 3)).continuousAt.tendsto.comp hLimF
    have h0Lim : Filter.Tendsto (fun n : ℕ ↦ uSeq n 0) Filter.atTop (𝓝 (uR 0)) :=
      (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp huSeqLim
    have hThetaLim :
        Filter.Tendsto (fun n : ℕ ↦ uSeq n 0 / uSeq n 2) Filter.atTop (𝓝 (uR 0 / uR 2)) := by
      change Filter.Tendsto (fun n : ℕ ↦ uSeq n 0 / uR 2) Filter.atTop (𝓝 (uR 0 / uR 2))
      exact h0Lim.div_const (uR 2)
    have hLog0Lim : Filter.Tendsto (fun n ↦ Real.logarithmicMean (uL 0) (uSeq n 0))
        Filter.atTop (𝓝 (Real.logarithmicMean (uL 0) (uR 0))) :=
      (continuousAt_logarithmicMean_right huL.1 huR.1).tendsto.comp h0Lim
    have hLogThetaLim :
        Filter.Tendsto (fun n ↦ Real.logarithmicMean (uL 0 / uL 2) (uSeq n 0 / uSeq n 2))
          Filter.atTop (𝓝 (Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2))) :=
      (continuousAt_logarithmicMean_right
        (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)).tendsto.comp hThetaLim
    have hLogThetaNe : Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) ≠ 0 :=
      (Real.logarithmicMean_pos (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)).ne'
    have hLimRHS : Filter.Tendsto
        (fun n ↦ (Real.logarithmicMean (uL 0) (uSeq n 0) /
          Real.logarithmicMean (uL 0 / uL 2) (uSeq n 0 / uSeq n 2)) * velocity1D uL)
        Filter.atTop
        (𝓝 ((Real.logarithmicMean (uL 0) (uR 0) /
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) * velocity1D uL)) :=
      (hLog0Lim.div hLogThetaLim hLogThetaNe).mul tendsto_const_nhds
    have hEqSeq : (fun n ↦ fNum uL (uSeq n) 2) =
        (fun n ↦ (Real.logarithmicMean (uL 0) (uSeq n 0) /
          Real.logarithmicMean (uL 0 / uL 2) (uSeq n 0 / uSeq n 2)) * velocity1D uL) := by
      funext n
      exact (ec_pep_no_pressure_density_of_const_v hK hγ hCons hEC hPEP hNoP
        huL (huSeqAdm n) (huSeqVel n)).2 (huSeqNe n)
    rw [hEqSeq] at hLim2
    exact tendsto_nhds_unique hLim2 hLimRHS

/-- **Lemma 2.8** (full continuous three-component form, `section2.tex:130-167`): for `1 < γ`,
`0 < K`, and ALL admissible states `uL, uR ∈ admissibleSet1D` with constant velocity
`v_L = v_R` (including `θ_L = θ_R`), any consistent EC, KEP, and PEP numerical flux continuous
within `admissibleSet1D` at `uR` whose density flux is independent of pressure satisfies
`f_ρ = ⦃ρ⦄_{log} v`, `f_{ρv} = f_ρ v + ⦃p⦄`, and
`f_{ρθ} = (⦃ρ⦄_{log} / ⦃1 / θ⦄_{log}) v`. -/
theorem ec_pep_kep_no_pressure_density_of_const_v_continuous {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hKEP : IsKEPFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    (hNoP : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      ∀ uL' ∈ admissibleSet1D, ∀ uR' ∈ admissibleSet1D,
      uL' 0 = uL 0 → uR' 0 = uR 0 →
      velocity1D uL = velocity1D uR →
      velocity1D uL' = velocity1D uL → velocity1D uR' = velocity1D uR →
      fNum uL uR 0 = fNum uL' uR' 0)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hCont : ContinuousWithinAt (fun y ↦ fNum uL y) admissibleSet1D uR) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL ∧
      fNum uL uR 1 =
        fNum uL uR 0 * velocity1D uL +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) ∧
      fNum uL uR 2 =
        (Real.logarithmicMean (uL 0) (uR 0) /
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) * velocity1D uL := by
  have hbase := ec_pep_no_pressure_density_of_const_v_continuous hK hγ hCons hEC hPEP hNoP
    huL huR hv hCont
  refine ⟨hbase.1, ?_, hbase.2⟩
  have hkep := hKEP uL huL uR huR
  rw [← hv, arithMean_self] at hkep
  linarith

/-- **Lemma 2.10** (full continuous form, `section2.tex:199-235`): for `1 < γ`, `0 < K`, and
ALL admissible states `uL, uR ∈ admissibleSet1D` with constant velocity `v_L = v_R` (including
the diagonal `θ_L = θ_R`), any EC, TEC, and PEP numerical flux continuous within `admissibleSet1D`
at `uR` agrees with `etecFlux1D K γ` in the density and potential-temperature components. -/
theorem ec_tec_pep_of_const_v_continuous {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hEC : IsECFlux fNum) (hTEC : IsTECFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hCont : ContinuousWithinAt (fun y ↦ fNum uL y) admissibleSet1D uR) :
    fNum uL uR 0 = etecFlux1D K γ uL uR 0 ∧ fNum uL uR 2 = etecFlux1D K γ uL uR 2 := by
  have h2 : fNum uL uR 2 = etecFlux1D K γ uL uR 2 := by
    rw [tec_rhotheta_of_const_v hK hγ hTEC hPEP huL huR hv]
    simp only [etecFlux1D_two, hv, arithMean_self]
  refine ⟨?_, h2⟩
  by_cases hne : uL 0 / uL 2 ≠ uR 0 / uR 2
  · exact (ec_tec_pep_of_const_v hK hγ hEC hTEC hPEP huL huR hv hne).1
  · push Not at hne
    let uSeq : ℕ → Fin 3 → ℝ :=
      fun n ↦ ![uR 0 + 1 / ((n : ℝ) + 1), (uR 0 + 1 / ((n : ℝ) + 1)) * velocity1D uR, uR 2]
    have huSeqAdm : ∀ n : ℕ, uSeq n ∈ admissibleSet1D := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [uSeq]; linarith [huR.1], huR.2⟩
    have huSeqVel : ∀ n : ℕ, velocity1D uL = velocity1D (uSeq n) := by
      intro n
      have hpos : uR 0 + 1 / ((n : ℝ) + 1) ≠ 0 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith [huR.1]
      simp only [velocity1D_apply, uSeq, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_div_cancel_left₀ _ hpos]
      simpa only [velocity1D_apply] using hv
    have huSeqNe : ∀ n : ℕ, uL 0 / uL 2 ≠ uSeq n 0 / uSeq n 2 := by
      intro n hEq
      rw [hne] at hEq
      have h0Eq := (div_left_inj₀ huR.2.ne').mp hEq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [uSeq] at h0Eq
      linarith
    have huSeqLim : Filter.Tendsto uSeq Filter.atTop (𝓝 uR) := by
      rw [tendsto_pi_nhds]
      have h0Lim : Filter.Tendsto (fun n : ℕ ↦ uR 0 + 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (uR 0)) := by
        simpa using (tendsto_const_nhds (x := uR 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
      intro i
      fin_cases i
      · exact h0Lim
      · have h1Eq : uR 0 * velocity1D uR = uR 1 := by
          simp only [velocity1D_apply]
          exact mul_div_cancel₀ _ huR.1.ne'
        have h1Lim : Filter.Tendsto
            (fun n : ℕ ↦ (uR 0 + 1 / ((n : ℝ) + 1)) * velocity1D uR)
            Filter.atTop (𝓝 (uR 1)) := by
          rw [← h1Eq]
          exact h0Lim.mul tendsto_const_nhds
        exact h1Lim
      · exact tendsto_const_nhds
    have huSeqWithin : Filter.Tendsto uSeq Filter.atTop (𝓝[admissibleSet1D] uR) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uSeq huSeqLim
        (Filter.Eventually.of_forall huSeqAdm)
    have hLimF : Filter.Tendsto (fun n ↦ fNum uL (uSeq n)) Filter.atTop (𝓝 (fNum uL uR)) :=
      hCont.tendsto.comp huSeqWithin
    have hLim0 :
        Filter.Tendsto (fun n ↦ fNum uL (uSeq n) 0) Filter.atTop (𝓝 (fNum uL uR 0)) :=
      (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hLimF
    have hLimE : Filter.Tendsto (fun n ↦ etecFlux1D K γ uL (uSeq n)) Filter.atTop
        (𝓝 (etecFlux1D K γ uL uR)) :=
      (continuousOn_etecFlux1D K hγ huL uR huR).tendsto.comp huSeqWithin
    have hLimE0 :
        Filter.Tendsto (fun n ↦ etecFlux1D K γ uL (uSeq n) 0) Filter.atTop
          (𝓝 (etecFlux1D K γ uL uR 0)) :=
      (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hLimE
    have hEqSeq :
        (fun n ↦ fNum uL (uSeq n) 0) = (fun n ↦ etecFlux1D K γ uL (uSeq n) 0) := by
      funext n
      exact (ec_tec_pep_of_const_v hK hγ hEC hTEC hPEP
        huL (huSeqAdm n) (huSeqVel n) (huSeqNe n)).1
    rw [hEqSeq] at hLim0
    exact tendsto_nhds_unique hLim0 hLimE0

end ContinuousLemma28

/-! ### 2. Atmospheric Dry-Air Non-Vacuity Witness -/

section Witnesses

/-- Concrete dry-air atmospheric non-vacuity witness (`γ = 7 / 5`, `R = 287`, `p₀ = 100000`)
instantiating Section 2 properties: KEP and PEP for `tecFlux1D`, `ecFlux1D`, and `etecFlux1D`,
continuity of `etecFlux1D` on `admissibleSet1D`, non-trivial constant-pressure perturbation
`const_p_perturbation_is_ec_tec_kep_pep`, and discrete potential-temperature and pressure
non-negativity under the CFL condition (`fv_pressure_positivity_of_stolarskyFlux`). -/
theorem dryAir_section2_fluxes_witness :
    let γ : ℝ := 7 / 5
    let R : ℝ := 287
    let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ
    let dx : ℝ := 1
    let dt : ℝ := 1 / 30
    let lamL : ℝ := 14
    let lamR : ℝ := 15
    let uL : Fin 3 → ℝ := ![1, 10, 300]
    let uC : Fin 3 → ℝ := ![11 / 10, 15, 330]
    let uR : Fin 3 → ℝ := ![6 / 5, 18, 372]
    let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ arithMean (a 1) (b 1)
    let fRhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun a b ↦ Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)
    let χ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun a b ↦ (a 0 + b 0) * (velocity1D a - velocity1D b) ^ 2
    let fPert := ecFlux1D K γ
      (fun a b ↦
        Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b) + χ a b)
    let fR :=
      Real.stolarskyDiffMean γ (uC 2) (uR 2) * arithMean (velocity1D uC) (velocity1D uR) -
        (lamR / 2) * jump (uC 2) (uR 2)
    let fL :=
      Real.stolarskyDiffMean γ (uL 2) (uC 2) * arithMean (velocity1D uL) (velocity1D uC) -
        (lamL / 2) * jump (uL 2) (uC 2)
    0 < K ∧
      (uL ∈ admissibleSet1D ∧ uC ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D) ∧
      (uL ≠ uC ∧ uC ≠ uR) ∧
      IsKEPFlux K γ (tecFlux1D K γ fRho) ∧
      IsPEPFlux K γ (tecFlux1D K γ fRho) ∧
      IsKEPFlux K γ (ecFlux1D K γ fRhoLog) ∧
      IsPEPFlux K γ (ecFlux1D K γ fRhoLog) ∧
      IsKEPFlux K γ (etecFlux1D K γ) ∧
      IsPEPFlux K γ (etecFlux1D K γ) ∧
      ContinuousOn (fun y ↦ etecFlux1D K γ uL y) admissibleSet1D ∧
      ((∀ u ∈ admissibleSet1D, fPert u u = eulerFluxTheta1D K γ u) ∧
        (∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, fPert a b = fPert b a) ∧
        IsECFlux fPert ∧ IsKEPFlux K γ fPert ∧ IsPEPFlux K γ fPert) ∧
      (0 ≤ uC 2 - (dt / dx) * (fR - fL) ∧
        0 ≤ K * (uC 2 - (dt / dx) * (fR - fL)) ^ γ) := by
  dsimp only
  set γ : ℝ := 7 / 5
  set R : ℝ := 287
  set p₀ : ℝ := 100000
  set K : ℝ := eosConst p₀ R γ
  have hK : 0 < K := eosConst_pos (by norm_num) (by norm_num)
  have hγ1 : 1 < γ := by norm_num [γ]
  have hγ2 : γ ≤ 2 := by norm_num [γ]
  have huL : (![1, 10, 300] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huC : (![11 / 10, 15, 330] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huR : (![6 / 5, 18, 372] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huLC : (![1, 10, 300] : Fin 3 → ℝ) ≠ ![11 / 10, 15, 330] := by
    intro h; have h0 := congr_fun h 0; norm_num at h0
  have huCR : (![11 / 10, 15, 330] : Fin 3 → ℝ) ≠ ![6 / 5, 18, 372] := by
    intro h; have h0 := congr_fun h 0; norm_num at h0
  have hPert := const_p_perturbation_is_ec_tec_kep_pep hK hγ1
    (χ := fun a b ↦ (a 0 + b 0) * (velocity1D a - velocity1D b) ^ 2)
    (fun a _ b _ ↦ by ring)
    (fun a _ b _ hv ↦ by
      simp only [hv, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero])
  dsimp only at hPert
  have hlamL : max |velocity1D ![1, 10, 300]| |velocity1D ![11 / 10, 15, 330]| ≤ (14 : ℝ) := by
    simp only [velocity1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlamR : max |velocity1D ![11 / 10, 15, 330]| |velocity1D ![6 / 5, 18, 372]| ≤ (15 : ℝ) := by
    simp only [velocity1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hPos := fv_pressure_positivity_of_stolarskyFlux (lam := (15 : ℝ)) hγ1 hγ2 hK
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 30)
    huL huC huR hlamL hlamR (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hK, ⟨huL, huC, huR⟩, ⟨huLC, huCR⟩,
    isKEPFlux_tecFlux1D K γ _, isPEPFlux_tecFlux1D hK hγ1 _,
    isKEPFlux_ecFlux1D K γ _, isPEPFlux_ecFlux1D_of_logMean hK hγ1 (fun _ _ _ _ ↦ rfl),
    isKEPFlux_etecFlux1D K γ, isPEPFlux_etecFlux1D hK hγ1,
    continuousOn_etecFlux1D K hγ1 huL,
    ⟨hPert.1, hPert.2.1, hPert.2.2.2⟩,
    hPos⟩

end Witnesses

/-! ### 3. Table 1 Classification and Separation Theorems -/

section Table1Summary

private theorem ec_flux_density_eq_mul_logMean
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hEC : IsECFlux fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hne : uL 0 / uL 2 ≠ uR 0 / uR 2) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2 := by
  have haL : 0 < uL 0 / uL 2 := div_pos huL.1 huL.2
  have haR : 0 < uR 0 / uR 2 := div_pos huR.1 huR.2
  have hlog : Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) *
      jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) =
      jump (uL 0 / uL 2) (uR 0 / uR 2) := by
    simp only [jump_apply]
    have hmul := Real.logarithmicMean_mul_sub_log haL haR
    linarith
  have hec := hEC uL huL uR huR
  rw [← hlog] at hec
  have hfac : jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) *
      (fNum uL uR 0 - Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2) = 0 := by
    linarith
  have hjne : jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) ≠ 0 := by
    simp only [jump_apply, sub_ne_zero]
    exact fun h ↦ hne (Real.log_injOn_pos haL haR h.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hjne)

/-- Table 1 (`\label{summary_fluxes}`, `section2.tex:325`): for every `0 < K` and `1 < γ`,
`ecFlux1D K γ` with logarithmic density mean does not conserve `ρE` (`¬ IsTECFlux K γ`). -/
theorem not_isTECFlux_ecFlux1D_logMean {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    ¬ IsTECFlux K γ (ecFlux1D K γ (fun a b ↦
      Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b))) := by
  intro hTEC
  let uL : Fin 3 → ℝ := ![1, 1, 1]; let uR : Fin 3 → ℝ := ![2, 2, 4]
  have htec2 := tec_rhotheta_of_const_v hK hγ hTEC
    (isPEPFlux_ecFlux1D_of_logMean hK hγ (fun _ _ _ _ ↦ rfl)) (uL := uL)
    (by simp [admissibleSet1D_def, uL]) (uR := uR) (by simp [admissibleSet1D_def, uR])
    (by simp [velocity1D_apply, uL, uR])
  refine stolarskyDiffMean_ne_div_logarithmicMean_witness hγ ?_
  change Real.stolarskyDiffMean γ (1 : ℝ) 4 =
    Real.logarithmicMean 1 2 / Real.logarithmicMean (1 / 1) (2 / 4)
  have h1 : Real.stolarskyDiffMean γ (1 : ℝ) 4 = ecFlux1D K γ (fun a b ↦
      Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)) uL uR 2 := by
    simpa [uL, uR, velocity1D_apply] using htec2.symm
  rw [h1]; simp [ecFlux1D_two, uL, uR, velocity1D_apply]

/-- Table 1 (`\label{summary_fluxes}`, `section2.tex:326`): for every `K` and `1 < γ`,
`tecFlux1D K γ` with logarithmic density mean does not conserve `ρs` (`¬ IsECFlux`). -/
theorem not_isECFlux_tecFlux1D_logMean (K : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    ¬ IsECFlux (tecFlux1D K γ (fun a b ↦
      Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b))) := by
  intro hEC
  let uL : Fin 3 → ℝ := ![1, 1, 1]; let uR : Fin 3 → ℝ := ![2, 2, 4]
  have hec0 := ec_flux_density_eq_mul_logMean hEC (uL := uL) (by simp [admissibleSet1D_def, uL])
    (uR := uR) (by simp [admissibleSet1D_def, uR]) (by norm_num [uL, uR])
  have hlogPos : 0 < Real.logarithmicMean ((1 : ℝ) / 1) (2 / 4) :=
    Real.logarithmicMean_pos (by norm_num) (by norm_num)
  refine stolarskyDiffMean_ne_div_logarithmicMean_witness hγ ?_
  have h0 : Real.logarithmicMean (1 : ℝ) 2 =
      Real.logarithmicMean ((1 : ℝ) / 1) (2 / 4) * Real.stolarskyDiffMean γ (1 : ℝ) 4 := by
    simpa [tecFlux1D_zero, tecFlux1D_two, uL, uR, velocity1D_apply] using hec0
  change Real.stolarskyDiffMean γ (1 : ℝ) 4 =
    Real.logarithmicMean 1 2 / Real.logarithmicMean (1 / 1) (2 / 4)
  rw [h0, mul_div_cancel_left₀ _ hlogPos.ne']

private lemma etecFlux1D_zero_eval (K γ a b c d e f : ℝ) :
    etecFlux1D K γ (![a, b, c] : Fin 3 → ℝ) ![d, e, f] 0 = Real.stolarskyDiffMean γ c f *
      ((b / a + e / d) / 2) * Real.logarithmicMean (a / c) (d / f) := rfl

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    have hpow := pow_lt_pow_left₀ (Real.add_one_lt_exp (by norm_num : (1 / 8 : ℝ) ≠ 0))
      (by positivity) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp

/-- Table 1 (`\label{summary_fluxes}`, `section2.tex:330`): for every `0 < K` and `1 < γ`,
`etecFlux1D K γ · · 0` depends on pressure across admissible states with identical
`(ρ_L, ρ_R, v_L, v_R)` and distinct pressures. -/
theorem etecFlux1D_density_depends_on_pressure {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    let uL : Fin 3 → ℝ := ![1, 1, 1]; let uR : Fin 3 → ℝ := ![2, 2, 2]
    let uL' : Fin 3 → ℝ := ![1, 1, 4]; let uR' : Fin 3 → ℝ := ![2, 2, 128]
    uL ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D ∧ uL' ∈ admissibleSet1D ∧ uR' ∈ admissibleSet1D ∧
      uL' 0 = uL 0 ∧ uR' 0 = uR 0 ∧ velocity1D uL' = velocity1D uL ∧
        velocity1D uR' = velocity1D uR ∧
      pressureTheta1D K γ uL ≠ pressureTheta1D K γ uR ∧
        pressureTheta1D K γ uL' ≠ pressureTheta1D K γ uR' ∧
      pressureTheta1D K γ uL ≠ pressureTheta1D K γ uL' ∧
        pressureTheta1D K γ uR ≠ pressureTheta1D K γ uR' ∧
      etecFlux1D K γ uL uR 0 ≠ etecFlux1D K γ uL' uR' 0 := by
  dsimp only
  have hPresNe : ∀ {a b : ℝ}, 0 < a → 0 < b → a < b → K * a ^ γ ≠ K * b ^ γ := by
    intro a b ha _ hab heq
    have hpow := mul_left_cancel₀ hK.ne' heq
    exact (Real.rpow_lt_rpow ha.le hab (by linarith)).ne hpow
  refine ⟨by simp [admissibleSet1D_def], by simp [admissibleSet1D_def],
    by simp [admissibleSet1D_def], by simp [admissibleSet1D_def], rfl, rfl,
    by simp [velocity1D_apply], by simp [velocity1D_apply],
    hPresNe zero_lt_one (by norm_num) (by norm_num),
    hPresNe (by norm_num) (by norm_num) (by norm_num),
    hPresNe zero_lt_one (by norm_num) (by norm_num),
    hPresNe (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hLHS : etecFlux1D K γ (![1, 1, 1] : Fin 3 → ℝ) ![2, 2, 2] 0 =
      Real.stolarskyDiffMean γ 1 2 := by
    rw [etecFlux1D_zero_eval, show (1 : ℝ) / 1 = 1 by norm_num,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.logarithmicMean_self zero_le_one]
    ring
  have hLHS_lt : etecFlux1D K γ (![1, 1, 1] : Fin 3 → ℝ) ![2, 2, 2] 0 < 2 := by
    rw [hLHS]
    exact lt_of_lt_of_eq (Real.stolarskyDiffMean_lt_max hγ zero_le_one (by norm_num) (by norm_num))
      (by norm_num)
  have hRHS : etecFlux1D K γ (![1, 1, 4] : Fin 3 → ℝ) ![2, 2, 128] 0 =
      Real.stolarskyDiffMean γ 1 32 * Real.logarithmicMean 1 (1 / 16) := by
    rw [etecFlux1D_zero_eval,
      show (4 : ℝ) = 4 * 1 by norm_num, show (128 : ℝ) = 4 * 32 by norm_num,
      Real.stolarskyDiffMean_smul (by norm_num : (0 : ℝ) ≤ 4),
      show (1 : ℝ) / (4 * 1) = (1 / 4 : ℝ) * 1 by norm_num,
      show (2 : ℝ) / (4 * 32) = (1 / 4 : ℝ) * (1 / 16) by norm_num,
      Real.logarithmicMean_smul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
    ring
  have hlog2 := log_two_lt_three_fourths
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog32 : 31 / (5 * Real.log 2) < Real.stolarskyDiffMean γ 1 32 := by
    have hlt := Real.logarithmicMean_lt_stolarskyDiffMean hγ zero_le_one (by norm_num)
      (by norm_num : (1 : ℝ) ≠ 32)
    have hlm : Real.logarithmicMean 1 32 = 31 / (5 * Real.log 2) := by
      rw [Real.logarithmicMean_of_pos_ne zero_lt_one (by norm_num) (by norm_num),
        Real.log_one, show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hlog16 : Real.logarithmicMean 1 (1 / 16) = 15 / (64 * Real.log 2) := by
    rw [Real.logarithmicMean_of_pos_ne zero_lt_one (by norm_num) (by norm_num),
      Real.log_one, show (1 / 16 : ℝ) = (2 ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv,
      Real.log_pow]
    push_cast
    ring
  have hprod : (2 : ℝ) < Real.stolarskyDiffMean γ 1 32 * Real.logarithmicMean 1 (1 / 16) := by
    rw [hlog16]
    have hpos16 : 0 < 15 / (64 * Real.log 2) := by positivity
    have hmul := mul_lt_mul_of_pos_right hlog32 hpos16
    have hsq : (93 : ℝ) / (64 * (Real.log 2) ^ 2) =
        31 / (5 * Real.log 2) * (15 / (64 * Real.log 2)) := by
      field_simp; ring
    have hbound : (2 : ℝ) < 93 / (64 * (Real.log 2) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hsq2 : (Real.log 2) ^ 2 < (3 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hRHS_gt : 2 < etecFlux1D K γ (![1, 1, 4] : Fin 3 → ℝ) ![2, 2, 128] 0 := by
    rwa [hRHS]
  linarith

/-- Table 1 (`\label{summary_fluxes}`, `section2.tex:325`): for every `K` and `γ`,
`ecFlux1D K γ` with arithmetic momentum density flux `⦃ρv⦄` is not
pressure-equilibrium-preserving (`¬ IsPEPFlux K γ`). -/
theorem not_isPEPFlux_ecFlux1D_arithMean (K γ : ℝ) :
    ¬ IsPEPFlux K γ (ecFlux1D K γ (fun a b ↦ arithMean (a 1) (b 1))) := by
  intro hPEP
  have h2 := (hPEP ![1, 1, 1] (by simp [admissibleSet1D_def]) ![2, 2, 1]
    (by simp [admissibleSet1D_def]) (by simp [velocity1D_apply])
    (by simp [pressureTheta1D_apply])).2
  have hlogPos := Real.logarithmicMean_pos zero_lt_one zero_lt_two
  simp [ecFlux1D_two] at h2
  field_simp [hlogPos.ne'] at h2
  have hlt := Real.logarithmicMean_lt_stolarskyDiffMean
    (b := 2) (by norm_num : (1 : ℝ) < 2) zero_le_one (by norm_num) (by norm_num)
  rw [Real.stolarskyDiffMean_two zero_le_one (by norm_num)] at hlt
  linarith

private lemma isECFlux_ecFlux1D_aux (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsECFlux (ecFlux1D K γ fRho) := fun uL huL uR huR ↦ by
  have hpos := Real.logarithmicMean_pos (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)
  have hlog := Real.logarithmicMean_mul_sub_log (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)
  simp only [ecFlux1D_zero, ecFlux1D_two, jump_apply]
  field_simp [hpos.ne']; linear_combination fRho uL uR * (-hlog)

private lemma isTECFlux_tecFlux1D_aux {K γ : ℝ} (hγ : 1 < γ)
    (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsTECFlux K γ (tecFlux1D K γ fRho) := fun uL huL uR huR ↦ by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hsub : Real.stolarskyDiffMean γ (uL 2) (uR 2) * ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1)) =
      ((γ - 1) / γ) * ((uR 2) ^ γ - (uL 2) ^ γ) := by
    linear_combination -(Real.stolarskyDiffMean_mul_sub_rpow hγ huL.2.le huR.2.le)
  simp only [tecFlux1D_zero, tecFlux1D_one, tecFlux1D_two, velocity1D_apply,
    pressureTheta1D_apply, jump_apply, arithMean_apply]
  rw [mul_assoc (γ / (γ - 1) * K), ← mul_assoc ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1)),
    mul_comm ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1)), hsub]
  field_simp; ring

private lemma consistent_symmetric_ecFlux1D (K γ : ℝ) {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hCons : ∀ u ∈ admissibleSet1D, fRho u u = u 1)
    (hSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, fRho a b = fRho b a) :
    IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) (ecFlux1D K γ fRho) ∧
      IsSymmetricFlux admissibleSet1D (ecFlux1D K γ fRho) :=
  ⟨fun u hu ↦ by
    ext i; fin_cases i
    · exact hCons u hu
    · simp [hCons u hu, sq]; ring
    · simp [hCons u hu, Real.logarithmicMean_self (div_pos hu.1 hu.2).le]
      field_simp [hu.1.ne', hu.2.ne'],
  fun a ha b hb ↦ by
    ext i; fin_cases i
    · exact hSym a ha b hb
    · simp [hSym a ha b hb]; ring
    · simp [hSym a ha b hb, Real.logarithmicMean_comm]⟩

private lemma consistent_symmetric_tecFlux1D {K γ : ℝ} (hγ : 1 < γ)
    {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hCons : ∀ u ∈ admissibleSet1D, fRho u u = u 1)
    (hSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, fRho a b = fRho b a) :
    IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) (tecFlux1D K γ fRho) ∧
      IsSymmetricFlux admissibleSet1D (tecFlux1D K γ fRho) :=
  ⟨fun u hu ↦ by
    ext i; fin_cases i
    · exact hCons u hu
    · simp [hCons u hu, sq]; ring
    · simp [Real.stolarskyDiffMean_self hγ hu.2.le],
  fun a ha b hb ↦ by
    ext i; fin_cases i
    · exact hSym a ha b hb
    · simp [hSym a ha b hb]; ring
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, tecFlux1D_two, tecFlux1D_two,
        Real.stolarskyDiffMean_comm, arithMean_comm]⟩

private lemma etecFlux1D_table1_props {K γ : ℝ} (hγ : 1 < γ) :
    IsTECFlux K γ (etecFlux1D K γ) ∧
      IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) (etecFlux1D K γ) ∧
      IsSymmetricFlux admissibleSet1D (etecFlux1D K γ) := by
  let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 2) (b 2) *
    arithMean (velocity1D a) (velocity1D b) * Real.logarithmicMean (a 0 / a 2) (b 0 / b 2)
  have hEq : etecFlux1D K γ = tecFlux1D K γ fRho := by ext a b i; fin_cases i <;> rfl
  have hCS := consistent_symmetric_tecFlux1D (K := K) (fRho := fRho) hγ (fun u hu ↦ by
    simp [fRho, Real.stolarskyDiffMean_self hγ hu.2.le,
      Real.logarithmicMean_self (div_pos hu.1 hu.2).le]
    field_simp [hu.1.ne', hu.2.ne'])
    (fun a _ b _ ↦ by
      simp only [fRho, Real.stolarskyDiffMean_comm, arithMean_comm, Real.logarithmicMean_comm])
  rw [hEq]; exact ⟨isTECFlux_tecFlux1D_aux hγ fRho, hCS.1, hCS.2⟩

/-- **Table 1 Classification** (`\label{summary_fluxes}`, `section2.tex:314-334`): complete
classification of conserved variables and structural properties across `ecFlux1D K γ` with
`⦃ρ⦄_{log} ⦃v⦄`, `tecFlux1D K γ` with `⦃ρ⦄_{log} ⦃v⦄`, and `etecFlux1D K γ` for all
`0 < K` and `1 < γ`. -/
theorem table1_summary_fluxes {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    let fRhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun a b ↦ Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)
    let isConsSymm (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
      IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) f ∧ IsSymmetricFlux admissibleSet1D f
    let noPressureInDensity (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D, ∀ uL' ∈ admissibleSet1D,
        ∀ uR' ∈ admissibleSet1D, uL' 0 = uL 0 → uR' 0 = uR 0 →
        velocity1D uL' = velocity1D uL → velocity1D uR' = velocity1D uR → f uL uR 0 = f uL' uR' 0
    (¬ IsTECFlux K γ (ecFlux1D K γ fRhoLog) ∧ IsECFlux (ecFlux1D K γ fRhoLog) ∧
      isConsSymm (ecFlux1D K γ fRhoLog) ∧ IsKEPFlux K γ (ecFlux1D K γ fRhoLog) ∧
      (IsPEPFlux K γ (ecFlux1D K γ fRhoLog) ∧
        ¬ IsPEPFlux K γ (ecFlux1D K γ (fun a b ↦ arithMean (a 1) (b 1)))) ∧
      noPressureInDensity (ecFlux1D K γ fRhoLog)) ∧
    (IsTECFlux K γ (tecFlux1D K γ fRhoLog) ∧ ¬ IsECFlux (tecFlux1D K γ fRhoLog) ∧
      isConsSymm (tecFlux1D K γ fRhoLog) ∧ IsKEPFlux K γ (tecFlux1D K γ fRhoLog) ∧
      IsPEPFlux K γ (tecFlux1D K γ fRhoLog) ∧ noPressureInDensity (tecFlux1D K γ fRhoLog)) ∧
    (IsTECFlux K γ (etecFlux1D K γ) ∧ IsECFlux (etecFlux1D K γ) ∧
      isConsSymm (etecFlux1D K γ) ∧ IsKEPFlux K γ (etecFlux1D K γ) ∧
      IsPEPFlux K γ (etecFlux1D K γ) ∧ ¬ noPressureInDensity (etecFlux1D K γ)) := by
  intro fRhoLog isConsSymm noPressureInDensity
  have hConsLog : ∀ u ∈ admissibleSet1D, fRhoLog u u = u 1 := fun u hu ↦ by
    simp only [fRhoLog, Real.logarithmicMean_self hu.1.le, arithMean_self, velocity1D_apply]
    exact mul_div_cancel₀ _ hu.1.ne'
  have hSymLog : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, fRhoLog a b = fRhoLog b a :=
    fun a _ b _ ↦ by simp only [fRhoLog, Real.logarithmicMean_comm, arithMean_comm]
  refine ⟨⟨not_isTECFlux_ecFlux1D_logMean hK hγ, isECFlux_ecFlux1D_aux K γ fRhoLog,
    consistent_symmetric_ecFlux1D K γ hConsLog hSymLog, isKEPFlux_ecFlux1D K γ fRhoLog,
    ⟨isPEPFlux_ecFlux1D_of_logMean hK hγ (fun _ _ _ _ ↦ rfl),
      not_isPEPFlux_ecFlux1D_arithMean K γ⟩, fun _ _ _ _ _ _ _ _ h0L h0R hvL hvR ↦ by
      simp only [ecFlux1D_zero, fRhoLog, h0L, h0R, hvL, hvR]⟩,
    ⟨isTECFlux_tecFlux1D_aux hγ fRhoLog, not_isECFlux_tecFlux1D_logMean K hγ,
    consistent_symmetric_tecFlux1D hγ hConsLog hSymLog, isKEPFlux_tecFlux1D K γ fRhoLog,
    isPEPFlux_tecFlux1D hK hγ fRhoLog, fun _ _ _ _ _ _ _ _ h0L h0R hvL hvR ↦ by
      simp only [tecFlux1D_zero, fRhoLog, h0L, h0R, hvL, hvR]⟩,
    ⟨(etecFlux1D_table1_props hγ).1, fun uL huL uR huR ↦ by
      have hlog := Real.logarithmicMean_mul_sub_log (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)
      simp only [etecFlux1D_zero, etecFlux1D_two, jump_apply]
      linear_combination -(Real.stolarskyDiffMean γ (uL 2) (uR 2) *
        arithMean (velocity1D uL) (velocity1D uR)) * hlog,
    (etecFlux1D_table1_props hγ).2, isKEPFlux_etecFlux1D K γ,
    isPEPFlux_etecFlux1D hK hγ, fun hNoP ↦ ?_⟩⟩
  obtain ⟨huL, huR, huL', huR', h0L, h0R, hvL, hvR, _, _, _, _, hne⟩ :=
    etecFlux1D_density_depends_on_pressure hK hγ
  exact hne (hNoP _ huL _ huR _ huL' _ huR' h0L h0R hvL hvR)

end Table1Summary

end Papers.arxiv_2509_10311
