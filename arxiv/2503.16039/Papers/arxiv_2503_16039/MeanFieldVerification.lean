module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldVerificationBounds
public import Papers.arxiv_2503_16039.MultiAgentVerificationUpper

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_16039.MultiAgentPeerLevy
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Mean-Field Single-Type Verification Lemma

Section 3.2 (`\label{sec:mean_field_HJB}`, `Lemma 3.9`,
`main.tex` L990–1015) of arXiv:2503.16039v4 (Bank & Sedrakjan):

* Exponential-Lévy decomposition of type-`t` CRRA relative terminal utility against the closed-form
  mean-field geometric wealth `mfGeometricMeanWealth` (`mfRelUtility_ae_eq_expLevy`).
* Verification upper bound (`mfTypeObjective_integrable_and_le_valueFn`) over all admissible
  predictable strategies `φ_hat ∈ \bar{\mathcal{A}}^t`.
* Best-response attainment (`mfTypeObjective_bestResponse_eq_valueFn`) by the signal-driven strategy
  `mfBestResponse` and combined `𝕋`-almost-everywhere verification theorem `mfVerification`
  (`Lemma 3.9`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 3. Exponential-Lévy Decomposition and Verification (`Lemma 3.9`) -/

section MFVerification

theorem setIntegral_mfCommonPoisson_log_eq {T Ω Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [MeasurableSpace Ei] (𝕋 : Measure T) [SFinite 𝕋]
    (νi : Measure Ei) [SFinite νi] {τ : T → InvestorType (Ec × Ei)}
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {π : T → ℝ → ℝ} (hπ_m : Measurable (Function.uncurry π))
    (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (T_hor : ℝ≥0) (ω : Ω) :
    ∫ r in Set.Ioc 0 T_hor ×ˢ Set.univ,
        Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω) =
      ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
        Real.log (mfMeanJump 𝕋 νi τ π p.2.1) ∂(N ω) := by
  let πc : ℝ≥0 × (Ec × Ei) → ℝ≥0 × Ec := fun q ↦ (q.1, q.2.1)
  have hπc : Measurable πc := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hf_sm : StronglyMeasurable fun r : ℝ≥0 × Ec ↦ Real.log (mfMeanJump 𝕋 νi τ π r.2) :=
    (Real.measurable_log.comp
      ((measurable_mfMeanJump 𝕋 νi τ hη hζ hπ_m).comp measurable_snd)).stronglyMeasurable
  rw [mfCommonPoisson_def, setIntegral_map (measurableSet_Ioc.prod MeasurableSet.univ)
    hf_sm.aestronglyMeasurable hπc.aemeasurable]
  have hpre : πc ⁻¹' (Set.Ioc 0 T_hor ×ˢ Set.univ) = Set.Ioc 0 T_hor ×ˢ Set.univ := by
    ext q; simp [πc]
  rw [hpre]

/-- Almost-sure exponential-Lévy decomposition of type `t`'s relative CRRA terminal utility against
`mfGeometricMeanWealth`. -/
theorem mfRelUtility_ae_eq_expLevy {T Ω Ec Ei : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T_hor
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t) φ_hat) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    (fun ω ↦ relUtilityReal (τ t).α (τ t).θ
      (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
        N (τ t) φ_hat T_hor ω)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)) =ᵐ[P]
    fun ω ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor *
      Real.exp (∫ s in Set.Ioc 0 T_hor,
        mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : Bool,
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ mfVerifyCLin (τ t) k * φ_hat ((s, ω'), 0) +
            mfVerifyCConst 𝕋 τ π t k) T_hor ω) *
      Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
        Real.log (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ p.2)
          (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) := by
  classical
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have hB := hDrv.isFilteredIndepPreBrownian; have hB_cont := hDrv.ae_continuous
  have hN := hDrv.isPoissonRandomMeasure; have hN_indep := hDrv.indep_N_restrict
  have := hDrv.isProbabilityMeasure
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
  let W := fun k ↦ hB.coord_isFilteredPreBrownianReal k
  let c_fn (k : Bool) (s : ℝ≥0) (ω' : Ω) : ℝ :=
    mfVerifyCLin (τ t) k * φ_hat ((s, ω'), 0) + mfVerifyCConst 𝕋 τ π t k
  let l0 := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t 0
  let u0 := mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t 0
  have hbar0 : barPhi t 0 = Set.Icc l0 u0 := mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf t 0
  obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T_hor (barPhi t) φ_hat).mp
    hφ_adm
  let q : ℝ := 1 - (τ t).α
  let H_i : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (τ t).σ * φ_hat ((s, ω'), 0)
  let H_0 : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (τ t).σ₀ * φ_hat ((s, ω'), 0)
  let c0 : ℝ := mfVerifyCConst 𝕋 τ π t true
  have hLBI (c d : ℝ) : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ c * φ_hat ((s, ω'), 0) + d) :=
    BrownianIntegrable.locallyBrownianIntegrable
      ⟨isStronglyPredictable_lin_phi0 hφ_meas c d, fun _ ↦ MemLp.of_bound
        ((isStronglyPredictable_lin_phi0 hφ_meas c d).mono
          ℱ.predictable_le_prod).aestronglyMeasurable (|c| * max |l0| |u0| + |d|)
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact abs_lin_phi_le (hbar0 ▸ hφ0_all p.1 p.2))⟩
  have hWi_rpow := ((W false).stochasticExp_rpow_indist (hB_cont false)
    (by simpa only [H_i, add_zero] using hLBI (τ t).σ 0) q).ae_eq_eval T_hor
  have hW0_rpow := ((W true).stochasticExp_rpow_indist (hB_cont true)
    (by simpa only [H_0, add_zero] using hLBI (τ t).σ₀ 0) q).ae_eq_eval T_hor
  have hW0_c := ((W true).stochasticExp_const_indist (hB_cont true) c0).ae_eq_eval T_hor
  have hW0_mul := ((W true).stochasticExp_mul_indist (hB_cont true)
    (by simpa only [H_0, mul_assoc, add_zero] using hLBI (q * (τ t).σ₀) 0)
    (by simpa only [zero_mul, zero_add] using hLBI 0 c0)).ae_eq_eval T_hor
  obtain ⟨δ_p, _, f_maj, _, _, _, Bad, hδp_pos, _, _, _, hf_m, hf1, hf_int, _, _, _, _, _,
    hBad_m, hBad0, hBad, _⟩ := mfVerifyKernel_bounds hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  let L_jmp (e : Ec × Ei) : ℝ := |Real.log δ_p| + f_maj e
  have hL_int : Integrable L_jmp ν :=
    (integrable_const _).add ((hf_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _))
  have hae_L := ae_integrableOn_L_bound_poisson hN hN_indep (s := 0) (t := T_hor)
    (measurable_const.add hf_m) hL_int
  have hae_Bad := ae_poisson_null_of_null hN hN_indep T_hor hBad_m hBad0
  filter_upwards [hWi_rpow, hW0_rpow, hW0_c, hW0_mul, hae_L, hae_Bad] with
    ω hWi_r hW0_r hW0_c hW0_m hLω hBadω
  have hm_phi0 : Measurable fun s : ℝ≥0 ↦ φ_hat ((s, ω), 0) :=
    (hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hphi0_bd (s : ℝ≥0) : |φ_hat ((s, ω), 0)| ≤ max |l0| |u0| := by
    have hs := hbar0 ▸ hφ0_all s ω
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hs.1),
      hs.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hint_phi0 := integrableOn_Ioc_bound hm_phi0 hphi0_bd 0 T_hor
  have hint_phi0_sq := integrableOn_Ioc_bound (hm_phi0.pow_const 2) (fun s ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (neg_le_of_abs_le (hphi0_bd s)) (le_of_abs_le (hphi0_bd s))) 0 T_hor
  have hI_fin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T_hor)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  let E_x := ∫ s in Set.Ioc 0 T_hor, ((τ t).r + φ_hat ((s, ω), 0) * ((τ t).κ - (τ t).r)) ∂nnvolume
  let E_Jx := ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
    Real.log (1 + φ_hat ((p.1, ω), (τ t).ζ p.2) * (τ t).η p.2) ∂(N ω)
  let E_Jp := ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (mfMeanJump 𝕋 νi τ π p.2.1) ∂(N ω)
  let Si := (W false).stochasticExp H_i T_hor ω
  let S0 := (W true).stochasticExp H_0 T_hor ω
  let P_exp := mfMeanDrift 𝕋 τ π * (T_hor : ℝ) + mfMeanCommonVol 𝕋 τ π * B true T_hor ω + E_Jp
  have hAx_pos : 0 < Real.exp E_x * Si * S0 * Real.exp E_Jx :=
    mul_pos (mul_pos (mul_pos (Real.exp_pos _) ((W false).stochasticExp_pos _ _ _))
      ((W true).stochasticExp_pos _ _ _)) (Real.exp_pos _)
  have hX_split : multiAgentWealth (W false) (W true) N (τ t) φ_hat T_hor ω =
      (τ t).x₀ * (Real.exp E_x * Si * S0 * Real.exp E_Jx) := by
    rw [multiAgentWealth_def]; dsimp only [E_x, E_Jx, Si, S0, H_i, H_0]; ring
  have hpeer_ω : mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω =
      mfMeanX0 𝕋 τ * Real.exp P_exp := by
    rw [mfGeometricMeanWealth_def,
      setIntegral_mfCommonPoisson_log_eq 𝕋 νi hη hζ hπ_m N T_hor ω]
  rw [hX_split, hpeer_ω,
    relUtilityReal_mul_of_pos (τ t).x₀_pos (mfMeanX0_pos 𝕋 τ) hAx_pos (Real.exp_pos _)]
  have h1α : q ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
  have hV_eq : ((τ t).x₀ * mfMeanX0 𝕋 τ ^ (-(τ t).θ)) ^ q =
      mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor *
        q * Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) := by
    rw [mfValueFn_apply, relUtilityReal_apply]
    have h1α' : 1 - (τ t).α ≠ 0 := h1α; dsimp only [q]
    rw [show ((τ t).x₀ * mfMeanX0 𝕋 τ ^ (-(τ t).θ)) ^ (1 - (τ t).α) / (1 - (τ t).α) *
        Real.exp ((T_hor : ℝ) * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) *
        (1 - (τ t).α) *
        Real.exp (-((T_hor : ℝ) * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) =
        ((τ t).x₀ * mfMeanX0 𝕋 τ ^ (-(τ t).θ)) ^ (1 - (τ t).α) *
        (Real.exp ((T_hor : ℝ) * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) *
        Real.exp (-((T_hor : ℝ) * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))))
        by field_simp [h1α'],
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hAx_rel : q * relUtilityReal (τ t).α (τ t).θ (Real.exp E_x * Si * S0 * Real.exp E_Jx)
      (Real.exp P_exp) = Real.exp (E_x * q) * Si ^ q * S0 ^ q * Real.exp (E_Jx * q) *
        Real.exp (P_exp * (-(τ t).θ * q)) := by
    rw [one_sub_mul_relUtilityReal _ _ _ _ (τ t).α_ne_one, Real.mul_rpow hAx_pos.le
        (Real.rpow_pos_of_pos (Real.exp_pos _) (-(τ t).θ)).le,
      Real.mul_rpow (mul_pos (mul_pos (Real.exp_pos _) ((W false).stochasticExp_pos _ _ _))
        ((W true).stochasticExp_pos _ _ _)).le (Real.exp_pos _).le,
      Real.mul_rpow (mul_pos (Real.exp_pos _) ((W false).stochasticExp_pos _ _ _)).le
        ((W true).stochasticExp_pos _ _ _).le,
      Real.mul_rpow (Real.exp_pos _).le ((W false).stochasticExp_pos _ _ _).le,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, mul_assoc P_exp]
  have hWi_eq : Si ^ q = (W false).stochasticExp (c_fn false) T_hor ω *
      Real.exp ((q * (q - 1) / 2) * itoQuadVar H_i T_hor ω) := by
    simpa [Si, c_fn, H_i, q, mul_assoc] using hWi_r
  have hW0_eq : S0 ^ q * Real.exp (mfMeanCommonVol 𝕋 τ π * B true T_hor ω * (-(τ t).θ * q)) =
      (W true).stochasticExp (c_fn true) T_hor ω * Real.exp ((q * (q - 1) / 2) *
        itoQuadVar H_0 T_hor ω +
        itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T_hor ω +
        (1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ)) := by
    have hB0 : Real.exp (mfMeanCommonVol 𝕋 τ π * B true T_hor ω * (-(τ t).θ * q)) =
        (W true).stochasticExp (fun _ _ ↦ c0) T_hor ω *
          Real.exp ((1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ)) := by
      rw [hW0_c, exponentialMartingale_def, ← Real.exp_add]; congr 1
      dsimp only [c0]; rw [mfVerifyCConst_true]; ring
    have hc_fnt : c_fn true = (fun s ω' ↦ q * H_0 s ω') + fun _ _ ↦ c0 := by
      ext s ω'; simp only [Pi.add_apply, c_fn, H_0, c0, mfVerifyCLin_true, q]; ring
    rw [show S0 = (W true).stochasticExp H_0 T_hor ω from rfl, hW0_r, hB0,
      show (W true).stochasticExp (fun s ω' ↦ q * H_0 s ω') T_hor ω * Real.exp ((q * (q - 1) / 2) *
          itoQuadVar H_0 T_hor ω) * ((W true).stochasticExp (fun _ _ ↦ c0) T_hor ω *
          Real.exp ((1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ))) = ((W true).stochasticExp
        (fun s ω' ↦ q * H_0 s ω') T_hor ω * (W true).stochasticExp (fun _ _ ↦ c0) T_hor ω) *
        (Real.exp ((q * (q - 1) / 2) * itoQuadVar H_0 T_hor ω) *
          Real.exp ((1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ))) by ring,
      hW0_m, ← hc_fnt, mul_assoc, ← Real.exp_add, ← Real.exp_add, add_left_comm, ← add_assoc]
  have hprod_B : (∏ k : Bool, (W k).stochasticExp (c_fn k) T_hor ω) =
      (W true).stochasticExp (c_fn true) T_hor ω *
        (W false).stochasticExp (c_fn false) T_hor ω := Fintype.prod_bool _
  have hnotB : ∀ᵐ p : ℝ≥0 × (Ec × Ei) ∂(N ω), p ∉ Set.Ioc 0 T_hor ×ˢ Bad := by
    rw [ae_iff]; convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]
  have hae_not_Bad : ∀ᵐ p : ℝ≥0 × (Ec × Ei) ∂((N ω).restrict (Set.Ioc 0 T_hor ×ˢ Set.univ)),
      p.2 ∉ Bad :=
    (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
      (hnotB.mono fun p hp hIoc hbad ↦ hp ⟨hIoc.1, hbad⟩)
  have hlog_bd (x : ℝ) (e : Ec × Ei) (hlo : δ_p ≤ x) (hhi : x ≤ f_maj e) :
      0 < x ∧ |Real.log x| ≤ L_jmp e :=
    ⟨hδp_pos.trans_le hlo, by simpa [L_jmp, zero_mul, add_zero] using
      log_abs_le_of_rpow_bounds_thm hδp_pos le_rfl (hf1 e) (hf1 e) (by simpa using hlo) hhi⟩
  have hlog_1 (p : ℝ≥0 × (Ec × Ei)) (hp : p ∈ Set.Ioc 0 T_hor ×ˢ Set.univ) (hnb : p.2 ∉ Bad) :=
    let ⟨h_eq, _, _⟩ := (hBad p.2 hnb).2.2.1 _ (Or.inr ⟨p.2, rfl⟩) _ (hφ_mem p.1 hp.1.2 ω _)
    hlog_bd _ p.2 (h_eq rfl).1 (h_eq rfl).2
  have hlog_2 (p : ℝ≥0 × (Ec × Ei)) (hnb : p.2 ∉ Bad) :=
    hlog_bd _ p.2 (hBad p.2 hnb).1 (hBad p.2 hnb).2.1
  have hm_phi : Measurable fun p : ℝ≥0 × (Ec × Ei) ↦
      Real.log (1 + φ_hat ((p.1, ω), (τ t).ζ p.2) * (τ t).η p.2) :=
    Real.measurable_log.comp (measurable_const.add ((measurable_jump_kernel_pred_omega_thm
      (τ t).ζ_meas (fun e ↦ (Set.Finite.insert 0 ht'.2.2.2.1).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩))
      (G := fun _ φ _ ↦ φ) (fun _ _ ↦ measurable_fst) hφ_meas ω).mul
      ((τ t).η_meas.comp measurable_snd)))
  have hm_peer : Measurable fun p : ℝ≥0 × (Ec × Ei) ↦ Real.log (mfMeanJump 𝕋 νi τ π p.2.1) :=
    Real.measurable_log.comp ((measurable_mfMeanJump 𝕋 νi τ hη hζ hπ_m).comp
      (measurable_fst.comp measurable_snd))
  have hint_1 := hLω.mono' hm_phi.stronglyMeasurable.aestronglyMeasurable.restrict
    ((ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
      (hnotB.mono fun p hp hIoc ↦ by
        rw [Real.norm_eq_abs]; exact (hlog_1 p hIoc (fun hb ↦ hp ⟨hIoc.1, hb⟩)).2))
  have hint_2 := hLω.mono' hm_peer.stronglyMeasurable.aestronglyMeasurable.restrict
    (hae_not_Bad.mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact (hlog_2 p hp).2)
  have hpoi_comb : Real.exp (E_Jx * q) * Real.exp (E_Jp * (-(τ t).θ * q)) =
      Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (mfVerifyKernel 𝕋 νi τ π t
        ((τ t).ζ p.2) (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) := by
    dsimp only [E_Jx, E_Jp]
    rw [← Real.exp_add, mul_comm _ q, mul_comm _ (-(τ t).θ * q), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint_1.const_mul q) (hint_2.const_mul (-(τ t).θ * q))]
    congr 1; refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
      (hnotB.mono fun p hp hIoc ↦ ?_)
    have hnb : p.2 ∉ Bad := fun hb ↦ hp ⟨hIoc.1, hb⟩
    have ha_pos := (hlog_1 p hIoc hnb).1; have hb_pos := (hlog_2 p hnb).1
    simp only [mfVerifyKernel_apply, ↓reduceIte]
    rw [Real.log_mul (Real.rpow_pos_of_pos ha_pos _).ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.log_rpow ha_pos, Real.log_rpow hb_pos]
  let QV_rest := (q * (q - 1) / 2) * itoQuadVar H_i T_hor ω + ((q * (q - 1) / 2) *
    itoQuadVar H_0 T_hor ω + itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T_hor ω +
    (1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ))
  have hdr_comb : -((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) + E_x * q +
      mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q) + QV_rest =
      ∫ s in Set.Ioc 0 T_hor, mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t
        (φ_hat ((s, ω), 0)) ∂nnvolume := by
    have hqv_i : itoQuadVar H_i T_hor ω =
        ∫ s in Set.Ioc 0 T_hor, (τ t).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2 ∂nnvolume := by
      rw [itoQuadVar_apply]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only [H_i]; ring
    have hqv_0 : itoQuadVar H_0 T_hor ω =
        ∫ s in Set.Ioc 0 T_hor, (τ t).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2 ∂nnvolume := by
      rw [itoQuadVar_apply]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only [H_0]; ring
    have hcov_0 : itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T_hor ω =
        ∫ s in Set.Ioc 0 T_hor, (q * (τ t).σ₀ * c0) * φ_hat ((s, ω), 0) ∂nnvolume := by
      rw [itoCovariation_apply]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only [H_0]; ring
    have hconst_T (C : ℝ) : C * (T_hor : ℝ) = ∫ _s in Set.Ioc 0 T_hor, C ∂nnvolume := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
    have h_int1 := ((integrable_const ((τ t).r)).add
      (hint_phi0.mul_const ((τ t).κ - (τ t).r))).mul_const q
    have h_int2 := (hint_phi0_sq.const_mul ((τ t).σ ^ 2)).const_mul (q * (q - 1) / 2)
    have h_int3 := (hint_phi0_sq.const_mul ((τ t).σ₀ ^ 2)).const_mul (q * (q - 1) / 2)
    have h_int4 := hint_phi0.const_mul (q * (τ t).σ₀ * c0)
    dsimp only [QV_rest, E_x]; rw [hqv_i, hqv_0, hcov_0]
    let int1 := ∫ s in Set.Ioc 0 T_hor,
      ((τ t).r + φ_hat ((s, ω), 0) * ((τ t).κ - (τ t).r)) * q ∂nnvolume
    let int2 := ∫ s in Set.Ioc 0 T_hor,
      (q * (q - 1) / 2) * ((τ t).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2) ∂nnvolume
    let int3 := ∫ s in Set.Ioc 0 T_hor,
      (q * (q - 1) / 2) * ((τ t).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2) ∂nnvolume
    let int4 := ∫ s in Set.Ioc 0 T_hor, (q * (τ t).σ₀ * c0) * φ_hat ((s, ω), 0) ∂nnvolume
    rw [(integral_mul_const q _).symm, (integral_const_mul (q * (q - 1) / 2) _).symm,
      (integral_const_mul (q * (q - 1) / 2) _).symm]
    let C_t : ℝ := -q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t) + (1 / 2 : ℝ) * c0 ^ 2 +
      mfMeanDrift 𝕋 τ π * (-(τ t).θ * q)
    have hsplit : -((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) + int1 +
        mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q) +
        (int2 + (int3 + int4 + (1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ))) =
        (int1 + int2 + int3 + int4) + C_t * (T_hor : ℝ) := by dsimp only [C_t]; ring
    rw [hsplit, hconst_T C_t]
    have h_sum_int : ∫ s in Set.Ioc 0 T_hor,
        ((((τ t).r + φ_hat ((s, ω), 0) * ((τ t).κ - (τ t).r)) * q +
          (q * (q - 1) / 2) * ((τ t).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2)) +
          (q * (q - 1) / 2) * ((τ t).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2) +
          (q * (τ t).σ₀ * c0) * φ_hat ((s, ω), 0)) + C_t ∂nnvolume =
        (int1 + int2 + int3 + int4) + ∫ _s in Set.Ioc 0 T_hor, C_t ∂nnvolume := by
      have ha12 := integral_add h_int1 h_int2
      have ha123 := integral_add (h_int1.add h_int2) h_int3
      have ha1234 := integral_add ((h_int1.add h_int2).add h_int3) h_int4
      have ha12345 := integral_add (((h_int1.add h_int2).add h_int3).add h_int4)
        (integrable_const C_t)
      dsimp only [Pi.add_apply] at ha12 ha123 ha1234 ha12345
      dsimp only [int1, int2, int3, int4]; linarith
    rw [← h_sum_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [C_t, c0, q]; rw [mfVerifyDrift0_apply, mfMConst_def, mfVerifyCConst_true]; ring
  calc _ = mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor *
        Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) *
        (q * relUtilityReal (τ t).α (τ t).θ (Real.exp E_x * Si * S0 * Real.exp E_Jx)
          (Real.exp P_exp)) := by
        change ((τ t).x₀ * mfMeanX0 𝕋 τ ^ (-(τ t).θ)) ^ q *
          relUtilityReal (τ t).α (τ t).θ (Real.exp E_x * Si * S0 * Real.exp E_Jx)
            (Real.exp P_exp) = _
        rw [hV_eq]; ring
    _ = mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor *
        (Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) *
          Real.exp (E_x * q) * Real.exp (mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q))) *
        (Si ^ q * (S0 ^ q * Real.exp (mfMeanCommonVol 𝕋 τ π * B true T_hor ω * (-(τ t).θ * q)))) *
        (Real.exp (E_Jx * q) * Real.exp (E_Jp * (-(τ t).θ * q))) := by
        rw [hAx_rel]; dsimp only [P_exp]; simp only [add_mul, Real.exp_add]; ring
    _ = _ := by
        rw [hWi_eq, hW0_eq, show (W false).stochasticExp (c_fn false) T_hor ω *
            Real.exp ((q * (q - 1) / 2) * itoQuadVar H_i T_hor ω) * ((W true).stochasticExp
            (c_fn true) T_hor ω * Real.exp ((q * (q - 1) / 2) * itoQuadVar H_0 T_hor ω +
            itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T_hor ω +
            (1 / 2 : ℝ) * c0 ^ 2 * (T_hor : ℝ))) =
            (∏ k : Bool, (W k).stochasticExp (c_fn k) T_hor ω) * Real.exp QV_rest by
          rw [hprod_B]; dsimp only [QV_rest]; simp only [Real.exp_add]; ring, hpoi_comb]
        have hre : Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) *
            Real.exp (E_x * q) * Real.exp (mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q)) *
            ((∏ k : Bool, (W k).stochasticExp (c_fn k) T_hor ω) * Real.exp QV_rest) =
            Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) +
              E_x * q + mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q) + QV_rest) *
            ∏ k : Bool, (W k).stochasticExp (c_fn k) T_hor ω := by
          simp only [Real.exp_add]; ring
        rw [show mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor *
            (Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) *
              Real.exp (E_x * q) * Real.exp (mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q))) *
            ((∏ k : Bool, (W k).stochasticExp (c_fn k) T_hor ω) * Real.exp QV_rest) *
            Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (mfVerifyKernel 𝕋 νi τ π t
              ((τ t).ζ p.2) (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) =
            mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor *
            (Real.exp (-((T_hor : ℝ) * q * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))) *
              Real.exp (E_x * q) * Real.exp (mfMeanDrift 𝕋 τ π * (T_hor : ℝ) * (-(τ t).θ * q)) *
              ((∏ k : Bool, (W k).stochasticExp (c_fn k) T_hor ω) * Real.exp QV_rest)) *
            Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (mfVerifyKernel 𝕋 νi τ π t
              ((τ t).ζ p.2) (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) by ring, hre, hdr_comb]
        dsimp only [c_fn]; ring

private lemma mfValueFn_nonneg_of_lt_one {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei))
    [IsFiniteMeasure ν] (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) (hα : (τ t).α < 1) (T_hor : ℝ≥0) :
    0 ≤ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor := by
  rw [mfValueFn_apply, relUtilityReal_apply]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_pos (τ t).x₀_pos
    (Real.rpow_pos_of_pos (mfMeanX0_pos 𝕋 τ) _)).le _) (sub_pos.mpr hα).le) (Real.exp_pos _).le

private lemma mfValueFn_nonpos_of_one_lt {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei))
    [IsFiniteMeasure ν] (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) (hα : 1 < (τ t).α) (T_hor : ℝ≥0) :
    mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor ≤ 0 := by
  rw [mfValueFn_apply, relUtilityReal_apply]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg (mul_pos (τ t).x₀_pos (Real.rpow_pos_of_pos
      (mfMeanX0_pos 𝕋 τ) _)).le _) (sub_neg.mpr hα).le) (Real.exp_pos _).le

/-- **Single-type verification upper bound (`Lemma 3.9`, part 1)**:
for any good type `t : T` and admissible strategy `φ_hat ∈ \bar{\mathcal{A}}^t`, terminal CRRA
relative utility against `mfGeometricMeanWealth` is `P`-integrable and bounded above by
`mfValueFn`. -/
theorem mfTypeObjective_integrable_and_le_valueFn {T Ω Ec Ei : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T_hor
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t) φ_hat) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    Integrable (fun ω ↦ relUtilityReal (τ t).α (τ t).θ
      (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
        N (τ t) φ_hat T_hor ω)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)) P ∧
    ∫ ω, relUtilityReal (τ t).α (τ t).θ
      (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
        N (τ t) φ_hat T_hor ω)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P ≤
      mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor := by
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hfin := ht'.2.2.2.1
  have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
  let S := (Set.Finite.insert 0 hfin).toFinset
  have h0S : (0 : ℝ) ∈ S := (Set.Finite.mem_toFinset _).mpr (Set.mem_insert 0 _)
  have hζS (e : Ec × Ei) : (τ t).ζ e ∈ S := (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨e, rfl⟩)
  obtain ⟨_, c_lo, f_maj, M_maj, l, u, _, _, _, hc_lo, _, hf_m, hf1, hf_int, hM_m, hM_ge1,
    hM_int, hlu, hbar, _, _, _, hG_props⟩ :=
    mfVerifyKernel_bounds hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T_hor (barPhi t) φ_hat).mp
    hφ_adm
  have hφ_mem' : ∀ s ≤ T_hor, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z) :=
    fun s hs ω z hz ↦ hbar z hz ▸ hφ_mem s hs ω z
  have hφ0_all' : ∀ s ω, φ_hat ((s, ω), 0) ∈ Set.Icc (l 0) (u 0) :=
    fun s ω ↦ hbar 0 h0S ▸ hφ0_all s ω
  have hdrift0_cont : ContinuousOn (mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t)
      (Set.Icc (l 0) (u 0)) := (continuous_mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t).continuousOn
  obtain ⟨K_drift, hK_nn, hdrift_bd⟩ :=
    mfHJB_drift_bounds hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  let V₀ := mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor
  have hmain : Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor,
        mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : Bool,
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ mfVerifyCLin (τ t) k * φ_hat ((s, ω'), 0) +
            mfVerifyCConst 𝕋 τ π t k) T_hor ω) *
      Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
        Real.log (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ p.2)
          (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor,
        mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : Bool,
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ mfVerifyCLin (τ t) k * φ_hat ((s, ω'), 0) +
            mfVerifyCConst 𝕋 τ π t k) T_hor ω) *
      Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
        Real.log (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ p.2)
          (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
    rcases lt_or_gt_of_ne (τ t).α_ne_one with hlt | hgt
    · exact integral_predictableExpLevy_le_of_nonneg_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T_hor (τ t).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        (mfVerifyCLin (τ t)) (mfVerifyCConst 𝕋 τ π t) hdrift0_cont
        (fun z _ ↦ measurable_mfVerifyKernel 𝕋 νi τ hη hζ hπ_m t z) hc_lo (abs_nonneg _)
        hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM_m hM_ge1 (hM_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _)) hG_props
        (mfValueFn_nonneg_of_lt_one 𝕋 ν νi τ hη hζ barPhi π t hlt T_hor)
        fun ψ hψ ↦ (hdrift_bd ψ fun z hz ↦ hbar z hz ▸ hψ z hz).1 hlt
    · exact integral_predictableExpLevy_le_of_nonpos_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T_hor (τ t).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        hφ0_all' (mfVerifyCLin (τ t)) (mfVerifyCConst 𝕋 τ π t) hdrift0_cont
        (fun z _ ↦ measurable_mfVerifyKernel 𝕋 νi τ hη hζ hπ_m t z) hc_lo (abs_nonneg _)
        hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM_m hM_ge1 hM_int hG_props (mfValueFn_nonpos_of_one_lt 𝕋 ν νi τ hη hζ barPhi π t hgt T_hor)
        hK_nn fun ψ hψ ↦ (hdrift_bd ψ fun z hz ↦ hbar z hz ▸ hψ z hz).2 hgt
  have hae := mfRelUtility_ae_eq_expLevy hlam hDrv hadm hc₀ ht haFin hbFin haInf hbInf hπ hφ_adm
  exact ⟨hmain.1.congr hae.symm, (integral_congr_ae hae).trans_le hmain.2⟩

/-- **Single-type best-response attainment (`Lemma 3.9`, part 2)**:
for any good type `t : T`, the signal-driven best response `mfBestResponse 𝕋 ν νi τ hη hζ barPhi
f_off π t` is admissible in `\bar{\mathcal{A}}^t` and attains `mfValueFn`. -/
theorem mfTypeObjective_bestResponse_eq_valueFn {T Ω Ec Ei : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {f_off : T → ℝ → ℝ} (hf_off_meas : Measurable (f_off t))
    (hf_off_mem : ∀ z ∉ insert 0 (Set.range (τ t).ζ),
      f_off t z ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    let π_star := mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t
    IsAdmissibleTypeStrategy ℱ T_hor (barPhi t) (signalDrivenLift Ω π_star) ∧
      ∫ ω, relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
          N (τ t) (signalDrivenLift Ω π_star) T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P =
      mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor := by
  classical
  dsimp only
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let π_star := mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hfin := ht'.2.2.2.1
  have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
  have hm_πstar : Measurable π_star :=
    measurable_mfBestResponse 𝕋 ν νi τ hη hζ barPhi t hfin hf_off_meas π
  have hmem_πstar (z : ℝ) : π_star z ∈ barPhi t z :=
    mfBestResponse_mem hlam hadm hc₀ ht haFin hbFin haInf hbInf hf_off_mem hπ z
  have hadm_s : IsAdmissibleTypeStrategy ℱ T_hor (barPhi t) (signalDrivenLift Ω π_star) :=
    (isAdmissibleTypeStrategy_iff ℱ T_hor (barPhi t) _).mpr ⟨measurable_signalDrivenLift ℱ hm_πstar,
      fun _ _ _ z ↦ by simpa only [signalDrivenLift_apply] using hmem_πstar z,
      fun _ _ ↦ by simpa only [signalDrivenLift_apply] using hmem_πstar 0⟩
  refine ⟨hadm_s, ?_⟩
  obtain ⟨_, c_lo, f_maj, M_maj, _, _, Bad, _, _, hc_lo, _, _, hf1, _, _, hM_ge1, hM_int, _, _,
    hBad_m, hBad0, hBad, _⟩ := mfVerifyKernel_bounds hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  let h : ℝ≥0 → Ec × Ei → ℝ := fun _ e ↦
    if e ∈ Bad then 1 else mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (π_star ((τ t).ζ e)) e
  have hh_meas : Measurable (Function.uncurry h) := by
    change Measurable fun q : ℝ≥0 × (Ec × Ei) ↦ if q.2 ∈ Bad then (1 : ℝ)
      else mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ q.2) (π_star ((τ t).ζ q.2)) q.2
    exact Measurable.ite (hBad_m.preimage measurable_snd) measurable_const
      ((measurable_jump_kernel_comp_thm (τ t).ζ_meas
        (fun e ↦ (Set.Finite.insert 0 hfin).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩))
        (fun z _ ↦ measurable_mfVerifyKernel 𝕋 νi τ hη hζ hπ_m t z) π_star).comp measurable_snd)
  have hh_pos (s : ℝ≥0) (e : Ec × Ei) : 0 < h s e := by
    by_cases he : e ∈ Bad
    · simp only [h, he, ↓reduceIte]; exact one_pos
    · simp only [h, he, ↓reduceIte]
      have hz : (τ t).ζ e ∈ insert (0 : ℝ) (Set.range (τ t).ζ) := Or.inr ⟨e, rfl⟩
      have hlo := ((hBad e he).2.2.1 _ hz _ (hmem_πstar _)).2
      exact (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).trans_le hlo.1
  have hdiff_int_nu : Integrable (fun e ↦ |h 0 e - 1|) ν := by
    have hM1 : Integrable M_maj ν := (hM_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _)
    refine (hM1.add (integrable_const 1)).mono'
      ((hh_meas.comp ((measurable_const (a := (0 : ℝ≥0))).prodMk measurable_id)).sub
        measurable_const).norm.stronglyMeasurable.aestronglyMeasurable (.of_forall fun e ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    by_cases he : e ∈ Bad
    · simp only [h, he, ↓reduceIte, sub_self]; dsimp only [Pi.add_apply]
      exact ⟨by linarith [hM_ge1 e], by linarith [hM_ge1 e]⟩
    · simp only [h, he, ↓reduceIte]
      have hz : (τ t).ζ e ∈ insert (0 : ℝ) (Set.range (τ t).ζ) := Or.inr ⟨e, rfl⟩
      obtain ⟨hlo, hhi⟩ := ((hBad e he).2.2.1 _ hz _ (hmem_πstar _)).2
      have hnn :=
        (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).le.trans hlo
      dsimp only [Pi.add_apply]; exact ⟨by linarith [hM_ge1 e], by linarith⟩
  have hh_int : IntegrableOn (fun p : ℝ≥0 × (Ec × Ei) ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T_hor ×ˢ Set.univ) (nnvolume.prod ν) := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T_hor)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hdiff_int_nu
  have hdrift0_eq : mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0) +
      ∫ e, (h 0 e - 1) ∂ν = 0 := by
    have hint_eq : ∫ e, (h 0 e - 1) ∂ν =
        ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (π_star ((τ t).ζ e)) e - 1) ∂ν :=
      integral_congr_ae (Filter.Eventually.mono (compl_mem_ae_iff.mpr hBad0) fun e he ↦
        by simp [h, he])
    rw [hint_eq, mfVerifyDrift0_add_integral_eq hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
      fun z _ ↦ hmem_πstar z]
    have h0_gap : mfHJBZeroTarget 𝕋 ν νi τ π t (π_star 0) -
        sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) = 0 := by
      have hm := isMaxOn_mfBestResponseZero hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
      have hmem0 := mfBestResponseZero_mem hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
      have hsup : mfHJBZeroTarget 𝕋 ν νi τ π t (mfBestResponseZero 𝕋 ν νi τ barPhi π t) =
          sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) :=
        le_antisymm (le_csSup
          (bddAbove_mfHJBZeroTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ) ⟨_, hmem0, rfl⟩)
          (csSup_le (Set.Nonempty.image _ ⟨_, hmem0⟩) fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ hm hφ)
      rw [show π_star 0 = mfBestResponseZero 𝕋 ν νi τ barPhi π t from
        mfBestResponse_zero_eq 𝕋 ν νi τ hη hζ barPhi f_off π t, hsup, sub_self]
    have hz_gap : ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin, ν.real {e | (τ t).ζ e = z} *
        (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (π_star z) -
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
      have hm := isMaxOn_mfBestResponseNonzero hlam hadm hc₀ ht haFin hbFin haInf hbInf hz0 hzpos hπ
      have hmemz := mfBestResponseNonzero_mem hlam hadm hc₀ ht haFin hbFin haInf hbInf z hπ
      have hsup : mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z
            (mfBestResponseNonzero 𝕋 ν νi τ hη hζ barPhi π t z) =
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) :=
        le_antisymm (le_csSup
          (bddAbove_mfHJBJumpTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hz0 hzpos hπ)
          ⟨_, hmemz, rfl⟩)
          (csSup_le (Set.Nonempty.image _ ⟨_, hmemz⟩) fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ hm hφ)
      dsimp only [π_star]
      rw [mfBestResponse_nonzero_eq 𝕋 ν νi τ hη hζ barPhi f_off π t hz0 hz_rg, hsup, sub_self,
        mul_zero]
    rw [h0_gap, hz_gap, add_zero, mul_zero]
  let c_vec : Bool → ℝ := fun k ↦ mfVerifyCLin (τ t) k * π_star 0 + mfVerifyCConst 𝕋 τ π t k
  let drift : ℝ≥0 → Ω → ℝ := fun _ _ ↦
    mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0) + ∫ e, (h 0 e - 1) ∂ν
  let V₀ := mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor
  have hid := integral_expLevy_eq_of_drift_eq hDrv.isFilteredIndepPreBrownian hDrv.ae_continuous
    c_vec hDrv.isPoissonRandomMeasure hDrv.indepFun_BN hh_meas (fun s _ e ↦ hh_pos s e) hh_int V₀
    (drift := drift) fun _ _ _ ↦ hdrift0_eq
  have hae_rel := mfRelUtility_ae_eq_expLevy hlam hDrv hadm hc₀ ht haFin hbFin haInf hbInf hπ hadm_s
  have hae_Bad := ae_poisson_null_of_null hDrv.isPoissonRandomMeasure hDrv.indep_N_restrict T_hor
    hBad_m hBad0
  have hae_eq : (fun ω ↦ relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
          N (τ t) (signalDrivenLift Ω π_star) T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)) =ᵐ[P]
      fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor, drift s ω ∂nnvolume) *
        multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω *
        poissonCompExp N ν h T_hor ω := by
    filter_upwards [hae_rel, hae_Bad] with ω hrel hBadω
    rw [hrel]
    have hnotB : ∀ᵐ p : ℝ≥0 × (Ec × Ei) ∂(N ω), p ∉ Set.Ioc 0 T_hor ×ˢ Bad := by
      rw [ae_iff]; convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]
    have hpoi_eq : ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (mfVerifyKernel 𝕋 νi τ π t
          ((τ t).ζ p.2) (π_star ((τ t).ζ p.2)) p.2) ∂(N ω) =
        ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω) :=
      setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
        (hnotB.mono fun p hp hIoc ↦ by
          have hnb : p.2 ∉ Bad := fun hb ↦ hp ⟨hIoc.1, hb⟩
          simp [h, hnb])
    have hdr_eq : (∫ s in Set.Ioc 0 T_hor,
          mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0) ∂nnvolume) +
        ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω) =
        (∫ s in Set.Ioc 0 T_hor, drift s ω ∂nnvolume) +
          ((∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
            (T_hor : ℝ) * ∫ e, (h 0 e - 1) ∂ν) := by
      have hT1 : ∫ _s in Set.Ioc 0 T_hor,
          mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0) ∂nnvolume =
          (T_hor : ℝ) * mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
      have hT2 : ∫ s in Set.Ioc 0 T_hor, drift s ω ∂nnvolume =
          (T_hor : ℝ) * (mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0) +
            ∫ e, (h 0 e - 1) ∂ν) := by
        dsimp only [drift]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
      rw [hT1, hT2]; ring
    rw [multiBrownianExp_apply, poissonCompExp_const_time_eq N ν (fun e ↦ h 0 e) T_hor ω]
    dsimp only [V₀, c_vec]; simp only [signalDrivenLift_apply] at *
    rw [show (∏ k : Bool,
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun _ _ ↦ mfVerifyCLin (τ t) k * π_star 0 + mfVerifyCConst 𝕋 τ π t k) T_hor ω) =
        multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω from
        (multiBrownianExp_apply hDrv.isFilteredIndepPreBrownian c_vec T_hor ω).symm]
    change V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor, mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t
          (π_star 0) ∂nnvolume) * multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω *
        Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (mfVerifyKernel 𝕋 νi τ π t
          ((τ t).ζ p.2) (π_star ((τ t).ζ p.2)) p.2) ∂(N ω)) = _
    rw [hpoi_eq]
    calc V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor, mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (π_star 0)
            ∂nnvolume) * multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω *
          Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω))
        = V₀ * (Real.exp (∫ s in Set.Ioc 0 T_hor, mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t
            (π_star 0) ∂nnvolume) * Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
            Real.log (h p.1 p.2) ∂(N ω))) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω := by ring
      _ = V₀ * Real.exp ((∫ s in Set.Ioc 0 T_hor, mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t
            (π_star 0) ∂nnvolume) + ∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
            Real.log (h p.1 p.2) ∂(N ω)) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω := by rw [← Real.exp_add]
      _ = V₀ * Real.exp ((∫ s in Set.Ioc 0 T_hor, drift s ω ∂nnvolume) +
            ((∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
              (T_hor : ℝ) * ∫ e, (h 0 e - 1) ∂ν)) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω := by rw [hdr_eq]
      _ = V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor, drift s ω ∂nnvolume) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T_hor ω *
            Real.exp ((∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ, Real.log (h 0 p.2) ∂(N ω)) -
              (T_hor : ℝ) * ∫ e, (h 0 e - 1) ∂ν) := by
          rw [Real.exp_add]; dsimp only [h]; ring
  rw [integral_congr_ae hae_eq]; exact hid.2

/-- **Mean-field single-type verification lemma (`Lemma 3.9`,
`main.tex` L990–1015)**:
fix `π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}`. Then for `𝕋`-almost every type `t : T`, the value
function `mfValueFn` solves the exact mean-field HJB PDE (`mfHJB_eq_zero`), equals the supremum
of expected terminal CRRA relative utility over all `φ_hat ∈ \bar{\mathcal{A}}^t`, and is
attained by the signal-driven best-response strategy `mfBestResponse` (using `mfBarPhiLeft` as
canonical off-range selector). -/
theorem mfVerification {T Ω Ec Ei : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin_m : Measurable aFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    let f_off := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
    ∀ᵐ t ∂𝕋,
      let π_star := mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t
      (∀ {x xbar : ℝ}, 0 < x → 0 < xbar →
        let v := mfValueFn 𝕋 ν νi τ hη hζ barPhi π t
        let vT := deriv (fun s : ℝ ↦ relUtilityReal (τ t).α (τ t).θ x xbar *
          Real.exp (s * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)))
          (T_hor : ℝ)
        let vx := deriv (fun y ↦ v y xbar T_hor) x
        let vxx := deriv (fun y ↦ deriv (fun u ↦ v u xbar T_hor) y) x
        let vxbar := deriv (fun yb ↦ v x yb T_hor) xbar
        let vxbarxbar := deriv (fun yb ↦ deriv (fun ub ↦ v x ub T_hor) yb) xbar
        let vxxbar := deriv (fun yb ↦ deriv (fun y ↦ v y yb T_hor) x) xbar
        (-vT) + vx * x * (τ t).r +
          vxbar * xbar * (mfMeanDrift 𝕋 τ π + (1 / 2 : ℝ) * (mfMeanCommonVol 𝕋 τ π) ^ 2) +
          (1 / 2 : ℝ) * vxbarxbar * xbar ^ 2 * (mfMeanCommonVol 𝕋 τ π) ^ 2 +
          sSup ((fun φ ↦ vx * x * φ * ((τ t).κ - (τ t).r) +
              vxxbar * x * xbar * (τ t).σ₀ * φ * mfMeanCommonVol 𝕋 τ π +
              (1 / 2 : ℝ) * vxx * x ^ 2 * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 +
              ∫ e in {e | (τ t).ζ e = 0}, (v (x * (1 + φ * (τ t).η e))
                (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor) ∂ν) '' barPhi t 0) +
          ∫ z in ({0}ᶜ : Set ℝ), sSup ((fun φ ↦ ∫ e in {e | (τ t).ζ e = z},
              (v (x * (1 + φ * (τ t).η e)) (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor)
                ∂(mfTypeKernel ν τ hη hζ (t, z))) '' barPhi t z)
            ∂(signalMeasure ν (τ t).ζ) = 0) ∧
      IsSignalDrivenField (signalDrivenLift Ω π_star) π_star ∧
      IsAdmissibleTypeStrategy ℱ T_hor (barPhi t) (signalDrivenLift Ω π_star) ∧
      (∀ φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ, IsAdmissibleTypeStrategy ℱ T_hor (barPhi t) φ_hat →
        Integrable (fun ω ↦ relUtilityReal (τ t).α (τ t).θ
          (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
            (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
            N (τ t) φ_hat T_hor ω)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)) P ∧
        ∫ ω, relUtilityReal (τ t).α (τ t).θ
          (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
            (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
            N (τ t) φ_hat T_hor ω)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P ≤
          mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor) ∧
      ∫ ω, relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
          N (τ t) (signalDrivenLift Ω π_star) T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P =
        mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor ∧
      sSup ((fun φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ ↦ ∫ ω, relUtilityReal (τ t).α (τ t).θ
          (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
            (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
            N (τ t) φ_hat T_hor ω)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P) ''
          {φ_hat | IsAdmissibleTypeStrategy ℱ T_hor (barPhi t) φ_hat}) =
        mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor := by
  dsimp only
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let f_off := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  have hf_off_uncurry : Measurable (Function.uncurry f_off) :=
    measurable_uncurry_mfBarPhiLeft 𝕋 ν τ hη hζ haFin_m aInf
  obtain ⟨goodT, M, c₀, _, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  filter_upwards [ae_iff.mpr hgood_null] with t ht_mem
  have ht := hgood t ht_mem
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hf_off_t : Measurable (f_off t) :=
    hf_off_uncurry.comp (measurable_const.prodMk measurable_id)
  have hf_off_mem : ∀ z ∉ insert 0 (Set.range (τ t).ζ), f_off t z ∈ barPhi t z := by
    intro z _
    have h0 : (0 : ℝ) ∈ barPhi t z := zero_mem_mfBarPhi_of_c0 haFin hbFin haInf hbInf hc₀_pos
      (ht'.2.2.2.2.2.1 z).1 (ht'.2.2.2.2.2.1 z).2
    have hlu := mfBarPhi_Icc_of_nonempty ⟨0, h0⟩
    dsimp only [barPhi, f_off]; rw [mfBarPhi_eq_Icc]
    exact ⟨le_rfl, hlu⟩
  have hatt := mfTypeObjective_bestResponse_eq_valueFn hlam hDrv hadm hc₀_pos ht
    haFin hbFin haInf hbInf hf_off_t hf_off_mem hπ T_hor
  have hup := fun (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ)
      (hφ : IsAdmissibleTypeStrategy ℱ T_hor (barPhi t) φ_hat) ↦
    mfTypeObjective_integrable_and_le_valueFn hlam hDrv hadm hc₀_pos ht
      haFin hbFin haInf hbInf hπ hφ
  refine ⟨fun hx hxbar ↦ mfHJB_eq_zero hlam hadm hc₀_pos ht haFin hbFin haInf hbInf hπ
      hx hxbar T_hor,
    (isSignalDrivenField_iff _ _).mpr
      ⟨measurable_mfBestResponse 𝕋 ν νi τ hη hζ barPhi t ht'.2.2.2.1 hf_off_t π,
        fun _ _ _ ↦ signalDrivenLift_apply _ _ _⟩,
    hatt.1, hup, hatt.2, ?_⟩
  refine le_antisymm (csSup_le ⟨_, ⟨_, hatt.1, rfl⟩⟩ ?_)
    (le_csSup ⟨mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor, ?_⟩
      ⟨_, hatt.1, hatt.2⟩)
  · rintro _ ⟨φ_hat, hφ, rfl⟩; exact (hup φ_hat hφ).2
  · rintro _ ⟨φ_hat, hφ, rfl⟩; exact (hup φ_hat hφ).2

end MFVerification

end Papers.arxiv_2503_16039

end
