module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12257.PeakCurve

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Behavioral-Feedback SIR Model: Inverse Peak Curve and Closed-Form Peak

Formalization of the inverse peak curve `φ⁻¹`, Proposition 3, the closed-form
maximum formula (`\eqref{y-max}`), and the range theorem for `ψ` on supercritical states from
Section 2.4 of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca
Parise, *Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`),
proved directly under standard Lean axioms.

## Main declarations

* **Inverse peak curve `φ⁻¹`**: `peakPhiInv`, `peakPhiInv_def`, `peakPhiInv_mem_Ioc`,
  `peakPhi_peakPhiInv`, `peakPhiInv_peakPhi`, `peakPhiInv_mem_Ioo`, `strictMonoOn_peakPhiInv`,
  `continuousOn_peakPhiInv`, `hasDerivAt_peakPhiInv`.
* **Closed-form peak of infection (`\label{prop:y-max}`, `\eqref{y-max}`)**:
  `bfSirSol_snd_le_initial_of_reproNum_le_one`, `bfSirSol_exists_peak_eq_peakPhiInv`,
  `bfSirSol_peak_value`, `bfSirSol_sSup_snd_eq`.
* **Range of `ψ` on supercritical states**: `psiFn_mem_image_peakPhi_of_one_lt_reproNum`,
  `peakPhiInv_psiFn_mem_Ioo`, `peakPhi_peakPhiInv_psiFn`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 2.4, Proposition 3 and Remark (`\eqref{y-max}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

/-! ### 1. Inverse Peak Curve -/

section InversePeakCurve

/-- Inverse `φ⁻¹` of `peakPhi` on `(0, y_a]`. -/
def peakPhiInv (b : ℝ → ℝ) (a γ z : ℝ) : ℝ :=
  Function.invFunOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ)) z

/-- Defining equality for `peakPhiInv`. -/
theorem peakPhiInv_def (b : ℝ → ℝ) (a γ z : ℝ) :
    peakPhiInv b a γ z = Function.invFunOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ)) z := rfl

/-- For `z ∈ (φ(0), φ(y_a)]`, `φ⁻¹(z) ∈ (0, y_a]`. -/
theorem peakPhiInv_mem_Ioc {b : ℝ → ℝ} {a γ z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hz : z ∈ Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) :
    peakPhiInv b a γ z ∈ Ioc 0 (peakUpperY b a γ) := by
  rw [← image_peakPhi_Ioc ha hγ hb_pos hb_mono hb_diff hγb] at hz
  exact Function.invFunOn_mem hz

/-- Right-inverse property `φ(φ⁻¹(z)) = z` for `z ∈ (φ(0), φ(y_a)]`. -/
theorem peakPhi_peakPhiInv {b : ℝ → ℝ} {a γ z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hz : z ∈ Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) :
    peakPhi b a γ (peakPhiInv b a γ z) = z := by
  rw [← image_peakPhi_Ioc ha hγ hb_pos hb_mono hb_diff hγb] at hz
  exact Function.invFunOn_eq hz

/-- Left-inverse property `φ⁻¹(φ(y)) = y` for `y ∈ (0, y_a]`. -/
theorem peakPhiInv_peakPhi {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Ioc 0 (peakUpperY b a γ)) :
    peakPhiInv b a γ (peakPhi b a γ y) = y :=
  (strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb).injOn.leftInvOn_invFunOn hy

/-- For `z ∈ (φ(0), φ(y_a))`, `φ⁻¹(z) ∈ (0, y_a)`. -/
theorem peakPhiInv_mem_Ioo {b : ℝ → ℝ} {a γ z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hz : z ∈ Ioo (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) :
    peakPhiInv b a γ z ∈ Ioo 0 (peakUpperY b a γ) := by
  rw [← image_peakPhi_Ioo ha hγ hb_pos hb_mono hb_diff hγb] at hz
  rcases hz with ⟨y, hy, rfl⟩
  rwa [peakPhiInv_peakPhi ha hγ hb_pos hb_mono hb_diff hγb (Ioo_subset_Ioc_self hy)]

/-- `peakPhiInv` is strictly increasing on `(φ(0), φ(y_a)]`. -/
theorem strictMonoOn_peakPhiInv {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    StrictMonoOn (peakPhiInv b a γ)
      (Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  by_contra hle
  have h1 := peakPhiInv_mem_Ioc ha hγ hb_pos hb_mono hb_diff hγb hz₁
  have h2 := peakPhiInv_mem_Ioc ha hγ hb_pos hb_mono hb_diff hγb hz₂
  have hmono := (strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb).monotoneOn
    h2 h1 (not_lt.mp hle)
  rw [peakPhi_peakPhiInv ha hγ hb_pos hb_mono hb_diff hγb hz₂,
    peakPhi_peakPhiInv ha hγ hb_pos hb_mono hb_diff hγb hz₁] at hmono
  exact hlt.not_ge hmono

/-- `peakPhiInv` is continuous on `(φ(0), φ(y_a)]`. -/
theorem continuousOn_peakPhiInv {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    ContinuousOn (peakPhiInv b a γ)
      (Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) := by
  have himg := image_peakPhi_Ioc ha hγ hb_pos hb_mono hb_diff hγb
  change ContinuousOn (Function.invFunOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ)))
    (Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ)))
  rw [← himg]
  refine (continuousOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff.continuousOn hγb
    ).continuousOn_invFunOn_image_of_isCompact isCompact_Icc Ioc_subset_Icc_self
    (strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb).injOn ?_
  rw [disjoint_left]
  rintro _ ⟨u, ⟨hu_icc, hu_not_ioc⟩, rfl⟩ ⟨v, hv_ioc, hv_eq⟩
  have hu0 : u = 0 := le_antisymm (not_lt.mp fun h ↦ hu_not_ioc ⟨h, hu_icc.2⟩) hu_icc.1
  subst hu0
  have hlt := (strictMonoOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb)
    ⟨le_rfl, (peakUpperY_pos ha hγ hγb).le⟩ (Ioc_subset_Icc_self hv_ioc) hv_ioc.1
  exact hlt.ne hv_eq.symm

/-- Interior derivative of `peakPhiInv` on `(φ(0), φ(y_a))`. -/
theorem hasDerivAt_peakPhiInv {b : ℝ → ℝ} {a γ z : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hz : z ∈ Ioo (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) :
    HasDerivAt (peakPhiInv b a γ)
      (Real.exp (gFn b a γ (xTilde b a γ (peakPhiInv b a γ z)))) z := by
  have hy := peakPhiInv_mem_Ioo ha hγ hb_pos hb_mono hb_diff hγb hz
  have hphi_d := hasDerivAt_peakPhi ha hγ hb_pos hb_mono hb_diff hγb hy
  have hcont : ContinuousAt (peakPhiInv b a γ) z :=
    (continuousOn_peakPhiInv ha hγ hb_pos hb_mono hb_diff hγb).continuousAt
      (Ioc_mem_nhds hz.1 hz.2)
  have hfg : ∀ᶠ w in 𝓝 z, peakPhi b a γ (peakPhiInv b a γ w) = w := by
    filter_upwards [Ioc_mem_nhds hz.1 hz.2] with w hw
    exact peakPhi_peakPhiInv ha hγ hb_pos hb_mono hb_diff hγb hw
  have hres := hphi_d.of_local_left_inverse hcont (Real.exp_pos _).ne' hfg
  simpa only [Real.exp_neg, inv_inv] using hres

end InversePeakCurve

/-! ### 2. Closed-Form Infection Peak and Range on Supercritical States -/

section PeakCharacterization

/-- Peak of infection (i): if `R(p₀) ≤ 1` and `p₀.2 > 0`, then `y(t) ≤ p₀.2` for all `t ≥ 0`. -/
theorem bfSirSol_snd_le_initial_of_reproNum_le_one {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : reproNum b a γ p₀ ≤ 1) :
    ∀ t ∈ Ici 0, (sol t).2 ≤ p₀.2 := by
  intro t ht
  have hanti := bfSirSol_strictAntiOn_snd_of_reproNum_le_one ha hγ hb_pos hb_mono hb_diff
    hsol hp₀_y hR0
  simpa only [hsol.apply_zero] using hanti.antitoneOn le_rfl ht ht

private lemma mem_stateSetSPos_of_pos_reproNum {b : ℝ → ℝ} {a γ : ℝ}
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) (hp₀_y : 0 < p₀.2) (hR0 : 0 < reproNum b a γ p₀) :
    p₀ ∈ stateSetSPos := by
  refine ⟨lt_of_le_of_ne hp₀.1 fun h0 ↦ ?_, hp₀_y, hp₀.2.2⟩
  have hr0 : reproNum b a γ p₀ = 0 := by simp [reproNum_def, ← h0]
  linarith

private lemma bfSirSol_exists_peak_phi_eq {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : 1 < reproNum b a γ p₀) :
    ∃ tHat > (0 : ℝ),
      psiFn b a γ p₀ = peakPhi b a γ (sol tHat).2 ∧
      (sol tHat).1 = xTilde b a γ (sol tHat).2 ∧
      (sol tHat).2 ∈ Ioo 0 (peakUpperY b a γ) ∧
      (∀ t ∈ Ici 0, (sol t).2 ≤ (sol tHat).2) := by
  have hp₀_S : p₀ ∈ stateSetS := hsol.apply_zero ▸ hsol.mem_domain le_rfl
  have hp₀_pos : p₀ ∈ stateSetSPos :=
    mem_stateSetSPos_of_pos_reproNum hp₀_S hp₀_y (zero_lt_one.trans hR0)
  obtain ⟨tHat, htHat_pos, htHat_R, hmono_before, hanti_after, _, _⟩ :=
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0
  have hp_tHat : sol tHat ∈ stateSetS := hsol.mem_domain htHat_pos.le
  have hy_tHat : 0 < (sol tHat).2 :=
    (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y tHat htHat_pos.le
  have hp_tHat_pos : sol tHat ∈ stateSetSPos :=
    mem_stateSetSPos_of_pos_reproNum hp_tHat hy_tHat (htHat_R.symm ▸ zero_lt_one)
  have hx_lt_one : (sol tHat).1 < 1 := (fst_lt_one_of_mem_stateSetSPos hp_tHat_pos).1
  have hy_lt_one : (sol tHat).2 < 1 := (fst_lt_one_of_mem_stateSetSPos hp_tHat_pos).2
  have hden_pos : 0 < γ * (1 + a * (sol tHat).2) :=
    mul_pos hγ (by linarith [mul_nonneg ha hy_tHat.le])
  have hforce_eq : forceRate b (sol tHat).1 = γ * (1 + a * (sol tHat).2) := by
    rw [reproNum_def, ← forceRate_def, div_eq_one_iff_eq hden_pos.ne'] at htHat_R
    exact htHat_R
  have hy_lt_ya : (sol tHat).2 < peakUpperY b a γ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simpa only [peakUpperY_zero] using hy_lt_one
    · rw [peakUpperY_of_ne_zero b γ ha_pos.ne']
      refine lt_min hy_lt_one ?_
      have hforce_lt : forceRate b (sol tHat).1 < forceRate b 1 :=
        strictMonoOn_forceRate hb_pos hb_mono
          (mem_Icc_of_mem_stateSetS hp_tHat).1 ⟨zero_le_one, le_rfl⟩ hx_lt_one
      rw [hforce_eq, forceRate_one] at hforce_lt
      exact (lt_div_iff₀ (mul_pos ha_pos hγ)).mpr (by linarith)
  have hx_eq_xTilde : (sol tHat).1 = xTilde b a γ (sol tHat).2 := by
    rw [xTilde_def, ← hforce_eq]
    exact (forceInv_forceRate hb_pos hb_mono (mem_Icc_of_mem_stateSetS hp_tHat).1).symm
  have hpsi_eq : psiFn b a γ p₀ = peakPhi b a γ (sol tHat).2 := by
    rw [peakPhi_def, ← hx_eq_xTilde]
    exact (psiFn_invariant ha hγ hb_pos hb_diff.continuousOn hp₀_pos hsol tHat htHat_pos.le).symm
  refine ⟨tHat, htHat_pos, hpsi_eq, hx_eq_xTilde, ⟨hy_tHat, hy_lt_ya⟩, fun t ht ↦ ?_⟩
  rcases le_or_gt t tHat with hle | hlt
  · exact hmono_before.monotoneOn ⟨ht, hle⟩ ⟨htHat_pos.le, le_rfl⟩ hle
  · exact hanti_after.antitoneOn le_rfl hlt.le hlt.le

/-- Peak of infection (ii): if `R(p₀) > 1` and `p₀.2 > 0`, there is a finite time `tHat > 0`
at which `y(tHat) = φ⁻¹(ψ(p₀)) ∈ (0, y_a)` and `y(t) ≤ φ⁻¹(ψ(p₀))` for all `t ≥ 0`. -/
theorem bfSirSol_exists_peak_eq_peakPhiInv {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : 1 < reproNum b a γ p₀) :
    ∃ tHat > (0 : ℝ),
      (sol tHat).2 = peakPhiInv b a γ (psiFn b a γ p₀) ∧
      (∀ t ∈ Ici 0, (sol t).2 ≤ peakPhiInv b a γ (psiFn b a γ p₀)) ∧
      (sol tHat).2 ∈ Ioo 0 (peakUpperY b a γ) := by
  have hp₀_S : p₀ ∈ stateSetS := hsol.apply_zero ▸ hsol.mem_domain le_rfl
  have hγb : γ < b 1 := lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono hp₀_S hR0
  obtain ⟨tHat, htHat_pos, hpsi_eq, _, hy_ioo, hle_all⟩ :=
    bfSirSol_exists_peak_phi_eq ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0
  have hpeak_eq : (sol tHat).2 = peakPhiInv b a γ (psiFn b a γ p₀) := by
    rw [hpsi_eq, peakPhiInv_peakPhi ha hγ hb_pos hb_mono hb_diff hγb (Ioo_subset_Ioc_self hy_ioo)]
  refine ⟨tHat, htHat_pos, hpeak_eq, fun t ht ↦ ?_, hy_ioo⟩
  rw [← hpeak_eq]
  exact hle_all t ht

/-- Unified peak characterization: for any initial state `p₀ ∈ stateSetS`
with `p₀.2 > 0`, (i) if `R(p₀) ≤ 1`, then `y(t) ≤ p₀.2` for all `t ≥ 0`; and (ii) if `R(p₀) > 1`,
then `φ` is bijective from `(0, y_a]` onto `(φ(0), φ(y_a)]` and there exists a finite time
`tHat > 0` such that `y(tHat) = φ⁻¹(ψ(p₀)) ∈ (0, y_a)` and `y(t) ≤ φ⁻¹(ψ(p₀))` for all `t ≥ 0`. -/
theorem bfSirSol_peak_value {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) :
    (reproNum b a γ p₀ ≤ 1 → ∀ t ∈ Ici 0, (sol t).2 ≤ p₀.2) ∧
      (1 < reproNum b a γ p₀ →
        BijOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ))
          (Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) ∧
        ∃ tHat > (0 : ℝ),
          (sol tHat).2 = peakPhiInv b a γ (psiFn b a γ p₀) ∧
          (∀ t ∈ Ici 0, (sol t).2 ≤ peakPhiInv b a γ (psiFn b a γ p₀)) ∧
          (sol tHat).2 ∈ Ioo 0 (peakUpperY b a γ)) := by
  refine ⟨bfSirSol_snd_le_initial_of_reproNum_le_one ha hγ hb_pos hb_mono hb_diff hsol hp₀_y,
    fun hR0 ↦ ?_⟩
  have hp₀_S : p₀ ∈ stateSetS := hsol.apply_zero ▸ hsol.mem_domain le_rfl
  have hγb := lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono hp₀_S hR0
  exact ⟨bijOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb,
    bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0⟩

/-- Exact maximum formula (Remark on `y_max`): for every `p₀ ∈ stateSetS` and any trajectory
`sol` starting at `p₀`, the supremum `sSup ((fun t ↦ (sol t).2) '' Ici 0)` is attained and equals
`p₀.2` when `R(p₀) ≤ 1 ∨ p₀.2 = 0`, and `φ⁻¹(ψ(p₀))` when `1 < R(p₀) ∧ p₀.2 ≠ 0`. -/
theorem bfSirSol_sSup_snd_eq {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    sSup ((fun t ↦ (sol t).2) '' Ici 0) =
      if reproNum b a γ p₀ ≤ 1 ∨ p₀.2 = 0 then p₀.2
      else peakPhiInv b a γ (psiFn b a γ p₀) := by
  by_cases hy0 : p₀.2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hy0) h]
    refine IsGreatest.csSup_eq ⟨⟨0, le_rfl, by dsimp only; rw [hsol.apply_zero]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [bfSirSol_snd_eq_zero_of_zero ha hγ hb_pos hb_mono hsol hy0 ht, hy0]
  · have hp₀_y : 0 < p₀.2 :=
      lt_of_le_of_ne (hsol.apply_zero ▸ hsol.mem_domain le_rfl).2.1 (Ne.symm hy0)
    by_cases hR : reproNum b a γ p₀ ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hR) h]
      refine IsGreatest.csSup_eq ⟨⟨0, le_rfl, by dsimp only; rw [hsol.apply_zero]⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact bfSirSol_snd_le_initial_of_reproNum_le_one ha hγ hb_pos hb_mono hb_diff hsol
        hp₀_y hR t ht
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hR, hy0⟩)]
      have hR_gt : 1 < reproNum b a γ p₀ := lt_of_not_ge hR
      obtain ⟨tHat, htHat_pos, hpeak_eq, hle_all, _⟩ :=
        bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR_gt
      refine IsGreatest.csSup_eq ⟨⟨tHat, htHat_pos.le, hpeak_eq⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hle_all t ht

/-- Crucial range lemma: for every `p ∈ stateSetS` (including boundary points with `p.2 = 0`)
satisfying `1 < reproNum b a γ p`, `psiFn b a γ p` lies in
`peakPhi b a γ '' Ioo 0 (peakUpperY b a γ)`. -/
theorem psiFn_mem_image_peakPhi_of_one_lt_reproNum {b : ℝ → ℝ} {a γ : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ stateSetS) (hR : 1 < reproNum b a γ p) :
    psiFn b a γ p ∈ peakPhi b a γ '' Ioo 0 (peakUpperY b a γ) := by
  have hb_cont := hb_diff.continuousOn
  have hγb : γ < b 1 := lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono hp hR
  by_cases hy_pos : 0 < p.2
  · obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_cont hp
    obtain ⟨tHat, _, hpsi_eq, _, hy_ioo, _⟩ :=
      bfSirSol_exists_peak_phi_eq ha hγ hb_pos hb_mono hb_diff hsol hy_pos hR
    exact ⟨(sol tHat).2, hy_ioo, hpsi_eq.symm⟩
  · have hy0 : p.2 = 0 := le_antisymm (not_lt.mp hy_pos) hp.2.1
    have hp_eq : p = (p.1, 0) := Prod.ext rfl hy0
    have hm := mem_Icc_of_mem_stateSetS hp
    have hx_gt : xTildeGamma b γ < p.1 := by
      by_contra hle
      have hxγ := xTildeGamma_mem_Ioo_of_lt hγ hb_pos hb_mono hb_cont hγb
      have hfm : forceRate b p.1 ≤ forceRate b (xTildeGamma b γ) :=
        (strictMonoOn_forceRate hb_pos hb_mono).monotoneOn
          hm.1 (Ioo_subset_Icc_self hxγ) (not_lt.mp hle)
      rw [xTildeGamma_def, forceRate_forceInv hb_pos hb_mono hb_cont ⟨hγ.le, hγb.le⟩] at hfm
      have hR_le : reproNum b a γ p ≤ 1 := by
        rw [hp_eq, reproNum_apply, mul_zero, add_zero, mul_one, ← forceRate_def]
        exact (div_le_one hγ).mpr hfm
      linarith
    have hxγ := xTildeGamma_mem_Ioo_of_lt hγ hb_pos hb_mono hb_cont hγb
    have hF_sub : Icc (xTildeGamma b γ) 1 ⊆ Ioc 0 1 := fun s hs ↦
      ⟨hxγ.1.trans_le hs.1, hs.2⟩
    have hF_cont : ContinuousOn (fun s ↦ psiFn b a γ (s, 0)) (Icc (xTildeGamma b γ) 1) :=
      (continuousOn_psiFn hb_pos hb_cont).comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hF_sub hs, mem_univ _⟩
    have hF_mono : StrictMonoOn (fun s ↦ psiFn b a γ (s, 0)) (Icc (xTildeGamma b γ) 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (xTildeGamma b γ) 1) hF_cont
        (f' := fun s ↦ Real.exp (-gFn b a γ s) * rho b a γ (s, 0)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hs_open : (s, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
          ⟨⟨hxγ.1.trans hs.1, hs.2⟩, mem_univ _⟩
        have hpsi := hasFDerivAt_psiFn (a := a) (γ := γ) hb_pos hb_cont hs_open
        have hcurve := (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ))
        have hcomp := hpsi.comp_hasDerivAt s hcurve
        refine (hcomp.congr_deriv ?_).hasDerivWithinAt
        simp [smul_eq_mul]
      · intro s hs
        rw [interior_Icc] at hs
        have hfr_gt : γ < forceRate b s := by
          have hlt := strictMonoOn_forceRate hb_pos hb_mono (Ioo_subset_Icc_self hxγ)
            ⟨(hxγ.1.trans hs.1).le, hs.2.le⟩ hs.1
          rwa [xTildeGamma_def, forceRate_forceInv hb_pos hb_mono hb_cont ⟨hγ.le, hγb.le⟩] at hlt
        have hR_gt : 1 < reproNum b a γ (s, 0) := by
          rw [reproNum_apply, mul_zero, add_zero, mul_one, ← forceRate_def]
          exact (one_lt_div hγ).mpr hfr_gt
        have hrho_pos : 0 < rho b a γ (s, 0) :=
          (rho_pos_iff (zero_lt_one.trans hR_gt)).mpr hR_gt
        exact mul_pos (Real.exp_pos _) hrho_pos
    have hlow : peakPhi b a γ 0 < psiFn b a γ p := by
      rw [peakPhi_zero, hp_eq]
      exact hF_mono ⟨le_rfl, hxγ.2.le⟩ ⟨hx_gt.le, hm.1.2⟩ hx_gt
    have hle0 : psiFn b a γ p ≤ 0 := by
      calc psiFn b a γ p = psiFn b a γ (p.1, 0) := by rw [hp_eq]
        _ ≤ psiFn b a γ (1, 0) := hF_mono.monotoneOn ⟨hx_gt.le, hm.1.2⟩ ⟨hxγ.2.le, le_rfl⟩ hm.1.2
        _ = 0 := psiFn_one_zero b a γ
    have htop : 0 < peakPhi b a γ (peakUpperY b a γ) := by
      by_cases hlt1 : peakUpperY b a γ < 1
      · have ha_ne : a ≠ 0 := by
          intro h0; rw [h0, peakUpperY_zero] at hlt1; exact lt_irrefl 1 hlt1
        have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
        have hya_eq : peakUpperY b a γ = (b 1 - γ) / (a * γ) := by
          rw [peakUpperY_of_ne_zero b γ ha_ne] at hlt1 ⊢
          exact min_eq_right (le_of_not_gt fun hgt ↦ hlt1.ne (min_eq_left hgt.le))
        have harg : γ * (1 + a * peakUpperY b a γ) = b 1 := by
          rw [hya_eq]; field_simp [ha_pos.ne', hγ.ne']; ring
        have hx_one : xTilde b a γ (peakUpperY b a γ) = 1 := by
          rw [xTilde_def, harg, forceInv_one hb_pos hb_mono]
        have hphi_eq : peakPhi b a γ (peakUpperY b a γ) = peakUpperY b a γ := by
          simp [peakPhi_def, hx_one, psiFn_apply]
        rw [hphi_eq]
        exact peakUpperY_pos ha hγ hγb
      · have hya_eq : peakUpperY b a γ = 1 := le_antisymm (peakUpperY_le_one b a γ) (not_lt.mp hlt1)
        have h1x_mem : 1 - xTildeGamma b γ ∈ Icc 0 (peakUpperY b a γ) := by
          rw [hya_eq]; constructor <;> linarith [hxγ.1, hxγ.2]
        have hlt_ya : peakPhi b a γ (1 - xTildeGamma b γ) < peakPhi b a γ (peakUpperY b a γ) :=
          strictMonoOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb h1x_mem
            ⟨(peakUpperY_pos ha hγ hγb).le, le_rfl⟩ (by rw [hya_eq]; linarith [hxγ.1])
        have hzero_le : 0 ≤ peakPhi b a γ (1 - xTildeGamma b γ) := by
          let q : ℝ → ℝ × ℝ := fun ε ↦ (1 - ε, ε)
          have hq_mem : ∀ ε ∈ Icc (0 : ℝ) (1 / 2), q ε ∈ stateSetS := fun ε hε ↦
            ⟨by linarith [hε.2], hε.1, by linarith⟩
          have hq_ioc : ∀ ε ∈ Icc (0 : ℝ) (1 / 2), q ε ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
            fun ε hε ↦ ⟨⟨by linarith [hε.2], by linarith [hε.1]⟩, mem_univ _⟩
          have hq_cont : Continuous q := (continuous_const.sub continuous_id).prodMk continuous_id
          have hR_cont : ContinuousWithinAt (fun ε ↦ reproNum b a γ (q ε)) (Icc 0 (1 / 2)) 0 :=
            ((continuousOn_reproNum ha hγ hb_cont).comp hq_cont.continuousOn hq_mem) 0
              ⟨le_rfl, by norm_num⟩
          have hR_at0 : 1 < reproNum b a γ (q 0) := by
            simpa [q, reproNum_apply] using (one_lt_div hγ).mpr hγb
          have hev_R : ∀ᶠ ε in 𝓝[Icc (0 : ℝ) (1 / 2)] 0, 1 < reproNum b a γ (q ε) :=
            hR_cont.eventually (Ioi_mem_nhds hR_at0)
          have hev_nhds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              1 < reproNum b a γ (q ε) ∧ ε ∈ Ioo (0 : ℝ) (1 / 2) := by
            have hIoo : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
            have hle_fil : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) (1 / 2)] 0 :=
              nhdsWithin_le_of_mem (mem_of_superset hIoo Ioo_subset_Icc_self)
            exact (hev_R.filter_mono hle_fil).and hIoo
          have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              psiFn b a γ (q ε) ≤ peakPhi b a γ (1 - xTildeGamma b γ) := by
            filter_upwards [hev_nhds] with ε ⟨hRε, hε_ioo⟩
            have hqε_S : q ε ∈ stateSetS := hq_mem ε (Ioo_subset_Icc_self hε_ioo)
            obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_cont hqε_S
            obtain ⟨tHat, htHat_pos, hpsi_eq, hx_eq, hy_ioo, _⟩ :=
              bfSirSol_exists_peak_phi_eq ha hγ hb_pos hb_mono hb_diff hsol hε_ioo.1 hRε
            have hp_tHat := hsol.mem_domain htHat_pos.le
            have hx_ge : xTildeGamma b γ ≤ (sol tHat).1 := by
              rw [hx_eq, xTilde_def, xTildeGamma_def]
              have hz_ge : γ ≤ γ * (1 + a * (sol tHat).2) := by
                nlinarith [mul_nonneg ha hy_ioo.1.le]
              have hz_le : γ * (1 + a * (sol tHat).2) ≤ b 1 := by
                rcases ha.eq_or_lt with rfl | ha_pos
                · linarith
                · have hy_le_ya := hy_ioo.2.le
                  rw [peakUpperY_of_ne_zero b γ ha_pos.ne'] at hy_le_ya
                  have hmul : (sol tHat).2 * (a * γ) ≤ b 1 - γ :=
                    (le_div_iff₀ (mul_pos ha_pos hγ)).mp (hy_le_ya.trans (min_le_right _ _))
                  linarith [show γ * (1 + a * (sol tHat).2) = γ + (sol tHat).2 * (a * γ) by ring]
              exact (strictMonoOn_forceInv hb_pos hb_mono hb_cont).monotoneOn
                ⟨hγ.le, hγb.le⟩ ⟨hγ.le.trans hz_ge, hz_le⟩ hz_ge
            have hy_le : (sol tHat).2 ≤ 1 - xTildeGamma b γ := by linarith [hp_tHat.2.2]
            rw [hpsi_eq]
            exact (strictMonoOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb).monotoneOn
              (Ioo_subset_Icc_self hy_ioo) h1x_mem hy_le
          have hpsi_ten : Tendsto (fun ε ↦ psiFn b a γ (q ε)) (𝓝[>] (0 : ℝ))
              (𝓝 (psiFn b a γ (1, 0))) := by
            have hc : ContinuousWithinAt (fun ε ↦ psiFn b a γ (q ε)) (Icc 0 (1 / 2)) 0 :=
              ((continuousOn_psiFn hb_pos hb_cont).comp hq_cont.continuousOn hq_ioc) 0
                ⟨le_rfl, by norm_num⟩
            have hle_fil : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) (1 / 2)] 0 :=
              nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (by norm_num))
                Ioo_subset_Icc_self)
            simpa only [q, sub_zero] using hc.tendsto.mono_left hle_fil
          simpa only [psiFn_one_zero] using le_of_tendsto hpsi_ten hev_le
        exact hzero_le.trans_lt hlt_ya
    have hmem_ioo : psiFn b a γ p ∈ Ioo (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ)) :=
      ⟨hlow, hle0.trans_lt htop⟩
    rwa [← image_peakPhi_Ioo ha hγ hb_pos hb_mono hb_diff hγb] at hmem_ioo

/-- For every `p ∈ stateSetS` with `1 < reproNum b a γ p`, `φ⁻¹(ψ(p)) ∈ (0, y_a)`. -/
theorem peakPhiInv_psiFn_mem_Ioo {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ stateSetS) (hR : 1 < reproNum b a γ p) :
    peakPhiInv b a γ (psiFn b a γ p) ∈ Ioo 0 (peakUpperY b a γ) := by
  have hγb := lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono hp hR
  have himg := psiFn_mem_image_peakPhi_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hp hR
  rw [image_peakPhi_Ioo ha hγ hb_pos hb_mono hb_diff hγb] at himg
  exact peakPhiInv_mem_Ioo ha hγ hb_pos hb_mono hb_diff hγb himg

/-- For every `p ∈ stateSetS` with `1 < reproNum b a γ p`, `φ(φ⁻¹(ψ(p))) = ψ(p)`. -/
theorem peakPhi_peakPhiInv_psiFn {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ stateSetS) (hR : 1 < reproNum b a γ p) :
    peakPhi b a γ (peakPhiInv b a γ (psiFn b a γ p)) = psiFn b a γ p := by
  have hγb := lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono hp hR
  have himg := psiFn_mem_image_peakPhi_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hp hR
  rw [image_peakPhi_Ioo ha hγ hb_pos hb_mono hb_diff hγb] at himg
  exact peakPhi_peakPhiInv ha hγ hb_pos hb_mono hb_diff hγb (Ioo_subset_Ioc_self himg)

end PeakCharacterization

end Papers.arxiv_2509_12257
