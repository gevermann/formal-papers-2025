module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2512_02989.DiscreteKinetic
public import Papers.arxiv_2512_02989.Models
public import Papers.arxiv_2512_02989.SchemeProperties

import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity Preservation of the 2-Canal Relaxation Scheme (`arXiv:2512.02989v1`, Section 4.4)

Formalization under standard Lean axioms of the positivity-preserving and dry-cell zero-discharge
invariance theorems of Section 4.4 Proposition 1 (`main_Tenna.tex:702-718`) of Tommaso Tenna
(2025), *Relaxation Schemes for Flows in Networks: Application to Shallow Water and Blood Flow
Equations* (`arXiv:2512.02989v1`), for both homogeneous and well-balanced 2-canal schemes,
together with counterexamples establishing necessity of the CFL bounds.

## Main declarations

* `junctionSolveSW_left_char_nonneg`, `junctionSolveSW_right_char_nonneg`: junction positivity
  invariants.
* `conservativeUpdate_lf_zero_eq`, `conservativeUpdate_lf_dry_invariant`,
  `laxFriedrichsFlux_junction_left_zero`, `laxFriedrichsFlux_junction_right_zero`: 1-cell and
  junction flux-decomposition lemmas.
* `twoCanalStep_nonneg`, `twoCanalStep_pos`, `twoCanalStep_sw_pos`, `twoCanalStep_bf_nonneg`,
  `twoCanalStep_bf_dry_invariant`, `twoCanalIter_bf_nonneg_of_waveSpeed`,
  `twoCanalIter_sw_pos`, `twoCanalStep_dry_invariant`, `twoCanalIter_sw_nonneg`: homogeneous
  2-canal positivity and dry invariance (Proposition 1).
* `twoCanalStepSWWB_nonneg`, `twoCanalStepSWWB_dry_invariant`, `twoCanalIterSWWB_nonneg`,
  `twoCanalStepBFWB_nonneg`, `twoCanalStepBFWB_dry_invariant`, `twoCanalIterBFWB_nonneg`,
  `twoCanalIterBFWB_nonneg_of_waveSpeed`: well-balanced 2-canal positivity and dry invariance
  (Proposition 1).
* `counterexample_positivity_without_cfl`, `counterexample_dry_unit_cfl_negativity`: necessity
  of CFL `≤ 1` (and strict CFL `< 1` on multi-step dry states).

## Source correspondence

* Proposition 1 (`main_Tenna.tex:702-718`): positivity-preservation theorems above (mass
  conservation is in `SchemeProperties.lean`, Proposition 2 entropy dissipation is in
  `EntropyDissipation.lean`, and Proposition 3 well-balancing is in `WellBalanced.lean`).

## Formalization notes

* For arterial well-balanced positivity (`twoCanalIterBFWB_nonneg_of_waveSpeed`), the paper writes
  `λ ≥ |U| + √(p')` (`main_Tenna.tex:709`), whereas the momentum-corrected arterial wave speed is
  `|v| + √(α (α - 1) v² + π'(a) / ρ)`; moreover, when dry states `h = 0` occur, unit CFL
  `(Δt / Δx) λ = 1` does not prevent negative heights at step 2
  (`counterexample_dry_unit_cfl_negativity`), requiring strict CFL `< 1` (`twoCanalIter_sw_nonneg`)
  or strictly positive initial heights (`twoCanalIter_sw_pos`).
-/

public section

noncomputable section

open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2512_02989

/-! ### 1. Generic Flux and Reconstruction Helpers -/

section PositivityPreservation

private def idRecon (_ _ : ℝ) (u1 u2 : Fin 2 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (u1, u2)
private def genWBFluxL (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (NL : ℤ)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = NL then let p := recon (zL NL) (zR 1) (UL NL) (UR 1)
    laxFriedrichsFlux F lamL p.1 (junctionSolveSW lamL lamR p.1 p.2)
  else let u := extLeft NL lamL lamR UL UR; let z := extTopoLeft NL zL zR
    let p := recon (z k) (z (k + 1)) (u k) (u (k + 1)); laxFriedrichsFlux F lamL p.1 p.2
private def genWBFluxR (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (NL NR : ℤ)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = 0 then let p := recon (zL NL) (zR 1) (UL NL) (UR 1)
    laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR p.1 p.2) p.2
  else let u := extRight NL NR lamL lamR UL UR; let z := extTopoRight NL NR zL zR
    let p := recon (z k) (z (k + 1)) (u k) (u (k + 1)); laxFriedrichsFlux F lamR p.1 p.2
private lemma genWBFluxL_at {F recon NL lamL lamR zL zR UL UR} :
    genWBFluxL F recon NL lamL lamR zL zR UL UR NL =
      let j := recon (zL NL) (zR 1) (UL NL) (UR 1)
      laxFriedrichsFlux F lamL j.1 (junctionSolveSW lamL lamR j.1 j.2) := by simp [genWBFluxL]
private lemma genWBFluxL_ne {F recon NL lamL lamR zL zR UL UR} {k : ℤ} (hk : k ≠ NL) :
    genWBFluxL F recon NL lamL lamR zL zR UL UR k =
      let p := recon (extTopoLeft NL zL zR k) (extTopoLeft NL zL zR (k + 1))
        (extLeft NL lamL lamR UL UR k) (extLeft NL lamL lamR UL UR (k + 1))
      laxFriedrichsFlux F lamL p.1 p.2 := by simp [genWBFluxL, hk]
private lemma genWBFluxR_at {F recon NL NR lamL lamR zL zR UL UR} :
    genWBFluxR F recon NL NR lamL lamR zL zR UL UR 0 =
      let j := recon (zL NL) (zR 1) (UL NL) (UR 1)
      laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR j.1 j.2) j.2 := by simp [genWBFluxR]
private lemma genWBFluxR_ne {F recon NL NR lamL lamR zL zR UL UR} {k : ℤ} (hk : k ≠ 0) :
    genWBFluxR F recon NL NR lamL lamR zL zR UL UR k =
      let p := recon (extTopoRight NL NR zL zR k) (extTopoRight NL NR zL zR (k + 1))
        (extRight NL NR lamL lamR UL UR k) (extRight NL NR lamL lamR UL UR (k + 1))
      laxFriedrichsFlux F lamR p.1 p.2 := by simp [genWBFluxR, hk]
private lemma genWBFluxL_idRecon (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {NL : ℤ} (hNL : 1 ≤ NL)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    genWBFluxL F idRecon NL lamL lamR zL zR UL UR = fun k ↦ laxFriedrichsFlux F lamL
      (extLeft NL lamL lamR UL UR k) (extLeft NL lamL lamR UL UR (k + 1)) := by
  funext k; by_cases hk : k = NL
  · rw [hk, genWBFluxL_at]; simp [idRecon, hNL, show (0 : ℤ) ≤ NL by omega]
  · rw [genWBFluxL_ne hk]; rfl
private lemma genWBFluxR_idRecon (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL : ℤ) {NR : ℤ} (hNR : 1 ≤ NR)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    genWBFluxR F idRecon NL NR lamL lamR zL zR UL UR = fun k ↦ laxFriedrichsFlux F lamR
      (extRight NL NR lamL lamR UL UR k) (extRight NL NR lamL lamR UL UR (k + 1)) := by
  funext k; by_cases hk : k = 0
  · rw [hk, genWBFluxR_at]; simp [idRecon, hNR]
  · rw [genWBFluxR_ne hk]; rfl

/-! ### 2. Characteristic, Junction, and Reconstruction Helpers -/

/-- Outgoing-to-left positivity invariant `0 ≤ λ_ℓ h^* - q^*` for `junctionSolveSW` when
`λ_r ≤ λ_ℓ`. -/
theorem junctionSolveSW_left_char_nonneg {lamL lamR : ℝ} (hL : 0 < lamL) (hR : 0 < lamR)
    (hle : lamR ≤ lamL) {uLm uRp : Fin 2 → ℝ} (ha : 0 ≤ uLm 0 + uLm 1 / lamL)
    (hb : 0 ≤ uRp 0 - uRp 1 / lamR) :
    0 ≤ lamL * junctionSolveSW lamL lamR uLm uRp 0 - junctionSolveSW lamL lamR uLm uRp 1 := by
  have hsub := sub_nonneg.mpr hle; have hden : 0 < lamL + lamR := by linarith
  rw [show lamL * junctionSolveSW lamL lamR uLm uRp 0 - junctionSolveSW lamL lamR uLm uRp 1 =
      (lamL * (lamL - lamR) * (uLm 0 + uLm 1 / lamL) + 2 * lamL * lamR * (uRp 0 - uRp 1 / lamR))
        / (lamL + lamR) by
    rw [junctionSolveSW_zero, junctionSolveSW_one]; field_simp [hL.ne', hR.ne', hden.ne']; ring]
  positivity

/-- Incoming-to-right positivity invariant `0 ≤ λ_r h^* + q^*` for `junctionSolveSW` when
`λ_ℓ ≤ λ_r`. -/
theorem junctionSolveSW_right_char_nonneg {lamL lamR : ℝ} (hL : 0 < lamL) (hR : 0 < lamR)
    (hle : lamL ≤ lamR) {uLm uRp : Fin 2 → ℝ} (ha : 0 ≤ uLm 0 + uLm 1 / lamL)
    (hb : 0 ≤ uRp 0 - uRp 1 / lamR) :
    0 ≤ lamR * junctionSolveSW lamL lamR uLm uRp 0 + junctionSolveSW lamL lamR uLm uRp 1 := by
  have hsub := sub_nonneg.mpr hle; have hden : 0 < lamL + lamR := by linarith
  rw [show lamR * junctionSolveSW lamL lamR uLm uRp 0 + junctionSolveSW lamL lamR uLm uRp 1 =
      (2 * lamL * lamR * (uLm 0 + uLm 1 / lamL) + lamR * (lamR - lamL) * (uRp 0 - uRp 1 / lamR))
        / (lamL + lamR) by
    rw [junctionSolveSW_zero, junctionSolveSW_one]; field_simp [hL.ne', hR.ne', hden.ne']; ring]
  positivity

private lemma harmonic_mean_le_max {lamL lamR : ℝ} (hL : 0 < lamL) (hR : 0 < lamR) :
    2 * lamL * lamR / (lamL + lamR) ≤ max lamL lamR := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sub_nonneg.mpr (le_max_left lamL lamR), sub_nonneg.mpr (le_max_right lamL lamR)]
private lemma mul_harmonic_mean_le_one {σ lamL lamR : ℝ} (hσ : 0 ≤ σ) (hL : 0 < lamL)
    (hR : 0 < lamR) (hcL : σ * lamL ≤ 1) (hcR : σ * lamR ≤ 1) :
    σ * (2 * lamL * lamR / (lamL + lamR)) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (harmonic_mean_le_max hL hR) hσ).trans
    ((le_total lamL lamR).elim (fun h ↦ by rwa [max_eq_right h]) (fun h ↦ by rwa [max_eq_left h]))
private lemma subchar_of_abs_le {h q lam : ℝ} (hlam : 0 < lam) (habs : |q| ≤ lam * h) :
    0 ≤ h + q / lam ∧ 0 ≤ h - q / lam :=
  have ⟨h1, h2⟩ := abs_le.mp habs
  ⟨by linarith [show -h ≤ q / lam from (le_div_iff₀ hlam).mpr (by linarith)],
    by linarith [show q / lam ≤ h from (div_le_iff₀ hlam).mpr (by linarith)]⟩
private lemma subchar_of_abs_lt {h q lam : ℝ} (hlam : 0 < lam) (habs : |q| < lam * h) :
    0 < h + q / lam ∧ 0 < h - q / lam :=
  have ⟨h1, h2⟩ := abs_lt.mp habs
  ⟨by linarith [show -h < q / lam from (lt_div_iff₀ hlam).mpr (by linarith)],
    by linarith [show q / lam < h from (div_lt_iff₀ hlam).mpr (by linarith)]⟩
private lemma abs_le_of_vel_le {u : Fin 2 → ℝ} {lam : ℝ} (h0 : 0 ≤ u 0)
    (hzero : u 0 = 0 → u 1 = 0) (hvel : 0 < u 0 → |swVel u| ≤ lam) : |u 1| ≤ lam * u 0 := by
  rcases h0.eq_or_lt with hz | hpos
  · rw [← hz, hzero hz.symm, abs_zero, mul_zero]
  · have h := hvel hpos; rwa [swVel_def, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h
private lemma abs_lt_of_vel_lt {u : Fin 2 → ℝ} {lam : ℝ} (h0 : 0 < u 0)
    (hvel : |swVel u| < lam) : |u 1| < lam * u 0 := by
  rwa [swVel_def, abs_div, abs_of_pos h0, div_lt_iff₀ h0] at hvel
private lemma abs_le_of_vel_lt {u : Fin 2 → ℝ} {lam : ℝ} (h0 : 0 ≤ u 0)
    (hzero : u 0 = 0 → u 1 = 0) (hvel : 0 < u 0 → |swVel u| < lam) : |u 1| ≤ lam * u 0 :=
  abs_le_of_vel_le h0 hzero fun hp ↦ (hvel hp).le
private lemma sw_vel_lt_of_speed {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ} {lam : ℝ} (h0 : 0 < u 0)
    (hs : |swVel u| + Real.sqrt (g * u 0) ≤ lam) : |swVel u| < lam :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (Real.sqrt_pos.mpr (mul_pos hg h0))) hs
private lemma bf_vel_lt_of_waveSpeed {α β ρ a₀ : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) {u : Fin 2 → ℝ} {lam : ℝ} (h0 : 0 < u 0) (hs : |swVel u| + Real.sqrt
      (α * (α - 1) * swVel u ^ 2 + (1 / ρ) * bfIntegratedPressureDeriv β a₀ (u 0)) ≤ lam) :
    (|swVel u| < lam) :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by
    have := sub_nonneg.mpr hα; rw [bfIntegratedPressureDeriv_def]; positivity))) hs
private def IsSubState (lam : ℝ) (u : Fin 2 → ℝ) : Prop := 0 ≤ u 0 ∧ |u 1| ≤ lam * u 0
private def IsVelState (lam : ℝ) (u : Fin 2 → ℝ) : Prop :=
  0 ≤ u 0 ∧ (u 0 = 0 → u 1 = 0) ∧ (0 < u 0 → |swVel u| < lam)
private def IsHydroSub (u p : Fin 2 → ℝ) : Prop :=
  0 ≤ p 0 ∧ p 0 ≤ u 0 ∧ p 1 = if u 0 = 0 then 0 else p 0 * (u 1 / u 0)
private def ReconOK (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Prop := ∀ z1 z2 u1 u2,
  (0 ≤ u1 0 → (u1 0 = 0 → u1 1 = 0) → IsHydroSub u1 (recon z1 z2 u1 u2).1) ∧
  (0 ≤ u2 0 → (u2 0 = 0 → u2 1 = 0) → IsHydroSub u2 (recon z1 z2 u1 u2).2)
private def flipM (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0, -u 1]
private lemma flipM_flipM (u : Fin 2 → ℝ) : flipM (flipM u) = u := by
  ext i; revert i; rw [Fin.forall_fin_two]; simp [flipM]
private lemma isSubState_flipM {lam : ℝ} {u : Fin 2 → ℝ} (h : IsSubState lam u) :
    IsSubState lam (flipM u) := ⟨h.1, by simpa [flipM, abs_neg] using h.2⟩
private lemma isVelState_flipM {lam : ℝ} {u : Fin 2 → ℝ} (h : IsVelState lam u) :
    IsVelState lam (flipM u) := ⟨h.1, fun hz ↦ by simp [flipM, h.2.1 hz],
  fun hp ↦ by simpa [flipM, swVel_def, neg_div, abs_neg] using h.2.2 hp⟩
private lemma isHydroSub_flipM {u p : Fin 2 → ℝ} (h : IsHydroSub u p) :
    IsHydroSub (flipM u) (flipM p) :=
  ⟨h.1, h.2.1, by by_cases hz : u 0 = 0 <;> simp [flipM, hz, h.2.2]; ring⟩
private lemma isVelState_refl {lam : ℝ} {u : Fin 2 → ℝ} (h : IsVelState lam u) :
    IsVelState lam (reflectiveGhost u) :=
  ⟨by simpa using h.1, fun hz ↦ by simp [reflectiveGhost_one, h.2.1 (by simpa using hz)],
    fun hp ↦ by simpa [swVel_def, neg_div, abs_neg] using h.2.2 (by simpa using hp)⟩
private lemma fin2_eq_zero {u : Fin 2 → ℝ} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩
private lemma recon_eq_zero_of_zero {u p : Fin 2 → ℝ} (hu0 : u 0 = 0) (hp : IsHydroSub u p) :
    p = 0 := fin2_eq_zero (le_antisymm (hp.2.1.trans hu0.le) hp.1) (by simp [hp.2.2, hu0])
private lemma reconstructed_left_bounds {lam : ℝ} (hlam : 0 < lam) {uL uP : Fin 2 → ℝ}
    (hL : IsSubState lam uL) (hP : IsHydroSub uL uP) :
    0 ≤ uP 0 + uP 1 / lam ∧ uP 0 + uP 1 / lam ≤ uL 0 + uL 1 / lam := by
  by_cases hz : uL 0 = 0
  · have hL1 : uL 1 = 0 := abs_nonpos_iff.mp (by simpa [hz] using hL.2)
    simp [hz, hL1, le_antisymm (hP.2.1.trans hz.le) hP.1, hP.2.2]
  · have hpos : 0 < uL 0 := lt_of_le_of_ne hL.1 (Ne.symm hz)
    have hLc := (subchar_of_abs_le hlam hL.2).1
    have hid : uP 0 + uP 1 / lam = (uP 0 / uL 0) * (uL 0 + uL 1 / lam) := by
      simp [hP.2.2, hz]; field_simp [hlam.ne', hpos.ne']
    exact ⟨hid ▸ mul_nonneg (div_nonneg hP.1 hpos.le) hLc,
      hid ▸ mul_le_of_le_one_left hLc ((div_le_one hpos).mpr hP.2.1)⟩
private lemma reconstructed_right_bounds {lam : ℝ} (hlam : 0 < lam) {uR uP : Fin 2 → ℝ}
    (hR : IsSubState lam uR) (hP : IsHydroSub uR uP) :
    0 ≤ uP 0 - uP 1 / lam ∧ uP 0 - uP 1 / lam ≤ uR 0 - uR 1 / lam := by
  simpa [flipM, sub_eq_add_neg, neg_div] using
    reconstructed_left_bounds hlam (isSubState_flipM hR) (isHydroSub_flipM hP)
private lemma reconstructed_left_eq_zero_of_char_zero {lam : ℝ} (hlam : 0 < lam)
    {uL uP : Fin 2 → ℝ} (hLvel : 0 < uL 0 → |swVel uL| < lam) (hP : IsHydroSub uL uP)
    (hchar : uP 0 + uP 1 / lam = 0) : uP = 0 := by
  rcases hP.1.eq_or_lt with hpz | hppos
  · exact fin2_eq_zero hpz.symm (by by_cases hz : uL 0 = 0 <;> simp [hP.2.2, hz, ← hpz])
  · have hLpos : 0 < uL 0 := lt_of_lt_of_le hppos hP.2.1
    have hid : uP 0 + uP 1 / lam = (uP 0 / uL 0) * (uL 0 + uL 1 / lam) := by
      simp [hP.2.2, hLpos.ne']; field_simp [hlam.ne', hLpos.ne']
    exfalso; linarith [mul_pos (div_pos hppos hLpos)
      (subchar_of_abs_lt hlam (abs_lt_of_vel_lt hLpos (hLvel hLpos))).1]
private lemma reconstructed_right_eq_zero_of_char_zero {lam : ℝ} (hlam : 0 < lam)
    {uR uP : Fin 2 → ℝ} (hRvel : 0 < uR 0 → |swVel uR| < lam) (hP : IsHydroSub uR uP)
    (hchar : uP 0 - uP 1 / lam = 0) : uP = 0 := by
  have hz := reconstructed_left_eq_zero_of_char_zero hlam (uL := flipM uR) (uP := flipM uP)
    (fun h ↦ by simpa [flipM, swVel_def, neg_div, abs_neg] using hRvel h) (isHydroSub_flipM hP)
    (by simpa [flipM, sub_eq_add_neg, neg_div] using hchar)
  exact fin2_eq_zero (by simpa [flipM] using congrFun hz 0)
    (by simpa [flipM] using congrFun hz 1)
private lemma idRecon_ok : ReconOK idRecon :=
  have h (u : Fin 2 → ℝ) (h0 : 0 ≤ u 0) (hz : u 0 = 0 → u 1 = 0) : IsHydroSub u u :=
    ⟨h0, le_rfl, by by_cases hu : u 0 = 0 <;> simp [hu, hz, mul_div_cancel₀]⟩
  fun _ _ u1 u2 ↦ ⟨h u1, h u2⟩
private lemma swRecon_ok : ReconOK reconstructSWStates := fun _ _ _ _ ↦
  ⟨fun h1 _ ↦ ⟨by rw [reconstructSWStates_fst_zero]; exact hydrostaticDepthLeft_nonneg _ _ _,
      by rw [reconstructSWStates_fst_zero]; exact hydrostaticDepthLeft_le h1 _ _,
      by rw [reconstructSWStates_fst_zero, reconstructSWStates_fst_one]⟩,
   fun h2 _ ↦ ⟨by rw [reconstructSWStates_snd_zero]; exact hydrostaticDepthRight_nonneg _ _ _,
      by rw [reconstructSWStates_snd_zero]; exact hydrostaticDepthRight_le h2 _ _,
      by rw [reconstructSWStates_snd_zero, reconstructSWStates_snd_one]⟩⟩
private lemma bfRecon_ok : ReconOK reconstructBFStates := fun _ _ _ _ ↦
  ⟨fun h1 _ ↦ ⟨by rw [reconstructBFStates_fst_zero]; exact bfHydrostaticAreaLeft_nonneg _ _ _,
      by rw [reconstructBFStates_fst_zero]; exact bfHydrostaticAreaLeft_le h1 _ _,
      by rw [reconstructBFStates_fst_zero, reconstructBFStates_fst_one]⟩,
   fun h2 _ ↦ ⟨by rw [reconstructBFStates_snd_zero]; exact bfHydrostaticAreaRight_nonneg _ _ _,
      by rw [reconstructBFStates_snd_zero]; exact bfHydrostaticAreaRight_le h2 _ _,
      by rw [reconstructBFStates_snd_zero, reconstructBFStates_snd_one]⟩⟩

/-! ### 3. Generic 1-Cell Lax–Friedrichs, Junction-Flux, and Lower-Bound Helpers -/

private lemma lf_zero_eq_char {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1) {lam : ℝ}
    (hlam : lam ≠ 0) (u1 u2 : Fin 2 → ℝ) : laxFriedrichsFlux F lam u1 u2 0 =
      (lam / 2) * ((u1 0 + u1 1 / lam) - (u2 0 - u2 1 / lam)) := by
  simp only [laxFriedrichsFlux_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hF]
  field_simp [hlam]; ring

/-- Single-cell Lax–Friedrichs mass update decomposition into convex/characteristic terms. -/
theorem conservativeUpdate_lf_zero_eq {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    (dt dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℤ → Fin 2 → ℝ) (i : ℤ) :
    conservativeUpdate dt dx u (fun k ↦ laxFriedrichsFlux F lam (u k) (u (k + 1))) i 0 =
      (1 - (dt / dx) * lam) * u i 0 +
        ((dt / dx) * lam / 2) * (u (i - 1) 0 + u (i - 1) 1 / lam) +
        ((dt / dx) * lam / 2) * (u (i + 1) 0 - u (i + 1) 1 / lam) := by
  rw [conservativeUpdate_def, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    show (i - 1) + 1 = i from by omega, lf_zero_eq_char hF hlam, lf_zero_eq_char hF hlam]; ring

/-- Incoming junction-endpoint mass-flux identity under `Φ_ℓ(u_i, u^*) = 0`. -/
theorem laxFriedrichsFlux_junction_left_zero {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hF : ∀ u, F u 0 = u 1) {lamL : ℝ} (hlamL : lamL ≠ 0) {u_i uStar : Fin 2 → ℝ}
    (hPhi : phiL lamL u_i uStar = 0) :
    laxFriedrichsFlux F lamL u_i uStar 0 = uStar 1 ∧
      laxFriedrichsFlux F lamL u_i uStar 0 =
        (1 / 2 : ℝ) * (lamL * u_i 0 + u_i 1) - (1 / 2 : ℝ) * (lamL * uStar 0 - uStar 1) := by
  rw [phiL_def] at hPhi
  have hmul : lamL * (uStar 0 - u_i 0) = u_i 1 - uStar 1 := by
    have := congrArg (lamL * ·) hPhi; field_simp [hlamL] at this; linarith
  simp only [laxFriedrichsFlux_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hF]
  exact ⟨by linarith, by linarith⟩

/-- Outgoing junction-endpoint mass-flux identity under `Φ_r(u_1, u^*) = 0`. -/
theorem laxFriedrichsFlux_junction_right_zero {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hF : ∀ u, F u 0 = u 1) {lamR : ℝ} (hlamR : lamR ≠ 0) {u_1 uStar : Fin 2 → ℝ}
    (hPhi : phiR lamR u_1 uStar = 0) :
    -laxFriedrichsFlux F lamR uStar u_1 0 = -uStar 1 ∧
      -laxFriedrichsFlux F lamR uStar u_1 0 =
        (1 / 2 : ℝ) * (lamR * u_1 0 - u_1 1) - (1 / 2 : ℝ) * (lamR * uStar 0 + uStar 1) := by
  rw [phiR_def] at hPhi
  have hmul : lamR * (u_1 0 - uStar 0) = u_1 1 - uStar 1 := by
    have := congrArg (lamR * ·) hPhi; field_simp [hlamR] at this; linarith
  simp only [laxFriedrichsFlux_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hF]
  exact ⟨by linarith, by linarith⟩

/-- Dry-cell invariance for a 1-cell Lax–Friedrichs `conservativeUpdate` under `0 ≤ cfl ≤ 1`:
whenever `uNew_i 0 = 0`, necessarily `uNew_i 1 = 0`. -/
theorem conservativeUpdate_lf_dry_invariant {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lam : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlam : 0 < lam) (hcfl : (dt / dx) * lam ≤ 1)
    (u : ℤ → Fin 2 → ℝ) (i : ℤ) (hm : 0 ≤ u (i - 1) 0 ∧ (u (i - 1) 0 = 0 → u (i - 1) 1 = 0) ∧
      (0 < u (i - 1) 0 → |swVel (u (i - 1))| < lam))
    (h0 : 0 ≤ u i 0 ∧ (u i 0 = 0 → u i 1 = 0) ∧ (0 < u i 0 → |swVel (u i)| < lam))
    (hp : 0 ≤ u (i + 1) 0 ∧ (u (i + 1) 0 = 0 → u (i + 1) 1 = 0) ∧
      (0 < u (i + 1) 0 → |swVel (u (i + 1))| < lam))
    (hzero : conservativeUpdate dt dx u
      (fun k ↦ laxFriedrichsFlux F lam (u k) (u (k + 1))) i 0 = 0) :
    conservativeUpdate dt dx u (fun k ↦ laxFriedrichsFlux F lam (u k) (u (k + 1))) i 1 = 0 := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp only [conservativeUpdate_zero_dt] at hzero ⊢; exact h0.2.1 hzero
  · have hcfl_pos : 0 < (dt / dx) * lam := by positivity
    rw [conservativeUpdate_lf_zero_eq hF dt dx hlam.ne'] at hzero
    have haM := (subchar_of_abs_le hlam (abs_le_of_vel_lt hm.1 hm.2.1 hm.2.2)).1
    have hbP := (subchar_of_abs_le hlam (abs_le_of_vel_lt hp.1 hp.2.1 hp.2.2)).2
    have ht1 : 0 ≤ (1 - (dt / dx) * lam) * u i 0 := mul_nonneg (sub_nonneg.mpr hcfl) h0.1
    have hum : u (i - 1) = 0 := hm.1.eq_or_lt.elim (fun h ↦ fin2_eq_zero h.symm (hm.2.1 h.symm))
      fun h ↦ by nlinarith [(subchar_of_abs_lt hlam (abs_lt_of_vel_lt h (hm.2.2 h))).1]
    have hup : u (i + 1) = 0 := hp.1.eq_or_lt.elim (fun h ↦ fin2_eq_zero h.symm (hp.2.1 h.symm))
      fun h ↦ by nlinarith [(subchar_of_abs_lt hlam (abs_lt_of_vel_lt h (hp.2.2 h))).2]
    rcases hcfl.eq_or_lt with hcfl_eq | hcfl_lt
    · rw [conservativeUpdate_def, show (i - 1) + 1 = i by omega, hum, hup]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, laxFriedrichsFlux_def,
        Pi.add_apply, Pi.neg_apply, sub_zero, zero_sub]
      rw [eq_inv_of_mul_eq_one_left hcfl_eq]; field_simp [hlam.ne']; ring
    · have hui0 : u i 0 = 0 := by nlinarith
      simp [conservativeUpdate_def, show (i - 1) + 1 = i by omega, hum,
        fin2_eq_zero hui0 (h0.2.1 hui0), hup]
private def flipF (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(F (flipM u) 0), F (flipM u) 1]
private lemma flipF_zero {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1) (u : Fin 2 → ℝ) :
    flipF F u 0 = u 1 := by simp [flipF, hF, flipM]
private lemma lf_flipM_zero (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam : ℝ) (u1 u2 : Fin 2 → ℝ) :
    laxFriedrichsFlux (flipF F) lam (flipM u2) (flipM u1) 0 =
      -laxFriedrichsFlux F lam u1 u2 0 := by
  simp only [laxFriedrichsFlux_def, flipF, flipM_flipM, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, Matrix.cons_val_zero]; simp only [flipM, Matrix.cons_val_zero]; ring
private lemma lf_flipM_one (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam : ℝ) (u1 u2 : Fin 2 → ℝ) :
    laxFriedrichsFlux (flipF F) lam (flipM u2) (flipM u1) 1 =
      laxFriedrichsFlux F lam u1 u2 1 := by
  simp only [laxFriedrichsFlux_def, flipF, flipM_flipM, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [flipM, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma junctionSolveSW_flipM (lamL lamR : ℝ) (u1 u2 : Fin 2 → ℝ) :
    junctionSolveSW lamR lamL (flipM u2) (flipM u1) = flipM (junctionSolveSW lamL lamR u1 u2) := by
  ext k; fin_cases k <;> simp [junctionSolveSW_zero, junctionSolveSW_one, flipM] <;> ring
private lemma cell_wb_interior_lower_bound {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lam : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlam : 0 < lam)
    {uM uLM uLP uRM uRP : Fin 2 → ℝ} (hRM : uRM 0 + uRM 1 / lam ≤ uM 0 + uM 1 / lam)
    (hLP : uLP 0 - uLP 1 / lam ≤ uM 0 - uM 1 / lam) :
    (1 - (dt / dx) * lam) * uM 0 + ((dt / dx) * lam / 2) * (uLM 0 + uLM 1 / lam) +
        ((dt / dx) * lam / 2) * (uRP 0 - uRP 1 / lam) ≤ uM 0 - (dt / dx) *
      (laxFriedrichsFlux F lam uRM uRP 0 - laxFriedrichsFlux F lam uLM uLP 0) := by
  rw [lf_zero_eq_char hF hlam.ne' uRM uRP, lf_zero_eq_char hF hlam.ne' uLM uLP]
  linarith [mul_nonneg (by positivity : 0 ≤ (dt / dx) * lam / 2) (sub_nonneg.mpr hRM),
    mul_nonneg (by positivity : 0 ≤ (dt / dx) * lam / 2) (sub_nonneg.mpr hLP)]
private lemma cell_wb_junction_left_lower_bound {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hF : ∀ u, F u 0 = u 1) {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hlamL : 0 < lamL) (hlamR : 0 < lamR) {uM uLM uLP uRM uRP : Fin 2 → ℝ}
    (hRM : uRM 0 + uRM 1 / lamL ≤ uM 0 + uM 1 / lamL)
    (hLP : uLP 0 - uLP 1 / lamL ≤ uM 0 - uM 1 / lamL) :
    let uStar := junctionSolveSW lamL lamR uRM uRP
    (1 / 2) * (1 - (dt / dx) * (2 * lamL * lamR / (lamL + lamR))) * (uM 0 + uM 1 / lamL) +
        (1 / 2) * (1 - (dt / dx) * lamL) * (uM 0 - uM 1 / lamL) +
        (dt / dx) * (lamL * lamR / (lamL + lamR)) * (uRP 0 - uRP 1 / lamR) +
        ((dt / dx) * lamL / 2) * (uLM 0 + uLM 1 / lamL) ≤ uM 0 - (dt / dx) *
      (laxFriedrichsFlux F lamL uRM uStar 0 - laxFriedrichsFlux F lamL uLM uLP 0) := by
  intro uStar; have hden : lamL + lamR ≠ 0 := by linarith
  have hs := junctionSolveSW_spec hlamL.ne' hlamR.ne' hden uRM uRP
  have hj := (junctionSolveSW_massFlux_eq hF hlamL.ne' hlamR.ne' uRM uRP uStar uStar hs.1 hs.2).1
  have h1 := sub_nonneg.mpr hRM; have h2 := sub_nonneg.mpr hLP
  rw [← sub_nonneg]; convert (by positivity : 0 ≤ (dt / dx) * (lamL * lamR / (lamL + lamR)) *
      ((uM 0 + uM 1 / lamL) - (uRM 0 + uRM 1 / lamL)) +
    ((dt / dx) * lamL / 2) * ((uM 0 - uM 1 / lamL) - (uLP 0 - uLP 1 / lamL))) using 1
  rw [hj, lf_zero_eq_char hF hlamL.ne' uLM uLP]; simp only [uStar, junctionSolveSW_one]
  field_simp [hlamL.ne', hlamR.ne', hden]; ring

/-! ### 4. Step Positivity/Dry-Invariance Engines and Homogeneous 2-Canal Theorems -/

private lemma interior_pos_of_lb {dt dx lam uM0 aLM bRP val : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hlam : 0 < lam) (hcfl : (dt / dx) * lam ≤ 1) (huM : 0 ≤ uM0) (haLM : 0 < aLM)
    (hbRP : 0 ≤ bRP) (hlb : (1 - (dt / dx) * lam) * uM0 + ((dt / dx) * lam / 2) * aLM +
      ((dt / dx) * lam / 2) * bRP ≤ val) : 0 < val := by
  linarith [mul_nonneg (sub_nonneg.mpr hcfl) huM,
    mul_pos (by positivity : 0 < (dt / dx) * lam / 2) haLM,
    mul_nonneg (by positivity : 0 ≤ (dt / dx) * lam / 2) hbRP]
private lemma junction_pos_of_lb {dt dx lam1 lam2 aM bM cOpp dAdj val : ℝ} (hdt : 0 < dt)
    (hdx : 0 < dx) (hl1 : 0 < lam1) (hl2 : 0 < lam2) (hc1 : (dt / dx) * lam1 ≤ 1)
    (hc2 : (dt / dx) * lam2 ≤ 1) (ha : 0 ≤ aM) (hb : 0 ≤ bM) (hc : 0 < cOpp) (hd : 0 ≤ dAdj)
    (hlb : (1 / 2) * (1 - (dt / dx) * (2 * lam1 * lam2 / (lam1 + lam2))) * aM +
        (1 / 2) * (1 - (dt / dx) * lam1) * bM + (dt / dx) * (lam1 * lam2 / (lam1 + lam2)) * cOpp +
        ((dt / dx) * lam1 / 2) * dAdj ≤ val) : 0 < val := by
  have hm := mul_harmonic_mean_le_one (div_nonneg hdt.le hdx.le) hl1 hl2 hc1 hc2
  nlinarith [show 0 < (dt / dx) * (lam1 * lam2 / (lam1 + lam2)) * cOpp by positivity,
    show 0 ≤ ((dt / dx) * lam1 / 2) * dAdj by positivity]
private lemma wb_interior_nonneg {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lam : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlam : 0 < lam) (hcfl : (dt / dx) * lam ≤ 1)
    {uLM₀ uM uRP₀ uLM uLP uRM uRP : Fin 2 → ℝ} (hLM : IsSubState lam uLM₀)
    (hM : IsSubState lam uM) (hRP : IsSubState lam uRP₀) (hrLM : IsHydroSub uLM₀ uLM)
    (hrLP : IsHydroSub uM uLP) (hrRM : IsHydroSub uM uRM) (hrRP : IsHydroSub uRP₀ uRP) :
    0 ≤ uM 0 - (dt / dx) *
      (laxFriedrichsFlux F lam uRM uRP 0 - laxFriedrichsFlux F lam uLM uLP 0) := by
  have hlb := cell_wb_interior_lower_bound hF hdt hdx hlam (uLM := uLM) (uRP := uRP)
    (reconstructed_left_bounds hlam hM hrRM).2 (reconstructed_right_bounds hlam hM hrLP).2
  have c : 0 ≤ (dt / dx) * lam / 2 := by positivity
  linarith [mul_nonneg (sub_nonneg.mpr hcfl) hM.1,
    mul_nonneg c (reconstructed_left_bounds hlam hLM hrLM).1,
    mul_nonneg c (reconstructed_right_bounds hlam hRP hrRP).1]
private lemma wb_junction_left_nonneg {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    {uLM₀ uM uR₁ uLM uLP uJ1 uJ2 : Fin 2 → ℝ} (hLM : IsSubState lamL uLM₀)
    (hM : IsSubState lamL uM) (hR₁ : IsSubState lamR uR₁) (hrLM : IsHydroSub uLM₀ uLM)
    (hrLP : IsHydroSub uM uLP) (hrJ1 : IsHydroSub uM uJ1) (hrJ2 : IsHydroSub uR₁ uJ2) :
    0 ≤ uM 0 - (dt / dx) * (laxFriedrichsFlux F lamL uJ1 (junctionSolveSW lamL lamR uJ1 uJ2) 0 -
      laxFriedrichsFlux F lamL uLM uLP 0) := by
  have hlb := cell_wb_junction_left_lower_bound hF hdt hdx hlamL hlamR (uLM := uLM) (uRP := uJ2)
    (reconstructed_left_bounds hlamL hM hrJ1).2 (reconstructed_right_bounds hlamL hM hrLP).2
  have hm := mul_harmonic_mean_le_one (div_nonneg hdt hdx.le) hlamL hlamR hcflL hcflR
  have hsc := subchar_of_abs_le hlamL hM.2
  have c1 : 0 ≤ (dt / dx) * (lamL * lamR / (lamL + lamR)) := by positivity
  have c2 : 0 ≤ (dt / dx) * lamL / 2 := by positivity
  nlinarith [(reconstructed_right_bounds hlamR hR₁ hrJ2).1,
    (reconstructed_left_bounds hlamL hLM hrLM).1]
private lemma wb_junction_right_nonneg {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    {uM uLₙ uRP₀ uRM uRP uJ1 uJ2 : Fin 2 → ℝ} (hM : IsSubState lamR uM)
    (hLₙ : IsSubState lamL uLₙ) (hRP : IsSubState lamR uRP₀) (hrRM : IsHydroSub uM uRM)
    (hrRP : IsHydroSub uRP₀ uRP) (hrJ1 : IsHydroSub uLₙ uJ1) (hrJ2 : IsHydroSub uM uJ2) :
    0 ≤ uM 0 - (dt / dx) * (laxFriedrichsFlux F lamR uRM uRP 0 -
      laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR uJ1 uJ2) uJ2 0) := by
  have h := wb_junction_left_nonneg (flipF_zero hF) hdt hdx hlamR hlamL hcflR hcflL
    (isSubState_flipM hRP) (isSubState_flipM hM) (isSubState_flipM hLₙ) (isHydroSub_flipM hrRP)
    (isHydroSub_flipM hrRM) (isHydroSub_flipM hrJ2) (isHydroSub_flipM hrJ1)
  rw [junctionSolveSW_flipM, lf_flipM_zero, lf_flipM_zero] at h
  simp only [flipM, Matrix.cons_val_zero] at h; linarith
private lemma wb_step_nonneg_aux {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hrec : ReconOK recon)
    (src : ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ) (hsrc : ∀ a b c h, src a b c h 0 = 0) {NL NR : ℤ}
    (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hlamL : 0 < lamL) (hlamR : 0 < lamR) (hcflL : (dt / dx) * lamL ≤ 1)
    (hcflR : (dt / dx) * lamR ≤ 1) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, IsSubState lamL (UL i))
    (hUR : ∀ j ∈ Finset.Icc 1 NR, IsSubState lamR (UR j)) :
    let zExtL := extTopoLeft NL zL zR; let zExtR := extTopoRight NL NR zL zR
    let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 ≤ (conservativeUpdate dt dx uL
      (genWBFluxL F recon NL lamL lamR zL zR UL UR) i +
      (dt / dx) • src (zExtL (i - 1)) (zExtL i) (zExtL (i + 1)) (uL i 0)) 0) ∧
    (∀ j ∈ Finset.Icc 1 NR, 0 ≤ (conservativeUpdate dt dx uR
      (genWBFluxR F recon NL NR lamL lamR zL zR UL UR) j +
      (dt / dx) • src (zExtR (j - 1)) (zExtR j) (zExtR (j + 1)) (uR j 0)) 0) := by
  have rL {a b l u1 u2} (h : IsSubState l u1) :=
    (hrec a b u1 u2).1 h.1 fun h0 ↦ abs_nonpos_iff.mp (by simpa [h0] using h.2)
  have rR {a b l u1 u2} (h : IsSubState l u2) :=
    (hrec a b u1 u2).2 h.1 fun h0 ↦ abs_nonpos_iff.mp (by simpa [h0] using h.2)
  have uOk k (h1 : 1 ≤ k) (h2 : k ≤ NL) := hUL k (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have vOk k (h1 : 1 ≤ k) (h2 : k ≤ NR) := hUR k (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsrc,
      mul_zero, add_zero, conservativeUpdate_def, Pi.sub_apply, show (i - 1) + 1 = i by omega,
      extLeft_of_mem_Icc lamL lamR UL UR hi.1 hi.2, genWBFluxL_ne (by omega : i - 1 ≠ NL)]
    have hLM : IsSubState lamL (extLeft NL lamL lamR UL UR (i - 1)) := by
      by_cases hk : i - 1 ≤ 0
      · simpa [hk, IsSubState, abs_neg] using uOk 1 le_rfl hNL
      · simpa [show 1 ≤ i - 1 by omega, show i - 1 ≤ NL by omega] using
          uOk (i - 1) (by omega) (by omega)
    rcases hi.2.eq_or_lt with hi_eq | hilt
    · rw [hi_eq] at hLM ⊢; rw [genWBFluxL_at]
      exact wb_junction_left_nonneg hF hdt hdx hlamL hlamR hcflL hcflR hLM (uOk NL hNL le_rfl)
        (vOk 1 le_rfl hNR) (rL hLM) (rR (uOk _ hNL le_rfl)) (rL (uOk _ hNL le_rfl))
        (rR (vOk _ le_rfl hNR))
    · rw [genWBFluxL_ne hilt.ne, extLeft_of_mem_Icc lamL lamR UL UR hi.1 hi.2,
        extLeft_of_mem_Icc lamL lamR UL UR (i := i + 1) (by omega) (by omega)]
      exact wb_interior_nonneg hF hdt hdx hlamL hcflL hLM (uOk i hi.1 hi.2)
        (uOk (i + 1) (by omega) (by omega)) (rL hLM) (rR (uOk i hi.1 hi.2))
        (rL (uOk i hi.1 hi.2)) (rR (uOk (i + 1) (by omega) (by omega)))
  · rw [Finset.mem_Icc] at hj; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsrc,
      mul_zero, add_zero, conservativeUpdate_def, Pi.sub_apply,
      extRight_of_mem_Icc NL lamL lamR UL UR hj.1 hj.2, genWBFluxR_ne (by omega : j ≠ 0)]
    have hRP : IsSubState lamR (extRight NL NR lamL lamR UL UR (j + 1)) := by
      by_cases hk : j + 1 ≤ NR
      · simpa [show 1 ≤ j + 1 by omega, hk] using vOk (j + 1) (by omega) hk
      · rw [extRight_of_gt NL lamL lamR UL UR (by omega) (by omega)]
        simpa [IsSubState, abs_neg] using vOk NR hNR le_rfl
    rcases hj.1.eq_or_lt with hj_eq | hgt
    · rw [← hj_eq] at hRP ⊢; rw [show (1 - 1 : ℤ) = 0 from rfl, genWBFluxR_at]
      exact wb_junction_right_nonneg hF hdt hdx hlamL hlamR hcflL hcflR (vOk 1 le_rfl hNR)
        (uOk NL hNL le_rfl) hRP (rL (vOk _ le_rfl hNR)) (rR hRP) (rL (uOk _ hNL le_rfl))
        (rR (vOk _ le_rfl hNR))
    · rw [genWBFluxR_ne (by omega : j - 1 ≠ 0), show (j - 1) + 1 = j from by omega,
        extRight_of_mem_Icc NL (NR := NR) lamL lamR UL UR (i := j - 1) (by omega) (by omega),
        extRight_of_mem_Icc NL lamL lamR UL UR hj.1 hj.2]
      exact wb_interior_nonneg hF hdt hdx hlamR hcflR (vOk (j - 1) (by omega) (by omega))
        (vOk j hj.1 hj.2) hRP (rL (vOk (j - 1) (by omega) (by omega))) (rR (vOk j hj.1 hj.2))
        (rL (vOk j hj.1 hj.2)) (rR hRP)
private lemma wb_interior_dry_zero {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lam : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hlam : 0 < lam) (hcfl : (dt / dx) * lam < 1)
    {uM uLM₀ uLM uLP uRM uRP₀ uRP : Fin 2 → ℝ} (hM : IsVelState lam uM)
    (hLM₀ : IsVelState lam uLM₀) (hRP₀ : IsVelState lam uRP₀) (hzero : uM 0 - (dt / dx) *
      (laxFriedrichsFlux F lam uRM uRP 0 - laxFriedrichsFlux F lam uLM uLP 0) = 0)
    (hrLM : IsHydroSub uLM₀ uLM) (hrLP : IsHydroSub uM uLP) (hrRM : IsHydroSub uM uRM)
    (hrRP : IsHydroSub uRP₀ uRP) : uM 0 = 0 ∧ (uM - (dt / dx) •
      (laxFriedrichsFlux F lam uRM uRP - laxFriedrichsFlux F lam uLM uLP)) 1 = 0 := by
  have toS {u} (h : IsVelState lam u) : IsSubState lam u := ⟨h.1, abs_le_of_vel_lt h.1 h.2.1 h.2.2⟩
  have hbL1 := reconstructed_left_bounds hlam (toS hLM₀) hrLM
  have hbR2 := reconstructed_right_bounds hlam (toS hRP₀) hrRP
  have hlb := cell_wb_interior_lower_bound hF hdt.le hdx hlam (uLM := uLM) (uRP := uRP)
    (reconstructed_left_bounds hlam (toS hM) hrRM).2
    (reconstructed_right_bounds hlam (toS hM) hrLP).2
  have hσ := div_pos hdt hdx; have hk : 0 < (dt / dx) * lam / 2 := by positivity
  have hc : 0 < 1 - (dt / dx) * lam := by linarith
  have huM0 : uM 0 = 0 := le_antisymm (by nlinarith [hM.1, hbL1.1, hbR2.1]) hM.1
  exact ⟨huM0, by rw [fin2_eq_zero huM0 (hM.2.1 huM0), reconstructed_left_eq_zero_of_char_zero hlam
      hLM₀.2.2 hrLM (le_antisymm (by nlinarith [hM.1, hbL1.1, hbR2.1]) hbL1.1),
    recon_eq_zero_of_zero huM0 hrLP, recon_eq_zero_of_zero huM0 hrRM,
    reconstructed_right_eq_zero_of_char_zero hlam hRP₀.2.2 hrRP
      (le_antisymm (by nlinarith [hM.1, hbL1.1, hbR2.1]) hbR2.1)]; simp⟩
private lemma wb_junction_left_dry_zero {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lamL lamR : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1)
    {uM uLM₀ uR₁ uLM uLP uJ1 uJ2 : Fin 2 → ℝ} (hM : IsVelState lamL uM)
    (hLM₀ : IsVelState lamL uLM₀) (hR₁ : IsVelState lamR uR₁) (hzero : uM 0 - (dt / dx) *
      (laxFriedrichsFlux F lamL uJ1 (junctionSolveSW lamL lamR uJ1 uJ2) 0 -
        laxFriedrichsFlux F lamL uLM uLP 0) = 0)
    (hrLM : IsHydroSub uLM₀ uLM) (hrLP : IsHydroSub uM uLP) (hrJ1 : IsHydroSub uM uJ1)
    (hrJ2 : IsHydroSub uR₁ uJ2) : uM 0 = 0 ∧ (uM - (dt / dx) •
      (laxFriedrichsFlux F lamL uJ1 (junctionSolveSW lamL lamR uJ1 uJ2) -
        laxFriedrichsFlux F lamL uLM uLP)) 1 = 0 := by
  have toS {l u} (h : IsVelState l u) : IsSubState l u := ⟨h.1, abs_le_of_vel_lt h.1 h.2.1 h.2.2⟩
  have hbL1 := reconstructed_left_bounds hlamL (toS hLM₀) hrLM
  have hbJ2 := reconstructed_right_bounds hlamR (toS hR₁) hrJ2
  have hsc := subchar_of_abs_le hlamL (toS hM).2
  have hlb := (cell_wb_junction_left_lower_bound hF hdt.le hdx hlamL hlamR (uLM := uLM)
    (uRP := uJ2) (reconstructed_left_bounds hlamL (toS hM) hrJ1).2
    (reconstructed_right_bounds hlamL (toS hM) hrLP).2).trans hzero.le
  have hσ := div_pos hdt hdx
  have hm : (dt / dx) * (2 * lamL * lamR / (lamL + lamR)) < 1 :=
    (mul_le_mul_of_nonneg_left (harmonic_mean_le_max hlamL hlamR) hσ.le).trans_lt
      ((le_total lamL lamR).elim (fun h ↦ by rwa [max_eq_right h])
        (fun h ↦ by rwa [max_eq_left h]))
  have h1 : 0 < (1 / 2) * (1 - (dt / dx) * (2 * lamL * lamR / (lamL + lamR))) := by linarith
  have h2 : 0 < (1 / 2) * (1 - (dt / dx) * lamL) := by linarith
  have h3 : 0 < (dt / dx) * (lamL * lamR / (lamL + lamR)) := by positivity
  have h4 : 0 < (dt / dx) * lamL / 2 := by positivity
  have haMz : uM 0 + uM 1 / lamL = 0 := by nlinarith [hsc.1, hsc.2, hbJ2.1, hbL1.1]
  have hbMz : uM 0 - uM 1 / lamL = 0 := by nlinarith [hsc.1, hsc.2, hbJ2.1, hbL1.1]
  have huM0 : uM 0 = 0 := by linarith
  have hbJz : uJ2 0 - uJ2 1 / lamR = 0 := by nlinarith [hsc.1, hsc.2, hbJ2.1, hbL1.1]
  have haLz : uLM 0 + uLM 1 / lamL = 0 := by nlinarith [hsc.1, hsc.2, hbJ2.1, hbL1.1]
  have hj0 : junctionSolveSW lamL lamR 0 0 = 0 := by
    ext k; fin_cases k <;> simp [junctionSolveSW_zero, junctionSolveSW_one]
  exact ⟨huM0, by rw [recon_eq_zero_of_zero huM0 hrJ1,
    reconstructed_right_eq_zero_of_char_zero hlamR hR₁.2.2 hrJ2 hbJz, hj0,
    fin2_eq_zero huM0 (hM.2.1 huM0),
    reconstructed_left_eq_zero_of_char_zero hlamL hLM₀.2.2 hrLM haLz,
    recon_eq_zero_of_zero huM0 hrLP]; simp⟩
private lemma wb_junction_right_dry_zero {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {dt dx lamL lamR : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1)
    {uM uLₙ uRP₀ uRM uRP uJ1 uJ2 : Fin 2 → ℝ} (hM : IsVelState lamR uM)
    (hLₙ : IsVelState lamL uLₙ) (hRP₀ : IsVelState lamR uRP₀) (hzero : uM 0 - (dt / dx) *
      (laxFriedrichsFlux F lamR uRM uRP 0 -
        laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR uJ1 uJ2) uJ2 0) = 0)
    (hrRM : IsHydroSub uM uRM) (hrRP : IsHydroSub uRP₀ uRP) (hrJ1 : IsHydroSub uLₙ uJ1)
    (hrJ2 : IsHydroSub uM uJ2) : uM 0 = 0 ∧ (uM - (dt / dx) •
      (laxFriedrichsFlux F lamR uRM uRP -
        laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR uJ1 uJ2) uJ2)) 1 = 0 := by
  have h := wb_junction_left_dry_zero (flipF_zero hF) hdt hdx hlamR hlamL hcflR hcflL
    (isVelState_flipM hM) (isVelState_flipM hRP₀) (isVelState_flipM hLₙ)
    (by rw [junctionSolveSW_flipM, lf_flipM_zero, lf_flipM_zero]
        simp only [flipM, Matrix.cons_val_zero]; linarith)
    (isHydroSub_flipM hrRP) (isHydroSub_flipM hrRM) (isHydroSub_flipM hrJ2) (isHydroSub_flipM hrJ1)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [junctionSolveSW_flipM, lf_flipM_one, lf_flipM_one] at h
  simp only [flipM, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact ⟨h.1, by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
private lemma wb_step_dry_invariant_aux {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hrec : ReconOK recon)
    (src : ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ) (hsrc_mass : ∀ a b c h, src a b c h 0 = 0)
    (hsrc_zero : ∀ a b c, src a b c 0 = 0) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (hUL : ∀ i ∈ Finset.Icc 1 NL, IsVelState lamL (UL i))
    (hUR : ∀ j ∈ Finset.Icc 1 NR, IsVelState lamR (UR j)) :
    let zExtL := extTopoLeft NL zL zR; let zExtR := extTopoRight NL NR zL zR
    let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, (conservativeUpdate dt dx uL
      (genWBFluxL F recon NL lamL lamR zL zR UL UR) i +
      (dt / dx) • src (zExtL (i - 1)) (zExtL i) (zExtL (i + 1)) (uL i 0)) 0 = 0 →
      (conservativeUpdate dt dx uL (genWBFluxL F recon NL lamL lamR zL zR UL UR) i +
        (dt / dx) • src (zExtL (i - 1)) (zExtL i) (zExtL (i + 1)) (uL i 0)) 1 = 0) ∧
    (∀ j ∈ Finset.Icc 1 NR, (conservativeUpdate dt dx uR
      (genWBFluxR F recon NL NR lamL lamR zL zR UL UR) j +
      (dt / dx) • src (zExtR (j - 1)) (zExtR j) (zExtR (j + 1)) (uR j 0)) 0 = 0 →
      (conservativeUpdate dt dx uR (genWBFluxR F recon NL NR lamL lamR zL zR UL UR) j +
        (dt / dx) • src (zExtR (j - 1)) (zExtR j) (zExtR (j + 1)) (uR j 0)) 1 = 0) := by
  intro zExtL zExtR uL uR
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp only [uL, uR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_div, zero_mul, add_zero,
      conservativeUpdate_zero_dt]
    exact ⟨fun i hi h0 ↦ by rw [extLeft_of_mem_Icc _ _ _ _ (Finset.mem_Icc.mp hi).1
        (Finset.mem_Icc.mp hi).2] at h0 ⊢; exact (hUL i hi).2.1 h0,
      fun j hj h0 ↦ by rw [extRight_of_mem_Icc _ _ _ _ _ (Finset.mem_Icc.mp hj).1
        (Finset.mem_Icc.mp hj).2] at h0 ⊢; exact (hUR j hj).2.1 h0⟩
  · have rL {a b l u1 u2} (h : IsVelState l u1) := (hrec a b u1 u2).1 h.1 h.2.1
    have rR {a b l u1 u2} (h : IsVelState l u2) := (hrec a b u1 u2).2 h.1 h.2.1
    have uOk k (h1 : 1 ≤ k) (h2 : k ≤ NL) := hUL k (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have vOk k (h1 : 1 ≤ k) (h2 : k ≤ NR) := hUR k (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    refine ⟨fun i hi hzero ↦ ?_, fun j hj hzero ↦ ?_⟩
    · rw [Finset.mem_Icc] at hi
      have hLM : IsVelState lamL (extLeft NL lamL lamR UL UR (i - 1)) := by
        by_cases hk : i - 1 ≤ 0
        · rw [extLeft_of_le_zero NL lamL lamR UL UR hk]; exact isVelState_refl (uOk 1 le_rfl hNL)
        · simpa [show 1 ≤ i - 1 by omega, show i - 1 ≤ NL by omega] using
            uOk (i - 1) (by omega) (by omega)
      simp only [uL, zExtL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsrc_mass, mul_zero,
        add_zero, conservativeUpdate_def, Pi.sub_apply, genWBFluxL_ne (by omega : i - 1 ≠ NL),
        show (i - 1) + 1 = i by omega,
        extLeft_of_mem_Icc lamL lamR UL UR hi.1 hi.2] at hzero ⊢
      rcases hi.2.eq_or_lt with hi_eq | hilt
      · rw [hi_eq] at hLM hzero ⊢; rw [genWBFluxL_at] at hzero ⊢
        obtain ⟨h0, hupd⟩ := wb_junction_left_dry_zero hF hdt_pos hdx hlamL hlamR hcflL hcflR
          (uOk NL hNL le_rfl) hLM (vOk 1 le_rfl hNR) hzero (rL hLM) (rR (uOk _ hNL le_rfl))
          (rL (uOk _ hNL le_rfl)) (rR (vOk _ le_rfl hNR)); simpa [h0, hsrc_zero] using hupd
      · rw [genWBFluxL_ne hilt.ne, extLeft_of_mem_Icc lamL lamR UL UR hi.1 hi.2,
          extLeft_of_mem_Icc lamL lamR UL UR (i := i + 1) (by omega) (by omega)] at hzero ⊢
        obtain ⟨h0, hupd⟩ := wb_interior_dry_zero hF hdt_pos hdx hlamL hcflL (uOk i hi.1 hi.2) hLM
          (uOk (i + 1) (by omega) (by omega)) hzero (rL hLM) (rR (uOk i hi.1 hi.2))
          (rL (uOk i hi.1 hi.2)) (rR (uOk (i + 1) (by omega) (by omega)))
        simpa [h0, hsrc_zero] using hupd
    · rw [Finset.mem_Icc] at hj
      have hRP : IsVelState lamR (extRight NL NR lamL lamR UL UR (j + 1)) := by
        by_cases hk : j + 1 ≤ NR
        · simpa [show 1 ≤ j + 1 by omega, hk] using vOk (j + 1) (by omega) hk
        · rw [extRight_of_gt NL lamL lamR UL UR (by omega) (by omega)]
          exact isVelState_refl (vOk NR hNR le_rfl)
      simp only [uR, zExtR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsrc_mass, mul_zero,
        add_zero, conservativeUpdate_def, Pi.sub_apply, genWBFluxR_ne (by omega : j ≠ 0),
        extRight_of_mem_Icc NL lamL lamR UL UR hj.1 hj.2] at hzero ⊢
      rcases hj.1.eq_or_lt with hj_eq | hgt
      · rw [← hj_eq] at hRP hzero ⊢; rw [show (1 - 1 : ℤ) = 0 from rfl, genWBFluxR_at] at hzero ⊢
        obtain ⟨h0, hupd⟩ := wb_junction_right_dry_zero hF hdt_pos hdx hlamL hlamR hcflL hcflR
          (vOk 1 le_rfl hNR) (uOk NL hNL le_rfl) hRP hzero (rL (vOk _ le_rfl hNR)) (rR hRP)
          (rL (uOk _ hNL le_rfl)) (rR (vOk _ le_rfl hNR)); simpa [h0, hsrc_zero] using hupd
      · rw [genWBFluxR_ne (by omega : j - 1 ≠ 0), show (j - 1) + 1 = j from by omega,
          extRight_of_mem_Icc NL (NR := NR) lamL lamR UL UR (i := j - 1) (by omega) (by omega),
          extRight_of_mem_Icc NL lamL lamR UL UR hj.1 hj.2] at hzero ⊢
        obtain ⟨h0, hupd⟩ := wb_interior_dry_zero hF hdt_pos hdx hlamR hcflR (vOk j hj.1 hj.2)
          (vOk (j - 1) (by omega) (by omega)) hRP hzero (rL (vOk (j - 1) (by omega) (by omega)))
          (rR (vOk j hj.1 hj.2)) (rL (vOk j hj.1 hj.2)) (rR hRP); simpa [h0, hsrc_zero] using hupd

/-- Single-step dry-cell zero-discharge invariance for the homogeneous 2-canal relaxation scheme
under strict subcharacteristic velocities and strict CFL `< 1`. -/
theorem twoCanalStep_dry_invariant {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1)
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧ (0 < UL i 0 → |swVel (UL i)| < lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧ (0 < UR j 0 → |swVel (UR j)| < lamR)) :
    let step := twoCanalStep F NL NR dt dx lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, step.1 i 0 = 0 → step.1 i 1 = 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, step.2 j 0 = 0 → step.2 j 1 = 0) := by
  simpa only [twoCanalStep_fst_apply, twoCanalStep_snd_apply, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, mul_zero, add_zero,
    ← genWBFluxL_idRecon F hNL lamL lamR (fun _ ↦ 0) (fun _ ↦ 0) UL UR,
    ← genWBFluxR_idRecon F NL hNR lamL lamR (fun _ ↦ 0) (fun _ ↦ 0) UL UR] using
    wb_step_dry_invariant_aux hF idRecon idRecon_ok (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) hNL hNR hdt hdx hlamL hlamR hcflL hcflR (fun _ ↦ 0) (fun _ ↦ 0) UL UR
      hUL hUR
private lemma twoCanalIter_nonneg_aux {NL NR : ℤ}
    (step : ℝ → ℝ → ℝ → (ℤ → Fin 2 → ℝ) → (ℤ → Fin 2 → ℝ) → (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ))
    (dt lamL lamR : ℕ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (iter : ℕ → (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) (h0 : iter 0 = (UL₀, UR₀))
    (hsucc : ∀ k, iter (k + 1) = step (dt k) (lamL k) (lamR k) (iter k).1 (iter k).2)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0))
    (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0))
    (hnn : ∀ k UL UR, (∀ i ∈ Finset.Icc 1 NL, IsSubState (lamL k) (UL i)) →
      (∀ j ∈ Finset.Icc 1 NR, IsSubState (lamR k) (UR j)) →
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ (step (dt k) (lamL k) (lamR k) UL UR).1 i 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ (step (dt k) (lamL k) (lamR k) UL UR).2 j 0))
    (hdry : ∀ k UL UR, (∀ i ∈ Finset.Icc 1 NL, IsVelState (lamL k) (UL i)) →
      (∀ j ∈ Finset.Icc 1 NR, IsVelState (lamR k) (UR j)) →
      (∀ i ∈ Finset.Icc 1 NL, (step (dt k) (lamL k) (lamR k) UL UR).1 i 0 = 0 →
        (step (dt k) (lamL k) (lamR k) UL UR).1 i 1 = 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, (step (dt k) (lamL k) (lamR k) UL UR).2 j 0 = 0 →
        (step (dt k) (lamL k) (lamR k) UL UR).2 j 1 = 0))
    (hvel : ∀ k, (∀ i ∈ Finset.Icc 1 NL, 0 < (iter k).1 i 0 → |swVel ((iter k).1 i)| < lamL k) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 < (iter k).2 j 0 → |swVel ((iter k).2 j)| < lamR k)) :
    ∀ n, (∀ i ∈ Finset.Icc 1 NL, 0 ≤ (iter n).1 i 0 ∧ ((iter n).1 i 0 = 0 → (iter n).1 i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ (iter n).2 j 0 ∧ ((iter n).2 j 0 = 0 → (iter n).2 j 1 = 0)) := by
  intro n; induction n with
  | zero => rw [h0]; exact ⟨hUL₀, hUR₀⟩
  | succ k ih =>
    rw [hsucc k]
    have hU : ∀ i ∈ Finset.Icc 1 NL, IsVelState (lamL k) ((iter k).1 i) :=
      fun i hi ↦ ⟨(ih.1 i hi).1, (ih.1 i hi).2, (hvel k).1 i hi⟩
    have hV : ∀ j ∈ Finset.Icc 1 NR, IsVelState (lamR k) ((iter k).2 j) :=
      fun j hj ↦ ⟨(ih.2 j hj).1, (ih.2 j hj).2, (hvel k).2 j hj⟩
    have h1 := hnn k _ _ (fun i hi ↦ ⟨(hU i hi).1, abs_le_of_vel_lt (hU i hi).1 (hU i hi).2.1
      (hU i hi).2.2⟩) (fun j hj ↦ ⟨(hV j hj).1, abs_le_of_vel_lt (hV j hj).1 (hV j hj).2.1
      (hV j hj).2.2⟩)
    have h2 := hdry k _ _ hU hV
    exact ⟨fun i hi ↦ ⟨h1.1 i hi, h2.1 i hi⟩, fun j hj ↦ ⟨h1.2 j hj, h2.2 j hj⟩⟩

/-- Single-step nonnegativity of height/area on the homogeneous 2-canal relaxation scheme
under subcharacteristic wave speeds and CFL `≤ 1`. -/
theorem twoCanalStep_nonneg {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ |UL i 1| ≤ lamL * UL i 0)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ |UR j 1| ≤ lamR * UR j 0) :
    let step := twoCanalStep F NL NR dt dx lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 ≤ step.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 ≤ step.2 j 0) := by
  simpa only [twoCanalStep_fst_apply, twoCanalStep_snd_apply, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, mul_zero, add_zero,
    ← genWBFluxL_idRecon F hNL lamL lamR (fun _ ↦ 0) (fun _ ↦ 0) UL UR,
    ← genWBFluxR_idRecon F NL hNR lamL lamR (fun _ ↦ 0) (fun _ ↦ 0) UL UR] using
    wb_step_nonneg_aux hF idRecon idRecon_ok (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ rfl)
      hNL hNR hdt hdx hlamL hlamR hcflL hcflR (fun _ ↦ 0) (fun _ ↦ 0) UL UR hUL hUR
private lemma extRight_char_pos (NL : ℤ) {NR : ℤ} (hNR : 1 ≤ NR) (lamL : ℝ) {lamR : ℝ}
    (hlamR : 0 < lamR) (UL : ℤ → Fin 2 → ℝ) {UR : ℤ → Fin 2 → ℝ}
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 < UR j 0 ∧ |swVel (UR j)| < lamR) (k : ℤ) (hk : 1 ≤ k) :
    0 < extRight NL NR lamL lamR UL UR k 0 - extRight NL NR lamL lamR UL UR k 1 / lamR := by
  by_cases hkN : k ≤ NR
  · have h1 := hUR k (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
    simpa [hk, hkN] using (subchar_of_abs_lt hlamR (abs_lt_of_vel_lt h1.1 h1.2)).2
  · have hN := hUR NR (Finset.mem_Icc.mpr ⟨hNR, le_rfl⟩)
    rw [extRight_of_gt NL lamL lamR UL UR (by omega) (by omega)]
    simpa [reflectiveGhost_zero, reflectiveGhost_one, sub_eq_add_neg, neg_div] using
      (subchar_of_abs_lt hlamR (abs_lt_of_vel_lt hN.1 hN.2)).1

/-- Single-step strict positivity of height/area on the homogeneous 2-canal relaxation scheme
under strict subcharacteristic wave speeds and CFL `≤ 1`. -/
theorem twoCanalStep_pos {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 < UL i 0 ∧ |swVel (UL i)| < lamL)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 < UR j 0 ∧ |swVel (UR j)| < lamR) :
    let step := twoCanalStep F NL NR dt dx lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 < step.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 < step.2 j 0) := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · exact ⟨fun i hi ↦ by simp [conservativeUpdate_zero_dt, (Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2, (hUL i hi).1],
      fun j hj ↦ by simp [conservativeUpdate_zero_dt, (Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2, (hUR j hj).1]⟩
  · have scL k (h1 : 1 ≤ k) (h2 : k ≤ NL) :=
      let h := hUL k (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      subchar_of_abs_lt hlamL (abs_lt_of_vel_lt h.1 h.2)
    have scR k (h1 : 1 ≤ k) (h2 : k ≤ NR) :=
      let h := hUR k (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      subchar_of_abs_lt hlamR (abs_lt_of_vel_lt h.1 h.2)
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Finset.mem_Icc] at hi; simp only [twoCanalStep_fst_apply, conservativeUpdate_def,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show (i - 1) + 1 = i by omega,
        extLeft_of_mem_Icc lamL lamR UL UR hi.1 hi.2]
      have haLM : 0 < extLeft NL lamL lamR UL UR (i - 1) 0 +
          extLeft NL lamL lamR UL UR (i - 1) 1 / lamL := by
        by_cases hk0 : i - 1 ≤ 0
        · rw [extLeft_of_le_zero _ _ _ _ _ hk0]
          simpa [sub_eq_add_neg, neg_div] using (scL 1 le_rfl hNL).2
        · rw [extLeft_of_mem_Icc _ _ _ _ (by omega) (by omega)]
          exact (scL (i - 1) (by omega) (by omega)).1
      rcases hi.2.eq_or_lt with hi_eq | hilt
      · rw [hi_eq] at haLM ⊢; rw [extLeft_of_gt lamL lamR UL UR (by omega) (by omega)]
        exact junction_pos_of_lb hdt_pos hdx hlamL hlamR hcflL hcflR (scL _ hNL le_rfl).1.le
          (scL _ hNL le_rfl).2.le (scR 1 le_rfl hNR).2 haLM.le
          (cell_wb_junction_left_lower_bound hF hdt_pos.le hdx hlamL hlamR (uM := UL NL)
            (uLM := extLeft NL lamL lamR UL UR (NL - 1)) (uLP := UL NL) (uRM := UL NL)
            (uRP := UR 1) le_rfl le_rfl)
      · rw [extLeft_of_mem_Icc lamL lamR UL UR (i := i + 1) (by omega) (by omega)]
        exact interior_pos_of_lb hdt_pos hdx hlamL hcflL (hUL i (Finset.mem_Icc.mpr hi)).1.le
          haLM (scL (i + 1) (by omega) (by omega)).2.le (cell_wb_interior_lower_bound hF
            hdt_pos.le hdx hlamL (uM := UL i) (uLM := extLeft NL lamL lamR UL UR (i - 1))
            (uLP := UL i) (uRM := UL i) (uRP := UL (i + 1)) le_rfl le_rfl)
    · rw [Finset.mem_Icc] at hj; simp only [twoCanalStep_snd_apply, conservativeUpdate_def,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show (j - 1) + 1 = j by omega,
        extRight_of_mem_Icc NL lamL lamR UL UR hj.1 hj.2]
      rcases hj.1.eq_or_lt with hj_eq | hgt
      · rw [← hj_eq, extRight_of_le_zero NL NR lamL lamR UL UR (show (1 - 1 : ℤ) ≤ 0 by omega)]
        exact junction_pos_of_lb hdt_pos hdx hlamR hlamL hcflR hcflL (scR 1 le_rfl hNR).2.le
          (scR 1 le_rfl hNR).1.le (scL NL hNL le_rfl).1
          (extRight_char_pos NL hNR lamL hlamR UL hUR (1 + 1) (by omega)).le (by
            have h := cell_wb_junction_left_lower_bound (flipF_zero hF) hdt_pos.le hdx hlamR hlamL
              (uM := flipM (UR 1)) (uLM := flipM (extRight NL NR lamL lamR UL UR (1 + 1)))
              (uLP := flipM (UR 1)) (uRM := flipM (UR 1)) (uRP := flipM (UL NL)) le_rfl le_rfl
            dsimp only at h; rw [junctionSolveSW_flipM, lf_flipM_zero, lf_flipM_zero] at h
            simp only [flipM, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div] at h; linarith)
      · rw [extRight_of_mem_Icc NL lamL lamR UL UR (i := j - 1) (by omega) (by omega)]
        exact interior_pos_of_lb hdt_pos hdx hlamR hcflR (hUR j (Finset.mem_Icc.mpr hj)).1.le
          (scR (j - 1) (by omega) (by omega)).1
          (extRight_char_pos NL hNR lamL hlamR UL hUR (j + 1) (by omega)).le
          (cell_wb_interior_lower_bound hF hdt_pos.le hdx hlamR (uM := UR j) (uLM := UR (j - 1))
            (uLP := UR j) (uRM := UR j) (uRP := extRight NL NR lamL lamR UL UR (j + 1))
            le_rfl le_rfl)

/-- Single-step strict positivity for the homogeneous shallow water 2-canal scheme under
Proposition 1 wave-speed condition `|v| + √(g h) ≤ λ` (`g > 0`) and CFL `≤ 1`. -/
theorem twoCanalStep_sw_pos {g : ℝ} (hg : 0 < g) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 < UL i 0 ∧ |swVel (UL i)| + Real.sqrt (g * UL i 0) ≤ lamL)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 < UR j 0 ∧ |swVel (UR j)| + Real.sqrt (g * UR j 0) ≤ lamR) :
    let step := twoCanalStep (swFlux g) NL NR dt dx lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 < step.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 < step.2 j 0) :=
  twoCanalStep_pos (swFlux_zero g) hNL hNR hdt hdx hlamL hlamR hcflL hcflR
    (fun i hi ↦ ⟨(hUL i hi).1, sw_vel_lt_of_speed hg (hUL i hi).1 (hUL i hi).2⟩)
    (fun j hj ↦ ⟨(hUR j hj).1, sw_vel_lt_of_speed hg (hUR j hj).1 (hUR j hj).2⟩)

/-- Single-step nonnegativity of vessel cross-sectional area for the homogeneous arterial blood
flow 2-canal scheme under `|v| ≤ λ` (on positive states), dry zero-discharge, and CFL `≤ 1`. -/
theorem twoCanalStep_bf_nonneg (α β ρ a₀ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧ (0 < UL i 0 → |swVel (UL i)| ≤ lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧ (0 < UR j 0 → |swVel (UR j)| ≤ lamR)) :
    let step := twoCanalStep (bfFlux α β ρ a₀) NL NR dt dx lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 ≤ step.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 ≤ step.2 j 0) :=
  twoCanalStep_nonneg (bfFlux_zero α β ρ a₀) hNL hNR hdt hdx hlamL hlamR hcflL hcflR
    (fun i hi ↦ ⟨(hUL i hi).1, abs_le_of_vel_le (hUL i hi).1 (hUL i hi).2.1 (hUL i hi).2.2⟩)
    (fun j hj ↦ ⟨(hUR j hj).1, abs_le_of_vel_le (hUR j hj).1 (hUR j hj).2.1 (hUR j hj).2.2⟩)

/-- Single-step dry-cell zero-discharge invariance for the homogeneous arterial blood flow
2-canal relaxation scheme under strict subcharacteristic velocities and strict CFL `< 1`. -/
theorem twoCanalStep_bf_dry_invariant (α β ρ a₀ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1)
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧ (0 < UL i 0 → |swVel (UL i)| < lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧ (0 < UR j 0 → |swVel (UR j)| < lamR)) :
    let step := twoCanalStep (bfFlux α β ρ a₀) NL NR dt dx lamL lamR UL UR
    (∀ i ∈ Finset.Icc 1 NL, step.1 i 0 = 0 → step.1 i 1 = 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, step.2 j 0 = 0 → step.2 j 1 = 0) :=
  twoCanalStep_dry_invariant (bfFlux_zero α β ρ a₀) hNL hNR hdt hdx hlamL hlamR hcflL hcflR hUL hUR

/-- Multi-step nonnegativity and dry-cell zero-discharge invariance (Proposition 1) for the
homogeneous arterial blood flow 2-canal relaxation scheme under strict CFL `< 1`. -/
theorem twoCanalIter_bf_nonneg_of_waveSpeed {α β ρ a₀ : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dx : ℝ} (hdx : 0 < dx)
    (dt lamL lamR : ℕ → ℝ) (hdt : ∀ n, 0 ≤ dt n) (hlamL : ∀ n, 0 < lamL n)
    (hlamR : ∀ n, 0 < lamR n) (hcflL : ∀ n, (dt n / dx) * lamL n < 1)
    (hcflR : ∀ n, (dt n / dx) * lamR n < 1) (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0))
    (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0))
    (hspeed : ∀ n,
      let p := twoCanalIter (bfFlux α β ρ a₀) NL NR dx dt lamL lamR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 < p.1 i 0 → |swVel (p.1 i)| + Real.sqrt
        (α * (α - 1) * swVel (p.1 i) ^ 2 +
          (1 / ρ) * bfIntegratedPressureDeriv β a₀ (p.1 i 0)) ≤ lamL n) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 < p.2 j 0 → |swVel (p.2 j)| + Real.sqrt
        (α * (α - 1) * swVel (p.2 j) ^ 2 +
          (1 / ρ) * bfIntegratedPressureDeriv β a₀ (p.2 j 0)) ≤ lamR n)) :
    ∀ n,
      let p := twoCanalIter (bfFlux α β ρ a₀) NL NR dx dt lamL lamR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ p.1 i 0 ∧ (p.1 i 0 = 0 → p.1 i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ p.2 j 0 ∧ (p.2 j 0 = 0 → p.2 j 1 = 0)) :=
  twoCanalIter_nonneg_aux (fun dt' lL lR ↦ twoCanalStep (bfFlux α β ρ a₀) NL NR dt' dx lL lR)
    dt lamL lamR UL₀ UR₀ _ (twoCanalIter_zero _ _ _ _ _ _ _ _ _)
    (fun _ ↦ twoCanalIter_succ _ _ _ _ _ _ _ _ _ _) hUL₀ hUR₀
    (fun k _ _ hU hV ↦ twoCanalStep_bf_nonneg α β ρ a₀ hNL hNR (hdt k) hdx (hlamL k) (hlamR k)
      (hcflL k).le (hcflR k).le
      (fun i hi ↦ ⟨(hU i hi).1, fun h0 ↦ abs_nonpos_iff.mp (by simpa [h0] using (hU i hi).2),
        fun hp ↦ by rw [swVel_def, abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact (hU i hi).2⟩)
      (fun j hj ↦ ⟨(hV j hj).1, fun h0 ↦ abs_nonpos_iff.mp (by simpa [h0] using (hV j hj).2),
        fun hp ↦ by rw [swVel_def, abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact (hV j hj).2⟩))
    (fun k _ _ hU hV ↦ twoCanalStep_bf_dry_invariant α β ρ a₀ hNL hNR (hdt k) hdx (hlamL k)
      (hlamR k) (hcflL k) (hcflR k) hU hV)
    (fun k ↦ ⟨fun i hi hp ↦ bf_vel_lt_of_waveSpeed hα hβ hρ ha₀ hp ((hspeed k).1 i hi hp),
      fun j hj hp ↦ bf_vel_lt_of_waveSpeed hα hβ hρ ha₀ hp ((hspeed k).2 j hj hp)⟩)

/-- Multi-step strict positivity (Proposition 1) for the homogeneous shallow water 2-canal
relaxation scheme from strictly positive initial heights under CFL `≤ 1`. -/
theorem twoCanalIter_sw_pos {g : ℝ} (hg : 0 < g) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dx : ℝ} (hdx : 0 < dx) (dt lamL lamR : ℕ → ℝ)
    (hdt : ∀ n, 0 ≤ dt n) (hlamL : ∀ n, 0 < lamL n) (hlamR : ∀ n, 0 < lamR n)
    (hcflL : ∀ n, (dt n / dx) * lamL n ≤ 1) (hcflR : ∀ n, (dt n / dx) * lamR n ≤ 1)
    (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 < UL₀ i 0) (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 < UR₀ j 0)
    (hspeed : ∀ n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, |swVel (p.1 i)| + Real.sqrt (g * p.1 i 0) ≤ lamL n) ∧
      (∀ j ∈ Finset.Icc 1 NR, |swVel (p.2 j)| + Real.sqrt (g * p.2 j 0) ≤ lamR n)) :
    ∀ n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 < p.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 < p.2 j 0) := by
  intro n; induction n with
  | zero => rw [twoCanalIter_zero]; exact ⟨hUL₀, hUR₀⟩
  | succ k ih =>
    rw [twoCanalIter_succ]
    exact twoCanalStep_sw_pos hg hNL hNR (hdt k) hdx (hlamL k) (hlamR k) (hcflL k) (hcflR k)
      (fun i hi ↦ ⟨ih.1 i hi, (hspeed k).1 i hi⟩) (fun j hj ↦ ⟨ih.2 j hj, (hspeed k).2 j hj⟩)

/-- Multi-step nonnegativity and dry-cell zero-discharge invariance (Proposition 1) for the
homogeneous shallow water 2-canal relaxation scheme under strict CFL `< 1`. -/
theorem twoCanalIter_sw_nonneg {g : ℝ} (hg : 0 < g) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dx : ℝ} (hdx : 0 < dx) (dt lamL lamR : ℕ → ℝ)
    (hdt : ∀ n, 0 ≤ dt n) (hlamL : ∀ n, 0 < lamL n) (hlamR : ∀ n, 0 < lamR n)
    (hcflL : ∀ n, (dt n / dx) * lamL n < 1) (hcflR : ∀ n, (dt n / dx) * lamR n < 1)
    (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0))
    (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0))
    (hspeed : ∀ n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL,
        0 < p.1 i 0 → |swVel (p.1 i)| + Real.sqrt (g * p.1 i 0) ≤ lamL n) ∧
      (∀ j ∈ Finset.Icc 1 NR,
        0 < p.2 j 0 → |swVel (p.2 j)| + Real.sqrt (g * p.2 j 0) ≤ lamR n)) :
    ∀ n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ p.1 i 0 ∧ (p.1 i 0 = 0 → p.1 i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ p.2 j 0 ∧ (p.2 j 0 = 0 → p.2 j 1 = 0)) :=
  twoCanalIter_nonneg_aux (fun dt' lL lR ↦ twoCanalStep (swFlux g) NL NR dt' dx lL lR)
    dt lamL lamR UL₀ UR₀ _ (twoCanalIter_zero _ _ _ _ _ _ _ _ _)
    (fun _ ↦ twoCanalIter_succ _ _ _ _ _ _ _ _ _ _) hUL₀ hUR₀
    (fun k _ _ hU hV ↦ twoCanalStep_nonneg (swFlux_zero g) hNL hNR (hdt k) hdx (hlamL k) (hlamR k)
      (hcflL k).le (hcflR k).le hU hV)
    (fun k _ _ hU hV ↦ twoCanalStep_dry_invariant (swFlux_zero g) hNL hNR (hdt k) hdx (hlamL k)
      (hlamR k) (hcflL k) (hcflR k) hU hV)
    (fun k ↦ ⟨fun i hi hp ↦ sw_vel_lt_of_speed hg hp ((hspeed k).1 i hi hp),
      fun j hj hp ↦ sw_vel_lt_of_speed hg hp ((hspeed k).2 j hj hp)⟩)

/-! ### 5. Well-Balanced 2-Canal Positivity Theorems -/

private lemma swWellBalancedSource_h_zero (g a b c : ℝ) : swWellBalancedSource g a b c 0 = 0 := by
  have h1 := le_antisymm (hydrostaticDepthLeft_le le_rfl b c) (hydrostaticDepthLeft_nonneg b c 0)
  have h2 := le_antisymm (hydrostaticDepthRight_le le_rfl a b) (hydrostaticDepthRight_nonneg a b 0)
  ext k; fin_cases k <;> simp [swWellBalancedSource_zero, swWellBalancedSource_one,
    hydrostaticCellSource_def, h1, h2]
private lemma bfWellBalancedSource_h_zero (β ρ a b c : ℝ) :
    bfWellBalancedSource β ρ a b c 0 = 0 := by
  have h1 : bfHydrostaticRadiusLeft 0 b c = 0 := by
    rw [bfHydrostaticRadiusLeft_def, Real.sqrt_zero, zero_add, max_eq_right (min_le_right _ 0)]
  have h2 : bfHydrostaticRadiusRight 0 a b = 0 := by
    rw [bfHydrostaticRadiusRight_def, Real.sqrt_zero, zero_sub,
      max_eq_right (neg_nonpos.mpr (le_max_right _ 0))]
  ext k; fin_cases k <;> simp [bfWellBalancedSource_zero, bfWellBalancedSource_one, h1, h2]
private lemma swWBFluxLeft_eq_gen (g : ℝ) (NL : ℤ) (lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : swWBFluxLeft g NL lamL lamR zL zR UL UR =
      genWBFluxL (swFlux g) reconstructSWStates NL lamL lamR zL zR UL UR := by
  funext k; rw [swWBFluxLeft_def]; rfl
private lemma swWBFluxRight_eq_gen (g : ℝ) (NL NR : ℤ) (lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : swWBFluxRight g NL NR lamL lamR zL zR UL UR =
      genWBFluxR (swFlux g) reconstructSWStates NL NR lamL lamR zL zR UL UR := by
  funext k; rw [swWBFluxRight_def]; rfl
private lemma bfWBFluxLeft_eq_gen (α β ρ : ℝ) (NL : ℤ) (lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : bfWBFluxLeft α β ρ NL lamL lamR a0L a0R UL UR =
      genWBFluxL (bfDelestreFlux α β ρ) reconstructBFStates NL lamL lamR a0L a0R UL UR := by
  funext k; rw [bfWBFluxLeft_def]; rfl
private lemma bfWBFluxRight_eq_gen (α β ρ : ℝ) (NL NR : ℤ) (lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : bfWBFluxRight α β ρ NL NR lamL lamR a0L a0R UL UR =
      genWBFluxR (bfDelestreFlux α β ρ) reconstructBFStates NL NR lamL lamR a0L a0R UL UR := by
  funext k; rw [bfWBFluxRight_def]; rfl

/-- Single-step nonnegativity of water height for the Audusse–Perthame well-balanced shallow
water 2-canal relaxation scheme under subcharacteristic wave speeds and CFL `≤ 1`. -/
theorem twoCanalStepSWWB_nonneg (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1) (zL zR : ℤ → ℝ)
    {UL UR : ℤ → Fin 2 → ℝ} (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ |UL i 1| ≤ lamL * UL i 0)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ |UR j 1| ≤ lamR * UR j 0) :
    let step := twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 ≤ step.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 ≤ step.2 j 0) := by
  simp only [twoCanalStepSWWB_fst_apply, twoCanalStepSWWB_snd_apply, swWBFluxLeft_eq_gen,
    swWBFluxRight_eq_gen]
  exact wb_step_nonneg_aux (swFlux_zero g) reconstructSWStates swRecon_ok (swWellBalancedSource g)
    (fun _ _ _ _ ↦ swWellBalancedSource_zero _ _ _ _ _) hNL hNR hdt hdx hlamL hlamR hcflL hcflR
    zL zR UL UR hUL hUR

/-- Single-step dry-cell zero-discharge invariance for the well-balanced shallow water 2-canal
scheme under strict subcharacteristic velocities and strict CFL `< 1`. -/
theorem twoCanalStepSWWB_dry_invariant (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1) (zL zR : ℤ → ℝ)
    {UL UR : ℤ → Fin 2 → ℝ} (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧ (0 < UL i 0 → |swVel (UL i)| < lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧ (0 < UR j 0 → |swVel (UR j)| < lamR)) :
    let step := twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR
    (∀ i ∈ Finset.Icc 1 NL, step.1 i 0 = 0 → step.1 i 1 = 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, step.2 j 0 = 0 → step.2 j 1 = 0) := by
  simp only [twoCanalStepSWWB_fst_apply, twoCanalStepSWWB_snd_apply, swWBFluxLeft_eq_gen,
    swWBFluxRight_eq_gen]
  exact wb_step_dry_invariant_aux (swFlux_zero g) reconstructSWStates swRecon_ok
    (swWellBalancedSource g) (fun _ _ _ _ ↦ swWellBalancedSource_zero _ _ _ _ _)
    (swWellBalancedSource_h_zero g) hNL hNR hdt hdx hlamL hlamR hcflL hcflR zL zR UL UR hUL hUR

/-- Multi-step nonnegativity and dry-cell zero-discharge invariance (Proposition 1) for the
well-balanced shallow water 2-canal relaxation scheme under strict CFL `< 1`. -/
theorem twoCanalIterSWWB_nonneg {g : ℝ} (hg : 0 < g) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dx : ℝ} (hdx : 0 < dx) (dt lamL lamR : ℕ → ℝ) (hdt : ∀ n, 0 ≤ dt n)
    (hlamL : ∀ n, 0 < lamL n) (hlamR : ∀ n, 0 < lamR n) (hcflL : ∀ n, (dt n / dx) * lamL n < 1)
    (hcflR : ∀ n, (dt n / dx) * lamR n < 1) (zL zR : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0))
    (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0))
    (hspeed : ∀ n, let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 < p.1 i 0 →
        (|swVel (p.1 i)| + Real.sqrt (g * p.1 i 0) ≤ lamL n)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 < p.2 j 0 →
        (|swVel (p.2 j)| + Real.sqrt (g * p.2 j 0) ≤ lamR n))) :
    ∀ n, let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ p.1 i 0 ∧ (p.1 i 0 = 0 → p.1 i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ p.2 j 0 ∧ (p.2 j 0 = 0 → p.2 j 1 = 0)) :=
  twoCanalIter_nonneg_aux (fun dt' lL lR ↦ twoCanalStepSWWB g NL NR dt' dx lL lR zL zR)
    dt lamL lamR UL₀ UR₀ _ (by simp) (fun _ ↦ by simp) hUL₀ hUR₀
    (fun k _ _ hU hV ↦ twoCanalStepSWWB_nonneg g hNL hNR (hdt k) hdx (hlamL k) (hlamR k)
      (hcflL k).le (hcflR k).le zL zR hU hV)
    (fun k _ _ hU hV ↦ twoCanalStepSWWB_dry_invariant g hNL hNR (hdt k) hdx (hlamL k) (hlamR k)
      (hcflL k) (hcflR k) zL zR hU hV)
    (fun k ↦ ⟨fun i hi hp ↦ sw_vel_lt_of_speed hg hp ((hspeed k).1 i hi hp),
      fun j hj hp ↦ sw_vel_lt_of_speed hg hp ((hspeed k).2 j hj hp)⟩)

/-- Single-step nonnegativity of vessel cross-sectional area for the Delestre–Lagrée well-balanced
arterial blood flow 2-canal scheme under subcharacteristic wave speeds and CFL `≤ 1`. -/
theorem twoCanalStepBFWB_nonneg (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1) (a0L a0R : ℤ → ℝ)
    {UL UR : ℤ → Fin 2 → ℝ} (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ |UL i 1| ≤ lamL * UL i 0)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ |UR j 1| ≤ lamR * UR j 0) :
    let step := twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR
    (∀ i ∈ Finset.Icc 1 NL, 0 ≤ step.1 i 0) ∧ (∀ j ∈ Finset.Icc 1 NR, 0 ≤ step.2 j 0) := by
  simp only [twoCanalStepBFWB_fst_apply, twoCanalStepBFWB_snd_apply, bfWBFluxLeft_eq_gen,
    bfWBFluxRight_eq_gen]
  exact wb_step_nonneg_aux (bfDelestreFlux_zero α β ρ) reconstructBFStates bfRecon_ok
    (bfWellBalancedSource β ρ) (fun _ _ _ _ ↦ bfWellBalancedSource_zero _ _ _ _ _ _)
    hNL hNR hdt hdx hlamL hlamR hcflL hcflR a0L a0R UL UR hUL hUR

/-- Single-step dry-cell zero-discharge invariance for the well-balanced arterial blood flow
2-canal scheme under strict subcharacteristic velocities and strict CFL `< 1`. -/
theorem twoCanalStepBFWB_dry_invariant (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dt dx lamL lamR : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL < 1) (hcflR : (dt / dx) * lamR < 1) (a0L a0R : ℤ → ℝ)
    {UL UR : ℤ → Fin 2 → ℝ} (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧ (0 < UL i 0 → |swVel (UL i)| < lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧ (0 < UR j 0 → |swVel (UR j)| < lamR)) :
    let step := twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR
    (∀ i ∈ Finset.Icc 1 NL, step.1 i 0 = 0 → step.1 i 1 = 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, step.2 j 0 = 0 → step.2 j 1 = 0) := by
  simp only [twoCanalStepBFWB_fst_apply, twoCanalStepBFWB_snd_apply, bfWBFluxLeft_eq_gen,
    bfWBFluxRight_eq_gen]
  exact wb_step_dry_invariant_aux (bfDelestreFlux_zero α β ρ) reconstructBFStates bfRecon_ok
    (bfWellBalancedSource β ρ) (fun _ _ _ _ ↦ bfWellBalancedSource_zero _ _ _ _ _ _)
    (bfWellBalancedSource_h_zero β ρ) hNL hNR hdt hdx hlamL hlamR hcflL hcflR
    a0L a0R UL UR hUL hUR

/-- Multi-step nonnegativity and dry-cell zero-discharge invariance (Proposition 1) for the
well-balanced arterial blood flow 2-canal relaxation scheme under strict velocity bounds and
strict CFL `< 1`. -/
theorem twoCanalIterBFWB_nonneg (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {dx : ℝ} (hdx : 0 < dx) (dt lamL lamR : ℕ → ℝ) (hdt : ∀ n, 0 ≤ dt n)
    (hlamL : ∀ n, 0 < lamL n) (hlamR : ∀ n, 0 < lamR n) (hcflL : ∀ n, (dt n / dx) * lamL n < 1)
    (hcflR : ∀ n, (dt n / dx) * lamR n < 1) (a0L a0R : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0))
    (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0))
    (hvel : ∀ n, let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 < p.1 i 0 → |swVel (p.1 i)| < lamL n) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 < p.2 j 0 → |swVel (p.2 j)| < lamR n)) :
    ∀ n, let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ p.1 i 0 ∧ (p.1 i 0 = 0 → p.1 i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ p.2 j 0 ∧ (p.2 j 0 = 0 → p.2 j 1 = 0)) :=
  twoCanalIter_nonneg_aux (fun dt' lL lR ↦ twoCanalStepBFWB α β ρ NL NR dt' dx lL lR a0L a0R)
    dt lamL lamR UL₀ UR₀ _ (by simp) (fun _ ↦ by simp) hUL₀ hUR₀
    (fun k _ _ hU hV ↦ twoCanalStepBFWB_nonneg α β ρ hNL hNR (hdt k) hdx (hlamL k) (hlamR k)
      (hcflL k).le (hcflR k).le a0L a0R hU hV)
    (fun k _ _ hU hV ↦ twoCanalStepBFWB_dry_invariant α β ρ hNL hNR (hdt k) hdx
      (hlamL k) (hlamR k) (hcflL k) (hcflR k) a0L a0R hU hV) hvel

/-- Specialization of `twoCanalIterBFWB_nonneg` to the arterial Proposition 1 wave-speed bound
`|v| + √(α(α-1) v² + π'(a)/ρ) ≤ λ` with `α ≥ 1, β > 0, ρ > 0, a₀ > 0`. -/
theorem twoCanalIterBFWB_nonneg_of_waveSpeed {α β ρ : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) (hρ : 0 < ρ)
    {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dx : ℝ} (hdx : 0 < dx) (dt lamL lamR : ℕ → ℝ)
    (hdt : ∀ n, 0 ≤ dt n) (hlamL : ∀ n, 0 < lamL n) (hlamR : ∀ n, 0 < lamR n)
    (hcflL : ∀ n, (dt n / dx) * lamL n < 1) (hcflR : ∀ n, (dt n / dx) * lamR n < 1)
    (a0L a0R : ℤ → ℝ) (ha0L : ∀ i ∈ Finset.Icc 1 NL, 0 < a0L i)
    (ha0R : ∀ j ∈ Finset.Icc 1 NR, 0 < a0R j) (UL₀ UR₀ : ℤ → Fin 2 → ℝ)
    (hUL₀ : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0))
    (hUR₀ : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0))
    (hspeed : ∀ n, let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 < p.1 i 0 → |swVel (p.1 i)| + Real.sqrt
        (α * (α - 1) * swVel (p.1 i) ^ 2 +
          (1 / ρ) * bfIntegratedPressureDeriv β (a0L i) (p.1 i 0)) ≤ lamL n) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 < p.2 j 0 → |swVel (p.2 j)| + Real.sqrt
        (α * (α - 1) * swVel (p.2 j) ^ 2 +
          (1 / ρ) * bfIntegratedPressureDeriv β (a0R j) (p.2 j 0)) ≤ lamR n)) :
    ∀ n, let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ p.1 i 0 ∧ (p.1 i 0 = 0 → p.1 i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ p.2 j 0 ∧ (p.2 j 0 = 0 → p.2 j 1 = 0)) :=
  twoCanalIterBFWB_nonneg α β ρ hNL hNR hdx dt lamL lamR hdt hlamL hlamR hcflL hcflR
    a0L a0R UL₀ UR₀ hUL₀ hUR₀
    (fun k ↦ ⟨fun i hi hp ↦ bf_vel_lt_of_waveSpeed hα hβ hρ (ha0L i hi) hp ((hspeed k).1 i hi hp),
      fun j hj hp ↦ bf_vel_lt_of_waveSpeed hα hβ hρ (ha0R j hj) hp ((hspeed k).2 j hj hp)⟩)

/-! ### 6. Necessity of the CFL Conditions (Counterexamples) -/

/-- Counterexample showing that Proposition 1 positivity fails without the CFL restriction
`(Δt / Δx) λ ≤ 1`, even when initial heights are strictly positive and wave speeds satisfy
`|v| + √(g h) ≤ λ`. -/
theorem counterexample_positivity_without_cfl :
    let g := (1 : ℝ); let NL := (1 : ℤ); let NR := (1 : ℤ)
    let dx := (1 : ℝ); let dt := (2 : ℝ); let lamL := (4 : ℝ); let lamR := (4 : ℝ)
    let UL : ℤ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let UR : ℤ → Fin 2 → ℝ := fun _ ↦ ![4, 0]
    0 < g ∧ 0 < dt ∧ 0 < dx ∧ 0 < lamL ∧ 0 < lamR ∧
      0 < UL 1 0 ∧ 0 < UR 1 0 ∧
      (|swVel (UL 1)| + Real.sqrt (g * UL 1 0) ≤ lamL) ∧
      (|swVel (UR 1)| + Real.sqrt (g * UR 1 0) ≤ lamR) ∧ 1 < (dt / dx) * lamR ∧
      (twoCanalStep (swFlux g) NL NR dt dx lamL lamR UL UR).2 1 0 < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [swVel_def], by norm_num [swVel_def],
    by norm_num, ?_⟩
  rw [twoCanalStep_snd_apply, conservativeUpdate_def, sub_add_cancel (1 : ℤ) 1,
    extRight_of_le_zero _ _ _ _ _ _ (i := 1 - 1) (by omega),
    extRight_of_mem_Icc 1 (NR := 1) 4 4 _ _ (i := 1) le_rfl le_rfl,
    extRight_of_gt 1 (NR := 1) 4 4 _ _ (i := 1 + 1) (by omega) (by omega)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, laxFriedrichsFlux_def, Pi.add_apply,
    swFlux_zero, junctionSolveSW_zero, junctionSolveSW_one, reflectiveGhost_zero,
    reflectiveGhost_one]
  norm_num

/-- Counterexample showing that when dry states (`h = 0`) are permitted, unit CFL `(Δt/Δx) λ = 1`
fails to preserve nonnegativity on subsequent steps even when Proposition 1 wave-speed bounds hold
at every positive cell and every time step. -/
theorem counterexample_dry_unit_cfl_negativity :
    let g := (1 : ℝ); let NL := (2 : ℤ); let NR := (2 : ℤ); let dx := (1 : ℝ)
    let dt : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 / 3 else 0
    let lam : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 3 else 100
    let UL₀ : ℤ → Fin 2 → ℝ := fun i ↦ if i = 2 then ![1, 0] else ![0, 0]
    let UR₀ : ℤ → Fin 2 → ℝ := fun _ ↦ ![0, 0]
    0 < g ∧ 0 < dx ∧
      (∀ n, 0 ≤ dt n ∧ 0 < lam n ∧ (dt n / dx) * lam n ≤ 1) ∧
      (∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL₀ i 0 ∧ (UL₀ i 0 = 0 → UL₀ i 1 = 0)) ∧
      (∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR₀ j 0 ∧ (UR₀ j 0 = 0 → UR₀ j 1 = 0)) ∧
      (∀ n, let p := twoCanalIter (swFlux g) NL NR dx dt lam lam UL₀ UR₀ n
        (∀ i ∈ Finset.Icc 1 NL, 0 < p.1 i 0 →
          (|swVel (p.1 i)| + Real.sqrt (g * p.1 i 0) ≤ lam n)) ∧
        (∀ j ∈ Finset.Icc 1 NR, 0 < p.2 j 0 →
          (|swVel (p.2 j)| + Real.sqrt (g * p.2 j 0) ≤ lam n))) ∧
      (twoCanalIter (swFlux g) NL NR dx dt lam lam UL₀ UR₀ 2).2 1 0 < 0 := by
  intro g NL NR dx dt lam UL₀ UR₀
  let p := twoCanalIter (swFlux g) NL NR dx dt lam lam UL₀ UR₀
  have ⟨hp1L1, hp1L2, hp1R1, hp1R2⟩ : (p 1).1 1 = ![1 / 2, -1 / 4] ∧ (p 1).1 2 = ![0, -1 / 16] ∧
      (p 1).2 1 = ![1 / 2, 9 / 16] ∧ (p 1).2 2 = ![0, 0] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext c <;> fin_cases c <;>
      simp [p, twoCanalStep_fst_apply, twoCanalStep_snd_apply, conservativeUpdate_def,
        laxFriedrichsFlux_def, extLeft_def, extRight_def, dt, lam, UL₀, UR₀] <;> norm_num
  have hp2 : p 2 = twoCanalStep (swFlux g) NL NR (dt 1) dx (lam 1) (lam 1) (p 1).1 (p 1).2 := by
    simp [p]
  have hp2L1 : (p 2).1 1 = ![29 / 96, 13 / 96] := by
    rw [hp2]; ext c; fin_cases c <;> simp [twoCanalStep_fst_apply, conservativeUpdate_def,
      laxFriedrichsFlux_def, extLeft_def, hp1L1, hp1L2, dt, lam] <;> norm_num
  have ⟨hp2L20, hp2L21⟩ : (p 2).1 2 0 = 35 / 96 ∧ |(p 2).1 2 1| ≤ 5 := by
    rw [hp2]; refine ⟨?_, ?_⟩ <;> simp only [twoCanalStep_fst_apply, conservativeUpdate_def,
      laxFriedrichsFlux_def, extLeft_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    <;> norm_num [NL, NR, dx, g, dt, lam, hp1L1, hp1L2, hp1R1, swFlux_zero, swFlux_one,
      junctionSolveSW_zero, junctionSolveSW_one]
  have hp2R10 : (p 2).2 1 0 = -1 / 96 := by
    rw [hp2]; simp only [twoCanalStep_snd_apply, conservativeUpdate_def, laxFriedrichsFlux_def,
      extRight_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    norm_num [NL, NR, dx, g, dt, lam, hp1L2, hp1R1, hp1R2, swFlux_zero, junctionSolveSW_zero]
  have hp2R2 : (p 2).2 2 = ![11 / 32, 313 / 768] := by
    rw [hp2]; ext c; fin_cases c <;> simp only [twoCanalStep_snd_apply, conservativeUpdate_def,
      laxFriedrichsFlux_def, extRight_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    <;> norm_num [NL, NR, dx, g, dt, lam, hp1R1, hp1R2, swFlux_zero, swFlux_one,
      reflectiveGhost_zero, reflectiveGhost_one]
  have hge2 : ∀ k, (∀ i ∈ Finset.Icc 1 NL, (p (k + 2)).1 i = (p 2).1 i) ∧
      (∀ j ∈ Finset.Icc 1 NR, (p (k + 2)).2 j = (p 2).2 j) := fun k ↦ by
    induction k with
    | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | succ m ih =>
      have hdt2 : dt (m + 2) = 0 := by simp [dt, show m + 2 ≠ 1 by omega]
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; simpa [p, show m + 1 + 2 = m + 2 + 1 by omega, hdt2,
          conservativeUpdate_zero_dt, h1, h2] using ih.1 i hi
      · have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; simpa [p, show m + 1 + 2 = m + 2 + 1 by omega, hdt2,
          conservativeUpdate_zero_dt, h1, h2] using ih.2 j hj
  have hb {h q l : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (hle : |q / h| + 1 ≤ l) :
      (|q / h| + Real.sqrt (g * h) ≤ l) := by
    have hsq : Real.sqrt (g * h) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by dsimp [g]; linarith⟩
    linarith
  refine ⟨by norm_num, by norm_num, fun n ↦ by rcases n with _ | _ | k <;> simp [dt, lam, dx],
    fun i _ ↦ by by_cases h : i = 2 <;> simp [UL₀, h],
    fun _ _ ↦ by simp [UR₀], fun n ↦ ?_, by rw [hp2R10]; norm_num⟩
  rcases n with _ | _ | k
  · refine ⟨fun i hi hp ↦ ?_, fun _ _ hp ↦ by simp [UR₀] at hp⟩
    rw [Finset.mem_Icc] at hi; rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · simp [UL₀] at hp
    · simp [twoCanalIter_zero, UL₀, swVel_def, lam, g]
  · refine ⟨fun i hi hp ↦ ?_, fun j hj hp ↦ ?_⟩ <;>
      [rw [Finset.mem_Icc] at hi; rw [Finset.mem_Icc] at hj]
    · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [hp1L1, swVel_def]; exact hb (by norm_num) (by norm_num) (by dsimp [lam]; norm_num)
      · rw [hp1L2] at hp; norm_num at hp
    · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [hp1R1, swVel_def]; exact hb (by norm_num) (by norm_num) (by dsimp [lam]; norm_num)
      · rw [hp1R2] at hp; norm_num at hp
  · have hlamk : lam (k + 2) = 100 := by simp [lam]
    refine ⟨fun i hi hp ↦ ?_, fun j hj hp ↦ ?_⟩ <;>
      [rw [(hge2 k).1 i hi] at hp ⊢; rw [(hge2 k).2 j hj] at hp ⊢]
    · rw [hlamk]; rw [Finset.mem_Icc] at hi; rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [hp2L1, swVel_def]; exact hb (by norm_num) (by norm_num) (by norm_num)
      · rw [swVel_def, hp2L20]; refine hb (by norm_num) (by norm_num) ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 96)]
        linarith [div_le_div_of_nonneg_right hp2L21 (by norm_num : (0 : ℝ) ≤ 35 / 96)]
    · rw [hlamk]; rw [Finset.mem_Icc] at hj; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [hp2R10] at hp; norm_num at hp
      · rw [hp2R2, swVel_def]; exact hb (by norm_num) (by norm_num) (by norm_num)

end PositivityPreservation

end Papers.arxiv_2512_02989
