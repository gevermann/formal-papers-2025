module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabrina Mulinacci, Massimo Ricci, "Kaminsky
   Type Functional Equations and Bivariate Residual Lifetimes Distributions", arXiv:2508.05079,
   https://arxiv.org/abs/2508.05079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_05079.BivariateSurvival

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Convex.Midpoint

/-!
# Generalized Kaminsky and Bivariate Marshall–Olkin Functional Equations

This module formalizes Section 3 (`\label{Kaminsky}`) of Mulinacci and Ricci (2025),
*Kaminsky Type Functional Equations and Bivariate Residual Lifetimes Distributions*
(`arXiv:2508.05079`):

* **Section 3.1 (`\label{Kaminsky1}`)**: The generalized univariate Kaminsky functional equation
  `SatisfiesGenKaminsky` (`\label{Kaminsky_one}`), uniqueness of the time distortion
  `genKaminsky_distortion_unique` (`\label{d_tuni}`), and universal satisfaction by any strictly
  decreasing univariate survival function (`Remark \ref{re-Univ}`).
* **Section 3.2 (`\label{MO-S}`)**: The generalized strong bivariate Marshall–Olkin functional
  equation `SatisfiesGenStrongMO` (`\label{MO_strong}`), **Proposition 3.1**
  (`\label{strong_strong}`, characterizing solutions as `F(x, y) = H(x + a y)` with `H` convex
  and `a > 0`), and **Remark 3.2** (`\label{rem_strong}`).
* **Section 3.3 (`\label{MO-W}`)**: The generalized weak bivariate Marshall–Olkin functional
  equation `SatisfiesGenWeakMO` (`\label{MO_weak}`), **Proposition 3.2** (`\label{Prop_weak}`,
  characterizing solutions via the weak pseudo-product equation `\label{pwlmp}` and normalized
  time distortion `\label{d}`), and **Remark 3.3** (`\label{conditional_PLMP}`, conditional
  survival representation `F_t(x, y) = h_t(G(x, y))`).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Section 3.1: The Generalized Univariate Kaminsky Functional Equation -/

/-- The generalized univariate Kaminsky functional equation (`\label{Kaminsky_one}`):
`\bar F(x + t) / \bar F(t) = d_t(\bar F(x))` for all `t, x ≥ 0`, with `d_0 = id`. -/
def SatisfiesGenKaminsky (F : ℝ → ℝ) (d : ℝ → unitInterval ≃o unitInterval) : Prop :=
  d 0 = OrderIso.refl unitInterval ∧
    ∀ ⦃t x : ℝ⦄, 0 ≤ t → 0 ≤ x → univariateResidualSurvival F t x = (d t (projUnit (F x)) : ℝ)

/-- Unfolding characterization of `SatisfiesGenKaminsky`. -/
theorem satisfiesGenKaminsky_iff (F : ℝ → ℝ) (d : ℝ → unitInterval ≃o unitInterval) :
    SatisfiesGenKaminsky F d ↔
      d 0 = OrderIso.refl unitInterval ∧
        ∀ ⦃t x : ℝ⦄, 0 ≤ t → 0 ≤ x →
          univariateResidualSurvival F t x = (d t (projUnit (F x)) : ℝ) :=
  Iff.rfl

/-- Uniqueness of the univariate time distortion `d_t` (`\label{d_tuni}`, line 219):
when `F` is a strictly decreasing survival function satisfying `SatisfiesGenKaminsky F d`,
`d_t(u) = F(t + F⁻¹(u)) / F(t)` for every `t ≥ 0` and `u ∈ (0, 1]`. -/
theorem genKaminsky_distortion_unique {F : ℝ → ℝ} (hF : IsStrictPositiveSurvival F)
    {d : ℝ → unitInterval ≃o unitInterval} (hd : SatisfiesGenKaminsky F d)
    {t : ℝ} (ht : 0 ≤ t) {u : unitInterval} (hu : 0 < u) :
    (d t u : ℝ) = F (t + survivalInv F hF u) / F t := by
  let x : ℝ := survivalInv F hF u
  have hx : 0 ≤ x := survivalInv_nonneg F hF u
  have hFx : F x = u := apply_survivalInv F hF hu
  have hproj : projUnit (F x) = u := by
    ext; rw [hFx, coe_projUnit_of_mem u.2.1 u.2.2]
  have hkam := hd.2 ht hx
  rw [univariateResidualSurvival_def, hproj, add_comm x t] at hkam
  exact hkam.symm

/-- `Remark \ref{re-Univ}` (part 1): every strictly decreasing univariate survival function `F`
satisfies the pseudo univariate lack-of-memory equation `\label{Univ_pseuso}` with generator
`h = survivalOrderIso F hF`, i.e. `F(x + t) = F(x) ⊙_h F(t)` for all `x, t ≥ 0`. -/
theorem strictPositiveSurvival_pseudoUniv {F : ℝ → ℝ} (hF : IsStrictPositiveSurvival F)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    F (x + t) =
      (unitPseudoProd (survivalOrderIso F hF) (projUnit (F x)) (projUnit (F t)) : ℝ) := by
  let h := survivalOrderIso F hF
  have hux : projUnit (F x) = IsStrictPositiveSurvival.unitOf hF x hx :=
    IsStrictPositiveSurvival.projUnit_eq_unitOf hF hx
  have hut : projUnit (F t) = IsStrictPositiveSurvival.unitOf hF t ht :=
    IsStrictPositiveSurvival.projUnit_eq_unitOf hF ht
  rw [hux, hut, unitPseudoProd_eq_apply_mul]
  have hsymm_x : h.symm (IsStrictPositiveSurvival.unitOf hF x hx) = expNegUnit x := by
    ext
    rw [coe_survivalOrderIso_symm_of_pos F hF (IsStrictPositiveSurvival.zero_lt_unitOf hF hx),
      survivalInv_unitOf F hF hx, coe_expNegUnit hx]
  have hsymm_t : h.symm (IsStrictPositiveSurvival.unitOf hF t ht) = expNegUnit t := by
    ext
    rw [coe_survivalOrderIso_symm_of_pos F hF (IsStrictPositiveSurvival.zero_lt_unitOf hF ht),
      survivalInv_unitOf F hF ht, coe_expNegUnit ht]
  have hmul : expNegUnit x * expNegUnit t = expNegUnit (x + t) := by
    ext
    simp only [Set.Icc.coe_mul, coe_expNegUnit hx, coe_expNegUnit ht,
      coe_expNegUnit (add_nonneg hx ht), ← Real.exp_add]
    congr 1; ring
  rw [hsymm_x, hsymm_t, hmul, coe_survivalOrderIso_expNegUnit F hF (add_nonneg hx ht)]

/-- `Remark \ref{re-Univ}` (part 2): every strictly decreasing univariate survival function `F`
satisfies `SatisfiesGenKaminsky` with distortion `u ↦ (timeDistortion h t) (h.symm u)` where
`h = survivalOrderIso F hF`. -/
theorem strictPositiveSurvival_satisfiesGenKaminsky {F : ℝ → ℝ}
    (hF : IsStrictPositiveSurvival F) :
    SatisfiesGenKaminsky F
      (fun t ↦ (survivalOrderIso F hF).symm.trans (timeDistortion (survivalOrderIso F hF) t)) := by
  refine ⟨?_, fun {t x} ht hx ↦ ?_⟩
  · ext u; simp
  · simp only [OrderIso.trans_apply]
    rw [timeDistortion_survivalOrderIso_symm F hF ht,
      IsStrictPositiveSurvival.projUnit_eq_unitOf hF hx,
      ite_eq_left (IsStrictPositiveSurvival.zero_lt_unitOf hF hx),
      survivalInv_unitOf F hF hx, univariateResidualSurvival_def, add_comm x t]

/-! ### 2. Section 3.2: Generalized Strong Bivariate Marshall–Olkin Functional Equation -/

/-- The generalized strong bivariate Marshall–Olkin functional equation (`\label{MO_strong}`,
line 228): `\bar F(x + s, y + t) / \bar F(s, t) = d_{s,t}(\bar F(x, y))` for all `s, t, x, y ≥ 0`,
with `d_{0,0} = id`. -/
def SatisfiesGenStrongMO (F : ℝ → ℝ → ℝ) (d : ℝ → ℝ → unitInterval ≃o unitInterval) : Prop :=
  d 0 0 = OrderIso.refl unitInterval ∧
    ∀ ⦃s t x y : ℝ⦄, 0 ≤ s → 0 ≤ t → 0 ≤ x → 0 ≤ y →
      strongBivariateResidualSurvival F s t x y = (d s t (projUnit (F x y)) : ℝ)

/-- Unfolding characterization of `SatisfiesGenStrongMO`. -/
theorem satisfiesGenStrongMO_iff_def (F : ℝ → ℝ → ℝ) (d : ℝ → ℝ → unitInterval ≃o unitInterval) :
    SatisfiesGenStrongMO F d ↔
      d 0 0 = OrderIso.refl unitInterval ∧
        ∀ ⦃s t x y : ℝ⦄, 0 ≤ s → 0 ≤ t → 0 ≤ x → 0 ≤ y →
          strongBivariateResidualSurvival F s t x y = (d s t (projUnit (F x y)) : ℝ) :=
  Iff.rfl

private lemma convexOn_Ici_of_midpoint {H : ℝ → ℝ} (hcont : ContinuousOn H (Set.Ici 0))
    (hmid : ∀ ⦃u δ : ℝ⦄, 0 ≤ u → 0 ≤ δ → 2 * H (u + δ) ≤ H (u + 2 * δ) + H u) :
    ConvexOn ℝ (Set.Ici 0) H := by
  refine TauCeti.convexOn_of_midpoint (convex_Ici 0) hcont.upperSemicontinuousOn ?_
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [midpoint_comm, add_comm] using this y hy x hx (le_of_not_ge hxy)
  let δ : ℝ := (y - x) / 2
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hxy) zero_le_two
  have hstep := hmid (Set.mem_Ici.mp hx) hδ
  have hm : midpoint ℝ x y = x + δ := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]; dsimp only [δ]; ring
  have hy_eq : y = x + 2 * δ := by dsimp only [δ]; ring
  rw [hm, hy_eq]
  linarith

/-- **Proposition 3.1** (`\label{strong_strong}`, `\label{strong_sol}`, `\label{time_strong}`):
A strictly decreasing bivariate survival function `F` satisfies the generalized strong
Marshall–Olkin functional equation `SatisfiesGenStrongMO F d` if and only if there exist a
strictly decreasing convex univariate survival function `H` and a constant `a > 0` such that
`F(x, y) = H(x + a y)` for all `x, y ≥ 0` and
`d_{s,t}(u) = H(s + t a + H⁻¹(u)) / H(s + t a)` for all `s, t ≥ 0` and `u ∈ (0, 1]`. -/
theorem satisfiesGenStrongMO_iff {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (d : ℝ → ℝ → unitInterval ≃o unitInterval) :
    SatisfiesGenStrongMO F d ↔
      ∃ (H : ℝ → ℝ) (hH : IsStrictPositiveSurvival H) (a : ℝ),
        ConvexOn ℝ (Set.Ici 0) H ∧ 0 < a ∧
        (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → F x y = H (x + a * y)) ∧
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
          (d s t u : ℝ) = H (s + t * a + survivalInv H hH u) / H (s + t * a)) := by
  constructor
  · rintro ⟨hd0, hd_eq⟩
    let F₁ : ℝ → ℝ := fun x ↦ F x 0
    let F₂ : ℝ → ℝ := fun y ↦ F 0 y
    have hF₁ : IsStrictPositiveSurvival F₁ := hF.fst_survival
    have hF₂ : IsStrictPositiveSurvival F₂ := hF.snd_survival
    have hkam₁ : SatisfiesGenKaminsky F₁ (fun s ↦ d s 0) := by
      refine ⟨hd0, fun {s x} hs hx ↦ ?_⟩
      have h := hd_eq hs le_rfl hx le_rfl
      simpa [strongBivariateResidualSurvival_def, univariateResidualSurvival_def, F₁] using h
    have hkam₂ : SatisfiesGenKaminsky F₂ (fun t ↦ d 0 t) := by
      refine ⟨hd0, fun {t y} ht hy ↦ ?_⟩
      have h := hd_eq le_rfl ht le_rfl hy
      simpa [strongBivariateResidualSurvival_def, univariateResidualSurvival_def, F₂] using h
    let φ : ℝ → ℝ := fun z ↦ survivalInv F₁ hF₁ (projUnit (F₂ z))
    have hφ_nonneg : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ φ z := fun hz ↦ survivalInv_nonneg F₁ hF₁ _
    have hF₁_φ : ∀ {z : ℝ}, 0 ≤ z → F₁ (φ z) = F₂ z := by
      intro z hz
      have hpos : 0 < projUnit (F₂ z) := by
        rw [IsStrictPositiveSurvival.projUnit_eq_unitOf hF₂ hz]
        exact IsStrictPositiveSurvival.zero_lt_unitOf hF₂ hz
      rw [apply_survivalInv F₁ hF₁ hpos,
        coe_projUnit_of_mem (IsStrictPositiveSurvival.pos_of_nonneg hF₂ hz).le
          (IsStrictPositiveSurvival.le_one_of_nonneg hF₂ hz)]
    have he1 : ∀ {s y : ℝ}, 0 ≤ s → 0 ≤ y → F s y = F₁ (s + φ y) := by
      intro s y hs hy
      have h := hd_eq hs le_rfl le_rfl hy
      rw [strongBivariateResidualSurvival_def, zero_add, add_zero] at h
      have hpos : 0 < projUnit (F₂ y) := by
        rw [IsStrictPositiveSurvival.projUnit_eq_unitOf hF₂ hy]
        exact IsStrictPositiveSurvival.zero_lt_unitOf hF₂ hy
      have hd_s0 := genKaminsky_distortion_unique hF₁ hkam₁ hs hpos
      change F s y / F₁ s = (d s 0 (projUnit (F₂ y)) : ℝ) at h
      rw [hd_s0] at h
      have hF₁s_ne : F₁ s ≠ 0 := (IsStrictPositiveSurvival.pos_of_nonneg hF₁ hs).ne'
      exact (div_left_inj₀ hF₁s_ne).mp h
    have he2 : ∀ {x t : ℝ}, 0 ≤ x → 0 ≤ t →
        F x t = F₂ (t + survivalInv F₂ hF₂ (projUnit (F₁ x))) := by
      intro x t hx ht
      have h := hd_eq le_rfl ht hx le_rfl
      rw [strongBivariateResidualSurvival_def, add_zero, zero_add] at h
      have hpos : 0 < projUnit (F₁ x) := by
        rw [IsStrictPositiveSurvival.projUnit_eq_unitOf hF₁ hx]
        exact IsStrictPositiveSurvival.zero_lt_unitOf hF₁ hx
      have hd_0t := genKaminsky_distortion_unique hF₂ hkam₂ ht hpos
      change F x t / F₂ t = (d 0 t (projUnit (F₁ x)) : ℝ) at h
      rw [hd_0t] at h
      have hF₂t_ne : F₂ t ≠ 0 := (IsStrictPositiveSurvival.pos_of_nonneg hF₂ ht).ne'
      exact (div_left_inj₀ hF₂t_ne).mp h
    have hφ_add : ∀ ⦃r t : ℝ⦄, 0 ≤ r → 0 ≤ t → φ (r + t) = φ r + φ t := by
      intro r t hr ht
      let s : ℝ := φ r
      have hs : 0 ≤ s := hφ_nonneg hr
      have h1 := he1 hs ht
      have h2 := he2 hs ht
      have hpsi : survivalInv F₂ hF₂ (projUnit (F₁ s)) = r := by
        have hF₁s : F₁ s = F₂ r := hF₁_φ hr
        rw [hF₁s, survivalInv_projUnit F₂ hF₂ hr]
      rw [hpsi] at h2
      have heq : F₁ (φ (r + t)) = F₁ (φ r + φ t) := by
        rw [hF₁_φ (add_nonneg hr ht), add_comm r t, ← h2, h1]
      exact hF₁.strictAntiOn.injOn (Set.mem_Ici.mpr (hφ_nonneg (add_nonneg hr ht)))
        (Set.mem_Ici.mpr (add_nonneg (hφ_nonneg hr) (hφ_nonneg ht))) heq
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
      intro r hr t ht hrt
      have h1 : F₁ (φ t) ≤ F₁ (φ r) := by
        rw [hF₁_φ (Set.mem_Ici.mp ht), hF₁_φ (Set.mem_Ici.mp hr)]
        exact hF₂.strictAntiOn.antitoneOn hr ht hrt
      exact (hF₁.strictAntiOn.le_iff_ge (Set.mem_Ici.mpr (hφ_nonneg (Set.mem_Ici.mp ht)))
        (Set.mem_Ici.mpr (hφ_nonneg (Set.mem_Ici.mp hr)))).mp h1
    let a : ℝ := φ 1
    have ha_pos : 0 < a := by
      by_contra! hle
      have ha0 : a = 0 := le_antisymm hle (hφ_nonneg zero_le_one)
      have hF₂1 : F₂ 1 = 1 := by
        rw [← hF₁_φ zero_le_one, show φ 1 = a from rfl, ha0, hF₁.zero_eq]
      exact (IsStrictPositiveSurvival.lt_one_of_pos hF₂ zero_lt_one).ne hF₂1
    have hφ_lin : ∀ {z : ℝ}, 0 ≤ z → φ z = a * z :=
      fun hz ↦ cauchy_add_on_Ici_of_monotone hφ_mono hφ_add hz
    have hF_rep : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → F x y = F₁ (x + a * y) := by
      intro x y hx hy
      rw [he1 hx hy, hφ_lin hy]
    have hmid : ∀ ⦃u δ : ℝ⦄, 0 ≤ u → 0 ≤ δ → 2 * F₁ (u + δ) ≤ F₁ (u + 2 * δ) + F₁ u := by
      intro u δ hu hδ
      have hx₁ : 0 ≤ u / 2 := by linarith
      have hx₂ : u / 2 ≤ u / 2 + δ := by linarith
      have hy₁ : 0 ≤ u / (2 * a) := div_nonneg hu (by linarith)
      have hy₂ : u / (2 * a) ≤ u / (2 * a) + δ / a :=
        le_add_of_nonneg_right (div_nonneg hδ ha_pos.le)
      have hrect := hF.rectVol_nonneg hx₁ hx₂ hy₁ hy₂
      rw [hF_rep (hx₁.trans hx₂) (hy₁.trans hy₂),
        hF_rep (hx₁.trans hx₂) hy₁,
        hF_rep hx₁ (hy₁.trans hy₂),
        hF_rep hx₁ hy₁] at hrect
      have e1 : u / 2 + δ + a * (u / (2 * a) + δ / a) = u + 2 * δ := by
        field_simp [ha_pos.ne']; ring
      have e2 : u / 2 + δ + a * (u / (2 * a)) = u + δ := by
        field_simp [ha_pos.ne']; ring
      have e3 : u / 2 + a * (u / (2 * a) + δ / a) = u + δ := by
        field_simp [ha_pos.ne']; ring
      have e4 : u / 2 + a * (u / (2 * a)) = u := by
        field_simp [ha_pos.ne']; ring
      rw [e1, e2, e3, e4] at hrect
      linarith
    refine ⟨F₁, hF₁, a, convexOn_Ici_of_midpoint hF₁.continuousOn hmid, ha_pos, hF_rep, ?_⟩
    intro s t hs ht u hu
    let x : ℝ := survivalInv F₁ hF₁ u
    have hx : 0 ≤ x := survivalInv_nonneg F₁ hF₁ u
    have hFx : F x 0 = u := by
      change F₁ x = u
      exact apply_survivalInv F₁ hF₁ hu
    have hproj : projUnit (F x 0) = u := by
      ext; rw [hFx, coe_projUnit_of_mem u.2.1 u.2.2]
    have h := hd_eq hs ht hx le_rfl
    rw [strongBivariateResidualSurvival_def, hproj, zero_add,
      hF_rep (add_nonneg hx hs) ht, hF_rep hs ht] at h
    have harg : x + s + a * t = s + t * a + x := by ring
    have harg2 : s + a * t = s + t * a := by ring
    rw [harg, harg2] at h
    exact h.symm
  · rintro ⟨H, hH, a, _, ha_pos, hF_rep, hd_eq⟩
    refine ⟨?_, fun {s t x y} hs ht hx hy ↦ ?_⟩
    · ext u
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
      · rw [← hu0]; simp
      · have h := hd_eq le_rfl le_rfl hu
        simp only [zero_add, zero_mul, apply_survivalInv H hH hu, hH.zero_eq, div_one] at h
        simpa using h
    · rw [strongBivariateResidualSurvival_def, hF_rep (add_nonneg hx hs) (add_nonneg hy ht),
        hF_rep hs ht]
      have hpos : 0 < projUnit (F x y) := by
        rw [hF_rep hx hy,
          IsStrictPositiveSurvival.projUnit_eq_unitOf hH (add_nonneg hx (mul_nonneg ha_pos.le hy))]
        exact IsStrictPositiveSurvival.zero_lt_unitOf hH _
      rw [hd_eq hs ht hpos, hF_rep hx hy,
        survivalInv_projUnit H hH (add_nonneg hx (mul_nonneg ha_pos.le hy))]
      have ha1 : x + s + a * (y + t) = s + t * a + (x + a * y) := by ring
      have ha2 : s + a * t = s + t * a := by ring
      rw [ha1, ha2]

/-- Invariance of the strong distortion `d_{s,t}` along level lines `s₁ + a t₁ = s₂ + a t₂`
(line 265 of `main.tex`). -/
theorem strongMO_distortion_eq_of_add_mul_eq {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H)
    {a : ℝ} {d : ℝ → ℝ → unitInterval ≃o unitInterval}
    (hd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (d s t u : ℝ) = H (s + t * a + survivalInv H hH u) / H (s + t * a))
    {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (ht₁ : 0 ≤ t₁) (hs₂ : 0 ≤ s₂) (ht₂ : 0 ≤ t₂)
    (hline : s₁ + a * t₁ = s₂ + a * t₂) :
    d s₁ t₁ = d s₂ t₂ := by
  ext u
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
  · rw [← hu0]; simp
  · rw [hd hs₁ ht₁ hu, hd hs₂ ht₂ hu]
    have hline' : s₁ + t₁ * a = s₂ + t₂ * a := by linarith
    rw [hline']

/-- Strong bivariate pseudo-product lack-of-memory functional equation
(`\label{Strong Pseudo Equation}`, line 156):
`\bar F(x + s, y + t) = \bar F(s, t) \otimes_h \bar F(x, y)`. -/
def SatisfiesStrongPseudo (F : ℝ → ℝ → ℝ) (h : unitInterval ≃o unitInterval) : Prop :=
  ∀ ⦃x y s t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ s → 0 ≤ t →
    projUnit (F (x + s) (y + t)) = unitPseudoProd h (projUnit (F s t)) (projUnit (F x y))

/-- Unfolding characterization of `SatisfiesStrongPseudo`. -/
theorem satisfiesStrongPseudo_iff (F : ℝ → ℝ → ℝ) (h : unitInterval ≃o unitInterval) :
    SatisfiesStrongPseudo F h ↔
      ∀ ⦃x y s t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ s → 0 ≤ t →
        projUnit (F (x + s) (y + t)) = unitPseudoProd h (projUnit (F s t)) (projUnit (F x y)) :=
  Iff.rfl

/-- **Remark 3.2** (`\label{rem_strong}`, `\label{eq_strong}`): any bivariate survival function
`F(x, y) = H(x + a y)` from Proposition 3.1 satisfies the strong pseudo-product equation
`\label{Strong Pseudo Equation}` with generator `h = survivalOrderIso H hH`. -/
theorem strongMO_satisfiesStrongPseudo {F : ℝ → ℝ → ℝ} {H₁ : ℝ → ℝ}
    (hH₁ : IsStrictPositiveSurvival H₁) {a : ℝ} (ha : 0 < a)
    (hF : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → F x y = H₁ (x + a * y)) :
    SatisfiesStrongPseudo F (survivalOrderIso H₁ hH₁) := by
  intro x y s t hx hy hs ht
  let z₁ : ℝ := s + a * t
  let z₂ : ℝ := x + a * y
  have hz₁ : 0 ≤ z₁ := add_nonneg hs (mul_nonneg ha.le ht)
  have hz₂ : 0 ≤ z₂ := add_nonneg hx (mul_nonneg ha.le hy)
  have hsum : (x + s) + a * (y + t) = z₁ + z₂ := by dsimp only [z₁, z₂]; ring
  rw [hF (add_nonneg hx hs) (add_nonneg hy ht), hsum, hF hs ht, hF hx hy]
  change projUnit (H₁ (z₁ + z₂)) =
    unitPseudoProd (survivalOrderIso H₁ hH₁) (projUnit (H₁ z₁)) (projUnit (H₁ z₂))
  ext
  rw [coe_projUnit_of_mem (IsStrictPositiveSurvival.pos_of_nonneg hH₁ (add_nonneg hz₁ hz₂)).le
      (IsStrictPositiveSurvival.le_one_of_nonneg hH₁ (add_nonneg hz₁ hz₂)),
    strictPositiveSurvival_pseudoUniv hH₁ hz₁ hz₂]

private def scaleDistortion (h : unitInterval ≃o unitInterval) (c : unitInterval)
    (hc : 0 < c) : unitInterval ≃o unitInterval where
  toFun u :=
    have hc_pos : 0 < (c : ℝ) := unitInterval.coe_pos.mpr hc
    have hle : (h (h.symm c * h.symm u) : ℝ) ≤ (c : ℝ) := by
      have hm : h.symm c * h.symm u ≤ h.symm c :=
        Subtype.coe_le_coe.mp (mul_le_of_le_one_right (h.symm c).2.1 (h.symm u).2.2)
      have hhm := h.monotone hm
      rwa [h.apply_symm_apply] at hhm
    ⟨(h (h.symm c * h.symm u) : ℝ) / (c : ℝ),
      div_nonneg (h _).2.1 hc_pos.le, (div_le_one hc_pos).mpr hle⟩
  invFun v :=
    have hsc_pos : 0 < (h.symm c : ℝ) :=
      unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hc)
    let prod : unitInterval := ⟨(c : ℝ) * (v : ℝ), unitInterval.mul_mem c.2 v.2⟩
    have hle : (h.symm prod : ℝ) ≤ (h.symm c : ℝ) := by
      have hm : prod ≤ c :=
        Subtype.coe_le_coe.mp (mul_le_of_le_one_right c.2.1 v.2.2)
      exact Subtype.coe_le_coe.mpr (h.symm.monotone hm)
    h ⟨(h.symm prod : ℝ) / (h.symm c : ℝ),
      div_nonneg (h.symm prod).2.1 hsc_pos.le, (div_le_one hsc_pos).mpr hle⟩
  left_inv u := by
    have hc_ne : (c : ℝ) ≠ 0 := (unitInterval.coe_pos.mpr hc).ne'
    have hsc_ne : (h.symm c : ℝ) ≠ 0 :=
      (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hc)).ne'
    dsimp only
    rw [← h.apply_symm_apply u]
    refine congrArg h (Subtype.ext ?_)
    simp only [h.symm_apply_apply]
    have harg : (⟨(c : ℝ) * ((h (h.symm c * h.symm u) : ℝ) / (c : ℝ)),
        unitInterval.mul_mem c.2
          ⟨div_nonneg (h _).2.1 (unitInterval.coe_pos.mpr hc).le,
            (div_le_one (unitInterval.coe_pos.mpr hc)).mpr (by
              have hm : h.symm c * h.symm u ≤ h.symm c :=
                Subtype.coe_le_coe.mp
                  (mul_le_of_le_one_right (h.symm c).2.1 (h.symm u).2.2)
              have hhm := h.monotone hm
              rwa [h.apply_symm_apply] at hhm)⟩⟩ : unitInterval) =
        h (h.symm c * h.symm u) := by
      ext; exact mul_div_cancel₀ _ hc_ne
    change (h.symm ⟨(c : ℝ) * ((h (h.symm c * h.symm u) : ℝ) / (c : ℝ)), _⟩ : ℝ) /
      (h.symm c : ℝ) = (h.symm u : ℝ)
    rw [harg, h.symm_apply_apply]
    change ((h.symm c : ℝ) * (h.symm u : ℝ)) / (h.symm c : ℝ) = (h.symm u : ℝ)
    exact mul_div_cancel_left₀ _ hsc_ne
  right_inv v := by
    have hc_ne : (c : ℝ) ≠ 0 := (unitInterval.coe_pos.mpr hc).ne'
    have hsc_ne : (h.symm c : ℝ) ≠ 0 :=
      (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hc)).ne'
    ext
    dsimp only
    rw [h.symm_apply_apply]
    have hmul_eq : (h.symm c *
        ⟨(h.symm ⟨(c : ℝ) * (v : ℝ), unitInterval.mul_mem c.2 v.2⟩ : ℝ) / (h.symm c : ℝ),
          div_nonneg (h.symm _).2.1
            (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hc)).le,
          (div_le_one (unitInterval.coe_pos.mpr
            ((unitInterval.orderIso_pos_iff h.symm).mpr hc))).mpr
            (Subtype.coe_le_coe.mpr (h.symm.monotone
              (Subtype.coe_le_coe.mp (mul_le_of_le_one_right c.2.1 v.2.2))))⟩ :
          unitInterval) =
        h.symm ⟨(c : ℝ) * (v : ℝ), unitInterval.mul_mem c.2 v.2⟩ := by
      ext
      change (h.symm c : ℝ) *
        ((h.symm ⟨(c : ℝ) * (v : ℝ), unitInterval.mul_mem c.2 v.2⟩ : ℝ) / (h.symm c : ℝ)) = _
      exact mul_div_cancel₀ _ hsc_ne
    rw [hmul_eq, h.apply_symm_apply]
    exact mul_div_cancel_left₀ _ hc_ne
  map_rel_iff' {u₁ u₂} := by
    have hc_pos : 0 < (c : ℝ) := unitInterval.coe_pos.mpr hc
    have hsc_pos : 0 < (h.symm c : ℝ) :=
      unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hc)
    change (h (h.symm c * h.symm u₁) : ℝ) / (c : ℝ) ≤
        (h (h.symm c * h.symm u₂) : ℝ) / (c : ℝ) ↔ u₁ ≤ u₂
    rw [div_le_div_iff_of_pos_right hc_pos, Subtype.coe_le_coe, h.le_iff_le,
      ← Subtype.coe_le_coe]
    change (h.symm c : ℝ) * (h.symm u₁ : ℝ) ≤ (h.symm c : ℝ) * (h.symm u₂ : ℝ) ↔ u₁ ≤ u₂
    rw [mul_le_mul_iff_right₀ hsc_pos, Subtype.coe_le_coe, h.symm.le_iff_le]

/-- Full equivalence of **Remark 3.2** (`\label{rem_strong}`): a strictly decreasing bivariate
survival function `F` satisfies the generalized strong Marshall–Olkin functional equation
`SatisfiesGenStrongMO F d` for some distortion family `d` if and only if there exists an order
automorphism `h : unitInterval ≃o unitInterval` such that `SatisfiesStrongPseudo F h`. -/
theorem satisfiesGenStrongMO_iff_satisfiesStrongPseudo {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) :
    (∃ d, SatisfiesGenStrongMO F d) ↔ ∃ h, SatisfiesStrongPseudo F h := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨H, hH, a, _, ha, hF_rep, _⟩ := (satisfiesGenStrongMO_iff hF d).mp hd
    exact ⟨survivalOrderIso H hH, strongMO_satisfiesStrongPseudo hH ha hF_rep⟩
  · rintro ⟨h, hps⟩
    have hc_pos : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → 0 < projUnit (F s t) := by
      intro s t hs ht
      rw [← unitInterval.coe_pos,
        coe_projUnit_of_mem (hF.pos hs ht).le (hF.le_one_of_nonneg hs ht)]
      exact hF.pos hs ht
    let d : ℝ → ℝ → unitInterval ≃o unitInterval := fun s t ↦
      if hst : 0 ≤ s ∧ 0 ≤ t then scaleDistortion h (projUnit (F s t)) (hc_pos hst.1 hst.2)
      else OrderIso.refl unitInterval
    refine ⟨d, ?_, fun {s t x y} hs ht hx hy ↦ ?_⟩
    · dsimp only [d]
      rw [dite_eq_left ⟨le_rfl, le_rfl⟩]
      ext u
      have hF00 : projUnit (F 0 0) = 1 := by
        ext; rw [hF.zero_zero, projUnit_one, Set.Icc.coe_one]
      change (h (h.symm (projUnit (F 0 0)) * h.symm u) : ℝ) / (projUnit (F 0 0) : ℝ) = (u : ℝ)
      rw [hF00, Set.Icc.coe_one, div_one, unitInterval.orderIso_map_one, one_mul,
        h.apply_symm_apply]
    · have hps_val := congrArg Subtype.val (hps hx hy hs ht)
      rw [coe_projUnit_of_mem (hF.pos (add_nonneg hx hs) (add_nonneg hy ht)).le
          (hF.le_one_of_nonneg (add_nonneg hx hs) (add_nonneg hy ht)),
        unitPseudoProd_eq_apply_mul] at hps_val
      dsimp only [d]
      rw [strongBivariateResidualSurvival_def, dite_eq_left ⟨hs, ht⟩, hps_val]
      change _ = (h (h.symm (projUnit (F s t)) * h.symm (projUnit (F x y))) : ℝ) /
        (projUnit (F s t) : ℝ)
      rw [coe_projUnit_of_mem (hF.pos hs ht).le (hF.le_one_of_nonneg hs ht)]

/-! ### 3. Section 3.3: Generalized Weak Bivariate Marshall–Olkin Functional Equation -/

/-- The generalized weak bivariate Marshall–Olkin functional equation (`\label{MO_weak}`, line 281):
`\bar F_t(x, y) = \bar F(x + t, y + t) / \bar F(t, t) = d_t(\bar F(x, y))` for all `t, x, y ≥ 0`,
with `d_0 = id`. -/
def SatisfiesGenWeakMO (F : ℝ → ℝ → ℝ) (d : ℝ → unitInterval ≃o unitInterval) : Prop :=
  d 0 = OrderIso.refl unitInterval ∧
    ∀ ⦃t x y : ℝ⦄, 0 ≤ t → 0 ≤ x → 0 ≤ y →
      weakBivariateResidualSurvival F t x y = (d t (projUnit (F x y)) : ℝ)

/-- Unfolding characterization of `SatisfiesGenWeakMO`. -/
theorem satisfiesGenWeakMO_iff_def (F : ℝ → ℝ → ℝ) (d : ℝ → unitInterval ≃o unitInterval) :
    SatisfiesGenWeakMO F d ↔
      d 0 = OrderIso.refl unitInterval ∧
        ∀ ⦃t x y : ℝ⦄, 0 ≤ t → 0 ≤ x → 0 ≤ y →
          weakBivariateResidualSurvival F t x y = (d t (projUnit (F x y)) : ℝ) :=
  Iff.rfl

/-- Weak bivariate pseudo-product lack-of-memory functional equation
(`\label{Weak Pseudo Equation}`, `\label{pwlmp}`, line 287):
`\bar F(x + t, y + t) = \bar F(x, y) \otimes_h \bar F(t, t)`. -/
def SatisfiesWeakPseudo (F : ℝ → ℝ → ℝ) (h : unitInterval ≃o unitInterval) : Prop :=
  ∀ ⦃x y t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ t →
    projUnit (F (x + t) (y + t)) = unitPseudoProd h (projUnit (F x y)) (projUnit (F t t))

/-- Unfolding characterization of `SatisfiesWeakPseudo`. -/
theorem satisfiesWeakPseudo_iff (F : ℝ → ℝ → ℝ) (h : unitInterval ≃o unitInterval) :
    SatisfiesWeakPseudo F h ↔
      ∀ ⦃x y t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ t →
        projUnit (F (x + t) (y + t)) = unitPseudoProd h (projUnit (F x y)) (projUnit (F t t)) :=
  Iff.rfl

/-- **Proposition 3.2** (`\label{Prop_weak}`, `\label{pwlmp}`, `\label{d}`):
A strictly decreasing bivariate survival function `F` satisfies the generalized weak
Marshall–Olkin functional equation `SatisfiesGenWeakMO F d` for some `d` if and only if there
exists an order automorphism `h : unitInterval ≃o unitInterval` such that `SatisfiesWeakPseudo F h`.
Moreover, taking `H(x) = F(x, x)` and the normalized generator `h = survivalOrderIso H hH`,
we have `F(x, x) = h(e^{-x})`, `SatisfiesWeakPseudo F h`, and
`d_t(u) = h(e^{-t} h⁻¹(u)) / h(e^{-t}) = H(t + H⁻¹(u)) / H(t)` for all `t ≥ 0` and `u ∈ (0, 1]`. -/
theorem satisfiesGenWeakMO_iff {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F) :
    (∃ d, SatisfiesGenWeakMO F d) ↔ ∃ h, SatisfiesWeakPseudo F h := by
  constructor
  · rintro ⟨d, hd0, hd_eq⟩
    let H : ℝ → ℝ := fun x ↦ F x x
    have hH : IsStrictPositiveSurvival H := hF.diag_survival
    let h : unitInterval ≃o unitInterval := survivalOrderIso H hH
    have hkam : SatisfiesGenKaminsky H d := by
      refine ⟨hd0, fun {t x} ht hx ↦ ?_⟩
      have h1 := hd_eq ht hx hx
      simpa [weakBivariateResidualSurvival_def, univariateResidualSurvival_def, H] using h1
    refine ⟨h, fun {x y t} hx hy ht ↦ ?_⟩
    have hFxy_pos : 0 < F x y := hF.pos hx hy
    have hFxy_le : F x y ≤ 1 := hF.le_one_of_nonneg hx hy
    have hu_pos : 0 < projUnit (F x y) := by
      rw [← unitInterval.coe_pos, coe_projUnit_of_mem hFxy_pos.le hFxy_le]
      exact hFxy_pos
    have hdt := genKaminsky_distortion_unique hH hkam ht hu_pos
    have hmo := hd_eq ht hx hy
    rw [weakBivariateResidualSurvival_def, hdt] at hmo
    have hHt_ne : F t t ≠ 0 := (hF.pos ht ht).ne'
    have hF_add : F (x + t) (y + t) = H (t + survivalInv H hH (projUnit (F x y))) :=
      (div_left_inj₀ hHt_ne).mp hmo
    ext
    rw [coe_projUnit_of_mem (hF.pos (add_nonneg hx ht) (add_nonneg hy ht)).le
        (hF.le_one_of_nonneg (add_nonneg hx ht) (add_nonneg hy ht)),
      hF_add, unitPseudoProd_eq_apply_mul]
    have hFt_eq : projUnit (F t t) = IsStrictPositiveSurvival.unitOf hH t ht :=
      IsStrictPositiveSurvival.projUnit_eq_unitOf hH ht
    have hsymm_t : h.symm (projUnit (F t t)) = expNegUnit t := by
      ext
      rw [hFt_eq,
        coe_survivalOrderIso_symm_of_pos H hH (IsStrictPositiveSurvival.zero_lt_unitOf hH ht),
        survivalInv_unitOf H hH ht, coe_expNegUnit ht]
    have hprod_pos : 0 < h.symm (projUnit (F x y)) * h.symm (projUnit (F t t)) :=
      unitInterval.coe_pos.mp (mul_pos
        (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hu_pos))
        (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr
          (by rw [hFt_eq]; exact IsStrictPositiveSurvival.zero_lt_unitOf hH ht))))
    rw [coe_survivalOrderIso_of_pos H hH hprod_pos]
    congr 1
    have hcoe : ((h.symm (projUnit (F x y)) * h.symm (projUnit (F t t)) : unitInterval) : ℝ) =
        (h.symm (projUnit (F x y)) : ℝ) * Real.exp (-t) := by
      rw [hsymm_t]; simp [coe_expNegUnit ht]
    rw [hcoe, Real.log_mul
        (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hu_pos)).ne'
        (Real.exp_pos _).ne',
      Real.log_exp]
    have hinv : -Real.log ((h.symm (projUnit (F x y)) : ℝ)) =
        survivalInv H hH (projUnit (F x y)) :=
      neg_log_coe_survivalOrderIso_symm H hH hu_pos
    linarith
  · rintro ⟨h, hps⟩
    have hc_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < projUnit (F t t) := by
      intro t ht
      rw [← unitInterval.coe_pos,
        coe_projUnit_of_mem (hF.pos ht ht).le (hF.le_one_of_nonneg ht ht)]
      exact hF.pos ht ht
    let d : ℝ → unitInterval ≃o unitInterval := fun t ↦
      if ht : 0 ≤ t then scaleDistortion h (projUnit (F t t)) (hc_pos ht)
      else OrderIso.refl unitInterval
    refine ⟨d, ?_, fun {t x y} ht hx hy ↦ ?_⟩
    · dsimp only [d]
      rw [dite_eq_left le_rfl]
      ext u
      have hF00 : projUnit (F 0 0) = 1 := by
        ext; rw [hF.zero_zero, projUnit_one, Set.Icc.coe_one]
      change (h (h.symm (projUnit (F 0 0)) * h.symm u) : ℝ) / (projUnit (F 0 0) : ℝ) = (u : ℝ)
      rw [hF00, Set.Icc.coe_one, div_one, unitInterval.orderIso_map_one, one_mul,
        h.apply_symm_apply]
    · have hps_val := congrArg Subtype.val (hps hx hy ht)
      rw [coe_projUnit_of_mem (hF.pos (add_nonneg hx ht) (add_nonneg hy ht)).le
          (hF.le_one_of_nonneg (add_nonneg hx ht) (add_nonneg hy ht)),
        unitPseudoProd_comm, unitPseudoProd_eq_apply_mul] at hps_val
      dsimp only [d]
      rw [weakBivariateResidualSurvival_def, dite_eq_left ht, hps_val]
      change _ = (h (h.symm (projUnit (F t t)) * h.symm (projUnit (F x y))) : ℝ) /
        (projUnit (F t t) : ℝ)
      rw [coe_projUnit_of_mem (hF.pos ht ht).le (hF.le_one_of_nonneg ht ht)]

/-- Normalized time-distortion formula (`\label{d}`, line 289): when `F` satisfies
`SatisfiesGenWeakMO F d`, setting `H(x) = F(x, x)` and `h = survivalOrderIso H hH` yields
`d_t(u) = h(e^{-t} h⁻¹(u)) / h(e^{-t}) = H(t + H⁻¹(u)) / H(t)` for all `t ≥ 0` and `u ∈ (0, 1]`. -/
theorem genWeakMO_normalized_distortion {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {d : ℝ → unitInterval ≃o unitInterval} (hd : SatisfiesGenWeakMO F d)
    {t : ℝ} (ht : 0 ≤ t) {u : unitInterval} (hu : 0 < u) :
    let H : ℝ → ℝ := fun x ↦ F x x
    let hH : IsStrictPositiveSurvival H := hF.diag_survival
    let h : unitInterval ≃o unitInterval := survivalOrderIso H hH
    (d t u : ℝ) = (timeDistortion h t (h.symm u) : ℝ) ∧
      (d t u : ℝ) = H (t + survivalInv H hH u) / H t := by
  intro H hH h
  have hkam : SatisfiesGenKaminsky H d := by
    refine ⟨hd.1, fun {s x} hs hx ↦ ?_⟩
    have h1 := hd.2 hs hx hx
    simpa [weakBivariateResidualSurvival_def, univariateResidualSurvival_def, H] using h1
  have hdt := genKaminsky_distortion_unique hH hkam ht hu
  refine ⟨?_, hdt⟩
  rw [hdt, timeDistortion_survivalOrderIso_symm H hH ht u, ite_eq_left hu]

/-- **Remark 3.3** (`\label{conditional_PLMP}`, `\label{MO_weak_distorted}`):
when `F` satisfies `SatisfiesGenWeakMO F d`, let `H(x) = F(x, x)`, `h = survivalOrderIso H hH`,
and `G(x, y) = (h.symm (projUnit (F x y)) : ℝ)`. Then `G` satisfies the classical weak
lack-of-memory property `SatisfiesWeakLmp G`, and for all `t, x, y ≥ 0`,
`weakBivariateResidualSurvival F t x y = (timeDistortion h t (projUnit (G x y)) : ℝ)`. -/
theorem weakResidualSurvival_eq_timeDistortion {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F)
    {d : ℝ → unitInterval ≃o unitInterval} (hd : SatisfiesGenWeakMO F d) :
    let H : ℝ → ℝ := fun x ↦ F x x
    let hH : IsStrictPositiveSurvival H := hF.diag_survival
    let h : unitInterval ≃o unitInterval := survivalOrderIso H hH
    let G : ℝ → ℝ → ℝ := fun x y ↦ (h.symm (projUnit (F x y)) : ℝ)
    SatisfiesWeakLmp G ∧
      ∀ ⦃t x y : ℝ⦄, 0 ≤ t → 0 ≤ x → 0 ≤ y →
        weakBivariateResidualSurvival F t x y = (timeDistortion h t (projUnit (G x y)) : ℝ) := by
  intro H hH h G
  have hG_unit : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
      projUnit (G x y) = h.symm (projUnit (F x y)) := by
    intro x y _ _
    ext
    exact coe_projUnit_of_mem (h.symm _).2.1 (h.symm _).2.2
  have hG_diag : ∀ ⦃t : ℝ⦄, 0 ≤ t → G t t = Real.exp (-t) := by
    intro t ht
    dsimp only [G, h]
    rw [show F t t = H t from rfl, IsStrictPositiveSurvival.projUnit_eq_unitOf hH ht,
      coe_survivalOrderIso_symm_of_pos H hH (IsStrictPositiveSurvival.zero_lt_unitOf hH ht),
      survivalInv_unitOf H hH ht]
  have hres : ∀ ⦃t x y : ℝ⦄, 0 ≤ t → 0 ≤ x → 0 ≤ y →
      weakBivariateResidualSurvival F t x y = (timeDistortion h t (projUnit (G x y)) : ℝ) := by
    intro t x y ht hx hy
    have hu_pos : 0 < projUnit (F x y) := by
      rw [← unitInterval.coe_pos,
        coe_projUnit_of_mem (hF.pos hx hy).le (hF.le_one_of_nonneg hx hy)]
      exact hF.pos hx hy
    rw [hd.2 ht hx hy, (genWeakMO_normalized_distortion hF hd ht hu_pos).1, hG_unit hx hy]
  refine ⟨?_, hres⟩
  rw [satisfiesWeakLmp_iff]
  intro x y t hx hy ht
  have hr := hres ht hx hy
  rw [weakBivariateResidualSurvival_def, coe_timeDistortion h t (projUnit (G x y)),
    coe_survivalOrderIso_expNegUnit H hH ht, show H t = F t t from rfl] at hr
  have hFt_ne : F t t ≠ 0 := (hF.pos ht ht).ne'
  have hF_add : F (x + t) (y + t) = (h (expNegUnit t * projUnit (G x y)) : ℝ) :=
    (div_left_inj₀ hFt_ne).mp hr
  have hunit_eq : projUnit (F (x + t) (y + t)) = h (expNegUnit t * projUnit (G x y)) := by
    ext
    rw [coe_projUnit_of_mem (hF.pos (add_nonneg hx ht) (add_nonneg hy ht)).le
        (hF.le_one_of_nonneg (add_nonneg hx ht) (add_nonneg hy ht)),
      hF_add]
  have hG_eq := congrArg Subtype.val (congrArg h.symm hunit_eq)
  rw [h.symm_apply_apply] at hG_eq
  change G (x + t) (y + t) = (expNegUnit t : ℝ) * (projUnit (G x y) : ℝ) at hG_eq
  rw [hG_eq, coe_expNegUnit ht, hG_diag ht,
    coe_projUnit_of_mem (h.symm _).2.1 (h.symm _).2.2, mul_comm]

/-! ### 4. Generator Power Invariance and Non-Degenerate Strong-MO Witness -/

/-- Power-rescaling invariance of the pseudo-product (`main.tex`, line 148):
replacing `h` by `h_β(x) = h(x^β)` (`β > 0`) leaves `unitPseudoProd` unchanged. -/
theorem unitPseudoProd_rpowOrderIso (h : unitInterval ≃o unitInterval) {β : ℝ} (hβ : 0 < β)
    (a b : unitInterval) :
    unitPseudoProd ((unitInterval.rpowOrderIso β hβ).trans h) a b = unitPseudoProd h a b :=
  unitPseudoProd_comp_rpowOrderIso h β hβ a b

/-- Generator power invariance for the strong bivariate pseudo-product lack-of-memory equation
(`\label{Strong Pseudo Equation}`, `main.tex`, line 197): `F` satisfies
`SatisfiesStrongPseudo F h_β` if and only if it satisfies `SatisfiesStrongPseudo F h`. -/
theorem satisfiesStrongPseudo_rpowOrderIso {F : ℝ → ℝ → ℝ} {h : unitInterval ≃o unitInterval}
    {β : ℝ} (hβ : 0 < β) :
    SatisfiesStrongPseudo F ((unitInterval.rpowOrderIso β hβ).trans h) ↔
      SatisfiesStrongPseudo F h := by
  simp only [SatisfiesStrongPseudo, unitPseudoProd_rpowOrderIso h hβ]

/-- Generator power invariance for the weak bivariate pseudo-product lack-of-memory equation
(`\label{Weak Pseudo Equation}`, `main.tex`, line 197): `F` satisfies
`SatisfiesWeakPseudo F h_β` if and only if it satisfies `SatisfiesWeakPseudo F h`. -/
theorem satisfiesWeakPseudo_rpowOrderIso {F : ℝ → ℝ → ℝ} {h : unitInterval ≃o unitInterval}
    {β : ℝ} (hβ : 0 < β) :
    SatisfiesWeakPseudo F ((unitInterval.rpowOrderIso β hβ).trans h) ↔
      SatisfiesWeakPseudo F h := by
  simp only [SatisfiesWeakPseudo, unitPseudoProd_rpowOrderIso h hβ]

/-- Non-degenerate joint-hypothesis witness for Proposition 3.1 (`SatisfiesGenStrongMO`),
instantiated by the independent exponential survival function `F(x, y) = exp(-(x + y))` (`a = 1`,
`H(x) = exp(-x)`) and the identity time distortion `d_{s,t} = id`. -/
theorem expStrongMO_witness_satisfiesGenStrongMO :
    ∃ (F : ℝ → ℝ → ℝ) (d : ℝ → ℝ → unitInterval ≃o unitInterval),
      IsStrictBivariateSurvival F ∧ SatisfiesGenStrongMO F d := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-(x + y))
  let H : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let d : ℝ → ℝ → unitInterval ≃o unitInterval := fun _ _ ↦ OrderIso.refl unitInterval
  have hF : IsStrictBivariateSurvival F := by
    refine
      { continuousOn :=
          (Real.continuous_exp.comp (continuous_fst.add continuous_snd).neg).continuousOn
        zero_zero := by simp [F]
        pos := fun _ _ _ _ ↦ Real.exp_pos _
        strictAnti_left := fun y _ x₁ _ x₂ _ hlt ↦ Real.exp_lt_exp.mpr (by linarith)
        strictAnti_right := fun x _ y₁ _ y₂ _ hlt ↦ Real.exp_lt_exp.mpr (by linarith)
        tendsto_left := fun y _ ↦ ?_
        tendsto_right := fun x _ ↦ ?_
        rectVol_nonneg := fun x₁ x₂ y₁ y₂ hx₁ hx₁₂ hy₁ hy₁₂ ↦ ?_ }
    · have hlim : Tendsto (fun x : ℝ ↦ -(x + y)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := y)))
      exact Real.tendsto_exp_atBot.comp hlim
    · have hlim : Tendsto (fun y : ℝ ↦ -(x + y)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_const_nhds (x := x)).add_atTop tendsto_id)
      exact Real.tendsto_exp_atBot.comp hlim
    · dsimp only [F]
      have hfac :
          Real.exp (-(x₂ + y₂)) - Real.exp (-(x₂ + y₁)) - Real.exp (-(x₁ + y₂)) +
            Real.exp (-(x₁ + y₁)) =
          (Real.exp (-x₁) - Real.exp (-x₂)) * (Real.exp (-y₁) - Real.exp (-y₂)) := by
        have e11 : Real.exp (-(x₁ + y₁)) = Real.exp (-x₁) * Real.exp (-y₁) := by
          rw [← Real.exp_add]; ring_nf
        have e12 : Real.exp (-(x₁ + y₂)) = Real.exp (-x₁) * Real.exp (-y₂) := by
          rw [← Real.exp_add]; ring_nf
        have e21 : Real.exp (-(x₂ + y₁)) = Real.exp (-x₂) * Real.exp (-y₁) := by
          rw [← Real.exp_add]; ring_nf
        have e22 : Real.exp (-(x₂ + y₂)) = Real.exp (-x₂) * Real.exp (-y₂) := by
          rw [← Real.exp_add]; ring_nf
        rw [e11, e12, e21, e22]
        ring
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hH : IsStrictPositiveSurvival H := by
    simpa [F, H] using hF.fst_survival
  have hH_conv : ConvexOn ℝ (Set.Ici 0) H := by
    refine convexOn_Ici_of_midpoint hH.continuousOn fun {u δ} _ _ ↦ ?_
    dsimp only [H]
    have e1 : Real.exp (-(u + δ)) = Real.exp (-u) * Real.exp (-δ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(u + 2 * δ)) = Real.exp (-u) * (Real.exp (-δ) * Real.exp (-δ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1, e2]
    nlinarith [sq_nonneg (Real.exp (-δ) - 1), Real.exp_pos (-u)]
  refine ⟨F, d, hF, (satisfiesGenStrongMO_iff hF d).mpr ⟨H, hH, 1, hH_conv, zero_lt_one, ?_, ?_⟩⟩
  · intro x y _ _
    simp [F, H]
  · intro s t _ _ u hu
    dsimp only [d, H]
    have hsplit : Real.exp (-(s + t * 1 + survivalInv H hH u)) =
        Real.exp (-(s + t * 1)) * Real.exp (-survivalInv H hH u) := by
      rw [← Real.exp_add]; ring_nf
    have hinv : Real.exp (-survivalInv H hH u) = (u : ℝ) := apply_survivalInv H hH hu
    rw [hsplit, hinv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    rfl

end Papers.arxiv_2508_05079
