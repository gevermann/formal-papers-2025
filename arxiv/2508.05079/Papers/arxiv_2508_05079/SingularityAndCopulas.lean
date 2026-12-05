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

public import «Papers».arxiv_2508_05079.MulinacciFamilies

/-!
# Diagonal Singularity Mass and Time-Dependent Distorted Copulas (Section 5)

This module formalizes the diagonal singularity-mass formulas (`\label{sing}`, lines 186–191) and
the time-dependent dependence structure dynamics of Section 5 (`\label{Dependence}`, lines 472–490)
of Mulinacci and Ricci (2025), *Kaminsky Type Functional Equations and Bivariate Residual Lifetimes
Distributions* (`arXiv:2508.05079`):

* **Diagonal singularity mass (`\label{sing}`, lines 187, 191, 477)**: `singularityMass`,
  `diagSingularitySurvival`, and time-dependent `residualDiagSingularitySurvival`
  `S_t(x) = P(X = Y) * h_t(e^{-x})` with invariance `S_t(0) = P(X = Y)` at `x = 0`.
* **Time-dependent distorted copulas (`\label{t_cop}`, `\label{c_cop}`, `\label{copula_G}`)**:
  `timeDependentCopulaFun`, `survivalCopulaFunOfSurvival`, and equivalence between
  `d_t`-distortion of `C` and `h_t`-distortion of `C_G`.
* **Measure-level diagonal singularity survival (`\label{sing}`, lines 187, 191, 477)**:
  `measureReal_diag_gt_eq_diagSingularitySurvival`, `measureReal_diag_eq_singularityMass`,
  `measureReal_cond_diag_gt_eq`, `measureReal_cond_diag_gt_eq_residualDiagSingularitySurvival`,
  `measureReal_cond_diag_invariant`, and `exists_measure_diagSingularity_witness`.
* **Genuine `Copula` distortion theorems (`\label{t_cop}`, `\label{c_cop}`, `\label{copula_G}`)**:
  `timeDependentCopula`, `coe_timeDependentCopula`, `timeDependentCopula_eq_survivalCopula`,
  `survivalCopula_eq_distortFun`, `survivalCopula_weakBivariateResidualSurvival`, and
  `survivalCopula_weakBivariateResidualSurvival_eq_timeDistortion`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Diagonal Singularity Mass and Time-Dependent Survival Along `x = y` -/

/-- Diagonal singularity mass `\mathbb{P}(X = Y) = (g_1(0) + g_2(0)) / \lambda - 1`
(`\label{sing}`, lines 74, 187). -/
def singularityMass (g₁₀ g₂₀ lam : ℝ) : ℝ :=
  (g₁₀ + g₂₀) / lam - 1

/-- Definitional unfolding of `singularityMass`. -/
theorem singularityMass_def (g₁₀ g₂₀ lam : ℝ) :
    singularityMass g₁₀ g₂₀ lam = (g₁₀ + g₂₀) / lam - 1 := (rfl)

/-- Identification of `mulinacciGenSingularityMass` with `singularityMass` at `-S_i'(0)`
(line 567). -/
theorem mulinacciGenSingularityMass_eq_singularityMass {α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hα : α ≠ 0) (hlam : lam ≠ 0) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) :
    mulinacciGenSingularityMass α γ₁ γ₂ α₁ α₂ lam =
      singularityMass (-deriv (mulinacciMarginal α γ₁ α₁) 0)
        (-deriv (mulinacciMarginal α γ₂ α₂) 0) lam :=
  (mulinacciGenSingularityMass_eq_density_formula hα hlam hα₁0 hα₁1 hα₂0 hα₂1).symm

/-- Diagonal singularity survival `S(x) = \mathbb{P}(X = Y > x) = S(0) \cdot h(e^{-\lambda x})`
(`\label{sing}`, line 191). -/
def diagSingularitySurvival (h : unitInterval ≃o unitInterval) (p0 lam x : ℝ) : ℝ :=
  p0 * (h (expNegUnit (lam * x)) : ℝ)

/-- Definitional unfolding of `diagSingularitySurvival`. -/
theorem diagSingularitySurvival_def (h : unitInterval ≃o unitInterval) (p0 lam x : ℝ) :
    diagSingularitySurvival h p0 lam x = p0 * (h (expNegUnit (lam * x)) : ℝ) := (rfl)

/-- At `x = 0`, `diagSingularitySurvival h p0 lam 0 = p0`. -/
@[simp]
theorem diagSingularitySurvival_zero (h : unitInterval ≃o unitInterval) (p0 lam : ℝ) :
    diagSingularitySurvival h p0 lam 0 = p0 := by
  simp [diagSingularitySurvival_def]

/-- Time-dependent diagonal singularity survival `S_t(x) = \mathbb{P}(X = Y) \cdot h_t(e^{-x})`
(`\label{Dependence}`, line 477). -/
def residualDiagSingularitySurvival (h : unitInterval ≃o unitInterval) (p0 t x : ℝ) : ℝ :=
  p0 * (timeDistortion h t (expNegUnit x) : ℝ)

/-- Definitional unfolding of `residualDiagSingularitySurvival`. -/
theorem residualDiagSingularitySurvival_def (h : unitInterval ≃o unitInterval) (p0 t x : ℝ) :
    residualDiagSingularitySurvival h p0 t x =
      p0 * (timeDistortion h t (expNegUnit x) : ℝ) := (rfl)

/-- **Singularity mass invariance** at `x = 0` (line 477): `S_t(0) = \mathbb{P}(X = Y)`
for all `t`. -/
@[simp]
theorem residualDiagSingularitySurvival_zero (h : unitInterval ≃o unitInterval) (p0 t : ℝ) :
    residualDiagSingularitySurvival h p0 t 0 = p0 := by
  simp [residualDiagSingularitySurvival_def]

/-- At `t = 0`, `residualDiagSingularitySurvival` matches `diagSingularitySurvival` at `λ = 1`. -/
@[simp]
theorem residualDiagSingularitySurvival_zero_time (h : unitInterval ≃o unitInterval) (p0 x : ℝ) :
    residualDiagSingularitySurvival h p0 0 x = diagSingularitySurvival h p0 1 x := by
  simp [residualDiagSingularitySurvival_def, diagSingularitySurvival_def]

/-- Conditional diagonal identity `S(x + t) / h(e^{-t}) = S_t(x)` for `t, x ≥ 0` (line 477). -/
theorem diagSingularitySurvival_div_eq_residual (h : unitInterval ≃o unitInterval) (p0 : ℝ)
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    diagSingularitySurvival h p0 1 (x + t) / (h (expNegUnit t) : ℝ) =
      residualDiagSingularitySurvival h p0 t x := by
  have hexp : expNegUnit (1 * (x + t)) = expNegUnit t * expNegUnit x := by
    ext
    simp only [one_mul, coe_expNegUnit (add_nonneg hx ht), Set.Icc.coe_mul,
      coe_expNegUnit ht, coe_expNegUnit hx, ← Real.exp_add]
    congr 1; ring
  rw [diagSingularitySurvival_def, residualDiagSingularitySurvival_def, hexp,
    coe_timeDistortion, mul_div_assoc]

/-! ### 2. Time-Dependent Distorted Copulas (`\label{t_cop}`, `\label{c_cop}`) -/

/-- Time-dependent distorted copula function `C_t(u, v) = d_t(C(d_t^{-1}(u), d_t^{-1}(v)))`
(`\label{t_cop}`, line 481). -/
def timeDependentCopulaFun (d : ℝ → unitInterval ≃o unitInterval) (C : Copula)
    (t : ℝ) (u v : unitInterval) : unitInterval :=
  Copula.distortFun (d t) C u v

/-- Definitional unfolding of `timeDependentCopulaFun`. -/
theorem timeDependentCopulaFun_def (d : ℝ → unitInterval ≃o unitInterval) (C : Copula)
    (t : ℝ) (u v : unitInterval) :
    timeDependentCopulaFun d C t u v = Copula.distortFun (d t) C u v := (rfl)

/-- Pointwise coercion of `timeDependentCopulaFun`. -/
@[simp]
theorem coe_timeDependentCopulaFun (d : ℝ → unitInterval ≃o unitInterval) (C : Copula)
    (t : ℝ) (u v : unitInterval) :
    (timeDependentCopulaFun d C t u v : ℝ) =
      (Copula.distortFun (d t) C u v : ℝ) := (rfl)

/-- At `t = 0`, `timeDependentCopulaFun d C 0 = C` when `d 0 = id`. -/
theorem timeDependentCopulaFun_zero {d : ℝ → unitInterval ≃o unitInterval}
    (hd0 : d 0 = OrderIso.refl unitInterval) (C : Copula) (u v : unitInterval) :
    (timeDependentCopulaFun d C 0 u v : ℝ) = C u v := by
  simp [timeDependentCopulaFun_def, Copula.coe_distortFun, hd0]

/-- Survival copula evaluation `C_G(w_1, w_2) = \bar G(\bar G_1^{-1}(w_1), \bar G_2^{-1}(w_2))`
on `(0, 1]^2` (`\label{copula_G}`, line 488). -/
def survivalCopulaFunOfSurvival (G : ℝ → ℝ → ℝ) (G₁ G₂ : ℝ → ℝ)
    (hG₁ : IsStrictPositiveSurvival G₁) (hG₂ : IsStrictPositiveSurvival G₂)
    (w₁ w₂ : unitInterval) : ℝ :=
  if 0 < w₁ ∧ 0 < w₂ then G (survivalInv G₁ hG₁ w₁) (survivalInv G₂ hG₂ w₂) else 0

/-- Definitional unfolding of `survivalCopulaFunOfSurvival`. -/
theorem survivalCopulaFunOfSurvival_def (G : ℝ → ℝ → ℝ) (G₁ G₂ : ℝ → ℝ)
    (hG₁ : IsStrictPositiveSurvival G₁) (hG₂ : IsStrictPositiveSurvival G₂)
    (w₁ w₂ : unitInterval) :
    survivalCopulaFunOfSurvival G G₁ G₂ hG₁ hG₂ w₁ w₂ =
      if 0 < w₁ ∧ 0 < w₂ then G (survivalInv G₁ hG₁ w₁) (survivalInv G₂ hG₂ w₂) else 0 := (rfl)

private lemma survivalInv_distorted_eq {G F : ℝ → ℝ} (hG : IsStrictPositiveSurvival G)
    (hF : IsStrictPositiveSurvival F) (h : unitInterval ≃o unitInterval)
    (hFG : ∀ ⦃z : ℝ⦄, 0 ≤ z → F z = (h (projUnit (G z)) : ℝ))
    {u : unitInterval} (hu : 0 < u) :
    survivalInv F hF u = survivalInv G hG (h.symm u) := by
  let x : ℝ := survivalInv G hG (h.symm u)
  have hx : 0 ≤ x := survivalInv_nonneg G hG (h.symm u)
  have hsu : 0 < h.symm u := (unitInterval.orderIso_pos_iff h.symm).mpr hu
  have hproj : projUnit (G x) = h.symm u := by
    ext; rw [apply_survivalInv G hG hsu, coe_projUnit_of_mem (h.symm u).2.1 (h.symm u).2.2]
  have hFx : F x = (u : ℝ) := by rw [hFG hx, hproj, h.apply_symm_apply]
  exact hF.strictAntiOn.injOn (Set.mem_Ici.mpr (survivalInv_nonneg F hF u))
    (Set.mem_Ici.mpr hx) ((apply_survivalInv F hF hu).trans hFx.symm)

/-- Copula distortion identity (`\label{copula_G}`, line 488): if `F = h ∘ G` with marginals
`F_i = h ∘ G_i`, then `C_F(u, v) = h(C_G(h⁻¹(u), h⁻¹(v)))` on `(0, 1]^2`. -/
theorem survivalCopulaFunOfSurvival_distorted {G F : ℝ → ℝ → ℝ} {G₁ G₂ F₁ F₂ : ℝ → ℝ}
    (hG₁ : IsStrictPositiveSurvival G₁) (hG₂ : IsStrictPositiveSurvival G₂)
    (hF₁ : IsStrictPositiveSurvival F₁) (hF₂ : IsStrictPositiveSurvival F₂)
    (h : unitInterval ≃o unitInterval) (C_G : Copula)
    (hFG : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → F x y = (h (projUnit (G x y)) : ℝ))
    (hFG₁ : ∀ ⦃x : ℝ⦄, 0 ≤ x → F₁ x = (h (projUnit (G₁ x)) : ℝ))
    (hFG₂ : ∀ ⦃y : ℝ⦄, 0 ≤ y → F₂ y = (h (projUnit (G₂ y)) : ℝ))
    (hCG : ∀ ⦃w₁ w₂ : unitInterval⦄, 0 < w₁ → 0 < w₂ →
      C_G w₁ w₂ = survivalCopulaFunOfSurvival G G₁ G₂ hG₁ hG₂ w₁ w₂)
    {u v : unitInterval} (hu : 0 < u) (hv : 0 < v) :
    survivalCopulaFunOfSurvival F F₁ F₂ hF₁ hF₂ u v =
      (Copula.distortFun h C_G u v : ℝ) := by
  have hsu : 0 < h.symm u := (unitInterval.orderIso_pos_iff h.symm).mpr hu
  have hsv : 0 < h.symm v := (unitInterval.orderIso_pos_iff h.symm).mpr hv
  rw [survivalCopulaFunOfSurvival_def, ite_eq_left ⟨hu, hv⟩,
    survivalInv_distorted_eq hG₁ hF₁ h hFG₁ hu, survivalInv_distorted_eq hG₂ hF₂ h hFG₂ hv,
    hFG (survivalInv_nonneg G₁ hG₁ _) (survivalInv_nonneg G₂ hG₂ _), Copula.coe_distortFun]
  have hval : G (survivalInv G₁ hG₁ (h.symm u)) (survivalInv G₂ hG₂ (h.symm v)) =
      C_G (h.symm u) (h.symm v) := by
    rw [hCG hsu hsv, survivalCopulaFunOfSurvival_def, ite_eq_left ⟨hsu, hsv⟩]
  have hsub : projUnit (G (survivalInv G₁ hG₁ (h.symm u)) (survivalInv G₂ hG₂ (h.symm v))) =
      ⟨C_G (h.symm u) (h.symm v), C_G.nonneg _ _, C_G.le_one _ _⟩ :=
    Subtype.ext ((congrArg (fun z : ℝ ↦ (projUnit z : ℝ)) hval).trans
      (coe_projUnit_of_mem (C_G.nonneg _ _) (C_G.le_one _ _)))
  rw [hsub]

/-- Equivalence between `d_t`-distortion of `C` (`\label{t_cop}`, line 481) and `h_t`-distortion
of `C_{\bar G}` (`\label{c_cop}`, line 486). -/
theorem timeDependentCopulaFun_eq_timeDistortion
    {d : ℝ → unitInterval ≃o unitInterval} {h : unitInterval ≃o unitInterval}
    {C C_G : Copula} {t : ℝ}
    (hC : ∀ a b : unitInterval, (C a b : ℝ) = (Copula.distortFun h C_G a b : ℝ))
    (hd : d t = h.symm.trans (timeDistortion h t)) (u v : unitInterval) :
    timeDependentCopulaFun d C t u v =
      Copula.distortFun (timeDistortion h t) C_G u v := by
  ext
  rw [coe_timeDependentCopulaFun, Copula.coe_distortFun, hd, OrderIso.trans_apply,
    Copula.coe_distortFun]
  have hsymm_u : h.symm ((h.symm.trans (timeDistortion h t)).symm u) =
      (timeDistortion h t).symm u := by
    rw [OrderIso.symm_trans_apply, OrderIso.symm_symm, h.symm_apply_apply]
  have hsymm_v : h.symm ((h.symm.trans (timeDistortion h t)).symm v) =
      (timeDistortion h t).symm v := by
    rw [OrderIso.symm_trans_apply, OrderIso.symm_symm, h.symm_apply_apply]
  have hval : C ((h.symm.trans (timeDistortion h t)).symm u)
      ((h.symm.trans (timeDistortion h t)).symm v) =
      (h ⟨C_G ((timeDistortion h t).symm u) ((timeDistortion h t).symm v),
        C_G.nonneg _ _, C_G.le_one _ _⟩ : ℝ) :=
    (hC _ _).trans (by rw [Copula.coe_distortFun, hsymm_u, hsymm_v])
  have hsub : (⟨C ((h.symm.trans (timeDistortion h t)).symm u)
      ((h.symm.trans (timeDistortion h t)).symm v),
      C.nonneg _ _, C.le_one _ _⟩ : unitInterval) =
      h ⟨C_G ((timeDistortion h t).symm u) ((timeDistortion h t).symm v),
        C_G.nonneg _ _, C_G.le_one _ _⟩ := Subtype.ext hval
  rw [hsub, h.symm_apply_apply]

/-! ### 3. Measure-Level Diagonal Singularity Survival (`\label{sing}`, `\label{Dependence}`) -/

private lemma projUnit_mono {a b : ℝ} (hab : a ≤ b) : projUnit a ≤ projUnit b := by
  rw [projUnit_def, projUnit_def]
  exact Set.monotone_projIcc zero_le_one hab

private lemma projUnit_exp_neg {z : ℝ} (hz : 0 ≤ z) :
    projUnit (Real.exp (-z)) = expNegUnit z := by
  ext
  simp only [coe_projUnit_of_mem (Real.exp_pos (-z)).le
    (Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)), coe_expNegUnit hz]

private lemma measureReal_Ioc_prod_Ioc (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    π.real (Set.Ioc a b ×ˢ Set.Ioc c d) =
      jointSurvival π a c - jointSurvival π b c - jointSurvival π a d + jointSurvival π b d := by
  have h1 : (Set.Ioi a ×ˢ Set.Ioi c) \ (Set.Ioi a ×ˢ Set.Ioi d) =
      Set.Ioi a ×ˢ Set.Ioc c d := by
    ext ⟨x, y⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hax, hcy⟩, hnad⟩ ↦ ⟨hax, hcy, not_lt.mp fun hdy ↦ hnad ⟨hax, hdy⟩⟩,
      fun ⟨hax, hcy, hyd⟩ ↦ ⟨⟨hax, hcy⟩, fun ⟨_, hdy⟩ ↦ hyd.not_gt hdy⟩⟩
  have h2 : (Set.Ioi b ×ˢ Set.Ioi c) \ (Set.Ioi b ×ˢ Set.Ioi d) =
      Set.Ioi b ×ˢ Set.Ioc c d := by
    ext ⟨x, y⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hbx, hcy⟩, hnbd⟩ ↦ ⟨hbx, hcy, not_lt.mp fun hdy ↦ hnbd ⟨hbx, hdy⟩⟩,
      fun ⟨hbx, hcy, hyd⟩ ↦ ⟨⟨hbx, hcy⟩, fun ⟨_, hdy⟩ ↦ hyd.not_gt hdy⟩⟩
  have h3 : (Set.Ioi a ×ˢ Set.Ioc c d) \ (Set.Ioi b ×ˢ Set.Ioc c d) =
      Set.Ioc a b ×ˢ Set.Ioc c d := by
    ext ⟨x, y⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hax, hcy, hyd⟩, hnbc⟩ ↦
        ⟨⟨hax, not_lt.mp fun hbx ↦ hnbc ⟨hbx, hcy, hyd⟩⟩, hcy, hyd⟩,
      fun ⟨⟨hax, hxb⟩, hcy, hyd⟩ ↦ ⟨⟨hax, hcy, hyd⟩, fun ⟨hbx, _⟩ ↦ hxb.not_gt hbx⟩⟩
  have hm1 : π.real (Set.Ioi a ×ˢ Set.Ioc c d) =
      jointSurvival π a c - jointSurvival π a d := by
    rw [← h1, measureReal_sdiff (Set.prod_mono_right (Set.Ioi_subset_Ioi hcd))
      (measurableSet_Ioi.prod measurableSet_Ioi), jointSurvival_def, jointSurvival_def]
  have hm2 : π.real (Set.Ioi b ×ˢ Set.Ioc c d) =
      jointSurvival π b c - jointSurvival π b d := by
    rw [← h2, measureReal_sdiff (Set.prod_mono_right (Set.Ioi_subset_Ioi hcd))
      (measurableSet_Ioi.prod measurableSet_Ioi), jointSurvival_def, jointSurvival_def]
  have hm3 : π.real (Set.Ioc a b ×ˢ Set.Ioc c d) =
      π.real (Set.Ioi a ×ˢ Set.Ioc c d) - π.real (Set.Ioi b ×ˢ Set.Ioc c d) := by
    rw [← h3, measureReal_sdiff (Set.prod_mono_left (Set.Ioi_subset_Ioi hab))
      (measurableSet_Ioi.prod measurableSet_Ioc)]
  linarith

private def dyadicGrid (x M : ℝ) (n k : ℕ) : ℝ :=
  x + (k : ℝ) * ((M - x) / (2 ^ n : ℝ))

private lemma dyadicGrid_zero (x M : ℝ) (n : ℕ) : dyadicGrid x M n 0 = x := by
  simp [dyadicGrid]

private lemma dyadicGrid_two_pow (x M : ℝ) (n : ℕ) : dyadicGrid x M n (2 ^ n) = M := by
  simp only [dyadicGrid, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2]
  ring

private lemma dyadicGrid_succ_double (x M : ℝ) (n k : ℕ) :
    dyadicGrid x M (n + 1) (2 * k) = dyadicGrid x M n k := by
  simp only [dyadicGrid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

private lemma dyadicGrid_strictMono {x M : ℝ} (hxM : x < M) (n : ℕ) :
    StrictMono (dyadicGrid x M n) := by
  intro a b hab
  simp only [dyadicGrid]
  have hstep : 0 < (M - x) / (2 ^ n : ℝ) :=
    div_pos (sub_pos.mpr hxM) (by positivity)
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hstep) x

private def dyadicDiagApprox (x M : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k ∈ Finset.range (2 ^ n),
    Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)) ×ˢ
      Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1))

private lemma measurableSet_dyadicDiagApprox (x M : ℝ) (n : ℕ) :
    MeasurableSet (dyadicDiagApprox x M n) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc

private lemma measureReal_dyadicDiagApprox (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {x M : ℝ} (hxM : x < M) (n : ℕ) :
    π.real (dyadicDiagApprox x M n) =
      ∑ k ∈ Finset.range (2 ^ n),
        π.real (Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)) ×ˢ
          Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1))) := by
  refine measureReal_biUnion_finset ?_ fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, _⟩ ⟨⟨hv1, hv2⟩, _⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : dyadicGrid x M n (k₁ + 1) ≤ dyadicGrid x M n k₂ :=
      (dyadicGrid_strictMono hxM n).monotone (Nat.succ_le_of_lt hlt)
    linarith
  · have hle : dyadicGrid x M n (k₂ + 1) ≤ dyadicGrid x M n k₁ :=
      (dyadicGrid_strictMono hxM n).monotone (Nat.succ_le_of_lt hlt)
    linarith

private lemma antitone_dyadicDiagApprox {x M : ℝ} (hxM : x < M) :
    Antitone (dyadicDiagApprox x M) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  intro p hp
  simp only [dyadicDiagApprox, Set.mem_iUnion, Finset.mem_range, exists_prop] at hp ⊢
  obtain ⟨j, hj, hp1, hp2⟩ := hp
  refine ⟨j / 2, Nat.div_lt_of_lt_mul (by rwa [← pow_succ']), ?_, ?_⟩
  · have hlo : dyadicGrid x M n (j / 2) ≤ dyadicGrid x M (n + 1) j := by
      rw [← dyadicGrid_succ_double x M n (j / 2)]
      exact (dyadicGrid_strictMono hxM (n + 1)).monotone (Nat.mul_div_le j 2)
    have hhi : dyadicGrid x M (n + 1) (j + 1) ≤ dyadicGrid x M n (j / 2 + 1) := by
      rw [← dyadicGrid_succ_double x M n (j / 2 + 1)]
      exact (dyadicGrid_strictMono hxM (n + 1)).monotone (by omega)
    exact ⟨hlo.trans_lt hp1.1, hp1.2.trans hhi⟩
  · have hlo : dyadicGrid x M n (j / 2) ≤ dyadicGrid x M (n + 1) j := by
      rw [← dyadicGrid_succ_double x M n (j / 2)]
      exact (dyadicGrid_strictMono hxM (n + 1)).monotone (Nat.mul_div_le j 2)
    have hhi : dyadicGrid x M (n + 1) (j + 1) ≤ dyadicGrid x M n (j / 2 + 1) := by
      rw [← dyadicGrid_succ_double x M n (j / 2 + 1)]
      exact (dyadicGrid_strictMono hxM (n + 1)).monotone (by omega)
    exact ⟨hlo.trans_lt hp2.1, hp2.2.trans hhi⟩

private lemma iInter_dyadicDiagApprox {x M : ℝ} :
    (⋂ n : ℕ, dyadicDiagApprox x M n) = {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1 ∧ p.1 ≤ M} := by
  ext ⟨u, v⟩
  simp only [Set.mem_iInter, dyadicDiagApprox, Set.mem_iUnion, Finset.mem_range,
    Set.mem_prod, Set.mem_Ioc, exists_prop, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨k0, hk0, hu0, _⟩ := h 0
    have hk0_eq : k0 = 0 := by simpa using hk0
    subst hk0_eq
    rw [dyadicGrid_zero, show (0 : ℕ) + 1 = 2 ^ 0 by norm_num, dyadicGrid_two_pow] at hu0
    refine ⟨?_, hu0⟩
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((M - x) / ε) one_lt_two
    obtain ⟨k, _, huk, hvk⟩ := h n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiff : dyadicGrid x M n (k + 1) - dyadicGrid x M n k = (M - x) / (2 ^ n : ℝ) := by
      simp only [dyadicGrid, Nat.cast_add, Nat.cast_one]
      ring
    have habs : |u - v| ≤ (M - x) / (2 ^ n : ℝ) := by
      rw [abs_sub_le_iff, ← hdiff]
      constructor <;> linarith [huk.1, huk.2, hvk.1, hvk.2]
    have hlt : (M - x) / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n_pos]
      have h1 : (M - x) / ε < (2 : ℝ) ^ n := by exact_mod_cast hn
      linarith [(div_lt_iff₀ hε).mp h1]
    linarith
  · rintro ⟨rfl, hxu, huM⟩ n
    let A : Finset ℕ := (Finset.range (2 ^ n)).filter (fun k ↦ dyadicGrid x M n k < u)
    have h0A : 0 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by positivity), by rwa [dyadicGrid_zero]⟩
    let k := A.max' ⟨0, h0A⟩
    have hkA : k ∈ A := Finset.max'_mem A ⟨0, h0A⟩
    rw [Finset.mem_filter, Finset.mem_range] at hkA
    refine ⟨k, hkA.1, ⟨hkA.2, ?_⟩, ⟨hkA.2, ?_⟩⟩
    · by_cases hk1 : k + 1 = 2 ^ n
      · rw [hk1, dyadicGrid_two_pow]; exact huM
      · have hk1_lt : k + 1 < 2 ^ n := Nat.lt_of_le_of_ne hkA.1 hk1
        by_contra! hlt
        have hk1A : k + 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hlt⟩
        exact Nat.not_succ_le_self k (Finset.le_max' A (k + 1) hk1A)
    · by_cases hk1 : k + 1 = 2 ^ n
      · rw [hk1, dyadicGrid_two_pow]; exact huM
      · have hk1_lt : k + 1 < 2 ^ n := Nat.lt_of_le_of_ne hkA.1 hk1
        by_contra! hlt
        have hk1A : k + 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hlt⟩
        exact Nat.not_succ_le_self k (Finset.le_max' A (k + 1) hk1A)

private lemma tendsto_measureReal_dyadicDiagApprox (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {x M : ℝ} (hxM : x < M) :
    Tendsto (fun n ↦ π.real (dyadicDiagApprox x M n)) atTop
      (𝓝 (π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1 ∧ p.1 ≤ M})) := by
  have hmeas : ∀ n, NullMeasurableSet (dyadicDiagApprox x M n) π :=
    fun n ↦ (measurableSet_dyadicDiagApprox x M n).nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop hmeas (antitone_dyadicDiagApprox hxM)
    ⟨0, measure_ne_top π _⟩
  rw [iInter_dyadicDiagApprox] at htend
  exact (ENNReal.tendsto_toReal (measure_ne_top π _)).comp htend

private lemma mvt_unitOrderIso_sub (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ ξ ∈ Set.Icc a b,
      (h (projUnit b) : ℝ) - (h (projUnit a) : ℝ) = h' ξ * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by ring⟩
  · have hcont : ContinuousOn (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (Set.Icc a b) :=
      (continuous_subtype_val.comp
        ((unitInterval.continuous_orderIso h).comp continuous_projUnit)).continuousOn
    have hderiv : ∀ z ∈ Set.Ioo a b,
        HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' z) z :=
      fun z hz ↦ hh_deriv z ⟨ha.trans hz.1, hz.2.trans_le hb⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope _ h' hlt hcont hderiv
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ_mem, ?_⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [hξ_eq, div_mul_cancel₀ _ hba]

private lemma tendsto_one_sub_div_nhdsWithin_zero {G : ℝ → ℝ} {g₀ : ℝ}
    (hG0 : G 0 = 1) (hG_deriv : HasDerivWithinAt G (-g₀) (Set.Ici 0) 0) :
    Tendsto (fun δ : ℝ ↦ (1 - G δ) / δ) (𝓝[>] 0) (𝓝 g₀) := by
  have hs : Set.Ici (0 : ℝ) \ {(0 : ℝ)} = Set.Ioi (0 : ℝ) := by
    ext z; simp [lt_iff_le_and_ne, eq_comm]
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hG_deriv).neg
  rw [hs, neg_neg] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := (Set.mem_Ioi.mp hδ).ne'
  simp only [slope_def_field, sub_zero, hG0]
  field_simp [hδ0]
  ring

private lemma tendsto_one_sub_exp_div_nhdsWithin_zero {lam : ℝ} :
    Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-lam * δ)) / δ) (𝓝[>] 0) (𝓝 lam) := by
  have hderiv : HasDerivAt (fun δ : ℝ ↦ Real.exp (-lam * δ)) (-lam) 0 := by
    have hl : HasDerivAt (fun δ : ℝ ↦ -lam * δ) (-lam) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
    simpa using hl.exp
  exact tendsto_one_sub_div_nhdsWithin_zero (by simp) hderiv.hasDerivWithinAt

private lemma tendsto_one_sub_div_one_sub_exp {G : ℝ → ℝ} {g₀ lam : ℝ}
    (hlam : 0 < lam) (hG0 : G 0 = 1) (hG_deriv : HasDerivWithinAt G (-g₀) (Set.Ici 0) 0) :
    Tendsto (fun δ : ℝ ↦ (1 - G δ) / (1 - Real.exp (-lam * δ)))
      (𝓝[>] 0) (𝓝 (g₀ / lam)) := by
  have hnum := tendsto_one_sub_div_nhdsWithin_zero hG0 hG_deriv
  have hden := tendsto_one_sub_exp_div_nhdsWithin_zero (lam := lam)
  refine (hnum.div hden hlam.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := (Set.mem_Ioi.mp hδ).ne'
  exact div_div_div_cancel_right₀ hδ0 (1 - G δ) (1 - Real.exp (-lam * δ))

private lemma dyadic_ratio_bounds
    {d₀ d₁ d₂ c₀ c₁ c₂ u e₀ e₁ e₂ g₁₀ g₂₀ lam m η₁ η₂ ε : ℝ}
    (hm : 0 < m) (hc₀ : m ≤ c₀) (he₀ : 0 < e₀) (hd₀_nn : 0 ≤ d₀)
    (hd₀ : d₀ = c₀ * u * e₀) (hd₁ : d₁ = c₁ * u * e₁) (hd₂ : d₂ = c₂ * u * e₂)
    (huc₁ : |c₁ - c₀| ≤ η₁) (huc₂ : |c₂ - c₀| ≤ η₂)
    (hr₁ : |e₁ / e₀ - g₁₀ / lam| ≤ ε / 4)
    (hr₂ : |e₂ / e₀ - g₂₀ / lam| ≤ ε / 4)
    (hη₁ : (η₁ / m) * (|g₁₀ / lam| + ε / 4) ≤ ε / 4)
    (hη₂ : (η₂ / m) * (|g₂₀ / lam| + ε / 4) ≤ ε / 4) :
    (singularityMass g₁₀ g₂₀ lam - ε) * d₀ ≤ d₁ + d₂ - d₀ ∧
      d₁ + d₂ - d₀ ≤ (singularityMass g₁₀ g₂₀ lam + ε) * d₀ := by
  have hc₀_pos : 0 < c₀ := hm.trans_le hc₀
  let r₁ : ℝ := e₁ / e₀
  let r₂ : ℝ := e₂ / e₀
  let q₁ : ℝ := (c₁ / c₀) * r₁
  let q₂ : ℝ := (c₂ / c₀) * r₂
  have h1 : d₁ = q₁ * d₀ := by
    rw [hd₁, hd₀]
    dsimp only [q₁, r₁]
    calc c₁ * u * e₁
        = c₁ * u * (e₁ * 1) * 1 := by ring
      _ = c₁ * u * (e₁ * (e₀ / e₀)) * (c₀ / c₀) := by rw [div_self he₀.ne', div_self hc₀_pos.ne']
      _ = (c₁ / c₀) * (e₁ / e₀) * (c₀ * u * e₀) := by ring
  have h2 : d₂ = q₂ * d₀ := by
    rw [hd₂, hd₀]
    dsimp only [q₂, r₂]
    calc c₂ * u * e₂
        = c₂ * u * (e₂ * 1) * 1 := by ring
      _ = c₂ * u * (e₂ * (e₀ / e₀)) * (c₀ / c₀) := by rw [div_self he₀.ne', div_self hc₀_pos.ne']
      _ = (c₂ / c₀) * (e₂ / e₀) * (c₀ * u * e₀) := by ring
  have hfac : d₁ + d₂ - d₀ = (q₁ + q₂ - 1) * d₀ := by
    rw [h1, h2]; ring
  have hr₁_abs : |r₁| ≤ |g₁₀ / lam| + ε / 4 := by
    have h := abs_sub_abs_le_abs_sub r₁ (g₁₀ / lam)
    linarith [hr₁]
  have hr₂_abs : |r₂| ≤ |g₂₀ / lam| + ε / 4 := by
    have h := abs_sub_abs_le_abs_sub r₂ (g₂₀ / lam)
    linarith [hr₂]
  have hdiv₁ : |c₁ - c₀| / c₀ ≤ η₁ / m :=
    (div_le_div_of_nonneg_right huc₁ hc₀_pos.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans huc₁) hm hc₀)
  have hdiv₂ : |c₂ - c₀| / c₀ ≤ η₂ / m :=
    (div_le_div_of_nonneg_right huc₂ hc₀_pos.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans huc₂) hm hc₀)
  have hq₁_bound : |q₁ - g₁₀ / lam| ≤ ε / 2 := by
    have hsplit : q₁ - g₁₀ / lam = ((c₁ - c₀) / c₀) * r₁ + (r₁ - g₁₀ / lam) := by
      dsimp only [q₁]; rw [sub_div, div_self hc₀_pos.ne']; ring
    have htri : |q₁ - g₁₀ / lam| ≤ |((c₁ - c₀) / c₀) * r₁| + |r₁ - g₁₀ / lam| := by
      rw [hsplit]; exact abs_add_le _ _
    have hmul : |((c₁ - c₀) / c₀) * r₁| ≤ (η₁ / m) * (|g₁₀ / lam| + ε / 4) := by
      rw [abs_mul, abs_div, abs_of_pos hc₀_pos]
      exact mul_le_mul hdiv₁ hr₁_abs (abs_nonneg _)
        (div_nonneg ((abs_nonneg _).trans huc₁) hm.le)
    linarith
  have hq₂_bound : |q₂ - g₂₀ / lam| ≤ ε / 2 := by
    have hsplit : q₂ - g₂₀ / lam = ((c₂ - c₀) / c₀) * r₂ + (r₂ - g₂₀ / lam) := by
      dsimp only [q₂]; rw [sub_div, div_self hc₀_pos.ne']; ring
    have htri : |q₂ - g₂₀ / lam| ≤ |((c₂ - c₀) / c₀) * r₂| + |r₂ - g₂₀ / lam| := by
      rw [hsplit]; exact abs_add_le _ _
    have hmul : |((c₂ - c₀) / c₀) * r₂| ≤ (η₂ / m) * (|g₂₀ / lam| + ε / 4) := by
      rw [abs_mul, abs_div, abs_of_pos hc₀_pos]
      exact mul_le_mul hdiv₂ hr₂_abs (abs_nonneg _)
        (div_nonneg ((abs_nonneg _).trans huc₂) hm.le)
    linarith
  have hq_sum : |(q₁ + q₂ - 1) - singularityMass g₁₀ g₂₀ lam| ≤ ε := by
    have hsplit : (q₁ + q₂ - 1) - singularityMass g₁₀ g₂₀ lam =
        (q₁ - g₁₀ / lam) + (q₂ - g₂₀ / lam) := by
      rw [singularityMass_def]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨hq_lo, hq_hi⟩ := abs_sub_le_iff.mp hq_sum
  rw [hfac]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hd₀_nn,
    mul_le_mul_of_nonneg_right (by linarith) hd₀_nn⟩

private lemma dyadic_square_measure_bounds (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    {lam : ℝ} (hlam : 0 < lam)
    (G₁ G₂ : ℝ → ℝ) (g₁₀ g₂₀ : ℝ)
    (hG₁0 : G₁ 0 = 1)
    (hG₁_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₂ z ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-lam * v) * G₁ (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-lam * u) * G₂ (v - u))) : ℝ))
    {x M t δ m η₁ η₂ ε : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (htM : t + δ ≤ M) (hδ : 0 < δ)
    (hm : 0 < m)
    (hm_le : ∀ z ∈ Set.Icc ((1 / 2) * Real.exp (-lam * M)) 1, m ≤ h' z)
    (hG₁_half : 1 / 2 ≤ G₁ δ) (hG₂_half : 1 / 2 ≤ G₂ δ)
    (hexp_half : 1 / 2 ≤ Real.exp (-lam * δ))
    (h_uc₁ : ∀ y ∈ Set.Icc ((1 / 2) * Real.exp (-lam * M)) 1,
      ∀ z ∈ Set.Icc ((1 / 2) * Real.exp (-lam * M)) 1,
      |y - z| ≤ (1 - G₁ δ) + (1 - Real.exp (-lam * δ)) → |h' y - h' z| ≤ η₁)
    (h_uc₂ : ∀ y ∈ Set.Icc ((1 / 2) * Real.exp (-lam * M)) 1,
      ∀ z ∈ Set.Icc ((1 / 2) * Real.exp (-lam * M)) 1,
      |y - z| ≤ (1 - G₂ δ) + (1 - Real.exp (-lam * δ)) → |h' y - h' z| ≤ η₂)
    (hr₁_bound : |(1 - G₁ δ) / (1 - Real.exp (-lam * δ)) - g₁₀ / lam| ≤ ε / 4)
    (hr₂_bound : |(1 - G₂ δ) / (1 - Real.exp (-lam * δ)) - g₂₀ / lam| ≤ ε / 4)
    (hη₁ : (η₁ / m) * (|g₁₀ / lam| + ε / 4) ≤ ε / 4)
    (hη₂ : (η₂ / m) * (|g₂₀ / lam| + ε / 4) ≤ ε / 4) :
    (singularityMass g₁₀ g₂₀ lam - ε) *
        ((h (projUnit (Real.exp (-lam * t))) : ℝ) -
          (h (projUnit (Real.exp (-lam * (t + δ)))) : ℝ)) ≤
      π.real (Set.Ioc t (t + δ) ×ˢ Set.Ioc t (t + δ)) ∧
    π.real (Set.Ioc t (t + δ) ×ˢ Set.Ioc t (t + δ)) ≤
      (singularityMass g₁₀ g₂₀ lam + ε) *
        ((h (projUnit (Real.exp (-lam * t))) : ℝ) -
          (h (projUnit (Real.exp (-lam * (t + δ)))) : ℝ)) := by
  let H : ℝ → ℝ := fun z ↦ (h (projUnit z) : ℝ)
  let a₀ : ℝ := (1 / 2) * Real.exp (-lam * M)
  let u : ℝ := Real.exp (-lam * t)
  have ht0 : 0 ≤ t := hx.trans hxt
  have ha₀_pos : 0 < a₀ := by positivity
  have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexpM_le_u : Real.exp (-lam * M) ≤ u :=
    Real.exp_le_exp.mpr (by nlinarith)
  have ha₀_exp : a₀ ≤ u * Real.exp (-lam * δ) := by
    calc a₀ = (1 / 2) * Real.exp (-lam * M) := rfl
      _ ≤ Real.exp (-lam * δ) * u :=
        mul_le_mul hexp_half hexpM_le_u (Real.exp_pos _).le (by positivity)
      _ = u * Real.exp (-lam * δ) := mul_comm _ _
  have hu_exp_le : u * Real.exp (-lam * δ) ≤ u :=
    mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have ha₀_G₁ : a₀ ≤ u * G₁ δ := by
    calc a₀ = (1 / 2) * Real.exp (-lam * M) := rfl
      _ ≤ G₁ δ * u := mul_le_mul hG₁_half hexpM_le_u (Real.exp_pos _).le (by positivity)
      _ = u * G₁ δ := mul_comm _ _
  have hu_G₁_le : u * G₁ δ ≤ u :=
    mul_le_of_le_one_right (Real.exp_pos _).le (hG₁_mem hδ.le).2
  have ha₀_G₂ : a₀ ≤ u * G₂ δ := by
    calc a₀ = (1 / 2) * Real.exp (-lam * M) := rfl
      _ ≤ G₂ δ * u := mul_le_mul hG₂_half hexpM_le_u (Real.exp_pos _).le (by positivity)
      _ = u * G₂ δ := mul_comm _ _
  have hu_G₂_le : u * G₂ δ ≤ u :=
    mul_le_of_le_one_right (Real.exp_pos _).le (hG₂_mem hδ.le).2
  obtain ⟨ξ₀, hξ₀, hMVT₀⟩ :=
    mvt_unitOrderIso_sub h h' hh_deriv (ha₀_pos.trans_le ha₀_exp) hu_exp_le hu_le1
  obtain ⟨ξ₁, hξ₁, hMVT₁⟩ :=
    mvt_unitOrderIso_sub h h' hh_deriv (ha₀_pos.trans_le ha₀_G₁) hu_G₁_le hu_le1
  obtain ⟨ξ₂, hξ₂, hMVT₂⟩ :=
    mvt_unitOrderIso_sub h h' hh_deriv (ha₀_pos.trans_le ha₀_G₂) hu_G₂_le hu_le1
  have hξ₀_mem : ξ₀ ∈ Set.Icc a₀ 1 := ⟨ha₀_exp.trans hξ₀.1, hξ₀.2.trans hu_le1⟩
  have hξ₁_mem : ξ₁ ∈ Set.Icc a₀ 1 := ⟨ha₀_G₁.trans hξ₁.1, hξ₁.2.trans hu_le1⟩
  have hξ₂_mem : ξ₂ ∈ Set.Icc a₀ 1 := ⟨ha₀_G₂.trans hξ₂.1, hξ₂.2.trans hu_le1⟩
  have h_one_sub_G₁_nn : 0 ≤ 1 - G₁ δ := sub_nonneg.mpr (hG₁_mem hδ.le).2
  have h_one_sub_G₂_nn : 0 ≤ 1 - G₂ δ := sub_nonneg.mpr (hG₂_mem hδ.le).2
  have h_one_sub_exp_pos : 0 < 1 - Real.exp (-lam * δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hdist₁ : |ξ₁ - ξ₀| ≤ (1 - G₁ δ) + (1 - Real.exp (-lam * δ)) := by
    rw [abs_sub_le_iff]
    constructor
    · nlinarith [hξ₁.2, hξ₀.1]
    · nlinarith [hξ₀.2, hξ₁.1]
  have hdist₂ : |ξ₂ - ξ₀| ≤ (1 - G₂ δ) + (1 - Real.exp (-lam * δ)) := by
    rw [abs_sub_le_iff]
    constructor
    · nlinarith [hξ₂.2, hξ₀.1]
    · nlinarith [hξ₀.2, hξ₂.1]
  have huc₁_val : |h' ξ₁ - h' ξ₀| ≤ η₁ := h_uc₁ ξ₁ hξ₁_mem ξ₀ hξ₀_mem hdist₁
  have huc₂_val : |h' ξ₂ - h' ξ₀| ≤ η₂ := h_uc₂ ξ₂ hξ₂_mem ξ₀ hξ₀_mem hdist₂
  have hm_ξ₀ : m ≤ h' ξ₀ := hm_le ξ₀ hξ₀_mem
  have hu_exp_eq : u * Real.exp (-lam * δ) = Real.exp (-lam * (t + δ)) := by
    dsimp only [u]; rw [← Real.exp_add]; congr 1; ring
  have ht_le : t ≤ t + δ := by linarith
  have htδ0 : 0 ≤ t + δ := by linarith
  have htδ_not_le : ¬(t + δ ≤ t) := by linarith
  have hrect_meas : π.real (Set.Ioc t (t + δ) ×ˢ Set.Ioc t (t + δ)) =
      H u - H (u * G₁ δ) - H (u * G₂ δ) + H (u * Real.exp (-lam * δ)) := by
    rw [measureReal_Ioc_prod_Ioc π ht_le ht_le,
      hπ ht0 ht0, hπ htδ0 ht0, hπ ht0 htδ0, hπ htδ0 htδ0,
      ite_eq_left le_rfl, ite_eq_left ht_le, ite_eq_right htδ_not_le, ite_eq_left le_rfl]
    have e1 : Real.exp (-lam * t) * G₁ (t - t) = u := by
      rw [sub_self, hG₁0, mul_one]
    have e2 : Real.exp (-lam * t) * G₁ (t + δ - t) = u * G₁ δ := by
      rw [add_sub_cancel_left]
    have e3 : Real.exp (-lam * t) * G₂ (t + δ - t) = u * G₂ δ := by
      rw [add_sub_cancel_left]
    have e4 : Real.exp (-lam * (t + δ)) * G₁ (t + δ - (t + δ)) = u * Real.exp (-lam * δ) := by
      rw [sub_self, hG₁0, mul_one, hu_exp_eq]
    rw [e1, e2, e3, e4]
  have hD_nn : 0 ≤ H u - H (u * Real.exp (-lam * δ)) := by
    dsimp only [H]
    exact sub_nonneg.mpr (Subtype.coe_le_coe.mpr (h.monotone (projUnit_mono hu_exp_le)))
  have hd₀_eq : H u - H (u * Real.exp (-lam * δ)) =
      h' ξ₀ * u * (1 - Real.exp (-lam * δ)) := by
    rw [hMVT₀]; ring
  have hd₁_eq : H u - H (u * G₁ δ) = h' ξ₁ * u * (1 - G₁ δ) := by
    rw [hMVT₁]; ring
  have hd₂_eq : H u - H (u * G₂ δ) = h' ξ₂ * u * (1 - G₂ δ) := by
    rw [hMVT₂]; ring
  have hsum_eq : (H u - H (u * G₁ δ)) + (H u - H (u * G₂ δ)) -
      (H u - H (u * Real.exp (-lam * δ))) =
      π.real (Set.Ioc t (t + δ) ×ˢ Set.Ioc t (t + δ)) := by
    rw [hrect_meas]; ring
  have hD_def : H u - H (u * Real.exp (-lam * δ)) =
      (h (projUnit (Real.exp (-lam * t))) : ℝ) -
        (h (projUnit (Real.exp (-lam * (t + δ)))) : ℝ) := by
    dsimp only [H, u]
    rw [hu_exp_eq]
  rw [← hD_def, ← hsum_eq]
  exact dyadic_ratio_bounds hm hm_ξ₀ h_one_sub_exp_pos hD_nn hd₀_eq hd₁_eq hd₂_eq
    huc₁_val huc₂_val hr₁_bound hr₂_bound hη₁ hη₂

private lemma measureReal_diag_Ioc_eq (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    (hh'_cont : ContinuousOn h' (Set.Ioc (0 : ℝ) 1))
    (hh'_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < h' u)
    {lam : ℝ} (hlam : 0 < lam)
    (G₁ G₂ : ℝ → ℝ) (g₁₀ g₂₀ : ℝ)
    (hG₁0 : G₁ 0 = 1) (hG₂0 : G₂ 0 = 1)
    (hG₁_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₂ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₁_deriv : HasDerivWithinAt G₁ (-g₁₀) (Set.Ici 0) 0)
    (hG₂_deriv : HasDerivWithinAt G₂ (-g₂₀) (Set.Ici 0) 0)
    (hπ : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-lam * v) * G₁ (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-lam * u) * G₂ (v - u))) : ℝ))
    {x M : ℝ} (hx : 0 ≤ x) (hxM : x < M) :
    π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1 ∧ p.1 ≤ M} =
      singularityMass g₁₀ g₂₀ lam *
        ((h (expNegUnit (lam * x)) : ℝ) - (h (expNegUnit (lam * M)) : ℝ)) := by
  let H : ℝ → ℝ := fun z ↦ (h (projUnit z) : ℝ)
  have hH_exp : ∀ {z : ℝ}, 0 ≤ z → H (Real.exp (-z)) = (h (expNegUnit z) : ℝ) := by
    intro z hz
    dsimp only [H]
    rw [projUnit_exp_neg hz]
  rw [← hH_exp (mul_nonneg hlam.le hx), ← hH_exp (mul_nonneg hlam.le (hx.trans hxM.le))]
  let D_tot : ℝ := H (Real.exp (-lam * x)) - H (Real.exp (-lam * M))
  have hD_tot_nn : 0 ≤ D_tot := by
    dsimp only [D_tot, H]
    exact sub_nonneg.mpr (Subtype.coe_le_coe.mpr
      (h.monotone (projUnit_mono (Real.exp_le_exp.mpr (by nlinarith)))))
  let a₀ : ℝ := (1 / 2) * Real.exp (-lam * M)
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_le1 : a₀ ≤ 1 := by
    have h1 : Real.exp (-lam * M) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [a₀]; linarith
  have hsub_Ioc : Set.Icc a₀ 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
    fun z hz ↦ ⟨ha₀_pos.trans_le hz.1, hz.2⟩
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, ⟨ha₀_le1, le_rfl⟩⟩ (hh'_cont.mono hsub_Ioc)
  let m : ℝ := h' u_min
  have hm_pos : 0 < m := hh'_pos u_min (hsub_Ioc hu_min_mem)
  have hm_le : ∀ z ∈ Set.Icc a₀ 1, m ≤ h' z := fun z hz ↦ hu_min hz
  have h_uc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hh'_cont.mono hsub_Ioc))
  suffices h_eps : ∀ ε > 0,
      (singularityMass g₁₀ g₂₀ lam - ε) * D_tot ≤
        π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1 ∧ p.1 ≤ M} ∧
      π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1 ∧ p.1 ≤ M} ≤
        (singularityMass g₁₀ g₂₀ lam + ε) * D_tot by
    have hD_eq : D_tot = H (Real.exp (-(lam * x))) - H (Real.exp (-(lam * M))) := by
      simp only [D_tot, neg_mul]
    rw [← hD_eq]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      have hε : 0 < ε' / (D_tot + 1) := div_pos hε' (by linarith)
      have h_hi := (h_eps (ε' / (D_tot + 1)) hε).2
      have h_mul : (ε' / (D_tot + 1)) * D_tot ≤ ε' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    · refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      have hε : 0 < ε' / (D_tot + 1) := div_pos hε' (by linarith)
      have h_lo := (h_eps (ε' / (D_tot + 1)) hε).1
      have h_mul : (ε' / (D_tot + 1)) * D_tot ≤ ε' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
  intro ε hε
  let C₁ : ℝ := |g₁₀ / lam| + ε / 4
  let C₂ : ℝ := |g₂₀ / lam| + ε / 4
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  let η₁ : ℝ := m * ((ε / 4) / C₁)
  let η₂ : ℝ := m * ((ε / 4) / C₂)
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := by positivity
  have hη₁_eq : (η₁ / m) * C₁ = ε / 4 := by
    dsimp only [η₁]; field_simp [hm_pos.ne', hC₁_pos.ne']
  have hη₂_eq : (η₂ / m) * C₂ = ε / 4 := by
    dsimp only [η₂]; field_simp [hm_pos.ne', hC₂_pos.ne']
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := h_uc η₁ hη₁_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := h_uc η₂ hη₂_pos
  have hG₁_tend : Tendsto G₁ (𝓝[>] 0) (𝓝 1) := by
    have h := hG₁_deriv.continuousWithinAt.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rwa [hG₁0] at h
  have hG₂_tend : Tendsto G₂ (𝓝[>] 0) (𝓝 1) := by
    have h := hG₂_deriv.continuousWithinAt.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rwa [hG₂0] at h
  have hexp_tend : Tendsto (fun δ : ℝ ↦ Real.exp (-lam * δ)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun δ : ℝ ↦ Real.exp (-lam * δ)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h0 : Real.exp (-lam * (0 : ℝ)) = 1 := by simp
    simpa only [h0] using (h.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have h_ev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 / 2 ≤ G₁ δ :=
    hG₁_tend.eventually (Ici_mem_nhds (by norm_num))
  have h_ev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 / 2 ≤ G₂ δ :=
    hG₂_tend.eventually (Ici_mem_nhds (by norm_num))
  have h_ev3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 / 2 ≤ Real.exp (-lam * δ) :=
    hexp_tend.eventually (Ici_mem_nhds (by norm_num))
  have h_ev4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - G₁ δ) + (1 - Real.exp (-lam * δ)) < ρ₁ := by
    have ht : Tendsto (fun δ : ℝ ↦ (1 - G₁ δ) + (1 - Real.exp (-lam * δ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hG₁_tend).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend)
    exact ht.eventually (Iio_mem_nhds hρ₁_pos)
  have h_ev5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - G₂ δ) + (1 - Real.exp (-lam * δ)) < ρ₂ := by
    have ht : Tendsto (fun δ : ℝ ↦ (1 - G₂ δ) + (1 - Real.exp (-lam * δ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hG₂_tend).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend)
    exact ht.eventually (Iio_mem_nhds hρ₂_pos)
  have h_ev6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(1 - G₁ δ) / (1 - Real.exp (-lam * δ)) - g₁₀ / lam| < ε / 4 :=
    Metric.tendsto_nhds.mp (tendsto_one_sub_div_one_sub_exp hlam hG₁0 hG₁_deriv) (ε / 4)
      (by linarith)
  have h_ev7 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(1 - G₂ δ) / (1 - Real.exp (-lam * δ)) - g₂₀ / lam| < ε / 4 :=
    Metric.tendsto_nhds.mp (tendsto_one_sub_div_one_sub_exp hlam hG₂0 hG₂_deriv) (ε / 4)
      (by linarith)
  have h_all : {δ : ℝ | 1 / 2 ≤ G₁ δ ∧ 1 / 2 ≤ G₂ δ ∧ 1 / 2 ≤ Real.exp (-lam * δ) ∧
      (1 - G₁ δ) + (1 - Real.exp (-lam * δ)) < ρ₁ ∧
      (1 - G₂ δ) + (1 - Real.exp (-lam * δ)) < ρ₂ ∧
      |(1 - G₁ δ) / (1 - Real.exp (-lam * δ)) - g₁₀ / lam| < ε / 4 ∧
      |(1 - G₂ δ) / (1 - Real.exp (-lam * δ)) - g₂₀ / lam| < ε / 4} ∈ 𝓝[>] (0 : ℝ) :=
    h_ev1.and (h_ev2.and (h_ev3.and (h_ev4.and (h_ev5.and (h_ev6.and h_ev7)))))
  rw [Metric.mem_nhdsWithin_iff] at h_all
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_all
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt ((M - x) / δ₀) one_lt_two
  have h_large : ∀ n ≥ n₀,
      (singularityMass g₁₀ g₂₀ lam - ε) * D_tot ≤ π.real (dyadicDiagApprox x M n) ∧
      π.real (dyadicDiagApprox x M n) ≤ (singularityMass g₁₀ g₂₀ lam + ε) * D_tot := by
    intro n hn
    let δ : ℝ := (M - x) / (2 ^ n : ℝ)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hxM) h2n_pos
    have h2n_le : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ one_le_two hn
    have hδ_lt : δ < δ₀ := by
      have h1 : (M - x) / δ₀ < (2 : ℝ) ^ n₀ := by exact_mod_cast hn₀
      have h2 : (M - x) / δ₀ < (2 : ℝ) ^ n := lt_of_lt_of_le h1 h2n_le
      dsimp only [δ]
      rw [div_lt_iff₀ h2n_pos]
      linarith [(div_lt_iff₀ hδ₀_pos).mp h2]
    have hmem_ball : δ ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ioi 0 :=
      ⟨by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt, hδ_pos⟩
    obtain ⟨hg1, hg2, hexp_h, hsum1, hsum2, hr1, hr2⟩ := hδ₀ hmem_ball
    have h_step : ∀ k ∈ Finset.range (2 ^ n),
        (singularityMass g₁₀ g₂₀ lam - ε) *
            (H (Real.exp (-lam * dyadicGrid x M n k)) -
              H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) ≤
          π.real (Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)) ×ˢ
            Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1))) ∧
        π.real (Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)) ×ˢ
            Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1))) ≤
          (singularityMass g₁₀ g₂₀ lam + ε) *
            (H (Real.exp (-lam * dyadicGrid x M n k)) -
              H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hxt : x ≤ dyadicGrid x M n k := calc
        x = dyadicGrid x M n 0 := (dyadicGrid_zero x M n).symm
        _ ≤ dyadicGrid x M n k := (dyadicGrid_strictMono hxM n).monotone (Nat.zero_le k)
      have hgrid_add : dyadicGrid x M n k + δ = dyadicGrid x M n (k + 1) := by
        simp only [dyadicGrid, δ, Nat.cast_add, Nat.cast_one]; ring
      have htM : dyadicGrid x M n k + δ ≤ M := by
        rw [hgrid_add]
        calc dyadicGrid x M n (k + 1)
            ≤ dyadicGrid x M n (2 ^ n) := (dyadicGrid_strictMono hxM n).monotone hk
          _ = M := dyadicGrid_two_pow x M n
      rw [← hgrid_add]
      exact dyadic_square_measure_bounds π h h' hh_deriv hlam G₁ G₂ g₁₀ g₂₀ hG₁0
        hG₁_mem hG₂_mem hπ hx hxt htM hδ_pos hm_pos hm_le hg1 hg2 hexp_h
        (fun y hy z hz hle ↦ (hρ₁ y hy z hz (hle.trans_lt hsum1)).le)
        (fun y hy z hz hle ↦ (hρ₂ y hy z hz (hle.trans_lt hsum2)).le)
        hr1.le hr2.le hη₁_eq.le hη₂_eq.le
    have htele : ∑ k ∈ Finset.range (2 ^ n),
        (H (Real.exp (-lam * dyadicGrid x M n k)) -
          H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) = D_tot := by
      rw [Finset.sum_range_sub' (fun k ↦ H (Real.exp (-lam * dyadicGrid x M n k))) (2 ^ n),
        dyadicGrid_zero, dyadicGrid_two_pow]
    rw [measureReal_dyadicDiagApprox π hxM n]
    constructor
    · calc (singularityMass g₁₀ g₂₀ lam - ε) * D_tot
          = (singularityMass g₁₀ g₂₀ lam - ε) *
              ∑ k ∈ Finset.range (2 ^ n),
                (H (Real.exp (-lam * dyadicGrid x M n k)) -
                  H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) := by rw [htele]
        _ = ∑ k ∈ Finset.range (2 ^ n),
              (singularityMass g₁₀ g₂₀ lam - ε) *
                (H (Real.exp (-lam * dyadicGrid x M n k)) -
                  H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range (2 ^ n),
              π.real (Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)) ×ˢ
                Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1))) :=
            Finset.sum_le_sum fun k hk ↦ (h_step k hk).1
    · calc ∑ k ∈ Finset.range (2 ^ n),
              π.real (Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)) ×ˢ
                Set.Ioc (dyadicGrid x M n k) (dyadicGrid x M n (k + 1)))
          ≤ ∑ k ∈ Finset.range (2 ^ n),
              (singularityMass g₁₀ g₂₀ lam + ε) *
                (H (Real.exp (-lam * dyadicGrid x M n k)) -
                  H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) :=
            Finset.sum_le_sum fun k hk ↦ (h_step k hk).2
        _ = (singularityMass g₁₀ g₂₀ lam + ε) *
              ∑ k ∈ Finset.range (2 ^ n),
                (H (Real.exp (-lam * dyadicGrid x M n k)) -
                  H (Real.exp (-lam * dyadicGrid x M n (k + 1)))) :=
            (Finset.mul_sum _ _ _).symm
        _ = (singularityMass g₁₀ g₂₀ lam + ε) * D_tot := by rw [htele]
  have htend := tendsto_measureReal_dyadicDiagApprox π hxM
  exact ⟨ge_of_tendsto htend (eventually_atTop.mpr ⟨n₀, fun n hn ↦ (h_large n hn).1⟩),
    le_of_tendsto htend (eventually_atTop.mpr ⟨n₀, fun n hn ↦ (h_large n hn).2⟩)⟩

/-- Measure-level diagonal singularity survival (`\label{sing}`, line 191):
for any probability measure `π` on `ℝ × ℝ` whose joint survival function on `[0, ∞)²` is
`h(\bar G(u, v))` with weak-LMP base `\bar G` (rate `λ > 0`, marginal right-derivatives `-g_i(0)`
at `0`), and `h` differentiable on `(0, 1)` with continuous positive derivative on `(0, 1]`,
`\mathbb{P}(X = Y > x) = ((g_1(0) + g_2(0)) / \lambda - 1) \cdot h(e^{-\lambda x})`
for all `x ≥ 0`. -/
theorem measureReal_diag_gt_eq_diagSingularitySurvival
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    (hh'_cont : ContinuousOn h' (Set.Ioc (0 : ℝ) 1))
    (hh'_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < h' u)
    {lam : ℝ} (hlam : 0 < lam)
    (G₁ G₂ : ℝ → ℝ) (g₁₀ g₂₀ : ℝ)
    (hG₁0 : G₁ 0 = 1) (hG₂0 : G₂ 0 = 1)
    (hG₁_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₂ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₁_deriv : HasDerivWithinAt G₁ (-g₁₀) (Set.Ici 0) 0)
    (hG₂_deriv : HasDerivWithinAt G₂ (-g₂₀) (Set.Ici 0) 0)
    (hπ : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-lam * v) * G₁ (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-lam * u) * G₂ (v - u))) : ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1} =
      diagSingularitySurvival h (singularityMass g₁₀ g₂₀ lam) lam x := by
  let E : ℕ → Set (ℝ × ℝ) := fun m ↦ {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1 ∧ p.1 ≤ x + (m : ℝ) + 1}
  have hE_mono : Monotone E := by
    intro m₁ m₂ hm p hp
    refine ⟨hp.1, hp.2.1, hp.2.2.trans ?_⟩
    have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hE_union : (⋃ m : ℕ, E m) = {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1} := by
    ext p
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hp12, hxp, _⟩; exact ⟨hp12, hxp⟩
    · rintro ⟨hp12, hxp⟩
      obtain ⟨m, hm⟩ := exists_nat_gt p.1
      exact ⟨m, hp12, hxp, by linarith⟩
  have htend_meas : Tendsto (fun m : ℕ ↦ π.real (E m)) atTop
      (𝓝 (π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1})) := by
    have ht := tendsto_measure_iUnion_atTop (μ := π) hE_mono
    rw [hE_union] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top π _)).comp ht
  have hE_val : ∀ m : ℕ,
      π.real (E m) = singularityMass g₁₀ g₂₀ lam *
        ((h (expNegUnit (lam * x)) : ℝ) -
          (h (expNegUnit (lam * (x + (m : ℝ) + 1))) : ℝ)) := by
    intro m
    exact measureReal_diag_Ioc_eq π h h' hh_deriv hh'_cont hh'_pos hlam G₁ G₂ g₁₀ g₂₀
      hG₁0 hG₂0 hG₁_mem hG₂_mem hG₁_deriv hG₂_deriv hπ hx (by linarith)
  have hexp_tend : Tendsto (fun m : ℕ ↦ (h (expNegUnit (lam * (x + (m : ℝ) + 1))) : ℝ))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun z : ℝ ↦ (h (projUnit z) : ℝ)) :=
      continuous_subtype_val.comp ((unitInterval.continuous_orderIso h).comp continuous_projUnit)
    have h0 : (h (projUnit 0) : ℝ) = 0 := by
      rw [projUnit_zero, unitInterval.orderIso_map_zero]; rfl
    have harg : Tendsto (fun m : ℕ ↦ -(lam * (x + (m : ℝ) + 1))) atTop atBot := by
      have hm1 : Tendsto (fun m : ℕ ↦ x + (m : ℝ) + 1) atTop atTop :=
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hlam hm1)
    have hlim : Tendsto (fun m : ℕ ↦ (h (projUnit (Real.exp (-(lam * (x + (m : ℝ) + 1))))) : ℝ))
        atTop (𝓝 0) := by
      simpa only [h0, Function.comp_def] using
        (hcont.tendsto 0).comp (Real.tendsto_exp_atBot.comp harg)
    refine hlim.congr fun m ↦ ?_
    rw [projUnit_exp_neg (by positivity)]
  have htend_rhs : Tendsto (fun m : ℕ ↦ π.real (E m)) atTop
      (𝓝 (diagSingularitySurvival h (singularityMass g₁₀ g₂₀ lam) lam x)) := by
    have hlim : Tendsto (fun m : ℕ ↦ singularityMass g₁₀ g₂₀ lam *
        ((h (expNegUnit (lam * x)) : ℝ) -
          (h (expNegUnit (lam * (x + (m : ℝ) + 1))) : ℝ)))
        atTop (𝓝 (singularityMass g₁₀ g₂₀ lam * ((h (expNegUnit (lam * x)) : ℝ) - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_tend)
    have hlim' : Tendsto (fun m : ℕ ↦ π.real (E m)) atTop
        (𝓝 (singularityMass g₁₀ g₂₀ lam * ((h (expNegUnit (lam * x)) : ℝ) - 0))) :=
      hlim.congr fun m ↦ (hE_val m).symm
    simpa [diagSingularitySurvival_def] using hlim'
  exact tendsto_nhds_unique htend_meas htend_rhs

/-- Measure-level total diagonal singularity mass (`\label{sing}`, line 187):
under the hypotheses of `measureReal_diag_gt_eq_diagSingularitySurvival` and
`π {p | p.1 = p.2 ∧ p.1 ≤ 0} = 0`, we have
`\mathbb{P}(X = Y) = (g_1(0) + g_2(0)) / \lambda - 1`. -/
theorem measureReal_diag_eq_singularityMass
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    (hh'_cont : ContinuousOn h' (Set.Ioc (0 : ℝ) 1))
    (hh'_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < h' u)
    {lam : ℝ} (hlam : 0 < lam)
    (G₁ G₂ : ℝ → ℝ) (g₁₀ g₂₀ : ℝ)
    (hG₁0 : G₁ 0 = 1) (hG₂0 : G₂ 0 = 1)
    (hG₁_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₂ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₁_deriv : HasDerivWithinAt G₁ (-g₁₀) (Set.Ici 0) 0)
    (hG₂_deriv : HasDerivWithinAt G₂ (-g₂₀) (Set.Ici 0) 0)
    (hπ : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-lam * v) * G₁ (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-lam * u) * G₂ (v - u))) : ℝ))
    (hπ_nonpos : π {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} = 0) :
    π.real {p : ℝ × ℝ | p.1 = p.2} = singularityMass g₁₀ g₂₀ lam := by
  have hunion : {p : ℝ × ℝ | p.1 = p.2} =
      {p : ℝ × ℝ | p.1 = p.2 ∧ 0 < p.1} ∪ {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rcases lt_or_ge 0 p.1 with hp | hp <;> tauto
  have hdisj : Disjoint
      {p : ℝ × ℝ | p.1 = p.2 ∧ 0 < p.1} {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hp1⟩ ⟨_, hp2⟩
    linarith
  have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := by
    have heq : {p : ℝ × ℝ | p.1 = p.2} =
        {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} := by
      ext p; simp [le_antisymm_iff]
    rw [heq]
    exact (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hmeas_nonpos : MeasurableSet {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} := by
    have heq : {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} =
        {p : ℝ × ℝ | p.1 = p.2} ∩ {p : ℝ × ℝ | p.1 ≤ 0} := rfl
    rw [heq]
    exact hmeas_diag.inter (measurableSet_le measurable_fst measurable_const)
  have h0 : π.real {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} = 0 := by
    rw [measureReal_def, hπ_nonpos, ENNReal.toReal_zero]
  rw [hunion, measureReal_union hdisj hmeas_nonpos, h0, add_zero]
  have hgt := measureReal_diag_gt_eq_diagSingularitySurvival π h h' hh_deriv hh'_cont hh'_pos
    hlam G₁ G₂ g₁₀ g₂₀ hG₁0 hG₂0 hG₁_mem hG₂_mem hG₁_deriv hG₂_deriv hπ le_rfl
  rwa [diagSingularitySurvival_zero] at hgt

/-- Measure-level conditional diagonal singularity survival on `(t, ∞)²` (`\label{Dependence}`,
line 477): for `0 < jointSurvival π t t` and `x ≥ 0`, conditioning `π` on `(t, ∞) × (t, ∞)` divides
the diagonal tail mass `π({p | p.1 = p.2 ∧ x + t < p.1})` by `jointSurvival π t t`. -/
theorem measureReal_cond_diag_gt_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    {t x : ℝ} (ht_pos : 0 < jointSurvival π t t) (hx : 0 ≤ x) :
    (π[|Set.Ioi t ×ˢ Set.Ioi t]).real {p : ℝ × ℝ | p.1 = p.2 ∧ x + t < p.1} =
      π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x + t < p.1} / jointSurvival π t t := by
  have hmeas : MeasurableSet (Set.Ioi t ×ˢ Set.Ioi t) := measurableSet_Ioi.prod measurableSet_Ioi
  have hπt : π (Set.Ioi t ×ˢ Set.Ioi t) ≠ 0 := by
    intro h0
    rw [jointSurvival_def, measureReal_def, h0, ENNReal.toReal_zero] at ht_pos
    exact lt_irrefl 0 ht_pos
  have : IsProbabilityMeasure (π[|Set.Ioi t ×ˢ Set.Ioi t]) := cond_isProbabilityMeasure hπt
  have hinter : (Set.Ioi t ×ˢ Set.Ioi t) ∩ {p : ℝ × ℝ | p.1 = p.2 ∧ x + t < p.1} =
      {p : ℝ × ℝ | p.1 = p.2 ∧ x + t < p.1} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    rintro ⟨hp12, hxt⟩
    exact ⟨by linarith, by linarith⟩
  rw [measureReal_def, cond_apply hmeas, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    mul_comm, div_eq_mul_inv, jointSurvival_def, measureReal_def, measureReal_def]

/-- Measure-level conditional diagonal singularity survival (`\label{Dependence}`, line 477):
for any probability measure `π` on `ℝ × ℝ` whose joint survival function on `[0, ∞)²` is
`h(\bar G(u, v))` with normalized weak-LMP base `\bar G` (`λ = 1`), the conditional diagonal tail
of `π[|(t, ∞)²]` at `x + t` equals `residualDiagSingularitySurvival h (g₁(0) + g₂(0) - 1) t x`. -/
theorem measureReal_cond_diag_gt_eq_residualDiagSingularitySurvival
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    (hh'_cont : ContinuousOn h' (Set.Ioc (0 : ℝ) 1))
    (hh'_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < h' u)
    (G₁ G₂ : ℝ → ℝ) (g₁₀ g₂₀ : ℝ)
    (hG₁0 : G₁ 0 = 1) (hG₂0 : G₂ 0 = 1)
    (hG₁_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₂ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₁_deriv : HasDerivWithinAt G₁ (-g₁₀) (Set.Ici 0) 0)
    (hG₂_deriv : HasDerivWithinAt G₂ (-g₂₀) (Set.Ici 0) 0)
    (hπ : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-1 * v) * G₁ (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-1 * u) * G₂ (v - u))) : ℝ))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (π[|Set.Ioi t ×ˢ Set.Ioi t]).real {p : ℝ × ℝ | p.1 = p.2 ∧ x + t < p.1} =
      residualDiagSingularitySurvival h (singularityMass g₁₀ g₂₀ 1) t x := by
  have hsurv_diag : jointSurvival π t t = (h (expNegUnit t) : ℝ) := by
    rw [hπ ht ht]
    simp only [le_refl, ↓reduceIte, sub_self, hG₁0, mul_one, neg_mul, one_mul, projUnit_exp_neg ht]
  have ht_pos : 0 < jointSurvival π t t := by
    rw [hsurv_diag, unitInterval.coe_pos, unitInterval.orderIso_pos_iff]
    exact expNegUnit_pos t
  have hsing := measureReal_diag_gt_eq_diagSingularitySurvival π h h' hh_deriv hh'_cont hh'_pos
    zero_lt_one G₁ G₂ g₁₀ g₂₀ hG₁0 hG₂0 hG₁_mem hG₂_mem hG₁_deriv hG₂_deriv hπ
    (add_nonneg hx ht)
  rw [measureReal_cond_diag_gt_eq π ht_pos hx, hsing, hsurv_diag,
    diagSingularitySurvival_div_eq_residual h (singularityMass g₁₀ g₂₀ 1) ht hx]

/-- **Singularity mass invariance** at the measure level (`\label{Dependence}`, line 477): for
every `t ≥ 0`, the conditional diagonal singularity mass of `π[|(t, ∞)²]` equals
`singularityMass g₁₀ g₂₀ 1`. -/
theorem measureReal_cond_diag_invariant
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ)
    (hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u)
    (hh'_cont : ContinuousOn h' (Set.Ioc (0 : ℝ) 1))
    (hh'_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < h' u)
    (G₁ G₂ : ℝ → ℝ) (g₁₀ g₂₀ : ℝ)
    (hG₁0 : G₁ 0 = 1) (hG₂0 : G₂ 0 = 1)
    (hG₁_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G₂ z ∈ Set.Icc (0 : ℝ) 1)
    (hG₁_deriv : HasDerivWithinAt G₁ (-g₁₀) (Set.Ici 0) 0)
    (hG₂_deriv : HasDerivWithinAt G₂ (-g₂₀) (Set.Ici 0) 0)
    (hπ : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-1 * v) * G₁ (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-1 * u) * G₂ (v - u))) : ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    (π[|Set.Ioi t ×ˢ Set.Ioi t]).real {p : ℝ × ℝ | p.1 = p.2 ∧ t < p.1} =
      singularityMass g₁₀ g₂₀ 1 := by
  have h0 := measureReal_cond_diag_gt_eq_residualDiagSingularitySurvival
    π h h' hh_deriv hh'_cont hh'_pos G₁ G₂ g₁₀ g₂₀ hG₁0 hG₂0 hG₁_mem hG₂_mem
    hG₁_deriv hG₂_deriv hπ ht le_rfl
  rw [zero_add, residualDiagSingularitySurvival_zero] at h0
  exact h0

/-- Concrete non-degenerate measure-theoretic witness for diagonal singularity mass and conditional
singularity invariance (`0 < p0 < 1` with `p0 = 1 / 3` and nonlinear generator `h(u) = u^2`),
constructed via the Marshall–Olkin shock model `(min(E₁, E₀), min(E₂, E₀))` with
independent `Exp(2 / 3)` components. -/
theorem exists_measure_diagSingularity_witness :
    ∃ (π : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure π)
      (h : unitInterval ≃o unitInterval) (p0 : ℝ),
      0 < p0 ∧ p0 < 1 ∧
      π.real {p : ℝ × ℝ | p.1 = p.2} = p0 ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x →
        π.real {p : ℝ × ℝ | p.1 = p.2 ∧ x < p.1} = diagSingularitySurvival h p0 1 x) ∧
      (∀ ⦃t x : ℝ⦄, 0 ≤ t → 0 ≤ x →
        (π[|Set.Ioi t ×ˢ Set.Ioi t]).real {p : ℝ × ℝ | p.1 = p.2 ∧ x + t < p.1} =
          residualDiagSingularitySurvival h p0 t x) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        (π[|Set.Ioi t ×ˢ Set.Ioi t]).real {p : ℝ × ℝ | p.1 = p.2 ∧ t < p.1} = p0) := by
  let r : ℝ := 2 / 3
  have hr : 0 < r := by norm_num
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let base : Measure (ℝ × ℝ × ℝ) := (expMeasure r).prod ((expMeasure r).prod (expMeasure r))
  have : IsProbabilityMeasure base := inferInstance
  let φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun z ↦ (min z.1 z.2.2, min z.2.1 z.2.2)
  have hφ_cont : Continuous φ :=
    (continuous_fst.min continuous_snd.snd).prodMk (continuous_snd.fst.min continuous_snd.snd)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  let π : Measure (ℝ × ℝ) := base.map φ
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let h : unitInterval ≃o unitInterval := unitInterval.rpowOrderIso 2 zero_lt_two
  let h' : ℝ → ℝ := fun u ↦ 2 * u
  have hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (h (projUnit z) : ℝ)) (h' u) u := by
    intro u hu
    have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (2 : ℝ)) ((2 : ℝ) * u ^ ((2 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    have hderiv_eq : (2 : ℝ) * u ^ ((2 : ℝ) - 1) = h' u := by
      simp only [h', show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hderiv_eq] at hrpow
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
    simp only [h, unitInterval.rpowOrderIso_apply, coe_projUnit_of_mem hz.1.le hz.2.le]
  have hh'_cont : ContinuousOn h' (Set.Ioc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hh'_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < h' u :=
    fun u hu ↦ mul_pos zero_lt_two hu.1
  let G : ℝ → ℝ := fun z ↦ Real.exp (-r * z)
  have hG0 : G 0 = 1 := by simp [G]
  have hG_mem : ∀ ⦃z : ℝ⦄, 0 ≤ z → G z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have hG_deriv : HasDerivWithinAt G (-r) (Set.Ici 0) 0 := by
    have hl : HasDerivAt (fun z : ℝ ↦ -r * z) (-r) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-r)
    simpa [G] using hl.exp.hasDerivWithinAt
  have h_exp_Ioi : ∀ {z : ℝ}, 0 ≤ z →
      (expMeasure r).real (Set.Ioi z) = Real.exp (-r * z) := by
    intro z hz
    rw [← survivalFun_eq_measureReal_Ioi, survivalFun_expMeasure_of_nonneg hr hz]
  have hπ_surv : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v →
      jointSurvival π u v =
        if v ≤ u then (h (projUnit (Real.exp (-1 * v) * G (u - v))) : ℝ)
        else (h (projUnit (Real.exp (-1 * u) * G (v - u))) : ℝ) := by
    intro u v hu hv
    have hpre : φ ⁻¹' (Set.Ioi u ×ˢ Set.Ioi v) =
        Set.Ioi u ×ˢ (Set.Ioi v ×ˢ Set.Ioi (max u v)) := by
      ext z
      simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, lt_min_iff, max_lt_iff]
      tauto
    have h_meas_prod : π (Set.Ioi u ×ˢ Set.Ioi v) =
        expMeasure r (Set.Ioi u) *
          (expMeasure r (Set.Ioi v) * expMeasure r (Set.Ioi (max u v))) := by
      rw [Measure.map_apply hφ_meas (measurableSet_Ioi.prod measurableSet_Ioi), hpre,
        Measure.prod_prod, Measure.prod_prod]
    have h_real_prod : jointSurvival π u v =
        Real.exp (-r * u) * (Real.exp (-r * v) * Real.exp (-r * max u v)) := by
      rw [jointSurvival_def, measureReal_def, h_meas_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, ← measureReal_def,
        h_exp_Ioi hu, h_exp_Ioi hv, h_exp_Ioi (le_max_of_le_left hu)]
    rw [h_real_prod]
    split_ifs with hvu
    · have hmax : max u v = u := max_eq_left hvu
      have harg_le : Real.exp (-1 * v) * G (u - v) ≤ 1 := by
        dsimp only [G]
        rw [← Real.exp_add, Real.exp_le_one_iff]
        nlinarith
      have harg_nn : 0 ≤ Real.exp (-1 * v) * G (u - v) := by positivity
      simp only [h, unitInterval.rpowOrderIso_apply, coe_projUnit_of_mem harg_nn harg_le,
        Real.rpow_two, sq, hmax]
      dsimp only [G]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [r]
      ring
    · have huv : u ≤ v := (not_le.mp hvu).le
      have hmax : max u v = v := max_eq_right huv
      have harg_le : Real.exp (-1 * u) * G (v - u) ≤ 1 := by
        dsimp only [G]
        rw [← Real.exp_add, Real.exp_le_one_iff]
        nlinarith
      have harg_nn : 0 ≤ Real.exp (-1 * u) * G (v - u) := by positivity
      simp only [h, unitInterval.rpowOrderIso_apply, coe_projUnit_of_mem harg_nn harg_le,
        Real.rpow_two, sq, hmax]
      dsimp only [G]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [r]
      ring
  have hexp_nonpos : expMeasure r (Set.Iic 0) = 0 := by
    have hae := TauCeti.Probability.ae_pos_expMeasure r
    rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp
  have hπ_nonpos : π {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} := by
      have h1 : {p : ℝ × ℝ | p.1 = p.2} =
          {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} := by
        ext p; simp [le_antisymm_iff]
      have h2 : {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} =
          {p : ℝ × ℝ | p.1 = p.2} ∩ {p : ℝ × ℝ | p.1 ≤ 0} := rfl
      rw [h2, h1]
      exact ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)).inter
        (measurableSet_le measurable_fst measurable_const)
    rw [Measure.map_apply hφ_meas hmeas]
    have hsub : φ ⁻¹' {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≤ 0} ⊆
        (Set.Iic (0 : ℝ) ×ˢ Set.univ) ∪
          (Set.univ ×ˢ (Set.univ ×ˢ Set.Iic (0 : ℝ))) := by
      intro z hz
      simp only [φ, Set.mem_preimage, Set.mem_ofPred_eq, min_le_iff] at hz
      simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, true_and]
      exact hz.2
    have h1 : base (Set.Iic (0 : ℝ) ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hexp_nonpos, zero_mul]
    have h2 : base (Set.univ ×ˢ (Set.univ ×ˢ Set.Iic (0 : ℝ))) = 0 := by
      rw [Measure.prod_prod, Measure.prod_prod, hexp_nonpos, mul_zero, mul_zero]
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hp0_eq : singularityMass r r 1 = 1 / 3 := by
    rw [singularityMass_def]
    dsimp only [r]
    norm_num
  refine ⟨π, hπ_prob, h, singularityMass r r 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp0_eq]; norm_num
  · rw [hp0_eq]; norm_num
  · exact measureReal_diag_eq_singularityMass π h h' hh_deriv hh'_cont hh'_pos zero_lt_one
      G G r r hG0 hG0 hG_mem hG_mem hG_deriv hG_deriv hπ_surv hπ_nonpos
  · intro x hx
    exact measureReal_diag_gt_eq_diagSingularitySurvival π h h' hh_deriv hh'_cont hh'_pos
      zero_lt_one G G r r hG0 hG0 hG_mem hG_mem hG_deriv hG_deriv hπ_surv hx
  · intro t x ht hx
    exact measureReal_cond_diag_gt_eq_residualDiagSingularitySurvival π h h' hh_deriv hh'_cont
      hh'_pos G G r r hG0 hG0 hG_mem hG_mem hG_deriv hG_deriv hπ_surv ht hx
  · intro t ht
    exact measureReal_cond_diag_invariant π h h' hh_deriv hh'_cont hh'_pos
      G G r r hG0 hG0 hG_mem hG_mem hG_deriv hG_deriv hπ_surv ht


/-! ### 4. Genuine `Copula` Distortion Theorems (`\label{t_cop}`, `\label{c_cop}`) -/

/-- Survival copula distortion identity (`\label{copula_G}`, line 488) on genuine
`ProbabilityTheory.Copula`s: if `F = h ∘ G` on `[0, ∞)²`, then
`hF.survivalCopula u v = (Copula.distortFun h hG.survivalCopula u v : ℝ)` for all `u, v`. -/
theorem survivalCopula_eq_distortFun {F G : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) (hG : IsStrictBivariateSurvival G)
    (h : unitInterval ≃o unitInterval)
    (hFG : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → F x y = (h (projUnit (G x y)) : ℝ))
    (u v : unitInterval) :
    hF.survivalCopula u v = (Copula.distortFun h hG.survivalCopula u v : ℝ) := by
  by_cases hu : 0 < u
  · by_cases hv : 0 < v
    · rw [hF.coe_survivalCopula_of_pos hu hv]
      have h1 := survivalCopulaFunOfSurvival_distorted hG.fst_survival hG.snd_survival
        hF.fst_survival hF.snd_survival h hG.survivalCopula hFG
        (fun x hx ↦ hFG hx le_rfl) (fun y hy ↦ hFG le_rfl hy) ?_ hu hv
      · rwa [survivalCopulaFunOfSurvival_def, ite_eq_left ⟨hu, hv⟩] at h1
      · intro w₁ w₂ hw₁ hw₂
        rw [hG.coe_survivalCopula_of_pos hw₁ hw₂, survivalCopulaFunOfSurvival_def,
          ite_eq_left ⟨hw₁, hw₂⟩]
    · have hv0 : v = 0 := le_antisymm (not_lt.mp hv) unitInterval.nonneg'
      subst hv0
      rw [Copula.zero_right, Copula.distortFun_zero_right, Set.Icc.coe_zero]
  · have hu0 : u = 0 := le_antisymm (not_lt.mp hu) unitInterval.nonneg'
    subst hu0
    rw [Copula.zero_left, Copula.distortFun_zero_left, Set.Icc.coe_zero]

/-- Conditioning a strict bivariate survival function `F` on survival beyond `(t, t)` (`t ≥ 0`)
preserves `IsStrictBivariateSurvival`. -/
theorem IsStrictBivariateSurvival.weakBivariateResidualSurvival {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {t : ℝ} (ht : 0 ≤ t) :
    IsStrictBivariateSurvival (weakBivariateResidualSurvival F t) where
  continuousOn := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.1 + t) (p.2 + t)) (Ici 0 ×ˢ Ici 0) :=
      hF.continuousOn.comp
        ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const)).continuousOn
        fun _ hp ↦ ⟨add_nonneg hp.1 ht, add_nonneg hp.2 ht⟩
    simpa only [weakBivariateResidualSurvival_def] using hcomp.div_const (F t t)
  zero_zero := by
    rw [weakBivariateResidualSurvival_def, zero_add]; exact div_self (hF.pos ht ht).ne'
  pos _ _ hx hy := by
    rw [weakBivariateResidualSurvival_def]
    exact div_pos (hF.pos (add_nonneg hx ht) (add_nonneg hy ht)) (hF.pos ht ht)
  strictAnti_left _ hy _ hx₁ _ hx₂ hlt := by
    simp only [weakBivariateResidualSurvival_def]
    exact div_lt_div_of_pos_right (hF.strictAnti_left (add_nonneg hy ht)
      (add_nonneg hx₁ ht) (add_nonneg hx₂ ht) (by linarith)) (hF.pos ht ht)
  strictAnti_right _ hx _ hy₁ _ hy₂ hlt := by
    simp only [weakBivariateResidualSurvival_def]
    exact div_lt_div_of_pos_right (hF.strictAnti_right (add_nonneg hx ht)
      (add_nonneg hy₁ ht) (add_nonneg hy₂ ht) (by linarith)) (hF.pos ht ht)
  tendsto_left _ hy := by
    simp only [weakBivariateResidualSurvival_def]
    simpa only [Function.comp_def, id_eq, zero_div] using ((hF.tendsto_left
      (add_nonneg hy ht)).comp (tendsto_id.atTop_add tendsto_const_nhds)).div_const (F t t)
  tendsto_right _ hx := by
    simp only [weakBivariateResidualSurvival_def]
    simpa only [Function.comp_def, id_eq, zero_div] using ((hF.tendsto_right
      (add_nonneg hx ht)).comp (tendsto_id.atTop_add tendsto_const_nhds)).div_const (F t t)
  rectVol_nonneg x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy := by
    simp only [weakBivariateResidualSurvival_def]
    rw [show F (x₂ + t) (y₂ + t) / F t t - F (x₂ + t) (y₁ + t) / F t t -
        F (x₁ + t) (y₂ + t) / F t t + F (x₁ + t) (y₁ + t) / F t t =
        (F (x₂ + t) (y₂ + t) - F (x₂ + t) (y₁ + t) -
          F (x₁ + t) (y₂ + t) + F (x₁ + t) (y₁ + t)) / F t t by ring]
    exact div_nonneg (hF.rectVol_nonneg (add_nonneg hx₁ ht) (add_le_add hx le_rfl)
      (add_nonneg hy₁ ht) (add_le_add hy le_rfl)) (hF.pos ht ht).le

/-- Time-dependent survival copula evaluation identity on `(0, 1]^2` (`\label{t_cop}`, line 481):
`survivalCopulaFunOfSurvival` of `weakBivariateResidualSurvival F t` equals
`timeDependentCopulaFun d hF.survivalCopula t`. -/
theorem survivalCopulaFun_weakBivariateResidualSurvival {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t : ℝ} (ht : 0 ≤ t)
    {u v : unitInterval} (hu : 0 < u) (hv : 0 < v) :
    survivalCopulaFunOfSurvival (weakBivariateResidualSurvival F t)
      (fun x ↦ weakBivariateResidualSurvival F t x 0)
      (fun y ↦ weakBivariateResidualSurvival F t 0 y)
      (hF.weakBivariateResidualSurvival ht).fst_survival
      (hF.weakBivariateResidualSurvival ht).snd_survival u v =
      (timeDependentCopulaFun d hF.survivalCopula t u v : ℝ) := by
  rw [coe_timeDependentCopulaFun]
  exact survivalCopulaFunOfSurvival_distorted hF.fst_survival hF.snd_survival
    (hF.weakBivariateResidualSurvival ht).fst_survival
    (hF.weakBivariateResidualSurvival ht).snd_survival (d t) hF.survivalCopula
    (fun _ _ hx hy ↦ ((satisfiesGenWeakMO_iff_def F d).mp hd).2 ht hx hy)
    (fun x hx ↦ ((satisfiesGenWeakMO_iff_def F d).mp hd).2 ht hx le_rfl)
    (fun y hy ↦ ((satisfiesGenWeakMO_iff_def F d).mp hd).2 ht le_rfl hy)
    (fun w₁ w₂ hw₁ hw₂ ↦ by
      rw [hF.coe_survivalCopula_of_pos hw₁ hw₂, survivalCopulaFunOfSurvival_def,
        ite_eq_left ⟨hw₁, hw₂⟩])
    hu hv

/-- Time-dependent survival copula dynamics (`\label{t_cop}`, line 481) on genuine `Copula`s:
the survival copula of `weakBivariateResidualSurvival F t` equals
`timeDependentCopulaFun d hF.survivalCopula t`. -/
theorem survivalCopula_weakBivariateResidualSurvival {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t : ℝ} (ht : 0 ≤ t) (u v : unitInterval) :
    (hF.weakBivariateResidualSurvival ht).survivalCopula u v =
      (timeDependentCopulaFun d hF.survivalCopula t u v : ℝ) :=
  survivalCopula_eq_distortFun (hF.weakBivariateResidualSurvival ht) hF (d t)
    (fun _ _ hx hy ↦ ((satisfiesGenWeakMO_iff_def F d).mp hd).2 ht hx hy) u v

/-- `IsCopula` witness for `timeDependentCopulaFun d hF.survivalCopula t`. -/
theorem isCopula_timeDependentCopulaFun {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t : ℝ} (ht : 0 ≤ t) :
    IsCopula (fun u v ↦ (timeDependentCopulaFun d hF.survivalCopula t u v : ℝ)) := by
  have heq : (fun u v ↦ (timeDependentCopulaFun d hF.survivalCopula t u v : ℝ)) =
      ⇑(hF.weakBivariateResidualSurvival ht).survivalCopula := by
    ext u v
    exact (survivalCopula_weakBivariateResidualSurvival hF hd ht u v).symm
  rw [heq]
  exact (hF.weakBivariateResidualSurvival ht).survivalCopula.isCopula

/-- Bundled time-dependent distorted survival `ProbabilityTheory.Copula`
`C_t(u, v) = d_t(C(d_t^{-1}(u), d_t^{-1}(v)))` (`\label{t_cop}`, line 481). -/
def timeDependentCopula {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {d : ℝ → unitInterval ≃o unitInterval} (hd : SatisfiesGenWeakMO F d)
    {t : ℝ} (ht : 0 ≤ t) : Copula :=
  Copula.ofIsCopula (fun u v ↦ (timeDependentCopulaFun d hF.survivalCopula t u v : ℝ))
    (isCopula_timeDependentCopulaFun hF hd ht)

/-- Pointwise evaluation of `timeDependentCopula` matches `timeDependentCopulaFun`. -/
@[simp]
theorem coe_timeDependentCopula {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {d : ℝ → unitInterval ≃o unitInterval} (hd : SatisfiesGenWeakMO F d)
    {t : ℝ} (ht : 0 ≤ t) (u v : unitInterval) :
    timeDependentCopula hF hd ht u v =
      (timeDependentCopulaFun d hF.survivalCopula t u v : ℝ) :=
  Copula.ofIsCopula_apply _ _ u v

/-- Identification of `timeDependentCopula` with the residual survival copula
`(hF.weakBivariateResidualSurvival ht).survivalCopula`. -/
theorem timeDependentCopula_eq_survivalCopula {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t : ℝ} (ht : 0 ≤ t) :
    timeDependentCopula hF hd ht =
      (hF.weakBivariateResidualSurvival ht).survivalCopula := by
  ext u v
  rw [coe_timeDependentCopula, survivalCopula_weakBivariateResidualSurvival hF hd ht u v]

/-- Normalized time-dependent copula representation (`\label{c_cop}`, line 486) on genuine
`Copula`s: when `F = h ∘ G` with `h = survivalOrderIso (fun z ↦ F z z) hF.diag_survival`, the
survival copula of `weakBivariateResidualSurvival F t` equals
`Copula.distortFun (timeDistortion h t) hG.survivalCopula`. -/
theorem survivalCopula_weakBivariateResidualSurvival_eq_timeDistortion {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → ℝ → ℝ} (hG : IsStrictBivariateSurvival G)
    (hFG : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
      F x y = (survivalOrderIso (fun z ↦ F z z) hF.diag_survival (projUnit (G x y)) : ℝ))
    (u v : unitInterval) :
    (hF.weakBivariateResidualSurvival ht).survivalCopula u v =
      (Copula.distortFun (timeDistortion (survivalOrderIso (fun z ↦ F z z) hF.diag_survival) t)
        hG.survivalCopula u v : ℝ) := by
  let h : unitInterval ≃o unitInterval := survivalOrderIso (fun z ↦ F z z) hF.diag_survival
  have hC : ∀ a b : unitInterval,
      (hF.survivalCopula a b : ℝ) = (Copula.distortFun h hG.survivalCopula a b : ℝ) :=
    fun a b ↦ survivalCopula_eq_distortFun hF hG h hFG a b
  have hd_iso : d t = h.symm.trans (timeDistortion h t) := by
    ext w
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := w)) with hw0 | hw
    · rw [← hw0, unitInterval.orderIso_map_zero, unitInterval.orderIso_map_zero]
    · rw [OrderIso.trans_apply]
      exact (genWeakMO_normalized_distortion hF hd ht hw).1
  rw [survivalCopula_weakBivariateResidualSurvival hF hd ht u v]
  exact congrArg (fun x : unitInterval ↦ (x : ℝ))
    (timeDependentCopulaFun_eq_timeDistortion hC hd_iso u v)

/-- Normalized time-dependent copula representation (`\label{c_cop}`, line 486) for
`timeDependentCopula`. -/
theorem timeDependentCopula_eq_timeDistortion {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → ℝ → ℝ} (hG : IsStrictBivariateSurvival G)
    (hFG : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
      F x y = (survivalOrderIso (fun z ↦ F z z) hF.diag_survival (projUnit (G x y)) : ℝ))
    (u v : unitInterval) :
    timeDependentCopula hF hd ht u v =
      (Copula.distortFun (timeDistortion (survivalOrderIso (fun z ↦ F z z) hF.diag_survival) t)
        hG.survivalCopula u v : ℝ) := by
  rw [timeDependentCopula_eq_survivalCopula]
  exact survivalCopula_weakBivariateResidualSurvival_eq_timeDistortion hF hd ht hG hFG u v

end Papers.arxiv_2508_05079
