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

public import «Papers».arxiv_2508_05079.SurvivalSetup

/-!
# Time-Dependent Tail Dependence Dynamics (Section 5.2, Lemmas 5.1–5.2)

This module formalizes the general tail dependence theory of Section 5.2 (`Tail dependence
coefficients`, lines 687–775) of Mulinacci and Ricci (2025), *Kaminsky Type Functional Equations
and Bivariate Residual Lifetimes Distributions* (`arXiv:2508.05079`):

* **Durante et al. (2010) distorted-copula tail dependence theorems** (lines 690–702):
  `durante_foschi_sarkoci_lower_rpow`, `durante_foschi_sarkoci_upper_rpow`,
  `durante_foschi_sarkoci_lower_exp`, and their diagonal-distortion counterparts bridging
  directly to `ProbabilityTheory.Copula`.
* **Lemma 5.1 (`\label{Lemma6}`, lines 709–733)**: lower tail dependence dynamics under
  power-law (`h(x) ~ a x^β`) and exponential-decay (`h(x) ~ d exp(-a x^{-β})`) generator
  asymptotics as `x → 0⁺`, proving `λ_L(C_t) = λ_L(C) = (λ_L(C_G))^β` in the power-law regime
  and `λ_L(C_t) = (λ_L(C))^{e^{β t}}` (vanishing when `λ_L(C_G) < 1`) in the exponential regime.
* **Lemma 5.2 (`\label{Lemma 6.3}`, lines 759–771)**: upper tail dependence dynamics for `t > 0`
  under regular variation `1 - h(x) ~ a (1 - x)^β` (`x → 1⁻`), proving
  `λ_U(C_t) = 2 - (2 - λ_U(C))^{1 / β} = λ_U(C_G)`.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Distorted Copulas and Durante–Foschi–Sarkoci Tail Dependence Theorems -/

/-- The normalized time distortion `d_t(z) = h_t(h⁻¹(z)) = h(e^{-t} h⁻¹(z)) / h(e^{-t})`
on `unitInterval` (`\label{d}`, `\label{t_cop}`). -/
def tailTimeDistortion (h : unitInterval ≃o unitInterval) (t : ℝ) :
    unitInterval ≃o unitInterval :=
  h.symm.trans (timeDistortion h t)

/-- Real coercion of `tailTimeDistortion h t z`. -/
@[simp]
theorem coe_tailTimeDistortion (h : unitInterval ≃o unitInterval) (t : ℝ) (z : unitInterval) :
    (tailTimeDistortion h t z : ℝ) =
      (h (expNegUnit t * h.symm z) : ℝ) / (h (expNegUnit t) : ℝ) :=
  coe_timeDistortion h t (h.symm z)

/-- At `t = 0`, `tailTimeDistortion h 0 = OrderIso.refl unitInterval`. -/
@[simp]
theorem tailTimeDistortion_zero (h : unitInterval ≃o unitInterval) :
    tailTimeDistortion h 0 = OrderIso.refl unitInterval := by
  ext z; simp [tailTimeDistortion]

/-- Equivalence between `d_t`-distortion of `C = h-distort C_G` and `h_t`-distortion of `C_G`
(`\label{t_cop}` and `\label{c_cop}`, lines 481–486). -/
theorem distortFun_tailTimeDistortion_comp (h : unitInterval ≃o unitInterval) (t : ℝ)
    (C_G : Copula)
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (Copula.distortFun h C_G u₂ v₂ : ℝ) - (Copula.distortFun h C_G u₂ v₁ : ℝ) -
        (Copula.distortFun h C_G u₁ v₂ : ℝ) + (Copula.distortFun h C_G u₁ v₁ : ℝ))
    (u v : unitInterval) :
    Copula.distortFun (tailTimeDistortion h t)
      (Copula.ofIsCopula (fun x y ↦ (Copula.distortFun h C_G x y : ℝ))
        ((Copula.isCopula_distortFun_iff h C_G).mpr hrect)) u v =
      Copula.distortFun (timeDistortion h t) C_G u v := by
  rw [Copula.distortFun_def, Copula.distortFun_def]
  have h1 : (tailTimeDistortion h t).symm u = h ((timeDistortion h t).symm u) := rfl
  have h2 : (tailTimeDistortion h t).symm v = h ((timeDistortion h t).symm v) := rfl
  have hC : Copula.ofIsCopula (fun x y ↦ (Copula.distortFun h C_G x y : ℝ))
      ((Copula.isCopula_distortFun_iff h C_G).mpr hrect)
      ((tailTimeDistortion h t).symm u) ((tailTimeDistortion h t).symm v) =
      (h ⟨C_G ((timeDistortion h t).symm u) ((timeDistortion h t).symm v),
        C_G.nonneg _ _, C_G.le_one _ _⟩ : ℝ) := by
    rw [Copula.ofIsCopula_apply, h1, h2, Copula.coe_distortFun, h.symm_apply_apply,
      h.symm_apply_apply]
  have hsub : (⟨Copula.ofIsCopula (fun x y ↦ (Copula.distortFun h C_G x y : ℝ))
      ((Copula.isCopula_distortFun_iff h C_G).mpr hrect)
      ((tailTimeDistortion h t).symm u) ((tailTimeDistortion h t).symm v),
      Copula.nonneg _ _ _, Copula.le_one _ _ _⟩ : unitInterval) =
      h ⟨C_G ((timeDistortion h t).symm u) ((timeDistortion h t).symm v),
        C_G.nonneg _ _, C_G.le_one _ _⟩ := by
    ext; exact hC
  rw [hsub]
  ext
  rw [coe_tailTimeDistortion, coe_timeDistortion, h.symm_apply_apply]

/-- **Durante et al. (2010), Theorem 1 (lower tail, lines 693)**: if `ψ(x) ~ b x^α` (`x → 0⁺`)
and `C` has lower tail-dependence coefficient `c`, then `Copula.distort ψ C hrect` has lower
tail-dependence coefficient `c ^ α`. -/
theorem durante_foschi_sarkoci_lower_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (projUnit x) : ℝ) / (b * x ^ α))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C : Copula}
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (Copula.distortFun ψ C u₂ v₂ : ℝ) - (Copula.distortFun ψ C u₂ v₁ : ℝ) -
        (Copula.distortFun ψ C u₁ v₂ : ℝ) + (Copula.distortFun ψ C u₁ v₁ : ℝ))
    (hC : C.HasLowerTailDep c) :
    (Copula.distort ψ C hrect).HasLowerTailDep (c ^ α) :=
  Copula.hasLowerTailDep_distort_rpow ψ hb hα
    (by simpa only [projUnit_def] using hlim) hrect hC

/-- **Durante et al. (2010), Theorem 2 (upper tail, line 694)**: if `1 - ψ(x) ~ b (1 - x)^α`
(`x → 1⁻`) and `C` has upper tail-dependence coefficient `c`, then `Copula.distort ψ C hrect` has
upper tail-dependence coefficient `2 - (2 - c) ^ α`. -/
theorem durante_foschi_sarkoci_upper_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (ψ (projUnit x) : ℝ)) / (b * (1 - x) ^ α))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1))
    {C : Copula}
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (Copula.distortFun ψ C u₂ v₂ : ℝ) - (Copula.distortFun ψ C u₂ v₁ : ℝ) -
        (Copula.distortFun ψ C u₁ v₂ : ℝ) + (Copula.distortFun ψ C u₁ v₁ : ℝ))
    (hC : C.HasUpperTailDep c) :
    (Copula.distort ψ C hrect).HasUpperTailDep (2 - (2 - c) ^ α) :=
  Copula.hasUpperTailDep_distort_rpow ψ hb hα
    (by simpa only [projUnit_def] using hlim) hrect hC

/-- **Exponential lower tail annihilation (lines 697–702)**: if `ψ(x) ~ d exp(-a x^{-β})`
(`x → 0⁺`) and `C` has lower tail-dependence coefficient `c < 1`, then `Copula.distort ψ C hrect`
has lower tail-dependence coefficient `0`. -/
theorem durante_foschi_sarkoci_lower_exp (ψ : unitInterval ≃o unitInterval)
    {a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C : Copula}
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (Copula.distortFun ψ C u₂ v₂ : ℝ) - (Copula.distortFun ψ C u₂ v₁ : ℝ) -
        (Copula.distortFun ψ C u₁ v₂ : ℝ) + (Copula.distortFun ψ C u₁ v₁ : ℝ))
    (hC : C.HasLowerTailDep c) (hc : c < 1) :
    (Copula.distort ψ C hrect).HasLowerTailDep 0 :=
  Copula.hasLowerTailDep_zero_distort_exp ψ ha hd hβ
    (by simpa only [projUnit_def] using hlim) hrect hC hc

private lemma durante_foschi_sarkoci_diag_lower_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (projUnit x) : ℝ) / (b * x ^ α))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval, C' u u = (Copula.distortFun ψ C u u : ℝ))
    (hC : C.HasLowerTailDep c) :
    C'.HasLowerTailDep (c ^ α) :=
  Copula.hasLowerTailDep_of_diag_distort_rpow ψ hb hα
    (by simpa only [projUnit_def] using hlim)
    (fun u ↦ by rw [hdiag u, Copula.coe_distortFun]) hC

private lemma durante_foschi_sarkoci_diag_upper_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (ψ (projUnit x) : ℝ)) / (b * (1 - x) ^ α))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval, C' u u = (Copula.distortFun ψ C u u : ℝ))
    (hC : C.HasUpperTailDep c) :
    C'.HasUpperTailDep (2 - (2 - c) ^ α) :=
  Copula.hasUpperTailDep_of_diag_distort_rpow ψ hb hα
    (by simpa only [projUnit_def] using hlim)
    (fun u ↦ by rw [hdiag u, Copula.coe_distortFun]) hC

private lemma durante_foschi_sarkoci_diag_lower_exp (ψ : unitInterval ≃o unitInterval)
    {a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval, C' u u = (Copula.distortFun ψ C u u : ℝ))
    (hC : C.HasLowerTailDep c) (hc : c < 1) :
    C'.HasLowerTailDep 0 :=
  Copula.hasLowerTailDep_zero_of_diag_distort_exp ψ ha hd hβ
    (by simpa only [projUnit_def] using hlim)
    (fun u ↦ by rw [hdiag u, Copula.coe_distortFun]) hC hc

/-! ### 2. Lemma 5.1 (`\label{Lemma6}`): Lower Tail Dependence Dynamics -/

private lemma coe_symm_projUnit_mem_Ioo (h : unitInterval ≃o unitInterval) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (h.symm (projUnit z) : ℝ) ∈ Set.Ioo 0 1 := by
  let z' : unitInterval := ⟨z, hz.1.le, hz.2.le⟩
  have hp : projUnit z = z' := by
    rw [projUnit_def]
    exact Set.projIcc_of_mem zero_le_one z'.2
  rw [hp]
  exact ⟨unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hz.1),
    unitInterval.coe_lt_one.mpr ((unitInterval.orderIso_lt_one_iff h.symm).mpr hz.2)⟩

private lemma tendsto_symm_projUnit_zero (h : unitInterval ≃o unitInterval) :
    Tendsto (fun z : ℝ ↦ (h.symm (projUnit z) : ℝ))
      (𝓝[Set.Ioo 0 1] 0) (𝓝[Set.Ioo 0 1] 0) := by
  have hf_cont : Continuous (fun z : ℝ ↦ (h.symm (projUnit z) : ℝ)) :=
    continuous_subtype_val.comp
      ((unitInterval.continuous_orderIso_symm h).comp continuous_projUnit)
  have hf0 : (h.symm (projUnit 0) : ℝ) = 0 := by simp
  exact (hf0 ▸ hf_cont.tendsto 0).inf
    (tendsto_principal_principal.mpr fun _ hz ↦ coe_symm_projUnit_mem_Ioo h hz)

private lemma tendsto_symm_projUnit_one (h : unitInterval ≃o unitInterval) :
    Tendsto (fun z : ℝ ↦ (h.symm (projUnit z) : ℝ))
      (𝓝[Set.Ioo 0 1] 1) (𝓝[Set.Ioo 0 1] 1) := by
  have hf_cont : Continuous (fun z : ℝ ↦ (h.symm (projUnit z) : ℝ)) :=
    continuous_subtype_val.comp
      ((unitInterval.continuous_orderIso_symm h).comp continuous_projUnit)
  have hf1 : (h.symm (projUnit 1) : ℝ) = 1 := by simp
  exact (hf1 ▸ hf_cont.tendsto 1).inf
    (tendsto_principal_principal.mpr fun _ hz ↦ coe_symm_projUnit_mem_Ioo h hz)

private lemma tendsto_expNeg_mul_zero {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun x : ℝ ↦ Real.exp (-t) * x) (𝓝[Set.Ioo 0 1] 0) (𝓝[Set.Ioo 0 1] 0) := by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ Real.exp (-t) * x) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
    intro x ⟨hx0, hx1⟩
    have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨mul_pos he_pos hx0,
      (mul_lt_mul_of_pos_left hx1 he_pos).trans_le (by simpa using he_le)⟩
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-t) * x) := continuous_const.mul continuous_id
  have h0 : Real.exp (-t) * 0 = 0 := mul_zero _
  exact (h0 ▸ hc.tendsto 0).inf (tendsto_principal_principal.mpr hmaps)

private lemma h_projUnit_symm_projUnit (h : unitInterval ≃o unitInterval) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (h (projUnit (h.symm (projUnit z) : ℝ)) : ℝ) = z := by
  have hx := coe_symm_projUnit_mem_Ioo h hz
  have hp2 : projUnit (h.symm (projUnit z) : ℝ) = h.symm (projUnit z) := by
    ext; rw [coe_projUnit_of_mem hx.1.le hx.2.le]
  rw [hp2, h.apply_symm_apply, coe_projUnit_of_mem hz.1.le hz.2.le]

/-- **Lemma 5.1 (`\label{Lemma6}`), Part 1 (asymptotic)**: if `h(x) ~ a x^β` (`a, β > 0`) as
`x → 0⁺`, then for every `t ≥ 0`, `d_t(z) ~ (e^{-β t} / h(e^{-t})) z` as `z → 0⁺`. -/
theorem lemma5_1_part1_asymp (h : unitInterval ≃o unitInterval) {a β t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t)
    (hlim : Tendsto (fun x : ℝ ↦ (h (projUnit x) : ℝ) / (a * x ^ β))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1)) :
    let b : ℝ := Real.exp (-β * t) / (h (expNegUnit t) : ℝ)
    0 < b ∧
      Tendsto (fun z : ℝ ↦ (tailTimeDistortion h t (projUnit z) : ℝ) / (b * z))
        (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
  intro b
  have hhct_pos : 0 < (h (expNegUnit t) : ℝ) :=
    unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))
  have hb_pos : 0 < b := div_pos (Real.exp_pos _) hhct_pos
  refine ⟨hb_pos, ?_⟩
  let R : ℝ → ℝ := fun x ↦ (h (projUnit x) : ℝ) / (a * x ^ β)
  let xOf : ℝ → ℝ := fun z ↦ (h.symm (projUnit z) : ℝ)
  have hnum : Tendsto (fun z : ℝ ↦ R (Real.exp (-t) * xOf z)) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) :=
    hlim.comp ((tendsto_expNeg_mul_zero ht).comp (tendsto_symm_projUnit_zero h))
  have hden : Tendsto (fun z : ℝ ↦ R (xOf z)) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) :=
    hlim.comp (tendsto_symm_projUnit_zero h)
  have hquot : Tendsto (fun z : ℝ ↦ R (Real.exp (-t) * xOf z) / R (xOf z))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hx_mem : xOf z ∈ Set.Ioo (0 : ℝ) 1 := coe_symm_projUnit_mem_Ioo h hz
  have hhz : (h (projUnit (xOf z)) : ℝ) = z := h_projUnit_symm_projUnit h hz
  have hprod_mem : Real.exp (-t) * xOf z ∈ Set.Ioo (0 : ℝ) 1 := by
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨mul_pos (Real.exp_pos _) hx_mem.1,
      (mul_lt_mul_of_pos_left hx_mem.2 (Real.exp_pos _)).trans_le (by simpa using he_le)⟩
  have hproj_prod : projUnit (Real.exp (-t) * xOf z) = expNegUnit t * projUnit (xOf z) := by
    ext
    rw [coe_projUnit_of_mem hprod_mem.1.le hprod_mem.2.le, Set.Icc.coe_mul,
      coe_expNegUnit ht, coe_projUnit_of_mem hx_mem.1.le hx_mem.2.le]
  have hproj_x : projUnit (xOf z) = h.symm (projUnit z) := by
    ext; exact coe_projUnit_of_mem hx_mem.1.le hx_mem.2.le
  have hdt_eq : (tailTimeDistortion h t (projUnit z) : ℝ) =
      (h (projUnit (Real.exp (-t) * xOf z)) : ℝ) / (h (expNegUnit t) : ℝ) := by
    rw [coe_tailTimeDistortion, hproj_prod, hproj_x]
  have hx_pow_ne : xOf z ^ β ≠ 0 := (Real.rpow_pos_of_pos hx_mem.1 β).ne'
  have he_pow : (Real.exp (-t) * xOf z) ^ β = Real.exp (-β * t) * xOf z ^ β := by
    rw [Real.mul_rpow (Real.exp_pos _).le hx_mem.1.le, ← Real.exp_mul]
    congr 2; ring
  dsimp only [R, b]
  rw [hdt_eq, hhz, he_pow]
  field_simp [ha.ne', hhct_pos.ne', hx_pow_ne, (Real.exp_pos (-β * t)).ne', hz.1.ne']

/-- **Lemma 5.1 (`\label{Lemma6}`), Part 1 (tail dependence)**: under `h(x) ~ a x^β` (`x → 0⁺`),
for every `t ≥ 0`, `λ_L(C_t) = λ_L(C) = (λ_L(C_G))^β`. -/
theorem lemma5_1_part1 (h : unitInterval ≃o unitInterval) {a β c_G t : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 0 ≤ t)
    (hlim : Tendsto (fun x : ℝ ↦ (h (projUnit x) : ℝ) / (a * x ^ β))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C_G C C_t : Copula}
    (hdiag0 : ∀ u : unitInterval, C u u = (Copula.distortFun h C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u = (Copula.distortFun (tailTimeDistortion h t) C u u : ℝ))
    (hCG : C_G.HasLowerTailDep c_G) :
    C.HasLowerTailDep (c_G ^ β) ∧ C_t.HasLowerTailDep (c_G ^ β) := by
  have hC : C.HasLowerTailDep (c_G ^ β) :=
    durante_foschi_sarkoci_diag_lower_rpow h ha hβ hlim hdiag0 hCG
  obtain ⟨hb_pos, hlim_t⟩ := lemma5_1_part1_asymp h ha ht hlim
  have hlim_t' : Tendsto (fun z : ℝ ↦ (tailTimeDistortion h t (projUnit z) : ℝ) /
      ((Real.exp (-β * t) / (h (expNegUnit t) : ℝ)) * z ^ (1 : ℝ)))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
    simpa only [Real.rpow_one] using hlim_t
  have hCt1 : C_t.HasLowerTailDep ((c_G ^ β) ^ (1 : ℝ)) :=
    durante_foschi_sarkoci_diag_lower_rpow (tailTimeDistortion h t) hb_pos zero_lt_one hlim_t'
      hdiagt hC
  rw [Real.rpow_one] at hCt1
  exact ⟨hC, hCt1⟩

/-- **Lemma 5.1 (`\label{Lemma6}`), Part 2 (asymptotic)**: if `h(x) ~ d exp(-a x^{-β})`
(`a, d, β > 0`) as `x → 0⁺`, then for every `t ≥ 0`,
`d_t(z) ~ (1 / (d^{e^{β t} - 1} h(e^{-t}))) z^{e^{β t}}` as `z → 0⁺`. -/
theorem lemma5_1_part2_asymp (h : unitInterval ≃o unitInterval) {a d β t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t)
    (hlim : Tendsto (fun x : ℝ ↦ (h (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1)) :
    let b : ℝ := 1 / (d ^ (Real.exp (β * t) - 1) * (h (expNegUnit t) : ℝ))
    0 < b ∧
      Tendsto (fun z : ℝ ↦
        (tailTimeDistortion h t (projUnit z) : ℝ) / (b * z ^ Real.exp (β * t)))
        (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
  intro b
  have hhct_pos : 0 < (h (expNegUnit t) : ℝ) :=
    unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))
  have hb_pos : 0 < b :=
    one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos hd _) hhct_pos)
  refine ⟨hb_pos, ?_⟩
  let k : ℝ := Real.exp (β * t)
  let R : ℝ → ℝ := fun x ↦ (h (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β)))
  let xOf : ℝ → ℝ := fun z ↦ (h.symm (projUnit z) : ℝ)
  have hnum : Tendsto (fun z : ℝ ↦ R (Real.exp (-t) * xOf z)) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) :=
    hlim.comp ((tendsto_expNeg_mul_zero ht).comp (tendsto_symm_projUnit_zero h))
  have hden0 : Tendsto (fun z : ℝ ↦ R (xOf z)) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) :=
    hlim.comp (tendsto_symm_projUnit_zero h)
  have hden : Tendsto (fun z : ℝ ↦ (R (xOf z)) ^ k) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ (R (xOf z)) ^ k) (𝓝[Set.Ioo 0 1] 0) (𝓝 ((1 : ℝ) ^ k)) :=
      (Real.continuousAt_rpow_const 1 k (Or.inl one_ne_zero)).tendsto.comp hden0
    rwa [Real.one_rpow] at h1
  have hquot : Tendsto (fun z : ℝ ↦ R (Real.exp (-t) * xOf z) / (R (xOf z)) ^ k)
      (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hx_mem : xOf z ∈ Set.Ioo (0 : ℝ) 1 := coe_symm_projUnit_mem_Ioo h hz
  have hhz : (h (projUnit (xOf z)) : ℝ) = z := h_projUnit_symm_projUnit h hz
  have hprod_mem : Real.exp (-t) * xOf z ∈ Set.Ioo (0 : ℝ) 1 := by
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨mul_pos (Real.exp_pos _) hx_mem.1,
      (mul_lt_mul_of_pos_left hx_mem.2 (Real.exp_pos _)).trans_le (by simpa using he_le)⟩
  have hproj_prod : projUnit (Real.exp (-t) * xOf z) = expNegUnit t * projUnit (xOf z) := by
    ext
    rw [coe_projUnit_of_mem hprod_mem.1.le hprod_mem.2.le, Set.Icc.coe_mul,
      coe_expNegUnit ht, coe_projUnit_of_mem hx_mem.1.le hx_mem.2.le]
  have hproj_x : projUnit (xOf z) = h.symm (projUnit z) := by
    ext; exact coe_projUnit_of_mem hx_mem.1.le hx_mem.2.le
  have hdt_eq : (tailTimeDistortion h t (projUnit z) : ℝ) =
      (h (projUnit (Real.exp (-t) * xOf z)) : ℝ) / (h (expNegUnit t) : ℝ) := by
    rw [coe_tailTimeDistortion, hproj_prod, hproj_x]
  have he_neg_pow : (Real.exp (-t) * xOf z) ^ (-β) = k * xOf z ^ (-β) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hx_mem.1.le, ← Real.exp_mul]
    dsimp only [k]
    congr 2; ring
  have hden_rpow : (R (xOf z)) ^ k =
      z ^ k / (d ^ k * Real.exp (-a * k * xOf z ^ (-β))) := by
    dsimp only [R]
    rw [hhz, Real.div_rpow hz.1.le (mul_pos hd (Real.exp_pos _)).le,
      Real.mul_rpow hd.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3; ring
  have hd_sub : d ^ (k - 1) = d ^ k / d := by
    rw [Real.rpow_sub hd, Real.rpow_one]
  dsimp only [b]
  rw [hdt_eq, hden_rpow, hd_sub]
  dsimp only [R]
  rw [he_neg_pow]
  have hdk_ne : d ^ k ≠ 0 := (Real.rpow_pos_of_pos hd k).ne'
  have hzk_ne : z ^ k ≠ 0 := (Real.rpow_pos_of_pos hz.1 k).ne'
  have hexp_ne : Real.exp (-a * (k * xOf z ^ (-β))) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_eq : -a * (k * xOf z ^ (-β)) = -a * k * xOf z ^ (-β) := by ring
  rw [hexp_eq]
  change (h (projUnit (Real.exp (-t) * xOf z)) : ℝ) /
      (d * Real.exp (-a * k * xOf z ^ (-β))) /
      (z ^ k / (d ^ k * Real.exp (-a * k * xOf z ^ (-β)))) =
    (h (projUnit (Real.exp (-t) * xOf z)) : ℝ) / (h (expNegUnit t) : ℝ) /
      (1 / ((d ^ k / d) * (h (expNegUnit t) : ℝ)) * z ^ k)
  field_simp [hd.ne', hhct_pos.ne', hdk_ne, hzk_ne, hexp_ne]

/-- **Lemma 5.1 (`\label{Lemma6}`), Part 2 (general tail-dependence evolution)**: under
`h(x) ~ d exp(-a x^{-β})` (`x → 0⁺`), for every `t ≥ 0`,
`λ_L(C_t) = (λ_L(C))^{e^{β t}}`. -/
theorem lemma5_1_part2_general (h : unitInterval ≃o unitInterval) {a d β c t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t)
    (hlim : Tendsto (fun x : ℝ ↦ (h (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C C_t : Copula}
    (hdiagt : ∀ u : unitInterval,
      C_t u u = (Copula.distortFun (tailTimeDistortion h t) C u u : ℝ))
    (hC : C.HasLowerTailDep c) :
    C_t.HasLowerTailDep (c ^ Real.exp (β * t)) := by
  obtain ⟨hb_pos, hlim_t⟩ := lemma5_1_part2_asymp h hd ht hlim
  exact durante_foschi_sarkoci_diag_lower_rpow (tailTimeDistortion h t) hb_pos (Real.exp_pos _)
    hlim_t hdiagt hC

/-- **Lemma 5.1 (`\label{Lemma6}`), Part 2 (annihilation when `λ_L(C_G) < 1`)**: under
`h(x) ~ d exp(-a x^{-β})` (`x → 0⁺`), if `λ_L(C_G) < 1`, then for every `t ≥ 0`,
`λ_L(C) = 0` and `λ_L(C_t) = 0`. -/
theorem lemma5_1_part2_of_lt_one (h : unitInterval ≃o unitInterval) {a d β c_G t : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β) (ht : 0 ≤ t)
    (hlim : Tendsto (fun x : ℝ ↦ (h (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C_G C C_t : Copula}
    (hdiag0 : ∀ u : unitInterval, C u u = (Copula.distortFun h C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u = (Copula.distortFun (tailTimeDistortion h t) C u u : ℝ))
    (hCG : C_G.HasLowerTailDep c_G) (hcG : c_G < 1) :
    C.HasLowerTailDep 0 ∧ C_t.HasLowerTailDep 0 := by
  have hC0 : C.HasLowerTailDep 0 :=
    durante_foschi_sarkoci_diag_lower_exp h ha hd hβ hlim hdiag0 hCG hcG
  have hCt0 : C_t.HasLowerTailDep 0 := by
    have h0 := lemma5_1_part2_general h hd ht hlim hdiagt hC0
    rwa [Real.zero_rpow (Real.exp_pos _).ne'] at h0
  exact ⟨hC0, hCt0⟩

/-- **Lemma 5.1 (`\label{Lemma6}`), Part 2 (tail dependence)**: under `h(x) ~ d exp(-a x^{-β})`
(`x → 0⁺`), `λ_L(C_t) = (λ_L(C))^{e^{β t}}` for every `t ≥ 0`; if `λ_L(C_G) < 1`, then
`λ_L(C_t) = λ_L(C) = 0`. -/
theorem lemma5_1_part2 (h : unitInterval ≃o unitInterval) {a d β c c_G t : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β) (ht : 0 ≤ t)
    (hlim : Tendsto (fun x : ℝ ↦ (h (projUnit x) : ℝ) / (d * Real.exp (-a * x ^ (-β))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C_G C C_t : Copula}
    (hdiag0 : ∀ u : unitInterval, C u u = (Copula.distortFun h C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u = (Copula.distortFun (tailTimeDistortion h t) C u u : ℝ))
    (hC : C.HasLowerTailDep c) (hCG : C_G.HasLowerTailDep c_G) (hcG : c_G < 1) :
    C_t.HasLowerTailDep (c ^ Real.exp (β * t)) ∧
      C.HasLowerTailDep 0 ∧ C_t.HasLowerTailDep 0 := by
  obtain ⟨hC0, hCt0⟩ := lemma5_1_part2_of_lt_one h ha hd hβ ht hlim hdiag0 hdiagt hCG hcG
  exact ⟨lemma5_1_part2_general h hd ht hlim hdiagt hC, hC0, hCt0⟩

/-! ### 3. Lemma 5.2 (`\label{Lemma 6.3}`): Upper Tail Dependence Dynamics -/

/-- **Lemma 5.2 (`\label{Lemma 6.3}`, asymptotic, lines 759–771)**: if `h` is differentiable on
`(0, 1)` with `h' > 0` and `1 - h(x) ~ a (1 - x)^β` (`a, β > 0`) as `x → 1⁻`, then for
every `t > 0`, `1 - d_t(z) ~ ((e^{-t} h'(e^{-t})) / (a^{1 / β} h(e^{-t}))) (1 - z)^{1 / β}`
as `z → 1⁻`. -/
theorem lemma5_2_asymp (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ) {a β t : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 0 < t)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (h (projUnit y) : ℝ)) (h' x) x)
    (hpos' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h' x)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (h (projUnit x) : ℝ)) / (a * (1 - x) ^ β))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1)) :
    let b : ℝ :=
      Real.exp (-t) * h' (Real.exp (-t)) / (a ^ (1 / β) * (h (expNegUnit t) : ℝ))
    0 < b ∧
      Tendsto (fun z : ℝ ↦
        (1 - (tailTimeDistortion h t (projUnit z) : ℝ)) / (b * (1 - z) ^ (1 / β)))
        (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
  intro b
  let ct : ℝ := Real.exp (-t)
  have hct_mem : ct ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hhct_pos : 0 < (h (expNegUnit t) : ℝ) :=
    unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))
  have ha_rpow_pos : 0 < a ^ (1 / β) := Real.rpow_pos_of_pos ha (1 / β)
  have hb_pos : 0 < b :=
    div_pos (mul_pos (Real.exp_pos _) (hpos' ct hct_mem)) (mul_pos ha_rpow_pos hhct_pos)
  refine ⟨hb_pos, ?_⟩
  let hR : ℝ → ℝ := fun y ↦ (h (projUnit y) : ℝ)
  have hslope_ct : Tendsto (fun x : ℝ ↦ (hR ct - hR (ct * x)) / (ct * (1 - x)))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (h' ct)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (hderiv ct hct_mem)
    have hmul_tend : Tendsto (fun x : ℝ ↦ ct * x) (𝓝[Set.Ioo 0 1] 1) (𝓝[≠] ct) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ ↦ ct * x) 1 :=
          (continuous_const.mul continuous_id).continuousAt
        simpa using (hc.continuousWithinAt (s := Set.Ioo (0 : ℝ) 1)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with x ⟨_, hx1⟩
        intro heq
        have h1 : x = 1 := mul_left_cancel₀ hct_mem.1.ne' (heq.trans (mul_one ct).symm)
        exact hx1.ne h1
    refine (hd.comp hmul_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x ⟨_, hx1⟩
    have hne : ct * (1 - x) ≠ 0 := mul_ne_zero hct_mem.1.ne' (sub_ne_zero.mpr hx1.ne')
    dsimp only [Function.comp_apply, hR]
    rw [slope_def_field]
    have hsub : ct * x - ct = -(ct * (1 - x)) := by ring
    rw [hsub, div_neg, ← neg_div]
    congr 1; ring
  have hinv_lim : Tendsto (fun x : ℝ ↦ (a * (1 - x) ^ β) / (1 - hR x))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
    have h1 := hlim.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with _ _
    rw [inv_div]
  have hinv_rpow : Tendsto (fun x : ℝ ↦ ((a * (1 - x) ^ β) / (1 - hR x)) ^ (1 / β))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ ((a * (1 - x) ^ β) / (1 - hR x)) ^ (1 / β))
        (𝓝[Set.Ioo 0 1] 1) (𝓝 ((1 : ℝ) ^ (1 / β))) :=
      (Real.continuousAt_rpow_const 1 (1 / β) (Or.inl one_ne_zero)).tendsto.comp hinv_lim
    rwa [Real.one_rpow] at h1
  have hprod_x : Tendsto (fun x : ℝ ↦
      (1 / (hR ct * a ^ (1 / β))) * ((hR ct - hR (ct * x)) / (ct * (1 - x))) * ct *
        ((a * (1 - x) ^ β) / (1 - hR x)) ^ (1 / β))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 b) := by
    have h1 : Tendsto (fun x : ℝ ↦
        (1 / (hR ct * a ^ (1 / β))) * ((hR ct - hR (ct * x)) / (ct * (1 - x))) * ct *
          ((a * (1 - x) ^ β) / (1 - hR x)) ^ (1 / β))
        (𝓝[Set.Ioo 0 1] 1)
        (𝓝 ((1 / (hR ct * a ^ (1 / β))) * h' ct * ct * 1)) :=
      (((tendsto_const_nhds (x := 1 / (hR ct * a ^ (1 / β)))).mul hslope_ct).mul
        (tendsto_const_nhds (x := ct))).mul hinv_rpow
    have hct_proj : hR ct = (h (expNegUnit t) : ℝ) := by
      dsimp only [hR, ct]
      congr 2
      ext
      rw [coe_projUnit_of_mem hct_mem.1.le hct_mem.2.le, coe_expNegUnit ht.le]
    have hlim_eq : 1 / (hR ct * a ^ (1 / β)) * h' ct * ct * 1 = b := by
      dsimp only [b, ct]
      rw [hct_proj]
      field_simp [hhct_pos.ne', ha_rpow_pos.ne']
    rwa [hlim_eq] at h1
  have hdiv_x : Tendsto (fun x : ℝ ↦
      ((1 / (hR ct * a ^ (1 / β))) * ((hR ct - hR (ct * x)) / (ct * (1 - x))) * ct *
        ((a * (1 - x) ^ β) / (1 - hR x)) ^ (1 / β)) / b)
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
    simpa [div_self hb_pos.ne'] using hprod_x.div_const b
  refine (hdiv_x.comp (tendsto_symm_projUnit_one h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  let x : ℝ := (h.symm (projUnit z) : ℝ)
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := coe_symm_projUnit_mem_Ioo h hz
  have hhx : hR x = z := h_projUnit_symm_projUnit h hz
  have hprod_mem : ct * x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hct_mem.1 hx_mem.1, (mul_lt_mul_of_pos_left hx_mem.2 hct_mem.1).trans_le
      (by simpa using hct_mem.2.le)⟩
  have hproj_prod : projUnit (ct * x) = expNegUnit t * projUnit x := by
    ext
    rw [coe_projUnit_of_mem hprod_mem.1.le hprod_mem.2.le, Set.Icc.coe_mul,
      coe_expNegUnit ht.le, coe_projUnit_of_mem hx_mem.1.le hx_mem.2.le]
  have hproj_x : projUnit x = h.symm (projUnit z) := by
    ext; exact coe_projUnit_of_mem hx_mem.1.le hx_mem.2.le
  have hct_proj : hR ct = (h (expNegUnit t) : ℝ) := by
    dsimp only [hR, ct]
    congr 2
    ext
    rw [coe_projUnit_of_mem hct_mem.1.le hct_mem.2.le, coe_expNegUnit ht.le]
  have hdt_eq : (tailTimeDistortion h t (projUnit z) : ℝ) = hR (ct * x) / hR ct := by
    rw [coe_tailTimeDistortion, hct_proj]
    dsimp only [hR]
    rw [hproj_prod, hproj_x]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_mem.2
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have hrpow_simpl : ((a * (1 - x) ^ β) / (1 - z)) ^ (1 / β) =
      a ^ (1 / β) * (1 - x) / (1 - z) ^ (1 / β) := by
    rw [Real.div_rpow (mul_nonneg ha.le (Real.rpow_nonneg h1x_pos.le β)) h1z_pos.le,
      Real.mul_rpow ha.le (Real.rpow_nonneg h1x_pos.le β),
      ← Real.rpow_mul h1x_pos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  dsimp only [Function.comp_apply]
  change (1 / (hR ct * a ^ (1 / β)) * ((hR ct - hR (ct * x)) / (ct * (1 - x))) * ct *
    ((a * (1 - x) ^ β) / (1 - hR x)) ^ (1 / β)) / b =
    (1 - (tailTimeDistortion h t (projUnit z) : ℝ)) / (b * (1 - z) ^ (1 / β))
  rw [hhx, hdt_eq, hrpow_simpl]
  have h1z_pow_ne : (1 - z) ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos h1z_pos (1 / β)).ne'
  have hhct_ne : hR ct ≠ 0 := hct_proj ▸ hhct_pos.ne'
  field_simp [hb_pos.ne', hhct_ne, ha_rpow_pos.ne', hct_mem.1.ne', h1x_pos.ne', h1z_pow_ne]

/-- **Lemma 5.2 (`\label{Lemma 6.3}`, upper tail dependence, lines 759–763)**: under
`1 - h(x) ~ a (1 - x)^β` (`x → 1⁻`) with `h' > 0` on `(0, 1)`, for every `t > 0`,
`λ_U(C_t) = 2 - (2 - λ_U(C))^{1 / β} = λ_U(C_G)`. -/
theorem lemma5_2 (h : unitInterval ≃o unitInterval) (h' : ℝ → ℝ) {a β c_G t : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 0 < t)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (h (projUnit y) : ℝ)) (h' x) x)
    (hpos' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h' x)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (h (projUnit x) : ℝ)) / (a * (1 - x) ^ β))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1))
    {C_G C C_t : Copula}
    (hdiag0 : ∀ u : unitInterval, C u u = (Copula.distortFun h C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u = (Copula.distortFun (tailTimeDistortion h t) C u u : ℝ))
    (hCG : C_G.HasUpperTailDep c_G) :
    C.HasUpperTailDep (2 - (2 - c_G) ^ β) ∧
      C_t.HasUpperTailDep (2 - (2 - (2 - (2 - c_G) ^ β)) ^ (1 / β)) ∧
      C_t.HasUpperTailDep c_G := by
  have hC : C.HasUpperTailDep (2 - (2 - c_G) ^ β) :=
    durante_foschi_sarkoci_diag_upper_rpow h ha hβ hlim hdiag0 hCG
  obtain ⟨hb_pos, hlim_t⟩ := lemma5_2_asymp h h' ha hβ ht hderiv hpos' hlim
  have hCt : C_t.HasUpperTailDep (2 - (2 - (2 - (2 - c_G) ^ β)) ^ (1 / β)) :=
    durante_foschi_sarkoci_diag_upper_rpow (tailTimeDistortion h t) hb_pos (one_div_pos.mpr hβ)
      hlim_t hdiagt hC
  have hcG_le1 : c_G ≤ 1 := hCG.mem_Icc.2
  have h2sub_nonneg : 0 ≤ 2 - c_G := by linarith
  have hsimpl : 2 - (2 - (2 - (2 - c_G) ^ β)) ^ (1 / β) = c_G := by
    rw [sub_sub_cancel, ← Real.rpow_mul h2sub_nonneg, mul_one_div_cancel hβ.ne', Real.rpow_one]
    ring
  have hCt' : C_t.HasUpperTailDep c_G := hsimpl ▸ hCt
  exact ⟨hC, hCt, hCt'⟩

end Papers.arxiv_2508_05079
