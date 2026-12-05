module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.LyapunovAdmissible

/-!
# Uncoupled and Off-Diagonal Lyapunov Integral Operators (`\eqref{7bis}`)

Formalizes the uncoupled diagonal operator `diagUncoupledInt`, the off-diagonal Lyapunov integral
operator `offDiagLyapunovInt`, the shared diagonal-coupling core estimate `diagCouplingInt_core`,
norm bounds, continuity, and cone positivity on `[t₀, ∞)` (`main.tex` lines 335–446 of
`arXiv:2503.09471v1`).

## Main declarations

* `Papers.arxiv_2503_09471.diagUncoupledInt`,
  `Papers.arxiv_2503_09471.offDiagLyapunovInt`,
  `Papers.arxiv_2503_09471.diagCouplingInt_core`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

section UncoupledAndCore

/-- Uncoupled diagonal Lyapunov integral operator
`\int_t^\infty q(s) \Omega(s, t)^* \Omega(s, t)\,ds` from `\eqref{7bis}`. -/
noncomputable def diagUncoupledInt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (q : ℝ → ℝ) (A : ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  ∫ s in Ioi t, q s • ((evolutionOp A s t).adjoint ∘L evolutionOp A s t)

theorem diagUncoupledInt_eq_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (q : ℝ → ℝ) (A : ℝ → H →L[ℝ] H) (t : ℝ) :
    diagUncoupledInt q A t =
      ∫ s in Ioi t, q s • ((evolutionOp A s t).adjoint ∘L evolutionOp A s t) := by
  dsimp only [diagUncoupledInt]

theorem diagUncoupledInt_props {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {t₀ : ℝ}
    {q ω α β γ δ : ℝ → ℝ} {A : ℝ → H →L[ℝ] H}
    (hA : IsLocBochnerIntegrableFrom t₀ A) (hB : IsDecoupledEvolutionBound t₀ A α β γ δ)
    (hq : IsAdmissibleWeight t₀ q) (hω : IsAdmissibleWeight t₀ ω)
    (hint : ∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q s * α s ^ 2) (Ioi t) volume)
    (hbdd : BddAbove ((fun t ↦ ω t * gWeight q α β t) '' Ici t₀)) :
    (∀ t : ℝ, t₀ ≤ t →
      IntegrableOn (fun s ↦ q s • ((evolutionOp A s t).adjoint ∘L evolutionOp A s t))
        (Ioi t) volume) ∧
    ContinuousOn (diagUncoupledInt q A) (Ici t₀) ∧
    (∀ t : ℝ, t₀ ≤ t → ‖diagUncoupledInt q A t‖ ≤ gWeight q α β t) ∧
    (∀ t : ℝ, t₀ ≤ t → ω t * ‖diagUncoupledInt q A t‖ ≤ weightedSup ω (gWeight q α β) t₀) := by
  have hpt_le : ∀ t s : ℝ, t₀ ≤ t → t < s →
      ‖(evolutionOp A s t).adjoint ∘L (q s • (1 : H →L[ℝ] H)) ∘L evolutionOp A s t‖ ≤
        β t ^ 2 * (q s * α s ^ 2) := by
    intro t s ht hs; have hts := ht.trans hs.le
    have hq_nn := (hq.2 s hts).le
    have hsm : ‖q s • (1 : H →L[ℝ] H)‖ ≤ q s := by
      rw [norm_smul, Real.norm_of_nonneg hq_nn]
      exact mul_le_of_le_one_right hq_nn ContinuousLinearMap.norm_id_le
    exact (norm_conj_op_le hB hB ht hs _ hsm).trans_eq (by ring)
  have hG_int : IntegrableOn
      (fun s ↦ (evolutionOp A s t₀).adjoint ∘L (q s • 1) ∘L evolutionOp A s t₀)
      (Ioi t₀) volume := by
    have hm_Ω := continuousOn_evolutionOp_fst hA le_rfl
    have hc : ContinuousOn
        (fun s ↦ (evolutionOp A s t₀).adjoint ∘L (q s • 1) ∘L evolutionOp A s t₀) (Ici t₀) :=
      (ContinuousLinearMap.compL ℝ H H H).isBoundedBilinearMap.continuous.comp_continuousOn
        ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hm_Ω).prodMk
          ((ContinuousLinearMap.compL ℝ H H H).isBoundedBilinearMap.continuous.comp_continuousOn
            ((hq.1.smul continuousOn_const).prodMk hm_Ω)))
    refine ((hint t₀ le_rfl).const_mul (β t₀ ^ 2)).mono'
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t₀ < s)
    exact hpt_le t₀ s le_rfl hs
  obtain ⟨hint_t, hcont⟩ := conjugate_setIntegral_Ioi_props hA hA hG_int
  have heq_f (t : ℝ) : (fun s ↦ q s • ((evolutionOp A s t).adjoint ∘L evolutionOp A s t)) =
      fun s ↦ (evolutionOp A s t).adjoint ∘L (q s • 1) ∘L evolutionOp A s t := by ext s x; simp
  have hnorm_le : ∀ t : ℝ, t₀ ≤ t → ‖diagUncoupledInt q A t‖ ≤ gWeight q α β t := by
    intro t ht; rw [diagUncoupledInt, gWeight_def]; simp_rw [heq_f t]
    calc ‖∫ s in Ioi t, (evolutionOp A s t).adjoint ∘L (q s • 1) ∘L evolutionOp A s t‖
      _ ≤ ∫ s in Ioi t, β t ^ 2 * (q s * α s ^ 2) :=
          norm_integral_le_of_norm_le ((hint t ht).const_mul (β t ^ 2)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
            exact hpt_le t s ht hs)
      _ = β t ^ 2 * ∫ s in Ioi t, q s * α s ^ 2 := integral_const_mul _ _
  exact ⟨fun t ht ↦ by rw [heq_f]; exact hint_t t ht,
    hcont.congr fun t _ ↦ by simp [diagUncoupledInt, heq_f], hnorm_le,
    fun t ht ↦ (mul_le_mul_of_nonneg_left (hnorm_le t ht) (hω.2 t ht).le).trans
      (mul_apply_le_weightedSup hbdd ht)⟩

theorem diagCouplingInt_core {H_out H_a H_b : Type*}
    [NormedAddCommGroup H_out] [InnerProductSpace ℝ H_out] [CompleteSpace H_out]
    [NormedAddCommGroup H_a] [NormedSpace ℝ H_a] [CompleteSpace H_a]
    [NormedAddCommGroup H_b] [NormedSpace ℝ H_b]
    {t₀ c₁ c₂ : ℝ} (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂)
    {α_out β_out ω_out β_other c_mid I_in₁ I_in₂ : ℝ → ℝ}
    {A_out : ℝ → H_out →L[ℝ] H_out}
    (hA_out : IsLocBochnerIntegrableFrom t₀ A_out) (hω_out : IsAdmissibleWeight t₀ ω_out)
    {mid : ℝ → H_out →L[ℝ] H_out} (hm_mid : AEStronglyMeasurable mid (volume.restrict (Ioi t₀)))
    {g : ℝ → ℝ → H_b →L[ℝ] H_a} (hg_int : ∀ s : ℝ, t₀ ≤ s → IntegrableOn (g s) (Ioi s) volume)
    (L : ℝ → ℝ → (H_b →L[ℝ] H_a) →L[ℝ] (H_out →L[ℝ] H_out))
    (hsplit : ∀ t s : ℝ, t₀ ≤ t → t < s →
      (evolutionOp A_out s t).adjoint ∘L mid s ∘L evolutionOp A_out s t =
        L t s (∫ p in Ioi s, g s p) + (L t s (∫ p in Ioi s, g s p)).adjoint)
    (hI_in₁ : ∀ s : ℝ, t₀ ≤ s → IntegrableOn I_in₁ (Ioi s) volume)
    (hI_in₂ : ∀ s : ℝ, t₀ ≤ s → IntegrableOn I_in₂ (Ioi s) volume)
    (hL_le : ∀ t s p : ℝ, t₀ ≤ t → t < s → s < p →
      ‖L t s (g s p)‖ ≤ β_out t ^ 2 * (α_out s * c_mid s * β_other s) *
        (c₁ * I_in₁ p + c₂ * I_in₂ p))
    (hint₁ : ∀ t : ℝ, t₀ ≤ t → IntegrableOn
      (fun s ↦ α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₁ p) (Ioi t) volume)
    (hint₂ : ∀ t : ℝ, t₀ ≤ t → IntegrableOn
      (fun s ↦ α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₂ p) (Ioi t) volume)
    (hbdd₁ : BddAbove ((fun t ↦ ω_out t * (β_out t ^ 2 * ∫ s in Ioi t,
      α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₁ p)) '' Ici t₀))
    (hbdd₂ : BddAbove ((fun t ↦ ω_out t * (β_out t ^ 2 * ∫ s in Ioi t,
      α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₂ p)) '' Ici t₀)) :
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn
      (fun s ↦ (evolutionOp A_out s t).adjoint ∘L mid s ∘L evolutionOp A_out s t) (Ioi t) volume) ∧
    ContinuousOn
      (fun t ↦ ∫ s in Ioi t, (evolutionOp A_out s t).adjoint ∘L mid s ∘L evolutionOp A_out s t)
      (Ici t₀) ∧
    (∀ t : ℝ, t₀ ≤ t → ω_out t *
        ‖∫ s in Ioi t, (evolutionOp A_out s t).adjoint ∘L mid s ∘L evolutionOp A_out s t‖ ≤
      c₁ * (2 * weightedSup ω_out (fun r ↦ β_out r ^ 2 * ∫ s in Ioi r,
        α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₁ p) t₀) +
      c₂ * (2 * weightedSup ω_out (fun r ↦ β_out r ^ 2 * ∫ s in Ioi r,
        α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₂ p) t₀)) := by
  let Bnd (t s : ℝ) : ℝ := 2 * β_out t ^ 2 *
    (c₁ * (α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₁ p) +
     c₂ * (α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₂ p))
  have hBnd_int (t : ℝ) (ht : t₀ ≤ t) : IntegrableOn (Bnd t) (Ioi t) volume :=
    (((hint₁ t ht).const_mul c₁).add ((hint₂ t ht).const_mul c₂)).const_mul (2 * β_out t ^ 2)
  have hpt_ae (t : ℝ) (ht : t₀ ≤ t) : ∀ᵐ s ∂volume.restrict (Ioi t),
      ‖(evolutionOp A_out s t).adjoint ∘L mid s ∘L evolutionOp A_out s t‖ ≤ Bnd t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    have hts := ht.trans hs.le
    have hdom_p : IntegrableOn (fun p ↦ β_out t ^ 2 * (α_out s * c_mid s * β_other s) *
        (c₁ * I_in₁ p + c₂ * I_in₂ p)) (Ioi s) volume :=
      (((hI_in₁ s hts).const_mul c₁).add ((hI_in₂ s hts).const_mul c₂)).const_mul
        (β_out t ^ 2 * (α_out s * c_mid s * β_other s))
    have hL_norm : ‖L t s (∫ p in Ioi s, g s p)‖ ≤ β_out t ^ 2 * (α_out s * c_mid s * β_other s) *
        (c₁ * (∫ p in Ioi s, I_in₁ p) + c₂ * (∫ p in Ioi s, I_in₂ p)) := by
      rw [← (L t s).integral_comp_comm (hg_int s hts)]
      exact (norm_integral_le_of_norm_le hdom_p (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : s < p)
        exact hL_le t s p ht hs hp)).trans_eq (by
          rw [integral_const_mul, integral_add ((hI_in₁ s hts).const_mul c₁)
            ((hI_in₂ s hts).const_mul c₂), integral_const_mul, integral_const_mul])
    rw [hsplit t s ht hs]
    exact (norm_add_adjoint_le _).trans
      ((mul_le_mul_of_nonneg_left hL_norm (by norm_num)).trans_eq (by dsimp [Bnd]; ring))
  obtain ⟨hint_t, hcont⟩ := conjugate_setIntegral_Ioi_props hA_out hA_out
    ((hBnd_int t₀ le_rfl).mono' (aesm_conj_Ioi hA_out hA_out hm_mid) (hpt_ae t₀ le_rfl))
  refine ⟨hint_t, hcont, fun t ht ↦ ?_⟩
  have h1 := mul_apply_le_weightedSup hbdd₁ ht
  have h2 := mul_apply_le_weightedSup hbdd₂ ht
  have hmul := mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (hBnd_int t ht) (hpt_ae t ht)) (hω_out.2 t ht).le
  simp only [Bnd, integral_const_mul,
    integral_add ((hint₁ t ht).const_mul c₁) ((hint₂ t ht).const_mul c₂)] at hmul
  calc ω_out t * ‖∫ s in Ioi t, (evolutionOp A_out s t).adjoint ∘L mid s ∘L evolutionOp A_out s t‖
    _ ≤ ω_out t * (2 * β_out t ^ 2 *
          (c₁ * (∫ s in Ioi t, α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₁ p) +
           c₂ * (∫ s in Ioi t, α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₂ p))) := hmul
    _ = c₁ * (2 * (ω_out t * (β_out t ^ 2 * ∫ s in Ioi t,
          α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₁ p))) +
        c₂ * (2 * (ω_out t * (β_out t ^ 2 * ∫ s in Ioi t,
          α_out s * c_mid s * β_other s * ∫ p in Ioi s, I_in₂ p))) := by ring
    _ ≤ _ := by gcongr

end UncoupledAndCore

section OffDiagAndCone

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Off-diagonal Lyapunov integral operator `P₁₂(t)` induced by `(P₁₁, P₂₂)` via the third
equation of `\eqref{7bis}`. -/
noncomputable def offDiagLyapunovInt
    (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂) (t : ℝ) : H₂ →L[ℝ] H₁ :=
  ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
    (P₁₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L P₂₂ s) ∘L evolutionOp A₂₂ s t

theorem offDiagLyapunovInt_eq_integral
    (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂) (t : ℝ) :
    offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ P₁₁ P₂₂ t =
      ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (P₁₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L P₂₂ s) ∘L evolutionOp A₂₂ s t := by
  dsimp only [offDiagLyapunovInt]

theorem offDiagMid_norm_le
    {A₁₂ : H₂ →L[ℝ] H₁} {A₂₁ : H₁ →L[ℝ] H₂} {W₁ : H₁ →L[ℝ] H₁} {W₂ : H₂ →L[ℝ] H₂}
    {f₁ f₂ : ℝ} (hW₁ : ‖W₁‖ ≤ f₁) (hW₂ : ‖W₂‖ ≤ f₂) :
    ‖W₁ ∘L A₁₂ + A₂₁.adjoint ∘L W₂‖ ≤ ‖A₁₂‖ * f₁ + ‖A₂₁‖ * f₂ :=
  (norm_add_le _ _).trans <| by
    calc ‖W₁ ∘L A₁₂‖ + ‖A₂₁.adjoint ∘L W₂‖
      _ ≤ ‖W₁‖ * ‖A₁₂‖ + ‖A₂₁.adjoint‖ * ‖W₂‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = ‖A₁₂‖ * ‖W₁‖ + ‖A₂₁‖ * ‖W₂‖ := by
          rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]; ring
      _ ≤ ‖A₁₂‖ * f₁ + ‖A₂₁‖ * f₂ := by gcongr

private lemma offDiagLyapunovInt_integrand_norm_le {t₀ t s : ℝ}
    {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂)
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂} {f₁ f₂ : ℝ → ℝ}
    (ht : t₀ ≤ t) (hs : t < s) (hW₁_le : ‖W₁ s‖ ≤ f₁ s) (hW₂_le : ‖W₂ s‖ ≤ f₂ s) :
    ‖(evolutionOp A₁₁ s t).adjoint ∘L (W₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L W₂ s) ∘L
        evolutionOp A₂₂ s t‖ ≤ β₁ t * β₂ t * (α₁ s * α₂ s * (‖A₁₂ s‖ * f₁ s + ‖A₂₁ s‖ * f₂ s)) :=
  (norm_conj_op_le hB₁ hB₂ ht hs _ (offDiagMid_norm_le hW₁_le hW₂_le)).trans_eq (by ring)

theorem offDiagLyapunovInt_props {t₀ : ℝ}
    {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hA₁₁ : IsLocBochnerIntegrableFrom t₀ A₁₁) (hA₁₂ : IsLocBochnerIntegrableFrom t₀ A₁₂)
    (hA₂₁ : IsLocBochnerIntegrableFrom t₀ A₂₁) (hA₂₂ : IsLocBochnerIntegrableFrom t₀ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂)
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hW₁_cont : ContinuousOn W₁ (Ici t₀)) (hW₂_cont : ContinuousOn W₂ (Ici t₀))
    {f₁ f₂ : ℝ → ℝ} (hW₁_le : ∀ s : ℝ, t₀ ≤ s → ‖W₁ s‖ ≤ f₁ s)
    (hW₂_le : ∀ s : ℝ, t₀ ≤ s → ‖W₂ s‖ ≤ f₂ s)
    (hf_int : ∀ t : ℝ, t₀ ≤ t →
      IntegrableOn (fun s ↦ α₁ s * α₂ s * (‖A₁₂ s‖ * f₁ s + ‖A₂₁ s‖ * f₂ s)) (Ioi t) volume) :
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (W₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L W₂ s) ∘L evolutionOp A₂₂ s t) (Ioi t) volume) ∧
    ContinuousOn (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂) (Ici t₀) ∧
    (∀ t : ℝ, t₀ ≤ t → ‖offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t‖ ≤
      β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s * (‖A₁₂ s‖ * f₁ s + ‖A₂₁ s‖ * f₂ s)) := by
  have hm_mid : AEStronglyMeasurable
      (fun s ↦ W₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L W₂ s) (volume.restrict (Ioi t₀)) :=
    (aesm_comp_clm ((hW₁_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (aestronglyMeasurable_Ioi_of_loc hA₁₂)).add
      (aesm_comp_clm (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_Ioi_of_loc hA₂₁))
        ((hW₂_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
  have hG_int : IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t₀).adjoint ∘L
      (W₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L W₂ s) ∘L evolutionOp A₂₂ s t₀) (Ioi t₀) volume := by
    refine ((hf_int t₀ le_rfl).const_mul (β₁ t₀ * β₂ t₀)).mono'
      (aesm_conj_Ioi hA₁₁ hA₂₂ hm_mid) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t₀ < s)
    exact offDiagLyapunovInt_integrand_norm_le hB₁ hB₂ le_rfl hs (hW₁_le s hs.le) (hW₂_le s hs.le)
  obtain ⟨hint_t, hcont⟩ := conjugate_setIntegral_Ioi_props hA₁₁ hA₂₂ hG_int
  refine ⟨hint_t, hcont, fun t ht ↦ ?_⟩
  rw [offDiagLyapunovInt]
  calc ‖∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
          (W₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L W₂ s) ∘L evolutionOp A₂₂ s t‖
    _ ≤ ∫ s in Ioi t, β₁ t * β₂ t * (α₁ s * α₂ s * (‖A₁₂ s‖ * f₁ s + ‖A₂₁ s‖ * f₂ s)) :=
        norm_integral_le_of_norm_le ((hf_int t ht).const_mul (β₁ t * β₂ t)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
          exact offDiagLyapunovInt_integrand_norm_le hB₁ hB₂ ht hs
            (hW₁_le s (ht.trans hs.le)) (hW₂_le s (ht.trans hs.le)))
    _ = β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s * (‖A₁₂ s‖ * f₁ s + ‖A₂₁ s‖ * f₂ s) :=
        integral_const_mul _ _

theorem offDiagLyapunovInt_props_weighted {t₀ c₁ c₂ : ℝ}
    {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ ω₁ ω₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hA₁₁ : IsLocBochnerIntegrableFrom t₀ A₁₁) (hA₁₂ : IsLocBochnerIntegrableFrom t₀ A₁₂)
    (hA₂₁ : IsLocBochnerIntegrableFrom t₀ A₂₁) (hA₂₂ : IsLocBochnerIntegrableFrom t₀ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂)
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hW₁_cont : ContinuousOn W₁ (Ici t₀)) (hW₂_cont : ContinuousOn W₂ (Ici t₀))
    (hW₁_le : ∀ s : ℝ, t₀ ≤ s → ‖W₁ s‖ ≤ c₁ / ω₁ s)
    (hW₂_le : ∀ s : ℝ, t₀ ≤ s → ‖W₂ s‖ ≤ c₂ / ω₂ s)
    (hint₁₂ : ∀ s : ℝ, t₀ ≤ s → IntegrableOn (fun p ↦ α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) (Ioi s) volume)
    (hint₂₁ : ∀ s : ℝ, t₀ ≤ s →
      IntegrableOn (fun p ↦ α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) (Ioi s) volume) :
    (∀ s : ℝ, t₀ ≤ s → IntegrableOn (fun p ↦ (evolutionOp A₁₁ p s).adjoint ∘L
      (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s) (Ioi s) volume) ∧
    ContinuousOn (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂) (Ici t₀) ∧
    (∀ s : ℝ, t₀ ≤ s → ‖offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s‖ ≤
      β₁ s * β₂ s * ((c₁ * ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) +
        c₂ * ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p)) := by
  have hsplit : (fun p ↦ α₁ p * α₂ p * (‖A₁₂ p‖ * (c₁ / ω₁ p) + ‖A₂₁ p‖ * (c₂ / ω₂ p))) =
      fun p ↦ c₁ * (α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) + c₂ * (α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) := by
    ext p; ring
  obtain ⟨hi, hc, hb⟩ := offDiagLyapunovInt_props hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁ hB₂
    hW₁_cont hW₂_cont hW₁_le hW₂_le
    (fun s hs ↦ hsplit ▸ ((hint₁₂ s hs).const_mul c₁).add ((hint₂₁ s hs).const_mul c₂))
  refine ⟨hi, hc, fun s hs ↦ (hb s hs).trans_eq ?_⟩
  rw [hsplit, integral_add ((hint₁₂ s hs).const_mul c₁) ((hint₂₁ s hs).const_mul c₂),
    integral_const_mul, integral_const_mul]

theorem isConePositiveOp_offDiagLyapunovInt {τ t₀ : ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
    (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
    (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))
    (ht₀ : τ ≤ t₀) {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hW₁_pos : ∀ s : ℝ, t₀ ≤ s → IsConePositiveOp K₁ K₁ (W₁ s))
    (hW₂_pos : ∀ s : ℝ, t₀ ≤ s → IsConePositiveOp K₂ K₂ (W₂ s)) {s : ℝ} (hs : t₀ ≤ s)
    (hint : IntegrableOn (fun p ↦ (evolutionOp A₁₁ p s).adjoint ∘L
      (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s) (Ioi s) volume) :
    IsConePositiveOp K₂ K₁ (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s) := by
  refine isConePositiveOp_setIntegral_Ioi hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae_restrict_of_subset (fun _ hp ↦ ht₀.trans (hs.trans hp.le)) hpos₁₂,
    ae_restrict_of_ae_restrict_of_subset (fun _ hp ↦ ht₀.trans (hs.trans hp.le)) hpos₂₁]
    with p (hp : s < p) hp₁₂ hp₂₁
  have hτs := ht₀.trans hs
  have hadj₂₁ : IsConePositiveOp K₂ K₁ (A₂₁ p).adjoint :=
    (isConePositiveOp_adjoint_iff hW₁.isSelfDual hW₂.isSelfDual (A₂₁ p)).mp hp₂₁
  exact ((isConePositiveOp_adjoint_iff hW₁.isSelfDual hW₁.isSelfDual _).mp
    (hW₁.evolutionOp_pos hτs hp.le)).comp
      ((((hW₁_pos p (hs.trans hp.le)).comp hp₁₂).add
        (hadj₂₁.comp (hW₂_pos p (hs.trans hp.le)))).comp (hW₂.evolutionOp_pos hτs hp.le))

theorem diagUncoupledInt_conePos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ t₀ t : ℝ} {q : ℝ → ℝ}
    {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H} (hW : IsWazewskiSystem τ A K)
    (hq : IsAdmissibleWeight t₀ q) (ht₀ : τ ≤ t₀) (ht : t₀ ≤ t)
    (hint : IntegrableOn (fun s ↦ q s • ((evolutionOp A s t).adjoint ∘L evolutionOp A s t))
      (Ioi t) volume) : IsConePositiveOp K K (diagUncoupledInt q A t) := by
  have heq : diagUncoupledInt q A t =
      ∫ s in Ioi t, (evolutionOp A s t).adjoint ∘L (q s • (1 : H →L[ℝ] H)) ∘L evolutionOp A s t :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ext x; simp
  rw [heq]
  refine isConePositiveOp_setIntegral_Ioi
    (hint.congr_fun (fun _ _ ↦ by ext x; simp) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
  have hΩ := hW.evolutionOp_pos (ht₀.trans ht) hs.le
  exact ((isConePositiveOp_adjoint_iff hW.isSelfDual hW.isSelfDual _).mp hΩ).comp
    (((isConePositiveOp_id K).smul_of_nonneg (hq.2 s (ht.trans hs.le)).le).comp hΩ)

end OffDiagAndCone

end Papers.arxiv_2503_09471
