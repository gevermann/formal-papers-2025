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

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2503_09471.LyapunovCouplingOps

/-!
# Collatz Contraction Operator for Coupled Lyapunov Equations (`\eqref{7bis}`, `\eqref{A1-A2}`)

Formalizes the coupled diagonal integral operators (`diagCouplingInt₁`, `diagCouplingInt₂`), the
Collatz fixed-point operator `collatzLyapunovOp`, and the Collatz contraction and cone-positivity
estimates on `[t₀, ∞)` for Section III (`main.tex` lines 335–446) of Atamas, Dashkovskiy, and
Slynko (`arXiv:2503.09471v1`).

## Main declarations

* `Papers.arxiv_2503_09471.collatzLyapunovOp`,
  `Papers.arxiv_2503_09471.isCollatzContraction_collatzLyapunovOp_loc`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

section LyapunovFixedPoint

section UnscaleHelpers

/-- Unscales a bounded continuous function `U : Ici t₀ →ᵇ (H →L[ℝ] H)` by `ω(s)⁻¹` on `[t₀, ∞)`,
extending by `0` outside `[t₀, ∞)`. -/
noncomputable def unscaleOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ω : ℝ → ℝ) (t₀ : ℝ) (U : Ici t₀ →ᵇ (H →L[ℝ] H)) (s : ℝ) : H →L[ℝ] H :=
  if hs : t₀ ≤ s then (ω s)⁻¹ • U ⟨s, hs⟩ else 0

theorem unscaleOp_of_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ω : ℝ → ℝ) {t₀ s : ℝ} (U : Ici t₀ →ᵇ (H →L[ℝ] H)) (hs : t₀ ≤ s) :
    unscaleOp ω t₀ U s = (ω s)⁻¹ • U ⟨s, hs⟩ := by
  dsimp only [unscaleOp]; split_ifs; rfl

theorem continuousOn_unscaleOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ω : ℝ → ℝ} {t₀ : ℝ} (hω : IsAdmissibleWeight t₀ ω) (U : Ici t₀ →ᵇ (H →L[ℝ] H)) :
    ContinuousOn (unscaleOp ω t₀ U) (Ici t₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Ici t₀).domRestrict (unscaleOp ω t₀ U) = fun t : Ici t₀ ↦ (ω t.1)⁻¹ • U t := by
    ext t x; exact congrArg (· x) (unscaleOp_of_le ω U t.2)
  rw [heq]
  exact ((continuousOn_iff_continuous_domRestrict.mp hω.1).inv₀ fun t ↦
    (hω.2 t.1 t.2).ne').smul U.continuous

theorem norm_unscaleOp_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ω : ℝ → ℝ} {t₀ s : ℝ} (hω : IsAdmissibleWeight t₀ ω)
    (U : Ici t₀ →ᵇ (H →L[ℝ] H)) (hs : t₀ ≤ s) :
    ‖unscaleOp ω t₀ U s‖ ≤ ‖U‖ / ω s := by
  rw [unscaleOp_of_le ω U hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hω.2 s hs).le),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (U.norm_coe_le_norm ⟨s, hs⟩) (inv_nonneg.mpr (hω.2 s hs).le)

private lemma unscaleOp_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ω : ℝ → ℝ) (t₀ : ℝ) (U V : Ici t₀ →ᵇ (H →L[ℝ] H)) (s : ℝ) :
    unscaleOp ω t₀ (U - V) s = unscaleOp ω t₀ U s - unscaleOp ω t₀ V s := by
  by_cases hs : t₀ ≤ s <;> simp [unscaleOp, hs, smul_sub]

private lemma unscaleOp_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ω : ℝ → ℝ) (t₀ s : ℝ) : unscaleOp ω t₀ (0 : Ici t₀ →ᵇ (H →L[ℝ] H)) s = 0 := by
  by_cases hs : t₀ ≤ s <;> simp [unscaleOp, hs]

private noncomputable def mkBoundedOnIci {H : Type*} [NormedAddCommGroup H]
    (t₀ : ℝ) (f : ℝ → H) : Ici t₀ →ᵇ H := by
  classical
  exact if h : ContinuousOn f (Ici t₀) ∧ ∃ C : ℝ, ∀ t : Ici t₀, ‖f t.1‖ ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici t₀ ↦ f t.1)
      (h.1.comp_continuous continuous_subtype_val fun t ↦ t.2)
      (Classical.choose h.2) (Classical.choose_spec h.2)
  else 0

private lemma mkBoundedOnIci_apply {H : Type*} [NormedAddCommGroup H]
    {t₀ : ℝ} {f : ℝ → H} (hf_cont : ContinuousOn f (Ici t₀))
    (hf_bdd : ∃ C : ℝ, ∀ t : Ici t₀, ‖f t.1‖ ≤ C) (t : Ici t₀) :
    mkBoundedOnIci t₀ f t = f t.1 := by
  classical
  dsimp only [mkBoundedOnIci]; split_ifs with h'; · rfl
  · exact False.elim (h' ⟨hf_cont, hf_bdd⟩)

end UnscaleHelpers

section CoupledOperators

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Coupled diagonal Lyapunov integral operator `\mathfrak{F}_1(P_{11}, P_{22})(t)` in
`\eqref{A1-A2}` obtained by substituting `P₁₂` into the first equation of `\eqref{7bis}`. -/
noncomputable def diagCouplingInt₁
    (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂) (t : ℝ) : H₁ →L[ℝ] H₁ :=
  let P₁₂ := offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ P₁₁ P₂₂
  ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
    (P₁₂ s ∘L A₂₁ s + (A₂₁ s).adjoint ∘L (P₁₂ s).adjoint) ∘L evolutionOp A₁₁ s t

/-- Coupled diagonal Lyapunov integral operator `\mathfrak{F}_2(P_{11}, P_{22})(t)` in
`\eqref{A1-A2}` obtained by substituting `P₁₂` into the second equation of `\eqref{7bis}`. -/
noncomputable def diagCouplingInt₂
    (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂) (t : ℝ) : H₂ →L[ℝ] H₂ :=
  let P₁₂ := offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ P₁₁ P₂₂
  ∫ s in Ioi t, (evolutionOp A₂₂ s t).adjoint ∘L
    ((A₁₂ s).adjoint ∘L P₁₂ s + (P₁₂ s).adjoint ∘L A₁₂ s) ∘L evolutionOp A₂₂ s t

/-- Weighted Collatz fixed-point operator on `(Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂))`
representing the coupled diagonal Lyapunov system `\eqref{A1-A2}` on `[t₀, ∞)`. -/
noncomputable def collatzLyapunovOp
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂) (t₀ : ℝ) :
    (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂)) →
      (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂)) :=
  fun U ↦
    let u₁ := unscaleOp ω₁ t₀ U.1
    let u₂ := unscaleOp ω₂ t₀ U.2
    (mkBoundedOnIci t₀ fun t ↦
        ω₁ t • (diagUncoupledInt q₁ A₁₁ t + diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ u₁ u₂ t),
     mkBoundedOnIci t₀ fun t ↦
        ω₂ t • (diagUncoupledInt q₂ A₂₂ t + diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ u₁ u₂ t))

theorem diagCouplingInt₁_props {t₀ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hA₁₁ : IsLocBochnerIntegrableFrom t₀ A₁₁) (hA₁₂ : IsLocBochnerIntegrableFrom t₀ A₁₂)
    (hA₂₁ : IsLocBochnerIntegrableFrom t₀ A₂₁) (hA₂₂ : IsLocBochnerIntegrableFrom t₀ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂)
    (hω₁ : IsAdmissibleWeight t₀ ω₁)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hW₁_cont : ContinuousOn W₁ (Ici t₀)) (hW₂_cont : ContinuousOn W₂ (Ici t₀))
    (hW₁_le : ∀ s : ℝ, t₀ ≤ s → ‖W₁ s‖ ≤ c₁ / ω₁ s)
    (hW₂_le : ∀ s : ℝ, t₀ ≤ s → ‖W₂ s‖ ≤ c₂ / ω₂ s) :
    let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s ∘L A₂₁ s +
        (A₂₁ s).adjoint ∘L (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint) ∘L
      evolutionOp A₁₁ s t) (Ioi t) volume) ∧
    ContinuousOn (diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂) (Ici t₀) ∧
    (∀ t : ℝ, t₀ ≤ t → ω₁ t * ‖diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t‖ ≤
      P 0 0 * c₁ + P 0 1 * c₂) := by
  let P₁₂ := offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂
  obtain ⟨hp₁₂_int, hcont₁₂, _⟩ := offDiagLyapunovInt_props_weighted hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁ hB₂
    hW₁_cont hW₂_cont hW₁_le hW₂_le hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
  have hm_P₁₂ : AEStronglyMeasurable P₁₂ (volume.restrict (Ioi t₀)) :=
    (hcont₁₂.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hm_A₂₁ := aestronglyMeasurable_Ioi_of_loc hA₂₁
  have hm_mid := (aesm_comp_clm hm_P₁₂ hm_A₂₁).add
    (aesm_comp_clm (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hm_A₂₁)
      (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hm_P₁₂))
  let L₁ (t s : ℝ) : (H₂ →L[ℝ] H₁) →L[ℝ] (H₁ →L[ℝ] H₁) :=
    (ContinuousLinearMap.compL ℝ H₁ H₁ H₁ (evolutionOp A₁₁ s t).adjoint).comp
      ((ContinuousLinearMap.compL ℝ H₁ H₂ H₁).flip (A₂₁ s ∘L evolutionOp A₁₁ s t))
  have hsplit : ∀ t s : ℝ, t₀ ≤ t → t < s → (evolutionOp A₁₁ s t).adjoint ∘L
      (P₁₂ s ∘L A₂₁ s + (A₂₁ s).adjoint ∘L (P₁₂ s).adjoint) ∘L evolutionOp A₁₁ s t =
      L₁ t s (∫ p in Ioi s, (evolutionOp A₁₁ p s).adjoint ∘L
        (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s) +
      (L₁ t s (∫ p in Ioi s, (evolutionOp A₁₁ p s).adjoint ∘L
        (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s)).adjoint := by
    intro t s _ _
    rw [← offDiagLyapunovInt_eq_integral A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s]
    have hadj : (L₁ t s (P₁₂ s)).adjoint = (evolutionOp A₁₁ s t).adjoint ∘L
        ((A₂₁ s).adjoint ∘L (P₁₂ s).adjoint) ∘L evolutionOp A₁₁ s t := by
      ext z; change ((evolutionOp A₁₁ s t).adjoint ∘L
        (P₁₂ s ∘L (A₂₁ s ∘L evolutionOp A₁₁ s t))).adjoint z = _
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]; rfl
    rw [hadj]; ext z
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]; rfl
  have hL_le : ∀ t s p : ℝ, t₀ ≤ t → t < s → s < p →
      ‖L₁ t s ((evolutionOp A₁₁ p s).adjoint ∘L
          (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s)‖ ≤
        β₁ t ^ 2 * (α₁ s * ‖A₂₁ s‖ * β₂ s) *
          (c₁ * (α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) + c₂ * (α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p)) := by
    intro t s p ht hs hp; have hts := ht.trans hs.le; have htp := hts.trans hp.le
    have hcol : L₁ t s ((evolutionOp A₁₁ p s).adjoint ∘L
        (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s) =
        (evolutionOp A₁₁ p t).adjoint ∘L (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L
          evolutionOp A₂₂ p s ∘L A₂₁ s ∘L evolutionOp A₁₁ s t := by
      ext z; change ((evolutionOp A₁₁ s t).adjoint ∘L (evolutionOp A₁₁ p s).adjoint) _ = _
      rw [← ContinuousLinearMap.adjoint_comp, evolutionOp_comp hA₁₁ htp hts ht]; rfl
    rw [hcol]
    have hΩ₁ := hB₁.2.2.2.2.2.1 p t ht (hs.le.trans hp.le)
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint] at hΩ₁
    exact (norm_comp5_le _ _ _ _ _ hΩ₁ (offDiagMid_norm_le (hW₁_le p htp) (hW₂_le p htp))
      (hB₂.2.2.2.2.2.1 p s hts hp.le) le_rfl (hB₁.2.2.2.2.2.1 s t ht hs.le)).trans_eq (by ring)
  obtain ⟨hi, hc, hb⟩ := diagCouplingInt_core hc₁ hc₂ hA₁₁ hω₁ hm_mid hp₁₂_int L₁ hsplit
    hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hL_le
    hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
    hadm.2.2.2.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hi, hc, fun t ht ↦ (hb t ht).trans_eq ?_⟩
  simp only [integralGainMatrix_def, mat2x2_apply_zero_zero, mat2x2_apply_zero_one,
    integralGainDiag_def, integralGainOff_def]; ring

theorem diagCouplingInt₂_props {t₀ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hA₁₁ : IsLocBochnerIntegrableFrom t₀ A₁₁) (hA₁₂ : IsLocBochnerIntegrableFrom t₀ A₁₂)
    (hA₂₁ : IsLocBochnerIntegrableFrom t₀ A₂₁) (hA₂₂ : IsLocBochnerIntegrableFrom t₀ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂)
    (hω₂ : IsAdmissibleWeight t₀ ω₂)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hW₁_cont : ContinuousOn W₁ (Ici t₀)) (hW₂_cont : ContinuousOn W₂ (Ici t₀))
    (hW₁_le : ∀ s : ℝ, t₀ ≤ s → ‖W₁ s‖ ≤ c₁ / ω₁ s)
    (hW₂_le : ∀ s : ℝ, t₀ ≤ s → ‖W₂ s‖ ≤ c₂ / ω₂ s) :
    let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₂₂ s t).adjoint ∘L
      ((A₁₂ s).adjoint ∘L offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s +
        (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint ∘L A₁₂ s) ∘L
      evolutionOp A₂₂ s t) (Ioi t) volume) ∧
    ContinuousOn (diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂) (Ici t₀) ∧
    (∀ t : ℝ, t₀ ≤ t → ω₂ t * ‖diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t‖ ≤
      P 1 0 * c₁ + P 1 1 * c₂) := by
  let P₁₂ := offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂
  obtain ⟨hp₁₂_int, hcont₁₂, _⟩ := offDiagLyapunovInt_props_weighted hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁ hB₂
    hW₁_cont hW₂_cont hW₁_le hW₂_le hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
  have hm_P₁₂ : AEStronglyMeasurable P₁₂ (volume.restrict (Ioi t₀)) :=
    (hcont₁₂.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hm_A₁₂ := aestronglyMeasurable_Ioi_of_loc hA₁₂
  have hm_mid := (aesm_comp_clm
    (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hm_A₁₂) hm_P₁₂).add
    (aesm_comp_clm (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hm_P₁₂) hm_A₁₂)
  let L₂ (t s : ℝ) : (H₂ →L[ℝ] H₁) →L[ℝ] (H₂ →L[ℝ] H₂) :=
    (ContinuousLinearMap.compL ℝ H₂ H₁ H₂ ((evolutionOp A₂₂ s t).adjoint ∘L (A₁₂ s).adjoint)).comp
      ((ContinuousLinearMap.compL ℝ H₂ H₂ H₁).flip (evolutionOp A₂₂ s t))
  have hsplit : ∀ t s : ℝ, t₀ ≤ t → t < s → (evolutionOp A₂₂ s t).adjoint ∘L
      ((A₁₂ s).adjoint ∘L P₁₂ s + (P₁₂ s).adjoint ∘L A₁₂ s) ∘L evolutionOp A₂₂ s t =
      L₂ t s (∫ p in Ioi s, (evolutionOp A₁₁ p s).adjoint ∘L
        (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s) +
      (L₂ t s (∫ p in Ioi s, (evolutionOp A₁₁ p s).adjoint ∘L
        (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s)).adjoint := by
    intro t s _ _
    rw [← offDiagLyapunovInt_eq_integral A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s]
    have hadj : (L₂ t s (P₁₂ s)).adjoint = (evolutionOp A₂₂ s t).adjoint ∘L
        ((P₁₂ s).adjoint ∘L A₁₂ s) ∘L evolutionOp A₂₂ s t := by
      ext z; change (((evolutionOp A₂₂ s t).adjoint ∘L (A₁₂ s).adjoint) ∘L
        (P₁₂ s ∘L evolutionOp A₂₂ s t)).adjoint z = _
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]; rfl
    rw [hadj]; ext z
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]; rfl
  have hL_le : ∀ t s p : ℝ, t₀ ≤ t → t < s → s < p →
      ‖L₂ t s ((evolutionOp A₁₁ p s).adjoint ∘L
          (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s)‖ ≤
        β₂ t ^ 2 * (α₂ s * ‖A₁₂ s‖ * β₁ s) *
          (c₁ * (α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p) + c₂ * (α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p)) := by
    intro t s p ht hs hp; have hts := ht.trans hs.le; have htp := hts.trans hp.le
    have hcol : L₂ t s ((evolutionOp A₁₁ p s).adjoint ∘L
        (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p s) =
        (evolutionOp A₂₂ s t).adjoint ∘L (A₁₂ s).adjoint ∘L (evolutionOp A₁₁ p s).adjoint ∘L
          (W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p) ∘L evolutionOp A₂₂ p t := by
      ext z; change (evolutionOp A₂₂ s t).adjoint ((A₁₂ s).adjoint ((evolutionOp A₁₁ p s).adjoint
        ((W₁ p ∘L A₁₂ p + (A₂₁ p).adjoint ∘L W₂ p)
          ((evolutionOp A₂₂ p s ∘L evolutionOp A₂₂ s t) z)))) = _
      rw [evolutionOp_comp hA₂₂ htp hts ht]; rfl
    rw [hcol]
    have hΩ₂_st := hB₂.2.2.2.2.2.1 s t ht hs.le
    have hΩ₁_ps := hB₁.2.2.2.2.2.1 p s hts hp.le
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint] at hΩ₂_st hΩ₁_ps
    have hA₁₂_adj : ‖(A₁₂ s).adjoint‖ ≤ ‖A₁₂ s‖ := by
      rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    exact (norm_comp5_le _ _ _ _ _ hΩ₂_st hA₁₂_adj hΩ₁_ps
      (offDiagMid_norm_le (hW₁_le p htp) (hW₂_le p htp))
      (hB₂.2.2.2.2.2.1 p t ht (hs.le.trans hp.le))).trans_eq (by ring)
  obtain ⟨hi, hc, hb⟩ := diagCouplingInt_core hc₁ hc₂ hA₂₂ hω₂ hm_mid hp₁₂_int L₂ hsplit
    (fun s hs ↦ (hadm.2.2.2.2.2.2.1 s hs).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi)
    (fun s hs ↦ (hadm.2.2.2.2.2.2.2.1 s hs).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi) hL_le
    hadm.2.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2.2.1
    hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hi, hc, fun t ht ↦ (hb t ht).trans_eq ?_⟩
  simp only [integralGainMatrix_def, mat2x2_apply_one_zero, mat2x2_apply_one_one,
    integralGainDiag_def, integralGainOff_def]; ring

theorem collatzLyapunovOp_apply {t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hA₁₁ : IsLocBochnerIntegrableFrom t₀ A₁₁) (hA₁₂ : IsLocBochnerIntegrableFrom t₀ A₁₂)
    (hA₂₁ : IsLocBochnerIntegrableFrom t₀ A₂₁) (hA₂₂ : IsLocBochnerIntegrableFrom t₀ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂)
    (hq₁ : IsAdmissibleWeight t₀ q₁) (hq₂ : IsAdmissibleWeight t₀ q₂)
    (hω₁ : IsAdmissibleWeight t₀ ω₁) (hω₂ : IsAdmissibleWeight t₀ ω₂)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    (U : (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂))) (t : Ici t₀) :
    (collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ U).1 t =
      ω₁ t.1 • (diagUncoupledInt q₁ A₁₁ t.1 + diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂
        (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) t.1) ∧
    (collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ U).2 t =
      ω₂ t.1 • (diagUncoupledInt q₂ A₂₂ t.1 + diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂
        (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) t.1) := by
  obtain ⟨_, hcu₁, _, hbu₁⟩ := diagUncoupledInt_props hA₁₁ hB₁ hq₁ hω₁
    hadm.2.2.1 hadm.2.2.2.2.1
  obtain ⟨_, hcu₂, _, hbu₂⟩ := diagUncoupledInt_props hA₂₂ hB₂ hq₂ hω₂
    hadm.2.2.2.1 hadm.2.2.2.2.2.1
  obtain ⟨_, hcc₁, hbc₁⟩ := diagCouplingInt₁_props (norm_nonneg U.1) (norm_nonneg U.2)
    hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁ hB₂ hω₁ hadm (continuousOn_unscaleOp hω₁ U.1)
    (continuousOn_unscaleOp hω₂ U.2) (fun _ hs ↦ norm_unscaleOp_le hω₁ U.1 hs)
    (fun _ hs ↦ norm_unscaleOp_le hω₂ U.2 hs)
  obtain ⟨_, hcc₂, hbc₂⟩ := diagCouplingInt₂_props (norm_nonneg U.1) (norm_nonneg U.2)
    hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁ hB₂ hω₂ hadm (continuousOn_unscaleOp hω₁ U.1)
    (continuousOn_unscaleOp hω₂ U.2) (fun _ hs ↦ norm_unscaleOp_le hω₁ U.1 hs)
    (fun _ hs ↦ norm_unscaleOp_le hω₂ U.2 hs)
  let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
  have hbd₁ : ∀ r : Ici t₀, ‖ω₁ r.1 • (diagUncoupledInt q₁ A₁₁ r.1 +
      diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) r.1)‖ ≤
      weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ + (P 0 0 * ‖U.1‖ + P 0 1 * ‖U.2‖) := fun r ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hω₁.2 r.1 r.2).le]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hω₁.2 r.1 r.2).le).trans
      (by rw [mul_add]; exact add_le_add (hbu₁ r.1 r.2) (hbc₁ r.1 r.2))
  have hbd₂ : ∀ r : Ici t₀, ‖ω₂ r.1 • (diagUncoupledInt q₂ A₂₂ r.1 +
      diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) r.1)‖ ≤
      weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ + (P 1 0 * ‖U.1‖ + P 1 1 * ‖U.2‖) := fun r ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hω₂.2 r.1 r.2).le]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hω₂.2 r.1 r.2).le).trans
      (by rw [mul_add]; exact add_le_add (hbu₂ r.1 r.2) (hbc₂ r.1 r.2))
  exact ⟨mkBoundedOnIci_apply (hω₁.1.smul (hcu₁.add hcc₁)) ⟨_, hbd₁⟩ t,
    mkBoundedOnIci_apply (hω₂.1.smul (hcu₂.add hcc₂)) ⟨_, hbd₂⟩ t⟩

theorem isCollatzContraction_collatzLyapunovOp_loc {τ t₀ : ℝ}
    {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
    (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
    (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1) :
    IsCollatzContraction (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀)
      (collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) := by
  obtain ⟨hA₁₁, hA₂₂, hA₁₂, hA₂₁, hB₁', hB₂', hq₁', hq₂', hω₁', hω₂'⟩ :=
    restrict_admissible_data h₁₁ h₂₂ h₁₂ h₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀
  let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
  have hP : ∀ i j, 0 ≤ P i j := integralGainMatrix_nonneg
    (fun t ht ↦ (hω₁'.2 t ht).le) (fun t ht ↦ (hω₂'.2 t ht).le)
    (fun t ht ↦ (hB₁'.2.2.2.2.1 t ht).1.le) (fun t ht ↦ (hB₁'.2.2.2.2.1 t ht).2.1.le)
    (fun t ht ↦ (hB₂'.2.2.2.2.1 t ht).1.le) (fun t ht ↦ (hB₂'.2.2.2.2.1 t ht).2.1.le)
  have hoff (U V : (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂)))
      (s : ℝ) (hs : t₀ ≤ s) :
      offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) s -
        offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ V.1) (unscaleOp ω₂ t₀ V.2) s =
        offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂
          (unscaleOp ω₁ t₀ (U.1 - V.1)) (unscaleOp ω₂ t₀ (U.2 - V.2)) s := by
    have hp (W : (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂))) :=
      (offDiagLyapunovInt_props_weighted hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂'
        (continuousOn_unscaleOp hω₁' W.1) (continuousOn_unscaleOp hω₂' W.2)
        (fun _ hr ↦ norm_unscaleOp_le hω₁' W.1 hr) (fun _ hr ↦ norm_unscaleOp_le hω₂' W.2 hr)
        hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1).1 s hs
    rw [offDiagLyapunovInt_eq_integral, offDiagLyapunovInt_eq_integral,
      offDiagLyapunovInt_eq_integral, ← integral_sub (hp U) (hp V)]
    refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
    ext z; simp [ContinuousLinearMap.comp_apply, unscaleOp_sub]; abel
  have hcl (W t) :=
    collatzLyapunovOp_apply hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂' hq₁' hq₂' hω₁' hω₂' hadm W t
  refine ⟨hP, hρ, fun U V ↦ ?_, fun U V ↦ ?_⟩
  · have hp₁ (W : (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂))) :=
      diagCouplingInt₁_props (norm_nonneg W.1) (norm_nonneg W.2) hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂'
        hω₁' hadm (continuousOn_unscaleOp hω₁' W.1) (continuousOn_unscaleOp hω₂' W.2)
        (fun _ hr ↦ norm_unscaleOp_le hω₁' W.1 hr) (fun _ hr ↦ norm_unscaleOp_le hω₂' W.2 hr)
    refine (BoundedContinuousFunction.norm_le (add_nonneg
      (mul_nonneg (hP 0 0) (norm_nonneg _)) (mul_nonneg (hP 0 1) (norm_nonneg _)))).mpr fun t ↦ ?_
    have hdiff : diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) t.1 -
        diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ V.1) (unscaleOp ω₂ t₀ V.2) t.1 =
        diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂
          (unscaleOp ω₁ t₀ (U.1 - V.1)) (unscaleOp ω₂ t₀ (U.2 - V.2)) t.1 := by
      rw [diagCouplingInt₁, diagCouplingInt₁, diagCouplingInt₁,
        ← integral_sub ((hp₁ U).1 t.1 t.2) ((hp₁ V).1 t.1 t.2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : t.1 < s) ↦ ?_
      have hPs := hoff U V s (t.2.trans hs.le); ext z
      simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply]; rw [← hPs]
      simp only [sub_apply, map_sub, map_add]; abel_nf
    rw [FunLike.coe_sub, Pi.sub_apply, (hcl U t).1, (hcl V t).1, smul_add, smul_add,
      add_sub_add_left_eq_sub, ← smul_sub, hdiff, norm_smul,
        Real.norm_of_nonneg (hω₁'.2 t.1 t.2).le]
    exact (hp₁ (U - V)).2.2 t.1 t.2
  · have hp₂ (W : (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂))) :=
      diagCouplingInt₂_props (norm_nonneg W.1) (norm_nonneg W.2) hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂'
        hω₂' hadm (continuousOn_unscaleOp hω₁' W.1) (continuousOn_unscaleOp hω₂' W.2)
        (fun _ hr ↦ norm_unscaleOp_le hω₁' W.1 hr) (fun _ hr ↦ norm_unscaleOp_le hω₂' W.2 hr)
    refine (BoundedContinuousFunction.norm_le (add_nonneg
      (mul_nonneg (hP 1 0) (norm_nonneg _)) (mul_nonneg (hP 1 1) (norm_nonneg _)))).mpr fun t ↦ ?_
    have hdiff : diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ U.1) (unscaleOp ω₂ t₀ U.2) t.1 -
        diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ V.1) (unscaleOp ω₂ t₀ V.2) t.1 =
        diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂
          (unscaleOp ω₁ t₀ (U.1 - V.1)) (unscaleOp ω₂ t₀ (U.2 - V.2)) t.1 := by
      rw [diagCouplingInt₂, diagCouplingInt₂, diagCouplingInt₂,
        ← integral_sub ((hp₂ U).1 t.1 t.2) ((hp₂ V).1 t.1 t.2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : t.1 < s) ↦ ?_
      have hPs := hoff U V s (t.2.trans hs.le); ext z
      simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply]; rw [← hPs]
      simp only [sub_apply, map_sub, map_add]; abel_nf
    rw [FunLike.coe_sub, Pi.sub_apply, (hcl U t).2, (hcl V t).2, smul_add, smul_add,
      add_sub_add_left_eq_sub, ← smul_sub, hdiff, norm_smul,
        Real.norm_of_nonneg (hω₂'.2 t.1 t.2).le]
    exact (hp₂ (U - V)).2.2 t.1 t.2

theorem diagCouplingInt₁_unscaleOp_zero
    (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (ω₁ ω₂ : ℝ → ℝ) (t₀ t : ℝ) :
    diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ 0) (unscaleOp ω₂ t₀ 0) t = 0 := by
  simp [diagCouplingInt₁, offDiagLyapunovInt_eq_integral, unscaleOp_zero]

theorem diagCouplingInt₂_unscaleOp_zero
    (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (ω₁ ω₂ : ℝ → ℝ) (t₀ t : ℝ) :
    diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ 0) (unscaleOp ω₂ t₀ 0) t = 0 := by
  simp [diagCouplingInt₂, offDiagLyapunovInt_eq_integral, unscaleOp_zero]

theorem diagUncoupledInt_add_diagCouplingInt₁
    {q₁ : ℝ → ℝ} {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂} {t : ℝ}
    (hu : IntegrableOn (fun s ↦ q₁ s • ((evolutionOp A₁₁ s t).adjoint ∘L evolutionOp A₁₁ s t))
      (Ioi t) volume)
    (hc : IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s ∘L A₂₁ s +
        (A₂₁ s).adjoint ∘L (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint) ∘L
      evolutionOp A₁₁ s t) (Ioi t) volume) :
    diagUncoupledInt q₁ A₁₁ t + diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t =
      ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (q₁ s • (1 : H₁ →L[ℝ] H₁) + offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s ∘L A₂₁ s +
          (A₂₁ s).adjoint ∘L (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint) ∘L
        evolutionOp A₁₁ s t := by
  rw [diagUncoupledInt_eq_integral, diagCouplingInt₁, ← integral_add hu hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ext x; simp [ContinuousLinearMap.comp_apply]; abel

theorem diagUncoupledInt_add_diagCouplingInt₂
    {q₂ : ℝ → ℝ} {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂} {t : ℝ}
    (hu : IntegrableOn (fun s ↦ q₂ s • ((evolutionOp A₂₂ s t).adjoint ∘L evolutionOp A₂₂ s t))
      (Ioi t) volume)
    (hc : IntegrableOn (fun s ↦ (evolutionOp A₂₂ s t).adjoint ∘L
      ((A₁₂ s).adjoint ∘L offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s +
        (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint ∘L A₁₂ s) ∘L
      evolutionOp A₂₂ s t) (Ioi t) volume) :
    diagUncoupledInt q₂ A₂₂ t + diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t =
      ∫ s in Ioi t, (evolutionOp A₂₂ s t).adjoint ∘L
        (q₂ s • (1 : H₂ →L[ℝ] H₂) +
          (A₁₂ s).adjoint ∘L offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s +
          (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint ∘L A₁₂ s) ∘L
        evolutionOp A₂₂ s t := by
  rw [diagUncoupledInt_eq_integral, diagCouplingInt₂, ← integral_add hu hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ext x; simp [ContinuousLinearMap.comp_apply]; abel

theorem diagCouplingInt₁_conePos {τ t₀ : ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
    (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))
    (ht₀ : τ ≤ t₀) {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hp₁₂_pos : ∀ s : ℝ, t₀ ≤ s →
      IsConePositiveOp K₂ K₁ (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s))
    {t : ℝ} (ht : t₀ ≤ t)
    (hic : IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s ∘L A₂₁ s +
        (A₂₁ s).adjoint ∘L (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint) ∘L
      evolutionOp A₁₁ s t) (Ioi t) volume) :
    IsConePositiveOp K₁ K₁ (diagCouplingInt₁ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t) := by
  refine isConePositiveOp_setIntegral_Ioi hic ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae_restrict_of_subset
    (fun _ hs ↦ ht₀.trans (ht.trans hs.le)) hpos₂₁] with s (hs : t < s) hp₂₁
  have hΩ₁ := hW₁.evolutionOp_pos (ht₀.trans ht) hs.le
  have hadj₂₁ := (isConePositiveOp_adjoint_iff hW₁.isSelfDual hW₂.isSelfDual _).mp hp₂₁
  have hp₁₂_adj := (isConePositiveOp_adjoint_iff hW₂.isSelfDual hW₁.isSelfDual _).mp
    (hp₁₂_pos s (ht.trans hs.le))
  exact ((isConePositiveOp_adjoint_iff hW₁.isSelfDual hW₁.isSelfDual _).mp hΩ₁).comp
    ((((hp₁₂_pos s (ht.trans hs.le)).comp hp₂₁).add (hadj₂₁.comp hp₁₂_adj)).comp hΩ₁)

theorem diagCouplingInt₂_conePos {τ t₀ : ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
    (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
    (ht₀ : τ ≤ t₀) {W₁ : ℝ → H₁ →L[ℝ] H₁} {W₂ : ℝ → H₂ →L[ℝ] H₂}
    (hp₁₂_pos : ∀ s : ℝ, t₀ ≤ s →
      IsConePositiveOp K₂ K₁ (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s))
    {t : ℝ} (ht : t₀ ≤ t)
    (hic : IntegrableOn (fun s ↦ (evolutionOp A₂₂ s t).adjoint ∘L
      ((A₁₂ s).adjoint ∘L offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s +
        (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ s).adjoint ∘L A₁₂ s) ∘L
      evolutionOp A₂₂ s t) (Ioi t) volume) :
    IsConePositiveOp K₂ K₂ (diagCouplingInt₂ A₁₁ A₁₂ A₂₁ A₂₂ W₁ W₂ t) := by
  refine isConePositiveOp_setIntegral_Ioi hic ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae_restrict_of_subset
    (fun _ hs ↦ ht₀.trans (ht.trans hs.le)) hpos₁₂] with s (hs : t < s) hp₁₂
  have hΩ₂ := hW₂.evolutionOp_pos (ht₀.trans ht) hs.le
  have hadj₁₂ := (isConePositiveOp_adjoint_iff hW₂.isSelfDual hW₁.isSelfDual _).mp hp₁₂
  have hp₁₂_adj := (isConePositiveOp_adjoint_iff hW₂.isSelfDual hW₁.isSelfDual _).mp
    (hp₁₂_pos s (ht.trans hs.le))
  exact ((isConePositiveOp_adjoint_iff hW₂.isSelfDual hW₂.isSelfDual _).mp hΩ₂).comp
    (((hadj₁₂.comp (hp₁₂_pos s (ht.trans hs.le))).add (hp₁₂_adj.comp hp₁₂)).comp hΩ₂)

end CoupledOperators

end LyapunovFixedPoint

end Papers.arxiv_2503_09471
