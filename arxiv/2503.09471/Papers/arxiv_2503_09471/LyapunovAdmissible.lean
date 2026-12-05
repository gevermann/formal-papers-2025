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

public import Papers.arxiv_2503_09471.IntegralGains

/-!
# Integral-Gain Admissibility and Conjugated Evolution Integrals

Formalizes the integral-gain admissibility predicate `IsIntegralGainAdmissible`, domain-restriction
lemmas (`restrict_admissible_data`), and measurability/continuity infrastructure for conjugated
evolution-operator Bochner integrals on `(t, ∞)` (`main.tex` lines 335–446 of
`arXiv:2503.09471v1`).

## Main declarations

* `Papers.arxiv_2503_09471.IsIntegralGainAdmissible`,
  `Papers.arxiv_2503_09471.restrict_admissible_data`,
  `Papers.arxiv_2503_09471.conjugate_setIntegral_Ioi_props`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

section LyapunovAdmissible

/-- Convergence and boundedness hypotheses on `[t₀, ∞)` for the weighted integral gains and
coupled operator Lyapunov system (`\eqref{weights_q_i}`, `\eqref{gains-ii}`, `\eqref{gains-ij}`,
`\eqref{h12}`). -/
@[expose] def IsIntegralGainAdmissible {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ : ℝ) : Prop :=
  (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₁ s * δ₁ s ^ 2) (Ioi t) volume) ∧
  (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₂ s * δ₂ s ^ 2) (Ioi t) volume) ∧
  (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₁ s * α₁ s ^ 2) (Ioi t) volume) ∧
  (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₂ s * α₂ s ^ 2) (Ioi t) volume) ∧
  BddAbove ((fun t ↦ ω₁ t * gWeight q₁ α₁ β₁ t) '' Ici t₀) ∧
  BddAbove ((fun t ↦ ω₂ t * gWeight q₂ α₂ β₂ t) '' Ici t₀) ∧
  (∀ s : ℝ, t₀ ≤ s →
    IntegrableOn (fun p ↦ α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) (Ioi s) volume) ∧
  (∀ s : ℝ, t₀ ≤ s →
    IntegrableOn (fun p ↦ α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) (Ioi s) volume) ∧
  (∀ t : ℝ, t₀ ≤ t →
    IntegrableOn (fun s ↦ α₁ s * ‖A₂₁ s‖ * β₂ s *
      ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) (Ioi t) volume) ∧
  (∀ t : ℝ, t₀ ≤ t →
    IntegrableOn (fun s ↦ α₁ s * ‖A₂₁ s‖ * β₂ s *
      ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) (Ioi t) volume) ∧
  (∀ t : ℝ, t₀ ≤ t →
    IntegrableOn (fun s ↦ α₂ s * ‖A₁₂ s‖ * β₁ s *
      ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p) (Ioi t) volume) ∧
  (∀ t : ℝ, t₀ ≤ t →
    IntegrableOn (fun s ↦ α₂ s * ‖A₁₂ s‖ * β₁ s *
      ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p) (Ioi t) volume) ∧
  BddAbove ((fun t ↦ ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
    ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p)) '' Ici t₀) ∧
  BddAbove ((fun t ↦ ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
    ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p)) '' Ici t₀) ∧
  BddAbove ((fun t ↦ ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
    ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p)) '' Ici t₀) ∧
  BddAbove ((fun t ↦ ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
    ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p)) '' Ici t₀) ∧
  (∀ t : ℝ, t₀ ≤ t →
    IntegrableOn (fun s ↦ α₁ s * α₂ s *
      (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
       ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) (Ioi t) volume)

theorem isIntegralGainAdmissible_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ : ℝ) :
    IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀ = (
      (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₁ s * δ₁ s ^ 2) (Ioi t) volume) ∧
      (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₂ s * δ₂ s ^ 2) (Ioi t) volume) ∧
      (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₁ s * α₁ s ^ 2) (Ioi t) volume) ∧
      (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ q₂ s * α₂ s ^ 2) (Ioi t) volume) ∧
      BddAbove ((fun t ↦ ω₁ t * gWeight q₁ α₁ β₁ t) '' Ici t₀) ∧
      BddAbove ((fun t ↦ ω₂ t * gWeight q₂ α₂ β₂ t) '' Ici t₀) ∧
      (∀ s : ℝ, t₀ ≤ s →
        IntegrableOn (fun p ↦ α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) (Ioi s) volume) ∧
      (∀ s : ℝ, t₀ ≤ s →
        IntegrableOn (fun p ↦ α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) (Ioi s) volume) ∧
      (∀ t : ℝ, t₀ ≤ t →
        IntegrableOn (fun s ↦ α₁ s * ‖A₂₁ s‖ * β₂ s *
          ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) (Ioi t) volume) ∧
      (∀ t : ℝ, t₀ ≤ t →
        IntegrableOn (fun s ↦ α₁ s * ‖A₂₁ s‖ * β₂ s *
          ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) (Ioi t) volume) ∧
      (∀ t : ℝ, t₀ ≤ t →
        IntegrableOn (fun s ↦ α₂ s * ‖A₁₂ s‖ * β₁ s *
          ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p) (Ioi t) volume) ∧
      (∀ t : ℝ, t₀ ≤ t →
        IntegrableOn (fun s ↦ α₂ s * ‖A₁₂ s‖ * β₁ s *
          ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p) (Ioi t) volume) ∧
      BddAbove ((fun t ↦ ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
        ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p)) '' Ici t₀) ∧
      BddAbove ((fun t ↦ ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
        ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p)) '' Ici t₀) ∧
      BddAbove ((fun t ↦ ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
        ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p)) '' Ici t₀) ∧
      BddAbove ((fun t ↦ ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
        ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p)) '' Ici t₀) ∧
      (∀ t : ℝ, t₀ ≤ t →
        IntegrableOn (fun s ↦ α₁ s * α₂ s *
          (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
           ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) (Ioi t) volume)) := rfl

theorem aestronglyMeasurable_Ioi_of_loc {G : Type*} [NormedAddCommGroup G]
    {t₀ : ℝ} {B : ℝ → G} (hB : IsLocBochnerIntegrableFrom t₀ B) :
    AEStronglyMeasurable B (volume.restrict (Ioi t₀)) := by
  have hunion : (⋃ n : ℕ, Ioc t₀ (t₀ + n + 1)) = Ioi t₀ := by
    ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt (s - t₀); ⟨n, hs, by linarith⟩⟩
  rw [← hunion, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ (hB.aestronglyMeasurable le_rfl
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).mono_set Ioc_subset_Icc_self

theorem aesm_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set ℝ} {f : ℝ → F →L[ℝ] G} {g : ℝ → E →L[ℝ] F}
    (hf : AEStronglyMeasurable f (volume.restrict s))
    (hg : AEStronglyMeasurable g (volume.restrict s)) :
    AEStronglyMeasurable (fun t ↦ f t ∘L g t) (volume.restrict s) :=
  (ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_aestronglyMeasurable₂ hf hg

theorem aesm_conj_Ioi {H_a H_b : Type*}
    [NormedAddCommGroup H_a] [InnerProductSpace ℝ H_a] [CompleteSpace H_a]
    [NormedAddCommGroup H_b] [InnerProductSpace ℝ H_b] [CompleteSpace H_b]
    {t₀ : ℝ} {A₁ : ℝ → H_a →L[ℝ] H_a} {A₂ : ℝ → H_b →L[ℝ] H_b}
    (hA₁ : IsLocBochnerIntegrableFrom t₀ A₁) (hA₂ : IsLocBochnerIntegrableFrom t₀ A₂)
    {mid : ℝ → H_b →L[ℝ] H_a} (hm_mid : AEStronglyMeasurable mid (volume.restrict (Ioi t₀))) :
    AEStronglyMeasurable (fun s ↦ (evolutionOp A₁ s t₀).adjoint ∘L mid s ∘L evolutionOp A₂ s t₀)
      (volume.restrict (Ioi t₀)) :=
  aesm_comp_clm
    (((ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_evolutionOp_fst hA₁ le_rfl)).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (aesm_comp_clm hm_mid
      (((continuousOn_evolutionOp_fst hA₂ le_rfl).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))

theorem norm_conj_op_le {H_a H_b : Type*}
    [NormedAddCommGroup H_a] [InnerProductSpace ℝ H_a] [CompleteSpace H_a]
    [NormedAddCommGroup H_b] [InnerProductSpace ℝ H_b] [CompleteSpace H_b]
    {t₀ t s : ℝ} {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁ : ℝ → H_a →L[ℝ] H_a} {A₂ : ℝ → H_b →L[ℝ] H_b}
    (hB₁ : IsDecoupledEvolutionBound t₀ A₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound t₀ A₂ α₂ β₂ γ₂ δ₂)
    (ht : t₀ ≤ t) (hs : t < s) (B : H_b →L[ℝ] H_a) {b : ℝ} (hb : ‖B‖ ≤ b) :
    ‖(evolutionOp A₁ s t).adjoint ∘L B ∘L evolutionOp A₂ s t‖ ≤
      (α₁ s * β₁ t) * (b * (α₂ s * β₂ t)) := by
  have hts := ht.trans hs.le
  have hΩ₁ := hB₁.2.2.2.2.2.1 s t ht hs.le
  have hΩ₂ := hB₂.2.2.2.2.2.1 s t ht hs.le
  have hab₁ := mul_nonneg (hB₁.2.2.2.2.1 s hts).1.le (hB₁.2.2.2.2.1 t ht).2.1.le
  have hb_nn := (norm_nonneg B).trans hb
  calc ‖(evolutionOp A₁ s t).adjoint ∘L B ∘L evolutionOp A₂ s t‖
    _ ≤ ‖(evolutionOp A₁ s t).adjoint‖ * (‖B‖ * ‖evolutionOp A₂ s t‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = ‖evolutionOp A₁ s t‖ * (‖B‖ * ‖evolutionOp A₂ s t‖) := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    _ ≤ (α₁ s * β₁ t) * (b * (α₂ s * β₂ t)) :=
        mul_le_mul hΩ₁ (mul_le_mul hb hΩ₂ (norm_nonneg _) hb_nn)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hab₁

theorem norm_add_adjoint_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (X : E →L[ℝ] E) :
    ‖X + X.adjoint‖ ≤ 2 * ‖X‖ :=
  (norm_add_le _ _).trans_eq <| by
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]; ring

theorem norm_comp5_le {E₁ E₂ E₃ E₄ E₅ E₆ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup E₅] [NormedSpace ℝ E₅] [NormedAddCommGroup E₆] [NormedSpace ℝ E₆]
    (T₁ : E₅ →L[ℝ] E₆) (T₂ : E₄ →L[ℝ] E₅) (T₃ : E₃ →L[ℝ] E₄)
    (T₄ : E₂ →L[ℝ] E₃) (T₅ : E₁ →L[ℝ] E₂)
    {b₁ b₂ b₃ b₄ b₅ : ℝ} (h₁ : ‖T₁‖ ≤ b₁) (h₂ : ‖T₂‖ ≤ b₂) (h₃ : ‖T₃‖ ≤ b₃)
    (h₄ : ‖T₄‖ ≤ b₄) (h₅ : ‖T₅‖ ≤ b₅) :
    ‖T₁ ∘L T₂ ∘L T₃ ∘L T₄ ∘L T₅‖ ≤ b₁ * b₂ * b₃ * b₄ * b₅ := by
  have hb₂ := (norm_nonneg T₂).trans h₂; have hb₃ := (norm_nonneg T₃).trans h₃
  have hb₄ := (norm_nonneg T₄).trans h₄
  have h25 := (ContinuousLinearMap.opNorm_comp_le T₂ (T₃ ∘L T₄ ∘L T₅)).trans <|
    mul_le_mul h₂ ((ContinuousLinearMap.opNorm_comp_le T₃ (T₄ ∘L T₅)).trans <|
      mul_le_mul h₃ ((ContinuousLinearMap.opNorm_comp_le T₄ T₅).trans <|
        mul_le_mul h₄ h₅ (norm_nonneg _) hb₄) (norm_nonneg _) hb₃) (norm_nonneg _) hb₂
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_mul h₁ h25 (norm_nonneg _) ((norm_nonneg T₁).trans h₁)).trans_eq (by ring)

theorem conjugate_setIntegral_Ioi_props {H_a H_b : Type*}
    [NormedAddCommGroup H_a] [InnerProductSpace ℝ H_a] [CompleteSpace H_a]
    [NormedAddCommGroup H_b] [InnerProductSpace ℝ H_b] [CompleteSpace H_b]
    {t₀ : ℝ} {A₁ : ℝ → H_a →L[ℝ] H_a} {A₂ : ℝ → H_b →L[ℝ] H_b}
    (hA₁ : IsLocBochnerIntegrableFrom t₀ A₁) (hA₂ : IsLocBochnerIntegrableFrom t₀ A₂)
    {B : ℝ → H_b →L[ℝ] H_a}
    (hG : IntegrableOn
      (fun s ↦ (evolutionOp A₁ s t₀).adjoint ∘L B s ∘L evolutionOp A₂ s t₀) (Ioi t₀) volume) :
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn
      (fun s ↦ (evolutionOp A₁ s t).adjoint ∘L B s ∘L evolutionOp A₂ s t) (Ioi t) volume) ∧
    ContinuousOn
      (fun t ↦ ∫ s in Ioi t, (evolutionOp A₁ s t).adjoint ∘L B s ∘L evolutionOp A₂ s t)
      (Ici t₀) := by
  let G : ℝ → H_b →L[ℝ] H_a := fun s ↦ (evolutionOp A₁ s t₀).adjoint ∘L B s ∘L evolutionOp A₂ s t₀
  let conjL (t : ℝ) : (H_b →L[ℝ] H_a) →L[ℝ] (H_b →L[ℝ] H_a) :=
    (ContinuousLinearMap.compL ℝ H_b H_a H_a (evolutionOp A₁ t₀ t).adjoint).comp
      ((ContinuousLinearMap.compL ℝ H_b H_b H_a).flip (evolutionOp A₂ t₀ t))
  have h_pt : ∀ t : ℝ, t₀ ≤ t → ∀ s ∈ Ioi t,
      (evolutionOp A₁ s t).adjoint ∘L B s ∘L evolutionOp A₂ s t = conjL t (G s) := by
    intro t ht s (hs : t < s)
    rw [← evolutionOp_comp hA₁ (ht.trans hs.le) le_rfl ht,
      ← evolutionOp_comp hA₂ (ht.trans hs.le) le_rfl ht, ContinuousLinearMap.adjoint_comp]; rfl
  refine ⟨fun t ht ↦ IntegrableOn.congr_fun
      ((conjL t).integrable_comp (hG.mono_set (Ioi_subset_Ioi ht)))
      (fun s hs ↦ (h_pt t ht s hs).symm) measurableSet_Ioi,
    ContinuousOn.congr (f := fun t ↦ conjL t (∫ s in Ioi t, G s)) ?_ (fun t (ht : t₀ ≤ t) ↦ by
      dsimp only; rw [setIntegral_congr_fun measurableSet_Ioi (h_pt t ht)]
      exact (conjL t).integral_comp_comm (hG.mono_set (Ioi_subset_Ioi ht)))⟩
  have hconj_cont : ContinuousOn conjL (Ici t₀) :=
    (ContinuousLinearMap.compL ℝ (H_b →L[ℝ] H_a) (H_b →L[ℝ] H_a)
      (H_b →L[ℝ] H_a)).isBoundedBilinearMap.continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ H_b H_a H_a).continuous.comp_continuousOn
        (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
          (continuousOn_evolutionOp_snd hA₁ le_rfl))).prodMk
        (((ContinuousLinearMap.compL ℝ H_b H_b H_a).flip).continuous.comp_continuousOn
          (continuousOn_evolutionOp_snd hA₂ le_rfl)))
  exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (hconj_cont.prodMk (continuousOn_setIntegral_Ioi hG))

theorem isDecoupledEvolutionBound_mono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ t₀ : ℝ} {A : ℝ → H →L[ℝ] H}
    {α β γ δ : ℝ → ℝ} (ht₀ : τ ≤ t₀) (hB : IsDecoupledEvolutionBound τ A α β γ δ) :
    IsDecoupledEvolutionBound t₀ A α β γ δ :=
  ⟨hB.1.mono (Ici_subset_Ici.mpr ht₀), hB.2.1.mono (Ici_subset_Ici.mpr ht₀),
   hB.2.2.1.mono (Ici_subset_Ici.mpr ht₀), hB.2.2.2.1.mono (Ici_subset_Ici.mpr ht₀),
   fun t ht ↦ hB.2.2.2.2.1 t (ht₀.trans ht),
   fun t s hs hst ↦ hB.2.2.2.2.2.1 t s (ht₀.trans hs) hst,
   fun t s ht hts ↦ hB.2.2.2.2.2.2 t s (ht₀.trans ht) hts⟩

theorem isAdmissibleWeight_mono {τ t₀ : ℝ} {ω : ℝ → ℝ} (ht₀ : τ ≤ t₀)
    (hω : IsAdmissibleWeight τ ω) : IsAdmissibleWeight t₀ ω :=
  ⟨hω.1.mono (Ici_subset_Ici.mpr ht₀), fun t ht ↦ hω.2 t (ht₀.trans ht)⟩

theorem restrict_admissible_data {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {τ t₀ : ℝ}
    {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    {A₁₂ : ℝ → H₂ →L[ℝ] H₁} {A₂₁ : ℝ → H₁ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
    (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂) (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁)
    (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
    (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀) :
    IsLocBochnerIntegrableFrom t₀ A₁₁ ∧ IsLocBochnerIntegrableFrom t₀ A₂₂ ∧
    IsLocBochnerIntegrableFrom t₀ A₁₂ ∧ IsLocBochnerIntegrableFrom t₀ A₂₁ ∧
    IsDecoupledEvolutionBound t₀ A₁₁ α₁ β₁ γ₁ δ₁ ∧
    IsDecoupledEvolutionBound t₀ A₂₂ α₂ β₂ γ₂ δ₂ ∧
    IsAdmissibleWeight t₀ q₁ ∧ IsAdmissibleWeight t₀ q₂ ∧
    IsAdmissibleWeight t₀ ω₁ ∧ IsAdmissibleWeight t₀ ω₂ :=
  ⟨h₁₁.mono_tau ht₀, h₂₂.mono_tau ht₀, h₁₂.mono_tau ht₀, h₂₁.mono_tau ht₀,
   isDecoupledEvolutionBound_mono ht₀ hB₁, isDecoupledEvolutionBound_mono ht₀ hB₂,
   isAdmissibleWeight_mono ht₀ hq₁, isAdmissibleWeight_mono ht₀ hq₂,
   isAdmissibleWeight_mono ht₀ hω₁, isAdmissibleWeight_mono ht₀ hω₂⟩

end LyapunovAdmissible

end Papers.arxiv_2503_09471
