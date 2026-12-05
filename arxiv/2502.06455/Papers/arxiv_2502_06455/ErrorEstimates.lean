module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer F. AlSohaim, Ricardo Ruiz-Baier,
   Segundo Villa-Fuentes, "Analysis of a finite element method for the
   Stokes--Poisson--Boltzmann equations", arXiv:2502.06455v2, https://arxiv.org/abs/2502.06455,
   DOI: https://doi.org/10.21914/anziamproc.v66.19580. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06455.DecoupledOperators
public import Papers.arxiv_2502_06455.DiscreteWellPosedness

/-!
# Céa Quasi-Optimality for Conforming Discretizations (`arXiv:2502.06455v2`, Theorem 3)

This module formalizes the pointwise best-approximation form of Céa's quasi-optimality estimate
in `arXiv:2502.06455v2`, Section 3 (Theorem 3):

- `cea_quasi_optimality`: for conforming subspaces `V_h ≤ V`, `Q_h ≤ Q`, `Φ_h ≤ Φ₀` satisfying
  discrete Poincaré bounds and the discrete inf–sup condition `β_h > 0`,
  `‖u - u_h‖_{1,Ω} + ‖p - p_h‖_{0,Ω} + ‖ψ - ψ_h‖_{1,Ω} ≤`
  `C_Céa (‖u - v_h‖_{1,Ω} + ‖p - q_h‖_{0,Ω} + ‖ψ - φ_h‖_{1,Ω})` for all
  `(v_h, q_h, φ_h) ∈ V_h × Q_h × Φ_h`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06455

public section

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma elec_galerkin_c_bound {ε C_p C_Sob nu : ℝ}
    (hCp : 0 < C_p) (hCSob : 0 < C_Sob)
    (h : nu ≤ ε / (2 * C_p ^ 2 * C_Sob ^ 2)) :
    C_Sob ^ 2 * nu ≤ ε / (2 * C_p ^ 2) := by
  calc C_Sob ^ 2 * nu
      ≤ C_Sob ^ 2 * (ε / (2 * C_p ^ 2 * C_Sob ^ 2)) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ε / (2 * C_p ^ 2) := by field_simp [hCp.ne', hCSob.ne']

private lemma elec_galerkin_scalar_bound
    {ε C_p C_Sob K_bar norm_g norm_du norm_dφ norm_χ : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hχ : 0 < norm_χ)
    (hquad :
      (ε / (2 * C_p ^ 2)) * norm_χ ^ 2 ≤
        ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
          (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * norm_χ) :
    norm_χ ≤
      (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
        ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) * norm_du := by
  have hlin :
      (ε / (2 * C_p ^ 2)) * norm_χ ≤
        (K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
          (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du := by
    have hsq :
        ((ε / (2 * C_p ^ 2)) * norm_χ) * norm_χ ≤
        ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
          (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * norm_χ := by
      calc ((ε / (2 * C_p ^ 2)) * norm_χ) * norm_χ
          = (ε / (2 * C_p ^ 2)) * norm_χ ^ 2 := by ring
        _ ≤ ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
              (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * norm_χ := hquad
    exact le_of_mul_le_mul_right hsq hχ
  have hmul :
      ε * norm_χ ≤
        ε * ((2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
          ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) * norm_du) := by
    have h2Cp : 0 < 2 * C_p ^ 2 := by positivity
    have h1 :
        ε * norm_χ ≤
          ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
            (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * (2 * C_p ^ 2) := by
      have hlin' :
          (ε * norm_χ) / (2 * C_p ^ 2) ≤
            (K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
              (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du := by
        linarith [show (ε / (2 * C_p ^ 2)) * norm_χ = (ε * norm_χ) / (2 * C_p ^ 2) by ring]
      exact (div_le_iff₀ h2Cp).1 hlin'
    calc ε * norm_χ
        ≤ ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
            (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * (2 * C_p ^ 2) := h1
      _ = ε * ((2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
            ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) * norm_du) := by
          field_simp [hε.ne']
          ring
  exact le_of_mul_le_mul_left hmul hε

private lemma elec_galerkin_rhs_combine
    {lhs a₁ a₂ a₃ a₄ b₁ K_bar ε C_p C_Sob norm_dφ norm_du norm_g norm_χ : ℝ}
    (hlhs : lhs ≤ a₁ + a₂ + a₃ + a₄)
    (ha₁ : |a₁| ≤ K_bar * norm_dφ * norm_χ)
    (ha₂ : |a₂| ≤ (ε / (2 * C_p ^ 2)) * norm_dφ * norm_χ)
    (ha₃ : |a₃| ≤ ε * norm_dφ * norm_χ)
    (ha₄ : |a₄| ≤ (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du * norm_χ)
    (hb₁ : b₁ ≤ lhs) :
    b₁ ≤
      ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
        (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * norm_χ := by
  have h1 : a₁ + a₂ + a₃ + a₄ ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
    add_le_add (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _))
      (le_abs_self _)
  have h2 : |a₁| + |a₂| + |a₃| + |a₄| ≤
      ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
        (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * norm_χ := by
    linarith [show ((K_bar + ε / (2 * C_p ^ 2) + ε) * norm_dφ +
      (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du) * norm_χ =
      K_bar * norm_dφ * norm_χ + (ε / (2 * C_p ^ 2)) * norm_dφ * norm_χ +
        ε * norm_dφ * norm_χ +
        (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * norm_g)) * norm_du * norm_χ by ring]
  exact hb₁.trans (hlhs.trans (h1.trans h2))

private lemma flowPressure_rhs_combine
    {r₁ r₂ d a E_bar C_Sob norm_u₂ K_bar norm_dψ μ C_p norm_du norm_vh : ℝ}
    (hr : |r₁ - r₂| ≤ K_bar * E_bar * norm_dψ * norm_vh)
    (hd : |d| ≤ C_Sob ^ 2 * E_bar * norm_dψ * norm_u₂ * norm_vh)
    (ha : |a| ≤ (μ + μ / (2 * C_p ^ 2)) * norm_du * norm_vh) :
    |(r₁ - r₂) - d - a| ≤
      (E_bar * (C_Sob ^ 2 * norm_u₂ + K_bar) * norm_dψ +
        (μ + μ / (2 * C_p ^ 2)) * norm_du) * norm_vh := by
  have h1 := abs_sub (r₁ - r₂ - d) a
  have h2 := abs_sub (r₁ - r₂) d
  linarith [show (E_bar * (C_Sob ^ 2 * norm_u₂ + K_bar) * norm_dψ +
    (μ + μ / (2 * C_p ^ 2)) * norm_du) * norm_vh =
    K_bar * E_bar * norm_dψ * norm_vh + C_Sob ^ 2 * E_bar * norm_dψ * norm_u₂ * norm_vh +
      (μ + μ / (2 * C_p ^ 2)) * norm_du * norm_vh by ring]

private lemma diffusionBilin_sub_left (ε : ℝ) (ψ₁ ψ₂ φ : SobolevH1 Ω) :
    diffusionBilin ε (ψ₁ - ψ₂) φ = diffusionBilin ε ψ₁ φ - diffusionBilin ε ψ₂ φ :=
  congrFun (congrArg DFunLike.coe (map_sub (diffusionBilin ε) ψ₁ ψ₂)) φ

private lemma divPressureBilinSub_flip_apply
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_space : Submodule ℝ (SobolevL2 Ω)) (v : V) (q : Q_space) :
    ((divPressureBilinSub V Q_space).flip q) v = divPressureBilin v.1 q.1 := by
  rw [ContinuousLinearMap.flip_apply, divPressureBilinSub_apply]

/-- Galerkin electrostatic error estimate: for any `φ_h ∈ Φ_h`,
`‖ψ - ψ_h‖_{1,Ω} ≤ C_ψ ‖ψ - φ_h‖_{1,Ω} + (4 C_p^4 C_Sob^2 / ε^2) ‖g‖_{0,Ω} ‖u - u_h‖_{1,Ω}`. -/
private lemma elec_galerkin_error_le {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ_h : Submodule ℝ (SobolevH1 Ω)}
    (hΦsub : Φ_h ≤ Φ₀)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hpoinΦh : ∀ φ_h ∈ Φ_h, ‖φ_h‖ ≤ C_p * ‖TauCeti.W1p.gradient φ_h‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u : V} {ψ : Φ₀} (huW : u ∈ velocityBallSet V ε C_p C_Sob)
    (hψ_eq : ∀ φ : Φ₀,
      ⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
        advectionForm u.1 ψ.1 φ.1 + diffusionBilin ε ψ.1 φ.1 =
        potentialRhsFunctional g φ.1)
    {u_h : V_h} {ψ_h : Φ_h} (huhW : u_h ∈ velocityBallSet V_h ε C_p C_Sob)
    (hψh_eq : ∀ φ_h : Φ_h,
      ⟪chargePotentialL2 κ ψ_h.1, TauCeti.W1p.value φ_h.1⟫_ℝ +
        advectionForm u_h.1 ψ_h.1 φ_h.1 + diffusionBilin ε ψ_h.1 φ_h.1 =
        potentialRhsFunctional g φ_h.1)
    (φ_h : Φ_h) :
    ‖(ψ : SobolevH1 Ω) - ψ_h‖ ≤
      (1 + (2 * C_p ^ 2 / ε) * (κ.upperConst + ε / (2 * C_p ^ 2) + ε)) *
          ‖(ψ : SobolevH1 Ω) - φ_h‖ +
        ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * ‖g‖) *
          ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ := by
  have hCSob_pos : 0 < C_Sob := hSob.1
  have hψ_op : ψ = elecSolutionOp hε hCp hSob hpoinΦ κ g huW :=
    eq_elecSolutionOp hε hCp hSob hpoinΦ κ g huW hψ_eq
  have hψ_stab : ‖(ψ : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ := by
    rw [hψ_op]
    exact norm_elecSolutionOp_le hε hCp hSob hpoinΦ κ g huW
  have hχ_bound :
      ‖φ_h.1 - ψ_h.1‖ ≤
        (2 * C_p ^ 2 / ε) * (κ.upperConst + ε / (2 * C_p ^ 2) + ε) *
            ‖ψ.1 - φ_h.1‖ +
          ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * ‖g‖) *
            ‖u.1 - u_h.1‖ := by
    by_cases hχ0 : (φ_h - ψ_h : Φ_h) = 0
    · have hval0 : φ_h.1 - ψ_h.1 = 0 := congrArg Subtype.val hχ0
      rw [hval0, norm_zero]
      have := κ.upperConst_pos.le
      positivity
    · have hχ_pos : 0 < ‖φ_h.1 - ψ_h.1‖ :=
        norm_pos_iff.mpr fun h ↦ hχ0 (sub_eq_zero.mpr (Subtype.ext (sub_eq_zero.mp h)))
      have hmon :
          (ε / (2 * C_p ^ 2)) * ‖φ_h.1 - ψ_h.1‖ ^ 2 ≤
            ⟪chargePotentialL2 κ φ_h.1 - chargePotentialL2 κ ψ_h.1,
                TauCeti.W1p.value (φ_h.1 - ψ_h.1)⟫_ℝ +
              advectionForm u_h.1 (φ_h.1 - ψ_h.1) (φ_h.1 - ψ_h.1) +
              diffusionBilin ε (φ_h.1 - ψ_h.1) (φ_h.1 - ψ_h.1) :=
        strong_monotonicity_elecForm hε hCp hSob hpoinΦh κ huhW (ψ₁ := φ_h) (ψ₂ := ψ_h)
      have heq_c := hψ_eq ⟨(φ_h - ψ_h : Φ_h).1, hΦsub (φ_h - ψ_h).2⟩
      have heq_d := hψh_eq (φ_h - ψ_h)
      have horth :
          inner ℝ (chargePotentialL2 κ φ_h.1 - chargePotentialL2 κ ψ_h.1)
              (TauCeti.W1p.value (φ_h.1 - ψ_h.1)) +
            advectionForm u_h.1 (φ_h.1 - ψ_h.1) (φ_h.1 - ψ_h.1) +
            diffusionBilin ε (φ_h.1 - ψ_h.1) (φ_h.1 - ψ_h.1) =
            inner ℝ (chargePotentialL2 κ φ_h.1 - chargePotentialL2 κ ψ.1)
                (TauCeti.W1p.value (φ_h.1 - ψ_h.1)) +
              advectionForm u_h.1 (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1) +
              diffusionBilin ε (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1) +
              advectionForm (u_h.1 - u.1) ψ.1 (φ_h.1 - ψ_h.1) := by
        have hadv_a := advectionForm_sub_trial hSob u_h.1 φ_h.1 ψ_h.1 (φ_h.1 - ψ_h.1)
        have hadv_b := advectionForm_sub_trial hSob u_h.1 φ_h.1 ψ.1 (φ_h.1 - ψ_h.1)
        have hadv2 := advectionForm_sub_vel hSob u_h.1 u.1 ψ.1 (φ_h.1 - ψ_h.1)
        have hdiff_a := diffusionBilin_sub_left ε φ_h.1 ψ_h.1 (φ_h.1 - ψ_h.1)
        have hdiff_b := diffusionBilin_sub_left ε φ_h.1 ψ.1 (φ_h.1 - ψ_h.1)
        have hin_a := inner_sub_left (𝕜 := ℝ)
          (chargePotentialL2 κ φ_h.1) (chargePotentialL2 κ ψ_h.1)
          (TauCeti.W1p.value (φ_h.1 - ψ_h.1))
        have hin_b := inner_sub_left (𝕜 := ℝ)
          (chargePotentialL2 κ φ_h.1) (chargePotentialL2 κ ψ.1)
          (TauCeti.W1p.value (φ_h.1 - ψ_h.1))
        linear_combination heq_c - heq_d + hin_a - hin_b + hadv_a - hadv_b - hadv2 +
          hdiff_a - hdiff_b
      have hc_coef : C_Sob ^ 2 * ‖u_h.1‖ ≤ ε / (2 * C_p ^ 2) :=
        elec_galerkin_c_bound hCp hCSob_pos (mem_velocityBallSet_iff.mp huhW)
      have h1_raw :
          |inner ℝ (chargePotentialL2 κ φ_h.1 - chargePotentialL2 κ ψ.1)
              (TauCeti.W1p.value (φ_h.1 - ψ_h.1))| ≤
            κ.upperConst * ‖ψ.1 - φ_h.1‖ * ‖φ_h.1 - ψ_h.1‖ :=
        ((abs_real_inner_le_norm (chargePotentialL2 κ φ_h.1 - chargePotentialL2 κ ψ.1)
          (TauCeti.W1p.value (φ_h.1 - ψ_h.1))).trans
          (mul_le_mul (norm_chargePotentialL2_sub_le κ φ_h.1 ψ.1)
            (TauCeti.W1p.norm_value_le (φ_h.1 - ψ_h.1)) (norm_nonneg _)
            (mul_nonneg κ.upperConst_pos.le (norm_nonneg _)))).trans_eq
          (congrArg (fun r ↦ κ.upperConst * r * ‖φ_h.1 - ψ_h.1‖) (norm_sub_rev φ_h.1 ψ.1))
      have h2_raw :
          |advectionForm u_h.1 (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1)| ≤
            C_Sob ^ 2 * ‖u_h.1‖ * ‖ψ.1 - φ_h.1‖ * ‖φ_h.1 - ψ_h.1‖ :=
        (abs_advectionForm_le hSob u_h.1 (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1)).trans_eq
          (congrArg (fun r ↦ C_Sob ^ 2 * ‖u_h.1‖ * r * ‖φ_h.1 - ψ_h.1‖)
            (norm_sub_rev φ_h.1 ψ.1))
      have h3_raw :
          |diffusionBilin ε (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1)| ≤
            ε * ‖ψ.1 - φ_h.1‖ * ‖φ_h.1 - ψ_h.1‖ :=
        (abs_diffusionBilin_le (Ω := Ω) hε.le (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1)).trans_eq
          (congrArg (fun r ↦ ε * r * ‖φ_h.1 - ψ_h.1‖) (norm_sub_rev φ_h.1 ψ.1))
      have h4_raw :
          |advectionForm (u_h.1 - u.1) ψ.1 (φ_h.1 - ψ_h.1)| ≤
            C_Sob ^ 2 * ‖u.1 - u_h.1‖ * ‖ψ.1‖ * ‖φ_h.1 - ψ_h.1‖ :=
        (abs_advectionForm_le hSob (u_h.1 - u.1) ψ.1 (φ_h.1 - ψ_h.1)).trans_eq
          (congrArg (fun r ↦ C_Sob ^ 2 * r * ‖ψ.1‖ * ‖φ_h.1 - ψ_h.1‖)
            (norm_sub_rev u_h.1 u.1))
      have hndφ_nn : 0 ≤ ‖ψ.1 - φ_h.1‖ := norm_nonneg _
      have hndu_nn : 0 ≤ ‖u.1 - u_h.1‖ := norm_nonneg _
      have hnχ_nn : 0 ≤ ‖φ_h.1 - ψ_h.1‖ := norm_nonneg _
      have ht2 :
          |advectionForm u_h.1 (φ_h.1 - ψ.1) (φ_h.1 - ψ_h.1)| ≤
          (ε / (2 * C_p ^ 2)) * ‖ψ.1 - φ_h.1‖ * ‖φ_h.1 - ψ_h.1‖ :=
        h2_raw.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_coef hndφ_nn) hnχ_nn)
      have ht4 :
          |advectionForm (u_h.1 - u.1) ψ.1 (φ_h.1 - ψ_h.1)| ≤
          (C_Sob ^ 2 * ((2 * C_p ^ 2 / ε) * ‖g‖)) *
            ‖u.1 - u_h.1‖ * ‖φ_h.1 - ψ_h.1‖ :=
        h4_raw.trans
          (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hψ_stab
              (mul_nonneg (sq_nonneg C_Sob) hndu_nn)).trans_eq (by ring))
            hnχ_nn)
      have hquad := elec_galerkin_rhs_combine horth.le h1_raw ht2 h3_raw ht4 hmon
      exact elec_galerkin_scalar_bound hε hCp hχ_pos hquad
  change ‖ψ.1 - ψ_h.1‖ ≤
    (1 + (2 * C_p ^ 2 / ε) * (κ.upperConst + ε / (2 * C_p ^ 2) + ε)) * ‖ψ.1 - φ_h.1‖ +
      ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * ‖g‖) * ‖u.1 - u_h.1‖
  have hsplit : ψ.1 - ψ_h.1 = (ψ.1 - φ_h.1) + (φ_h.1 - ψ_h.1) := by abel
  calc ‖ψ.1 - ψ_h.1‖
      = ‖(ψ.1 - φ_h.1) + (φ_h.1 - ψ_h.1)‖ := congrArg norm hsplit
    _ ≤ ‖ψ.1 - φ_h.1‖ + ‖φ_h.1 - ψ_h.1‖ := norm_add_le _ _
    _ ≤ ‖ψ.1 - φ_h.1‖ +
          ((2 * C_p ^ 2 / ε) * (κ.upperConst + ε / (2 * C_p ^ 2) + ε) * ‖ψ.1 - φ_h.1‖ +
            ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * ‖g‖) * ‖u.1 - u_h.1‖) :=
        add_le_add_right hχ_bound _
    _ = (1 + (2 * C_p ^ 2 / ε) * (κ.upperConst + ε / (2 * C_p ^ 2) + ε)) * ‖ψ.1 - φ_h.1‖ +
          ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * ‖g‖) * ‖u.1 - u_h.1‖ := by ring

private lemma norm_divPressureBilinSub_flip_le {μ C_p C_Sob E_bar : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Q_h : Submodule ℝ (SobolevL2 Ω)}
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ₁ ψ₂ : SobolevH1 Ω}
    (hψ₁ : ψ₁ ∈ potentialBallSet μ C_p C_Sob E_bar)
    (u₁ u₂ : V_h) (p₁ p₂ : Q_h)
    (heq1_raw : ∀ v : V_h,
      perturbedViscousBilin hSob hE μ ψ₁ u₁.1 v.1 + divPressureBilin v.1 p₁.1 =
        flowRhsFunctional hE κ f g ψ₁ v.1)
    (heq2_raw : ∀ v : V_h,
      perturbedViscousBilin hSob hE μ ψ₂ u₂.1 v.1 + divPressureBilin v.1 p₂.1 =
        flowRhsFunctional hE κ f g ψ₂ v.1) :
    ‖(divPressureBilinSub V_h Q_h).flip (p₁ - p₂)‖ ≤
      E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ +
        (μ + μ / (2 * C_p ^ 2)) * ‖u₁.1 - u₂.1‖ := by
  let dp : Q_h := p₁ - p₂
  have ha_bnd :=
    (perturbedViscousBilin_bound_and_coercive (V := V_h) hμ hCp hSob hE hpoinVh
      (mem_potentialBallSet_iff.mp hψ₁)).1
  have hnonneg :
      0 ≤ E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ +
        (μ + μ / (2 * C_p ^ 2)) * ‖u₁.1 - u₂.1‖ := by
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  refine ((divPressureBilinSub V_h Q_h).flip dp).opNorm_le_bound hnonneg fun v_h ↦ ?_
  have heq1 := heq1_raw v_h
  have heq2 := heq2_raw v_h
  have hva : viscousBilin μ u₁.1 v_h.1 - viscousBilin μ u₂.1 v_h.1 =
      viscousBilin μ (u₁.1 - u₂.1) v_h.1 :=
    (congrFun (congrArg DFunLike.coe (map_sub (viscousBilin μ) u₁.1 u₂.1)) v_h.1).symm
  have hp1 := perturbedViscousBilin_apply hSob hE μ ψ₁ u₁.1 v_h.1
  have hp2 := perturbedViscousBilin_apply hSob hE μ ψ₂ u₂.1 v_h.1
  have hpdu := perturbedViscousBilin_apply hSob hE μ ψ₁ (u₁.1 - u₂.1) v_h.1
  have hpot := electricDragForm_sub_pot hSob hE ψ₁ ψ₂ u₂.1 v_h.1
  have htr : electricDragForm E ψ₁ (u₁.1 - u₂.1) v_h.1 =
      electricDragForm E ψ₁ u₁.1 v_h.1 - electricDragForm E ψ₁ u₂.1 v_h.1 := by
    have hm : electricDragBilin hSob hE ψ₁ (u₁.1 - u₂.1) v_h.1 =
        electricDragBilin hSob hE ψ₁ u₁.1 v_h.1 -
          electricDragBilin hSob hE ψ₁ u₂.1 v_h.1 :=
      congrFun (congrArg DFunLike.coe
        (map_sub (electricDragBilin hSob hE ψ₁) u₁.1 u₂.1)) v_h.1
    have h0 := electricDragBilin_apply hSob hE ψ₁ (u₁.1 - u₂.1) v_h.1
    have h1 := electricDragBilin_apply hSob hE ψ₁ u₁.1 v_h.1
    have h2 := electricDragBilin_apply hSob hE ψ₁ u₂.1 v_h.1
    linear_combination hm - h0 + h1 - h2
  have hsplit : perturbedViscousBilin hSob hE μ ψ₁ u₁.1 v_h.1 -
      perturbedViscousBilin hSob hE μ ψ₂ u₂.1 v_h.1 =
      perturbedViscousBilin hSob hE μ ψ₁ (u₁.1 - u₂.1) v_h.1 +
        electricDragForm E (ψ₁ - ψ₂) u₂.1 v_h.1 := by
    linear_combination hp1 - hp2 - hpdu + hva - hpot - htr
  have hb_eq : divPressureBilin v_h.1 (p₁.1 - p₂.1) =
      (flowRhsFunctional hE κ f g ψ₁ v_h.1 - flowRhsFunctional hE κ f g ψ₂ v_h.1) -
        electricDragForm E (ψ₁ - ψ₂) u₂.1 v_h.1 -
        perturbedViscousBilin hSob hE μ ψ₁ (u₁.1 - u₂.1) v_h.1 := by
    have hb1 := map_sub (divPressureBilin v_h.1) p₁.1 p₂.1
    linear_combination hb1 + heq1 - heq2 - hsplit
  have hrhs_le := abs_flowRhsFunctional_sub_le hE κ f g ψ₁ ψ₂ v_h.1
  have hdrag_le := abs_electricDragForm_le hSob hE (ψ₁ - ψ₂) u₂.1 v_h.1
  have ha_le : |perturbedViscousBilin hSob hE μ ψ₁ (u₁.1 - u₂.1) v_h.1| ≤
      (μ + μ / (2 * C_p ^ 2)) * ‖u₁.1 - u₂.1‖ * ‖v_h‖ := by
    simpa only [Submodule.norm_coe] using ha_bnd (u₁.1 - u₂.1) v_h.1
  have hflip_apply : ((divPressureBilinSub V_h Q_h).flip dp) v_h =
      divPressureBilin v_h.1 (p₁.1 - p₂.1) :=
    (divPressureBilinSub_flip_apply V_h Q_h v_h dp).trans
      (congrArg (divPressureBilin v_h.1) (Submodule.coe_sub Q_h p₁ p₂))
  have hnorm_eq : ‖((divPressureBilinSub V_h Q_h).flip dp) v_h‖ =
      |(flowRhsFunctional hE κ f g ψ₁ v_h.1 - flowRhsFunctional hE κ f g ψ₂ v_h.1) -
        electricDragForm E (ψ₁ - ψ₂) u₂.1 v_h.1 -
        perturbedViscousBilin hSob hE μ ψ₁ (u₁.1 - u₂.1) v_h.1| := by
    rw [Real.norm_eq_abs]
    exact congrArg abs (hflip_apply.trans hb_eq)
  exact hnorm_eq.trans_le (flowPressure_rhs_combine hrhs_le hdrag_le ha_le)

private lemma norm_flowPressure_sub_aux {μ C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Q_h : Submodule ℝ (SobolevL2 Ω)}
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ₁ ψ₂ : SobolevH1 Ω}
    (hψ₁ : ψ₁ ∈ potentialBallSet μ C_p C_Sob E_bar)
    (u₁ u₂ : V_h) (p₁ p₂ : Q_h)
    (heq1_raw : ∀ v : V_h,
      perturbedViscousBilin hSob hE μ ψ₁ u₁.1 v.1 + divPressureBilin v.1 p₁.1 =
        flowRhsFunctional hE κ f g ψ₁ v.1)
    (heq2_raw : ∀ v : V_h,
      perturbedViscousBilin hSob hE μ ψ₂ u₂.1 v.1 + divPressureBilin v.1 p₂.1 =
        flowRhsFunctional hE κ f g ψ₂ v.1) :
    ‖(p₁ : SobolevL2 Ω) - p₂‖ ≤
      (1 / β_h) *
        (E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ +
          (μ + μ / (2 * C_p ^ 2)) * ‖u₁.1 - u₂.1‖) := by
  have hβh : 0 < β_h := hbh.pos
  have hflip := norm_divPressureBilinSub_flip_le hμ hCp hSob hE hpoinVh κ f g
    hψ₁ u₁ u₂ p₁ p₂ heq1_raw heq2_raw
  have hmul_le := (hbh.mul_norm_le (p₁ - p₂)).trans hflip
  rw [← le_div_iff₀' hβh] at hmul_le
  have hdp_coe : ‖(p₁ : SobolevL2 Ω) - p₂‖ = ‖p₁ - p₂‖ := (Submodule.norm_coe (p₁ - p₂)).symm
  rw [hdp_coe]
  calc ‖p₁ - p₂‖ ≤ (E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ +
          (μ + μ / (2 * C_p ^ 2)) * ‖u₁.1 - u₂.1‖) / β_h := hmul_le
    _ = (1 / β_h) * (E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ +
          (μ + μ / (2 * C_p ^ 2)) * ‖u₁.1 - u₂.1‖) := by ring

/-- Pressure perturbation bound for the decoupled Oseen operator `S^flow_2` on `V_h × Q_h`. -/
private lemma norm_flowPressureOp_sub_le {μ C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ₁ ψ₂ : SobolevH1 Ω}
    (hψ₁ : ψ₁ ∈ potentialBallSet μ C_p C_Sob E_bar)
    (hψ₂ : ψ₂ ∈ potentialBallSet μ C_p C_Sob E_bar) :
    ‖(flowPressureOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψ₁ : SobolevL2 Ω) -
      (flowPressureOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψ₂ : SobolevL2 Ω)‖ ≤
      (1 / β_h) *
        (E_bar *
            (C_Sob ^ 2 *
              ‖(flowVelocityOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψ₂ :
                TauCeti.PDE.SobolevH1Vec Ω)‖ +
              κ.upperConst) * ‖ψ₁ - ψ₂‖ +
          (μ + μ / (2 * C_p ^ 2)) *
            ‖(flowVelocityOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψ₁ :
                TauCeti.PDE.SobolevH1Vec Ω) -
              (flowVelocityOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψ₂ :
                TauCeti.PDE.SobolevH1Vec Ω)‖) :=
  norm_flowPressure_sub_aux hμ hCp hSob hE hpoinVh hbh κ f g hψ₁
    (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψ₁)
    (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψ₂)
    (flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψ₁)
    (flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψ₂)
    (flowSolutionOp_vel_eq hμ hCp hSob hE hpoinVh hbh κ f g hψ₁)
    (flowSolutionOp_vel_eq hμ hCp hSob hE hpoinVh hbh κ f g hψ₂)

private lemma theta_algebraic_eq {μ ε C_p C_Sob E_bar K_bar norm_g : ℝ}
    (hμ : μ ≠ 0) (hε : ε ≠ 0) (hCp : C_p ≠ 0) :
    (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar) *
        ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) =
      (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
        (ε + 2 * C_p ^ 2 * K_bar) * norm_g := by
  field_simp [hμ, hε, hCp]

private lemma cea_flow_perturbation_bounds {μ ε C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ ψ_h : SobolevH1 Ω}
    (hψZ : ψ ∈ potentialBallSet μ C_p C_Sob E_bar)
    (hψhZ : ψ_h ∈ potentialBallSet μ C_p C_Sob E_bar)
    {u_h : V_h} {p_h : Q_h}
    (huhW : u_h ∈ velocityBallSet V_h ε C_p C_Sob)
    (huph_op : (u_h, p_h) = flowSolutionOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψhZ) :
    ‖((flowVelocityOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψZ : V_h) :
        TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤
      ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)) * ‖ψ - ψ_h‖ ∧
    ‖((flowPressureOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψZ : Q_h) :
        SobolevL2 Ω) - p_h‖ ≤
      ((1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) +
        (μ + μ / (2 * C_p ^ 2)) *
          ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)))) *
        ‖ψ - ψ_h‖ := by
  have hβh : 0 < β_h := hbh.pos
  have h_uh_ball : C_Sob ^ 2 * ‖u_h.1‖ ≤ ε / (2 * C_p ^ 2) := by
    have huh_norm : ‖u_h.1‖ ≤ ε / (2 * C_p ^ 2 * C_Sob ^ 2) :=
      mem_velocityBallSet_iff.mp huhW
    calc C_Sob ^ 2 * ‖u_h.1‖
        ≤ C_Sob ^ 2 * (ε / (2 * C_p ^ 2 * C_Sob ^ 2)) :=
          mul_le_mul_of_nonneg_left huh_norm (sq_nonneg _)
      _ = ε / (2 * C_p ^ 2) := by field_simp [hCp.ne', hSob.1.ne']
  have hu_h_eq : u_h = flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :=
    (congrArg Prod.fst huph_op).trans (flowSolutionOp_fst hμ hCp hSob hE hpoinVh hbh κ f g hψhZ)
  have hp_h_eq : p_h = flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :=
    (congrArg Prod.snd huph_op).trans (flowSolutionOp_snd hμ hCp hSob hE hpoinVh hbh κ f g hψhZ)
  obtain ⟨u_tilde, hu_tilde_def⟩ :
      ∃ u_tilde, flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ = u_tilde := ⟨_, rfl⟩
  obtain ⟨p_tilde, hp_tilde_def⟩ :
      ∃ p_tilde, flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ = p_tilde := ⟨_, rfl⟩
  have hu_lip :
      ‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤
        (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) * ‖ψ - ψ_h‖ := by
    have h := norm_flowVelocityOp_sub_le hμ hCp hSob hE hpoinVh hbh κ f g hψZ hψhZ
    have hcongr :
        (‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ :
            TauCeti.PDE.SobolevH1Vec Ω) -
          (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
            TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
          (2 * C_p ^ 2 * E_bar / μ) *
            (C_Sob ^ 2 *
              ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                TauCeti.PDE.SobolevH1Vec Ω)‖ +
              κ.upperConst) * ‖ψ - ψ_h‖) =
        (‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤
          (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) * ‖ψ - ψ_h‖) :=
      congrArg₂
        (fun x y : V_h ↦
          ‖(x : TauCeti.PDE.SobolevH1Vec Ω) - y‖ ≤
            (2 * C_p ^ 2 * E_bar / μ) *
              (C_Sob ^ 2 * ‖(y : TauCeti.PDE.SobolevH1Vec Ω)‖ + κ.upperConst) * ‖ψ - ψ_h‖)
        hu_tilde_def hu_h_eq.symm
    exact hcongr.mp h
  have hp_lip :
      ‖(p_tilde : SobolevL2 Ω) - p_h‖ ≤
        (1 / β_h) *
          (E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) * ‖ψ - ψ_h‖ +
            (μ + μ / (2 * C_p ^ 2)) * ‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖) := by
    have h := norm_flowPressureOp_sub_le hμ hCp hSob hE hpoinVh hbh κ f g hψZ hψhZ
    have hcongr1 :
        (‖(flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ : SobolevL2 Ω) -
          (flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ : SobolevL2 Ω)‖ ≤
          (1 / β_h) *
            (E_bar *
                (C_Sob ^ 2 *
                  ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                    TauCeti.PDE.SobolevH1Vec Ω)‖ +
                  κ.upperConst) * ‖ψ - ψ_h‖ +
              (μ + μ / (2 * C_p ^ 2)) *
                ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ :
                    TauCeti.PDE.SobolevH1Vec Ω) -
                  (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                    TauCeti.PDE.SobolevH1Vec Ω)‖)) =
        (‖(p_tilde : SobolevL2 Ω) - p_h‖ ≤
          (1 / β_h) *
            (E_bar *
                (C_Sob ^ 2 *
                  ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                    TauCeti.PDE.SobolevH1Vec Ω)‖ +
                  κ.upperConst) * ‖ψ - ψ_h‖ +
              (μ + μ / (2 * C_p ^ 2)) *
                ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ :
                    TauCeti.PDE.SobolevH1Vec Ω) -
                  (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                    TauCeti.PDE.SobolevH1Vec Ω)‖)) :=
      congrArg₂
        (fun p₁ p₂ : Q_h ↦
          ‖(p₁ : SobolevL2 Ω) - p₂‖ ≤
            (1 / β_h) *
              (E_bar *
                  (C_Sob ^ 2 *
                    ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                      TauCeti.PDE.SobolevH1Vec Ω)‖ +
                    κ.upperConst) * ‖ψ - ψ_h‖ +
                (μ + μ / (2 * C_p ^ 2)) *
                  ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ :
                      TauCeti.PDE.SobolevH1Vec Ω) -
                    (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                      TauCeti.PDE.SobolevH1Vec Ω)‖))
        hp_tilde_def hp_h_eq.symm
    have hcongr2 :
        (‖(p_tilde : SobolevL2 Ω) - p_h‖ ≤
          (1 / β_h) *
            (E_bar *
                (C_Sob ^ 2 *
                  ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                    TauCeti.PDE.SobolevH1Vec Ω)‖ +
                  κ.upperConst) * ‖ψ - ψ_h‖ +
              (μ + μ / (2 * C_p ^ 2)) *
                ‖(flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ :
                    TauCeti.PDE.SobolevH1Vec Ω) -
                  (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ :
                    TauCeti.PDE.SobolevH1Vec Ω)‖)) =
        (‖(p_tilde : SobolevL2 Ω) - p_h‖ ≤
          (1 / β_h) *
            (E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) * ‖ψ - ψ_h‖ +
              (μ + μ / (2 * C_p ^ 2)) * ‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖)) :=
      congrArg₂
        (fun x y : V_h ↦
          ‖(p_tilde : SobolevL2 Ω) - p_h‖ ≤
            (1 / β_h) *
              (E_bar * (C_Sob ^ 2 * ‖(y : TauCeti.PDE.SobolevH1Vec Ω)‖ + κ.upperConst) *
                  ‖ψ - ψ_h‖ +
                (μ + μ / (2 * C_p ^ 2)) * ‖(x : TauCeti.PDE.SobolevH1Vec Ω) - y‖))
        hu_tilde_def hu_h_eq.symm
    exact hcongr2.mp (hcongr1.mp h)
  have hfactor :
      E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) ≤
        E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) :=
    mul_le_mul_of_nonneg_left (add_le_add_left h_uh_ball κ.upperConst) hE.1.le
  have hu_pert :
      ‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤
        ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)) * ‖ψ - ψ_h‖ := by
    have h1 :
        (2 * C_p ^ 2 / μ) * (E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst)) ≤
          (2 * C_p ^ 2 / μ) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst)) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    have hcoef :
        (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) ≤
          (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst) := by
      calc (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst)
          = (2 * C_p ^ 2 / μ) * (E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst)) := by ring
        _ ≤ (2 * C_p ^ 2 / μ) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst)) := h1
        _ = (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst) := by ring
    exact hu_lip.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  have hp_pert :
      ‖(p_tilde : SobolevL2 Ω) - p_h‖ ≤
        ((1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) +
          (μ + μ / (2 * C_p ^ 2)) *
            ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)))) *
          ‖ψ - ψ_h‖ := by
    have ht1 :
        E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) * ‖ψ - ψ_h‖ ≤
          E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) * ‖ψ - ψ_h‖ :=
      mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
    have ht2 :
        (μ + μ / (2 * C_p ^ 2)) * ‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤
          (μ + μ / (2 * C_p ^ 2)) *
            (((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)) * ‖ψ - ψ_h‖) :=
      mul_le_mul_of_nonneg_left hu_pert (by positivity)
    calc ‖(p_tilde : SobolevL2 Ω) - p_h‖
        ≤ (1 / β_h) *
            (E_bar * (C_Sob ^ 2 * ‖u_h.1‖ + κ.upperConst) * ‖ψ - ψ_h‖ +
              (μ + μ / (2 * C_p ^ 2)) *
                ‖(u_tilde : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖) := hp_lip
      _ ≤ (1 / β_h) *
            (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) * ‖ψ - ψ_h‖ +
              (μ + μ / (2 * C_p ^ 2)) *
                (((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)) *
                  ‖ψ - ψ_h‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = ((1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) +
            (μ + μ / (2 * C_p ^ 2)) *
              ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)))) *
            ‖ψ - ψ_h‖ := by ring
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun x : V_h ↦ ‖(x : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤ _)
      hu_tilde_def).mpr hu_pert
  · exact (congrArg (fun y : Q_h ↦ ‖(y : SobolevL2 Ω) - p_h‖ ≤ _)
      hp_tilde_def).mpr hp_pert

private lemma cea_coupled_algebra
    {E_u E_p E_ψ D_u D_p D_ψ L_flow L_pres C_ψ K_u C_u1 C_u2 C_p1 C_p2
      A_u A_ψ A_p C_cea : ℝ}
    (hL_flow_nn : 0 ≤ L_flow) (hL_pres_nn : 0 ≤ L_pres)
    (hC_ψ_pos : 0 < C_ψ) (hK_u_nn : 0 ≤ K_u)
    (hCu1_pos : 0 < C_u1) (hCu2_nn : 0 ≤ C_u2)
    (hCp1_pos : 0 < C_p1) (hCp2_pos : 0 < C_p2)
    (hDu_nn : 0 ≤ D_u) (hDp_nn : 0 ≤ D_p) (hDψ_nn : 0 ≤ D_ψ)
    (hθ_lt_one : L_flow * K_u < 1)
    (hAu : A_u = (C_u1 + C_u2 + L_flow * C_ψ) / (1 - L_flow * K_u))
    (hAψ : A_ψ = C_ψ + K_u * A_u)
    (hAp : A_p = C_p1 * C_u1 + (C_p1 * C_u2 + C_p2) + L_pres * A_ψ)
    (hCcea : C_cea = A_u + A_p + A_ψ)
    (hu_bound : E_u ≤ C_u1 * D_u + C_u2 * D_p + L_flow * E_ψ)
    (hp_bound : E_p ≤ C_p1 * C_u1 * D_u + (C_p1 * C_u2 + C_p2) * D_p + L_pres * E_ψ)
    (hψ_bound : E_ψ ≤ C_ψ * D_ψ + K_u * E_u) :
    E_u + E_p + E_ψ ≤ C_cea * (D_u + D_p + D_ψ) := by
  let θ := L_flow * K_u
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  let D_tot := D_u + D_p + D_ψ
  have hDu_le : D_u ≤ D_tot := by dsimp only [D_tot]; linarith
  have hDp_le : D_p ≤ D_tot := by dsimp only [D_tot]; linarith
  have hDψ_le : D_ψ ≤ D_tot := by dsimp only [D_tot]; linarith
  have hu_tri : E_u ≤ (C_u1 * D_u + C_u2 * D_p + L_flow * C_ψ * D_ψ) + θ * E_u := by
    calc E_u ≤ C_u1 * D_u + C_u2 * D_p + L_flow * E_ψ := hu_bound
      _ ≤ C_u1 * D_u + C_u2 * D_p + L_flow * (C_ψ * D_ψ + K_u * E_u) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hψ_bound hL_flow_nn) _
      _ = (C_u1 * D_u + C_u2 * D_p + L_flow * C_ψ * D_ψ) + θ * E_u := by
            dsimp only [θ]; ring
  have hEu_bound : E_u ≤ A_u * D_tot := by
    have h1 : (1 - θ) * E_u ≤ C_u1 * D_u + C_u2 * D_p + L_flow * C_ψ * D_ψ := by linarith
    have h2 : C_u1 * D_u + C_u2 * D_p + L_flow * C_ψ * D_ψ ≤
        (C_u1 + C_u2 + L_flow * C_ψ) * D_tot := by
      have ha1 := mul_le_mul_of_nonneg_left hDu_le hCu1_pos.le
      have ha2 := mul_le_mul_of_nonneg_left hDp_le hCu2_nn
      have ha3 := mul_le_mul_of_nonneg_left hDψ_le (mul_nonneg hL_flow_nn hC_ψ_pos.le)
      linarith
    have h3 : (1 - θ) * E_u ≤ (1 - θ) * (A_u * D_tot) := by
      calc (1 - θ) * E_u ≤ (C_u1 + C_u2 + L_flow * C_ψ) * D_tot := h1.trans h2
        _ = (1 - θ) * (A_u * D_tot) := by
            rw [hAu]
            dsimp only [θ]
            field_simp [h1θ_pos.ne']
    exact le_of_mul_le_mul_left h3 h1θ_pos
  have hEψ_bound : E_ψ ≤ A_ψ * D_tot := by
    calc E_ψ ≤ C_ψ * D_ψ + K_u * E_u := hψ_bound
      _ ≤ C_ψ * D_tot + K_u * (A_u * D_tot) :=
            add_le_add (mul_le_mul_of_nonneg_left hDψ_le hC_ψ_pos.le)
              (mul_le_mul_of_nonneg_left hEu_bound hK_u_nn)
      _ = A_ψ * D_tot := by rw [hAψ]; ring
  have hEp_bound : E_p ≤ A_p * D_tot := by
    calc E_p ≤ C_p1 * C_u1 * D_u + (C_p1 * C_u2 + C_p2) * D_p + L_pres * E_ψ := hp_bound
      _ ≤ (C_p1 * C_u1 * D_tot + (C_p1 * C_u2 + C_p2) * D_tot) + L_pres * (A_ψ * D_tot) :=
            add_le_add
              (add_le_add
                (mul_le_mul_of_nonneg_left hDu_le (mul_nonneg hCp1_pos.le hCu1_pos.le))
                (mul_le_mul_of_nonneg_left hDp_le (by positivity)))
              (mul_le_mul_of_nonneg_left hEψ_bound hL_pres_nn)
      _ = A_p * D_tot := by rw [hAp]; ring
  calc E_u + E_p + E_ψ
      ≤ A_u * D_tot + A_p * D_tot + A_ψ * D_tot :=
        add_le_add (add_le_add hEu_bound hEp_bound) hEψ_bound
    _ = C_cea * D_tot := by rw [hCcea]; ring

private def ceaAlpha (μ C_p : ℝ) : ℝ := μ / (2 * C_p ^ 2)

private def ceaMa (μ C_p : ℝ) : ℝ := μ + μ / (2 * C_p ^ 2)

private def ceaMb (n : ℕ) : ℝ := Real.sqrt (n : ℝ)

private def ceaCu1 (n : ℕ) (μ C_p β_h : ℝ) : ℝ :=
  (1 + ceaMa μ C_p / ceaAlpha μ C_p) * (1 + ceaMb n / β_h)

private def ceaCu2 (n : ℕ) (μ C_p : ℝ) : ℝ :=
  ceaMb n / ceaAlpha μ C_p

private def ceaCp1 (μ C_p β_h : ℝ) : ℝ :=
  ceaMa μ C_p / β_h

private def ceaCp2 (n : ℕ) (β_h : ℝ) : ℝ :=
  1 + ceaMb n / β_h

private lemma brezzi_abstract_projection_bounds
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a_V : X →L[ℝ] X →L[ℝ] ℝ) (b_VQ : X →L[ℝ] Y →L[ℝ] ℝ)
    (X_h : Submodule ℝ X) [CompleteSpace X_h]
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {α_h M_a M_b β_h : ℝ}
    (hα_h_pos : 0 < α_h) (hβh : 0 < β_h)
    (ha_norm : ‖a_V‖ ≤ M_a) (hb_norm : ‖b_VQ‖ ≤ M_b)
    (ha_ker : ∀ z_h' ∈ b_VQ.discreteConstraintKer X_h Y_h,
      α_h * ‖(z_h' : X)‖ ^ 2 ≤ a_V z_h' z_h')
    (hbh_comp : (b_VQ.bilinearComp X_h.subtypeL Y_h.subtypeL).flip.SatisfiesInfSupWith β_h)
    {f_V : StrongDual ℝ X} {u u_tilde : X} {p p_tilde : Y}
    (ha_eq : ∀ v : X, a_V u v + b_VQ v p = f_V v)
    (hsol_p : ∀ q : Y, b_VQ u q = (0 : StrongDual ℝ Y) q)
    (hu_mem : u_tilde ∈ X_h) (hp_mem : p_tilde ∈ Y_h)
    (hu_tilde_eq : ∀ v_sub ∈ X_h, a_V u_tilde v_sub + b_VQ v_sub p_tilde = f_V v_sub)
    (hb_tilde_eq : ∀ q_sub ∈ Y_h, b_VQ u_tilde q_sub = (0 : StrongDual ℝ Y) q_sub)
    {v_h : X} (hv_mem : v_h ∈ X_h) {q_h : Y} (hq_mem : q_h ∈ Y_h) :
    ‖u - u_tilde‖ ≤
      ((1 + M_a / α_h) * (1 + M_b / β_h)) * ‖u - v_h‖ +
        (M_b / α_h) * ‖p - q_h‖ ∧
    ‖p - p_tilde‖ ≤
      ((M_a / β_h) * ((1 + M_a / α_h) * (1 + M_b / β_h))) * ‖u - v_h‖ +
        ((M_a / β_h) * (M_b / α_h) + (1 + M_b / β_h)) * ‖p - q_h‖ := by
  have hM_a_nn : 0 ≤ M_a := (norm_nonneg a_V).trans ha_norm
  have hM_b_nn : 0 ≤ M_b := (norm_nonneg b_VQ).trans hb_norm
  have hCp1_pos : 0 ≤ M_a / β_h := div_nonneg hM_a_nn hβh.le
  have hbf_primal := ContinuousLinearMap.mixed_primal_error_le
    (a := a_V) (b := b_VQ) (V_h := X_h) (Q_h := Y_h) (g := 0)
    ha_eq hsol_p hu_mem hp_mem hu_tilde_eq hb_tilde_eq hα_h_pos ha_ker hbh_comp
    (v_h := v_h) hv_mem (q_h := q_h) hq_mem
  have hbf_mult := ContinuousLinearMap.mixed_multiplier_error_le
    (a := a_V) (b := b_VQ) (V_h := X_h) (Q_h := Y_h)
    ha_eq hp_mem hu_tilde_eq hbh_comp (q_h := q_h) hq_mem
  have ha_div_α : ‖a_V‖ / α_h ≤ M_a / α_h := div_le_div_of_nonneg_right ha_norm hα_h_pos.le
  have hb_div_β : ‖b_VQ‖ / β_h ≤ M_b / β_h := div_le_div_of_nonneg_right hb_norm hβh.le
  have hb_div_α : ‖b_VQ‖ / α_h ≤ M_b / α_h := div_le_div_of_nonneg_right hb_norm hα_h_pos.le
  have ha_div_β : ‖a_V‖ / β_h ≤ M_a / β_h := div_le_div_of_nonneg_right ha_norm hβh.le
  have hCu1_mono :
      (1 + ‖a_V‖ / α_h) * (1 + ‖b_VQ‖ / β_h) ≤ (1 + M_a / α_h) * (1 + M_b / β_h) :=
    mul_le_mul (add_le_add_right ha_div_α 1) (add_le_add_right hb_div_β 1)
      (by positivity) (by positivity)
  have hu_tilde_err :
      ‖u - u_tilde‖ ≤
        ((1 + M_a / α_h) * (1 + M_b / β_h)) * ‖u - v_h‖ + (M_b / α_h) * ‖p - q_h‖ :=
    hbf_primal.trans
      (add_le_add
        (mul_le_mul_of_nonneg_right hCu1_mono (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb_div_α (norm_nonneg _)))
  have hp_tilde_err :
      ‖p - p_tilde‖ ≤
        ((M_a / β_h) * ((1 + M_a / α_h) * (1 + M_b / β_h))) * ‖u - v_h‖ +
          ((M_a / β_h) * (M_b / α_h) + (1 + M_b / β_h)) * ‖p - q_h‖ := by
    have h1 :
        ‖p - p_tilde‖ ≤ (M_a / β_h) * ‖u - u_tilde‖ + (1 + M_b / β_h) * ‖p - q_h‖ :=
      hbf_mult.trans
        (add_le_add
          (mul_le_mul_of_nonneg_right ha_div_β (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (add_le_add_right hb_div_β 1) (norm_nonneg _)))
    calc ‖p - p_tilde‖
        ≤ (M_a / β_h) * ‖u - u_tilde‖ + (1 + M_b / β_h) * ‖p - q_h‖ := h1
      _ ≤ (M_a / β_h) *
              (((1 + M_a / α_h) * (1 + M_b / β_h)) * ‖u - v_h‖ +
                (M_b / α_h) * ‖p - q_h‖) +
            (1 + M_b / β_h) * ‖p - q_h‖ :=
            add_le_add_left (mul_le_mul_of_nonneg_left hu_tilde_err hCp1_pos) _
      _ = ((M_a / β_h) * ((1 + M_a / α_h) * (1 + M_b / β_h))) * ‖u - v_h‖ +
            ((M_a / β_h) * (M_b / α_h) + (1 + M_b / β_h)) * ‖p - q_h‖ := by ring
  exact ⟨hu_tilde_err, hp_tilde_err⟩

private lemma satisfiesInfSupWith_bilinearComp_subtypeL
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E →L[ℝ] F →L[ℝ] ℝ)
    {V : Submodule ℝ E} {Q : Submodule ℝ F}
    {V_h : Submodule ℝ E} {Q_h : Submodule ℝ F}
    (b_sub : V_h →L[ℝ] Q_h →L[ℝ] ℝ)
    (hb_eq : ∀ (v : V_h) (q : Q_h), b_sub v q = b v.1 q.1)
    (hVsub : V_h ≤ V) {β_h : ℝ}
    (hbh : (b_sub.flip).SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (V_h' : Submodule ℝ V) (Q_h' : Submodule ℝ Q)
    (hVh'_mem : ∀ v : V, v ∈ V_h' ↔ (v : E) ∈ V_h)
    (hQh'_mem : ∀ q : Q, q ∈ Q_h' ↔ (q : F) ∈ Q_h) :
    (((b.bilinearComp V.subtypeL Q.subtypeL).bilinearComp
      V_h'.subtypeL Q_h'.subtypeL).flip).SatisfiesInfSupWith
      (U := Q_h') (V := V_h') β_h := by
  let b_comp :=
    (b.bilinearComp V.subtypeL Q.subtypeL).bilinearComp V_h'.subtypeL Q_h'.subtypeL
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hbh.pos, fun q_h' ↦ ?_⟩
  let q₀ : Q_h := ⟨q_h'.1.1, (hQh'_mem q_h'.1).mp q_h'.2⟩
  have h1 : β_h * ‖q_h'‖ ≤ ‖b_sub.flip q₀‖ := hbh.mul_norm_le q₀
  refine h1.trans ?_
  let f₀ : StrongDual ℝ V_h := b_sub.flip q₀
  refine f₀.opNorm_le_bound (norm_nonneg (b_comp.flip q_h')) fun v₀ ↦ ?_
  let v_h' : V_h' := ⟨⟨v₀.1, hVsub v₀.2⟩, (hVh'_mem ⟨v₀.1, hVsub v₀.2⟩).mpr v₀.2⟩
  have hval : f₀ v₀ = (b_comp.flip q_h') v_h' := hb_eq v₀ q₀
  rw [hval]
  exact (b_comp.flip q_h').le_opNorm v_h'

private lemma opNorm_perturbedViscousBilin_sub_le {μ C_p C_Sob E_bar : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    {ψ : SobolevH1 Ω} (hψZ : ψ ∈ potentialBallSet μ C_p C_Sob E_bar) :
    ‖(perturbedViscousBilin hSob hE μ ψ).bilinearComp V.subtypeL V.subtypeL‖ ≤ ceaMa μ C_p := by
  have ha_bnd :=
    (perturbedViscousBilin_bound_and_coercive (V := V_h) hμ hCp hSob hE hpoinVh
      (mem_potentialBallSet_iff.mp hψZ)).1
  refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [ceaMa]; positivity) fun v₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [ceaMa]; positivity) fun v₂ ↦ ?_
  rw [Real.norm_eq_abs]
  exact ha_bnd v₁.1 v₂.1

private lemma opNorm_divPressureBilin_sub_le
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) (Q : Submodule ℝ (SobolevL2 Ω)) :
    ‖(divPressureBilin (Ω := Ω)).bilinearComp V.subtypeL Q.subtypeL‖ ≤ ceaMb n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [ceaMb]; positivity) fun q ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_divPressureBilin_le v.1 q.1

private lemma cea_brezzi_projection_aux {μ C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)}
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hVsub : V_h ≤ V) (hQsub : Q_h ≤ Q)
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {u : V} {p : Q} {ψ : Φ₀}
    (hψZ : (ψ : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar)
    (hsol_u : ∀ v : V,
      viscousBilin μ u.1 v.1 + electricDragForm E ψ.1 u.1 v.1 +
        divPressureBilin v.1 p.1 = flowRhsFunctional hE κ f g ψ.1 v.1)
    (hsol_p : ∀ q : Q, divPressureBilin u.1 q.1 = 0)
    (u_tilde : V_h) (p_tilde : Q_h)
    (hu_vel : ∀ v_h : V_h,
      perturbedViscousBilin hSob hE μ ψ.1 u_tilde.1 v_h.1 + divPressureBilin v_h.1 p_tilde.1 =
        flowRhsFunctional hE κ f g ψ.1 v_h.1)
    (hu_div : ∀ q_h : Q_h, divPressureBilin u_tilde.1 q_h.1 = 0)
    (v_h : V_h) (q_h : Q_h) :
    ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - u_tilde‖ ≤
      ceaCu1 n μ C_p β_h * ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
        ceaCu2 n μ C_p * ‖(p : SobolevL2 Ω) - q_h‖ ∧
    ‖(p : SobolevL2 Ω) - p_tilde‖ ≤
      (ceaCp1 μ C_p β_h * ceaCu1 n μ C_p β_h) *
        ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
      (ceaCp1 μ C_p β_h * ceaCu2 n μ C_p + ceaCp2 n β_h) *
        ‖(p : SobolevL2 Ω) - q_h‖ := by
  let V_h' : Submodule ℝ V := V_h.comap V.subtype
  let Q_h' : Submodule ℝ Q := Q_h.comap Q.subtype
  have : CompleteSpace V_h' :=
    ((completeSpace_coe_iff_isComplete.mp ‹CompleteSpace V_h›).isClosed.preimage
      continuous_subtype_val).completeSpace_coe
  have : CompleteSpace Q_h' :=
    ((completeSpace_coe_iff_isComplete.mp ‹CompleteSpace Q_h›).isClosed.preimage
      continuous_subtype_val).completeSpace_coe
  have hVh'_mem (v : V) : v ∈ V_h' ↔ (v : TauCeti.PDE.SobolevH1Vec Ω) ∈ V_h := Iff.rfl
  have hQh'_mem (q : Q) : q ∈ Q_h' ↔ (q : SobolevL2 Ω) ∈ Q_h := Iff.rfl
  let a_V : V →L[ℝ] V →L[ℝ] ℝ :=
    (perturbedViscousBilin hSob hE μ ψ.1).bilinearComp V.subtypeL V.subtypeL
  let b_VQ : V →L[ℝ] Q →L[ℝ] ℝ :=
    (divPressureBilin (Ω := Ω)).bilinearComp V.subtypeL Q.subtypeL
  have hα_h_pos : 0 < ceaAlpha μ C_p := by dsimp [ceaAlpha]; positivity
  have ha_ker : ∀ z_h' ∈ b_VQ.discreteConstraintKer V_h' Q_h',
      ceaAlpha μ C_p * ‖(z_h' : V)‖ ^ 2 ≤ a_V z_h' z_h' := fun z_h' _ ↦
    (perturbedViscousBilin_bound_and_coercive (V := V_h) hμ hCp hSob hE hpoinVh
      (mem_potentialBallSet_iff.mp hψZ)).2 z_h'.1.1 ((hVh'_mem z_h'.1).mp z_h'.2)
  have hbh_comp :=
    satisfiesInfSupWith_bilinearComp_subtypeL (divPressureBilin (Ω := Ω))
      (divPressureBilinSub V_h Q_h) (divPressureBilinSub_apply V_h Q_h)
      hVsub hbh V_h' Q_h' hVh'_mem hQh'_mem
  let u_tilde' : V := ⟨u_tilde.1, hVsub u_tilde.2⟩
  let p_tilde' : Q := ⟨p_tilde.1, hQsub p_tilde.2⟩
  have ha_eq : ∀ v : V, a_V u v + b_VQ v p =
      (flowRhsFunctional hE κ f g ψ.1).comp V.subtypeL v := by
    intro v
    have hv := hsol_u v
    have hpv := perturbedViscousBilin_apply hSob hE μ ψ.1 u.1 v.1
    exact (congrArg (fun r ↦ r + divPressureBilin v.1 p.1) hpv).trans hv
  have hu_tilde_eq : ∀ v_sub ∈ V_h', a_V u_tilde' v_sub + b_VQ v_sub p_tilde' =
      (flowRhsFunctional hE κ f g ψ.1).comp V.subtypeL v_sub :=
    fun v_sub hv_sub ↦ hu_vel ⟨v_sub.1, (hVh'_mem v_sub).mp hv_sub⟩
  have hb_tilde_eq : ∀ q_sub ∈ Q_h', b_VQ u_tilde' q_sub = (0 : StrongDual ℝ Q) q_sub :=
    fun q_sub hq_sub ↦ hu_div ⟨q_sub.1, (hQh'_mem q_sub).mp hq_sub⟩
  exact brezzi_abstract_projection_bounds a_V b_VQ V_h' Q_h' hα_h_pos hbh.pos
    (opNorm_perturbedViscousBilin_sub_le hμ hCp hSob hE V hpoinVh hψZ)
    (opNorm_divPressureBilin_sub_le V Q) ha_ker hbh_comp
    (u := u) (u_tilde := u_tilde') (p := p) (p_tilde := p_tilde')
    ha_eq hsol_p
    ((hVh'_mem u_tilde').mpr u_tilde.2) ((hQh'_mem p_tilde').mpr p_tilde.2)
    hu_tilde_eq hb_tilde_eq
    (v_h := ⟨v_h.1, hVsub v_h.2⟩) ((hVh'_mem ⟨v_h.1, hVsub v_h.2⟩).mpr v_h.2)
    (q_h := ⟨q_h.1, hQsub q_h.2⟩) ((hQh'_mem ⟨q_h.1, hQsub q_h.2⟩).mpr q_h.2)

private lemma cea_brezzi_projection_bounds {μ C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)}
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hVsub : V_h ≤ V) (hQsub : Q_h ≤ Q)
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {u : V} {p : Q} {ψ : Φ₀}
    (hψZ : (ψ : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar)
    (hsol_u : ∀ v : V,
      viscousBilin μ u.1 v.1 + electricDragForm E ψ.1 u.1 v.1 +
        divPressureBilin v.1 p.1 = flowRhsFunctional hE κ f g ψ.1 v.1)
    (hsol_p : ∀ q : Q, divPressureBilin u.1 q.1 = 0)
    (v_h : V_h) (q_h : Q_h) :
    ‖(u : TauCeti.PDE.SobolevH1Vec Ω) -
      (flowVelocityOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψZ : V_h)‖ ≤
      ceaCu1 n μ C_p β_h * ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
        ceaCu2 n μ C_p * ‖(p : SobolevL2 Ω) - q_h‖ ∧
    ‖(p : SobolevL2 Ω) -
      (flowPressureOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψZ : Q_h)‖ ≤
      (ceaCp1 μ C_p β_h * ceaCu1 n μ C_p β_h) *
        ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
      (ceaCp1 μ C_p β_h * ceaCu2 n μ C_p + ceaCp2 n β_h) *
        ‖(p : SobolevL2 Ω) - q_h‖ :=
  cea_brezzi_projection_aux hμ hCp hSob hE hVsub hQsub hpoinVh hbh κ f g hψZ
    hsol_u hsol_p
    (flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ)
    (flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ)
    (flowSolutionOp_vel_eq hμ hCp hSob hE hpoinVh hbh κ f g hψZ)
    (flowSolutionOp_div_eq hμ hCp hSob hE hpoinVh hbh κ f g hψZ)
    v_h q_h

private lemma cea_flow_total_err {μ ε C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)}
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hVsub : V_h ≤ V) (hQsub : Q_h ≤ Q)
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {u : V} {p : Q} {ψ : Φ₀}
    (hψZ : (ψ : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar)
    (hsol_u : ∀ v : V,
      viscousBilin μ u.1 v.1 + electricDragForm E ψ.1 u.1 v.1 +
        divPressureBilin v.1 p.1 = flowRhsFunctional hE κ f g ψ.1 v.1)
    (hsol_p : ∀ q : Q, divPressureBilin u.1 q.1 = 0)
    {u_h : V_h} {p_h : Q_h} {ψ_h : SobolevH1 Ω}
    (huhW : u_h ∈ velocityBallSet V_h ε C_p C_Sob)
    (hψhZ : ψ_h ∈ potentialBallSet μ C_p C_Sob E_bar)
    (huph_op : (u_h, p_h) = flowSolutionOp (Q_space := Q_h) hμ hCp hSob hE hpoinVh hbh κ f g hψhZ)
    (v_h : V_h) (q_h : Q_h) :
    let L_flow := (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)
    let L_pres := (1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) +
      ceaMa μ C_p * L_flow)
    ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖ ≤
      ceaCu1 n μ C_p β_h * ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
        ceaCu2 n μ C_p * ‖(p : SobolevL2 Ω) - q_h‖ + L_flow * ‖(ψ : SobolevH1 Ω) - ψ_h‖ ∧
    ‖(p : SobolevL2 Ω) - p_h‖ ≤
      (ceaCp1 μ C_p β_h * ceaCu1 n μ C_p β_h) * ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
        (ceaCp1 μ C_p β_h * ceaCu2 n μ C_p + ceaCp2 n β_h) * ‖(p : SobolevL2 Ω) - q_h‖ +
        L_pres * ‖(ψ : SobolevH1 Ω) - ψ_h‖ := by
  dsimp only [ceaMa]
  have hproj := cea_brezzi_projection_bounds hμ hCp hSob hE hVsub hQsub hpoinVh hbh κ f g
    hψZ hsol_u hsol_p v_h q_h
  have hpert := cea_flow_perturbation_bounds hμ hε hCp hSob hE hpoinVh hbh κ f g
    hψZ hψhZ huhW huph_op
  let u_tilde := flowVelocityOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ
  let p_tilde := flowPressureOp hμ hCp hSob hE hpoinVh hbh κ f g hψZ
  refine ⟨?_, ?_⟩
  · have hsplit : (u : TauCeti.PDE.SobolevH1Vec Ω) - u_h =
        ((u : TauCeti.PDE.SobolevH1Vec Ω) - u_tilde) + (u_tilde.1 - u_h.1) := by abel
    calc ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - u_h‖
        = ‖((u : TauCeti.PDE.SobolevH1Vec Ω) - u_tilde) + (u_tilde.1 - u_h.1)‖ :=
            congrArg norm hsplit
      _ ≤ ‖(u : TauCeti.PDE.SobolevH1Vec Ω) - u_tilde‖ + ‖u_tilde.1 - u_h.1‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hproj.1 hpert.1
  · have hsplit : (p : SobolevL2 Ω) - p_h =
        ((p : SobolevL2 Ω) - p_tilde) + (p_tilde.1 - p_h.1) := by abel
    calc ‖(p : SobolevL2 Ω) - p_h‖
        = ‖((p : SobolevL2 Ω) - p_tilde) + (p_tilde.1 - p_h.1)‖ := congrArg norm hsplit
      _ ≤ ‖(p : SobolevL2 Ω) - p_tilde‖ + ‖p_tilde.1 - p_h.1‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hproj.2 hpert.2

/-- Explicit mesh-independent Céa quasi-optimality constant `C_Céa` in Theorem 3. -/
def ceaConstant (n : ℕ) (μ ε C_p C_Sob E_bar K_bar β_h norm_g : ℝ) : ℝ :=
  let L_flow := (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)
  let L_pres := (1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + K_bar) + ceaMa μ C_p * L_flow)
  let C_ψ := 1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε)
  let K_u := (4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g
  let θ := L_flow * K_u
  let A_u := (ceaCu1 n μ C_p β_h + ceaCu2 n μ C_p + L_flow * C_ψ) / (1 - θ)
  let A_ψ := C_ψ + K_u * A_u
  let A_p := ceaCp1 μ C_p β_h * ceaCu1 n μ C_p β_h +
    (ceaCp1 μ C_p β_h * ceaCu2 n μ C_p + ceaCp2 n β_h) + L_pres * A_ψ
  A_u + A_p + A_ψ

lemma ceaConstant_pos {n : ℕ} {μ ε C_p C_Sob E_bar K_bar β_h norm_g : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hE : 0 ≤ E_bar) (hK : 0 ≤ K_bar)
    (hβh : 0 < β_h) (hg : 0 ≤ norm_g)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar K_bar norm_g) :
    0 < ceaConstant n μ ε C_p C_Sob E_bar K_bar β_h norm_g := by
  dsimp only [ceaConstant]
  have hL_flow_nn :
      0 ≤ (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar) := by positivity
  have hL_pres_nn :
      0 ≤ (1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + K_bar) +
        ceaMa μ C_p * ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar))) := by
    dsimp [ceaMa]; positivity
  have hC_ψ_pos : 0 < 1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε) := by positivity
  have hK_u_nn : 0 ≤ (4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g := by positivity
  have hθ_lt_one :
      ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
        ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) < 1 := by
    rw [smallDataContractionCondition_iff] at h213
    rw [theta_algebraic_eq hμ.ne' hε.ne' hCp.ne']
    exact h213
  have h1θ_pos :
      0 < 1 - ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
        ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) := sub_pos.mpr hθ_lt_one
  have hCu1_pos : 0 < ceaCu1 n μ C_p β_h := by dsimp [ceaCu1, ceaMa, ceaAlpha, ceaMb]; positivity
  have hCu2_nn : 0 ≤ ceaCu2 n μ C_p := by dsimp [ceaCu2, ceaAlpha, ceaMb]; positivity
  have hCp1_pos : 0 < ceaCp1 μ C_p β_h := by dsimp [ceaCp1, ceaMa]; positivity
  have hCp2_pos : 0 < ceaCp2 n β_h := by dsimp [ceaCp2, ceaMb]; positivity
  have hAu_pos :
      0 < (ceaCu1 n μ C_p β_h + ceaCu2 n μ C_p +
        ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
          (1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε))) /
        (1 - ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
          ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g)) :=
    div_pos
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hCu1_pos hCu2_nn)
        (mul_nonneg hL_flow_nn hC_ψ_pos.le))
      h1θ_pos
  have hAψ_pos :
      0 < (1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε)) +
        ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) *
          ((ceaCu1 n μ C_p β_h + ceaCu2 n μ C_p +
            ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
              (1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε))) /
            (1 - ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
              ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g))) :=
    add_pos_of_pos_of_nonneg hC_ψ_pos (mul_nonneg hK_u_nn hAu_pos.le)
  have hAp_pos :
      0 < ceaCp1 μ C_p β_h * ceaCu1 n μ C_p β_h +
        (ceaCp1 μ C_p β_h * ceaCu2 n μ C_p + ceaCp2 n β_h) +
        ((1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + K_bar) +
          ceaMa μ C_p * ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)))) *
          ((1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε)) +
            ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g) *
              ((ceaCu1 n μ C_p β_h + ceaCu2 n μ C_p +
                ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
                  (1 + (2 * C_p ^ 2 / ε) * (K_bar + ε / (2 * C_p ^ 2) + ε))) /
                (1 - ((2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar)) *
                  ((4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * norm_g)))) :=
    add_pos_of_pos_of_nonneg
      (add_pos (mul_pos hCp1_pos hCu1_pos)
        (add_pos_of_nonneg_of_pos (mul_nonneg hCp1_pos.le hCu2_nn) hCp2_pos))
      (mul_nonneg hL_pres_nn hAψ_pos.le)
  exact add_pos (add_pos hAu_pos hAp_pos) hAψ_pos

-- @probe_exempt: Concrete nontrivial PDE domain instantiation requires proving the Sobolev
-- embedding `H¹(Ω) ↪ L⁴(Ω)` (`HasSobolevL4Embedding`), Poincaré inequalities, and continuous and
-- discrete LBB inf-sup (`SatisfiesInfSupWith`) on a bounded Lipschitz domain `Ω ⊆ ℝ^n` (`n = 2,
-- 3`),
-- which are outside current Mathlib/TauCeti. Existence of continuous and discrete solutions under
-- these hypotheses is guaranteed by `existsUnique_subspace_weakSolution` and
-- `existsUnique_discrete_weakSolution`, and joint small-data satisfiability is proved in
-- `exists_nonzero_smallData_conditions`.
/-- **Theorem 3 (pointwise best-approximation form):**
Let `(u, p, ψ) ∈ V × Q × Φ₀` and `(u_h, p_h, ψ_h) ∈ V_h × Q_h × Φ_h` be the continuous and
conforming discrete solutions under `(2.11)`, `(2.12)`, and discrete LBB inf–sup `β_h > 0`.
Then for every `(v_h, q_h, φ_h) ∈ V_h × Q_h × Φ_h`,
`‖u - u_h‖_{1,Ω} + ‖p - p_h‖_{0,Ω} + ‖ψ - ψ_h‖_{1,Ω} ≤`
`ceaConstant (...) * (‖u - v_h‖_{1,Ω} + ‖p - q_h‖_{0,Ω} + ‖ψ - φ_h‖_{1,Ω})`. -/
theorem cea_quasi_optimality {μ ε C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    {Φ_h : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ_h]
    (hpoinΦh : ∀ φ_h ∈ Φ_h, ‖φ_h‖ ≤ C_p * ‖TauCeti.W1p.gradient φ_h‖)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hVsub : V_h ≤ V) (hQsub : Q_h ≤ Q) (hΦsub : Φ_h ≤ Φ₀)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖)
    {upψ : V × Q × Φ₀}
    (huW : upψ.1 ∈ velocityBallSet V ε C_p C_Sob)
    (hsol : IsCoupledWeakSolution hSob hE V Q Φ₀ μ ε κ f g upψ)
    {upψ_h : V_h × Q_h × Φ_h}
    (huhW : upψ_h.1 ∈ velocityBallSet V_h ε C_p C_Sob)
    (hsol_h : IsDiscreteWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h)
    (v_h : V_h) (q_h : Q_h) (φ_h : Φ_h) :
    ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) - upψ_h.1‖ +
      ‖(upψ.2.1 : SobolevL2 Ω) - upψ_h.2.1‖ +
      ‖(upψ.2.2 : SobolevH1 Ω) - upψ_h.2.2‖ ≤
      ceaConstant n μ ε C_p C_Sob E_bar κ.upperConst β_h ‖g‖ *
        (‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) - v_h‖ +
          ‖(upψ.2.1 : SobolevL2 Ω) - q_h‖ +
          ‖(upψ.2.2 : SobolevH1 Ω) - φ_h‖) := by
  rcases upψ with ⟨u, p, ψ⟩
  rcases upψ_h with ⟨u_h, p_h, ψ_h⟩
  rw [isCoupledWeakSolution_iff] at hsol
  rw [isDiscreteWeakSolution_iff, isCoupledWeakSolution_iff] at hsol_h
  obtain ⟨hsol_u, hsol_p, hsol_ψ⟩ := hsol
  obtain ⟨hsolh_u, hsolh_p, hsolh_ψ⟩ := hsol_h
  have hβh : 0 < β_h := hbh.pos
  have hψ_op : ψ = elecSolutionOp hε hCp hSob hpoinΦ κ g huW :=
    eq_elecSolutionOp hε hCp hSob hpoinΦ κ g huW hsol_ψ
  have hψh_op : ψ_h = elecSolutionOp hε hCp hSob hpoinΦh κ g huhW :=
    eq_elecSolutionOp hε hCp hSob hpoinΦh κ g huhW hsolh_ψ
  have hψZ : (ψ : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar := by
    rw [hψ_op]
    exact elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 huW
  have hψhZ : (ψ_h : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar := by
    rw [hψh_op]
    exact elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦh κ f g h211 huhW
  have huph_op : (u_h, p_h) = flowSolutionOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ := by
    refine eq_flowSolutionOp hμ hCp hSob hE hpoinVh hbh κ f g hψhZ (fun v_h ↦ ?_) hsolh_p
    have hv1 := hsolh_u v_h
    have hpv := perturbedViscousBilin_apply hSob hE μ ψ_h.1 u_h.1 v_h.1
    exact (congrArg (fun r ↦ r + divPressureBilin v_h.1 p_h.1) hpv).trans hv1
  let L_flow := (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + κ.upperConst)
  let K_u := (4 * C_p ^ 4 * C_Sob ^ 2 / ε ^ 2) * ‖g‖
  have hL_flow_nn : 0 ≤ L_flow := by
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  have hL_pres_nn : 0 ≤ (1 / β_h) * (E_bar * (ε / (2 * C_p ^ 2) + κ.upperConst) +
      ceaMa μ C_p * L_flow) := by
    have := hE.1.le; have := κ.upperConst_pos.le; dsimp [ceaMa]; positivity
  have hC_ψ_pos : 0 < 1 + (2 * C_p ^ 2 / ε) * (κ.upperConst + ε / (2 * C_p ^ 2) + ε) := by
    have := κ.upperConst_pos.le; positivity
  have hK_u_nn : 0 ≤ K_u := by positivity
  have hθ_lt_one : L_flow * K_u < 1 := by
    rw [smallDataContractionCondition_iff] at h213
    have hθ_eq : L_flow * K_u = (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
        (ε + 2 * C_p ^ 2 * κ.upperConst) * ‖g‖ :=
      theta_algebraic_eq (C_Sob := C_Sob) (E_bar := E_bar)
        (K_bar := κ.upperConst) (norm_g := ‖g‖) hμ.ne' hε.ne' hCp.ne'
    rw [hθ_eq]
    exact h213
  have hCu1_pos : 0 < ceaCu1 n μ C_p β_h := by dsimp [ceaCu1, ceaMa, ceaAlpha, ceaMb]; positivity
  have hCu2_nn : 0 ≤ ceaCu2 n μ C_p := by dsimp [ceaCu2, ceaAlpha, ceaMb]; positivity
  have hCp1_pos : 0 < ceaCp1 μ C_p β_h := by dsimp [ceaCp1, ceaMa]; positivity
  have hCp2_pos : 0 < ceaCp2 n β_h := by dsimp [ceaCp2, ceaMb]; positivity
  have hup := cea_flow_total_err hμ hε hCp hSob hE hVsub hQsub hpoinVh hbh κ f g
    hψZ hsol_u hsol_p huhW hψhZ huph_op v_h q_h
  have hψ_err := elec_galerkin_error_le hε hCp hSob hΦsub hpoinΦ hpoinΦh κ g
    huW hsol_ψ huhW hsolh_ψ φ_h
  dsimp only [ceaConstant]
  exact cea_coupled_algebra hL_flow_nn hL_pres_nn hC_ψ_pos hK_u_nn hCu1_pos hCu2_nn
    hCp1_pos hCp2_pos (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hθ_lt_one
    rfl rfl rfl rfl hup.1 hup.2 hψ_err

end

end Papers.arxiv_2502_06455

end
