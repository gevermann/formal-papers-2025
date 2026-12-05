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

/-!
# Continuous Well-Posedness of the Stokes–Poisson–Boltzmann System (`arXiv:2502.06455v2`, Section 2)

This module formalizes the continuous fixed-point analysis and well-posedness theorems of
`arXiv:2502.06455v2`, Section 2 (`(2.1)`, `(2.10)`–`(2.15)`, Lemma 2.1, and Theorem 1):

1. `SmallDataBallCondition` (`(2.11)`) and `SmallDataContractionCondition` (`(2.12)`).
2. `coupledFixedPointOp` (`T : W → W`, `(2.10)`).
3. **Lemma 2.1**: `coupledFixedPointOp_mapsTo_velocityBallSet` — under `(2.11)`, `S^elec(W) ⊆ Z`
   and `T(W) ⊆ W`.
4. **Theorem 1**: `existsUnique_subspace_fixedPoint`, `existsUnique_subspace_weakSolution`,
   `existsUnique_continuous_weakSolution` (stability `(2.13)`), and
   `continuous_weakSolution_mem_potentialBoxSet` (box bounds `α ≤ ψ ≤ β` a.e. in `Ω`).
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06455

public section

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-! ### 1. Small-Data Conditions `(2.11)` and `(2.12)` and Coupled Map `T` `(2.10)` -/

/-- Small-data ball-mapping hypothesis `(2.11)`:
`4 C_p^4 C_Sob^2 (μ ε)^{-1} (1 + Ē + 2 K̄ Ē C_p^2 ε^{-1}) (‖f‖_{0,Ω} + ‖g‖_{0,Ω}) ≤ 1`. -/
def SmallDataBallCondition (μ ε C_p C_Sob E_bar K_bar norm_f norm_g : ℝ) : Prop :=
  (4 * C_p ^ 4 * C_Sob ^ 2 / (μ * ε)) *
    (1 + E_bar + 2 * K_bar * E_bar * C_p ^ 2 / ε) * (norm_f + norm_g) ≤ 1

/-- Specification equivalence for `SmallDataBallCondition` across module boundaries. -/
theorem smallDataBallCondition_iff {μ ε C_p C_Sob E_bar K_bar norm_f norm_g : ℝ} :
    SmallDataBallCondition μ ε C_p C_Sob E_bar K_bar norm_f norm_g ↔
      (4 * C_p ^ 4 * C_Sob ^ 2 / (μ * ε)) *
        (1 + E_bar + 2 * K_bar * E_bar * C_p ^ 2 / ε) * (norm_f + norm_g) ≤ 1 := by
  rfl

/-- Small-data strict-contraction hypothesis `(2.12)`:
`4 C_p^4 C_Sob^2 Ē (μ ε^2)^{-1} (ε + 2 C_p^2 K̄) ‖g‖_{0,Ω} < 1`. -/
def SmallDataContractionCondition (μ ε C_p C_Sob E_bar K_bar norm_g : ℝ) : Prop :=
  (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
    (ε + 2 * C_p ^ 2 * K_bar) * norm_g < 1

/-- Specification equivalence for `SmallDataContractionCondition` across module boundaries. -/
theorem smallDataContractionCondition_iff {μ ε C_p C_Sob E_bar K_bar norm_g : ℝ} :
    SmallDataContractionCondition μ ε C_p C_Sob E_bar K_bar norm_g ↔
      (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
        (ε + 2 * C_p ^ 2 * K_bar) * norm_g < 1 := by
  rfl

lemma elec_ball_bound_of_smallDataBall {μ ε C_p C_Sob E_bar K_bar norm_f norm_g : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : 0 < C_Sob)
    (hE : 0 ≤ E_bar) (hK : 0 < K_bar) (hf : 0 ≤ norm_f) (hg : 0 ≤ norm_g)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar K_bar norm_f norm_g) :
    (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε)) * norm_g ≤ 1 := by
  have h1 : E_bar ≤ 1 + E_bar + 2 * K_bar * E_bar * C_p ^ 2 / ε := by
    have : 0 ≤ 2 * K_bar * E_bar * C_p ^ 2 / ε := by positivity
    linarith
  have h2 : norm_g ≤ norm_f + norm_g := by linarith
  have h3 : (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε)) * norm_g ≤
      (4 * C_p ^ 4 * C_Sob ^ 2 / (μ * ε)) *
        (1 + E_bar + 2 * K_bar * E_bar * C_p ^ 2 / ε) * (norm_f + norm_g) := by
    have hrew : (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε)) * norm_g =
        (4 * C_p ^ 4 * C_Sob ^ 2 / (μ * ε)) * E_bar * norm_g := by ring
    rw [hrew]
    gcongr
  exact h3.trans h211

lemma elecSolutionOp_mem_potentialBallSet {μ ε C_p C_Sob E_bar : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob) :
    (elecSolutionOp hε hCp hSob hpoinΦ κ g hu : SobolevH1 Ω) ∈
      potentialBallSet μ C_p C_Sob E_bar := by
  rw [mem_potentialBallSet_iff]
  have hCSob_pos : 0 < C_Sob := hSob.1
  have hE_pos : 0 < E_bar := hE.1
  have hstab := norm_elecSolutionOp_le hε hCp hSob hpoinΦ κ g hu
  have hbound := elec_ball_bound_of_smallDataBall hμ hε hCp hCSob_pos hE_pos.le κ.upperConst_pos
    (norm_nonneg f) (norm_nonneg g) h211
  have hmul : (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε)) * ‖g‖ ≤ 1 := hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmul
  rw [le_div_iff₀ (by positivity)]
  calc ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g hu : SobolevH1 Ω)‖ *
          (2 * C_p ^ 2 * C_Sob ^ 2 * E_bar)
      ≤ ((2 * C_p ^ 2 / ε) * ‖g‖) * (2 * C_p ^ 2 * C_Sob ^ 2 * E_bar) :=
        mul_le_mul_of_nonneg_right hstab (by positivity)
    _ = ((4 * C_p ^ 4 * C_Sob ^ 2 * E_bar) * ‖g‖) / ε := by ring
    _ ≤ (1 * (μ * ε)) / ε := by gcongr
    _ = μ := by field_simp [hε.ne']

/-- Coupled fixed-point operator `T(û) := S^flow_1(S^elec(û))` (`(2.10)`) on `W`,
defined on any closed subspace `V ≤ H¹(Ω; ℝ^n)`, `Q_space ≤ L²(Ω)`, `Φ₀ ≤ H¹(Ω)`. -/
def coupledFixedPointOp {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (u_hat : velocityBallSet V ε C_p C_Sob) : V :=
  flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g
    (elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u_hat.2)

/-! ### 2. Lemma 2.1: `T(W) ⊆ W` -/

/-- **Lemma 2.1 (eqs. `(2.10)`–`(2.11)`):**
Under the small-data assumption `(2.11)`, the coupled operator `T` maps `W` into `W`. -/
theorem coupledFixedPointOp_mapsTo_velocityBallSet {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (u_hat : velocityBallSet V ε C_p C_Sob) :
    coupledFixedPointOp hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 u_hat ∈
      velocityBallSet V ε C_p C_Sob := by
  rw [mem_velocityBallSet_iff, coupledFixedPointOp]
  have hCSob_pos : 0 < C_Sob := hSob.1
  have hflow := norm_flowVelocityOp_le hμ hCp hSob hE hpoinV hb κ f g
    (elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u_hat.2)
  have helec := norm_elecSolutionOp_le hε hCp hSob hpoinΦ κ g u_hat.2
  have hcombine :
      ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g
          (elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u_hat.2) :
        TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
      (2 * C_p ^ 2 / μ) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
        (‖f‖ + ‖g‖) := by
    have hlin : ‖f‖ + E_bar * ‖g‖ +
        κ.upperConst * E_bar *
          ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g u_hat.2 : SobolevH1 Ω)‖ ≤
        (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖) := by
      have hterm : κ.upperConst * E_bar *
          ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g u_hat.2 : SobolevH1 Ω)‖ ≤
          (2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * ‖g‖ := by
        calc κ.upperConst * E_bar *
                ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g u_hat.2 : SobolevH1 Ω)‖
            ≤ κ.upperConst * E_bar * ((2 * C_p ^ 2 / ε) * ‖g‖) :=
              mul_le_mul_of_nonneg_left helec
                (mul_nonneg κ.upperConst_pos.le hE.1.le)
          _ = (2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * ‖g‖ := by ring
      have hf_nn := norm_nonneg f
      have hg_nn := norm_nonneg g
      have hE_nn := hE.1.le
      have hK_nn := κ.upperConst_pos.le
      have hcoef_nn : 0 ≤ 2 * κ.upperConst * E_bar * C_p ^ 2 / ε := by positivity
      nlinarith
    calc ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g
            (elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u_hat.2) :
          TauCeti.PDE.SobolevH1Vec Ω)‖
        ≤ (2 * C_p ^ 2 / μ) *
            (‖f‖ + E_bar * ‖g‖ +
              κ.upperConst * E_bar *
                ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g u_hat.2 : SobolevH1 Ω)‖) := hflow
      _ ≤ (2 * C_p ^ 2 / μ) *
            ((1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (2 * C_p ^ 2 / μ) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
            (‖f‖ + ‖g‖) := by ring
  have h211' := h211
  rw [SmallDataBallCondition, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at h211'
  rw [le_div_iff₀ (by positivity)]
  calc ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g
          (elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u_hat.2) :
        TauCeti.PDE.SobolevH1Vec Ω)‖ * (2 * C_p ^ 2 * C_Sob ^ 2)
      ≤ ((2 * C_p ^ 2 / μ) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
          (‖f‖ + ‖g‖)) * (2 * C_p ^ 2 * C_Sob ^ 2) :=
        mul_le_mul_of_nonneg_right hcombine (by positivity)
    _ = ((4 * C_p ^ 4 * C_Sob ^ 2) *
          (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖)) / μ := by ring
    _ ≤ (1 * (μ * ε)) / μ := by gcongr
    _ = ε := by field_simp [hμ.ne']

/-- Self-map `T_W : W → W` obtained by restricting `coupledFixedPointOp` to `W`. -/
def coupledBallSelfMap {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (u_hat : velocityBallSet V ε C_p C_Sob) : velocityBallSet V ε C_p C_Sob :=
  ⟨coupledFixedPointOp hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 u_hat,
    coupledFixedPointOp_mapsTo_velocityBallSet hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211
      u_hat⟩

/-! ### 3. Theorem 1: Contraction, Existence/Uniqueness & Stability -/

private lemma coupled_contraction_scalar_bound
    {μ ε C_p C_Sob E_bar K_bar norm_g norm_u2 norm_ψ2 norm_du : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : 0 < C_Sob)
    (hE : 0 ≤ E_bar) (hK : 0 ≤ K_bar)
    (hψ2_nn : 0 ≤ norm_ψ2) (hdu_nn : 0 ≤ norm_du)
    (hu2_ball : norm_u2 ≤ ε / (2 * C_p ^ 2 * C_Sob ^ 2))
    (hψ2_stab : norm_ψ2 ≤ (2 * C_p ^ 2 / ε) * norm_g) :
    (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * norm_u2 + K_bar) *
        ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * norm_ψ2 * norm_du) ≤
      ((4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
        (ε + 2 * C_p ^ 2 * K_bar) * norm_g) * norm_du := by
  have hcoef1 : C_Sob ^ 2 * norm_u2 + K_bar ≤ ε / (2 * C_p ^ 2) + K_bar := by
    have hmul : C_Sob ^ 2 * norm_u2 ≤ ε / (2 * C_p ^ 2) := by
      calc C_Sob ^ 2 * norm_u2
          ≤ C_Sob ^ 2 * (ε / (2 * C_p ^ 2 * C_Sob ^ 2)) :=
            mul_le_mul_of_nonneg_left hu2_ball (sq_nonneg _)
        _ = ε / (2 * C_p ^ 2) := by field_simp [hCp.ne', hSob.ne']
    linarith
  have hprod :
      (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * norm_u2 + K_bar) *
        ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * norm_ψ2) ≤
      (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
        (ε + 2 * C_p ^ 2 * K_bar) * norm_g := by
    have h1 :
        (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * norm_u2 + K_bar) *
          ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * norm_ψ2) ≤
        (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar) *
          ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * ((2 * C_p ^ 2 / ε) * norm_g)) := by
      gcongr
    have halg :
        (2 * C_p ^ 2 * E_bar / μ) * (ε / (2 * C_p ^ 2) + K_bar) *
          ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * ((2 * C_p ^ 2 / ε) * norm_g)) =
        (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
          (ε + 2 * C_p ^ 2 * K_bar) * norm_g := by
      field_simp [hμ.ne', hε.ne', hCp.ne']
      ring
    exact h1.trans_eq halg
  calc (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * norm_u2 + K_bar) *
          ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * norm_ψ2 * norm_du)
      = ((2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * norm_u2 + K_bar) *
          ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) * norm_ψ2)) * norm_du := by ring
    _ ≤ ((4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
          (ε + 2 * C_p ^ 2 * K_bar) * norm_g) * norm_du :=
        mul_le_mul_of_nonneg_right hprod hdu_nn

/-- Strict contraction of `T_W : W → W` under `(2.11)` and `(2.12)`. -/
theorem coupledBallSelfMap_contractingWith {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖) :
    ∃ L : NNReal, ContractingWith L
      (coupledBallSelfMap hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211) := by
  have hCSob_pos : 0 < C_Sob := hSob.1
  have hL_nn :
      0 ≤ (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
        (ε + 2 * C_p ^ 2 * κ.upperConst) * ‖g‖ := by
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  let L : NNReal :=
    ⟨(4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
      (ε + 2 * C_p ^ 2 * κ.upperConst) * ‖g‖, hL_nn⟩
  have hL_lt_one : L < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    exact h213
  refine ⟨L, hL_lt_one, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  have hdist_u : dist u₁ u₂ = ‖u₁.1 - u₂.1‖ := dist_eq_norm u₁.1 u₂.1
  rw [Subtype.dist_eq, dist_eq_norm, hdist_u]
  have hψ₁ := elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u₁.2
  have hψ₂ := elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 u₂.2
  have hflow_lip := norm_flowVelocityOp_sub_le hμ hCp hSob hE hpoinV hb κ f g hψ₁ hψ₂
  have helec_lip := norm_elecSolutionOp_sub_le hε hCp hSob hpoinΦ κ g u₁.2 u₂.2
  have hu₂_ball :
      ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
        ε / (2 * C_p ^ 2 * C_Sob ^ 2) :=
    mem_velocityBallSet_iff.mp
      (coupledFixedPointOp_mapsTo_velocityBallSet hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 u₂)
  have hψ₂_stab :
      ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g u₂.2 : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ :=
    norm_elecSolutionOp_le hε hCp hSob hpoinΦ κ g u₂.2
  have hcoef_nn :
      0 ≤ (2 * C_p ^ 2 * E_bar / μ) *
        (C_Sob ^ 2 *
          ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ : TauCeti.PDE.SobolevH1Vec Ω)‖ +
          κ.upperConst) := by
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  have hstep1 :
      ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₁ : TauCeti.PDE.SobolevH1Vec Ω) -
          (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
        (2 * C_p ^ 2 * E_bar / μ) *
          (C_Sob ^ 2 *
            ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ : TauCeti.PDE.SobolevH1Vec Ω)‖ +
            κ.upperConst) *
          ((2 * C_Sob ^ 2 * C_p ^ 2 / ε) *
            ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g u₂.2 : SobolevH1 Ω)‖ *
            ‖(u₁.1 : TauCeti.PDE.SobolevH1Vec Ω) - u₂.1‖) :=
    hflow_lip.trans (mul_le_mul_of_nonneg_left helec_lip hcoef_nn)
  have hstep2 := coupled_contraction_scalar_bound hμ hε hCp hCSob_pos hE.1.le
    κ.upperConst_pos.le
    (norm_nonneg (elecSolutionOp hε hCp hSob hpoinΦ κ g u₂.2 : SobolevH1 Ω))
    (norm_nonneg ((u₁.1 : TauCeti.PDE.SobolevH1Vec Ω) - u₂.1))
    hu₂_ball hψ₂_stab
  exact hstep1.trans hstep2

/-- Unique fixed point `u ∈ W` of `T` under `(2.11)` and `(2.12)`. -/
theorem existsUnique_subspace_fixedPoint {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖) :
    ∃! u : velocityBallSet V ε C_p C_Sob,
      coupledBallSelfMap hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 u = u := by
  have : CompleteSpace (velocityBallSet V ε C_p C_Sob) :=
    (isComplete_velocityBallSet (V := V) ε C_p C_Sob).completeSpace_coe
  obtain ⟨L, hcw⟩ :=
    coupledBallSelfMap_contractingWith hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 h213
  let u₀ : velocityBallSet V ε C_p C_Sob := ⟨0, zero_mem_velocityBallSet hε.le⟩
  let u := hcw.efixedPoint _ u₀ (edist_ne_top _ _)
  refine ⟨u, hcw.efixedPoint_isFixedPt (edist_ne_top _ _), fun u' hu' ↦ ?_⟩
  exact (hcw.eq_or_edist_eq_top_of_fixedPoints hu'
    (hcw.efixedPoint_isFixedPt (edist_ne_top _ _))).resolve_right (edist_ne_top _ _)

/-- Coupled variational weak formulation `(2.1)` / `(3.1)` on subspaces `(V, Q_space, Φ₀)`:
find `(u, p, ψ) ∈ V × Q_space × Φ₀` such that:
- `a(u, v) + A^ψ(u, v) + b(v, p) = F^ψ(v)` for all `v ∈ V`,
- `b(u, q) = 0` for all `q ∈ Q_space`,
- `(κ(ψ), φ) + c(u; ψ, φ) + d(ψ, φ) = G(φ)` for all `φ ∈ Φ₀`. -/
def IsCoupledWeakSolution {C_Sob E_bar : ℝ} (_hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_space : Submodule ℝ (SobolevL2 Ω))
    (Φ₀ : Submodule ℝ (SobolevH1 Ω))
    (μ ε : ℝ) (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (upψ : V × Q_space × Φ₀) : Prop :=
  (∀ v : V,
    viscousBilin μ upψ.1.1 v.1 + electricDragForm E upψ.2.2.1 upψ.1.1 v.1 +
      divPressureBilin v.1 upψ.2.1.1 = flowRhsFunctional hE κ f g upψ.2.2.1 v.1) ∧
  (∀ q : Q_space, divPressureBilin upψ.1.1 q.1 = 0) ∧
  (∀ φ : Φ₀,
    ⟪chargePotentialL2 κ upψ.2.2.1, TauCeti.W1p.value φ.1⟫_ℝ +
      advectionForm upψ.1.1 upψ.2.2.1 φ.1 + diffusionBilin ε upψ.2.2.1 φ.1 =
      potentialRhsFunctional g φ.1)

/-- Specification equivalence for `IsCoupledWeakSolution` across module boundaries. -/
theorem isCoupledWeakSolution_iff {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_space : Submodule ℝ (SobolevL2 Ω))
    (Φ₀ : Submodule ℝ (SobolevH1 Ω))
    (μ ε : ℝ) (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (upψ : V × Q_space × Φ₀) :
    IsCoupledWeakSolution hSob hE V Q_space Φ₀ μ ε κ f g upψ ↔
      (∀ v : V,
        viscousBilin μ upψ.1.1 v.1 + electricDragForm E upψ.2.2.1 upψ.1.1 v.1 +
          divPressureBilin v.1 upψ.2.1.1 = flowRhsFunctional hE κ f g upψ.2.2.1 v.1) ∧
      (∀ q : Q_space, divPressureBilin upψ.1.1 q.1 = 0) ∧
      (∀ φ : Φ₀,
        ⟪chargePotentialL2 κ upψ.2.2.1, TauCeti.W1p.value φ.1⟫_ℝ +
          advectionForm upψ.1.1 upψ.2.2.1 φ.1 + diffusionBilin ε upψ.2.2.1 φ.1 =
          potentialRhsFunctional g φ.1) := by
  rfl

/-- Unified subspace well-posedness and stability theorem (`(2.13)` / `(3.2)`):
under `(2.11)`, `(2.12)`, and inf-sup `β > 0`, there is a unique `(u, p, ψ) ∈ V × Q_space × Φ₀`
with `u ∈ W` solving `IsCoupledWeakSolution`, satisfying `‖ψ‖ ≤ (2 C_p^2 / ε) ‖g‖` and
`‖u‖ + ‖p‖ ≤ (2 C_p^2 / μ + (2 C_p^2 + 2) / β) (1 + Ē + 2 K̄ Ē C_p^2 / ε) (‖f‖ + ‖g‖)`. -/
theorem existsUnique_subspace_weakSolution {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖) :
    ∃! upψ : V × Q_space × Φ₀,
      upψ.1 ∈ velocityBallSet V ε C_p C_Sob ∧
      IsCoupledWeakSolution hSob hE V Q_space Φ₀ μ ε κ f g upψ ∧
      ‖(upψ.2.2 : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ ∧
      ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω)‖ + ‖(upψ.2.1 : SobolevL2 Ω)‖ ≤
        (2 * C_p ^ 2 / μ + (2 * C_p ^ 2 + 2) / β) *
          (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖) := by
  obtain ⟨uW, huW_fp, huW_uniq⟩ :=
    existsUnique_subspace_fixedPoint hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 h213
  let ψ : Φ₀ := elecSolutionOp hε hCp hSob hpoinΦ κ g uW.2
  have hψZ : (ψ : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar :=
    elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 uW.2
  let p : Q_space := flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψZ
  have hu_eq : uW.1 = flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψZ :=
    congrArg Subtype.val huW_fp.symm
  have hsol : IsCoupledWeakSolution hSob hE V Q_space Φ₀ μ ε κ f g (uW.1, p, ψ) := by
    refine ⟨fun v ↦ ?_, fun q ↦ ?_, fun φ ↦ ?_⟩
    · have h1 := flowSolutionOp_vel_eq hμ hCp hSob hE hpoinV hb κ f g hψZ v
      have hp0 := perturbedViscousBilin_apply hSob hE μ ψ.1 uW.1.1 v.1
      have hcongr :
          perturbedViscousBilin hSob hE μ ψ.1 uW.1.1 v.1 + divPressureBilin v.1 p.1 =
          perturbedViscousBilin hSob hE μ ψ.1
            (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψZ).1 v.1 +
          divPressureBilin v.1 (flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψZ).1 :=
        congrArg (fun x ↦ perturbedViscousBilin hSob hE μ ψ.1 x.1 v.1 +
          divPressureBilin v.1 (flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψZ).1) hu_eq
      linear_combination -hp0 + hcongr + h1
    · have h2 := flowSolutionOp_div_eq hμ hCp hSob hE hpoinV hb κ f g hψZ q
      exact (congrArg (fun x ↦ divPressureBilin x.1 q.1) hu_eq).trans h2
    · exact elecSolutionOp_eq hε hCp hSob hpoinΦ κ g uW.2 φ
  have hψ_stab : ‖(ψ : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ :=
    norm_elecSolutionOp_le hε hCp hSob hpoinΦ κ g uW.2
  have hlin : ‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖(ψ : SobolevH1 Ω)‖ ≤
      (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖) := by
    have hterm : κ.upperConst * E_bar * ‖(ψ : SobolevH1 Ω)‖ ≤
        (2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * ‖g‖ := by
      calc κ.upperConst * E_bar * ‖(ψ : SobolevH1 Ω)‖
          ≤ κ.upperConst * E_bar * ((2 * C_p ^ 2 / ε) * ‖g‖) :=
            mul_le_mul_of_nonneg_left hψ_stab (mul_nonneg κ.upperConst_pos.le hE.1.le)
        _ = (2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * ‖g‖ := by ring
    have hf_nn := norm_nonneg f
    have hg_nn := norm_nonneg g
    have hE_nn := hE.1.le
    have hK_nn := κ.upperConst_pos.le
    have hcoef_nn : 0 ≤ 2 * κ.upperConst * E_bar * C_p ^ 2 / ε := by positivity
    nlinarith
  have hu_stab : ‖(uW.1 : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
      (2 * C_p ^ 2 / μ) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
        (‖f‖ + ‖g‖) := by
    rw [hu_eq]
    calc ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψZ : TauCeti.PDE.SobolevH1Vec Ω)‖
        ≤ (2 * C_p ^ 2 / μ) *
            (‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖(ψ : SobolevH1 Ω)‖) :=
          norm_flowVelocityOp_le hμ hCp hSob hE hpoinV hb κ f g hψZ
      _ ≤ (2 * C_p ^ 2 / μ) *
            ((1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (2 * C_p ^ 2 / μ) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
            (‖f‖ + ‖g‖) := by ring
  have hp_stab : ‖(p : SobolevL2 Ω)‖ ≤
      ((2 * C_p ^ 2 + 2) / β) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
        (‖f‖ + ‖g‖) := by
    have hβ := hb.pos
    calc ‖(p : SobolevL2 Ω)‖
        ≤ ((2 * C_p ^ 2 + 2) / β) *
            (‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖(ψ : SobolevH1 Ω)‖) :=
          norm_flowPressureOp_le hμ hCp hSob hE hpoinV hb κ f g hψZ
      _ ≤ ((2 * C_p ^ 2 + 2) / β) *
            ((1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = ((2 * C_p ^ 2 + 2) / β) * (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) *
            (‖f‖ + ‖g‖) := by ring
  have hup_stab :
      ‖(uW.1 : TauCeti.PDE.SobolevH1Vec Ω)‖ + ‖(p : SobolevL2 Ω)‖ ≤
        (2 * C_p ^ 2 / μ + (2 * C_p ^ 2 + 2) / β) *
          (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖) := by
    linarith
  refine ⟨(uW.1, p, ψ), ⟨uW.2, hsol, hψ_stab, hup_stab⟩, ?_⟩
  rintro ⟨u', p', ψ'⟩ ⟨hu'W, ⟨h1', h2', h3'⟩, -, -⟩
  have hψ'_eq : ψ' = elecSolutionOp hε hCp hSob hpoinΦ κ g hu'W :=
    eq_elecSolutionOp hε hCp hSob hpoinΦ κ g hu'W h3'
  have hψ'Z : (ψ' : SobolevH1 Ω) ∈ potentialBallSet μ C_p C_Sob E_bar := by
    rw [hψ'_eq]
    exact elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 hu'W
  have hup'_eq : (u', p') = flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ'Z := by
    refine eq_flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ'Z (fun v ↦ ?_) h2'
    have hv1 := h1' v
    have hpv := perturbedViscousBilin_apply hSob hE μ ψ'.1 u'.1 v.1
    linarith
  have hu'W_fp : coupledBallSelfMap hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211
      ⟨u', hu'W⟩ = ⟨u', hu'W⟩ := by
    ext1
    change coupledFixedPointOp hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 ⟨u', hu'W⟩ = u'
    rw [coupledFixedPointOp]
    have hu'_flow : flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ'Z = u' :=
      (flowSolutionOp_fst hμ hCp hSob hE hpoinV hb κ f g hψ'Z).symm.trans
        (congrArg Prod.fst hup'_eq.symm)
    have hψ'_coe : (elecSolutionOp hε hCp hSob hpoinΦ κ g hu'W : SobolevH1 Ω) = ψ' :=
      congrArg Subtype.val hψ'_eq.symm
    have hflow_congr :
        flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g
          (elecSolutionOp_mem_potentialBallSet hμ hε hCp hSob hE hpoinΦ κ f g h211 hu'W) =
        flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ'Z := by
      have hsub :
          ∀ {ψ₁ ψ₂ : SobolevH1 Ω} (hψ_eq : ψ₁ = ψ₂)
            (hψ₁ : ψ₁ ∈ potentialBallSet μ C_p C_Sob E_bar)
            (hψ₂ : ψ₂ ∈ potentialBallSet μ C_p C_Sob E_bar),
            flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₁ =
              flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ := by
        intro ψ₁ ψ₂ hψ_eq hψ₁ hψ₂
        subst hψ_eq
        rfl
      exact hsub hψ'_coe _ _
    exact hflow_congr.trans hu'_flow
  have hu'_eq : (⟨u', hu'W⟩ : velocityBallSet V ε C_p C_Sob) = uW := huW_uniq _ hu'W_fp
  have hu'_val : u' = uW.1 := congrArg Subtype.val hu'_eq
  have hψ'_val : ψ' = ψ := by
    rw [hψ'_eq]
    congr 1
  have hp'_val : p' = p := by
    have hp'_flow : p' = flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ'Z :=
      (congrArg Prod.snd hup'_eq).trans (flowSolutionOp_snd hμ hCp hSob hE hpoinV hb κ f g hψ'Z)
    rw [hp'_flow]
    dsimp only [p]
    congr 1
    exact congrArg Subtype.val hψ'_val
  ext1
  · exact hu'_val
  · ext1
    · exact hp'_val
    · exact hψ'_val

-- @probe_exempt: Concrete nontrivial PDE domain instantiation requires proving the Sobolev
-- embedding `H¹(Ω) ↪ L⁴(Ω)` (`HasSobolevL4Embedding`), Poincaré inequality on `V` and `Φ₀`, and
-- continuous LBB inf-sup condition (`SatisfiesInfSupWith`) on a bounded Lipschitz domain
-- `Ω ⊆ ℝ^n` (`n = 2, 3`), which are outside current Mathlib/TauCeti. Non-vacuity of the charge
-- law, potential box, and small-data conditions for nonzero forcing data is proved in
-- `clampedSinhChargeLaw`, `nonempty_potentialBoxSet`, and `exists_nonzero_smallData_conditions`.
/-- **Theorem 1 (eqs. `(2.1)` & `(2.13)`):**
Continuous well-posedness and stability on `V × Q × Φ₀` (`Q = ⊤ = L²(Ω)`). -/
theorem existsUnique_continuous_weakSolution {μ ε C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (hb : (divPressureBilinSub V (⊤ : Submodule ℝ (SobolevL2 Ω))).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖) :
    ∃! upψ : V × (⊤ : Submodule ℝ (SobolevL2 Ω)) × Φ₀,
      upψ.1 ∈ velocityBallSet V ε C_p C_Sob ∧
      IsCoupledWeakSolution hSob hE V (⊤ : Submodule ℝ (SobolevL2 Ω)) Φ₀ μ ε κ f g upψ ∧
      ‖(upψ.2.2 : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ ∧
      ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω)‖ + ‖(upψ.2.1 : SobolevL2 Ω)‖ ≤
        (2 * C_p ^ 2 / μ + (2 * C_p ^ 2 + 2) / β) *
          (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖) := by
  have : CompleteSpace (⊤ : Submodule ℝ (SobolevL2 Ω)) := isClosed_univ.completeSpace_coe
  exact existsUnique_subspace_weakSolution hμ hε hCp hSob hE hpoinV hpoinΦ hb κ f g h211 h213

/-- Box-constrained potential membership (`(2.1)`): if a weak solution satisfies the
pointwise bounds `α ≤ ψ(x) ≤ β` a.e. in `Ω`, then `ψ ∈ potentialBoxSet Φ₀ α β`. -/
theorem continuous_weakSolution_mem_potentialBoxSet
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) (α β : ℝ) (ψ : Φ₀)
    (hbounds : ∀ᵐ x ∂domainMeasure Ω,
      α ≤ TauCeti.W1p.value (ψ : SobolevH1 Ω) x ∧ TauCeti.W1p.value (ψ : SobolevH1 Ω) x ≤ β) :
    ψ ∈ potentialBoxSet Φ₀ α β :=
  hbounds

end

end Papers.arxiv_2502_06455

end
