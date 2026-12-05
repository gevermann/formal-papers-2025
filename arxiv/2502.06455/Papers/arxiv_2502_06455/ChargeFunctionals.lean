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

public import Papers.arxiv_2502_06455.Spaces

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nonlinear Charge `L²` Lift and Right-Hand Side Linear Functionals

This module defines the `L²(Ω)` lift `chargePotentialL2` of the electrolyte charge nonlinearity
`κ(φ)` and the bounded right-hand side linear functionals `F^{ψ̂}` (`flowRhsFunctional`) and `G`
(`potentialRhsFunctional`) of the weak Stokes--Poisson--Boltzmann system `(2.1)`.

## Main declarations

- `Papers.arxiv_2502_06455.chargePotentialL2`,
  `Papers.arxiv_2502_06455.norm_chargePotentialL2_sub_le`,
  `Papers.arxiv_2502_06455.norm_chargePotentialL2_le`.
- `Papers.arxiv_2502_06455.flowRhsFunctional`,
  `Papers.arxiv_2502_06455.abs_flowRhsFunctional_le`,
  `Papers.arxiv_2502_06455.abs_flowRhsFunctional_sub_le`.
- `Papers.arxiv_2502_06455.potentialRhsFunctional`,
  `Papers.arxiv_2502_06455.abs_potentialRhsFunctional_le`.

## Source correspondence

- `arv_forANZIAM_REVISED.tex` (`arXiv:2502.06455v2`):
  - Section 2 (eq. `(2.1)`): right-hand side functionals `F^{ψ̂}` and `G` and their
    dual continuity bounds.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2502_06455

section ChargeFunctionals

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma continuous_chargeLaw (κ : ElectrolyteChargeLaw) : Continuous κ.toFun := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / κ.upperConst, div_pos hε κ.upperConst_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |κ.toFun y - κ.toFun x| ≤ κ.upperConst * |y - x| := κ.lipschitz y x
    _ < κ.upperConst * (ε / κ.upperConst) := mul_lt_mul_of_pos_left hy κ.upperConst_pos
    _ = ε := mul_div_cancel₀ ε κ.upperConst_pos.ne'

private lemma memLp_charge_comp (κ : ElectrolyteChargeLaw) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (domainMeasure Ω)) :
    MemLp (fun x ↦ κ (u x)) 2 (domainMeasure Ω) := by
  have haes : AEStronglyMeasurable (fun x ↦ κ (u x)) (domainMeasure Ω) :=
    (continuous_chargeLaw κ).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hpt : ∀ᵐ x ∂domainMeasure Ω, ‖κ (u x)‖ₑ ≤ ‖(κ.upperConst • u) x‖ₑ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    calc ‖κ (u x)‖ₑ = ENNReal.ofReal |κ (u x)| := by simp [Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (κ.upperConst * |u x|) := ENNReal.ofReal_le_ofReal (κ.abs_apply_le _)
      _ = ENNReal.ofReal |κ.upperConst * u x| := by
          rw [abs_mul, abs_of_pos κ.upperConst_pos]
      _ = ‖κ.upperConst * u x‖ₑ := by simp [Real.eNorm_eq_ofReal_abs]
  have hel : eLpNorm (fun x ↦ κ (u x)) 2 (domainMeasure Ω) ≤
      ‖κ.upperConst‖ₑ * eLpNorm u 2 (domainMeasure Ω) :=
    (eLpNorm_mono_eNorm_ae haes hpt).trans_eq
      (eLpNorm_const_smul κ.upperConst u 2 (domainMeasure Ω))
  exact lt_top_iff_ne_top.mpr
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu.eLpNorm_ne_top) hel)

/-- The nonlinear charge density `κ(φ)` lifted into `L²(Ω)` for `φ ∈ H¹(Ω)`. -/
def chargePotentialL2 (κ : ElectrolyteChargeLaw) (φ : SobolevH1 Ω) : SobolevL2 Ω :=
  (memLp_charge_comp κ (Lp.memLp (TauCeti.W1p.value φ))).toLp _

lemma chargePotentialL2_coeFn_ae (κ : ElectrolyteChargeLaw) (φ : SobolevH1 Ω) :
    (chargePotentialL2 κ φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun x ↦ κ (TauCeti.W1p.value φ x) :=
  MemLp.coeFn_toLp _

/-- Lipschitz bound `‖κ(φ₁) - κ(φ₂)‖_{L²(Ω)} ≤ K̄ ‖φ₁ - φ₂‖_{H¹(Ω)}`. -/
theorem norm_chargePotentialL2_sub_le (κ : ElectrolyteChargeLaw) (φ₁ φ₂ : SobolevH1 Ω) :
    ‖chargePotentialL2 κ φ₁ - chargePotentialL2 κ φ₂‖ ≤ κ.upperConst * ‖φ₁ - φ₂‖ := by
  have hpt : ∀ᵐ x ∂domainMeasure Ω,
      ‖((chargePotentialL2 κ φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) -
          (chargePotentialL2 κ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ₑ ≤
        ‖(κ.upperConst • TauCeti.W1p.value (φ₁ - φ₂) : EuclideanSpace ℝ (Fin n) → ℝ) x‖ₑ := by
    filter_upwards [chargePotentialL2_coeFn_ae κ φ₁, chargePotentialL2_coeFn_ae κ φ₂,
      TauCeti.W1p.value_sub_ae φ₁ φ₂] with x h1 h2 hval
    rw [Pi.sub_apply, h1, h2, Pi.smul_apply, smul_eq_mul]
    calc ‖κ (TauCeti.W1p.value φ₁ x) - κ (TauCeti.W1p.value φ₂ x)‖ₑ
        = ENNReal.ofReal |κ (TauCeti.W1p.value φ₁ x) - κ (TauCeti.W1p.value φ₂ x)| := by
          simp [Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (κ.upperConst * |TauCeti.W1p.value φ₁ x - TauCeti.W1p.value φ₂ x|) :=
          ENNReal.ofReal_le_ofReal (κ.lipschitz _ _)
      _ = ENNReal.ofReal |κ.upperConst * TauCeti.W1p.value (φ₁ - φ₂) x| := by
          rw [hval, Pi.sub_apply, abs_mul, abs_of_pos κ.upperConst_pos]
      _ = ‖κ.upperConst * TauCeti.W1p.value (φ₁ - φ₂) x‖ₑ := by
          simp [Real.eNorm_eq_ofReal_abs]
  have haes : AEStronglyMeasurable
      ((chargePotentialL2 κ φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) -
        (chargePotentialL2 κ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ)) (domainMeasure Ω) :=
    (Lp.memLp (chargePotentialL2 κ φ₁)).aestronglyMeasurable.sub
      (Lp.memLp (chargePotentialL2 κ φ₂)).aestronglyMeasurable
  have hel := (eLpNorm_mono_eNorm_ae haes hpt).trans_eq
    (eLpNorm_const_smul (c := κ.upperConst)
      (f := (TauCeti.W1p.value (φ₁ - φ₂) : EuclideanSpace ℝ (Fin n) → ℝ))
      (p := 2) (μ := domainMeasure Ω))
  rw [eLpNorm_congr_ae (Lp.coeFn_sub (chargePotentialL2 κ φ₁) (chargePotentialL2 κ φ₂)).symm] at hel
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (Lp.eLpNorm_ne_top _)) hel
  rw [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm,
    Real.norm_of_nonneg κ.upperConst_pos.le, ← Lp.norm_def] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le _) κ.upperConst_pos.le)

/-- Norm bound `‖κ(φ)‖_{L²(Ω)} ≤ K̄ ‖φ‖_{H¹(Ω)}`. -/
theorem norm_chargePotentialL2_le (κ : ElectrolyteChargeLaw) (φ : SobolevH1 Ω) :
    ‖chargePotentialL2 κ φ‖ ≤ κ.upperConst * ‖φ‖ := by
  have h0 : chargePotentialL2 κ (0 : SobolevH1 Ω) = 0 := by
    refine Lp.ext ?_
    have hv0 : TauCeti.W1p.value (0 : SobolevH1 Ω) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    filter_upwards [chargePotentialL2_coeFn_ae κ (0 : SobolevH1 Ω),
      Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x hx hz
    rw [hx, hz, Pi.zero_apply, hv0, hz, Pi.zero_apply, κ.map_zero]
  simpa [h0] using norm_chargePotentialL2_sub_le κ φ 0

private lemma holderTriple_two_two : ENNReal.HolderTriple 2 2 1 where
  inv_add_inv_eq_inv := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [h2, h1, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num

private lemma memLp_finset_sum_cf {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p (domainMeasure Ω)) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p (domainMeasure Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        (fun x ↦ f a x) + (fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def vecEuclidVal_cf (v : TauCeti.PDE.SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ TauCeti.W1p.value (v i) x)

private lemma vecEuclidVal_cf_eq_sum (v : TauCeti.PDE.SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    vecEuclidVal_cf v x =
      ∑ i : Fin n, TauCeti.W1p.value (v i) x • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [vecEuclidVal_cf, Pi.single_apply]

private lemma aestronglyMeasurable_vecEuclidVal_cf (v : TauCeti.PDE.SobolevH1Vec Ω) :
    AEStronglyMeasurable (vecEuclidVal_cf v) (domainMeasure Ω) := by
  have heq : vecEuclidVal_cf v =
      ∑ i : Fin n, fun x ↦ TauCeti.W1p.value (v i) x • EuclideanSpace.single i (1 : ℝ) := by
    ext x
    simp [vecEuclidVal_cf_eq_sum v x]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    ((Lp.memLp (TauCeti.W1p.value (v i))).aestronglyMeasurable).smul_const
      (EuclideanSpace.single i (1 : ℝ))

private lemma piLp_norm_le_sum_cf {ι : Type*} [Fintype ι]
    (x : PiLp 2 (fun _ : ι ↦ ℝ)) : ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

private lemma memLp_top_electricCoord_cf {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (j : Fin n) :
    MemLp (fun x ↦ E x j) ⊤ (domainMeasure Ω) := by
  have haes : AEStronglyMeasurable (fun x ↦ E x j) (domainMeasure Ω) :=
    ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).comp_aestronglyMeasurable hE.2.1
  rw [MemLp, eLpNorm_exponent_top]
  · refine eLpNormEssSup_lt_top_of_ae_bound (C := E_bar) ?_
    filter_upwards [hE.2.2] with x hx
    exact (PiLp.norm_apply_le (E x) j).trans hx
  · exact haes

private lemma integrable_l2_dot_electric {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (h : SobolevL2 Ω)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    Integrable (fun x ↦ h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x))
      (domainMeasure Ω) := by
  have := holderTriple_two_two
  have h2 : MemLp (fun x ↦ ∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)
      2 (domainMeasure Ω) :=
    memLp_finset_sum_cf Finset.univ fun j _ ↦
      (memLp_top_electricCoord_cf hE j).mul (Lp.memLp (TauCeti.W1p.value (v j)))
  exact (Lp.memLp h).integrable_mul h2

private lemma memLp_two_vecEuclidVal (v : TauCeti.PDE.SobolevH1Vec Ω) :
    MemLp (vecEuclidVal_cf v) 2 (domainMeasure Ω) := by
  have hcomp (j : Fin n) : MemLp (fun x ↦ TauCeti.W1p.value (v j) x) 2 (domainMeasure Ω) :=
    Lp.memLp _
  have hpt : ∀ᵐ x ∂domainMeasure Ω,
      ‖vecEuclidVal_cf v x‖ₑ ≤ ‖(∑ j ∈ Finset.univ, fun x ↦ ‖TauCeti.W1p.value (v j) x‖) x‖ₑ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Finset.sum_apply]
    have hgnn : 0 ≤ ∑ j : Fin n, ‖TauCeti.W1p.value (v j) x‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖vecEuclidVal_cf v x‖ₑ = ENNReal.ofReal ‖vecEuclidVal_cf v x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑ j : Fin n, ‖TauCeti.W1p.value (v j) x‖) :=
          ENNReal.ofReal_le_ofReal (piLp_norm_le_sum_cf (vecEuclidVal_cf v x))
      _ = ‖∑ j : Fin n, ‖TauCeti.W1p.value (v j) x‖‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hgnn]
  have hel : eLpNorm (vecEuclidVal_cf v) 2 (domainMeasure Ω) ≤
      ∑ j : Fin n, eLpNorm (fun x ↦ TauCeti.W1p.value (v j) x) 2 (domainMeasure Ω) := by
    calc eLpNorm (vecEuclidVal_cf v) 2 (domainMeasure Ω)
        ≤ eLpNorm (∑ j ∈ Finset.univ, fun x ↦ ‖TauCeti.W1p.value (v j) x‖) 2 (domainMeasure Ω) :=
          eLpNorm_mono_eNorm_ae (aestronglyMeasurable_vecEuclidVal_cf v) hpt
      _ ≤ ∑ j ∈ Finset.univ, eLpNorm (fun x ↦ ‖TauCeti.W1p.value (v j) x‖) 2 (domainMeasure Ω) :=
          eLpNorm_sum_le one_le_two
      _ = ∑ j : Fin n, eLpNorm (fun x ↦ TauCeti.W1p.value (v j) x) 2 (domainMeasure Ω) :=
          Finset.sum_congr rfl fun j _ ↦
            eLpNorm_norm (fun x ↦ TauCeti.W1p.value (v j) x) (hcomp j).aestronglyMeasurable
  exact lt_top_iff_ne_top.mpr
    (ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun j _ ↦ (hcomp j).eLpNorm_ne_top) hel)

private lemma eLpNorm_two_vecEuclidVal_le (v : TauCeti.PDE.SobolevH1Vec Ω) :
    (eLpNorm (vecEuclidVal_cf v) 2 (domainMeasure Ω)).toReal ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  have hsq_eq : (fun x ↦ ‖vecEuclidVal_cf v x‖ ^ 2) =
      fun x ↦ ∑ j : Fin n, (TauCeti.W1p.value (v j) x) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vecEuclidVal_cf, Real.norm_eq_abs, sq_abs]
  have h1_sq :
      (eLpNorm (fun x ↦ ‖vecEuclidVal_cf v x‖ ^ 2) 1 (domainMeasure Ω)).toReal =
        (eLpNorm (vecEuclidVal_cf v) 2 (domainMeasure Ω)).toReal ^ 2 := by
    have hrpow := eLpNorm_norm_rpow (p := 1) (q := 2) (vecEuclidVal_cf v)
      (aestronglyMeasurable_vecEuclidVal_cf v) (by norm_num)
    have hp : (1 : ℝ≥0∞) * ENNReal.ofReal 2 = 2 := by norm_num
    rw [hp] at hrpow
    have hreal := congrArg ENNReal.toReal hrpow
    rw [← ENNReal.toReal_rpow] at hreal
    simpa only [Real.rpow_two] using hreal
  have hsum1 :
      (eLpNorm (fun x ↦ ∑ j : Fin n, (TauCeti.W1p.value (v j) x) ^ 2) 1
          (domainMeasure Ω)).toReal ≤
        ∑ j : Fin n,
          (eLpNorm (fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) 1 (domainMeasure Ω)).toReal := by
    have hsq_mem (j : Fin n) :
        MemLp (fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) 1 (domainMeasure Ω) := by
      have hnorm := (Lp.memLp (TauCeti.W1p.value (v j))).norm_rpow (by norm_num) (by norm_num)
      simpa [Real.norm_eq_abs, sq_abs] using hnorm
    have hsum_fn : (∑ j ∈ Finset.univ, fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) =
        fun x ↦ ∑ j : Fin n, (TauCeti.W1p.value (v j) x) ^ 2 := by
      ext x; simp
    have hle : eLpNorm (fun x ↦ ∑ j : Fin n, (TauCeti.W1p.value (v j) x) ^ 2) 1
        (domainMeasure Ω) ≤
        ∑ j : Fin n, eLpNorm (fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) 1 (domainMeasure Ω) := by
      rw [← hsum_fn]
      exact eLpNorm_sum_le le_rfl
    have hfin :
        ∑ j : Fin n, eLpNorm (fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) 1 (domainMeasure Ω) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ (hsq_mem j).eLpNorm_ne_top
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      (ENNReal.toReal_sum fun j _ ↦ (hsq_mem j).eLpNorm_ne_top)
  have hcomp1 (j : Fin n) :
      (eLpNorm (fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) 1 (domainMeasure Ω)).toReal =
        ‖TauCeti.W1p.value (v j)‖ ^ 2 := by
    have hrpow := eLpNorm_norm_rpow (p := 1) (q := 2)
      (TauCeti.W1p.value (v j) : EuclideanSpace ℝ (Fin n) → ℝ)
      ((Lp.memLp (TauCeti.W1p.value (v j))).aestronglyMeasurable) (by norm_num)
    have hp : (1 : ℝ≥0∞) * ENNReal.ofReal 2 = 2 := by norm_num
    rw [hp] at hrpow
    have hreal := congrArg ENNReal.toReal hrpow
    rw [← ENNReal.toReal_rpow, ← Lp.norm_def] at hreal
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hreal
  rw [← h1_sq, hsq_eq]
  calc (eLpNorm (fun x ↦ ∑ j : Fin n, (TauCeti.W1p.value (v j) x) ^ 2) 1
          (domainMeasure Ω)).toReal
      ≤ ∑ j : Fin n,
          (eLpNorm (fun x ↦ (TauCeti.W1p.value (v j) x) ^ 2) 1 (domainMeasure Ω)).toReal := hsum1
    _ = ∑ j : Fin n, ‖TauCeti.W1p.value (v j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hcomp1 j
    _ ≤ ∑ j : Fin n, ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (TauCeti.W1p.norm_value_le _) 2
    _ = ‖v‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]

private lemma abs_integral_l2_dot_electric_le {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (h : SobolevL2 Ω)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)| ≤
      E_bar * ‖h‖ * ‖v‖ := by
  have := holderTriple_two_two
  have hdot : ∀ᵐ x ∂domainMeasure Ω,
      |∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x| ≤ E_bar * ‖vecEuclidVal_cf v x‖ := by
    filter_upwards [hE.2.2] with x hxE
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j : Fin n ↦ |E x j|) (fun j : Fin n ↦ |TauCeti.W1p.value (v j) x|)
    have habs_sum : |∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x| ≤
        ∑ j : Fin n, |E x j| * |TauCeti.W1p.value (v j) x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
    have hE_norm : Real.sqrt (∑ j : Fin n, |E x j| ^ 2) = ‖E x‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp)
    have hv_norm : Real.sqrt (∑ j : Fin n, |TauCeti.W1p.value (v j) x| ^ 2) =
        ‖vecEuclidVal_cf v x‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp [vecEuclidVal_cf])
    rw [hE_norm, hv_norm] at hcs
    exact habs_sum.trans (hcs.trans (mul_le_mul_of_nonneg_right hxE (norm_nonneg _)))
  have hv_mem : MemLp (fun x ↦ E_bar * ‖vecEuclidVal_cf v x‖) 2 (domainMeasure Ω) := by
    simpa using (memLp_two_vecEuclidVal v).norm.const_mul E_bar
  have hstep1 :
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)| ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ * (E_bar * ‖vecEuclidVal_cf v x‖) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (integrable_l2_dot_electric hE h v).norm ((Lp.memLp h).norm.integrable_mul hv_mem) ?_)
    filter_upwards [hdot] with x hx
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hmul : MemLp (fun x ↦ ‖h x‖ * (E_bar * ‖vecEuclidVal_cf v x‖)) 1 (domainMeasure Ω) :=
    (Lp.memLp h).norm.mul hv_mem
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1) (· * ·) 1 continuous_mul
    (Lp.memLp h).norm.aestronglyMeasurable hv_mem.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)
  simp only [ENNReal.coe_one, one_mul] at hle
  have hfin : eLpNorm (fun x ↦ ‖h x‖) 2 (domainMeasure Ω) *
      eLpNorm (fun x ↦ E_bar * ‖vecEuclidVal_cf v x‖) 2 (domainMeasure Ω) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.memLp h).norm.eLpNorm_ne_top hv_mem.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hmul.aestronglyMeasurable,
    eLpNorm_norm (h : EuclideanSpace ℝ (Fin n) → ℝ) (Lp.memLp h).aestronglyMeasurable,
    ← Lp.norm_def] at hreal
  have hint :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ * (E_bar * ‖vecEuclidVal_cf v x‖) =
      (∫⁻ x, ‖‖h x‖ * (E_bar * ‖vecEuclidVal_cf v x‖)‖ₑ ∂(domainMeasure Ω)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (norm_nonneg _) (mul_nonneg hE.1.le (norm_nonneg _)))
      hmul.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have hnn : 0 ≤ ‖h x‖ * (E_bar * ‖vecEuclidVal_cf v x‖) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg hE.1.le (norm_nonneg _))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  have hv_norm :
      (eLpNorm (fun x ↦ E_bar * ‖vecEuclidVal_cf v x‖) 2 (domainMeasure Ω)).toReal ≤
        E_bar * ‖v‖ := by
    have hsmul : (fun x ↦ E_bar * ‖vecEuclidVal_cf v x‖) =
        E_bar • fun x ↦ ‖vecEuclidVal_cf v x‖ :=
      funext fun _ ↦ smul_eq_mul _ _
    rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hE.1.le, ENNReal.toReal_ofReal hE.1.le,
      eLpNorm_norm (vecEuclidVal_cf v) (aestronglyMeasurable_vecEuclidVal_cf v)]
    exact mul_le_mul_of_nonneg_left (eLpNorm_two_vecEuclidVal_le v) hE.1.le
  calc |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)|
      ≤ ‖h‖ * (eLpNorm (fun x ↦ E_bar * ‖vecEuclidVal_cf v x‖) 2 (domainMeasure Ω)).toReal := by
        rw [hint] at hstep1
        exact hstep1.trans hreal
    _ ≤ ‖h‖ * (E_bar * ‖v‖) := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg h)
    _ = E_bar * ‖h‖ * ‖v‖ := by ring

private def electricWeightFunctional {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (h : SobolevL2 Ω) :
    StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun x ↦ h x * (∑ j : Fin n, E x j * TauCeti.W1p.value ((v₁ + v₂) j) x)) =ᵐ[
            domainMeasure Ω]
            (fun x ↦ h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v₁ j) x) +
              h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v₂ j) x)) := by
          filter_upwards [ae_all_iff.2 fun j : Fin n ↦
            TauCeti.W1p.value_add_ae (v₁ j) (v₂ j)] with x hx
          have hsum : ∑ j : Fin n, E x j * TauCeti.W1p.value ((v₁ + v₂) j) x =
              ∑ j : Fin n, (E x j * TauCeti.W1p.value (v₁ j) x +
                E x j * TauCeti.W1p.value (v₂ j) x) :=
            Finset.sum_congr rfl fun j _ ↦ by
              change _ * TauCeti.W1p.value (v₁ j + v₂ j) x = _
              rw [hx j, Pi.add_apply, mul_add]
          rw [hsum, Finset.sum_add_distrib, mul_add]
        exact (integral_congr_ae hae).trans
          (integral_add (integrable_l2_dot_electric hE h v₁) (integrable_l2_dot_electric hE h v₂))
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hae : (fun x ↦ h x * (∑ j : Fin n, E x j * TauCeti.W1p.value ((r • v) j) x)) =ᵐ[
            domainMeasure Ω]
            (fun x ↦ r * (h x * (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x))) := by
          filter_upwards [ae_all_iff.2 fun j : Fin n ↦
            TauCeti.W1p.value_smul_ae r (v j)] with x hx
          have hsum : ∑ j : Fin n, E x j * TauCeti.W1p.value ((r • v) j) x =
              r * ∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              change _ * TauCeti.W1p.value (r • v j) x = _
              rw [hx j, Pi.smul_apply, smul_eq_mul]; ring
          rw [hsum]; ring
        exact (integral_congr_ae hae).trans (integral_const_mul r _) }
    (E_bar * ‖h‖) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs]
      exact abs_integral_l2_dot_electric_le hE h v

/-- The momentum right-hand side functional
`F^{ψ̂}(v) = ∫_Ω {f + [g - κ(ψ̂)] E} · v` on `H¹(Ω; ℝ^n)`. -/
def flowRhsFunctional {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (κ : ElectrolyteChargeLaw)
    (f : SobolevL2Vec Ω) (g : SobolevL2 Ω) (ψ_hat : SobolevH1 Ω) :
    StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω) :=
  (innerSL ℝ f).comp TauCeti.PDE.sobolevH1VecValueL +
    electricWeightFunctional hE (g - chargePotentialL2 κ ψ_hat)

/-- Continuity bound `|F^{ψ̂}(v)| ≤ (‖f‖_{0,Ω} + Ē ‖g‖_{0,Ω} + K̄ Ē ‖ψ̂‖_{1,Ω}) ‖v‖_{1,Ω}`. -/
theorem abs_flowRhsFunctional_le {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (κ : ElectrolyteChargeLaw)
    (f : SobolevL2Vec Ω) (g : SobolevL2 Ω) (ψ_hat : SobolevH1 Ω)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    |flowRhsFunctional hE κ f g ψ_hat v| ≤
      (‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) * ‖v‖ := by
  have hE0 := hE.1.le
  have h1 : |⟪f, TauCeti.PDE.sobolevH1VecValueL v⟫_ℝ| ≤ ‖f‖ * ‖v‖ := by
    calc |⟪f, TauCeti.PDE.sobolevH1VecValueL v⟫_ℝ|
        ≤ ‖f‖ * ‖TauCeti.PDE.sobolevH1VecValueL v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f‖ * ‖v‖ := by
          gcongr
          refine le_of_sq_le_sq ?_ (norm_nonneg v)
          rw [TauCeti.PDE.norm_sobolevH1Vec_sq_eq v]
          linarith [sq_nonneg ‖TauCeti.PDE.sobolevGradL v‖]
  have h2 : |electricWeightFunctional hE (g - chargePotentialL2 κ ψ_hat) v| ≤
      (E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) * ‖v‖ := by
    have hop := abs_integral_l2_dot_electric_le hE (g - chargePotentialL2 κ ψ_hat) v
    have hnorm : ‖g - chargePotentialL2 κ ψ_hat‖ ≤ ‖g‖ + κ.upperConst * ‖ψ_hat‖ := by
      linarith [norm_sub_le g (chargePotentialL2 κ ψ_hat), norm_chargePotentialL2_le κ ψ_hat]
    calc |electricWeightFunctional hE (g - chargePotentialL2 κ ψ_hat) v|
        ≤ E_bar * ‖g - chargePotentialL2 κ ψ_hat‖ * ‖v‖ := hop
      _ ≤ E_bar * (‖g‖ + κ.upperConst * ‖ψ_hat‖) * ‖v‖ := by gcongr
      _ = (E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) * ‖v‖ := by ring
  have hsum : flowRhsFunctional hE κ f g ψ_hat v =
      ⟪f, TauCeti.PDE.sobolevH1VecValueL v⟫_ℝ +
        electricWeightFunctional hE (g - chargePotentialL2 κ ψ_hat) v := by
    simp [flowRhsFunctional]
  rw [hsum]
  calc |⟪f, TauCeti.PDE.sobolevH1VecValueL v⟫_ℝ +
          electricWeightFunctional hE (g - chargePotentialL2 κ ψ_hat) v|
      ≤ |⟪f, TauCeti.PDE.sobolevH1VecValueL v⟫_ℝ| +
          |electricWeightFunctional hE (g - chargePotentialL2 κ ψ_hat) v| := abs_add_le _ _
    _ ≤ ‖f‖ * ‖v‖ + (E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) * ‖v‖ := add_le_add h1 h2
    _ = (‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) * ‖v‖ := by ring

/-- Difference bound `|F^{ψ₁}(v) - F^{ψ₂}(v)| ≤ K̄ Ē ‖ψ₁ - ψ₂‖_{1,Ω} ‖v‖_{1,Ω}`. -/
theorem abs_flowRhsFunctional_sub_le {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (κ : ElectrolyteChargeLaw)
    (f : SobolevL2Vec Ω) (g : SobolevL2 Ω) (ψ₁ ψ₂ : SobolevH1 Ω)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    |flowRhsFunctional hE κ f g ψ₁ v - flowRhsFunctional hE κ f g ψ₂ v| ≤
      κ.upperConst * E_bar * ‖ψ₁ - ψ₂‖ * ‖v‖ := by
  have hdiff : flowRhsFunctional hE κ f g ψ₁ v - flowRhsFunctional hE κ f g ψ₂ v =
      electricWeightFunctional hE (chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁) v := by
    have hae : (fun x ↦
        (g - chargePotentialL2 κ ψ₁) x *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x) -
        (g - chargePotentialL2 κ ψ₂) x *
          (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) =ᵐ[domainMeasure Ω]
        (fun x ↦
          (chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁) x *
            (∑ j : Fin n, E x j * TauCeti.W1p.value (v j) x)) := by
      filter_upwards [Lp.coeFn_sub g (chargePotentialL2 κ ψ₁),
        Lp.coeFn_sub g (chargePotentialL2 κ ψ₂),
        Lp.coeFn_sub (chargePotentialL2 κ ψ₂) (chargePotentialL2 κ ψ₁)] with x hg1 hg2 h21
      rw [hg1, hg2, h21, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
      ring
    simp only [flowRhsFunctional, add_apply, ContinuousLinearMap.comp_apply,
      electricWeightFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_sub_add_left_eq_sub,
      ← integral_sub (integrable_l2_dot_electric hE _ v) (integrable_l2_dot_electric hE _ v)]
    exact integral_congr_ae hae
  rw [hdiff]
  have h1 := abs_integral_l2_dot_electric_le hE
    (chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁) v
  have h2 : ‖chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁‖ ≤ κ.upperConst * ‖ψ₁ - ψ₂‖ := by
    rw [norm_sub_rev]
    exact norm_chargePotentialL2_sub_le κ ψ₁ ψ₂
  have h3 : E_bar * ‖chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁‖ * ‖v‖ ≤
      E_bar * (κ.upperConst * ‖ψ₁ - ψ₂‖) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hE.1.le) (norm_nonneg v)
  have h1' : |electricWeightFunctional hE (chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁) v| ≤
      E_bar * ‖chargePotentialL2 κ ψ₂ - chargePotentialL2 κ ψ₁‖ * ‖v‖ := h1
  exact ((h1'.trans h3).trans_eq (by ring))

/-- The electrostatic potential right-hand side functional `G(φ) = ∫_Ω g φ` on `H¹(Ω)`. -/
def potentialRhsFunctional (g : SobolevL2 Ω) : StrongDual ℝ (SobolevH1 Ω) :=
  (innerSL ℝ g).comp TauCeti.W1p.valueL

@[simp]
lemma potentialRhsFunctional_apply (g : SobolevL2 Ω) (φ : SobolevH1 Ω) :
    potentialRhsFunctional g φ = ⟪g, TauCeti.W1p.value φ⟫_ℝ := by
  simp [potentialRhsFunctional]

/-- Continuity bound `|G(φ)| ≤ ‖g‖_{0,Ω} ‖φ‖_{1,Ω}`. -/
theorem abs_potentialRhsFunctional_le (g : SobolevL2 Ω) (φ : SobolevH1 Ω) :
    |potentialRhsFunctional g φ| ≤ ‖g‖ * ‖φ‖ := by
  rw [potentialRhsFunctional_apply]
  calc |⟪g, TauCeti.W1p.value φ⟫_ℝ| ≤ ‖g‖ * ‖TauCeti.W1p.value φ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖g‖ * ‖φ‖ := by gcongr; exact TauCeti.W1p.norm_value_le φ

end ChargeFunctionals

end Papers.arxiv_2502_06455
