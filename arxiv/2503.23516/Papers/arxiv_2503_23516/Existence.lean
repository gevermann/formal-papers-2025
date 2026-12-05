module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PoincareQuotient.Hilbert
public import Papers.arxiv_2503_23516.FullyDiscreteScheme
import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.Homogeneous

/-!
# Existence of Solutions for the Fully Discrete Scheme

Formalizes repaired Lemma 3.5 (`\label{eq:eq-scheme}`, via Lemma 3.4 `\label{Lem_tem}`) for the
Crank--Nicolson / secant fully discrete scheme, with an active witness on `unitBox1D` (`g₀ < 0`,
arbitrary `σ_n`).

## Main declarations

In `namespace Papers.«arxiv-2503.23516»`: `exists_fullyDiscrete_step`,
`exists_fullyDiscrete_step_convex`, and `exists_fullyDiscrete_step_unitBox1D_neg_g0_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`), Section 3.2 (Lemma 3.4
`\label{Lem_tem}` and Lemma 3.5 `\label{eq:eq-scheme}`, lines 595--880).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace
namespace Papers.arxiv_2503_23516

private lemma continuous_clm_app₂ {X E₁ E₂ G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E₁ →L[ℝ] E₂ →L[ℝ] G)
    {f : X → E₁} {g : X → E₂} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ B (f x) (g x)) := B.isBoundedBilinearMap.continuous.comp (hf.prodMk hg)
private lemma exists_pos_mul_norm_le_of_injective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT : Function.Injective T) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ≤ ‖T v‖ :=
  T.continuous.exists_pos_mul_norm_le
    (fun _ hv h0 ↦ hv (hT (h0.trans (map_zero T).symm))) (fun c _ v ↦ map_smul T c v)
private lemma inner_sum_stdOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℝ) (y : E) :
    ⟪∑ i, L (stdOrthonormalBasis ℝ E i) • stdOrthonormalBasis ℝ E i, y⟫_ℝ = L y := by
  let b := stdOrthonormalBasis ℝ E
  rw [sum_inner, show (∑ i, ⟪L (b i) • b i, y⟫_ℝ) = ∑ i, L (⟪b i, y⟫_ℝ • b i) from
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm],
    ← map_sum L, b.sum_repr']
private lemma poly_six_sub_bound {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    3 * c ^ 2 * u ^ 2 - 2 * c ^ 3 ≤ u ^ 6 := by
  have h : u ^ 6 - (3 * c ^ 2 * u ^ 2 - 2 * c ^ 3) = (u ^ 2 - c) ^ 2 * (u ^ 2 + 2 * c) := by ring
  linarith [mul_nonneg (sq_nonneg (u ^ 2 - c)) (by nlinarith [sq_nonneg u] : 0 ≤ u ^ 2 + 2 * c)]
private lemma mul_inv_add_eq_zero {dt M a b : ℝ} (hdt : dt ≠ 0) (h : a + dt * M * b = 0) :
    (1 / dt) * a + M * b = 0 := by
  have h1 : (1 / dt) * (a + dt * M * b) = (1 / dt) * a + M * b := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hdt, one_mul]
  rw [← h1, h, mul_zero]

section InfSecantLp
variable {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
  (mu : Measure F) (Omega : Opens F) [IsFiniteMeasure (mu.restrict (Omega : Set F))]
private abbrev InfLp := Lp ℝ ∞ (mu.restrict (Omega : Set F))
private def infPow : ℕ → InfLp mu Omega → InfLp mu Omega
  | 0, _ => Lp.const ∞ (mu.restrict (Omega : Set F)) 1
  | k + 1, v => mulInfL mu Omega v (infPow k v)
private lemma coeFn_infPow_ae (k : ℕ) (v : InfLp mu Omega) :
    (infPow mu Omega k v : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] fun x ↦ v x ^ k := by
  induction k with
  | zero => filter_upwards [Lp.coeFn_const ∞ (mu.restrict (Omega : Set F)) (1 : ℝ)] with x hx
            rw [infPow, hx, Function.const_apply, pow_zero]
  | succ k ih => filter_upwards [coeFn_mulInfL_ae mu Omega v (infPow mu Omega k v), ih]
                   with x hm hk; rw [infPow, hm, hk, pow_succ']
private lemma continuous_infPow (k : ℕ) : Continuous (infPow mu Omega k) := by
  induction k with
  | zero => exact continuous_const
  | succ _ ih => exact continuous_clm_app₂ (mulInfL mu Omega) continuous_id ih
private def secantSumLp (n : ℕ) (v v0 : InfLp mu Omega) : InfLp mu Omega :=
  ∑ i ∈ Finset.range n, mulInfL mu Omega (infPow mu Omega i v) (infPow mu Omega (n - 1 - i) v0)
private def secantInfLp (h0 : ℝ) (v v0 : InfLp mu Omega) : InfLp mu Omega :=
  secantSumLp mu Omega 6 v v0 + (h0 - 2) • secantSumLp mu Omega 4 v v0 + (1 - 2 * h0) • (v + v0)
private lemma continuous_secantInfLp (h0 : ℝ) (v0 : InfLp mu Omega) :
    Continuous (fun v ↦ secantInfLp mu Omega h0 v v0) := by
  have hc (n : ℕ) : Continuous (fun v ↦ secantSumLp mu Omega n v v0) := continuous_finsetSum _
    fun i _ ↦ continuous_clm_app₂ (mulInfL _ _) (continuous_infPow mu Omega i) continuous_const
  exact ((hc 6).add ((hc 4).const_smul (h0 - 2))).add
    ((continuous_id.add continuous_const).const_smul (1 - 2 * h0))
private lemma coeFn_secantInfLp_ae (h0 : ℝ) (v v0 : InfLp mu Omega) :
    (secantInfLp mu Omega h0 v v0 : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ f0Secant h0 (v x) (v0 x) := by
  have hsum (n : ℕ) : (secantSumLp mu Omega n v v0 : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ ∑ i ∈ Finset.range n, v x ^ i * v0 x ^ (n - 1 - i) := by
    have hp (i : ℕ) : (mulInfL mu Omega (infPow mu Omega i v)
        (infPow mu Omega (n - 1 - i) v0) : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)]
        fun x ↦ v x ^ i * v0 x ^ (n - 1 - i) := by
      filter_upwards [coeFn_mulInfL_ae mu Omega _ _, coeFn_infPow_ae mu Omega i v,
        coeFn_infPow_ae mu Omega (n - 1 - i) v0] with x hm h1 h2; rw [hm, h1, h2]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) fun i ↦
        mulInfL mu Omega (infPow mu Omega i v) (infPow mu Omega (n - 1 - i) v0),
      ae_all_iff.mpr hp] with x hs hpi
    rw [secantSumLp, hs]; exact Finset.sum_congr rfl fun i _ ↦ hpi i
  let s5 := secantSumLp mu Omega 6 v v0; let s3 := secantSumLp mu Omega 4 v v0
  filter_upwards [Lp.coeFn_add (s5 + (h0 - 2) • s3) ((1 - 2 * h0) • (v + v0)),
    Lp.coeFn_add s5 ((h0 - 2) • s3), Lp.coeFn_smul (h0 - 2) s3,
    Lp.coeFn_smul (1 - 2 * h0) (v + v0), Lp.coeFn_add v v0, hsum 6, hsum 4]
    with x ha1 ha2 hs3 hs1 ha3 h5 h3
  change (s5 + (h0 - 2) • s3 + (1 - 2 * h0) • (v + v0)) x = _
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs3, hs1, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ha3, Pi.add_apply, h5, h3, f0Secant_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
end InfSecantLp

section SobolevIncrementsAndResidual
variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
private def phiNext {Phi_h Phi0 : Submodule ℝ (W1p mu Omega 2)}
    (hPhi0 : Phi0 ≤ Phi_h) (φ_n : Phi_h) (ψ : Phi0) : Phi_h :=
  ⟨(ψ : W1p mu Omega 2) + φ_n, Phi_h.add_mem (hPhi0 ψ.2) φ_n.2⟩
private lemma continuous_coe_gradient {Phi_h : Submodule ℝ (W1p mu Omega 2)} :
    Continuous fun w : Phi_h ↦ W1p.gradient (w : W1p mu Omega 2) := by
  simp_rw [← W1p.gradientL_apply]; exact W1p.gradientL.continuous.comp Phi_h.subtypeL.continuous
variable [IsFiniteMeasure (mu.restrict (Omega : Set F))]
private def stepResNl (h0 β g2 g0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ1 u : Phi_h) : ℝ :=
  let v1 := valInfL hPhi φ1; let v0 := valInfL hPhi φ_n; let vu := valInfL hPhi u
  let g1 := W1p.gradient (φ1 : W1p mu Omega 2); let g0' := W1p.gradient (φ_n : W1p mu Omega 2)
  β * l1IntegralL mu Omega
      (mulInfOneL mu Omega (secantInfLp mu Omega h0 v1 v0) (valToL1L mu Omega vu)) +
    (1 / 2 : ℝ) * l1IntegralL mu Omega (mulInfOneL mu Omega (mulInfL mu Omega (g2 • (v1 + v0)) vu)
      ((1 / 2 : ℝ) • (innerTwoOneL mu Omega g1 g1 + innerTwoOneL mu Omega g0' g0'))) +
    l1IntegralL mu Omega (mulInfOneL mu Omega
      ((g2 / 2) • (infPow mu Omega 2 v1 + infPow mu Omega 2 v0) +
        Lp.const ∞ (mu.restrict (Omega : Set F)) g0)
      (innerTwoOneL mu Omega ((1 / 2 : ℝ) • (g1 + g0')) (W1p.gradientL (u : W1p mu Omega 2))))
private def stepRes (h0 β g2 g0 lam : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ1 : Phi_h) (w z : W1p mu Omega 2) (u : Phi_h) : ℝ :=
  stepResNl h0 β g2 g0 hPhi φ_n φ1 u +
    (lam / 2) * l2GradInner z (u : W1p mu Omega 2) - l2Inner w (u : W1p mu Omega 2)
private def stepG0 (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h Sigma_h Phi0 M0 : Submodule ℝ (W1p mu Omega 2)} [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hPhi0 : Phi0 ≤ Phi_h) (φ_n : Phi_h) (σ_n : Sigma_h) (ψ : Phi0) (w : M0) (z : Sigma_h)
    (ψbar : Phi0) (wbar : M0) (zbar : Sigma_h) : ℝ :=
  let φ1 := phiNext hPhi0 φ_n ψ
  (l2Inner (ψ : W1p mu Omega 2) (wbar : W1p mu Omega 2) +
    dt * M * l2GradInner (w : W1p mu Omega 2) (wbar : W1p mu Omega 2)) +
  stepRes h0 β g2 g0 lam hPhi φ_n φ1 (w : W1p mu Omega 2) (z : W1p mu Omega 2)
    (Submodule.inclusion hPhi0 ψbar) +
  (lam / 2) * (l2Inner ((z : W1p mu Omega 2) - (σ_n : W1p mu Omega 2)) (zbar : W1p mu Omega 2) -
    l2GradInner (φ1 : W1p mu Omega 2) (zbar : W1p mu Omega 2))

section StepProps
variable {h0 β g2 g0 lam M dt : ℝ} {Phi_h Sigma_h Phi0 M0 : Submodule ℝ (W1p mu Omega 2)}
  [FiniteDimensional ℝ Phi_h]
  {hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))}
private lemma stepRes_add (φ_n φ1 : Phi_h) (w z : W1p mu Omega 2) (u v : Phi_h) :
    stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z (u + v) =
      stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z u +
        stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z v := by
  simp only [stepRes, stepResNl, Submodule.coe_add, map_add, add_apply,
    l2GradInner_add_right, l2Inner_add_right]; ring
private lemma stepRes_smul (φ_n φ1 : Phi_h) (w z : W1p mu Omega 2) (c : ℝ) (u : Phi_h) :
    stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z (c • u) =
      c * stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z u := by
  simp only [stepRes, stepResNl, Submodule.coe_smul, map_smul, smul_apply,
    smul_eq_mul, l2GradInner_smul_right, l2Inner_smul_right]; ring
private lemma stepResNl_eq (φ_n φ1 u : Phi_h) :
    stepResNl h0 β g2 g0 hPhi φ_n φ1 u =
      β * ∫ x in (Omega : Set F), f0Secant h0 (W1p.value (φ1 : W1p mu Omega 2) x)
          (W1p.value (φ_n : W1p mu Omega 2) x) * W1p.value (u : W1p mu Omega 2) x ∂mu +
        (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
          gCoeffDeriv g2 (W1p.value (halfAvg (φ1 : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x) *
            ((‖W1p.gradient (φ1 : W1p mu Omega 2) x‖ ^ 2 +
              ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
            W1p.value (u : W1p mu Omega 2) x ∂mu +
        ∫ x in (Omega : Set F),
          ((gCoeff g2 g0 (W1p.value (φ1 : W1p mu Omega 2) x) +
            gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
            ⟪W1p.gradient (halfAvg (φ1 : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x,
              W1p.gradient (u : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  let u₁ := (φ1 : W1p mu Omega 2); let u₀ := (φ_n : W1p mu Omega 2)
  let v1 := valInfL hPhi φ1; let v0 := valInfL hPhi φ_n; let vu := valInfL hPhi u
  let g1 := W1p.gradient u₁; let g0' := W1p.gradient u₀
  let gu := W1p.gradient (u : W1p mu Omega 2)
  let cG : InfLp mu Omega := (g2 / 2) • (infPow mu Omega 2 v1 + infPow mu Omega 2 v0) +
    Lp.const ∞ (mu.restrict (Omega : Set F)) g0
  dsimp only [stepResNl]; rw [l1IntegralL_apply, l1IntegralL_apply, l1IntegralL_apply,
    W1p.gradientL_apply]
  have h1 : ∫ x in (Omega : Set F), (mulInfOneL mu Omega (secantInfLp mu Omega h0 v1 v0)
      (valToL1L mu Omega vu)) x ∂mu = ∫ x in (Omega : Set F),
        f0Secant h0 (W1p.value u₁ x) (W1p.value u₀ x) * W1p.value (u : W1p mu Omega 2) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulInfOneL_ae mu Omega _ _, coeFn_secantInfLp_ae mu Omega h0 v1 v0,
      coeFn_valToL1L_ae mu Omega vu, coeFn_valInfL_ae hPhi φ1, coeFn_valInfL_ae hPhi φ_n,
      coeFn_valInfL_ae hPhi u] with x hm hsec hto hv1 hv0 hvu; rw [hm, hsec, hto, hv1, hv0, hvu]
  have h2 : ∫ x in (Omega : Set F), (mulInfOneL mu Omega (mulInfL mu Omega (g2 • (v1 + v0)) vu)
      ((1 / 2 : ℝ) • (innerTwoOneL mu Omega g1 g1 + innerTwoOneL mu Omega g0' g0'))) x ∂mu =
      ∫ x in (Omega : Set F), gCoeffDeriv g2 (W1p.value (halfAvg u₁ u₀) x) *
        ((‖g1 x‖ ^ 2 + ‖g0' x‖ ^ 2) / 2) * W1p.value (u : W1p mu Omega 2) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulInfOneL_ae mu Omega _ _, coeFn_mulInfL_ae mu Omega _ _,
      Lp.coeFn_smul g2 (v1 + v0), Lp.coeFn_add v1 v0,
      Lp.coeFn_smul (1 / 2 : ℝ) (innerTwoOneL mu Omega g1 g1 + innerTwoOneL mu Omega g0' g0'),
      Lp.coeFn_add (innerTwoOneL mu Omega g1 g1) (innerTwoOneL mu Omega g0' g0'),
      coeFn_innerTwoOneL_ae mu Omega g1 g1, coeFn_innerTwoOneL_ae mu Omega g0' g0',
      value_halfAvg_ae u₁ u₀, coeFn_valInfL_ae hPhi φ1, coeFn_valInfL_ae hPhi φ_n,
      coeFn_valInfL_ae hPhi u] with x hm1 hm0 hs1 ha1 hs2 ha2 hip1 hip0 hhalf hv1 hv0 hvu
    rw [hm1, hm0, hs1, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply, hv1, hv0, hvu, hs2,
      Pi.smul_apply, smul_eq_mul, ha2, Pi.add_apply, hip1, hip0, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hhalf, gCoeffDeriv_def]; ring
  have h3 : ∫ x in (Omega : Set F),
      (mulInfOneL mu Omega cG (innerTwoOneL mu Omega ((1 / 2 : ℝ) • (g1 + g0')) gu)) x ∂mu =
      ∫ x in (Omega : Set F),
        ((gCoeff g2 g0 (W1p.value u₁ x) + gCoeff g2 g0 (W1p.value u₀ x)) / 2) *
          ⟪W1p.gradient (halfAvg u₁ u₀) x, gu x⟫_ℝ ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulInfOneL_ae mu Omega cG _,
      Lp.coeFn_add ((g2 / 2) • (infPow mu Omega 2 v1 + infPow mu Omega 2 v0))
        (Lp.const ∞ (mu.restrict (Omega : Set F)) g0),
      Lp.coeFn_smul (g2 / 2) (infPow mu Omega 2 v1 + infPow mu Omega 2 v0),
      Lp.coeFn_add (infPow mu Omega 2 v1) (infPow mu Omega 2 v0),
      coeFn_infPow_ae mu Omega 2 v1, coeFn_infPow_ae mu Omega 2 v0,
      coeFn_innerTwoOneL_ae mu Omega ((1 / 2 : ℝ) • (g1 + g0')) gu,
      Lp.coeFn_smul (1 / 2 : ℝ) (g1 + g0'), Lp.coeFn_add g1 g0', gradient_halfAvg_ae u₁ u₀,
      coeFn_valInfL_ae hPhi φ1, coeFn_valInfL_ae hPhi φ_n,
      Lp.coeFn_const ∞ (mu.restrict (Omega : Set F)) g0]
      with x hm ha1 hs1 ha2 hp1 hp0 hip hs2 ha3 hghalf hv1 hv0 hcg0
    have hA : (cG : F → ℝ) x =
        (gCoeff g2 g0 (W1p.value u₁ x) + gCoeff g2 g0 (W1p.value u₀ x)) / 2 := by
      rw [show (cG : F → ℝ) x = _ from ha1, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, ha2,
        Pi.add_apply, hp1, hp0, hv1, hv0,
        show (Lp.const ∞ (mu.restrict (Omega : Set F)) g0 : F → ℝ) x = g0 from hcg0,
        gCoeff_def, gCoeff_def]; ring
    have hB : (innerTwoOneL mu Omega ((1 / 2 : ℝ) • (g1 + g0')) gu : F → ℝ) x =
        ⟪W1p.gradient (halfAvg u₁ u₀) x, gu x⟫_ℝ := by
      rw [hip, hs2, Pi.smul_apply, ha3, Pi.add_apply, hghalf]
    rw [hm, hA, hB]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg (β * ·) h1) (congrArg ((1 / 2 : ℝ) * ·) h2)) h3
private lemma continuous_stepResNl (φ_n u : Phi_h) :
    Continuous fun φ1 : Phi_h ↦ stepResNl h0 β g2 g0 hPhi φ_n φ1 u :=
  ((((l1IntegralL mu Omega).continuous.comp (continuous_clm_app₂ (mulInfOneL mu Omega)
      ((continuous_secantInfLp mu Omega h0 _).comp (valInfL hPhi).continuous)
      continuous_const)).const_mul β).add
    (((l1IntegralL mu Omega).continuous.comp (continuous_clm_app₂ (mulInfOneL mu Omega)
      (continuous_clm_app₂ (mulInfL mu Omega)
        (((valInfL hPhi).continuous.add continuous_const).const_smul g2) continuous_const)
      (((continuous_clm_app₂ (innerTwoOneL mu Omega) continuous_coe_gradient
        continuous_coe_gradient).add continuous_const).const_smul (1 / 2 : ℝ)))).const_mul _)).add
    ((l1IntegralL mu Omega).continuous.comp (continuous_clm_app₂ (mulInfOneL mu Omega)
      (((((continuous_infPow mu Omega 2).comp (valInfL hPhi).continuous).add
        continuous_const).const_smul (g2 / 2)).add continuous_const)
      (continuous_clm_app₂ (innerTwoOneL mu Omega) ((continuous_coe_gradient.add
        continuous_const).const_smul (1 / 2 : ℝ)) continuous_const)))
private lemma stepRes_self_increment (φ_n φ1 : Phi_h) (w z : W1p mu Omega 2) :
    stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z (φ1 - φ_n) =
      (freeEnergyW1p h0 β g2 g0 0 mu Omega (φ1 : W1p mu Omega 2) 0 -
        freeEnergyW1p h0 β g2 g0 0 mu Omega (φ_n : W1p mu Omega 2) 0) +
        (lam / 2) * l2GradInner z ((φ1 : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) -
        l2Inner w ((φ1 : W1p mu Omega 2) - (φ_n : W1p mu Omega 2)) := by
  let u₁ := (φ1 : W1p mu Omega 2); let u₀ := (φ_n : W1p mu Omega 2)
  have h1 := hPhi _ φ1.2; have h0m := hPhi _ φ_n.2
  have hHalf : MemLp (W1p.value (halfAvg u₁ u₀)) ∞ (mu.restrict (Omega : Set F)) :=
    ((h1.add h0m).const_mul (1 / 2 : ℝ)).ae_eq (by
      filter_upwards [value_halfAvg_ae u₁ u₀] with x hx; dsimp only [Pi.add_apply]; rw [hx]; ring)
  have hI1 := (integrable_f0Secant_value_mul h0 h1 h0m (u₁ - u₀)).const_mul β
  have hI2 := (integrable_gCoeffDeriv_mul_avg_norm_gradient_sq_mul g2 hHalf u₁ u₀
    ((h1.sub h0m).ae_eq (W1p.value_sub_ae u₁ u₀).symm)).const_mul (1 / 2 : ℝ)
  have hI3 := integrable_avg_gCoeff_mul_inner_gradient g2 g0 h1 h0m (halfAvg u₁ u₀) (u₁ - u₀)
  have hgd : (W1p.gradient (u₁ - u₀) : F → F) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ W1p.gradient u₁ x - W1p.gradient u₀ x := by
    rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
  rw [stepRes, stepResNl_eq, Submodule.coe_sub]; congr 2; symm
  rw [freeEnergyW1p_def, freeEnergyW1p_def, ← integral_sub
    (integrable_energyDensity_w1p h0 β g2 g0 0 h1 0)
    (integrable_energyDensity_w1p h0 β g2 g0 0 h0m 0),
    ← integral_const_mul, ← integral_const_mul, ← integral_add hI1 hI2,
    ← integral_add (hI1.fun_add hI2) hI3]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_sub_ae u₁ u₀, value_halfAvg_ae u₁ u₀, gradient_halfAvg_ae u₁ u₀, hgd]
    with x hφd hφh hgφh hgφd
  have hφd' : W1p.value u₁ x - W1p.value u₀ x = W1p.value (u₁ - u₀) x := hφd.symm
  rw [energyDensity_sub_energyDensity_eq, hφd', ← hφh, ← hgφh, ← hgφd, real_inner_smul_left]; ring
private def stepG0Lin (hPhi0 : Phi0 ≤ Phi_h) (φ_n : Phi_h) (σ_n : Sigma_h)
    (χ : WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h))) :
    WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h)) →ₗ[ℝ] ℝ where
  toFun y := stepG0 h0 β g2 g0 lam M dt hPhi hPhi0 φ_n σ_n
    χ.fst χ.snd.fst χ.snd.snd y.fst y.snd.fst y.snd.snd
  map_add' y₁ y₂ := by
    dsimp only [stepG0]; simp only [WithLp.add_fst, WithLp.add_snd, map_add, Submodule.coe_add,
      l2Inner_add_right, l2GradInner_add_right, stepRes_add]; ring
  map_smul' r y := by
    dsimp only [stepG0, RingHom.id_apply]; simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul,
      Submodule.coe_smul, smul_eq_mul, l2Inner_smul_right, l2GradInner_smul_right, stepRes_smul]
    ring
private lemma continuous_stepG0 [FiniteDimensional ℝ Phi0] (hPhi0 : Phi0 ≤ Phi_h) (φ_n : Phi_h)
    (σ_n : Sigma_h) (y : WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h))) :
    Continuous fun χ : WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h)) ↦ stepG0 h0 β g2 g0 lam M dt
      hPhi hPhi0 φ_n σ_n χ.fst χ.snd.fst χ.snd.snd y.fst y.snd.fst y.snd.snd := by
  let X := WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h))
  let pPhi := WithLp.fstL 2 ℝ Phi0 (WithLp 2 (M0 × Sigma_h))
  let p2 := WithLp.sndL 2 ℝ Phi0 (WithLp 2 (M0 × Sigma_h))
  have hψ : Continuous fun χ : X ↦ (χ.fst : W1p mu Omega 2) :=
    Phi0.subtypeL.continuous.comp pPhi.continuous
  have hw : Continuous fun χ : X ↦ (χ.snd.fst : W1p mu Omega 2) :=
    M0.subtypeL.continuous.comp ((WithLp.fstL 2 ℝ M0 Sigma_h).comp p2).continuous
  have hz : Continuous fun χ : X ↦ (χ.snd.snd : W1p mu Omega 2) :=
    Sigma_h.subtypeL.continuous.comp ((WithLp.sndL 2 ℝ M0 Sigma_h).comp p2).continuous
  have hL2 (a : W1p mu Omega 2) {f : X → W1p mu Omega 2} (hf : Continuous f) :
      Continuous fun χ : X ↦ l2Inner (f χ) a := by
    simp_rw [l2Inner_eq_inner, ← W1p.valueL_apply]
    exact (W1p.valueL.continuous.comp hf).inner continuous_const
  have hG2 (a : W1p mu Omega 2) {f : X → W1p mu Omega 2} (hf : Continuous f) :
      Continuous fun χ : X ↦ l2GradInner (f χ) a := by
    simp_rw [l2GradInner_eq_inner, ← W1p.gradientL_apply]
    exact (W1p.gradientL.continuous.comp hf).inner continuous_const
  have hφ1 : Continuous fun χ : X ↦ phiNext hPhi0 φ_n χ.fst :=
    ((Submodule.inclusion hPhi0).toContinuousLinearMap.continuous.comp pPhi.continuous).add
      continuous_const
  have hnl := (continuous_stepResNl (h0 := h0) (β := β) (g2 := g2) (g0 := g0) (hPhi := hPhi)
    φ_n (Submodule.inclusion hPhi0 y.fst)).comp hφ1
  exact (((hL2 _ hψ).add ((hG2 _ hw).const_mul (dt * M))).add
    ((hnl.add ((hG2 _ hz).const_mul (lam / 2))).sub (hL2 _ hw))).add
    (((hL2 _ (hz.sub continuous_const)).sub (hG2 _ (hψ.add continuous_const))).const_mul
      (lam / 2))
private lemma stepG0_diag (hPhi0 : Phi0 ≤ Phi_h) (φ_n : Phi_h) (σ_n : Sigma_h)
    (ψ : Phi0) (w : M0) (z : Sigma_h) :
    stepG0 h0 β g2 g0 lam M dt hPhi hPhi0 φ_n σ_n ψ w z ψ w z =
      dt * M * ‖W1p.gradient (w : W1p mu Omega 2)‖ ^ 2 +
        (freeEnergyW1p h0 β g2 g0 0 mu Omega ((ψ : W1p mu Omega 2) + φ_n) 0 -
          freeEnergyW1p h0 β g2 g0 0 mu Omega (φ_n : W1p mu Omega 2) 0) +
        (lam / 2) * (‖W1p.value (z : W1p mu Omega 2)‖ ^ 2 -
          l2Inner (σ_n : W1p mu Omega 2) (z : W1p mu Omega 2) -
          l2GradInner (φ_n : W1p mu Omega 2) (z : W1p mu Omega 2)) := by
  dsimp only [stepG0]
  have hsub : Submodule.inclusion hPhi0 ψ = phiNext hPhi0 φ_n ψ - φ_n :=
    Subtype.ext (by change (ψ : W1p mu Omega 2) = ((ψ : W1p mu Omega 2) + φ_n) - φ_n; abel)
  have hres := stepRes_self_increment (h0 := h0) (β := β) (g2 := g2) (g0 := g0) (lam := lam)
    (hPhi := hPhi) φ_n (phiNext hPhi0 φ_n ψ) (w : W1p mu Omega 2) (z : W1p mu Omega 2)
  rw [← hsub] at hres
  rw [hres, show (phiNext hPhi0 φ_n ψ : W1p mu Omega 2) = (ψ : W1p mu Omega 2) + φ_n from rfl,
    add_sub_cancel_right, l2GradInner_self_eq_norm_sq, l2Inner_comm (ψ : W1p mu Omega 2),
    l2Inner_sub_left, l2Inner_self_eq_norm_sq, l2GradInner_add_left,
    l2GradInner_comm (z : W1p mu Omega 2) (ψ : W1p mu Omega 2)]
  generalize freeEnergyW1p h0 β g2 g0 0 mu Omega ((ψ : W1p mu Omega 2) + φ_n) 0 = E1
  generalize freeEnergyW1p h0 β g2 g0 0 mu Omega (φ_n : W1p mu Omega 2) 0 = E0
  generalize l2Inner (w : W1p mu Omega 2) (ψ : W1p mu Omega 2) = I1
  generalize l2GradInner (ψ : W1p mu Omega 2) (z : W1p mu Omega 2) = G1
  generalize l2GradInner (φ_n : W1p mu Omega 2) (z : W1p mu Omega 2) = G0
  generalize l2Inner (σ_n : W1p mu Omega 2) (z : W1p mu Omega 2) = I0; ring
end StepProps
private lemma freeEnergyW1p_zero_lam_lower_bound (h0 : ℝ) {β g2 : ℝ} (g0 cPhi : ℝ) (hβ : 0 < β)
    (hg2 : 0 ≤ g2) (hcPhi : 0 < cPhi) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hcPhi_bd : ∀ u : Phi_h, cPhi * ‖u‖ ≤ ‖W1p.value (u : W1p mu Omega 2)‖)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (u : Phi_h) :
    let c : ℝ := max 1 (2 * ((1 + |g0| / 2) / cPhi ^ 2) / (3 * β))
    ‖(u : W1p mu Omega 2)‖ ^ 2 - β * (f0CoerciveShift h0 + c ^ 3) * mu.real (Omega : Set F) ≤
      freeEnergyW1p h0 β g2 g0 0 mu Omega (u : W1p mu Omega 2) 0 := by
  dsimp only; let A : ℝ := (1 + |g0| / 2) / cPhi ^ 2; let c : ℝ := max 1 (2 * A / (3 * β))
  have hc1 : 1 ≤ c := le_max_left _ _; have hc0 : 0 ≤ c := by linarith
  have hc_sq : c ≤ c ^ 2 := by nlinarith
  have h2A : 2 * A ≤ c * (3 * β) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hA_le : A ≤ (3 / 2 : ℝ) * β * c ^ 2 := by nlinarith
  let v := W1p.value (u : W1p mu Omega 2); let dv := W1p.gradient (u : W1p mu Omega 2)
  have hv2 : Integrable (fun x ↦ v x ^ 2) (mu.restrict (Omega : Set F)) :=
    ((Lp.memLp v).integrable_mul (Lp.memLp v)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hK := integrable_const (μ := mu.restrict ↑Omega) (β * (f0CoerciveShift h0 + c ^ 3))
  have hdv2 := (integrable_norm_gradient_sq (u : W1p mu Omega 2)).const_mul (|g0| / 2)
  have hmono := integral_mono (((hv2.const_mul A).sub' hK).sub' hdv2)
    (integrable_energyDensity_w1p h0 β g2 g0 0 (hPhi _ u.2) 0) fun x ↦ by
      rw [energyDensity_def]
      linarith [mul_le_mul_of_nonneg_left (half_pow_six_sub_le_f0 h0 (v x)) hβ.le,
        mul_le_mul_of_nonneg_left (poly_six_sub_bound hc0 (v x)) (half_pos hβ).le,
        mul_le_mul_of_nonneg_right hA_le (sq_nonneg (v x)),
        mul_le_mul_of_nonneg_right ((neg_abs_le g0).trans (gCoeff_ge hg2 g0 (v x)))
          (sq_nonneg ‖dv x‖)]
  rw [integral_sub ((hv2.const_mul A).sub' hK) hdv2, integral_sub (hv2.const_mul A) hK,
    integral_const_mul A, integral_const_mul (|g0| / 2), setIntegral_const, smul_eq_mul,
    integral_value_sq_eq_norm_value_sq, integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← freeEnergyW1p_def] at hmono
  have hv_sq : cPhi ^ 2 * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hcPhi_bd u) 2
  have hEq : A * (cPhi ^ 2 * ‖u‖ ^ 2) = (1 + |g0| / 2) * ‖(u : W1p mu Omega 2)‖ ^ 2 := by
    dsimp only [A]; rw [Submodule.norm_coe]; field_simp [hcPhi.ne']
  have hgrad_bd : (|g0| / 2) * ‖dv‖ ^ 2 ≤ (|g0| / 2) * ‖(u : W1p mu Omega 2)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (W1p.norm_gradient_le (u : W1p mu Omega 2)) 2) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ A)]
end SobolevIncrementsAndResidual

section ExistenceMain
variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]
omit [IsFiniteMeasure (mu.restrict (Omega : Set F))] in
private lemma exists_pos_mul_norm_value_le {S : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ S] :
    ∃ c : ℝ, 0 < c ∧ ∀ u : S, c * ‖u‖ ≤ ‖W1p.value (u : W1p mu Omega 2)‖ := by
  obtain ⟨c, hc, hbd⟩ := exists_pos_mul_norm_le_of_injective (W1p.valueL.comp S.subtypeL)
    fun _ _ h ↦ Subtype.ext (W1p.ext_value (by simpa only [ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, W1p.valueL_apply] using h))
  exact ⟨c, hc, fun u ↦ by simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, W1p.valueL_apply] using hbd u⟩
private lemma exists_pos_mul_norm_gradient_le (hOmega : mu (Omega : Set F) ≠ 0)
    (hconn : IsPreconnected (Omega : Set F)) {M0 : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ M0] (hM0 : M0 ≤ zeroMeanSubmodule mu Omega 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : M0, c * ‖w‖ ≤ ‖W1p.gradient (w : W1p mu Omega 2)‖ := by
  have hinj : Function.Injective (W1p.gradientL.comp M0.subtypeL) := fun w₁ w₂ hw ↦ by
    have hker : ((w₁ - w₂ : M0) : W1p mu Omega 2) ∈
        LinearMap.ker (W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.coe_sub, map_sub]
      exact sub_eq_zero.mpr hw
    exact sub_eq_zero.mp (Subtype.ext <|
      (disjoint_ker_gradientL_zeroMeanSubmodule hconn hOmega).le_bot ⟨hker, hM0 (w₁ - w₂).2⟩)
  obtain ⟨c, hc, hbd⟩ := exists_pos_mul_norm_le_of_injective _ hinj
  exact ⟨c, hc, fun w ↦ by simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, W1p.gradientL_apply] using hbd w⟩
private lemma real_coercive_combine
    {c_min x x1 x2 x3 a1 a2 b_S C_0 u2 K E1 E0 nf dtM nw lam2 nz I1 I2 : ℝ}
    (hC0 : C_0 = nf + K + E0) (hE : u2 - K ≤ E1) (hψ : (1 / 2 : ℝ) * x1 - nf ≤ u2)
    (hw : a1 * x2 ≤ dtM * nw) (hz : a2 * x3 ≤ lam2 * nz)
    (hquad : c_min * x ^ 2 ≤ (1 / 2 : ℝ) * x1 + a1 * x2 + a2 * x3)
    (hcross : lam2 * (I1 + I2) ≤ b_S * x) :
    c_min * x ^ 2 - b_S * x - C_0 ≤ dtM * nw + (E1 - E0) + lam2 * (nz - I1 - I2) := by
  subst hC0; linarith
private lemma stepG0_coercive {h0 β g2 g0 lam M dt : ℝ} (hβ : 0 < β) (hg2 : 0 ≤ g2)
    (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) (hOmega : mu (Omega : Set F) ≠ 0)
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h Sigma_h Phi0 M0 : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ Sigma_h] [FiniteDimensional ℝ M0]
    (hPhi0 : Phi0 ≤ Phi_h) (hM0 : M0 ≤ zeroMeanSubmodule mu Omega 2)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (σ_n : Sigma_h) :
    ∃ c_min b_S C_0 : ℝ, 0 < c_min ∧ ∀ χ : WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h)),
      c_min * ‖χ‖ ^ 2 - b_S * ‖χ‖ - C_0 ≤ stepG0 h0 β g2 g0 lam M dt hPhi hPhi0 φ_n σ_n
        χ.fst χ.snd.fst χ.snd.snd χ.fst χ.snd.fst χ.snd.snd := by
  obtain ⟨c_M, hc_M, hM_bd⟩ := exists_pos_mul_norm_gradient_le hOmega hconn hM0
  obtain ⟨c_S, hc_S, hS_bd⟩ := exists_pos_mul_norm_value_le (S := Sigma_h)
  obtain ⟨c_Phi, hc_Phi, hPhi_bd⟩ := exists_pos_mul_norm_value_le (S := Phi_h)
  let φW := (φ_n : W1p mu Omega 2); let σW := (σ_n : W1p mu Omega 2)
  let c := max 1 (2 * ((1 + |g0| / 2) / c_Phi ^ 2) / (3 * β))
  let c_min := min (1 / 2 : ℝ) (min (dt * M * c_M ^ 2) ((lam / 2) * c_S ^ 2))
  let b_S := (lam / 2) * (‖σW‖ + ‖φW‖)
  let C_0 := ‖φW‖ ^ 2 + β * (f0CoerciveShift h0 + c ^ 3) * mu.real (Omega : Set F) +
    freeEnergyW1p h0 β g2 g0 0 mu Omega φW 0
  have sq_scale {a r u v : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : 0 ≤ u) (h : r * u ≤ v) :
      a * r ^ 2 * u ^ 2 ≤ a * v ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hr hu) h 2; rw [mul_pow] at hsq
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq ha
  refine ⟨c_min, b_S, C_0, by positivity, fun χ ↦ ?_⟩; rw [stepG0_diag hPhi0]
  have hE_bd := freeEnergyW1p_zero_lam_lower_bound h0 g0 c_Phi hβ hg2 hc_Phi hPhi_bd hPhi
    (phiNext hPhi0 φ_n χ.fst)
  have hψ_bd : (1 / 2 : ℝ) * ‖χ.fst‖ ^ 2 - ‖φW‖ ^ 2 ≤ ‖(χ.fst : W1p mu Omega 2) + φW‖ ^ 2 := by
    have htri : ‖χ.fst‖ ≤ ‖(χ.fst : W1p mu Omega 2) + φW‖ + ‖φW‖ := by
      rw [← Submodule.norm_coe χ.fst]
      simpa only [add_sub_cancel_right] using norm_sub_le ((χ.fst : W1p mu Omega 2) + φW) φW
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖(χ.fst : W1p mu Omega 2) + φW‖ - ‖φW‖)]
  have hnorm_sq : ‖χ‖ ^ 2 = ‖χ.fst‖ ^ 2 + ‖χ.snd.fst‖ ^ 2 + ‖χ.snd.snd‖ ^ 2 := by
    have h1 : ‖χ‖ ^ 2 = ‖χ.fst‖ ^ 2 + ‖χ.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 χ
    have h2 : ‖χ.snd‖ ^ 2 = ‖χ.snd.fst‖ ^ 2 + ‖χ.snd.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 χ.snd
    rw [h1, h2]; ring
  have hz_le_χ : ‖χ.snd.snd‖ ≤ ‖χ‖ := le_of_sq_le_sq
    (by rw [hnorm_sq]; linarith [sq_nonneg ‖χ.fst‖, sq_nonneg ‖χ.snd.fst‖]) (norm_nonneg _)
  have hcs1 : l2Inner σW (χ.snd.snd : W1p mu Omega 2) ≤ ‖σW‖ * ‖χ‖ :=
    (le_abs_self _).trans ((abs_l2Inner_le _ _).trans (mul_le_mul (W1p.norm_value_le _)
      ((W1p.norm_value_le _).trans (by rw [Submodule.norm_coe]; exact hz_le_χ))
      (norm_nonneg _) (norm_nonneg _)))
  have hcs2 : l2GradInner φW (χ.snd.snd : W1p mu Omega 2) ≤ ‖φW‖ * ‖χ‖ :=
    (le_abs_self _).trans ((abs_l2GradInner_le _ _).trans (mul_le_mul (W1p.norm_gradient_le _)
      ((W1p.norm_gradient_le _).trans (by rw [Submodule.norm_coe]; exact hz_le_χ))
      (norm_nonneg _) (norm_nonneg _)))
  have hquad_sum : c_min * ‖χ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖χ.fst‖ ^ 2 +
      dt * M * c_M ^ 2 * ‖χ.snd.fst‖ ^ 2 + (lam / 2) * c_S ^ 2 * ‖χ.snd.snd‖ ^ 2 := by
    rw [hnorm_sq, mul_add, mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _))
  have hcross : (lam / 2) * (l2Inner σW (χ.snd.snd : W1p mu Omega 2) +
      l2GradInner φW (χ.snd.snd : W1p mu Omega 2)) ≤ b_S * ‖χ‖ := by
    dsimp only [b_S]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hcs1, hcs2]) (half_pos hlam).le
  exact real_coercive_combine rfl hE_bd hψ_bd
    (sq_scale (mul_nonneg hdt.le hM.le) hc_M.le (norm_nonneg _) (hM_bd χ.snd.fst))
    (sq_scale (half_pos hlam).le hc_S.le (norm_nonneg _) (hS_bd χ.snd.snd)) hquad_sum hcross
private lemma stepRes_const_shift_of_zeroMean {h0 β g2 g0 lam : ℝ}
    (hOmega : mu (Omega : Set F) ≠ 0) {Phi_h Phi0 : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h]
    (hPhi0_eq : Phi0 = Phi_h ⊓ zeroMeanSubmodule mu Omega 2) (hPhi0 : Phi0 ≤ Phi_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_next : Phi_h) (w z : W1p mu Omega 2)
    (hR0 : ∀ ψbar : Phi0,
      stepRes h0 β g2 g0 lam hPhi φ_n φ_next w z (Submodule.inclusion hPhi0 ψbar) = 0) :
    ∃ c : ℝ, ∀ φbar : Phi_h, stepRes h0 β g2 g0 lam hPhi φ_n φ_next w z φbar =
      l2Inner (W1p.const c : W1p mu Omega 2) (φbar : W1p mu Omega 2) := by
  have hlt := measure_lt_top (mu.restrict (Omega : Set F)) Set.univ
  rw [Measure.restrict_apply_univ] at hlt
  have hvol_pos : 0 < mu.real (Omega : Set F) := ENNReal.toReal_pos hOmega hlt.ne
  by_cases hmean : ∀ u : Phi_h, meanL (u : W1p mu Omega 2) = 0
  · refine ⟨0, fun φbar ↦ ?_⟩; rw [const_zero, l2Inner_zero_left]
    exact hR0 ⟨(φbar : W1p mu Omega 2), by rw [hPhi0_eq]; exact ⟨φbar.2,
      (mem_zeroMeanSubmodule_iff _).mpr (by rw [← meanL_apply]; exact hmean φbar)⟩⟩
  · push Not at hmean; rcases hmean with ⟨u₀, hu₀⟩
    let φ1 : Phi_h := (meanL (u₀ : W1p mu Omega 2))⁻¹ • u₀
    have hmean1 : meanL (φ1 : W1p mu Omega 2) = 1 := by
      change meanL ((meanL (u₀ : W1p mu Omega 2))⁻¹ • (u₀ : W1p mu Omega 2)) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
    have hint1 : ∫ x in (Omega : Set F), W1p.value (φ1 : W1p mu Omega 2) x ∂mu =
        mu.real (Omega : Set F) := by
      have hm := hmean1; rwa [meanL_apply, setAverage_eq, smul_eq_mul,
        inv_mul_eq_iff_eq_mul₀ hvol_pos.ne', mul_one] at hm
    let c0 := stepRes h0 β g2 g0 lam hPhi φ_n φ_next w z φ1 / mu.real (Omega : Set F)
    refine ⟨c0, fun φbar ↦ ?_⟩
    let α : ℝ := meanL (φbar : W1p mu Omega 2); let r0 : Phi_h := φbar - α • φ1
    have hr0_z : (r0 : W1p mu Omega 2) ∈ zeroMeanSubmodule mu Omega 2 := by
      refine (mem_zeroMeanSubmodule_iff _).mpr ?_; rw [← meanL_apply]
      change meanL ((φbar : W1p mu Omega 2) - α • (φ1 : W1p mu Omega 2)) = 0
      rw [map_sub, map_smul, smul_eq_mul, hmean1, mul_one, sub_self]
    have hr0_mem : (r0 : W1p mu Omega 2) ∈ Phi0 := by rw [hPhi0_eq]; exact ⟨r0.2, hr0_z⟩
    have hsplit : φbar = r0 + α • φ1 := by dsimp only [r0]; abel
    rw [show stepRes h0 β g2 g0 lam hPhi φ_n φ_next w z φbar =
        α * stepRes h0 β g2 g0 lam hPhi φ_n φ_next w z φ1 by
        conv_lhs => rw [hsplit]
        rw [stepRes_add, stepRes_smul,
          show r0 = Submodule.inclusion hPhi0 ⟨(r0 : W1p mu Omega 2), hr0_mem⟩ from rfl,
          hR0, zero_add],
      show (φbar : W1p mu Omega 2) = (r0 : W1p mu Omega 2) + α • (φ1 : W1p mu Omega 2)
        from by rw [hsplit, Submodule.coe_add, Submodule.coe_smul],
      l2Inner_add_right, l2Inner_const_left,
      (mem_zeroMeanSubmodule_iff_setIntegral_eq_zero hOmega _).mp hr0_z, mul_zero, zero_add,
      l2Inner_smul_right, l2Inner_const_left, hint1]
    dsimp only [c0]; rw [div_mul_cancel₀ _ hvol_pos.ne']
private lemma solves_eq2_of_stepRes {h0 β g2 g0 lam : ℝ} {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ1 φbar : Phi_h) (μHalf σHalf w z : W1p mu Omega 2) {c : ℝ}
    (hμ : μHalf = w + W1p.const c) (hσ : σHalf = (1 / 2 : ℝ) • z)
    (hR : stepRes h0 β g2 g0 lam hPhi φ_n φ1 w z φbar =
      l2Inner (W1p.const c) (φbar : W1p mu Omega 2)) :
    let φHalf : W1p mu Omega 2 := halfAvg (φ1 : W1p mu Omega 2) (φ_n : W1p mu Omega 2)
    β * ∫ x in (Omega : Set F), f0Secant h0 (W1p.value (φ1 : W1p mu Omega 2) x)
        (W1p.value (φ_n : W1p mu Omega 2) x) * W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      (1 / 2 : ℝ) * ∫ x in (Omega : Set F), gCoeffDeriv g2 (W1p.value φHalf x) *
        ((‖W1p.gradient (φ1 : W1p mu Omega 2) x‖ ^ 2 +
          ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
        W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      ∫ x in (Omega : Set F),
        ((gCoeff g2 g0 (W1p.value (φ1 : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
          ⟪W1p.gradient φHalf x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
      lam * l2GradInner σHalf (φbar : W1p mu Omega 2) =
      l2Inner μHalf (φbar : W1p mu Omega 2) := by
  dsimp only
  refine (congrArg (· + lam * l2GradInner σHalf (φbar : W1p mu Omega 2))
    (stepResNl_eq (h0 := h0) (β := β) (g2 := g2) (g0 := g0) (hPhi := hPhi)
      φ_n φ1 φbar).symm).trans ?_
  dsimp only [stepRes] at hR; rw [hμ, hσ, l2GradInner_smul_left, l2Inner_add_left]
  generalize stepResNl h0 β g2 g0 hPhi φ_n φ1 φbar = N at hR ⊢
  generalize l2GradInner z (φbar : W1p mu Omega 2) = Gz at hR ⊢
  generalize l2Inner w (φbar : W1p mu Omega 2) = Iw at hR ⊢
  generalize l2Inner (W1p.const c : W1p mu Omega 2) (φbar : W1p mu Omega 2) = Ic at hR ⊢
  linarith only [hR]
private lemma solvesFullyDiscreteStep_of_stepG0_zero
    {h0 β g2 g0 lam M dt : ℝ} (hlam : 0 < lam) (hdt : 0 < dt) (hOmega : mu (Omega : Set F) ≠ 0)
    {Phi_h M_h Sigma_h Phi0 M0 : Submodule ℝ (W1p mu Omega 2)} [FiniteDimensional ℝ Phi_h]
    (hPhi0_eq : Phi0 = Phi_h ⊓ zeroMeanSubmodule mu Omega 2)
    (hM0_eq : M0 = M_h ⊓ zeroMeanSubmodule mu Omega 2)
    (hPhi0 : Phi0 ≤ Phi_h) (hPhi0_z : Phi0 ≤ zeroMeanSubmodule mu Omega 2) (hM0 : M0 ≤ M_h)
    (hconstM : (W1p.const 1 : W1p mu Omega 2) ∈ M_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (ψ : Phi0) (w : M0) (z : Sigma_h)
    (hG : ∀ (ψbar : Phi0) (wbar : M0) (zbar : Sigma_h),
      stepG0 h0 β g2 g0 lam M dt hPhi hPhi0 φ_n σ_n ψ w z ψbar wbar zbar = 0) :
    ∃ (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h),
      SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_next μ_next σ_next := by
  let φ_next : Phi_h := phiNext hPhi0 φ_n ψ; let σ_next : Sigma_h := z - σ_n
  have hres0 : stepRes h0 β g2 g0 lam hPhi φ_n φ_next (w : W1p mu Omega 2) (z : W1p mu Omega 2)
      0 = 0 := by
    simpa only [zero_smul, zero_mul] using stepRes_smul (h0 := h0) (β := β) (g2 := g2) (g0 := g0)
      (lam := lam) (hPhi := hPhi) φ_n φ_next (w : W1p mu Omega 2) (z : W1p mu Omega 2) 0 0
  obtain ⟨c_shift, hc_shift⟩ := stepRes_const_shift_of_zeroMean hOmega hPhi0_eq hPhi0 hPhi
    φ_n φ_next (w : W1p mu Omega 2) (z : W1p mu Omega 2) fun ψbar ↦ by
      have h := hG ψbar 0 0; dsimp only [stepG0] at h
      rw [Submodule.coe_zero, Submodule.coe_zero, l2Inner_zero_right, l2GradInner_zero_right,
        l2Inner_zero_right, l2GradInner_zero_right] at h; linarith only [h]
  let μ_next : M_h := (2 : ℝ) • (⟨w.1, hM0 w.2⟩ + c_shift • ⟨W1p.const 1, hconstM⟩) - μ_n
  have hμHalf : halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2) =
      (w : W1p mu Omega 2) + W1p.const c_shift := by
    rw [halfAvg_def, Submodule.coe_sub, Submodule.coe_smul, sub_add_cancel, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, Submodule.coe_add]
    change (w : W1p mu Omega 2) + c_shift • (W1p.const 1 : W1p mu Omega 2) = _
    rw [← const_smul c_shift 1, mul_one]
  have hσHalf : halfAvg (σ_next : W1p mu Omega 2) (σ_n : W1p mu Omega 2) =
      (1 / 2 : ℝ) • (z : W1p mu Omega 2) := by rw [halfAvg_def, Submodule.coe_sub, sub_add_cancel]
  refine ⟨φ_next, μ_next, σ_next, fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
  · have hmbar_mem : (μbar : W1p mu Omega 2) -
        meanL (μbar : W1p mu Omega 2) • W1p.const 1 ∈ M0 := by
      rw [hM0_eq]; refine ⟨M_h.sub_mem μbar.2 (M_h.smul_mem _ hconstM), ?_⟩
      rw [← const_smul _ 1, mul_one]; exact sub_const_mean_mem_zeroMeanSubmodule hOmega _
    let wbar : M0 := ⟨_, hmbar_mem⟩
    have hsplit : (μbar : W1p mu Omega 2) =
        (wbar : W1p mu Omega 2) + meanL (μbar : W1p mu Omega 2) • W1p.const 1 := by
      dsimp only [wbar]; abel
    have hw0 := hG 0 wbar 0; dsimp only [stepG0] at hw0
    rw [map_zero, hres0, Submodule.coe_zero, l2Inner_zero_right, l2GradInner_zero_right] at hw0
    rw [show (φ_next : W1p mu Omega 2) - φ_n = (ψ : W1p mu Omega 2) from add_sub_cancel_right _ _,
      show l2Inner (ψ : W1p mu Omega 2) (μbar : W1p mu Omega 2) =
        l2Inner (ψ : W1p mu Omega 2) (wbar : W1p mu Omega 2) by
        rw [hsplit, l2Inner_add_right, l2Inner_smul_right, l2Inner_const_right,
          (mem_zeroMeanSubmodule_iff_setIntegral_eq_zero hOmega _).mp (hPhi0_z ψ.2),
          mul_zero, mul_zero, add_zero],
      show l2GradInner (halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2))
          (μbar : W1p mu Omega 2) = l2GradInner (w : W1p mu Omega 2) (wbar : W1p mu Omega 2) by
        rw [hμHalf, l2GradInner_add_left, l2GradInner_const_left, add_zero, hsplit,
          l2GradInner_add_right, l2GradInner_smul_right, l2GradInner_const_right, mul_zero,
          add_zero]]
    exact mul_inv_add_eq_zero hdt.ne' (by linarith only [hw0])
  · exact solves_eq2_of_stepRes hPhi φ_n φ_next φbar _ _ (w : W1p mu Omega 2) (z : W1p mu Omega 2)
      hμHalf hσHalf (hc_shift φbar)
  · have hz0 := hG 0 0 σbar; dsimp only [stepG0] at hz0
    rw [map_zero, hres0, Submodule.coe_zero, l2Inner_zero_right, l2GradInner_zero_right] at hz0
    have hsub := (mul_eq_zero.mp (by linarith only [hz0] : (lam / 2) *
      (l2Inner ((z : W1p mu Omega 2) - (σ_n : W1p mu Omega 2)) (σbar : W1p mu Omega 2) -
        l2GradInner (φ_next : W1p mu Omega 2) (σbar : W1p mu Omega 2)) = 0)).resolve_left
      (half_pos hlam).ne'
    change l2Inner (↑(z - σ_n)) (σbar : W1p mu Omega 2) =
      l2GradInner (φ_next : W1p mu Omega 2) (σbar : W1p mu Omega 2)
    rw [Submodule.coe_sub]; exact eq_of_sub_eq_zero hsub
omit [IsFiniteMeasure (mu.restrict (Omega : Set F))] in
private lemma solvesFullyDiscreteStep_of_measure_zero
    {h0 β g2 g0 lam M dt : ℝ} (hOmega : mu (Omega : Set F) = 0)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)} (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) :
    SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ_n μ_n σ_n 0 0 0 := by
  have hres : mu.restrict (Omega : Set F) = 0 := Measure.restrict_eq_zero.mpr hOmega
  have : Subsingleton (Lp ℝ 2 (mu.restrict (Omega : Set F))) :=
    ⟨fun _ _ ↦ Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
  have : Subsingleton (W1p mu Omega 2) := ⟨fun _ _ ↦ W1p.ext_value (Subsingleton.elim _ _)⟩
  have hEq0 (u : W1p mu Omega 2) : u = 0 := Subsingleton.elim _ _
  have hint0 (f : F → ℝ) : ∫ x in (Omega : Set F), f x ∂mu = 0 := by
    rw [hres, integral_zero_measure]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [hEq0 (0 : Phi_h), hEq0 φ_n, hEq0 (0 : M_h), hEq0 μ_n, sub_self, l2Inner_zero_left,
      halfAvg_self, l2GradInner_zero_left]; ring
  · rw [hint0, hint0, hint0, hEq0 (0 : Sigma_h), hEq0 σ_n, hEq0 (0 : M_h), hEq0 μ_n, halfAvg_self,
      l2GradInner_zero_left, l2Inner_zero_left]; ring
  · rw [hEq0 (0 : Sigma_h), hEq0 (0 : Phi_h), l2Inner_zero_left, l2GradInner_zero_left]

/-- **Existence of a solution for one step of the fully discrete scheme**: for any `(φ_n, μ_n)`
and `σ_n` (without step-`n` compatibility), whenever `0 < β`, `0 ≤ g2`, `0 < lam`, `0 < M`,
`0 < dt`, `Ω` is preconnected, and `Phi_h, M_h, Sigma_h` are finite-dimensional with
`W1p.const 1 ∈ M_h` and `Phi_h ⊆ L^∞(Ω)`, there exists `(φ_next, μ_next, σ_next)` solving
`SolvesFullyDiscreteStep`. -/
theorem exists_fullyDiscrete_step {h0 β g2 g0 lam M dt : ℝ}
    (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hconn : IsPreconnected (Omega : Set F)) {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ M_h] [FiniteDimensional ℝ Sigma_h]
    (hconstM : (W1p.const 1 : W1p mu Omega 2) ∈ M_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) :
    ∃ (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h),
      SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_next μ_next σ_next := by
  by_cases hOmega : mu (Omega : Set F) = 0
  · exact ⟨0, 0, 0, solvesFullyDiscreteStep_of_measure_zero hOmega φ_n μ_n σ_n⟩
  · let Phi0 := Phi_h ⊓ zeroMeanSubmodule mu Omega 2
    let M0 := M_h ⊓ zeroMeanSubmodule mu Omega 2
    have hPhi0_le : Phi0 ≤ Phi_h := inf_le_left; have hM0_le : M0 ≤ M_h := inf_le_left
    have : FiniteDimensional ℝ Phi0 := FiniteDimensional.of_injective
      (Submodule.inclusion hPhi0_le) (Submodule.inclusion_injective _)
    have : FiniteDimensional ℝ M0 := FiniteDimensional.of_injective
      (Submodule.inclusion hM0_le) (Submodule.inclusion_injective _)
    let X := WithLp 2 (Phi0 × WithLp 2 (M0 × Sigma_h))
    have : FiniteDimensional ℝ (WithLp 2 (M0 × Sigma_h)) := FiniteDimensional.of_injective
      (WithLp.linearEquiv 2 ℝ _).toLinearMap (WithLp.linearEquiv 2 ℝ _).injective
    have : FiniteDimensional ℝ X := FiniteDimensional.of_injective
      (WithLp.linearEquiv 2 ℝ _).toLinearMap (WithLp.linearEquiv 2 ℝ _).injective
    let G : X → X →ₗ[ℝ] ℝ := stepG0Lin (h0 := h0) (β := β) (g2 := g2) (g0 := g0) (lam := lam)
      (M := M) (dt := dt) (hPhi := hPhi) hPhi0_le φ_n σ_n
    let P : X → X := fun χ ↦ ∑ i, G χ (stdOrthonormalBasis ℝ X i) • stdOrthonormalBasis ℝ X i
    have hinner_P (χ y : X) : ⟪P χ, y⟫_ℝ = G χ y := inner_sum_stdOrthonormalBasis (G χ) y
    have hP_cont : Continuous P := continuous_finsetSum _ fun i _ ↦
      (continuous_stepG0 (h0 := h0) (β := β) (g2 := g2) (g0 := g0) (lam := lam)
        (M := M) (dt := dt) (hPhi := hPhi) hPhi0_le φ_n σ_n _).smul continuous_const
    obtain ⟨c_min, b_S, C_0, hc_min, hcoercive⟩ :=
      stepG0_coercive (h0 := h0) (g0 := g0) (Phi0 := Phi0) (M0 := M0)
        hβ hg2 hlam hM hdt hOmega hconn hPhi0_le inf_le_right hPhi φ_n σ_n
    let r : ℝ := max 1 ((b_S + |C_0| + 1) / c_min)
    have hr1 : 1 ≤ r := le_max_left _ _; have hr_pos : 0 < r := by linarith only [hr1]
    have hr_bd : b_S + |C_0| + 1 ≤ c_min * r := by
      linarith only [(div_le_iff₀ hc_min).mp (le_max_right (1 : ℝ) ((b_S + |C_0| + 1) / c_min))]
    obtain ⟨χ, -, hPχ⟩ := exists_zero_of_inner_pos_on_sphere hP_cont hr_pos fun χ hχ ↦ by
      have hlow := hcoercive χ; change _ ≤ G χ χ at hlow; rw [← hinner_P χ χ, hχ] at hlow
      have h1 : (b_S + |C_0| + 1) * r ≤ c_min * r ^ 2 := by nlinarith only [hr_bd, hr_pos]
      linarith only [hlow, h1, hr_pos,
        (le_abs_self C_0).trans (le_mul_of_one_le_right (abs_nonneg C_0) hr1)]
    exact solvesFullyDiscreteStep_of_stepG0_zero hlam hdt hOmega rfl rfl hPhi0_le inf_le_right
      hM0_le hconstM hPhi φ_n μ_n σ_n χ.fst χ.snd.fst χ.snd.snd fun ψbar wbar zbar ↦ by
        have h := hinner_P χ (WithLp.toLp 2 (ψbar, WithLp.toLp 2 (wbar, zbar)))
        rw [hPχ, inner_zero_left] at h; exact h.symm

/-- Convex-domain specialization of `exists_fullyDiscrete_step`. -/
theorem exists_fullyDiscrete_step_convex {h0 β g2 g0 lam M dt : ℝ}
    (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hconv : Convex ℝ (Omega : Set F)) {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ M_h] [FiniteDimensional ℝ Sigma_h]
    (hconstM : (W1p.const 1 : W1p mu Omega 2) ∈ M_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) :
    ∃ (φ_next : Phi_h) (μ_next : M_h) (σ_next : Sigma_h),
      SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_next μ_next σ_next :=
  exists_fullyDiscrete_step hβ hg2 hlam hM hdt hconv.isPreconnected hconstM hPhi φ_n μ_n σ_n
end ExistenceMain

/-- Active non-vacuity witness on `unitBox1D = (0, 1)` in the `g0 < 0`, nonzero-mean,
incompatible-`σ_n` regime (`g0 = -4`, `φ_n = const 1`, `μ_n = const 2`, `σ_n = const (-1)`). -/
theorem exists_fullyDiscrete_step_unitBox1D_neg_g0_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let φ_n : S := ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    let μ_n : S := ⟨W1p.const 2, const_mem_constSubmodule 2⟩
    let σ_n : S := ⟨W1p.const (-1), const_mem_constSubmodule (-1)⟩
    meanL (φ_n : W1p volume unitBox1D 2) = 1 ∧
      meanL (σ_n : W1p volume unitBox1D 2) = -1 ∧
      l2Inner (σ_n : W1p volume unitBox1D 2) (W1p.const 1) ≠
        l2GradInner (φ_n : W1p volume unitBox1D 2) (W1p.const 1) ∧
      ∃ (φ_next μ_next σ_next : S),
        SolvesFullyDiscreteStep 1 1 1 (-4) 1 1 1 S S S φ_n μ_n σ_n φ_next μ_next σ_next := by
  have : FiniteDimensional ℝ (constSubmodule volume unitBox1D 2) := by
    rw [constSubmodule_def]; infer_instance
  have hconv : Convex ℝ (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx y hy a b ha hb
      hab ↦ by
    rw [unitBox1D_def, SetLike.mem_coe, mem_polyhedronBox_iff] at hx hy ⊢
    intro m; have hxm := hx m; have hym := hy m
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hym
    · exact ⟨by nlinarith [hxm.1, hym.1], by nlinarith [hxm.2, hym.2]⟩
  have hne0 : volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) ≠ 0 :=
    (unitBox1D.isOpen.measure_pos volume (by
      rw [unitBox1D_def]; exact nonempty_polyhedronBox fun _ ↦ zero_lt_one)).ne'
  have hvol : 0 < volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) :=
    ENNReal.toReal_pos hne0 ((measure_mono subset_closure).trans_lt <| by
      rw [unitBox1D_def]
      exact (isBounded_polyhedronBox _ _).isCompact_closure.measure_lt_top).ne
  have hne_compat :
      l2Inner (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) (-1)) (W1p.const 1) ≠
        l2GradInner (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) (W1p.const 1) := by
    rw [l2GradInner_const_left, l2Inner_const_right, one_mul, W1p.value_const,
      (integral_congr_ae (Lp.coeFn_const 2 _ (-1 : ℝ))).trans (by
        change ∫ _ in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))), (-1 : ℝ) ∂volume = _
        rw [setIntegral_const, smul_eq_mul]; ring :
        ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))), (fun _ ↦ (-1 : ℝ)) x ∂volume =
          -volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))]; linarith
  exact ⟨meanL_const hne0 1, meanL_const hne0 (-1), hne_compat,
    exists_fullyDiscrete_step_convex (h0 := 1) (g0 := -4) one_pos zero_le_one one_pos one_pos
      one_pos hconv (const_mem_constSubmodule 1)
      (fun u hu ↦ by obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu; rw [W1p.value_const]
                     exact (memLp_top_const c).ae_eq (Lp.coeFn_const 2 _ c).symm)
      ⟨W1p.const 1, const_mem_constSubmodule 1⟩ ⟨W1p.const 2, const_mem_constSubmodule 2⟩
      ⟨W1p.const (-1), const_mem_constSubmodule (-1)⟩⟩
end Papers.arxiv_2503_23516
end
