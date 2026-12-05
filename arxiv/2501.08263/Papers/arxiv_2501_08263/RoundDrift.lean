module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.LocalBounds

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Round Drift and Cocoercive Cross-Term Bounds for PEARL-SGD

This module proves the conditional second-moment bound at `s = 0` (`roundStochGrad ... p 0`),
the conditional local-gradient perturbation norm bound, the conditional expectation drift bound
`‖𝔼[x_{τp} - x_{τp+t} | ℱ_{τp}]‖`, and the sharp aggregated cocoercive cross-term bound
matching `driftSum` (`SharpDrift.lean`).

## Main declarations

- `Papers.arxiv_2501_08263.roundStochGrad_zero_norm_sq_condExp_le`: one-step conditional second
  moment bound for `roundStochGrad ... p 0` (covering `τ = 1` without bounding `Lmax`).
- `Papers.arxiv_2501_08263.pearlStoch_round_delta_condExp_norm_le`: conditional expectation norm
  bound on `F(x_{τp}) - roundLocalGrad ... p t` for `t ≤ τ`.
- `Papers.arxiv_2501_08263.pearlStoch_round_condExp_sub_norm_le`: bound on
  `‖𝔼[x_{τp} - x_{τp+t} | ℱ_{τp}]‖` for `t ≤ τ`.
- `Papers.arxiv_2501_08263.pearlStoch_round_cocoercive_cross_le`: sharp aggregated cocoercive
  drift bound matching `driftSum`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section RoundDriftHelpers

private lemma piLp_inner_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (x y : PiLp 2 E) :
    ⟪x, y⟫_ℝ = ∑ i : ι, ⟪x.ofLp i, y.ofLp i⟫_ℝ := by
  simpa [RCLike.inner_apply, mul_comm] using PiLp.inner_apply (𝕜 := ℝ) x y

private lemma roundLocalGrad_sub_norm_le {ι Ω : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : MpFLGame ι E} {L : ι → ℝ} (hsm : HasSM G L)
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p s : ℕ) (ω : Ω) :
    ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p s ω‖ ≤
      Lmax L *
        ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ := by
  have hsq : ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
      roundLocalGrad G gStoch γ τ x₀ p s ω‖ ^ 2 ≤
      (Lmax L *
        ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 E, mul_pow, PiLp.norm_sq_eq_of_L2 E, Finset.mul_sum]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hl := hsm.lipschitz i (pearlStoch gStoch γ τ x₀ (τ * p) ω)
      ((pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i)
      ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)
    rw [updatePlayer_eq_self] at hl
    have hl' : ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        G.grad i (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
          ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i))‖ ≤
        Lmax L * ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
          (pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i‖ :=
      hl.trans (mul_le_mul_of_nonneg_right (le_lmax L i) (norm_nonneg _))
    have hsq_i := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (lmax_nonneg L) (norm_nonneg _))).mpr hl'
    exact hsq_i.trans_eq (by ring)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (lmax_nonneg L) (norm_nonneg _))).mp hsq

private lemma roundDelta_cocoercive {ι Ω : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} {L : ι → ℝ} (hcvx : HasCVX G) (hsm : HasSM G L)
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p s : ℕ) (ω : Ω) :
    ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p s ω‖ ^ 2 ≤
      Lmax L *
        ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
            roundLocalGrad G gStoch γ τ x₀ p s ω,
          pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω⟫_ℝ := by
  rw [PiLp.norm_sq_eq_of_L2 E, piLp_inner_eq_sum, Finset.mul_sum]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, jointGrad_apply, roundLocalGrad_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let x := pearlStoch gStoch γ τ x₀ (τ * p) ω
  let y := (pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i
  have hbh := baillon_haddad_slice hcvx hsm i x (x.ofLp i) y
  have hnn := hcvx.inner_sub_nonneg i x y (x.ofLp i)
  rw [updatePlayer_eq_self] at hbh hnn
  exact hbh.trans (mul_le_mul_of_nonneg_right (le_lmax L i) hnn)

end RoundDriftHelpers

section RoundDrift

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

/-- Conditional second-moment bound on `roundStochGrad ... p 0` under `(SM)` and `(BV)` alone
(requiring no upper bound on `γ₀ * Lmax L`, used when `τ = 1`). -/
theorem roundStochGrad_zero_norm_sq_condExp_le {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) (τ : ℕ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P) (p : ℕ) :
    P[fun ω ↦ ‖roundStochGrad gStoch γ τ x₀ p 0 ω‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 + totalVariance σ := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hgrad0 := roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p 0
  have hint_g : ∀ i : ι, Integrable (fun ω ↦ ‖(roundStochGrad gStoch γ τ x₀ p 0 ω).ofLp i‖ ^ 2) P :=
    fun i ↦ (memLp_ofLp hgrad0.2.1 i).integrable_norm_pow two_ne_zero
  have hcoord : ∀ i : ι,
      P[fun ω ↦ ‖(roundStochGrad gStoch γ τ x₀ p 0 ω).ofLp i‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
        fun ω ↦ ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 + (σ i) ^ 2 := by
    intro i
    let gi : Ω → E i := fun ω ↦ (roundStochGrad gStoch γ τ x₀ p 0 ω).ofLp i
    let di : Ω → E i := fun ω ↦ G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)
    have hgi_eq : gi = fun ω ↦ gStoch i (τ * p) ω (pearlStoch gStoch γ τ x₀ (τ * p) ω) := by
      ext ω; simp [gi, roundStochGrad_apply]
    have hdi_eq : di = fun ω ↦ (roundLocalGrad G gStoch γ τ x₀ p 0 ω).ofLp i := by
      ext ω; simp [di]
    have hgi_lp : MemLp gi 2 P := memLp_ofLp hgrad0.2.1 i
    have hdi_sm : StronglyMeasurable[ℱ (τ * p)] di := by
      rw [hdi_eq]
      exact stronglyMeasurable_ofLp (by simpa only [Nat.add_zero] using hgrad0.2.2.1) i
    have hdi_lp : MemLp di 2 P := by
      rw [hdi_eq]
      exact memLp_ofLp hgrad0.2.2.2.1 i
    have hunb : P[gi | ℱ (τ * p)] =ᵐ[P] di := by
      rw [hgi_eq]
      exact hbv.unbiased i (τ * p) _ hxSync.2.2.1 hxSync.2.2.2
    have hvar : P[fun ω ↦ ‖gi ω - di ω‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P] fun _ ↦ (σ i) ^ 2 := by
      rw [hgi_eq]
      exact hbv.var_le i (τ * p) _ hxSync.2.2.1 hxSync.2.2.2
    have hid : (fun ω ↦ ‖gi ω‖ ^ 2) =
        fun ω ↦ (‖gi ω - di ω‖ ^ 2 + 2 * ⟪gi ω - di ω, di ω⟫_ℝ) + ‖di ω‖ ^ 2 := by
      ext ω
      have hna := norm_add_sq_real (gi ω - di ω) (di ω)
      rw [sub_add_cancel] at hna
      exact hna
    have hint1 : Integrable (fun ω ↦ ‖gi ω - di ω‖ ^ 2) P :=
      (hgi_lp.sub hdi_lp).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (fun ω ↦ 2 * ⟪gi ω - di ω, di ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two (hgi_lp.sub hdi_lp) hdi_lp).const_mul 2
    have hint3 : Integrable (fun ω ↦ ‖di ω‖ ^ 2) P :=
      hdi_lp.integrable_norm_pow two_ne_zero
    have hadd1 := condExp_add_apply (P := P) (ℱ (τ * p)) (hint1.add hint2) hint3
    have hadd2 := condExp_add_apply (P := P) (ℱ (τ * p)) hint1 hint2
    have hce_cross : P[fun ω ↦ 2 * ⟪gi ω - di ω, di ω⟫_ℝ | ℱ (τ * p)] =ᵐ[P] 0 := by
      have h0 := condExp_inner_sub_eq_zero (ℱ.le (τ * p)) hgi_lp hdi_lp hunb hdi_sm hdi_sm hdi_lp
      have hsm_mul := condExp_smul_apply (P := P) (ℱ (τ * p)) 2 (fun ω ↦ ⟪gi ω - di ω, di ω⟫_ℝ)
      filter_upwards [hsm_mul, h0] with ω hs hz
      simp only [Pi.zero_apply] at hz ⊢
      rw [hs, hz, mul_zero]
    have hce_d : P[fun ω ↦ ‖di ω‖ ^ 2 | ℱ (τ * p)] = fun ω ↦ ‖di ω‖ ^ 2 :=
      condExp_norm_sq_of_stronglyMeasurable (ℱ.le (τ * p)) hdi_sm hdi_lp
    filter_upwards [hadd1, hadd2, hce_cross, hvar] with ω ha1 ha2 hcr hv
    have ha1' : P[fun ω ↦ (‖gi ω - di ω‖ ^ 2 + 2 * ⟪gi ω - di ω, di ω⟫_ℝ) +
          ‖di ω‖ ^ 2 | ℱ (τ * p)] ω =
        P[fun ω ↦ ‖gi ω - di ω‖ ^ 2 + 2 * ⟪gi ω - di ω, di ω⟫_ℝ | ℱ (τ * p)] ω +
          P[fun ω ↦ ‖di ω‖ ^ 2 | ℱ (τ * p)] ω := ha1
    have ha2' : P[fun ω ↦ ‖gi ω - di ω‖ ^ 2 + 2 * ⟪gi ω - di ω, di ω⟫_ℝ | ℱ (τ * p)] ω =
        P[fun ω ↦ ‖gi ω - di ω‖ ^ 2 | ℱ (τ * p)] ω +
          P[fun ω ↦ 2 * ⟪gi ω - di ω, di ω⟫_ℝ | ℱ (τ * p)] ω := ha2
    simp only [Pi.zero_apply] at hcr
    change P[fun ω ↦ ‖gi ω‖ ^ 2 | ℱ (τ * p)] ω ≤ ‖di ω‖ ^ 2 + (σ i) ^ 2
    rw [hid, ha1', ha2', hcr, hce_d]
    linarith
  have hsum_eq : (fun ω ↦ ‖roundStochGrad gStoch γ τ x₀ p 0 ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖(roundStochGrad gStoch γ τ x₀ p 0 ω).ofLp i‖ ^ 2 := by
    ext ω
    rw [PiLp.norm_sq_eq_of_L2 E]
  have hfin := condExp_finsetSum_apply (P := P) (ℱ (τ * p)) Finset.univ
    (fun i ω ↦ ‖(roundStochGrad gStoch γ τ x₀ p 0 ω).ofLp i‖ ^ 2) (fun i _ ↦ hint_g i)
  have hae := ae_all_iff.mpr hcoord
  filter_upwards [hfin, hae] with ω hf hω
  rw [hsum_eq, hf]
  refine (Finset.sum_le_sum fun i _ ↦ hω i).trans_eq ?_
  rw [Finset.sum_add_distrib, totalVariance_def]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2 E]
  simp

/-- Conditional expectation norm bound on `F(x_{τp}) - roundLocalGrad ... p t` obtained from
`(SM)` and `pearlStoch_round_diff_norm_le`. -/
theorem pearlStoch_round_delta_condExp_norm_le {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγL1 : γ₀ * Lmax L ≤ 1) (hγLτ : γ₀ * Lmax L * ((τ : ℝ) - 1) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) :
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
          roundLocalGrad G gStoch γ τ x₀ p t ω' | ℱ (τ * p)] ω‖ ≤
        Lmax L * driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
          (Real.sqrt (totalVariance σ)) t := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hxStep := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p + t)
  have hgrad0 := roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p 0
  have hgradt := roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p t
  have hg0_lp : MemLp (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) 2 P := by
    have heq0 : (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) =
        roundLocalGrad G gStoch γ τ x₀ p 0 := by
      funext ω; exact (roundLocalGrad_zero G gStoch γ τ x₀ p ω).symm
    rw [heq0]
    exact hgrad0.2.2.2.1
  have hΔ_lp : MemLp (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
      roundLocalGrad G gStoch γ τ x₀ p t ω) 2 P :=
    hg0_lp.sub hgradt.2.2.2.1
  have hu_lp : MemLp (fun ω ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω -
      pearlStoch gStoch γ τ x₀ (τ * p + t) ω) 2 P :=
    hxSync.2.2.2.sub hxStep.2.2.2
  have hΔ_int : Integrable (fun ω ↦ ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
      roundLocalGrad G gStoch γ τ x₀ p t ω‖) P :=
    (memLp_one_iff_integrable.mp (hΔ_lp.mono_exponent one_le_two)).norm
  have hu_int : Integrable (fun ω ↦ Lmax L * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω -
      pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖) P :=
    (memLp_one_iff_integrable.mp (hu_lp.mono_exponent one_le_two)).norm.const_mul _
  have hnorm_ce : (fun ω ↦ ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
        roundLocalGrad G gStoch γ τ x₀ p t ω' | ℱ (τ * p)] ω‖) ≤ᵐ[P]
      P[fun ω ↦ ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p t ω‖ | ℱ (τ * p)] :=
    norm_condExp_le _
  have hmono := condExp_mono (m := ℱ (τ * p)) hΔ_int hu_int
    (ae_of_all P fun ω ↦ roundLocalGrad_sub_norm_le hsm gStoch γ τ x₀ p t ω)
  have hsmul := condExp_smul_apply (P := P) (ℱ (τ * p)) (Lmax L)
    (fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖)
  have hdiff := pearlStoch_round_diff_norm_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ
    hγ_const ht
  filter_upwards [hnorm_ce, hmono, hsmul, hdiff] with ω hnc hm hs hd
  calc
    ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
          roundLocalGrad G gStoch γ τ x₀ p t ω' | ℱ (τ * p)] ω‖
        ≤ P[fun ω ↦ ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
            roundLocalGrad G gStoch γ τ x₀ p t ω‖ | ℱ (τ * p)] ω := hnc
    _ ≤ P[fun ω ↦ Lmax L * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω -
            pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖ | ℱ (τ * p)] ω := hm
    _ = Lmax L * P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
            pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ | ℱ (τ * p)] ω := hs
    _ ≤ Lmax L * driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
            (Real.sqrt (totalVariance σ)) t := mul_le_mul_of_nonneg_left hd (lmax_nonneg L)

/-- Conditional expectation drift norm bound `‖𝔼[x_{τp} - x_{τp+t} | ℱ_{τp}]‖` for `t ≤ τ`. -/
theorem pearlStoch_round_condExp_sub_norm_le {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγL1 : γ₀ * Lmax L ≤ 1) (hγLτ : γ₀ * Lmax L * ((τ : ℝ) - 1) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) :
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω' -
          pearlStoch gStoch γ τ x₀ (τ * p + t) ω' | ℱ (τ * p)] ω‖ ≤
        γ₀ * (t : ℝ) * ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
          γ₀ * Lmax L * ∑ s ∈ Finset.Ico 1 t,
            driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
              (Real.sqrt (totalVariance σ)) s := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · filter_upwards with ω
    simp
  have hgrad := fun s ↦ roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p s
  let g0 : Ω → PiLp 2 E := fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)
  have heq0 : g0 = roundLocalGrad G gStoch γ τ x₀ p 0 := by
    funext ω; exact (roundLocalGrad_zero G gStoch γ τ x₀ p ω).symm
  have hg0_sm : StronglyMeasurable[ℱ (τ * p)] g0 := by
    rw [heq0]; exact (hgrad 0).2.2.1
  have hg0_lp : MemLp g0 2 P := by
    rw [heq0]; exact (hgrad 0).2.2.2.1
  have hce_g0 : P[g0 | ℱ (τ * p)] = g0 :=
    condExp_of_stronglyMeasurable (ℱ.le (τ * p)) hg0_sm
      (memLp_one_iff_integrable.mp (hg0_lp.mono_exponent one_le_two))
  have htele : (fun ω' ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω' -
        pearlStoch gStoch γ τ x₀ (τ * p + t) ω') =
      γ₀ • ∑ s ∈ Finset.range t, roundStochGrad gStoch γ τ x₀ p s := by
    funext ω'
    simp only [Pi.smul_apply, Finset.sum_apply]
    exact pearlStoch_round_sub_eq_smul_sum gStoch γ x₀ p hγ_const ht ω'
  have hint_g : ∀ s ∈ Finset.range t, Integrable (roundStochGrad gStoch γ τ x₀ p s) P :=
    fun s _ ↦ memLp_one_iff_integrable.mp ((hgrad s).2.1.mono_exponent one_le_two)
  have hce_sm := condExp_smul γ₀ (∑ s ∈ Finset.range t, roundStochGrad gStoch γ τ x₀ p s)
    (ℱ (τ * p)) (μ := P)
  have hce_sum := condExp_finsetSum hint_g (ℱ (τ * p))
  have hce_eq : ∀ s : ℕ, P[roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] =ᵐ[P]
      g0 - P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] := by
    intro s
    have hsplit : roundLocalGrad G gStoch γ τ x₀ p s =
        g0 - fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' := by
      ext ω'; simp
    have hΔ_int : Integrable (fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω') P :=
      (memLp_one_iff_integrable.mp (hg0_lp.mono_exponent one_le_two)).sub
        (memLp_one_iff_integrable.mp ((hgrad s).2.2.2.1.mono_exponent one_le_two))
    have hsub := condExp_sub (memLp_one_iff_integrable.mp (hg0_lp.mono_exponent one_le_two))
      hΔ_int (ℱ (τ * p))
    have hst := roundStochGrad_condExp_round hsm hbv γ τ hx₀m hx₀lp p s
    rw [hsplit] at hst
    filter_upwards [hst, hsub] with ω hs hsu
    have hsu' : P[g0 - fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω =
        P[g0 | ℱ (τ * p)] ω -
          P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω := hsu
    rw [hs, hsu', hce_g0]
    rfl
  have hae_eq : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range t,
      P[roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] ω =
        g0 ω - P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ ↦ hce_eq s
  have hdelta : ∀ s ∈ Finset.Ico 1 t, ∀ᵐ ω ∂P,
      ‖P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω‖ ≤
        Lmax L * driftRms γ₀ (Lmax L) ‖g0 ω‖ (Real.sqrt (totalVariance σ)) s := by
    intro s hs
    have hs_le : s ≤ τ := (Finset.mem_Ico.mp hs).2.le.trans ht
    exact pearlStoch_round_delta_condExp_norm_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ
      hγ_const hs_le
  have hae_delta : ∀ᵐ ω ∂P, ∀ s ∈ Finset.Ico 1 t,
      ‖P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω‖ ≤
        Lmax L * driftRms γ₀ (Lmax L) ‖g0 ω‖ (Real.sqrt (totalVariance σ)) s :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hdelta
  have hΔ0 : (fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p 0 ω') = 0 := by
    ext ω'; simp [g0, roundLocalGrad_zero]
  filter_upwards [hce_sm, hce_sum, hae_eq, hae_delta] with ω hsm_w hsum_w heq_w hdel_w
  rw [htele]
  have hsm' : P[γ₀ • ∑ s ∈ Finset.range t, roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] ω =
      γ₀ • P[∑ s ∈ Finset.range t, roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] ω := hsm_w
  have hsum' : P[∑ s ∈ Finset.range t, roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] ω =
      ∑ s ∈ Finset.range t, P[roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] ω := by
    simpa only [Finset.sum_apply] using hsum_w
  rw [hsm', hsum', Finset.sum_congr rfl heq_w, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, norm_smul, Real.norm_of_nonneg hγ₀.le]
  have hsplit_ico : Finset.range t = insert 0 (Finset.Ico 1 t) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 t := by simp
  have hsum0 : ∑ s ∈ Finset.range t,
        P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω =
      ∑ s ∈ Finset.Ico 1 t,
        P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω := by
    rw [hsplit_ico, Finset.sum_insert h0_not, hΔ0, condExp_zero]
    simp
  rw [hsum0]
  have htri := norm_sub_le (t • g0 ω)
    (∑ s ∈ Finset.Ico 1 t, P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω)
  have hnt : ‖t • g0 ω‖ = (t : ℝ) * ‖g0 ω‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ t, norm_smul, Real.norm_natCast]
  have hns : ‖∑ s ∈ Finset.Ico 1 t,
      P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω‖ ≤
      Lmax L * ∑ s ∈ Finset.Ico 1 t,
        driftRms γ₀ (Lmax L) ‖g0 ω‖ (Real.sqrt (totalVariance σ)) s := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hdel_w
  calc
    γ₀ * ‖t • g0 ω - ∑ s ∈ Finset.Ico 1 t,
        P[fun ω' ↦ g0 ω' - roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω‖
        ≤ γ₀ * ((t : ℝ) * ‖g0 ω‖ + Lmax L * ∑ s ∈ Finset.Ico 1 t,
            driftRms γ₀ (Lmax L) ‖g0 ω‖ (Real.sqrt (totalVariance σ)) s) := by
          refine mul_le_mul_of_nonneg_left (htri.trans ?_) hγ₀.le
          rw [hnt]
          exact add_le_add le_rfl hns
    _ = γ₀ * (t : ℝ) * ‖g0 ω‖ + γ₀ * Lmax L * ∑ s ∈ Finset.Ico 1 t,
          driftRms γ₀ (Lmax L) ‖g0 ω‖ (Real.sqrt (totalVariance σ)) s := by ring

/-- Aggregated sharp cocoercive drift bound matching `driftSum`:
`2 * ∑_{t=1}^{τ-1} ‖𝔼[F(x_{τp}) - roundLocalGrad ... p t | ℱ_{τp}]‖ ≤ Lmax L * driftSum`. -/
theorem pearlStoch_round_cocoercive_cross_le {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγL1 : γ₀ * Lmax L ≤ 1) (hγLτ : γ₀ * Lmax L * ((τ : ℝ) - 1) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) :
    ∀ᵐ ω ∂P, 2 * ∑ t ∈ Finset.Ico 1 τ,
        ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
            roundLocalGrad G gStoch γ τ x₀ p t ω' | ℱ (τ * p)] ω‖ ≤
        Lmax L * driftSum τ γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
          (Real.sqrt (totalVariance σ)) := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hgrad0 := roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p 0
  have hg0_lp : MemLp (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) 2 P := by
    have heq0 : (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) =
        roundLocalGrad G gStoch γ τ x₀ p 0 := by
      funext ω; exact (roundLocalGrad_zero G gStoch γ τ x₀ p ω).symm
    rw [heq0]; exact hgrad0.2.2.2.1
  have hterm : ∀ t ∈ Finset.Ico 1 τ, ∀ᵐ ω ∂P,
      2 * ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
          roundLocalGrad G gStoch γ τ x₀ p t ω' | ℱ (τ * p)] ω‖ ≤
        Lmax L * (γ₀ * (t : ℝ) * ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
          γ₀ * Lmax L * ∑ s ∈ Finset.Ico 1 t,
            driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
              (Real.sqrt (totalVariance σ)) s +
          driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
            (Real.sqrt (totalVariance σ)) t) := by
    intro t ht
    have ht_le : t ≤ τ := (Finset.mem_Ico.mp ht).2.le
    have hxStep := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p + t)
    have hgradt := roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p t
    have hΔ_lp : MemLp (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p t ω) 2 P :=
      hg0_lp.sub hgradt.2.2.2.1
    have hu_lp : MemLp (fun ω ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω -
        pearlStoch gStoch γ τ x₀ (τ * p + t) ω) 2 P :=
      hxSync.2.2.2.sub hxStep.2.2.2
    have hcc := cocoercive_condExp_norm_le (ℱ.le (τ * p)) (lmax_nonneg L) hΔ_lp hu_lp
      (roundDelta_cocoercive hcvx hsm gStoch γ τ x₀ p t)
    have hsub := pearlStoch_round_condExp_sub_norm_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ
      hγ_const ht_le
    have hrms := pearlStoch_round_diff_norm_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ
      hγ_const ht_le
    filter_upwards [hcc, hsub, hrms] with ω h1 h2 h3
    calc
      2 * ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
            roundLocalGrad G gStoch γ τ x₀ p t ω' | ℱ (τ * p)] ω‖
          ≤ 2 * ((Lmax L / 2) *
              (‖P[fun ω' ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                    pearlStoch gStoch γ τ x₀ (τ * p + t) ω' | ℱ (τ * p)] ω‖ +
                P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                    pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ | ℱ (τ * p)] ω)) :=
            mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = Lmax L *
            (‖P[fun ω' ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                  pearlStoch gStoch γ τ x₀ (τ * p + t) ω' | ℱ (τ * p)] ω‖ +
              P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                  pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ | ℱ (τ * p)] ω) := by ring
      _ ≤ Lmax L * ((γ₀ * (t : ℝ) * ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
              γ₀ * Lmax L * ∑ s ∈ Finset.Ico 1 t,
                driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
                  (Real.sqrt (totalVariance σ)) s) +
            driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
              (Real.sqrt (totalVariance σ)) t) := by
            gcongr
            exact lmax_nonneg L
      _ = Lmax L * (γ₀ * (t : ℝ) * ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
            γ₀ * Lmax L * ∑ s ∈ Finset.Ico 1 t,
              driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
                (Real.sqrt (totalVariance σ)) s +
            driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
              (Real.sqrt (totalVariance σ)) t) := by ring
  have hae := (ae_ball_iff (Finset.countable_toSet _)).mpr hterm
  filter_upwards [hae] with ω hω
  rw [Finset.mul_sum, driftSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum hω

end RoundDrift

end Papers.arxiv_2501_08263

end
