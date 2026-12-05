module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearProposal

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2510_07250.OptimalKernel
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Nonlinear-Mean Gaussian Target Reduction (`arXiv:2510.07250`, Section 2.3)

Formalization of Theorem 2, parts (a) and (b), for target
models $\mathcal{N}(f(\theta/\tau), 1)$ with nonlinear mean link $f$ satisfying `LinkAssumptions`.
Re-exports `NonlinearProposal` (`constCThm2`, `nonlinearProposalDensity`, `nonlinearProposalKernel`,
`nonlinearReductionKernel`, `nonlinearTarget_envelope_bound`).

## Main declarations

- `thm_gaussian_mean_nonlinear_part1`: Theorem 2(a) bounding `markovDeficiency` of
  `truncMarkovKernel N 1 (nonlinearTargetDensity f τ)` against `nonlinearTargetMeasure f τ`.
- `probTvDist_nonlinearReductionKernel_le`: finite-horizon TV error bound between
  `nonlinearReductionKernel f τ N T` and `truncMarkovKernel N 1 (nonlinearTargetDensity f τ)`.
- `thm_gaussian_mean_nonlinear_part2`: Theorem 2(b) uniform $\varepsilon$-TV guarantee over
  $\theta \in \Theta$ with $T = \lceil 4\sqrt{2\pi} \log(4/\varepsilon) \rceil$.

## Source correspondence

- `concrete-reduction.tex`
- `proofs/proof-thm-2.tex`

## Implementation notes

- In `proof-thm-2.tex:298,310`, the paper used proposal envelope $2\sqrt{2\pi}$ based on the
  mis-scaled $g(x) = (f(x/\tau) - y)/2$ and dropped the factor of $2$ in $\sum_{k=0}^N 2^{-k}$.
  Under the repaired scaling $g(x) = (f(x/\tau) - y)/\sqrt{2}$, the exact envelope on $|x| \le \tau$
  is $M = 4\sqrt{2\pi}$, and since `jordanPosMass S x ≥ 1` globally, `T = ⌈4√(2π) log(4/ε)⌉`
  still yields rejection error $\le e^{-T / (4\sqrt{2\pi})} \le \varepsilon / 4$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma ntm_eq (f : ℝ → ℝ) (τ θ : ℝ) :
    nonlinearTargetMeasure f τ θ = ProbabilityTheory.gaussianReal (f (θ / τ)) 1 := rfl

private lemma tmk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) :
    truncMarkovKernel N σ v = safeNormalizedPosKernel (truncSignedKernel N σ v) := rfl

private lemma tDens_eq (S : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncMarkovDensity S y x = if 0 < jordanPosMass S x then max (S y x) 0 / jordanPosMass S x
      else ProbabilityTheory.gaussianPDFReal 0 1 y := rfl

private lemma rAccept_mem (d S : ℝ → ℝ → ℝ) (M : ℝ) (p : ℝ × (ℝ × ℝ)) :
    p ∈ rejAcceptSet d S M ↔
      0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧ 0 < d p.2.1 p.1 ∧ M * d p.2.1 p.1 * p.2.2 ≤ max (S p.2.1 p.1) 0 :=
  Iff.rfl

private lemma jPos_eq (S : ℝ → ℝ → ℝ) (x : ℝ) :
    jordanPosMass S x = ∫ y : ℝ, max (S y x) 0 := rfl

private lemma mDefAt_eq (σ : ℝ) (T : ProbabilityTheory.Kernel ℝ ℝ) (Q : ℝ → Measure ℝ) (θ : ℝ) :
    markovDeficiencyAt σ T Q θ = probTvDist ((gaussianSourceMeasure σ θ).bind T) (Q θ) := rfl

private lemma mDef_eq (Θ : Set ℝ) (σ : ℝ) (T : ProbabilityTheory.Kernel ℝ ℝ) (Q : ℝ → Measure ℝ) :
    markovDeficiency Θ σ T Q = sSup ((fun θ ↦ markovDeficiencyAt σ T Q θ) '' Θ) := rfl

/-! ### Theorem 2(a): Markov deficiency bound -/

/-- Theorem 2, Part (a): uniform TV deficiency bound for
`truncMarkovKernel N 1 (nonlinearTargetDensity f τ)` against `nonlinearTargetMeasure f τ`. -/
theorem thm_gaussian_mean_nonlinear_part1 {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink) (hτ_pos : 0 < τ)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    {Θ : Set ℝ} (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
    (hLTildeBdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * N : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|}))
    (hτ_ge : constCThm2 * max ((cTildeLink ⊔ 1) ^ 4 *
        (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 *
          (N : ℝ) ^ 2)
        (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2) :
    markovDeficiency Θ 1 (truncMarkovKernel N 1 (nonlinearTargetDensity f τ))
        (nonlinearTargetMeasure f τ) ≤
      constCLinkB cLink *
          Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) +
        12 * Real.exp (-τ / 8) +
        15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) := by
  obtain ⟨hN500, _, hτ_cT, hΘ_bd, hτ_L0, hL0_sq, hL1_sq, habs_exp⟩ :=
    nonlinear_param_ineqs hLink hτ_pos hN hΘ_bdd hτ_ge
  have hN1 : 1 ≤ N := by omega
  let v := nonlinearTargetDensity f τ
  let S := truncSignedKernel N 1 v
  have hv_meas : Measurable (Function.uncurry v) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) := by
      simp_rw [v, ntd_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_fst.sub
        (hLink.smooth.continuous.comp (continuous_snd.div_const τ))).pow 2).div_const 2).neg)
    exact hcont.measurable
  have hreg := targetRegularity_nonlinearTarget hLink hτ_pos hΘ_bd
  obtain ⟨hS_int, _, hmass_int, htail_bd⟩ := aux_pf_thm2_part1_b_scaled hLink.smooth hLink.cTildePos
    N hN1 hτ_L0 hL0_sq hLTildeBdd hL1_sq Θ hΘ_bdd
  have hbdd_S : BddAbove ((fun θ : ℝ ↦ signedDeficiencyAt 1 S v θ) '' Θ) := by
    refine ⟨(1 / 2 : ℝ) * constCLinkB cLink * Real.exp (-((2 * Real.exp 1)⁻¹ *
      (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))), ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact signedDeficiencyAt_nonlinear_le_half hLink hτ_cT hN (hΘ_bd θ hθ)
  let r : ℝ := τ / (linkL f cTildeLink (2 * N) ⊔ 1)
  have hbdd_mass : BddAbove ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity 1 θ x) '' Θ) := by
    obtain ⟨Mθ, hMθ⟩ := id hΘ_bdd
    refine ⟨2 * (12 * Real.exp (-r / 8) + 15 * Real.exp (Mθ / 2 - τ ^ 2 / 8)), ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have hL0_pos : 0 < linkL f cTildeLink (2 * N) ⊔ 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hr1 : 1 ≤ r := by
      dsimp only [r]
      rw [one_le_div hL0_pos]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
        rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
      have hc1 : (1 : ℝ) ≤ (cTildeLink ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have h1 : 1 ≤ 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * (N : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hc1) hN1R
      exact (le_mul_of_one_le_left hL0_pos.le h1).trans (hτ_L0.trans_eq' (by ring))
    have hcore := (aux_pf_thm2_part1_b_core hLink.smooth hLink.cTildePos hτ_pos hr1 N
      (fun hx hy ↦ positivity_nonlinear_a_scaled hLink.smooth hLink.cTildePos N hN1 hτ_L0 hx hy)
      hL0_sq hLTildeBdd hL1_sq Θ hΘ_bdd).2.2.2.1 θ
    have hθ2 : θ ^ 2 ≤ Mθ := hMθ ⟨θ, hθ, rfl⟩
    have hexp : Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) ≤ Real.exp (Mθ / 2 - τ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hmk := markov_deficiency_le (Q := nonlinearTargetMeasure f τ) one_pos hv_meas hreg.smooth N
    (fun θ _ ↦ by
      rw [ntm_eq, ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
        ProbabilityTheory.gaussianPDF_def]; rfl)
    (fun _ _ y ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ 1 y)
    (fun θ _ ↦ ProbabilityTheory.integrable_gaussianPDFReal (f (θ / τ)) 1)
    (fun θ _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one (f (θ / τ)) one_ne_zero)
    hS_int (fun θ _ ↦ hmass_int θ) hbdd_S hbdd_mass
  dsimp only [S, v] at hmk
  have hsdef := signedDeficiency_nonlinear_le_half hLink hτ_cT hN hΘ_bd
  have h12τ : 0 ≤ 12 * Real.exp (-τ / 8) := by positivity
  linarith [hmk, hsdef, htail_bd, habs_exp, h12τ]

/-! ### Theorem 2(b): Finite-horizon rejection sampling guarantee -/

private lemma rejOutcome_eq_of_eq_on {E₁ E₂ : Set (ℝ × (ℝ × ℝ))} {y₀ x : ℝ}
    (hE : ∀ y u : ℝ, (x, (y, u)) ∈ E₁ ↔ (x, (y, u)) ∈ E₂) :
    ∀ (T : ℕ) (ω : Fin T → ℝ × ℝ), rejOutcome E₁ y₀ T (x, ω) = rejOutcome E₂ y₀ T (x, ω)
  | 0, _ => rfl
  | T + 1, ω => by
    change @ite _ ((x, ω 0) ∈ E₁) (Classical.propDecidable _) (ω 0).1
        (rejOutcome E₁ y₀ T (x, fun t ↦ ω t.succ)) =
      @ite _ ((x, ω 0) ∈ E₂) (Classical.propDecidable _) (ω 0).1
        (rejOutcome E₂ y₀ T (x, fun t ↦ ω t.succ))
    by_cases h1 : (x, ω 0) ∈ E₁
    · have h2 : (x, ω 0) ∈ E₂ := (hE (ω 0).1 (ω 0).2).mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : (x, ω 0) ∉ E₂ := fun h ↦ h1 ((hE (ω 0).1 (ω 0).2).mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
      exact rejOutcome_eq_of_eq_on hE T (fun t ↦ ω t.succ)

/-- Pointwise TV gap between `nonlinearReductionKernel` and `truncMarkovKernel` under the
Gaussian source $\mathcal{N}(\theta, 1)$. -/
theorem probTvDist_nonlinearReductionKernel_le {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (N : ℕ)
    (hL_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    (T : ℕ) (θ : ℝ) :
    probTvDist
        ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
        ((gaussianSourceMeasure 1 θ).bind
          (truncMarkovKernel N 1 (nonlinearTargetDensity f τ))) ≤
      Real.exp (-(T : ℝ) / (4 * Real.sqrt (2 * Real.pi))) +
        Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) := by
  let ρ := gaussianSourceMeasure 1 θ
  let K := nonlinearReductionKernel f τ N T
  let v := nonlinearTargetDensity f τ
  let nk := truncMarkovKernel N 1 v
  let D := nonlinearProposalKernel f τ
  let d := nonlinearProposalDensity f τ
  let S := truncSignedKernel N 1 v
  let S' : ℝ → ℝ → ℝ := fun y x ↦ if |x| ≤ τ then S y x else 0
  let M : ℝ := 4 * Real.sqrt (2 * Real.pi)
  have hM : 0 < M := by dsimp [M]; positivity
  have hd_meas : Measurable (Function.uncurry d) :=
    measurable_uncurry_nonlinearProposalDensity hf.continuous.measurable τ
  have hv_cd : ∀ y : ℝ, ContDiff ℝ ⊤ (fun t ↦ v y t) := fun y ↦ by
    rw [show (fun t ↦ v y t) = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((y - f (t / τ)) ^ 2 / 2)) from funext fun t ↦ ntd_eq ..]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_const.sub (hf.comp (contDiff_id.div_const τ))).pow 2).div_const 2).neg)
  have hv_meas : Measurable (Function.uncurry v) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) := by
      simp_rw [v, ntd_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_fst.sub
        (hf.continuous.comp (continuous_snd.div_const τ))).pow 2).div_const 2).neg)
    exact hcont.measurable
  have hS_meas : Measurable (Function.uncurry S) :=
    measurable_uncurry_truncSignedKernel N 1 hv_meas hv_cd
  have hS'_meas : Measurable (Function.uncurry S') := by
    change Measurable fun p : ℝ × ℝ ↦ if |p.2| ≤ τ then Function.uncurry S p else 0
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
      measurable_const) hS_meas measurable_const
  have henv' : ∀ x y : ℝ, max (S' y x) 0 ≤ M * d y x := fun x y ↦ by
    dsimp only [S']
    by_cases hx : |x| ≤ τ
    · rw [ite_eq_left hx]
      exact nonlinearTarget_envelope_bound hf hcT hτ_pos N hL_bd hx y
    · rw [ite_eq_right hx, max_self]
      exact mul_nonneg hM.le (nonlinearProposalDensity_nonneg f τ y x)
  have hS'_mix : ∀ x : ℝ, |x| ≤ τ →
      K x = ENNReal.ofReal (1 - (1 - jordanPosMass S' x / M) ^ T) • nk x +
        ENNReal.ofReal ((1 - jordanPosMass S' x / M) ^ T) • Measure.dirac 0 := fun x hx ↦ by
    have hK_rej : K x = rejKernel D d S M 0 T x :=
      nonlinearReductionKernel_apply_of_abs_le N T hx
    have hrej_eq : rejKernel D d S M 0 T x = rejKernel D d S' M 0 T x := by
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
      let trial : ProbabilityTheory.Kernel ℝ (ℝ × ℝ) :=
        D ×ₖ ProbabilityTheory.Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1)
      have : IsMarkovKernel trial := inferInstance
      have hmR1 := measurable_rejOutcome (measurableSet_rejAcceptSet hd_meas hS_meas M) 0 T
      have hmR2 := measurable_rejOutcome (measurableSet_rejAcceptSet hd_meas hS'_meas M) 0 T
      have h1 : rejKernel D d S M 0 T x =
          (Measure.pi fun _ : Fin T ↦ trial x).map
            (fun ω ↦ rejOutcome (rejAcceptSet d S M) 0 T (x, ω)) := by
        rw [show rejKernel D d S M 0 T x = ((ProbabilityTheory.Kernel.id ×ₖ iidKernel trial T).map
            (rejOutcome (rejAcceptSet d S M) 0 T)) x from
            congrFun (congrArg DFunLike.coe (dite_eq_left ⟨hd_meas, hS_meas⟩)) x,
          ProbabilityTheory.Kernel.map_apply _ hmR1 x,
          ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
          iidKernel_apply trial x T, Measure.dirac_prod,
          Measure.map_map hmR1 measurable_prodMk_left]
        rfl
      have h2 : rejKernel D d S' M 0 T x =
          (Measure.pi fun _ : Fin T ↦ trial x).map
            (fun ω ↦ rejOutcome (rejAcceptSet d S' M) 0 T (x, ω)) := by
        rw [show rejKernel D d S' M 0 T x = ((ProbabilityTheory.Kernel.id ×ₖ iidKernel trial T).map
            (rejOutcome (rejAcceptSet d S' M) 0 T)) x from
            congrFun (congrArg DFunLike.coe (dite_eq_left ⟨hd_meas, hS'_meas⟩)) x,
          ProbabilityTheory.Kernel.map_apply _ hmR2 x,
          ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
          iidKernel_apply trial x T, Measure.dirac_prod,
          Measure.map_map hmR2 measurable_prodMk_left]
        rfl
      rw [h1, h2]
      congr 1; ext ω
      exact rejOutcome_eq_of_eq_on (fun y u ↦ by
        rw [rAccept_mem, rAccept_mem]; dsimp only [S']; rw [ite_eq_left hx]) T ω
    have hmix := rejKernel_apply_eq_mixture D hd_meas hS'_meas
      (fun x' ↦ nonlinearProposalKernel_apply hf.continuous.measurable τ x')
      (fun x' y' ↦ nonlinearProposalDensity_nonneg f τ y' x')
      (fun x' ↦ integrable_nonlinearProposalDensity f τ x')
      (fun x' ↦ integral_nonlinearProposalDensity_eq_one f τ x')
      hM henv' 0 T x
    have hsn_eq : safeNormalizedPosKernel S' x = nk x := by
      have hSy : ∀ y : ℝ, S' y x = S y x := fun y ↦ ite_eq_left hx
      obtain ⟨hSint, _, hp1, _⟩ := jordanMass_nonlinearTarget_int_and_one hf hτ_pos N x
      have hip : Integrable (fun y : ℝ ↦ max (S y x) 0) volume :=
        hSint.sup (integrable_zero _ _ _)
      have hip' : Integrable (fun y : ℝ ↦ max (S' y x) 0) volume := by
        simp_rw [hSy]; exact hip
      have hp_eq : jordanPosMass S' x = jordanPosMass S x := by
        rw [jPos_eq, jPos_eq]; simp_rw [hSy]
      have hp0 : 0 < jordanPosMass S x := zero_lt_one.trans_le hp1
      have hp0' : 0 < jordanPosMass S' x := hp_eq ▸ hp0
      rw [safeNormalizedPosKernel_apply_of_pos hS'_meas hp0' hip',
        show nk = safeNormalizedPosKernel S from tmk_eq N 1 v,
        safeNormalizedPosKernel_apply_of_pos hS_meas hp0 hip]
      congr 1; ext y
      rw [tDens_eq, tDens_eq, ite_eq_left hp0', ite_eq_left hp0, hp_eq, hSy y]
    rw [← hrej_eq, ← hK_rej, hsn_eq] at hmix
    exact hmix
  have hpb : ∀ (κ : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel κ],
      IsProbabilityMeasure (ρ.bind κ) := fun κ _ ↦
    isProbabilityMeasure_bind κ.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have := hpb K
  have := hpb nk
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB,
      Measure.bind_apply_real K.measurable.aemeasurable hB
        (ae_of_all _ fun _ ↦ measure_ne_top _ _),
      Measure.bind_apply_real nk.measurable.aemeasurable hB
        (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
    have hmi : ∀ (κ : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel κ],
        Integrable (fun x : ℝ ↦ (κ x).real B) ρ := fun κ _ ↦
      Integrable.of_bound ((Measure.measurable_coe hB).comp
        κ.measurable).ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [← integral_sub (hmi K) (hmi nk)]
    have hI_norm : |∫ x : ℝ, ((K x).real B - (nk x).real B) ∂ρ| ≤
        ∫ x : ℝ, |(K x).real B - (nk x).real B| ∂ρ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := ρ) (fun x ↦ (K x).real B - (nk x).real B)
    have hIcc : ∫ x in Set.Icc (-τ) τ, |(K x).real B - (nk x).real B| ∂ρ ≤
        Real.exp (-(T : ℝ) / M) := by
      have hpt : ∀ x ∈ Set.Icc (-τ) τ,
          |(K x).real B - (nk x).real B| ≤ Real.exp (-(T : ℝ) / M) := fun x hx ↦ by
        have hx' : |x| ≤ τ := abs_le.mpr hx
        have hp1 : 1 ≤ jordanPosMass S' x := by
          have hSy : ∀ y : ℝ, S' y x = S y x := fun y ↦ ite_eq_left hx'
          rw [jPos_eq]; simp_rw [hSy]
          exact (jordanMass_nonlinearTarget_int_and_one hf hτ_pos N x).2.2.1
        have hpM : jordanPosMass S' x ≤ M :=
          (jordanPosMass_le_of_envelope hS'_meas
            (fun x' ↦ integrable_nonlinearProposalDensity f τ x')
            (fun x' ↦ integral_nonlinearProposalDensity_eq_one f τ x') henv' x).2.2
        let q : ℝ := 1 - jordanPosMass S' x / M
        have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hM).mpr hpM)
        have hq_le : q ≤ 1 - 1 / M := sub_le_sub_left (div_le_div_of_nonneg_right hp1 hM.le) 1
        have hq1 : q ≤ 1 := hq_le.trans (sub_le_self 1 (by positivity))
        have hmix := congrArg (fun m : Measure ℝ ↦ m.real B) (hS'_mix x hx')
        rw [measureReal_add_apply (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))] at hmix
        simp only [measureReal_def, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul] at hmix
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ hq0 hq1)),
          ENNReal.toReal_ofReal (pow_nonneg hq0 T)] at hmix
        have hdiff : (K x).real B - (nk x).real B =
            q ^ T * ((Measure.dirac 0).real B - (nk x).real B) := by
          simp only [measureReal_def, q] at hmix ⊢; rw [hmix]; ring
        have hpe : q ^ T ≤ Real.exp (-(T : ℝ) / M) := by
          have h1 : q ≤ Real.exp (-(1 / M)) :=
            hq_le.trans (by linarith [Real.add_one_le_exp (-(1 / M))])
          exact (pow_le_pow_left₀ hq0 h1 T).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
        rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg hq0 T)]
        exact (mul_le_of_le_one_right (pow_nonneg hq0 T) (abs_le.mpr ⟨by
          linarith [measureReal_nonneg (μ := Measure.dirac 0) (s := B),
            measureReal_le_one (μ := nk x) (s := B)],
          by linarith [measureReal_le_one (μ := Measure.dirac 0) (s := B),
            measureReal_nonneg (μ := nk x) (s := B)]⟩)).trans hpe
      calc ∫ x in Set.Icc (-τ) τ, |(K x).real B - (nk x).real B| ∂ρ
          ≤ ∫ _ in Set.Icc (-τ) τ, Real.exp (-(T : ℝ) / M) ∂ρ :=
            setIntegral_mono_on ((hmi K).sub (hmi nk)).abs.integrableOn
              (integrable_const _).integrableOn measurableSet_Icc hpt
        _ ≤ ∫ _ : ℝ, Real.exp (-(T : ℝ) / M) ∂ρ :=
            setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = Real.exp (-(T : ℝ) / M) := by
            rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul]
    have hcompl : ∫ x in (Set.Icc (-τ) τ)ᶜ, |(K x).real B - (nk x).real B| ∂ρ ≤
        Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) := by
      have hpt : ∀ x ∈ (Set.Icc (-τ) τ)ᶜ, |(K x).real B - (nk x).real B| ≤ (1 : ℝ) := fun x _ ↦
        abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := K x) (s := B),
            measureReal_le_one (μ := nk x) (s := B)],
          by linarith [measureReal_le_one (μ := K x) (s := B),
            measureReal_nonneg (μ := nk x) (s := B)]⟩
      have hint_gsd : IntegrableOn (gaussianSourceDensity 1 θ) (Set.Icc (-τ) τ)ᶜ volume :=
        (integrable_gaussianPDFReal θ (Real.toNNReal (1 ^ 2))).integrableOn
      have hρ_eq : ρ.real (Set.Icc (-τ) τ)ᶜ =
          ∫ x in (Set.Icc (-τ) τ)ᶜ, gaussianSourceDensity 1 θ x := by
        have h_ofReal :
            ENNReal.ofReal (∫ x in (Set.Icc (-τ) τ)ᶜ, gaussianSourceDensity 1 θ x) =
              ρ (Set.Icc (-τ) τ)ᶜ := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_gsd
            (ae_of_all _ fun x ↦ gaussianSourceDensity_nonneg 1 θ x)]
          dsimp only [ρ]
          rw [gaussianSourceMeasure_eq_withDensity one_pos θ,
            withDensity_apply _ measurableSet_Icc.compl]
        rw [measureReal_def, ← h_ofReal,
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc.compl fun x _ ↦
            gaussianSourceDensity_nonneg 1 θ x)]
      calc ∫ x in (Set.Icc (-τ) τ)ᶜ, |(K x).real B - (nk x).real B| ∂ρ
          ≤ ∫ _ in (Set.Icc (-τ) τ)ᶜ, (1 : ℝ) ∂ρ :=
            setIntegral_mono_on ((hmi K).sub (hmi nk)).abs.integrableOn
              (integrable_const _).integrableOn measurableSet_Icc.compl hpt
        _ = ρ.real (Set.Icc (-τ) τ)ᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ x in (Set.Icc (-τ) τ)ᶜ, gaussianSourceDensity 1 θ x := hρ_eq
        _ ≤ Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) :=
            setIntegral_compl_Icc_gaussianSourceDensity_one_le hτ_pos.le θ
    calc |∫ x : ℝ, ((K x).real B - (nk x).real B) ∂ρ|
        ≤ ∫ x : ℝ, |(K x).real B - (nk x).real B| ∂ρ := hI_norm
      _ = (∫ x in Set.Icc (-τ) τ, |(K x).real B - (nk x).real B| ∂ρ) +
            (∫ x in (Set.Icc (-τ) τ)ᶜ, |(K x).real B - (nk x).real B| ∂ρ) :=
          (integral_add_compl measurableSet_Icc ((hmi K).sub (hmi nk)).abs).symm
      _ ≤ Real.exp (-(T : ℝ) / M) + Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) :=
          add_le_add hIcc hcompl
  · have : IsEmpty (MeasurableSet B) := ⟨hB⟩
    rw [Real.iSup_of_isEmpty]
    positivity

/-- Theorem 2, Part (b): uniform $\varepsilon$-TV guarantee
over $\theta \in \Theta$ for the finite-horizon rejection-sampling reduction
`nonlinearReductionKernel f τ N T` with $T = \lceil 4\sqrt{2\pi} \log(4/\varepsilon) \rceil$. -/
theorem thm_gaussian_mean_nonlinear_part2 {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ ε : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink) (hτ_pos : 0 < τ)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    (hN_eps : (2 * Real.exp 1 * Real.log (4 * constCLinkB cLink / ε)) ^ (2 * (1 + cLink)) ≤
      2 * (N : ℝ) + 1)
    {Θ : Set ℝ} (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
    (hLTildeBdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * N : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|}))
    (hτ_ge : constCThm2 * max ((cTildeLink ⊔ 1) ^ 4 *
        (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 *
          (N : ℝ) ^ 2)
        (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2)
    (hτ_eps : max (64 * (Real.log (96 / ε)) ^ 2)
      (8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2) :
    let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
    sSup ((fun θ : ℝ ↦ probTvDist
        ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
        (nonlinearTargetMeasure f τ θ)) '' Θ) ≤ ε := by
  intro T
  obtain ⟨hN500, _, _, _, _, hL0_sq, _, _⟩ :=
    nonlinear_param_ineqs hLink hτ_pos hN hΘ_bdd hτ_ge
  have hpart1 := thm_gaussian_mean_nonlinear_part1 hLink hτ_pos hN hΘ_bdd hLTildeBdd hτ_ge
  rw [mDef_eq] at hpart1
  have h1000 := constCLinkB_ge_thousand cLink
  have hC_pos := constCLinkB_pos cLink
  have hlog4_pos : 0 < Real.log (4 * constCLinkB cLink / ε) :=
    Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hlog96_pos : 0 < Real.log (96 / ε) :=
    Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hlog120_pos : 0 < Real.log (120 / ε) :=
    Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hlog4e_pos : 0 < Real.log (4 / ε) :=
    Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hterm1 : constCLinkB cLink *
      Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) ≤
      ε / 4 := by
    have hpow := Real.rpow_le_rpow (by positivity) hN_eps
      (by positivity : (0 : ℝ) ≤ (2 * (1 + (cLink : ℝ)))⁻¹)
    have hpw := Real.pow_rpow_inv_natCast
      (by positivity : 0 ≤ 2 * Real.exp 1 * Real.log (4 * constCLinkB cLink / ε))
      (by omega : 2 * (1 + cLink) ≠ 0)
    push_cast at hpw
    rw [hpw] at hpow
    have hneg : -((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹)) ≤
        -Real.log (4 * constCLinkB cLink / ε) := by
      have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2 * Real.exp 1)⁻¹)
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hm
      linarith
    calc constCLinkB cLink *
          Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹)))
        ≤ constCLinkB cLink * Real.exp (-Real.log (4 * constCLinkB cLink / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hC_pos.le
      _ = constCLinkB cLink * (4 * constCLinkB cLink / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hε0)]
      _ = ε / 4 := by field_simp [hC_pos.ne', hε0.ne']
  have hτ_log96 : 8 * Real.log (96 / ε) ≤ τ := by
    have hsq : (8 * Real.log (96 / ε)) ^ 2 ≤ τ ^ 2 :=
      (show (8 * Real.log (96 / ε)) ^ 2 = 64 * (Real.log (96 / ε)) ^ 2 by ring) ▸
        (le_max_left _ _).trans hτ_eps
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hτ_pos.le] at hs
  have hterm2 : 12 * Real.exp (-τ / 8) ≤ ε / 8 := by
    calc 12 * Real.exp (-τ / 8) ≤ 12 * Real.exp (-Real.log (96 / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 12 * (96 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε0)]
      _ = ε / 8 := by field_simp [hε0.ne']; ring
  have hterm3 : 15 * sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) ≤ ε / 8 := by
    have hs : sSup ((fun θ : ℝ ↦ Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)) '' Θ) ≤ ε / 120 := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨θ, hθ, rfl⟩
      have hθ2 : θ ^ 2 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := le_csSup hΘ_bdd ⟨θ, hθ, rfl⟩
      have hτ2 : 8 * Real.log (120 / ε) + 4 * θ ^ 2 ≤ τ ^ 2 :=
        (by linarith : 8 * Real.log (120 / ε) + 4 * θ ^ 2 ≤
          8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)).trans
          ((le_max_right _ _).trans hτ_eps)
      calc Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8)
          ≤ Real.exp (-Real.log (120 / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε / 120 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε0)]; field_simp [hε0.ne']
    linarith
  have hrej_T : Real.exp (-(T : ℝ) / (4 * Real.sqrt (2 * Real.pi))) ≤ ε / 4 := by
    have hM_pos : 0 < 4 * Real.sqrt (2 * Real.pi) := by positivity
    have hT_le := Nat.le_ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
    have hneg : -(T : ℝ) / (4 * Real.sqrt (2 * Real.pi)) ≤ -Real.log (4 / ε) := by
      rw [div_le_iff₀ hM_pos]; linarith
    calc Real.exp (-(T : ℝ) / (4 * Real.sqrt (2 * Real.pi)))
        ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr hneg
      _ = ε / 4 := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε0)]; field_simp [hε0.ne']
  refine Real.sSup_le ?_ hε0.le
  rintro _ ⟨θ, hθ, rfl⟩
  have htri := probTvDist_triangle
    ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
    ((gaussianSourceMeasure 1 θ).bind (truncMarkovKernel N 1 (nonlinearTargetDensity f τ)))
    (nonlinearTargetMeasure f τ θ)
  have hrej := probTvDist_nonlinearReductionKernel_le hLink.smooth hLink.cTildePos hτ_pos N hL0_sq
    T θ
  have hθ2 : θ ^ 2 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := le_csSup hΘ_bdd ⟨θ, hθ, rfl⟩
  have hτ2 : 8 * Real.log (120 / ε) + 4 * θ ^ 2 ≤ τ ^ 2 :=
    (by linarith : 8 * Real.log (120 / ε) + 4 * θ ^ 2 ≤
      8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)).trans
      ((le_max_right _ _).trans hτ_eps)
  have htail_θ : Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) ≤ ε / 4 := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    have hexp : Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) ≤ ε / 120 := by
      have harg : θ ^ 2 / 2 - τ ^ 2 / 4 ≤ -Real.log (120 / ε) := by
        linarith [sq_nonneg θ, hlog120_pos]
      calc Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4)
          ≤ Real.exp (-Real.log (120 / ε)) := Real.exp_le_exp.mpr harg
        _ = ε / 120 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε0)]; field_simp [hε0.ne']
    calc Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4)
        ≤ 2 * (ε / 120) := mul_le_mul hsqrt2 hexp (Real.exp_pos _).le zero_le_two
      _ ≤ ε / 4 := by linarith
  have hmk_θ : probTvDist
      ((gaussianSourceMeasure 1 θ).bind (truncMarkovKernel N 1 (nonlinearTargetDensity f τ)))
      (nonlinearTargetMeasure f τ θ) ≤ ε / 2 := by
    have hbdd_m : BddAbove ((fun θ' : ℝ ↦ markovDeficiencyAt 1
        (truncMarkovKernel N 1 (nonlinearTargetDensity f τ))
        (nonlinearTargetMeasure f τ) θ') '' Θ) := ⟨1, by
      rintro _ ⟨θ', _, rfl⟩
      have : IsProbabilityMeasure
          ((gaussianSourceMeasure 1 θ').bind
            (truncMarkovKernel N 1 (nonlinearTargetDensity f τ))) :=
        isProbabilityMeasure_bind
          (truncMarkovKernel N 1 (nonlinearTargetDensity f τ)).measurable.aemeasurable
          (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
      have : IsProbabilityMeasure (nonlinearTargetMeasure f τ θ') :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
      exact probTvDist_le_one _ _⟩
    have hm_le := (le_csSup hbdd_m ⟨θ, hθ, rfl⟩).trans hpart1
    dsimp only at hm_le
    rw [mDefAt_eq] at hm_le
    linarith
  linarith

end Papers.arxiv_2510_07250
