module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayantu Guteta Fite, Hunduma Legesse Geleta,
   "Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a
   simply connected bounded Domain", arXiv:2503.08105, https://arxiv.org/abs/2503.08105.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08105.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Harmonic Products, Squares, and Dilatations for `arXiv:2503.08105`

This module formalizes under standard Lean axioms the harmonic product characterizations of
Section 2 and Section 3.1 of Ayantu Guteta Fite and Hunduma Legesse Geleta, *Boundary values and
zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply connected bounded
Domain* (`arXiv:2503.08105`, `v1`).

## Main declarations

* `Papers.«arxiv-2503.08105».exists_realHarmonicConjugate_of_harmonicOnNhd_mul`,
  `Papers.«arxiv-2503.08105».exists_realHarmonicConjugate_of_harmonicOnNhd_mul_ball`:
  characterization of harmonic products of real-valued harmonic functions via real harmonic
  conjugates on open connected domains and open disks.
* `Papers.«arxiv-2503.08105».mortini_harmonicOnNhd_mul_classification`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_and_mul_of_isNormalizedComplexHarmonicConjugateOn`:
  Mortini's classification of harmonic products of non-constant complex-valued harmonic functions
  into holomorphic pairs, antiholomorphic pairs, or affine multiples of a normalized
  $\mathbb{C}$-harmonic conjugate, together with its converse.
* `Papers.«arxiv-2503.08105».harmonicOnNhd_sq_real_iff`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_sq_add_conj_iff`: characterization of harmonic squares
  of real-valued harmonic functions and decomposed complex-valued harmonic mappings
  $f = h + \overline{g}$.
* `Papers.«arxiv-2503.08105».harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_mul_add_conj_of_harmonicCrossTerm_const`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_mul_add_conj_nonconst_iff`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_mul_nonconst_iff_partner`,
  `Papers.«arxiv-2503.08105».mul_partner_eq_diff_sq_add`,
  `Papers.«arxiv-2503.08105».mul_partner_eq_diff_sq`: cross-term harmonicity equivalence,
  constant-cross-term sufficiency, sharp characterization of all harmonic partners
  $F = \alpha(h - \overline{g}) + \beta$ ($\alpha, \beta \in \mathbb{C}$) when neither $h$ nor $g$
  is constant, and the difference-of-squares expansion of $(h + \overline{g})F$.
* `Papers.«arxiv-2503.08105».secondDilatation_real_partner_eq_neg`,
  `Papers.«arxiv-2503.08105».intrinsicDilatation_real_partner_eq_neg`,
  `Papers.«arxiv-2503.08105».intrinsicDilatation_partner_eq`,
  `Papers.«arxiv-2503.08105».norm_intrinsicDilatation_partner_eq`,
  `Papers.«arxiv-2503.08105».not_harmonicOnNhd_mul_of_norm_intrinsicDilatation_ne`,
  `Papers.«arxiv-2503.08105».complexJacobian_partner_eq_norm_sq_mul`,
  `Papers.«arxiv-2503.08105».exists_mem_nhds_injOn_partner`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_cubic_quotient_iff`,
  `Papers.«arxiv-2503.08105».obs4_quotient_not_harmonic`,
  `Papers.«arxiv-2503.08105».obs5_opposite_dilatation_mul_harmonic_iff`: dilatation negation for
  real scalars, general dilatation rotation and modulus invariance $|\omega_F| = |\omega_f|$,
  Jacobian scaling $J_F = |\alpha|^2 J_f$ and local univalence, non-harmonicity of harmonic
  quotients, and the exact criterion $\mathrm{Im}(\alpha) = 0$ for harmonicity of
  $(h + \overline{g})(\alpha h - \overline{\alpha g})$.
* `Papers.«arxiv-2503.08105».counterexample_thm32_crossTerm_not_const`,
  `Papers.«arxiv-2503.08105».counterexample_thm32_not_real_scalar`,
  `Papers.«arxiv-2503.08105».counterexample_obs1_obs2_dilatation`,
  `Papers.«arxiv-2503.08105».counterexample_obs3_not_injOn`: unit-disk counterexamples witnessing
  the boundary of the compiled statements in Section 3.1.

## Source correspondence

* Section 2, Preliminaries (`First_article_tex-Ayantu.tex`, lines 158–168): Theorem 2.1 (real
  harmonic product theorem) and Theorem 2.2 (Mortini's complex harmonic product classification and
  converse).
* Section 3.1, Product of harmonic functions (`First_article_tex-Ayantu.tex`, lines 208–246):
  Theorem 3.1, Theorem 3.2, Corollary 3.1, and Observations 1–5.
-/

@[expose] public section

namespace Papers.arxiv_2503_08105

open Complex Filter InnerProductSpace Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Analytic ratio lemma and Wirtinger linearity helpers -/

private lemma harmonicOnNhd_const_mul_complex {f : ℂ → ℂ} {s : Set ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f s) (c : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ c * f z) s :=
  hf.comp_CLM (ContinuousLinearMap.lsmul ℝ ℂ c)

private lemma planarWirtingerDeriv_const_mul {f : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    Complex.planarWirtingerDeriv (fun w ↦ c * f w) z = c * Complex.planarWirtingerDeriv f z := by
  have hg : HasDerivAt (fun w : ℂ ↦ c * w) (c * 1) (f z) :=
    (hasDerivAt_id (f z)).const_mul c
  have hcomp : (fun w ↦ c * f w) = (fun w ↦ c * w) ∘ f := rfl
  rw [hcomp, Complex.planarWirtingerDeriv_comp_of_differentiableAt_left hg.differentiableAt hf,
    hg.deriv, mul_one]

private lemma planarWirtingerDerivBar_const_mul {f : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    Complex.planarWirtingerDerivBar (fun w ↦ c * f w) z =
      c * Complex.planarWirtingerDerivBar f z := by
  have hg : HasDerivAt (fun w : ℂ ↦ c * w) (c * 1) (f z) :=
    (hasDerivAt_id (f z)).const_mul c
  have hcomp : (fun w ↦ c * f w) = (fun w ↦ c * w) ∘ f := rfl
  rw [hcomp, Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left hg.differentiableAt hf,
    hg.deriv, mul_one]

private lemma planarWirtingerDerivBar_ofReal_comp {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z) :
    Complex.planarWirtingerDerivBar (fun w ↦ (u w : ℂ)) z =
      starRingEnd ℂ (Complex.planarWirtingerDeriv (fun w ↦ (u w : ℂ)) z) := by
  have hself : (fun w ↦ (u w : ℂ)) = (conj : ℂ → ℂ) ∘ (fun w ↦ (u w : ℂ)) := by
    ext w
    simp
  conv_lhs => rw [hself]
  rw [Complex.planarWirtingerDerivBar_comp (g := (conj : ℂ → ℂ)) conjCLE.differentiableAt hu,
    Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_conj,
    zero_mul, zero_add, one_mul]

private lemma analyticOnNhd_deriv {f : ℂ → ℂ} {Ω : Set ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    AnalyticOnNhd ℂ (deriv f) Ω :=
  fun z hz ↦ (hf z hz).deriv

private lemma eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hf : AnalyticOnNhd ℂ f Ω) :
    (∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω) ↔ ∀ z ∈ Ω, deriv f z = 0 := by
  constructor
  · rintro ⟨c, hc⟩ z hz
    have hev : f =ᶠ[𝓝 z] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hz) fun w hw ↦ hc hw
    rw [hev.deriv_eq, deriv_const]
  · intro hderiv
    obtain ⟨c, hc⟩ := hΩ_open.exists_is_const_of_deriv_eq_zero hΩ_conn.isPreconnected
      hf.differentiableOn hderiv
    exact ⟨c, hc⟩

/-- Core analytic ratio lemma on open connected domains: if `A, B, C, D` are complex-analytic on
neighborhoods of an open connected set `Ω`, neither `A` nor `B` vanishes identically on `Ω`, and
`A z * conj (D z) + C z * conj (B z) = 0` for all `z ∈ Ω`, then there exists `lam : ℂ` such that
`C = lam • A` and `D = -conj lam • B` on `Ω`. -/
private lemma exists_scalar_of_mul_conj_add_eq_zero {A B C D : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hA : AnalyticOnNhd ℂ A Ω) (hB : AnalyticOnNhd ℂ B Ω)
    (hC : AnalyticOnNhd ℂ C Ω) (hD : AnalyticOnNhd ℂ D Ω)
    (hA_nz : ¬ ∀ z ∈ Ω, A z = 0) (hB_nz : ¬ ∀ z ∈ Ω, B z = 0)
    (heq : ∀ z ∈ Ω, A z * starRingEnd ℂ (D z) + C z * starRingEnd ℂ (B z) = 0) :
    ∃ lam : ℂ, (∀ z ∈ Ω, C z = lam * A z) ∧ (∀ z ∈ Ω, D z = -starRingEnd ℂ lam * B z) := by
  have hAB_nz : ¬ ∀ z ∈ Ω, A z * B z = 0 := by
    intro hAB
    rcases hA.eq_zero_or_eq_zero_of_mul_eq_zero hB hAB hΩ_conn.isPreconnected with hA0 | hB0
    · exact hA_nz hA0
    · exact hB_nz hB0
  push Not at hAB_nz
  obtain ⟨z₀, hz₀, hABz₀⟩ := hAB_nz
  have hAz₀ : A z₀ ≠ 0 := left_ne_zero_of_mul hABz₀
  have hBz₀ : B z₀ ≠ 0 := right_ne_zero_of_mul hABz₀
  have hnhds : {z : ℂ | z ∈ Ω ∧ A z ≠ 0 ∧ B z ≠ 0} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hΩ_open.mem_nhds hz₀)
      (((hA z₀ hz₀).continuousAt.eventually_ne hAz₀).and
        ((hB z₀ hz₀).continuousAt.eventually_ne hBz₀))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let U : Set ℂ := Metric.ball z₀ R
  have hU_sub : U ⊆ Ω := fun z hz ↦ (hball hz).1
  have hA_ne : ∀ z ∈ U, A z ≠ 0 := fun z hz ↦ (hball hz).2.1
  have hB_ne : ∀ z ∈ U, B z ≠ 0 := fun z hz ↦ (hball hz).2.2
  let P : ℂ → ℂ := fun z ↦ C z / A z
  let Q : ℂ → ℂ := fun z ↦ -(D z / B z)
  have hP_an : AnalyticOnNhd ℂ P U := (hC.mono hU_sub).div (hA.mono hU_sub) hA_ne
  have hQ_an : AnalyticOnNhd ℂ Q U := ((hD.mono hU_sub).div (hB.mono hU_sub) hB_ne).neg
  have hPQ : ∀ z ∈ U, P z = starRingEnd ℂ (Q z) := fun z hz ↦ by
    have hAz : A z ≠ 0 := hA_ne z hz
    have hBz_conj : starRingEnd ℂ (B z) ≠ 0 := by simpa using hB_ne z hz
    have hrel := heq z (hU_sub hz)
    dsimp only [P, Q]
    rw [map_neg, map_div₀, div_eq_iff hAz]
    have hdiv : -(starRingEnd ℂ (D z) / starRingEnd ℂ (B z)) * A z =
        -(A z * starRingEnd ℂ (D z)) / starRingEnd ℂ (B z) := by ring
    rw [hdiv, eq_div_iff hBz_conj]
    linear_combination hrel
  let lam : ℂ := P z₀
  have hz₀U : z₀ ∈ U := mem_ball_self hR
  have hQz₀ : Q z₀ = starRingEnd ℂ lam := by
    have := congrArg (starRingEnd ℂ) (hPQ z₀ hz₀U)
    simpa [lam, conj_conj] using this.symm
  have hdecomp : ∀ z ∈ U,
      P z + starRingEnd ℂ (-Q z + Q z₀) = lam + starRingEnd ℂ (0 : ℂ) := fun z hz ↦ by
    rw [map_add, map_neg, ← hPQ z hz, ← hPQ z₀ hz₀U, map_zero, add_zero]
    ring
  obtain ⟨hP_const, hQ_const⟩ := Complex.eqOn_of_add_conj_eqOn_ball hR
    hP_an (hQ_an.neg.add analyticOnNhd_const)
    analyticOnNhd_const analyticOnNhd_const (neg_add_cancel (Q z₀)) hdecomp
  have hC_ev : (fun z ↦ C z - lam * A z) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀U] with z hz
    have hCz : C z = lam * A z := (div_eq_iff (hA_ne z hz)).mp (hP_const hz)
    simp [hCz]
  have hD_ev : (fun z ↦ D z - (-starRingEnd ℂ lam * B z)) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀U] with z hz
    have hQz0 : -Q z + Q z₀ = 0 := hQ_const hz
    have hQz : -(D z / B z) = starRingEnd ℂ lam := by
      have h1 : Q z = Q z₀ := by linear_combination -hQz0
      exact h1.trans hQz₀
    have hDz : D z / B z = -starRingEnd ℂ lam := by linear_combination -hQz
    have hDz' : D z = -starRingEnd ℂ lam * B z := (div_eq_iff (hB_ne z hz)).mp hDz
    simp [hDz']
  have hC_zero :=
    (hC.sub (analyticOnNhd_const.mul hA)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΩ_conn.isPreconnected hz₀ hC_ev
  have hD_zero :=
    (hD.sub (analyticOnNhd_const.mul hB)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΩ_conn.isPreconnected hz₀ hD_ev
  refine ⟨lam, fun z hz ↦ sub_eq_zero.mp (hC_zero hz), fun z hz ↦ sub_eq_zero.mp (hD_zero hz)⟩

/-! ### Section 2: Real and complex harmonic product theorems -/

/-- If `u, v : ℂ → ℝ` are non-constant real-valued harmonic functions on an open connected set `Ω`
whose pointwise product `z ↦ u z * v z` is also harmonic on `Ω`, then `u` admits a real harmonic
conjugate `u_tilde` on `Ω` and `v = α * u_tilde + β` on `Ω` for real constants `α, β`. -/
theorem exists_realHarmonicConjugate_of_harmonicOnNhd_mul {u v : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hv : InnerProductSpace.HarmonicOnNhd v Ω)
    (hu_nc : ¬ ∃ c : ℝ, Set.EqOn u (fun _ ↦ c) Ω)
    (hv_nc : ¬ ∃ c : ℝ, Set.EqOn v (fun _ ↦ c) Ω)
    (huv : InnerProductSpace.HarmonicOnNhd (fun z ↦ u z * v z) Ω) :
    ∃ u_tilde : ℂ → ℝ, IsRealHarmonicConjugateOn u_tilde u Ω ∧
      ∃ α β : ℝ, ∀ z ∈ Ω, v z = α * u_tilde z + β := by
  let uc : ℂ → ℂ := fun z ↦ (u z : ℂ)
  let vc : ℂ → ℂ := fun z ↦ (v z : ℂ)
  have huc : InnerProductSpace.HarmonicOnNhd uc Ω := hu.comp_CLM Complex.ofRealCLM
  have hvc : InnerProductSpace.HarmonicOnNhd vc Ω := hv.comp_CLM Complex.ofRealCLM
  have huv_c : InnerProductSpace.HarmonicOnNhd (fun z ↦ uc z * vc z) Ω := by
    have hcomp : (fun z ↦ uc z * vc z) = Complex.ofRealCLM ∘ (fun z ↦ u z * v z) := by
      ext z
      simp [uc, vc]
    rw [hcomp]
    exact huv.comp_CLM Complex.ofRealCLM
  have huc_bar : ∀ z ∈ Ω,
      Complex.planarWirtingerDerivBar uc z =
        starRingEnd ℂ (Complex.planarWirtingerDeriv uc z) := fun z hz ↦
    planarWirtingerDerivBar_ofReal_comp ((huc z hz).1.differentiableAt two_ne_zero)
  have hvc_bar : ∀ z ∈ Ω,
      Complex.planarWirtingerDerivBar vc z =
        starRingEnd ℂ (Complex.planarWirtingerDeriv vc z) := fun z hz ↦
    planarWirtingerDerivBar_ofReal_comp ((hvc z hz).1.differentiableAt two_ne_zero)
  let A : ℂ → ℂ := Complex.planarWirtingerDeriv uc
  let C : ℂ → ℂ := Complex.planarWirtingerDeriv vc
  have hA_an : AnalyticOnNhd ℂ A Ω :=
    (analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd hΩ_open huc).1
  have hC_an : AnalyticOnNhd ℂ C Ω :=
    (analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd hΩ_open hvc).1
  have hA_nz : ¬ ∀ z ∈ Ω, A z = 0 := by
    intro hA0
    have hbar0 : ∀ z ∈ Ω, Complex.planarWirtingerDerivBar uc z = 0 := fun z hz ↦ by
      rw [huc_bar z hz]
      change starRingEnd ℂ (A z) = 0
      rw [hA0 z hz, map_zero]
    obtain ⟨c, hc⟩ := (eqOn_const_iff_wirtinger_eq_zero hΩ_open hΩ_conn huc).mpr ⟨hA0, hbar0⟩
    refine hu_nc ⟨c.re, fun z hz ↦ ?_⟩
    simpa [uc] using congrArg Complex.re (hc hz)
  have hC_nz : ¬ ∀ z ∈ Ω, C z = 0 := by
    intro hC0
    have hbar0 : ∀ z ∈ Ω, Complex.planarWirtingerDerivBar vc z = 0 := fun z hz ↦ by
      rw [hvc_bar z hz]
      change starRingEnd ℂ (C z) = 0
      rw [hC0 z hz, map_zero]
    obtain ⟨c, hc⟩ := (eqOn_const_iff_wirtinger_eq_zero hΩ_open hΩ_conn hvc).mpr ⟨hC0, hbar0⟩
    refine hv_nc ⟨c.re, fun z hz ↦ ?_⟩
    simpa [vc] using congrArg Complex.re (hc hz)
  have hwirt := (harmonicOnNhd_mul_iff_wirtinger hΩ_open huc hvc).mp huv_c
  have hrel : ∀ z ∈ Ω, A z * starRingEnd ℂ (C z) + C z * starRingEnd ℂ (A z) = 0 := fun z hz ↦ by
    have hz_eq := hwirt z hz
    rw [huc_bar z hz, hvc_bar z hz] at hz_eq
    dsimp only [A, C]
    linear_combination hz_eq
  obtain ⟨lam, hCA, hCA'⟩ := exists_scalar_of_mul_conj_add_eq_zero hΩ_open hΩ_conn
    hA_an hA_an hC_an hC_an hA_nz hA_nz hrel
  have hlam_ne : lam ≠ 0 := by
    intro hlam0
    exact hC_nz fun z hz ↦ by simp [hCA z hz, hlam0]
  have hlam_add_conj : lam + starRingEnd ℂ lam = 0 := by
    have hA_ex : ∃ z₀ ∈ Ω, A z₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hA_nz hnone
    obtain ⟨z₀, hz₀, hAz₀⟩ := hA_ex
    have hcomb : (lam + starRingEnd ℂ lam) * A z₀ = 0 := by
      linear_combination (hCA z₀ hz₀).symm.trans (hCA' z₀ hz₀)
    exact (mul_eq_zero.mp hcomb).resolve_right hAz₀
  have hlam_re : lam.re = 0 := by
    have hre := congrArg Complex.re hlam_add_conj
    simp only [add_re, conj_re, zero_re] at hre
    linarith
  let α : ℝ := -lam.im
  have hlam_eq : lam = -Complex.I * (α : ℂ) := by
    apply Complex.ext
    · simp [hlam_re]
    · simp [α]
  have hα_ne : α ≠ 0 := by
    intro hα0
    apply hlam_ne
    simp [hlam_eq, hα0]
  let u_tilde : ℂ → ℝ := fun z ↦ α⁻¹ * v z
  have hu_tilde_harm : InnerProductSpace.HarmonicOnNhd u_tilde Ω := hv.const_smul (c := α⁻¹)
  refine ⟨u_tilde, ?_, α, 0, fun z _ ↦ ?_⟩
  · rw [isRealHarmonicConjugateOn_iff]
    refine ⟨hu_tilde_harm, ?_⟩
    let F : ℂ → ℂ := fun z ↦ uc z + (Complex.I * (α⁻¹ : ℂ)) * vc z
    have hF_eq : (fun z ↦ (u z : ℂ) + Complex.I * (u_tilde z : ℂ)) = F := by
      ext z
      simp only [F, uc, u_tilde, vc, ofReal_mul, ofReal_inv]
      ring
    rw [hF_eq]
    have hF_harm : InnerProductSpace.HarmonicOnNhd F Ω :=
      huc.add (harmonicOnNhd_const_mul_complex hvc (Complex.I * (α⁻¹ : ℂ)))
    rw [differentiableOn_iff_planarWirtingerDerivBar_eq_zero hΩ_open hF_harm]
    intro z hz
    have huc_diff : DifferentiableAt ℝ uc z := (huc z hz).1.differentiableAt two_ne_zero
    have hvc_diff : DifferentiableAt ℝ vc z := (hvc z hz).1.differentiableAt two_ne_zero
    have hsc_diff : DifferentiableAt ℝ (fun w ↦ (Complex.I * (α⁻¹ : ℂ)) * vc w) z :=
      (ContinuousLinearMap.lsmul ℝ ℂ (Complex.I * (α⁻¹ : ℂ))).differentiableAt.comp z hvc_diff
    change Complex.planarWirtingerDerivBar
      (fun w ↦ uc w + (Complex.I * (α⁻¹ : ℂ)) * vc w) z = 0
    rw [Complex.planarWirtingerDerivBar_add huc_diff hsc_diff,
      planarWirtingerDerivBar_const_mul _ hvc_diff, huc_bar z hz, hvc_bar z hz]
    change starRingEnd ℂ (A z) + (Complex.I * (α⁻¹ : ℂ)) * starRingEnd ℂ (C z) = 0
    rw [hCA z hz, hlam_eq, map_mul, map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
    have hmul : (α⁻¹ : ℂ) * (α : ℂ) = 1 := inv_mul_cancel₀ (ofReal_ne_zero.mpr hα_ne)
    calc
      starRingEnd ℂ (A z) +
          Complex.I * (α⁻¹ : ℂ) * (Complex.I * (α : ℂ) * starRingEnd ℂ (A z))
          = (1 + Complex.I ^ 2 * ((α⁻¹ : ℂ) * (α : ℂ))) * starRingEnd ℂ (A z) := by ring
      _ = 0 := by simp [I_sq, hmul]
  · dsimp only [u_tilde]
    rw [add_zero, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]

/-- Disk version of the real harmonic product theorem on `Metric.ball c R` (`0 < R`): assuming only
that `u` is non-constant on the disk (allowing `v` to be constant), harmonicity of `u * v` implies
that `u` admits a real harmonic conjugate `u_tilde` on `Metric.ball c R` with
`v = α * u_tilde + β`. -/
theorem exists_realHarmonicConjugate_of_harmonicOnNhd_mul_ball {u v : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball c R))
    (hu_nc : ¬ ∃ c₀ : ℝ, Set.EqOn u (fun _ ↦ c₀) (Metric.ball c R))
    (huv : InnerProductSpace.HarmonicOnNhd (fun z ↦ u z * v z) (Metric.ball c R)) :
    ∃ u_tilde : ℂ → ℝ, IsRealHarmonicConjugateOn u_tilde u (Metric.ball c R) ∧
      ∃ α β : ℝ, ∀ z ∈ Metric.ball c R, v z = α * u_tilde z + β := by
  by_cases hv_const : ∃ β : ℝ, Set.EqOn v (fun _ ↦ β) (Metric.ball c R)
  · obtain ⟨β, hβ⟩ := hv_const
    obtain ⟨F, hF_an, hF_re⟩ := hu.exists_analyticOnNhd_ball_re_eq
    refine ⟨fun z ↦ (F z).im, ?_, 0, β, fun z hz ↦ ?_⟩
    · rw [isRealHarmonicConjugateOn_iff]
      refine ⟨fun z hz ↦ (hF_an z hz).harmonicAt_im, ?_⟩
      refine hF_an.differentiableOn.congr fun z hz ↦ ?_
      rw [← hF_re hz, mul_comm Complex.I, Complex.re_add_im]
    · simp [hβ hz]
  · exact exists_realHarmonicConjugate_of_harmonicOnNhd_mul
      isOpen_ball (isConnected_ball hR) hu hv hu_nc hv_const huv

/-- Mortini's classification of harmonic products of non-constant complex-valued harmonic functions
on an open connected set `Ω`: if `u, v : ℂ → ℂ` are non-constant harmonic functions on `Ω` whose
product `z ↦ u z * v z` is harmonic on `Ω`, then either both `u` and `v` are holomorphic on `Ω`,
both `u` and `v` are antiholomorphic on `Ω`, or `u` admits a normalized $\mathbb{C}$-harmonic
conjugate `u_tilde` on `Ω` such that `v = α * u_tilde + β` on `Ω` for complex constants `α, β`. -/
theorem mortini_harmonicOnNhd_mul_classification {u v : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hv : InnerProductSpace.HarmonicOnNhd v Ω)
    (hu_nc : ¬ ∃ c : ℂ, Set.EqOn u (fun _ ↦ c) Ω)
    (hv_nc : ¬ ∃ c : ℂ, Set.EqOn v (fun _ ↦ c) Ω)
    (huv : InnerProductSpace.HarmonicOnNhd (fun z ↦ u z * v z) Ω) :
    (DifferentiableOn ℂ u Ω ∧ DifferentiableOn ℂ v Ω) ∨
      (DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (u z)) Ω ∧
        DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (v z)) Ω) ∨
      (∃ u_tilde : ℂ → ℂ, IsNormalizedComplexHarmonicConjugateOn u_tilde u Ω ∧
        ∃ α β : ℂ, ∀ z ∈ Ω, v z = α * u_tilde z + β) := by
  let A : ℂ → ℂ := Complex.planarWirtingerDeriv u
  let B : ℂ → ℂ := fun z ↦ starRingEnd ℂ (Complex.planarWirtingerDerivBar u z)
  let C : ℂ → ℂ := Complex.planarWirtingerDeriv v
  let D : ℂ → ℂ := fun z ↦ starRingEnd ℂ (Complex.planarWirtingerDerivBar v z)
  obtain ⟨hA_an, hB_an⟩ := analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd hΩ_open hu
  obtain ⟨hC_an, hD_an⟩ := analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd hΩ_open hv
  have hwirt := (harmonicOnNhd_mul_iff_wirtinger hΩ_open hu hv).mp huv
  have hrel : ∀ z ∈ Ω, A z * starRingEnd ℂ (D z) + C z * starRingEnd ℂ (B z) = 0 := fun z hz ↦ by
    have hz_eq := hwirt z hz
    dsimp only [A, B, C, D]
    simp only [conj_conj]
    linear_combination hz_eq
  by_cases hB0 : ∀ z ∈ Ω, B z = 0
  · left
    have hubar : ∀ z ∈ Ω, Complex.planarWirtingerDerivBar u z = 0 := fun z hz ↦ by
      simpa [B] using hB0 z hz
    have hu_holo : DifferentiableOn ℂ u Ω :=
      (differentiableOn_iff_planarWirtingerDerivBar_eq_zero hΩ_open hu).mpr hubar
    have hA_nz : ¬ ∀ z ∈ Ω, A z = 0 := fun hA0 ↦
      hu_nc ((eqOn_const_iff_wirtinger_eq_zero hΩ_open hΩ_conn hu).mpr ⟨hA0, hubar⟩)
    have hAD0 : ∀ z ∈ Ω, A z * D z = 0 := fun z hz ↦ by
      have hz_rel := hrel z hz
      rw [hB0 z hz, map_zero, mul_zero, add_zero] at hz_rel
      rcases mul_eq_zero.mp hz_rel with hAz | hDz
      · simp [hAz]
      · have hDz0 : D z = 0 := by simpa using hDz
        simp [hDz0]
    have hD0 : ∀ z ∈ Ω, D z = 0 :=
      (hA_an.eq_zero_or_eq_zero_of_mul_eq_zero hD_an hAD0
        hΩ_conn.isPreconnected).resolve_left hA_nz
    have hv_holo : DifferentiableOn ℂ v Ω :=
      (differentiableOn_iff_planarWirtingerDerivBar_eq_zero hΩ_open hv).mpr fun z hz ↦ by
        simpa [D] using hD0 z hz
    exact ⟨hu_holo, hv_holo⟩
  · by_cases hA0 : ∀ z ∈ Ω, A z = 0
    · right
      left
      have hu_anti : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (u z)) Ω :=
        (differentiableOn_conj_iff_planarWirtingerDeriv_eq_zero hΩ_open hu).mpr hA0
      have hBC0 : ∀ z ∈ Ω, C z * B z = 0 := fun z hz ↦ by
        have hz_rel := hrel z hz
        rw [hA0 z hz, zero_mul, zero_add] at hz_rel
        rcases mul_eq_zero.mp hz_rel with hCz | hBz
        · simp [hCz]
        · have hBz0 : B z = 0 := by simpa using hBz
          simp [hBz0]
      have hC0 : ∀ z ∈ Ω, C z = 0 :=
        (hC_an.eq_zero_or_eq_zero_of_mul_eq_zero hB_an hBC0
          hΩ_conn.isPreconnected).resolve_right hB0
      have hv_anti : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (v z)) Ω :=
        (differentiableOn_conj_iff_planarWirtingerDeriv_eq_zero hΩ_open hv).mpr hC0
      exact ⟨hu_anti, hv_anti⟩
    · right
      right
      obtain ⟨lam, hCA, hDB⟩ := exists_scalar_of_mul_conj_add_eq_zero hΩ_open hΩ_conn
        hA_an hB_an hC_an hD_an hA0 hB0 hrel
      have hlam_ne : lam ≠ 0 := by
        intro hlam0
        have hC0 : ∀ z ∈ Ω, Complex.planarWirtingerDeriv v z = 0 := fun z hz ↦ by
          rw [hCA z hz, hlam0, zero_mul]
        have hD0 : ∀ z ∈ Ω, Complex.planarWirtingerDerivBar v z = 0 := fun z hz ↦ by
          have hDz := hDB z hz
          rw [hlam0, map_zero, neg_zero, zero_mul] at hDz
          simpa using hDz
        exact hv_nc ((eqOn_const_iff_wirtinger_eq_zero hΩ_open hΩ_conn hv).mpr ⟨hC0, hD0⟩)
      let α : ℂ := Complex.I * lam
      have hα_ne : α ≠ 0 := mul_ne_zero Complex.I_ne_zero hlam_ne
      let u_tilde : ℂ → ℂ := fun z ↦ α⁻¹ * v z
      have hI_inv : Complex.I * α⁻¹ = lam⁻¹ := by
        dsimp only [α]
        rw [mul_inv_rev, mul_comm lam⁻¹ Complex.I⁻¹, ← mul_assoc,
          mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
      have hu_tilde_harm : InnerProductSpace.HarmonicOnNhd u_tilde Ω :=
        harmonicOnNhd_const_mul_complex hv α⁻¹
      refine ⟨u_tilde, ?_, α, 0, fun z _ ↦ ?_⟩
      · rw [isNormalizedComplexHarmonicConjugateOn_iff]
        refine ⟨hu_tilde_harm, ?_, ?_⟩
        · let P : ℂ → ℂ := fun z ↦ u z + lam⁻¹ * v z
          have hP_eq : (fun z ↦ u z + Complex.I * u_tilde z) = P := by
            ext z
            dsimp only [P, u_tilde]
            rw [← mul_assoc, hI_inv]
          rw [hP_eq]
          have hP_harm : InnerProductSpace.HarmonicOnNhd P Ω :=
            hu.add (harmonicOnNhd_const_mul_complex hv lam⁻¹)
          rw [differentiableOn_iff_planarWirtingerDerivBar_eq_zero hΩ_open hP_harm]
          intro z hz
          have hu_r : DifferentiableAt ℝ u z := (hu z hz).1.differentiableAt two_ne_zero
          have hv_r : DifferentiableAt ℝ v z := (hv z hz).1.differentiableAt two_ne_zero
          have hsc_r : DifferentiableAt ℝ (fun w ↦ lam⁻¹ * v w) z :=
            (ContinuousLinearMap.lsmul ℝ ℂ lam⁻¹).differentiableAt.comp z hv_r
          change Complex.planarWirtingerDerivBar (fun w ↦ u w + lam⁻¹ * v w) z = 0
          rw [Complex.planarWirtingerDerivBar_add hu_r hsc_r,
            planarWirtingerDerivBar_const_mul _ hv_r]
          have hbar_v : Complex.planarWirtingerDerivBar v z =
              -lam * Complex.planarWirtingerDerivBar u z := by
            have hconj := congrArg (starRingEnd ℂ) (hDB z hz)
            simpa only [D, B, map_mul, map_neg, conj_conj] using hconj
          rw [hbar_v, ← mul_assoc, mul_neg, inv_mul_cancel₀ hlam_ne]
          ring
        · let Q : ℂ → ℂ := fun z ↦ u z + (-lam⁻¹) * v z
          have hQ_eq : (fun z ↦ starRingEnd ℂ (u z - Complex.I * u_tilde z)) =
              fun z ↦ starRingEnd ℂ (Q z) := by
            ext z
            dsimp only [Q, u_tilde]
            rw [← mul_assoc, hI_inv]
            ring_nf
          rw [hQ_eq]
          have hQ_harm : InnerProductSpace.HarmonicOnNhd Q Ω :=
            hu.add (harmonicOnNhd_const_mul_complex hv (-lam⁻¹))
          rw [differentiableOn_conj_iff_planarWirtingerDeriv_eq_zero hΩ_open hQ_harm]
          intro z hz
          have hu_r : DifferentiableAt ℝ u z := (hu z hz).1.differentiableAt two_ne_zero
          have hv_r : DifferentiableAt ℝ v z := (hv z hz).1.differentiableAt two_ne_zero
          have hsc_r : DifferentiableAt ℝ (fun w ↦ (-lam⁻¹) * v w) z :=
            (ContinuousLinearMap.lsmul ℝ ℂ (-lam⁻¹)).differentiableAt.comp z hv_r
          change Complex.planarWirtingerDeriv (fun w ↦ u w + (-lam⁻¹) * v w) z = 0
          rw [Complex.planarWirtingerDeriv_add hu_r hsc_r,
            planarWirtingerDeriv_const_mul _ hv_r,
            hCA z hz, ← mul_assoc, neg_mul, inv_mul_cancel₀ hlam_ne, neg_one_mul, add_neg_cancel]
      · dsimp only [u_tilde]
        rw [add_zero, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]

/-- Converse of Mortini's harmonic product theorem: on an open set `Ω`, if `u : ℂ → ℂ` is harmonic
and `u_tilde` is a normalized $\mathbb{C}$-harmonic conjugate of `u` on `Ω`, then for any
`α, β : ℂ`, both `z ↦ α * u_tilde z + β` and `z ↦ u z * (α * u_tilde z + β)` are harmonic on
neighborhoods of `Ω`. -/
theorem harmonicOnNhd_and_mul_of_isNormalizedComplexHarmonicConjugateOn {u u_tilde : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_tilde : IsNormalizedComplexHarmonicConjugateOn u_tilde u Ω) (α β : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ α * u_tilde z + β) Ω ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ u z * (α * u_tilde z + β)) Ω := by
  rw [isNormalizedComplexHarmonicConjugateOn_iff] at hu_tilde
  obtain ⟨hv_harm, hP_holo, hQ_holo⟩ := hu_tilde
  have hv_aff : InnerProductSpace.HarmonicOnNhd (fun z ↦ α * u_tilde z + β) Ω :=
    (harmonicOnNhd_const_mul_complex hv_harm α).add (harmonicOnNhd_const β)
  let P : ℂ → ℂ := fun z ↦ u z + Complex.I * u_tilde z
  let Q : ℂ → ℂ := fun z ↦ starRingEnd ℂ (u z - Complex.I * u_tilde z)
  have hP_an : AnalyticOnNhd ℂ P Ω := hP_holo.analyticOnNhd hΩ_open
  have hQ_an : AnalyticOnNhd ℂ Q Ω := hQ_holo.analyticOnNhd hΩ_open
  have hu_mul_tilde : (fun z ↦ u z * u_tilde z) =
      fun z ↦ ((4 * Complex.I)⁻¹ * P z ^ 2) +
        starRingEnd ℂ ((4 * Complex.I)⁻¹ * Q z ^ 2) := by
    ext z
    dsimp only [P, Q]
    rw [map_mul, map_inv₀, map_mul, map_ofNat, conj_I, map_pow, conj_conj]
    have h4I : (4 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have h4negI : ((4 : ℂ) * -Complex.I)⁻¹ = -((4 * Complex.I)⁻¹) := by
      rw [mul_neg, inv_neg]
    rw [h4negI]
    have hdiff : (u z + Complex.I * u_tilde z) ^ 2 - (u z - Complex.I * u_tilde z) ^ 2 =
        (4 * Complex.I) * (u z * u_tilde z) := by ring
    calc
      u z * u_tilde z = (4 * Complex.I)⁻¹ * ((4 * Complex.I) * (u z * u_tilde z)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h4I, one_mul]
      _ = (4 * Complex.I)⁻¹ *
            ((u z + Complex.I * u_tilde z) ^ 2 - (u z - Complex.I * u_tilde z) ^ 2) := by
        rw [hdiff]
      _ = (4 * Complex.I)⁻¹ * (u z + Complex.I * u_tilde z) ^ 2 +
            -((4 * Complex.I)⁻¹) * (u z - Complex.I * u_tilde z) ^ 2 := by ring
  have hprod_base : InnerProductSpace.HarmonicOnNhd (fun z ↦ u z * u_tilde z) Ω := by
    rw [hu_mul_tilde]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      (analyticOnNhd_const.mul (hP_an.pow 2))
      (analyticOnNhd_const.mul (hQ_an.pow 2))
  have hprod_eq : (fun z ↦ u z * (α * u_tilde z + β)) =
      (fun z ↦ α * (u z * u_tilde z)) + (fun z ↦ β * u z) := by
    ext z
    simp only [Pi.add_apply]
    ring
  refine ⟨hv_aff, ?_⟩
  rw [hprod_eq]
  exact (harmonicOnNhd_const_mul_complex hprod_base α).add (harmonicOnNhd_const_mul_complex hu β)

/-! ### Section 3: Harmonic squares (real and complex decomposed) -/

/-- The square `z ↦ u z ^ 2` of a real-valued harmonic function `u : ℂ → ℝ` on an open connected
domain `Ω` is harmonic on `Ω` if and only if `u` is constant on `Ω`. -/
theorem harmonicOnNhd_sq_real_iff {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ u z ^ 2) Ω ↔
      ∃ c : ℝ, Set.EqOn u (fun _ ↦ c) Ω := by
  constructor
  · intro husq
    let uc : ℂ → ℂ := fun z ↦ (u z : ℂ)
    have huc : InnerProductSpace.HarmonicOnNhd uc Ω := hu.comp_CLM Complex.ofRealCLM
    have huc_sq : InnerProductSpace.HarmonicOnNhd (fun z ↦ uc z * uc z) Ω := by
      have hcomp : (fun z ↦ uc z * uc z) = Complex.ofRealCLM ∘ (fun z ↦ u z ^ 2) := by
        ext z
        simp [uc, sq]
      rw [hcomp]
      exact husq.comp_CLM Complex.ofRealCLM
    have hwirt := (harmonicOnNhd_mul_iff_wirtinger hΩ_open huc huc).mp huc_sq
    have hdz0 : ∀ z ∈ Ω, Complex.planarWirtingerDeriv uc z = 0 := fun z hz ↦ by
      have hz_eq := hwirt z hz
      have hbar := planarWirtingerDerivBar_ofReal_comp ((huc z hz).1.differentiableAt two_ne_zero)
      rw [hbar] at hz_eq
      have htwo : 2 * (Complex.planarWirtingerDeriv uc z *
          starRingEnd ℂ (Complex.planarWirtingerDeriv uc z)) = 0 := by linear_combination hz_eq
      have hprod : Complex.planarWirtingerDeriv uc z *
          starRingEnd ℂ (Complex.planarWirtingerDeriv uc z) = 0 :=
        (mul_eq_zero.mp htwo).resolve_left two_ne_zero
      rcases mul_eq_zero.mp hprod with h0 | hconj0
      · exact h0
      · simpa using hconj0
    have hdzbar0 : ∀ z ∈ Ω, Complex.planarWirtingerDerivBar uc z = 0 := fun z hz ↦ by
      rw [planarWirtingerDerivBar_ofReal_comp ((huc z hz).1.differentiableAt two_ne_zero),
        hdz0 z hz, map_zero]
    obtain ⟨c, hc⟩ := (eqOn_const_iff_wirtinger_eq_zero hΩ_open hΩ_conn huc).mpr ⟨hdz0, hdzbar0⟩
    refine ⟨c.re, fun z hz ↦ ?_⟩
    simpa [uc] using congrArg Complex.re (hc hz)
  · rintro ⟨c, hc⟩ x hx
    have hev : (fun z ↦ u z ^ 2) =ᶠ[𝓝 x] fun _ ↦ c ^ 2 :=
      Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) fun z hz ↦ by simp [hc hz]
    exact (harmonicAt_congr_nhds hev).mpr (harmonicAt_const (c ^ 2))

/-- For functions `h, g, H, G : ℂ → ℂ` complex-analytic on neighborhoods of `Ω`, the product
`(h + conj g) * (H + conj G)` is harmonic on neighborhoods of `Ω` if and only if the mixed
cross-term `harmonicCrossTerm h g H G` is harmonic on neighborhoods of `Ω`. -/
theorem harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm {h g H G : ℂ → ℂ} {Ω : Set ℂ}
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hH : AnalyticOnNhd ℂ H Ω) (hG : AnalyticOnNhd ℂ G Ω) :
    InnerProductSpace.HarmonicOnNhd
      (fun z ↦ (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z))) Ω ↔
      InnerProductSpace.HarmonicOnNhd (harmonicCrossTerm h g H G) Ω := by
  have hdiag : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ h z * H z + starRingEnd ℂ (g z * G z)) Ω :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd (hh.mul hH) (hg.mul hG)
  have hexp : (fun z ↦ (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z))) =
      (fun z ↦ h z * H z + starRingEnd ℂ (g z * G z)) + harmonicCrossTerm h g H G := by
    ext z
    exact mul_add_conj_eq_add_harmonicCrossTerm h g H G z
  rw [hexp]
  constructor
  · intro hsum
    have hsub := hsum.sub hdiag
    have hcancel : (fun z ↦ h z * H z + starRingEnd ℂ (g z * G z)) + harmonicCrossTerm h g H G -
        (fun z ↦ h z * H z + starRingEnd ℂ (g z * G z)) = harmonicCrossTerm h g H G := by
      ext z
      simp [Pi.add_apply, Pi.sub_apply]
    rwa [hcancel] at hsub
  · exact fun hcross ↦ hdiag.add hcross

/-- For `h, g : ℂ → ℂ` complex-analytic on neighborhoods of an open connected set `Ω`, the square
`z ↦ (h z + conj (g z)) ^ 2` is harmonic on neighborhoods of `Ω` if and only if either `h` is
constant on `Ω` or `g` is constant on `Ω`. -/
theorem harmonicOnNhd_sq_add_conj_iff {h g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (h z + starRingEnd ℂ (g z)) ^ 2) Ω ↔
      (∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω) ∨ (∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω) := by
  have hsq : (fun z ↦ (h z + starRingEnd ℂ (g z)) ^ 2) =
      fun z ↦ (h z + starRingEnd ℂ (g z)) * (h z + starRingEnd ℂ (g z)) := by
    ext z
    ring
  rw [hsq, harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm hh hg hh hg,
    harmonicOnNhd_harmonicCrossTerm_iff hΩ_open hh hg hh hg,
    eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hh,
    eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hg]
  constructor
  · intro hall
    have hprod : ∀ z ∈ Ω, deriv h z * deriv g z = 0 := fun z hz ↦ by
      have htwo : 2 * (deriv h z * starRingEnd ℂ (deriv g z)) = 0 := by
        linear_combination hall z hz
      have hmul : deriv h z * starRingEnd ℂ (deriv g z) = 0 :=
        (mul_eq_zero.mp htwo).resolve_left two_ne_zero
      rcases mul_eq_zero.mp hmul with hh0 | hg0
      · simp [hh0]
      · have hg0' : deriv g z = 0 := by simpa using hg0
        simp [hg0']
    exact (analyticOnNhd_deriv hh).eq_zero_or_eq_zero_of_mul_eq_zero
      (analyticOnNhd_deriv hg) hprod hΩ_conn.isPreconnected
  · rintro (hh0 | hg0) z hz
    · simp [hh0 z hz]
    · simp [hg0 z hz]

/-! ### Section 4: Decomposed harmonic products, counterexamples, and sharp characterization -/

/-- Sufficiency of a constant mixed cross-term: if `Ω` is open, `h, g, H, G` are complex-analytic on
neighborhoods of `Ω`, and `harmonicCrossTerm h g H G` is constant on `Ω`, then the product
`(h + conj g) * (H + conj G)` is harmonic on neighborhoods of `Ω`. -/
theorem harmonicOnNhd_mul_add_conj_of_harmonicCrossTerm_const {h g H G : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hH : AnalyticOnNhd ℂ H Ω) (hG : AnalyticOnNhd ℂ G Ω)
    (hconst : ∃ c : ℂ, Set.EqOn (harmonicCrossTerm h g H G) (fun _ ↦ c) Ω) :
    InnerProductSpace.HarmonicOnNhd
      (fun z ↦ (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z))) Ω := by
  rw [harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm hh hg hH hG]
  obtain ⟨c, hc⟩ := hconst
  intro x hx
  have hev : harmonicCrossTerm h g H G =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) fun z hz ↦ hc hz
  exact (harmonicAt_congr_nhds hev).mpr (harmonicAt_const c)

private lemma zero_mem_unitBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_self one_pos

private lemma half_mem_unitBall : ((1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  norm_num

private lemma half_I_mem_unitBall : ((1 / 2 : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one]
  norm_num

private lemma quarter_one_add_I_mem_unitBall :
    ((1 + Complex.I) / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div]
  have h1 : ‖(1 : ℂ) + Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
  rw [norm_one, Complex.norm_I] at h1
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  linarith

private lemma not_exists_eqOn_const_of_ne {f : ℂ → ℂ} {Ω : Set ℂ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) (hne : f z₁ ≠ f z₂) :
    ¬ ∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω :=
  fun ⟨_, hc⟩ ↦ hne ((hc hz₁).trans (hc hz₂).symm)

/-- Unit-disk counterexample showing that harmonicity of `(h + conj g) * (H + conj G)` with
non-constant analytic components and non-constant factors does not force
`harmonicCrossTerm h g H G` to be constant: for `h = g = id`, `H z = z + 1`, and `G z = -z` on
`Metric.ball (0 : ℂ) 1`, all components, both factors, and their product are non-constant and the
product is harmonic, whereas `harmonicCrossTerm h g H G z = conj z` is non-constant on
`Metric.ball (0 : ℂ) 1`. -/
theorem counterexample_thm32_crossTerm_not_const :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let h : ℂ → ℂ := id
    let g : ℂ → ℂ := id
    let H : ℂ → ℂ := fun z ↦ z + 1
    let G : ℂ → ℂ := fun z ↦ -z
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    let F : ℂ → ℂ := fun z ↦ H z + starRingEnd ℂ (G z)
    AnalyticOnNhd ℂ h Ω ∧ AnalyticOnNhd ℂ g Ω ∧ AnalyticOnNhd ℂ H Ω ∧ AnalyticOnNhd ℂ G Ω ∧
      (¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn H (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn G (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn (fun z ↦ f z * F z) (fun _ ↦ c) Ω) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ (h z + starRingEnd ℂ (g z)) *
        (H z + starRingEnd ℂ (G z))) Ω ∧
      ¬ ∃ c : ℂ, Set.EqOn (harmonicCrossTerm h g H G) (fun _ ↦ c) Ω := by
  dsimp only
  have hh : AnalyticOnNhd ℂ (id : ℂ → ℂ) (Metric.ball 0 1) := analyticOnNhd_id
  have hH : AnalyticOnNhd ℂ (fun z : ℂ ↦ z + 1) (Metric.ball 0 1) :=
    analyticOnNhd_id.add analyticOnNhd_const
  have hG : AnalyticOnNhd ℂ (fun z : ℂ ↦ -z) (Metric.ball 0 1) := analyticOnNhd_id.neg
  have hid_nc : ¬ ∃ c : ℂ, Set.EqOn (id : ℂ → ℂ) (fun _ ↦ c) (Metric.ball 0 1) :=
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num)
  refine ⟨hh, hh, hH, hG, hid_nc, hid_nc,
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall
      (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_I_mem_unitBall
      (by intro h; have := congrArg Complex.im h; simp at this; norm_num at this),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall
      (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this),
    ?_,
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall
      (by
        intro h
        have := congrArg Complex.re h
        simp [harmonicCrossTerm_apply] at this
        norm_num at this)⟩
  rw [harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm hh hh hH hG,
    harmonicOnNhd_harmonicCrossTerm_iff isOpen_ball hh hh hH hG]
  intro z _
  have hdH : deriv (fun w : ℂ ↦ w + 1) z = 1 := ((hasDerivAt_id z).add_const (1 : ℂ)).deriv
  have hdG : deriv (fun w : ℂ ↦ -w) z = -1 := (hasDerivAt_id z).neg.deriv
  rw [deriv_id, hdH, hdG]
  simp

/-- Unit-disk counterexample showing that even when `harmonicCrossTerm h g H G` vanishes identically
on `Metric.ball (0 : ℂ) 1`, a non-constant harmonic partner `F = H + conj G` need not have the
real-scalar form `(α : ℂ) * h - (α : ℂ) * conj g` with `α : ℝ`: taking `h = g = id` and
`H z = G z = I * z` yields `harmonicCrossTerm h g H G = 0` and non-constant harmonic `f, F, f * F`,
yet `F` corresponds to the purely imaginary scalar `α = I`. -/
theorem counterexample_thm32_not_real_scalar :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let h : ℂ → ℂ := id
    let g : ℂ → ℂ := id
    let H : ℂ → ℂ := fun z ↦ Complex.I * z
    let G : ℂ → ℂ := fun z ↦ Complex.I * z
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    let F : ℂ → ℂ := fun z ↦ H z + starRingEnd ℂ (G z)
    AnalyticOnNhd ℂ h Ω ∧ AnalyticOnNhd ℂ g Ω ∧ AnalyticOnNhd ℂ H Ω ∧ AnalyticOnNhd ℂ G Ω ∧
      (¬ ∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn (fun z ↦ f z * F z) (fun _ ↦ c) Ω) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) Ω ∧
      (∀ z ∈ Ω, harmonicCrossTerm h g H G z = 0) ∧
      ¬ ∃ α : ℝ, ∀ z ∈ Ω, H z + starRingEnd ℂ (G z) =
        (α : ℂ) * h z - (α : ℂ) * starRingEnd ℂ (g z) := by
  dsimp only
  have hh : AnalyticOnNhd ℂ (id : ℂ → ℂ) (Metric.ball 0 1) := analyticOnNhd_id
  have hH : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.I * z) (Metric.ball 0 1) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hcross : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      harmonicCrossTerm id id (fun z ↦ Complex.I * z) (fun z ↦ Complex.I * z) z = 0 := by
    intro z _
    rw [harmonicCrossTerm_apply, id_eq, map_mul, conj_I]
    ring
  refine ⟨hh, hh, hH, hH,
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall
      (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_I_mem_unitBall
      (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this),
    not_exists_eqOn_const_of_ne zero_mem_unitBall quarter_one_add_I_mem_unitBall
      (by intro h; have := congrArg Complex.re h; simp [map_ofNat] at this; norm_num at this),
    harmonicOnNhd_mul_add_conj_of_harmonicCrossTerm_const isOpen_ball hh hh hH hH ⟨0, hcross⟩,
    hcross, ?_⟩
  rintro ⟨α, hα⟩
  have hre := congrArg Complex.re (hα ((1 / 2 : ℂ) * Complex.I) half_I_mem_unitBall)
  simp at hre

/-- Difference-of-squares expansion for a harmonic product partner with additive constant: if
`H z + conj (G z) = α * (h z - conj (g z)) + β`, then
`(h z + conj (g z)) * (H z + conj (G z)) = α * (h z ^ 2 - conj (g z) ^ 2) + β * (h z + conj (g z))`.
-/
theorem mul_partner_eq_diff_sq_add {h g H G : ℂ → ℂ} {α β z : ℂ}
    (hF : H z + starRingEnd ℂ (G z) = α * (h z - starRingEnd ℂ (g z)) + β) :
    (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z)) =
      α * (h z ^ 2 - starRingEnd ℂ (g z) ^ 2) + β * (h z + starRingEnd ℂ (g z)) := by
  rw [hF]
  ring

/-- Homogeneous difference-of-squares specialization (`β = 0`): if
`H z + conj (G z) = α * (h z - conj (g z))`, then
`(h z + conj (g z)) * (H z + conj (G z)) = α * (h z ^ 2 - conj (g z) ^ 2)`. -/
theorem mul_partner_eq_diff_sq {h g H G : ℂ → ℂ} {α z : ℂ}
    (hF : H z + starRingEnd ℂ (G z) = α * (h z - starRingEnd ℂ (g z))) :
    (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z)) =
      α * (h z ^ 2 - starRingEnd ℂ (g z) ^ 2) := by
  rw [hF]
  ring

/-- General harmonic partner characterization on an open connected domain `Ω`: when `h, g : ℂ → ℂ`
are complex-analytic and non-constant on `Ω` and `F : ℂ → ℂ` is harmonic on neighborhoods of `Ω`,
the product `z ↦ (h z + conj (g z)) * F z` is harmonic on neighborhoods of `Ω` if and only if
there exist complex constants `α, β : ℂ` such that `F z = α * (h z - conj (g z)) + β` for all
`z ∈ Ω`. -/
theorem harmonicOnNhd_mul_nonconst_iff_partner {h g F : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hF : InnerProductSpace.HarmonicOnNhd F Ω)
    (hh_nc : ¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω)
    (hg_nc : ¬ ∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (h z + starRingEnd ℂ (g z)) * F z) Ω ↔
      ∃ α β : ℂ, ∀ z ∈ Ω, F z = α * (h z - starRingEnd ℂ (g z)) + β := by
  have hf_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + starRingEnd ℂ (g z)) Ω :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  constructor
  · intro hprod
    have hwirt := (harmonicOnNhd_mul_iff_wirtinger hΩ_open hf_harm hF).mp hprod
    obtain ⟨hC_an, hD_an⟩ := analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd hΩ_open hF
    have hdh_an : AnalyticOnNhd ℂ (deriv h) Ω := analyticOnNhd_deriv hh
    have hdg_an : AnalyticOnNhd ℂ (deriv g) Ω := analyticOnNhd_deriv hg
    have hdh_nz : ¬ ∀ z ∈ Ω, deriv h z = 0 := fun h0 ↦
      hh_nc ((eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hh).mpr h0)
    have hdg_nz : ¬ ∀ z ∈ Ω, deriv g z = 0 := fun h0 ↦
      hg_nc ((eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hg).mpr h0)
    have hrel : ∀ z ∈ Ω,
        deriv h z * starRingEnd ℂ (starRingEnd ℂ (Complex.planarWirtingerDerivBar F z)) +
          Complex.planarWirtingerDeriv F z * starRingEnd ℂ (deriv g z) = 0 := fun z hz ↦ by
      have hz_eq := hwirt z hz
      rw [Complex.planarWirtingerDeriv_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt,
        Complex.planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt] at hz_eq
      simp only [conj_conj]
      linear_combination hz_eq
    obtain ⟨α, hC_eq, hD_eq⟩ := exists_scalar_of_mul_conj_add_eq_zero hΩ_open hΩ_conn
      hdh_an hdg_an hC_an hD_an hdh_nz hdg_nz hrel
    let K : ℂ → ℂ := fun z ↦ α * h z + starRingEnd ℂ (-starRingEnd ℂ α * g z)
    have hK_eq : K = fun z ↦ α * (h z - starRingEnd ℂ (g z)) := by
      ext z
      simp only [K, map_mul, map_neg, conj_conj]
      ring
    have hK_harm : InnerProductSpace.HarmonicOnNhd K Ω :=
      Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
        (analyticOnNhd_const.mul hh) (analyticOnNhd_const.mul hg)
    let W : ℂ → ℂ := fun z ↦ F z - K z
    have hW_harm : InnerProductSpace.HarmonicOnNhd W Ω := hF.sub hK_harm
    have hsub : W = fun w ↦ F w + -K w := by ext w; exact sub_eq_add_neg _ _
    have hnegK : (fun w ↦ -K w) =
        fun w ↦ (-α * h w) + starRingEnd ℂ (starRingEnd ℂ α * g w) := by
      ext w
      simp only [K, map_mul, map_neg, conj_conj]
      ring
    have hW_dz : ∀ z ∈ Ω, Complex.planarWirtingerDeriv W z = 0 := fun z hz ↦ by
      have hF_r : DifferentiableAt ℝ F z := (hF z hz).1.differentiableAt two_ne_zero
      have hK_r : DifferentiableAt ℝ (fun w ↦ -K w) z :=
        ((hK_harm z hz).1.differentiableAt two_ne_zero).neg
      have hd1 : deriv (fun w ↦ -α * h w) z = -α * deriv h z :=
        ((hh z hz).differentiableAt.hasDerivAt.const_mul (-α)).deriv
      rw [hsub, Complex.planarWirtingerDeriv_add hF_r hK_r, hnegK,
        Complex.planarWirtingerDeriv_add_conj
          ((hh z hz).differentiableAt.const_mul (-α))
          ((hg z hz).differentiableAt.const_mul (starRingEnd ℂ α)),
        hd1, hC_eq z hz]
      ring
    have hW_dzbar : ∀ z ∈ Ω, Complex.planarWirtingerDerivBar W z = 0 := fun z hz ↦ by
      have hF_r : DifferentiableAt ℝ F z := (hF z hz).1.differentiableAt two_ne_zero
      have hK_r : DifferentiableAt ℝ (fun w ↦ -K w) z :=
        ((hK_harm z hz).1.differentiableAt two_ne_zero).neg
      have hd2 : deriv (fun w ↦ starRingEnd ℂ α * g w) z = starRingEnd ℂ α * deriv g z :=
        ((hg z hz).differentiableAt.hasDerivAt.const_mul (starRingEnd ℂ α)).deriv
      have hbarF : Complex.planarWirtingerDerivBar F z = -α * starRingEnd ℂ (deriv g z) := by
        have hconj := congrArg (starRingEnd ℂ) (hD_eq z hz)
        simpa only [map_mul, map_neg, conj_conj] using hconj
      rw [hsub, Complex.planarWirtingerDerivBar_add hF_r hK_r, hnegK,
        Complex.planarWirtingerDerivBar_add_conj
          ((hh z hz).differentiableAt.const_mul (-α))
          ((hg z hz).differentiableAt.const_mul (starRingEnd ℂ α)),
        hd2, map_mul, conj_conj, hbarF]
      ring
    obtain ⟨β, hβ⟩ := (eqOn_const_iff_wirtinger_eq_zero hΩ_open hΩ_conn hW_harm).mpr
      ⟨hW_dz, hW_dzbar⟩
    refine ⟨α, β, fun z hz ↦ ?_⟩
    linear_combination hβ hz + congrFun hK_eq z
  · rintro ⟨α, β, hF_eq⟩
    let P : ℂ → ℂ := fun z ↦ α * h z ^ 2 + β * h z
    let Q : ℂ → ℂ := fun z ↦ -starRingEnd ℂ α * g z ^ 2 + starRingEnd ℂ β * g z
    have hPQ_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ P z + starRingEnd ℂ (Q z)) Ω :=
      Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
        ((analyticOnNhd_const.mul (hh.pow 2)).add (analyticOnNhd_const.mul hh))
        ((analyticOnNhd_const.mul (hg.pow 2)).add (analyticOnNhd_const.mul hg))
    intro x hx
    have hev : (fun z ↦ (h z + starRingEnd ℂ (g z)) * F z) =ᶠ[𝓝 x]
        fun z ↦ P z + starRingEnd ℂ (Q z) := by
      filter_upwards [hΩ_open.mem_nhds hx] with z hz
      rw [hF_eq z hz]
      dsimp only [P, Q]
      simp only [map_add, map_mul, map_neg, map_pow, conj_conj]
      ring
    exact (harmonicAt_congr_nhds hev).mpr (hPQ_harm x hx)

/-- Sharp characterization of decomposed harmonic products on an open connected domain `Ω`: when
`h, g, H, G : ℂ → ℂ` are complex-analytic on neighborhoods of `Ω` and neither `h` nor `g` is
constant on `Ω`, the product `(h + conj g) * (H + conj G)` is harmonic on neighborhoods of `Ω` if
and only if `H z + conj (G z) = α * (h z - conj (g z)) + β` on `Ω` for some complex constants
`α, β : ℂ`. -/
theorem harmonicOnNhd_mul_add_conj_nonconst_iff {h g H G : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hH : AnalyticOnNhd ℂ H Ω) (hG : AnalyticOnNhd ℂ G Ω)
    (hh_nc : ¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω)
    (hg_nc : ¬ ∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω) :
    InnerProductSpace.HarmonicOnNhd
      (fun z ↦ (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z))) Ω ↔
      ∃ α β : ℂ, ∀ z ∈ Ω, H z + starRingEnd ℂ (G z) = α * (h z - starRingEnd ℂ (g z)) + β :=
  harmonicOnNhd_mul_nonconst_iff_partner hΩ_open hΩ_conn hh hg
    (Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hH hG) hh_nc hg_nc

/-! ### Section 5: Dilatation, Jacobian, local univalence, and harmonic quotient properties -/

private lemma partner_eq_add_conj (h g : ℂ → ℂ) (α β : ℂ) :
    (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) =
      fun w ↦ (α * h w + β) + starRingEnd ℂ (-starRingEnd ℂ α * g w) := by
  ext w
  simp only [map_mul, map_neg, conj_conj]
  ring

/-- For any nonzero real constant `α : ℝ` and functions `h, g` complex-differentiable at `z`, the
second dilatation of the scaled partner `((α : ℂ) * h, -(α : ℂ) * g)` equals
`-secondDilatation h g z`. -/
theorem secondDilatation_real_partner_eq_neg {h g : ℂ → ℂ} {z : ℂ} {α : ℝ}
    (hα : α ≠ 0) (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    secondDilatation (fun w ↦ (α : ℂ) * h w) (fun w ↦ -(α : ℂ) * g w) z =
      -secondDilatation h g z := by
  have hdH : deriv (fun w ↦ (α : ℂ) * h w) z = (α : ℂ) * deriv h z :=
    (hh.hasDerivAt.const_mul (α : ℂ)).deriv
  have hdG : deriv (fun w ↦ -(α : ℂ) * g w) z = (α : ℂ) * (-deriv g z) := by
    linear_combination (hg.hasDerivAt.const_mul (-(α : ℂ))).deriv
  rw [secondDilatation_apply, secondDilatation_apply, hdH, hdG,
    mul_div_mul_left (-deriv g z) (deriv h z) (ofReal_ne_zero.mpr hα), neg_div]

/-- Intrinsic dilatation version for nonzero real scalars `α : ℝ`: at any point `z` where `h` and
`g` are complex-differentiable, the intrinsic dilatation of `(α : ℂ) * h - (α : ℂ) * conj g` is the
negative of the intrinsic dilatation of `h + conj g`. -/
theorem intrinsicDilatation_real_partner_eq_neg {h g : ℂ → ℂ} {z : ℂ} {α : ℝ}
    (hα : α ≠ 0) (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    intrinsicDilatation (fun w ↦ (α : ℂ) * h w - (α : ℂ) * starRingEnd ℂ (g w)) z =
      -intrinsicDilatation (fun w ↦ h w + starRingEnd ℂ (g w)) z := by
  have hpartner : (fun w ↦ (α : ℂ) * h w - (α : ℂ) * starRingEnd ℂ (g w)) =
      fun w ↦ ((α : ℂ) * h w) + starRingEnd ℂ (-(α : ℂ) * g w) := by
    ext w
    simp only [map_mul, map_neg, conj_ofReal]
    ring
  rw [hpartner,
    intrinsicDilatation_add_conj (hh.const_mul (α : ℂ)) (hg.const_mul (-(α : ℂ))),
    intrinsicDilatation_add_conj hh hg]
  exact secondDilatation_real_partner_eq_neg hα hh hg

/-- Unit-disk counterexample showing that non-constant harmonic functions `f, F` with non-constant
harmonic product `f * F` need not satisfy `intrinsicDilatation f = -intrinsicDilatation F`: for
`f z = z + conj z` and `F z = I * (z - conj z)` on `Metric.ball (0 : ℂ) 1`, both factors and their
product are non-constant harmonic, yet `intrinsicDilatation F 0 + intrinsicDilatation f 0 = 2 ≠ 0`
and `intrinsicDilatation f 0 ≠ -intrinsicDilatation F 0`. -/
theorem counterexample_obs1_obs2_dilatation :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let f : ℂ → ℂ := fun z ↦ z + starRingEnd ℂ z
    let F : ℂ → ℂ := fun z ↦ Complex.I * (z - starRingEnd ℂ z)
    InnerProductSpace.HarmonicOnNhd f Ω ∧
      InnerProductSpace.HarmonicOnNhd F Ω ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) Ω ∧
      (¬ ∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn (fun z ↦ f z * F z) (fun _ ↦ c) Ω) ∧
      intrinsicDilatation F 0 + intrinsicDilatation f 0 = 2 ∧
      intrinsicDilatation f 0 ≠ -intrinsicDilatation F 0 := by
  dsimp only
  obtain ⟨_, _, _, _, hf_nc, hF_nc_aux, hprod_nc_aux, hprod_harm_aux, _, _⟩ :=
    counterexample_thm32_not_real_scalar
  have hF_eq : (fun z : ℂ ↦ Complex.I * (z - starRingEnd ℂ z)) =
      fun z ↦ Complex.I * z + starRingEnd ℂ (Complex.I * z) := by
    ext z
    rw [map_mul, conj_I]
    ring
  have hf_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ z + starRingEnd ℂ z)
      (Metric.ball 0 1) :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd analyticOnNhd_id analyticOnNhd_id
  have hF_harm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ Complex.I * (z - starRingEnd ℂ z)) (Metric.ball 0 1) := by
    rw [hF_eq]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      (analyticOnNhd_const.mul analyticOnNhd_id)
      (analyticOnNhd_const.mul analyticOnNhd_id)
  have hprod_eq : (fun z ↦ (z + starRingEnd ℂ z) * (Complex.I * (z - starRingEnd ℂ z))) =
      fun z ↦ (z + starRingEnd ℂ z) * (Complex.I * z + starRingEnd ℂ (Complex.I * z)) := by
    ext z
    rw [congrFun hF_eq z]
  have hid0 : DifferentiableAt ℂ (fun w : ℂ ↦ w) 0 := differentiableAt_id
  have hIid0 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.I * w) 0 := hid0.const_mul Complex.I
  have hd0 : HasDerivAt (fun w : ℂ ↦ w) 1 0 := hasDerivAt_id (0 : ℂ)
  have hd_f : intrinsicDilatation (fun z ↦ z + starRingEnd ℂ z) 0 = 1 := by
    rw [intrinsicDilatation_add_conj hid0 hid0, secondDilatation_apply, hd0.deriv, div_one]
  have hd_F : intrinsicDilatation (fun z ↦ Complex.I * (z - starRingEnd ℂ z)) 0 = 1 := by
    have hdI0 : deriv (fun w : ℂ ↦ Complex.I * w) 0 = Complex.I * 1 :=
      (hd0.const_mul Complex.I).deriv
    rw [hF_eq, intrinsicDilatation_add_conj hIid0 hIid0, secondDilatation_apply, hdI0, mul_one,
      div_self Complex.I_ne_zero]
  refine ⟨hf_harm, hF_harm, ?_, hf_nc, ?_, ?_, ?_, ?_⟩
  · rwa [hprod_eq]
  · rwa [hF_eq]
  · rwa [hprod_eq]
  · rw [hd_F, hd_f]
    norm_num
  · rw [hd_f, hd_F]
    norm_num

/-- Exact intrinsic dilatation formula for any complex partner `w ↦ α * (h w - conj (g w)) + β` at
a point `z` where `h` and `g` are complex-differentiable: its intrinsic dilatation equals
`-(conj α / α) * secondDilatation h g z`. -/
theorem intrinsicDilatation_partner_eq {h g : ℂ → ℂ} {z α β : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    intrinsicDilatation (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z =
      -(starRingEnd ℂ α / α) * secondDilatation h g z := by
  have hH_diff : DifferentiableAt ℂ (fun w ↦ α * h w + β) z := (hh.const_mul α).add_const β
  have hG_diff : DifferentiableAt ℂ (fun w ↦ -starRingEnd ℂ α * g w) z :=
    hg.const_mul (-starRingEnd ℂ α)
  have hdH : deriv (fun w ↦ α * h w + β) z = α * deriv h z :=
    ((hh.hasDerivAt.const_mul α).add_const β).deriv
  have hdG : deriv (fun w ↦ -starRingEnd ℂ α * g w) z = -starRingEnd ℂ α * deriv g z :=
    (hg.hasDerivAt.const_mul (-starRingEnd ℂ α)).deriv
  rw [partner_eq_add_conj, intrinsicDilatation_add_conj hH_diff hG_diff,
    secondDilatation_apply, secondDilatation_apply, hdH, hdG]
  ring

/-- Phase rotation and modulus preservation of the second dilatation for any nonzero complex scalar
`α ≠ 0`: at a point `z` where `h` and `g` are complex-differentiable, the partner
`w ↦ α * (h w - conj (g w)) + β` has intrinsic dilatation `-(conj α / α) * secondDilatation h g z`
and the exact same dilatation modulus `‖secondDilatation h g z‖`. -/
theorem norm_intrinsicDilatation_partner_eq {h g : ℂ → ℂ} {z α β : ℂ}
    (hα : α ≠ 0) (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    intrinsicDilatation (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z =
      -(starRingEnd ℂ α / α) * secondDilatation h g z ∧
      ‖intrinsicDilatation (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z‖ =
        ‖secondDilatation h g z‖ := by
  have hform := intrinsicDilatation_partner_eq (α := α) (β := β) hh hg
  refine ⟨hform, ?_⟩
  rw [hform, norm_mul, norm_neg, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.mpr hα), one_mul]

/-- Contrapositive dilatation obstruction to harmonicity of products: if `Ω` is open and connected,
`h, g : ℂ → ℂ` are non-constant and complex-analytic on `Ω`, `F : ℂ → ℂ` is non-constant and
harmonic on `Ω`, and `‖intrinsicDilatation F z₀‖ ≠ ‖intrinsicDilatation (h + conj g) z₀‖` at some
`z₀ ∈ Ω`, then the product `(h + conj g) * F` is not harmonic on neighborhoods of `Ω`. -/
theorem not_harmonicOnNhd_mul_of_norm_intrinsicDilatation_ne {h g F : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hF : InnerProductSpace.HarmonicOnNhd F Ω)
    (hh_nc : ¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω)
    (hg_nc : ¬ ∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω)
    (hF_nc : ¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) Ω)
    (hne : ∃ z₀ ∈ Ω, ‖intrinsicDilatation F z₀‖ ≠
      ‖intrinsicDilatation (fun w ↦ h w + starRingEnd ℂ (g w)) z₀‖) :
    ¬ InnerProductSpace.HarmonicOnNhd (fun z ↦ (h z + starRingEnd ℂ (g z)) * F z) Ω := by
  intro hprod
  obtain ⟨α, β, hF_eq⟩ :=
    (harmonicOnNhd_mul_nonconst_iff_partner hΩ_open hΩ_conn hh hg hF hh_nc hg_nc).mp hprod
  have hα_ne : α ≠ 0 := by
    intro hα0
    refine hF_nc ⟨β, fun z hz ↦ ?_⟩
    simp [hF_eq z hz, hα0]
  obtain ⟨z₀, hz₀, hnorm_ne⟩ := hne
  have hev : F =ᶠ[𝓝 z₀] fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β :=
    Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hz₀) fun w hw ↦ hF_eq w hw
  have hd_eq : intrinsicDilatation F z₀ =
      intrinsicDilatation (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z₀ := by
    rw [intrinsicDilatation_apply, intrinsicDilatation_apply,
      hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]
  have hnorm_eq : ‖intrinsicDilatation F z₀‖ =
      ‖intrinsicDilatation (fun w ↦ h w + starRingEnd ℂ (g w)) z₀‖ := by
    rw [hd_eq,
      (norm_intrinsicDilatation_partner_eq hα_ne (hh z₀ hz₀).differentiableAt
        (hg z₀ hz₀).differentiableAt).2,
      intrinsicDilatation_add_conj (hh z₀ hz₀).differentiableAt (hg z₀ hz₀).differentiableAt]
  exact hnorm_ne hnorm_eq

/-- Unit-disk counterexample showing that global injectivity of `f` does not transfer to `F` merely
because `f, F, f * F` are non-constant complex-valued harmonic functions on `Metric.ball (0 : ℂ) 1`:
for `f = id` and `F z = z ^ 2`, all three of `f, F, f * F` are non-constant harmonic and `f` is
injective on `Metric.ball (0 : ℂ) 1`, whereas `F` is not injective on `Metric.ball (0 : ℂ) 1`. -/
theorem counterexample_obs3_not_injOn :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let f : ℂ → ℂ := id
    let F : ℂ → ℂ := fun z ↦ z ^ 2
    InnerProductSpace.HarmonicOnNhd f Ω ∧
      InnerProductSpace.HarmonicOnNhd F Ω ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) Ω ∧
      (¬ ∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) Ω) ∧
      (¬ ∃ c : ℂ, Set.EqOn (fun z ↦ f z * F z) (fun _ ↦ c) Ω) ∧
      Set.InjOn f Ω ∧
      ¬ Set.InjOn F Ω := by
  dsimp only
  refine ⟨fun z hz ↦ (analyticOnNhd_id z hz).harmonicAt,
    fun z hz ↦ ((analyticOnNhd_id.pow 2) z hz).harmonicAt,
    fun z hz ↦ ((analyticOnNhd_id.mul (analyticOnNhd_id.pow 2)) z hz).harmonicAt,
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num),
    not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num),
    Function.injective_id.injOn, ?_⟩
  intro hinj
  have hneg_half : (-(1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have heq := hinj half_mem_unitBall hneg_half (by norm_num)
  norm_num at heq

/-- Complex Jacobian scaling for decomposed harmonic partners: at any point `z` where `h` and `g`
are complex-differentiable, the complex Jacobian of `w ↦ α * (h w - conj (g w)) + β` equals
`‖α‖ ^ 2 * Complex.complexJacobian (fun w ↦ h w + conj (g w)) z`. -/
theorem complexJacobian_partner_eq_norm_sq_mul {h g : ℂ → ℂ} {z α β : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    Complex.complexJacobian (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z =
      ‖α‖ ^ 2 * Complex.complexJacobian (fun w ↦ h w + starRingEnd ℂ (g w)) z := by
  have hH_diff : DifferentiableAt ℂ (fun w ↦ α * h w + β) z := (hh.const_mul α).add_const β
  have hG_diff : DifferentiableAt ℂ (fun w ↦ -starRingEnd ℂ α * g w) z :=
    hg.const_mul (-starRingEnd ℂ α)
  have hdH : deriv (fun w ↦ α * h w + β) z = α * deriv h z :=
    ((hh.hasDerivAt.const_mul α).add_const β).deriv
  have hdG : deriv (fun w ↦ -starRingEnd ℂ α * g w) z = -starRingEnd ℂ α * deriv g z :=
    (hg.hasDerivAt.const_mul (-starRingEnd ℂ α)).deriv
  rw [partner_eq_add_conj, Complex.complexJacobian_add_conj hH_diff hG_diff,
    Complex.complexJacobian_add_conj hh hg, hdH, hdG,
    norm_mul, norm_mul, norm_neg, norm_conj]
  ring

/-- Local univalence of a decomposed harmonic partner: if `h, g` are complex-analytic at `z`,
`α ≠ 0`, and `h + conj g` has nonvanishing complex Jacobian at `z`, then
`w ↦ α * (h w - conj (g w)) + β` is injective on an open neighborhood of `z`. -/
theorem exists_mem_nhds_injOn_partner {h g : ℂ → ℂ} {z α β : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z) (hα : α ≠ 0)
    (hJ : Complex.complexJacobian (fun w ↦ h w + starRingEnd ℂ (g w)) z ≠ 0) :
    ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) U := by
  have hharm : InnerProductSpace.HarmonicAt (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z := by
    rw [partner_eq_add_conj]
    exact ((analyticAt_const.mul hh).add analyticAt_const).harmonicAt.add
      (analyticAt_const.mul hg).harmonicAt_conj
  have hJ_partner :
      Complex.complexJacobian (fun w ↦ α * (h w - starRingEnd ℂ (g w)) + β) z ≠ 0 := by
    rw [complexJacobian_partner_eq_norm_sq_mul hh.differentiableAt hg.differentiableAt]
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)) hJ
  exact Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero hharm hJ_partner

/-- General cubic harmonic quotient characterization: for `h, g : ℂ → ℂ` complex-analytic on
neighborhoods of an open connected set `Ω`, both `h + conj g` and `h ^ 3 + conj g ^ 3` are harmonic
on `Ω` with `(h + conj g) * (h ^ 2 - h * conj g + conj g ^ 2) = h ^ 3 + conj g ^ 3`, whereas the
quotient factor `h ^ 2 - h * conj g + conj g ^ 2` is harmonic on `Ω` if and only if either `h` or
`g` is constant on `Ω`. -/
theorem harmonicOnNhd_cubic_quotient_iff {h g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + starRingEnd ℂ (g z)) Ω ∧
      (∀ z : ℂ, (h z + starRingEnd ℂ (g z)) *
        (h z ^ 2 - h z * starRingEnd ℂ (g z) + starRingEnd ℂ (g z) ^ 2) =
        h z ^ 3 + starRingEnd ℂ (g z) ^ 3) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z ^ 3 + starRingEnd ℂ (g z) ^ 3) Ω ∧
      (InnerProductSpace.HarmonicOnNhd
          (fun z ↦ h z ^ 2 - h z * starRingEnd ℂ (g z) + starRingEnd ℂ (g z) ^ 2) Ω ↔
        (∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω) ∨ (∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω)) := by
  have hf_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + starRingEnd ℂ (g z)) Ω :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  have hcube_eq : (fun z ↦ h z ^ 3 + starRingEnd ℂ (g z) ^ 3) =
      fun z ↦ h z ^ 3 + starRingEnd ℂ (g z ^ 3) := by
    ext z
    simp [map_pow]
  have hcube_harm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ h z ^ 3 + starRingEnd ℂ (g z) ^ 3) Ω := by
    rw [hcube_eq]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd (hh.pow 3) (hg.pow 3)
  have hquot_decomp : (fun z ↦ h z ^ 2 - h z * starRingEnd ℂ (g z) + starRingEnd ℂ (g z) ^ 2) =
      (fun z ↦ h z ^ 2 + starRingEnd ℂ (g z ^ 2)) +
        harmonicCrossTerm h (fun _ ↦ 0) (fun _ ↦ 0) (-g) := by
    ext z
    simp only [Pi.add_apply, Pi.neg_apply, harmonicCrossTerm_apply, map_pow, map_neg, map_zero,
      mul_zero, add_zero]
    ring
  have hdiag : InnerProductSpace.HarmonicOnNhd (fun z ↦ h z ^ 2 + starRingEnd ℂ (g z ^ 2)) Ω :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd (hh.pow 2) (hg.pow 2)
  refine ⟨hf_harm, fun z ↦ by ring, hcube_harm, ?_⟩
  rw [hquot_decomp]
  have hiff_cross : InnerProductSpace.HarmonicOnNhd
      ((fun z ↦ h z ^ 2 + starRingEnd ℂ (g z ^ 2)) +
        harmonicCrossTerm h (fun _ ↦ 0) (fun _ ↦ 0) (-g)) Ω ↔
      InnerProductSpace.HarmonicOnNhd (harmonicCrossTerm h (fun _ ↦ 0) (fun _ ↦ 0) (-g)) Ω := by
    constructor
    · intro hsum
      have hsub := hsum.sub hdiag
      have hcancel : (fun z ↦ h z ^ 2 + starRingEnd ℂ (g z ^ 2)) +
          harmonicCrossTerm h (fun _ ↦ 0) (fun _ ↦ 0) (-g) -
          (fun z ↦ h z ^ 2 + starRingEnd ℂ (g z ^ 2)) =
          harmonicCrossTerm h (fun _ ↦ 0) (fun _ ↦ 0) (-g) := by
        ext z
        simp [Pi.add_apply, Pi.sub_apply]
      rwa [hcancel] at hsub
    · exact fun hcross ↦ hdiag.add hcross
  rw [hiff_cross,
    harmonicOnNhd_harmonicCrossTerm_iff hΩ_open hh analyticOnNhd_const analyticOnNhd_const hg.neg,
    eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hh,
    eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hg]
  constructor
  · intro hall
    have hprod : ∀ z ∈ Ω, deriv h z * deriv g z = 0 := fun z hz ↦ by
      have hz_eq := hall z hz
      have hdneg : deriv (-g) z = -deriv g z := by
        change deriv (fun w ↦ -g w) z = -deriv g z
        exact (hg z hz).differentiableAt.hasDerivAt.neg.deriv
      rw [hdneg, deriv_const, zero_mul, add_zero, map_neg, mul_neg, neg_eq_zero] at hz_eq
      rcases mul_eq_zero.mp hz_eq with hh0 | hg0
      · simp [hh0]
      · have hg0' : deriv g z = 0 := by simpa using hg0
        simp [hg0']
    exact (analyticOnNhd_deriv hh).eq_zero_or_eq_zero_of_mul_eq_zero
      (analyticOnNhd_deriv hg) hprod hΩ_conn.isPreconnected
  · rintro (hh0 | hg0) z hz
    · simp [hh0 z hz, deriv_const]
    · have hdneg : deriv (-g) z = -deriv g z := by
        change deriv (fun w ↦ -g w) z = -deriv g z
        exact (hg z hz).differentiableAt.hasDerivAt.neg.deriv
      simp [hdneg, hg0 z hz, deriv_const]

/-- Harmonicity of `f` and `f * F` does not imply harmonicity of `F`: on `Metric.ball (0 : ℂ) 1`,
`f z = z + conj z` and `f z * F z = z ^ 3 + conj z ^ 3` are both harmonic, whereas the algebraic
quotient `F z = z ^ 2 - z * conj z + conj z ^ 2` is not harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem obs4_quotient_not_harmonic :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let f : ℂ → ℂ := fun z ↦ z + starRingEnd ℂ z
    let F : ℂ → ℂ := fun z ↦ z ^ 2 - z * starRingEnd ℂ z + starRingEnd ℂ z ^ 2
    InnerProductSpace.HarmonicOnNhd f Ω ∧
      (∀ z : ℂ, f z * F z = z ^ 3 + starRingEnd ℂ z ^ 3) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) Ω ∧
      ¬ InnerProductSpace.HarmonicOnNhd F Ω := by
  dsimp only
  obtain ⟨hf, hmul, hcube, hF_iff⟩ := harmonicOnNhd_cubic_quotient_iff
    isOpen_ball (isConnected_ball one_pos) (h := id) (g := id) analyticOnNhd_id analyticOnNhd_id
  refine ⟨hf, hmul, ?_, ?_⟩
  · have heq : (fun z : ℂ ↦ (z + starRingEnd ℂ z) *
        (z ^ 2 - z * starRingEnd ℂ z + starRingEnd ℂ z ^ 2)) =
        fun z ↦ z ^ 3 + starRingEnd ℂ z ^ 3 := funext hmul
    rwa [heq]
  · intro hF
    have hid_nc : ¬ ∃ c : ℂ, Set.EqOn (id : ℂ → ℂ) (fun _ ↦ c) (Metric.ball 0 1) :=
      not_exists_eqOn_const_of_ne zero_mem_unitBall half_mem_unitBall (by norm_num)
    rcases hF_iff.mp hF with h1 | h2
    · exact hid_nc h1
    · exact hid_nc h2

/-- Opposite dilatations do not suffice for product harmonicity unless the scalar is real: if `Ω` is
open and connected, `h, g : ℂ → ℂ` are complex-analytic and non-constant on `Ω`, and `α ≠ 0`, then
`F z = α * h z - conj (α * g z)` satisfies `intrinsicDilatation F z = -intrinsicDilatation f z` at
every `z ∈ Ω` (where `f = h + conj g`), while `(h + conj g) * F` is harmonic on neighborhoods of
`Ω` if and only if `α.im = 0`. -/
theorem obs5_opposite_dilatation_mul_harmonic_iff {h g : ℂ → ℂ} {Ω : Set ℂ} {α : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hh_nc : ¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) Ω)
    (hg_nc : ¬ ∃ c : ℂ, Set.EqOn g (fun _ ↦ c) Ω)
    (hα : α ≠ 0) :
    let F : ℂ → ℂ := fun z ↦ α * h z - starRingEnd ℂ (α * g z)
    (∀ z ∈ Ω, intrinsicDilatation F z =
      -intrinsicDilatation (fun w ↦ h w + starRingEnd ℂ (g w)) z) ∧
      (InnerProductSpace.HarmonicOnNhd (fun z ↦ (h z + starRingEnd ℂ (g z)) * F z) Ω ↔
        α.im = 0) := by
  dsimp only
  have hF_decomp : (fun z ↦ α * h z - starRingEnd ℂ (α * g z)) =
      fun z ↦ (α * h z) + starRingEnd ℂ (-α * g z) := by
    ext z
    simp only [map_mul, map_neg]
    ring
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [hF_decomp,
      intrinsicDilatation_add_conj ((hh z hz).differentiableAt.const_mul α)
        ((hg z hz).differentiableAt.const_mul (-α)),
      intrinsicDilatation_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      secondDilatation_apply, secondDilatation_apply]
    have hdH : deriv (fun w ↦ α * h w) z = α * deriv h z :=
      ((hh z hz).differentiableAt.hasDerivAt.const_mul α).deriv
    have hdG : deriv (fun w ↦ -α * g w) z = α * (-deriv g z) := by
      linear_combination ((hg z hz).differentiableAt.hasDerivAt.const_mul (-α)).deriv
    rw [hdH, hdG, mul_div_mul_left (-deriv g z) (deriv h z) hα, neg_div]
  · have hprod_eq : (fun z ↦ (h z + starRingEnd ℂ (g z)) * (α * h z - starRingEnd ℂ (α * g z))) =
        fun z ↦ (h z + starRingEnd ℂ (g z)) * ((α * h z) + starRingEnd ℂ (-α * g z)) := by
      ext z
      rw [congrFun hF_decomp z]
    rw [hprod_eq,
      harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm hh hg
        (analyticOnNhd_const.mul hh) (analyticOnNhd_const.mul hg),
      harmonicOnNhd_harmonicCrossTerm_iff hΩ_open hh hg
        (analyticOnNhd_const.mul hh) (analyticOnNhd_const.mul hg)]
    have hdh_nz : ¬ ∀ z ∈ Ω, deriv h z = 0 := fun h0 ↦
      hh_nc ((eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hh).mpr h0)
    have hdg_nz : ¬ ∀ z ∈ Ω, deriv g z = 0 := fun h0 ↦
      hg_nc ((eqOn_const_iff_deriv_eq_zero_of_analyticOnNhd hΩ_open hΩ_conn hg).mpr h0)
    have hprod_nz : ¬ ∀ z ∈ Ω, deriv h z * deriv g z = 0 := by
      intro h0
      rcases (analyticOnNhd_deriv hh).eq_zero_or_eq_zero_of_mul_eq_zero
          (analyticOnNhd_deriv hg) h0 hΩ_conn.isPreconnected with hh0 | hg0
      · exact hdh_nz hh0
      · exact hdg_nz hg0
    push Not at hprod_nz
    obtain ⟨z₀, hz₀, hprod_z₀⟩ := hprod_nz
    have hdh_z₀ : deriv h z₀ ≠ 0 := left_ne_zero_of_mul hprod_z₀
    have hdg_z₀ : deriv g z₀ ≠ 0 := right_ne_zero_of_mul hprod_z₀
    have hexpr : ∀ z ∈ Ω,
        deriv h z * starRingEnd ℂ (deriv (fun w ↦ -α * g w) z) +
          deriv (fun w ↦ α * h w) z * starRingEnd ℂ (deriv g z) =
        (α - starRingEnd ℂ α) * (deriv h z * starRingEnd ℂ (deriv g z)) := fun z hz ↦ by
      have hdH : deriv (fun w ↦ α * h w) z = α * deriv h z :=
        ((hh z hz).differentiableAt.hasDerivAt.const_mul α).deriv
      have hdG : deriv (fun w ↦ -α * g w) z = -α * deriv g z :=
        ((hg z hz).differentiableAt.hasDerivAt.const_mul (-α)).deriv
      rw [hdH, hdG, map_mul, map_neg]
      ring
    constructor
    · intro hall
      have hz₀_eq := (hexpr z₀ hz₀).symm.trans (hall z₀ hz₀)
      have hdg_conj_ne : starRingEnd ℂ (deriv g z₀) ≠ 0 := by simpa using hdg_z₀
      have hfac_ne : deriv h z₀ * starRingEnd ℂ (deriv g z₀) ≠ 0 :=
        mul_ne_zero hdh_z₀ hdg_conj_ne
      have hsub0 : α - starRingEnd ℂ α = 0 := (mul_eq_zero.mp hz₀_eq).resolve_right hfac_ne
      have him := congrArg Complex.im hsub0
      simp only [sub_im, conj_im, zero_im] at him
      linarith
    · intro him z hz
      rw [hexpr z hz]
      have hsub0 : α - starRingEnd ℂ α = 0 := by
        apply Complex.ext
        · simp
        · simp [him]
      rw [hsub0, zero_mul]

end Papers.arxiv_2503_08105
