module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2503_16239.SecondDividedDiff

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Continuity of Generalized Double Operator Integrals (Theorem 9, Lemma 6, Theorem 10)

This module formalizes Section 6.3 of Shih-Yu Chang, *Generalized Double Operator Integrals: Finite
Dimensions* (`arXiv:2503.16239v1`), establishing continuity of `gdoi`:

1. **Resolvent formula and Dunford–Riesz Cauchy integral representation**:
   `tendsto_gdoi_of_analyticOnNhd` proves continuity of `gdoi β (X₁ n) (X₂ n) Y` in `(X₁, X₂)`
   for every symbol `β` analytic on a polydisc containing the limit spectra `eigFinset X₁₀ ×ˢ
   eigFinset X₂₀`, valid for arbitrary non-Hermitian matrices.
2. **Divided-difference continuity (Theorem 9)**:
   `tendsto_gdoi_dividedDiff` and `tendsto_gdoi_dividedDiff_prod` establish continuity of
   `gdoi (dividedDiff f) (X₁ n) (X₂ n) Y` when `f` is analytic on an open ball containing the limit
   spectra.
3. **Continuity in `Y` and `β` (Lemma 6)**:
   - Unconditional continuity in `Y` (`tendsto_gdoi_of_tendsto_arg`, Lemma 6(i)).
   - Uniform `C⁰` continuity in `β` for Hermitian matrices
     (`tendsto_gdoi_of_tendsto_symbol_isHermitian`, Lemma 6(ii)), holistic non-Hermitian symbol
     continuity under uniform convergence of analytic symbols on an open neighborhood of the
     spectrum (`tendsto_gdoi_of_tendsto_symbol_analyticOnNhd`,
     `tendsto_gdoi_of_uniform_analyticOnNhd`) via Cauchy estimates and jet-derivative convergence
     (`tendsto_gdoi_of_tendsto_bivarPartialDeriv`), plus `2 × 2` counterexamples showing that
     uniform convergence of entire symbols on `ℝ × ℝ` alone
     (`counterexample_lemma_continuity_symbol_nonHermitian`) and global uniform convergence of
     non-analytic continuous symbols on `ℂ × ℂ`
     (`counterexample_lemma_continuity_symbol_global_continuous`) fail for non-Hermitian matrices
     with nilpotent parts.
4. **General continuity in `(X₁, X₂)` (Theorem 10)**:
   - `C⁰` continuity for Hermitian matrices (`tendsto_gdoi_of_isHermitian`,
     `tendsto_gdoi_of_isHermitian_prod`) via bivariate Stone–Weierstrass approximation and analytic
     continuity, together with a `2 × 2` counterexample
     (`counterexample_thm_continuity_nonanalytic_nonHermitian`) showing that non-analytic continuous
     symbols fail for non-Hermitian limits even when the approximating matrices have simple spectra.

## Main declarations

* `Papers.arxiv_2503_16239.tendsto_gdoi_of_analyticOnNhd`: analytic-symbol continuity of `gdoi`.
* `Papers.arxiv_2503_16239.tendsto_gdoi_dividedDiff`,
  `Papers.arxiv_2503_16239.tendsto_gdoi_dividedDiff_prod`: Theorem 9.
* `Papers.arxiv_2503_16239.tendsto_gdoi_of_tendsto_arg`,
  `Papers.arxiv_2503_16239.tendsto_gdoi_of_tendsto_symbol_isHermitian`,
  `Papers.arxiv_2503_16239.tendsto_gdoi_of_tendsto_bivarPartialDeriv`,
  `Papers.arxiv_2503_16239.tendsto_gdoi_of_tendsto_symbol_analyticOnNhd`,
  `Papers.arxiv_2503_16239.tendsto_gdoi_of_uniform_analyticOnNhd`,
  `Papers.arxiv_2503_16239.counterexample_lemma_continuity_symbol_nonHermitian`,
  `Papers.arxiv_2503_16239.counterexample_lemma_continuity_symbol_global_continuous`: Lemma 6.
* `Papers.arxiv_2503_16239.tendsto_gdoi_of_isHermitian`,
  `Papers.arxiv_2503_16239.tendsto_gdoi_of_isHermitian_prod`,
  `Papers.arxiv_2503_16239.counterexample_thm_continuity_nonanalytic_nonHermitian`: Theorem 10.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - Section 6, Theorem 9 (`\label{thm:GDOI continuity dd}`, lines 1465–1494).
  - Section 6, Lemma 6 (`\label{lma:continuity ii and iii}`, lines 1498–1537).
  - Section 6, Theorem 10 (`\label{thm:GDOI continuity}`, lines 1539–1619).

## Formalization Notes

* Theorem 9 & Proof (lines 1465–1494): the divided difference `f^{[1]}` requires `f` analytic on
  a domain containing the limit spectra of `X₁, X₂`; moreover, the source proof (`eq3`) bounds
  the GTOI telescope terms using the projector-free non-Hermitian Eq. (`eq1: thm: GTOI norm`), which
  can blow up when `‖spectralProj‖` diverges near defective Jordan blocks.
  `tendsto_gdoi_dividedDiff` proves the theorem unconditionally via Dunford–Riesz contour integrals.
* Lemma 6(ii) (lines 1507–1512): uniform `C⁰` convergence `‖β_ℓ - β‖_∞ → 0` implies
  `T_{β_ℓ}^{X₁, X₂}(Y) → T_β^{X₁, X₂}(Y)` when `X₁, X₂` have vanishing nilpotent parts
  (`tendsto_gdoi_of_tendsto_symbol_isHermitian`), and holds for arbitrary non-Hermitian matrices
  when analytic symbols converge uniformly on an open neighborhood of the spectrum in `ℂ × ℂ`
  (`tendsto_gdoi_of_tendsto_symbol_analyticOnNhd`), but fails under uniform convergence on `ℝ × ℝ`
  alone (`counterexample_lemma_continuity_symbol_nonHermitian`) or global uniform convergence of
  merely continuous symbols (`counterexample_lemma_continuity_symbol_global_continuous`).
* Theorem 10 (lines 1539–1619): for Hermitian matrices, `C⁰` continuity holds for every
  continuous symbol `β` (`tendsto_gdoi_of_isHermitian`); for general non-Hermitian matrices,
  continuity holds when `β` is analytic on a polydisc containing the limit spectra
  (`tendsto_gdoi_of_analyticOnNhd`), whereas merely continuous symbols can fail even along
  sequences of diagonalizable matrices converging to a defective limit
  (`counterexample_thm_continuity_nonanalytic_nonHermitian`).
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix MeasureTheory Topology
open scoped Matrix.Norms.Frobenius BigOperators

section ResolventAndCauchyGDOI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_matrix_of_norm_sub_lt {α : Type*} {F : Filter α}
    {A_seq : α → Matrix ι ι ℂ} {A₀ : Matrix ι ι ℂ}
    (h : ∀ ε > 0, ∀ᶠ n in F, ‖A_seq n - A₀‖ < ε) :
    Tendsto A_seq F (𝓝 A₀) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [h ε hε] with n hn
  rw [dist_eq_norm]
  exact (Matrix.norm_apply_le_frobenius_norm (A_seq n - A₀) i j).trans_lt hn

private lemma eventually_eigFinset_subset_ball_of_tendsto {α : Type*} {F : Filter α}
    {X_seq : α → Matrix ι ι ℂ} {X₀ : Matrix ι ι ℂ} (hX : Tendsto X_seq F (𝓝 X₀))
    {R : ℝ} (_hR0 : 0 < R) (hX₀ : ∀ lam ∈ eigFinset X₀, lam ∈ Metric.ball (0 : ℂ) R) :
    ∀ᶠ n in F, ∀ lam ∈ eigFinset (X_seq n), lam ∈ Metric.ball (0 : ℂ) R := by
  by_cases hι : IsEmpty ι
  · exact Filter.Eventually.of_forall fun n lam hlam ↦ by
      rw [eigFinset_eq_empty_of_isEmpty] at hlam; exact absurd hlam (Finset.notMem_empty _)
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  have hnorm_bnd : ∀ᶠ n in F, ‖X_seq n‖ ≤ ‖X₀‖ + 1 :=
    hX.norm (Iic_mem_nhds (lt_add_one ‖X₀‖))
  let B : ℝ := (‖X₀‖ + 1) * ‖(1 : Matrix ι ι ℂ)‖
  let K : Set ℂ := Metric.closedBall (0 : ℂ) B \ Metric.ball (0 : ℂ) R
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) B).diff Metric.isOpen_ball
  by_cases hKne : K.Nonempty
  · have hnonzero : ∀ z ∈ K, (z • (1 : Matrix ι ι ℂ) - X₀).det ≠ 0 := by
      intro z hz hdet0
      have hmem : z ∈ eigFinset X₀ := by
        rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
          Matrix.isUnit_iff_isUnit_det, hdet0, isUnit_zero_iff]
        exact zero_ne_one
      exact hz.2 (hX₀ z hmem)
    have hcontK : ContinuousOn (fun z : ℂ ↦ ‖(z • (1 : Matrix ι ι ℂ) - X₀).det‖) K :=
      (Continuous.matrix_det
        ((continuous_id.smul continuous_const).sub continuous_const)).norm.continuousOn
    obtain ⟨z₀, hz₀, hmin⟩ := hK_cpt.exists_isMinOn hKne hcontK
    let δ : ℝ := ‖(z₀ • (1 : Matrix ι ι ℂ) - X₀).det‖
    have hδ : 0 < δ := norm_pos_iff.mpr (hnonzero z₀ hz₀)
    have hunif : ∀ᶠ n in F, ∀ z ∈ K,
        ‖(z • (1 : Matrix ι ι ℂ) - X_seq n).det - (z • (1 : Matrix ι ι ℂ) - X₀).det‖ < δ := by
      have hopen : ∀ z ∈ K, ∃ U ∈ 𝓝 X₀, ∃ V ∈ 𝓝 z,
          ∀ A ∈ U, ∀ w ∈ V, ‖(w • (1 : Matrix ι ι ℂ) - A).det -
            (w • (1 : Matrix ι ι ℂ) - X₀).det‖ < δ := by
        intro z _
        let f : Matrix ι ι ℂ × ℂ → ℝ := fun p ↦
          ‖(p.2 • (1 : Matrix ι ι ℂ) - p.1).det - (p.2 • (1 : Matrix ι ι ℂ) - X₀).det‖
        have hf_cont : Continuous f :=
          ((Continuous.matrix_det ((continuous_snd.smul continuous_const).sub continuous_fst)).sub
            (Continuous.matrix_det ((continuous_snd.smul continuous_const).sub
              continuous_const))).norm
        have h0 : f (X₀, z) = 0 := by simp [f]
        have hmem : {p : Matrix ι ι ℂ × ℂ | f p < δ} ∈ 𝓝 (X₀, z) :=
          (isOpen_lt hf_cont continuous_const).mem_nhds (by simp [h0, hδ])
        rw [nhds_prod_eq] at hmem
        obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmem
        exact ⟨U, hU, V, hV, fun A hA w hw ↦ by simpa [f] using hUV (Set.mk_mem_prod hA hw)⟩
      choose U hU V hV hUV using fun z (hz : z ∈ K) ↦ hopen z hz
      have hcov : K ⊆ ⋃ z : K, interior (V z.1 z.2) := fun z hz ↦
        Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hV z hz)⟩
      obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover
        (fun z : K ↦ interior (V z.1 z.2)) (fun _ ↦ isOpen_interior) hcov
      have hUint : (⋂ z ∈ s, U z.1 z.2) ∈ 𝓝 X₀ :=
        Filter.biInter_finset_mem s |>.mpr fun z _ ↦ hU z.1 z.2
      filter_upwards [hX hUint] with n hn z hz
      have hmem : z ∈ ⋃ i ∈ s, interior (V i.1 i.2) := hs hz
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨i, his, hzi⟩ := hmem
      exact hUV i.1 i.2 (X_seq n) (Set.mem_iInter₂.mp hn i his) z (interior_subset hzi)
    filter_upwards [hnorm_bnd, hunif] with n hn hdet lam hlam
    by_contra hnot
    have hlam_norm : ‖lam‖ ≤ B := by
      have hspec : lam ∈ spectrum ℂ (X_seq n) := mem_eigFinset_iff.mp hlam
      exact (spectrum.norm_le_norm_mul_of_mem hspec).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    have hlamK : lam ∈ K := ⟨Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using hlam_norm), hnot⟩
    have hdetn0 : (lam • (1 : Matrix ι ι ℂ) - X_seq n).det = 0 := by
      rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
        Matrix.isUnit_iff_isUnit_det] at hlam
      simpa using hlam
    have hlt := hdet lam hlamK
    rw [hdetn0, zero_sub, norm_neg] at hlt
    have hge : δ ≤ ‖(lam • (1 : Matrix ι ι ℂ) - X₀).det‖ := hmin hlamK
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    filter_upwards [hnorm_bnd] with n hn lam hlam
    have hlam_norm : ‖lam‖ ≤ B :=
      (spectrum.norm_le_norm_mul_of_mem (mem_eigFinset_iff.mp hlam)).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    have hmem : lam ∈ Metric.closedBall (0 : ℂ) B :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hlam_norm)
    by_contra hnot
    have hK : lam ∈ K := ⟨hmem, hnot⟩
    rw [hKne] at hK
    exact hK

private noncomputable def resolventExp (X : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑ lam ∈ eigFinset X, ∑ q ∈ Finset.range (nilpotencyClass (spectralNilp X lam)),
    (1 / (z - lam) ^ (q + 1)) • spectralFactor X lam q

private lemma resolvent_eq_resolventExp {X : Matrix ι ι ℂ} {z : ℂ} (hz : z ∉ eigFinset X) :
    (z • (1 : Matrix ι ι ℂ) - X)⁻¹ = resolventExp X z := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  have hmul : (z • (1 : Matrix ι ι ℂ) - X) * resolventExp X z = 1 := by
    dsimp only [resolventExp]
    rw [Finset.mul_sum]
    trans ∑ lam ∈ eigFinset X, spectralProj X lam
    · refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      have hzne : z - lam ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hz (heq ▸ hlam))
      rw [Finset.mul_sum]
      have hterm : ∀ q, (z • (1 : Matrix ι ι ℂ) - X) *
          ((1 / (z - lam) ^ (q + 1)) • spectralFactor X lam q) =
          (1 / (z - lam) ^ q) • spectralFactor X lam q -
          (1 / (z - lam) ^ (q + 1)) • spectralFactor X lam (q + 1) := fun q ↦ by
        have hstep : (z • (1 : Matrix ι ι ℂ) - X) * spectralFactor X lam q =
            (z - lam) • spectralFactor X lam q - spectralFactor X lam (q + 1) := by
          rw [sub_mul, smul_mul_assoc, one_mul, self_matrix_mul_spectralFactor, sub_smul,
            sub_add_eq_sub_sub]
        rw [mul_smul_comm, hstep, smul_sub, smul_smul]
        congr 1
        rw [pow_succ']
        field_simp [hzne]
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun q ↦ (1 / (z - lam) ^ q) • spectralFactor X lam q)
        (nilpotencyClass (spectralNilp X lam))]
      rw [pow_zero, div_one, one_smul, spectralFactor_zero,
        spectralFactor_eq_zero_of_nilpotencyClass_le X lam le_rfl, smul_zero, sub_zero]
    · exact sum_spectralProj X
  exact Matrix.inv_eq_right_inv hmul

private lemma notMem_eigFinset_sphere {X : Matrix ι ι ℂ} {r : ℝ}
    (hX : ∀ lam ∈ eigFinset X, lam ∈ Metric.ball (0 : ℂ) r) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) r) : ζ ∉ eigFinset X := by
  intro hmem
  have hlt := hX ζ hmem
  rw [Metric.mem_ball, dist_zero_right] at hlt
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  linarith

private lemma circleIntegral_inner_resolvent {β : ℂ × ℂ → ℂ} {R₁ R₂ r₂ : ℝ}
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    (X₁ X₂ Y : Matrix ι ι ℂ)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) r₂)
    {ζ₁ : ℂ} (hζ₁R : ‖ζ₁‖ < R₁) :
    (∮ ζ₂ in C(0, r₂), β (ζ₁, ζ₂) • ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y *
      (ζ₂ • (1 : Matrix ι ι ℂ) - X₂)⁻¹)) =
    ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
      ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
        iteratedDeriv q₂ (fun w₂ ↦ β (ζ₁, w₂)) lam₂) •
        ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂) := by
  have hcongr : Set.EqOn
      (fun ζ₂ ↦ β (ζ₁, ζ₂) • ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y *
        (ζ₂ • (1 : Matrix ι ι ℂ) - X₂)⁻¹))
      (fun ζ₂ ↦ ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          ((1 / (ζ₂ - lam₂) ^ (q₂ + 1)) * β (ζ₁, ζ₂)) •
            ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂))
      (Metric.sphere (0 : ℂ) r₂) := by
    intro ζ₂ hζ₂
    dsimp only
    rw [resolvent_eq_resolventExp (notMem_eigFinset_sphere hX₂ hζ₂)]
    dsimp only [resolventExp]
    simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun lam₂ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    congr 1; exact mul_comm _ _
  rw [circleIntegral.integral_congr hr₂.le hcongr]
  have hint_term : ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
      CircleIntegrable (fun ζ₂ ↦ ((1 / (ζ₂ - lam₂) ^ (q₂ + 1)) * β (ζ₁, ζ₂)) •
        ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂)) 0 r₂ := by
    intro lam₂ hl₂ q₂ _
    refine ContinuousOn.circleIntegrable hr₂.le ?_
    have hne : ∀ ζ₂ ∈ Metric.sphere (0 : ℂ) r₂, ζ₂ - lam₂ ≠ 0 := fun ζ₂ hζ₂ heq ↦
      notMem_eigFinset_sphere hX₂ hζ₂ ((sub_eq_zero.mp heq).symm ▸ hl₂)
    have hinv : ContinuousOn (fun ζ₂ ↦ 1 / (ζ₂ - lam₂) ^ (q₂ + 1)) (Metric.sphere 0 r₂) :=
      continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _)
        fun ζ₂ hζ₂ ↦ pow_ne_zero _ (hne ζ₂ hζ₂)
    have hβ2 : ContinuousOn (fun ζ₂ ↦ β (ζ₁, ζ₂)) (Metric.sphere 0 r₂) := by
      refine hβ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro ζ₂ hζ₂
      rw [Metric.mem_sphere, dist_zero_right] at hζ₂
      exact ⟨hζ₁R, hζ₂.symm ▸ hr₂R⟩
    exact (hinv.mul hβ2).smul continuousOn_const
  rw [circleIntegral.integral_fun_sum fun lam₂ hl₂ ↦
      CircleIntegrable.fun_sum _ fun q₂ hq₂ ↦ hint_term lam₂ hl₂ q₂ hq₂]
  refine Finset.sum_congr rfl fun lam₂ hl₂ ↦ ?_
  rw [circleIntegral.integral_fun_sum fun q₂ hq₂ ↦ hint_term lam₂ hl₂ q₂ hq₂]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  have hsmul :
      (∮ ζ₂ in C(0, r₂), ((1 / (ζ₂ - lam₂) ^ (q₂ + 1)) * β (ζ₁, ζ₂)) •
        ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂)) =
      (∮ ζ₂ in C(0, r₂), (1 / (ζ₂ - lam₂) ^ (q₂ + 1)) • β (ζ₁, ζ₂)) •
        ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂) := by
    simpa only [smul_eq_mul] using circleIntegral.integral_smul_const
      (fun ζ₂ ↦ (1 / (ζ₂ - lam₂) ^ (q₂ + 1)) * β (ζ₁, ζ₂))
      ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂) 0 r₂
  rw [hsmul]
  have hdiff2 : DifferentiableOn ℂ (fun w₂ ↦ β (ζ₁, w₂)) (Metric.closedBall (0 : ℂ) r₂) := by
    intro w₂ hw₂
    have hw₂_norm : ‖w₂‖ < R₂ :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂ : ‖w₂‖ ≤ r₂).trans_lt hr₂R
    exact ((hβ (ζ₁, w₂) ⟨hζ₁R, hw₂_norm⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
  rw [hdiff2.circleIntegral_one_div_sub_pow_smul q₂ (hX₂ lam₂ hl₂), smul_eq_mul]

private lemma circleIntegral_resolvent_gdoi {β : ℂ × ℂ → ℂ} {R₁ R₂ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R₁) (hr₂ : 0 < r₂) (hr₂R : r₂ < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) r₁)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) r₂)
    (Y : Matrix ι ι ℂ) :
    ((2 * (Real.pi : ℂ) * I : ℂ) ^ 2) • gdoi β X₁ X₂ Y =
      ∮ ζ₁ in C(0, r₁), ∮ ζ₂ in C(0, r₂),
        β (ζ₁, ζ₂) • ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y *
          (ζ₂ • (1 : Matrix ι ι ℂ) - X₂)⁻¹) := by
  let g : ℂ → ℕ → ℂ → ℂ := fun lam₂ q₂ w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) lam₂
  have hg_an : ∀ lam₂ ∈ eigFinset X₂, ∀ q₂ : ℕ,
      AnalyticOnNhd ℂ (g lam₂ q₂) (Metric.ball (0 : ℂ) R₁) := by
    intro lam₂ hl₂ q₂ w₁ hw₁
    have hl₂_norm : ‖lam₂‖ < R₂ := by
      have hm := hX₂ lam₂ hl₂
      rw [Metric.mem_ball, dist_zero_right] at hm
      exact hm.trans hr₂R
    have hw₁_norm : ‖w₁‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw₁
    exact analyticAt_iteratedDeriv_snd (hβ (w₁, lam₂) ⟨hw₁_norm, hl₂_norm⟩) q₂
  have hinner : Set.EqOn
      (fun ζ₁ ↦ ∮ ζ₂ in C(0, r₂), β (ζ₁, ζ₂) • ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y *
        (ζ₂ • (1 : Matrix ι ι ℂ) - X₂)⁻¹))
      (fun ζ₁ ↦ ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) * g lam₂ q₂ ζ₁) •
          ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂))
      (Metric.sphere (0 : ℂ) r₁) := fun ζ₁ hζ₁ ↦ by
    have hζ₁R : ‖ζ₁‖ < R₁ := by
      rw [Metric.mem_sphere, dist_zero_right] at hζ₁
      linarith
    exact circleIntegral_inner_resolvent hr₂ hr₂R hβ X₁ X₂ Y hX₂ hζ₁R
  rw [circleIntegral.integral_congr hr₁.le hinner]
  have hcongr1 : Set.EqOn
      (fun ζ₁ ↦ ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) * g lam₂ q₂ ζ₁) •
          ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂))
      (fun ζ₁ ↦ ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
          ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
            ((1 / (ζ₁ - lam₁) ^ (q₁ + 1)) * g lam₂ q₂ ζ₁)) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂))
      (Metric.sphere (0 : ℂ) r₁) := by
    intro ζ₁ hζ₁
    refine Finset.sum_congr rfl fun lam₂ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [resolvent_eq_resolventExp (notMem_eigFinset_sphere hX₁ hζ₁)]
    dsimp only [resolventExp]
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
    congr 1; ring
  rw [circleIntegral.integral_congr hr₁.le hcongr1]
  have hint1 : ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
      ∀ lam₁ ∈ eigFinset X₁, ∀ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
      CircleIntegrable (fun ζ₁ ↦
        ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
          ((1 / (ζ₁ - lam₁) ^ (q₁ + 1)) * g lam₂ q₂ ζ₁)) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) 0 r₁ := by
    intro lam₂ hl₂ q₂ _ lam₁ hl₁ q₁ _
    refine ContinuousOn.circleIntegrable hr₁.le ?_
    have hne : ∀ ζ₁ ∈ Metric.sphere (0 : ℂ) r₁, ζ₁ - lam₁ ≠ 0 := fun ζ₁ hζ₁ heq ↦
      notMem_eigFinset_sphere hX₁ hζ₁ ((sub_eq_zero.mp heq).symm ▸ hl₁)
    have hinv : ContinuousOn (fun ζ₁ ↦ 1 / (ζ₁ - lam₁) ^ (q₁ + 1)) (Metric.sphere 0 r₁) :=
      continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _)
        fun ζ₁ hζ₁ ↦ pow_ne_zero _ (hne ζ₁ hζ₁)
    have hg_cont : ContinuousOn (g lam₂ q₂) (Metric.sphere 0 r₁) :=
      (hg_an lam₂ hl₂ q₂).continuousOn.mono fun ζ₁ hζ₁ ↦
        Metric.mem_ball.mpr (by rw [dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at hζ₁
                                exact hζ₁.symm ▸ hr₁R)
    exact (continuousOn_const.mul (hinv.mul hg_cont)).smul continuousOn_const
  rw [circleIntegral.integral_fun_sum fun lam₂ hl₂ ↦ CircleIntegrable.fun_sum _ fun q₂ hq₂ ↦
      CircleIntegrable.fun_sum _ fun lam₁ hl₁ ↦ CircleIntegrable.fun_sum _ fun q₁ hq₁ ↦
        hint1 lam₂ hl₂ q₂ hq₂ lam₁ hl₁ q₁ hq₁]
  have houter :
      (∑ lam₂ ∈ eigFinset X₂,
        ∮ ζ₁ in C(0, r₁), ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          ∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
            ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
              ((1 / (ζ₁ - lam₁) ^ (q₁ + 1)) * g lam₂ q₂ ζ₁)) •
              (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ∑ lam₁ ∈ eigFinset X₁, ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
          ((2 * (Real.pi : ℂ) * I : ℂ) ^ 2 * (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ)))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂) := by
    refine Finset.sum_congr rfl fun lam₂ hl₂ ↦ ?_
    rw [circleIntegral.integral_fun_sum fun q₂ hq₂ ↦
        CircleIntegrable.fun_sum _ fun lam₁ hl₁ ↦
          CircleIntegrable.fun_sum _ fun q₁ hq₁ ↦ hint1 lam₂ hl₂ q₂ hq₂ lam₁ hl₁ q₁ hq₁]
    refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
    rw [circleIntegral.integral_fun_sum fun lam₁ hl₁ ↦
        CircleIntegrable.fun_sum _ fun q₁ hq₁ ↦ hint1 lam₂ hl₂ q₂ hq₂ lam₁ hl₁ q₁ hq₁]
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ ?_
    rw [circleIntegral.integral_fun_sum fun q₁ hq₁ ↦ hint1 lam₂ hl₂ q₂ hq₂ lam₁ hl₁ q₁ hq₁]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    have hsmul1 :
        (∮ ζ₁ in C(0, r₁), ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
          ((1 / (ζ₁ - lam₁) ^ (q₁ + 1)) * g lam₂ q₂ ζ₁)) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
        ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
          (∮ ζ₁ in C(0, r₁), (1 / (ζ₁ - lam₁) ^ (q₁ + 1)) • g lam₂ q₂ ζ₁)) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂) := by
      have hi : (∮ ζ₁ in C(0, r₁), ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
            ((1 / (ζ₁ - lam₁) ^ (q₁ + 1)) * g lam₂ q₂ ζ₁)) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
          (∮ ζ₁ in C(0, r₁), (2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
            ((1 / (ζ₁ - lam₁) ^ (q₁ + 1)) * g lam₂ q₂ ζ₁)) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂) :=
        circleIntegral.integral_smul_const _ _ 0 r₁
      rw [hi, circleIntegral.integral_const_mul]
      rfl
    have hdiff1 : DifferentiableOn ℂ (g lam₂ q₂) (Metric.closedBall (0 : ℂ) r₁) :=
      (hg_an lam₂ hl₂ q₂).differentiableOn.mono (Metric.closedBall_subset_ball hr₁R)
    rw [hsmul1, hdiff1.circleIntegral_one_div_sub_pow_smul q₁ (hX₁ lam₁ hl₁), smul_eq_mul]
    congr 1
    change (2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
        ((2 * (Real.pi : ℂ) * I / (q₁.factorial : ℂ)) * bivarPartialDeriv q₁ q₂ β lam₁ lam₂) = _
    ring
  rw [houter, gdoi_def]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  have hswap :
      (∑ lam₁ ∈ eigFinset X₁,
        ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
            ((2 * (Real.pi : ℂ) * I : ℂ) ^ 2 *
              (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ /
                ((q₁.factorial : ℂ) * (q₂.factorial : ℂ)))) •
              (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      ∑ lam₁ ∈ eigFinset X₁,
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
            ((2 * (Real.pi : ℂ) * I : ℂ) ^ 2 *
              (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ /
                ((q₁.factorial : ℂ) * (q₂.factorial : ℂ)))) •
              (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  exact Finset.sum_comm

private lemma continuousAt_matrix_inv {M₀ : Matrix ι ι ℂ} (hM₀ : M₀.det ≠ 0) :
    ContinuousAt (fun M : Matrix ι ι ℂ ↦ M⁻¹) M₀ := by
  have hopen : {M : Matrix ι ι ℂ | M.det ≠ 0} ∈ 𝓝 M₀ :=
    (isOpen_ne.preimage continuous_id.matrix_det).mem_nhds hM₀
  have hcont_rhs : ContinuousAt (fun M : Matrix ι ι ℂ ↦ (M.det)⁻¹ • M.adjugate) M₀ :=
    ((continuousAt_inv₀ hM₀).comp continuous_id.matrix_det.continuousAt).smul
      continuous_id.matrix_adjugate.continuousAt
  refine hcont_rhs.congr ?_
  filter_upwards [hopen] with M hM
  rw [Matrix.nonsing_inv_apply M (isUnit_iff_ne_zero.mpr hM), Units.val_inv_eq_inv_val,
    IsUnit.unit_spec]

private noncomputable def doubleCauchyIntegrand (β : ℂ × ℂ → ℂ) (Y : Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) (ζ₁ ζ₂ : ℂ) : Matrix ι ι ℂ :=
  β (ζ₁, ζ₂) • ((ζ₁ • (1 : Matrix ι ι ℂ) - A)⁻¹ * Y * (ζ₂ • (1 : Matrix ι ι ℂ) - B)⁻¹)

private lemma continuous_matrix_norm : Continuous (fun A : Matrix ι ι ℂ ↦ ‖A‖) := by
  have heq : (fun A : Matrix ι ι ℂ ↦ ‖A‖) =
      fun A ↦ Real.sqrt (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) := by
    ext A
    have hsq : ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg A)]
  rw [heq]
  exact Real.continuous_sqrt.comp <| continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp (continuous_apply i)).norm.pow 2

private lemma continuousAt_double_cauchy_integrand {β : ℂ × ℂ → ℂ} {R₁ R₂ : ℝ}
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {X₁₀ X₂₀ Y : Matrix ι ι ℂ} {ζ₁₀ ζ₂₀ : ℂ}
    (hζ₁R : ‖ζ₁₀‖ < R₁) (hζ₂R : ‖ζ₂₀‖ < R₂)
    (hζ₁not : ζ₁₀ ∉ eigFinset X₁₀) (hζ₂not : ζ₂₀ ∉ eigFinset X₂₀) :
    ContinuousAt (fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
      doubleCauchyIntegrand β Y q.1.1 q.1.2 q.2.1 q.2.2) ((X₁₀, X₂₀), (ζ₁₀, ζ₂₀)) := by
  have hdet₁ : (ζ₁₀ • (1 : Matrix ι ι ℂ) - X₁₀).det ≠ 0 := by
    intro h0; apply hζ₁not
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, h0, isUnit_zero_iff]
    exact zero_ne_one
  have hdet₂ : (ζ₂₀ • (1 : Matrix ι ι ℂ) - X₂₀).det ≠ 0 := by
    intro h0; apply hζ₂not
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, h0, isUnit_zero_iff]
    exact zero_ne_one
  have hβ_cont : ContinuousAt (fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
      β (q.2.1, q.2.2)) ((X₁₀, X₂₀), (ζ₁₀, ζ₂₀)) :=
    ContinuousAt.comp (g := β)
      (f := fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦ (q.2.1, q.2.2))
      (hβ (ζ₁₀, ζ₂₀) ⟨hζ₁R, hζ₂R⟩).continuousAt
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)).continuousAt
  have hinv₁ : ContinuousAt (fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
      (q.2.1 • (1 : Matrix ι ι ℂ) - q.1.1)⁻¹) ((X₁₀, X₂₀), (ζ₁₀, ζ₂₀)) :=
    ContinuousAt.comp (g := Inv.inv)
      (f := fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦ q.2.1 • (1 : Matrix ι ι ℂ) - q.1.1)
      (continuousAt_matrix_inv hdet₁)
      (((continuous_fst.comp continuous_snd).smul continuous_const).sub
        (continuous_fst.comp continuous_fst)).continuousAt
  have hinv₂ : ContinuousAt (fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
      (q.2.2 • (1 : Matrix ι ι ℂ) - q.1.2)⁻¹) ((X₁₀, X₂₀), (ζ₁₀, ζ₂₀)) :=
    ContinuousAt.comp (g := Inv.inv)
      (f := fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦ q.2.2 • (1 : Matrix ι ι ℂ) - q.1.2)
      (continuousAt_matrix_inv hdet₂)
      (((continuous_snd.comp continuous_snd).smul continuous_const).sub
        (continuous_snd.comp continuous_fst)).continuousAt
  simpa only [doubleCauchyIntegrand] using
    hβ_cont.fun_smul ((hinv₁.fun_mul continuousAt_const).fun_mul hinv₂)

private lemma continuousAt_double_cauchy_integrand_fixed {β : ℂ × ℂ → ℂ} {R₁ R₂ : ℝ}
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {A B Y : Matrix ι ι ℂ} {ζ₁₀ ζ₂₀ : ℂ}
    (hζ₁R : ‖ζ₁₀‖ < R₁) (hζ₂R : ‖ζ₂₀‖ < R₂)
    (hζ₁not : ζ₁₀ ∉ eigFinset A) (hζ₂not : ζ₂₀ ∉ eigFinset B) :
    ContinuousAt (fun p : ℂ × ℂ ↦ doubleCauchyIntegrand β Y A B p.1 p.2) (ζ₁₀, ζ₂₀) :=
  ContinuousAt.comp
    (g := fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
      doubleCauchyIntegrand β Y q.1.1 q.1.2 q.2.1 q.2.2)
    (f := fun p : ℂ × ℂ ↦ ((A, B), p))
    (continuousAt_double_cauchy_integrand hβ hζ₁R hζ₂R hζ₁not hζ₂not)
    (continuous_const.prodMk continuous_id).continuousAt

private lemma continuousOn_circleIntegral_inner {β : ℂ × ℂ → ℂ} {R₁ R₂ r₁ r₂ : ℝ}
    (hr₁R : r₁ < R₁) (hr₂ : 0 < r₂) (hr₂R : r₂ < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) r₁)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) r₂)
    (Y : Matrix ι ι ℂ) :
    ContinuousOn (fun ζ₁ ↦ ∮ ζ₂ in C(0, r₂), β (ζ₁, ζ₂) •
      ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * (ζ₂ • (1 : Matrix ι ι ℂ) - X₂)⁻¹))
      (Metric.sphere (0 : ℂ) r₁) := by
  have hcont_rhs : ContinuousOn (fun ζ₁ ↦
      ∑ lam₂ ∈ eigFinset X₂, ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        ((2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
          iteratedDeriv q₂ (fun w₂ ↦ β (ζ₁, w₂)) lam₂) •
          ((ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y * spectralFactor X₂ lam₂ q₂))
      (Metric.sphere (0 : ℂ) r₁) := by
    refine continuousOn_finsetSum _ fun lam₂ hl₂ ↦
      continuousOn_finsetSum _ fun q₂ _ ↦ ?_
    have hc₁ : ContinuousOn (fun ζ₁ ↦ (2 * (Real.pi : ℂ) * I / (q₂.factorial : ℂ)) *
        iteratedDeriv q₂ (fun w₂ ↦ β (ζ₁, w₂)) lam₂) (Metric.sphere (0 : ℂ) r₁) := by
      refine continuousOn_const.mul ?_
      intro ζ₁ hζ₁
      have hζ₁R : ‖ζ₁‖ < R₁ := by
        rw [Metric.mem_sphere, dist_zero_right] at hζ₁
        linarith
      have hl₂R : ‖lam₂‖ < R₂ := by
        have hm := hX₂ lam₂ hl₂
        rw [Metric.mem_ball, dist_zero_right] at hm
        exact hm.trans hr₂R
      exact (analyticAt_iteratedDeriv_snd
        (hβ (ζ₁, lam₂) ⟨hζ₁R, hl₂R⟩) q₂).continuousAt.continuousWithinAt
    have hc₂ : ContinuousOn (fun ζ₁ ↦ (ζ₁ • (1 : Matrix ι ι ℂ) - X₁)⁻¹ * Y *
        spectralFactor X₂ lam₂ q₂) (Metric.sphere (0 : ℂ) r₁) := by
      refine (ContinuousOn.mul ?_ continuousOn_const).mul continuousOn_const
      intro ζ₁ hζ₁
      have hnot := notMem_eigFinset_sphere hX₁ hζ₁
      have hdet : (ζ₁ • (1 : Matrix ι ι ℂ) - X₁).det ≠ 0 := by
        intro h0; apply hnot
        rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
          Matrix.isUnit_iff_isUnit_det, h0, isUnit_zero_iff]
        exact zero_ne_one
      exact (ContinuousAt.comp (g := Inv.inv) (f := fun w : ℂ ↦ w • (1 : Matrix ι ι ℂ) - X₁)
        (continuousAt_matrix_inv hdet)
        ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
        ).continuousWithinAt
    exact hc₁.smul hc₂
  refine hcont_rhs.congr fun ζ₁ hζ₁ ↦ ?_
  have hζ₁R : ‖ζ₁‖ < R₁ := by
    rw [Metric.mem_sphere, dist_zero_right] at hζ₁
    linarith
  exact circleIntegral_inner_resolvent hr₂ hr₂R hβ X₁ X₂ Y hX₂ hζ₁R

/-- Continuity of `gdoi β (X₁ n) (X₂ n) Y` when `β` is analytic on the open polydisc
`{‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂}` containing `eigFinset X₁₀ ×ˢ eigFinset X₂₀` (Theorem 10 for
general non-Hermitian matrices with analytic symbols). -/
theorem tendsto_gdoi_of_analyticOnNhd {α : Type*} {F : Filter α}
    {X₁_seq X₂_seq : α → Matrix ι ι ℂ} {X₁₀ X₂₀ Y : Matrix ι ι ℂ}
    (hX₁ : Tendsto X₁_seq F (𝓝 X₁₀)) (hX₂ : Tendsto X₂_seq F (𝓝 X₂₀))
    {β : ℂ × ℂ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    (hX₁₀ : ∀ lam ∈ eigFinset X₁₀, ‖lam‖ < R₁)
    (hX₂₀ : ∀ lam ∈ eigFinset X₂₀, ‖lam‖ < R₂) :
    Tendsto (fun n ↦ gdoi β (X₁_seq n) (X₂_seq n) Y) F (𝓝 (gdoi β X₁₀ X₂₀ Y)) := by
  by_cases hι : IsEmpty ι
  · exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  let M₁ : ℝ := (eigFinset X₁₀).sup' (eigFinset_nonempty X₁₀) fun l ↦ ‖l‖
  let M₂ : ℝ := (eigFinset X₂₀).sup' (eigFinset_nonempty X₂₀) fun l ↦ ‖l‖
  have hM₁_nonneg : 0 ≤ M₁ := by
    obtain ⟨l, hl⟩ := eigFinset_nonempty X₁₀
    exact (norm_nonneg l).trans (Finset.le_sup' (fun x : ℂ ↦ ‖x‖) hl)
  have hM₂_nonneg : 0 ≤ M₂ := by
    obtain ⟨l, hl⟩ := eigFinset_nonempty X₂₀
    exact (norm_nonneg l).trans (Finset.le_sup' (fun x : ℂ ↦ ‖x‖) hl)
  have hM₁_lt : M₁ < R₁ :=
    (Finset.sup'_lt_iff (eigFinset_nonempty X₁₀)).mpr fun l hl ↦ hX₁₀ l hl
  have hM₂_lt : M₂ < R₂ :=
    (Finset.sup'_lt_iff (eigFinset_nonempty X₂₀)).mpr fun l hl ↦ hX₂₀ l hl
  let r₁ : ℝ := (M₁ + R₁) / 2
  let r₂ : ℝ := (M₂ + R₂) / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁R : r₁ < R₁ := by dsimp [r₁]; linarith
  have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₂R : r₂ < R₂ := by dsimp [r₂]; linarith
  have hX₁₀_r : ∀ lam ∈ eigFinset X₁₀, lam ∈ Metric.ball (0 : ℂ) r₁ := fun lam hl ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖lam‖ ≤ M₁ := Finset.le_sup' (fun x : ℂ ↦ ‖x‖) hl
    dsimp [r₁]; linarith
  have hX₂₀_r : ∀ lam ∈ eigFinset X₂₀, lam ∈ Metric.ball (0 : ℂ) r₂ := fun lam hl ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖lam‖ ≤ M₂ := Finset.le_sup' (fun x : ℂ ↦ ‖x‖) hl
    dsimp [r₂]; linarith
  have hev₁ := eventually_eigFinset_subset_ball_of_tendsto hX₁ hr₁ hX₁₀_r
  have hev₂ := eventually_eigFinset_subset_ball_of_tendsto hX₂ hr₂ hX₂₀_r
  let G := doubleCauchyIntegrand β Y
  let I₂ (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
    ∮ ζ₁ in C(0, r₁), ∮ ζ₂ in C(0, r₂), G A B ζ₁ ζ₂
  have hI_tend : Tendsto (fun n ↦ I₂ (X₁_seq n) (X₂_seq n)) F (𝓝 (I₂ X₁₀ X₂₀)) := by
    refine tendsto_matrix_of_norm_sub_lt fun ε hε ↦ ?_
    let D : ℝ := (2 * Real.pi * r₁ + 1) * (2 * Real.pi * r₂ + 1)
    have hD_pos : 0 < D := mul_pos (by positivity) (by positivity)
    let δ : ℝ := ε / D
    have hδ : 0 < δ := div_pos hε hD_pos
    let S : Set (ℂ × ℂ) := Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₂
    have hS_cpt : IsCompact S := (isCompact_sphere (0 : ℂ) r₁).prod (isCompact_sphere (0 : ℂ) r₂)
    have hopen : ∀ p ∈ S, ∃ U ∈ 𝓝 (X₁₀, X₂₀), ∃ V ∈ 𝓝 p,
        ∀ A B w₁ w₂, (A, B) ∈ U → (w₁, w₂) ∈ V →
          ‖G A B w₁ w₂ - G X₁₀ X₂₀ w₁ w₂‖ < δ := by
      rintro ⟨ζ₁, ζ₂⟩ ⟨hζ₁, hζ₂⟩
      have hζ₁R : ‖ζ₁‖ < R₁ := by rw [Metric.mem_sphere, dist_zero_right] at hζ₁; linarith
      have hζ₂R : ‖ζ₂‖ < R₂ := by rw [Metric.mem_sphere, dist_zero_right] at hζ₂; linarith
      have hnot₁ := notMem_eigFinset_sphere hX₁₀_r hζ₁
      have hnot₂ := notMem_eigFinset_sphere hX₂₀_r hζ₂
      let H : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) → ℝ := fun q ↦
        ‖G q.1.1 q.1.2 q.2.1 q.2.2 - G X₁₀ X₂₀ q.2.1 q.2.2‖
      have hG_joint : ContinuousAt (fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
          G q.1.1 q.1.2 q.2.1 q.2.2) ((X₁₀, X₂₀), (ζ₁, ζ₂)) :=
        continuousAt_double_cauchy_integrand hβ hζ₁R hζ₂R hnot₁ hnot₂
      have hG0_joint : ContinuousAt (fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦
          G X₁₀ X₂₀ q.2.1 q.2.2) ((X₁₀, X₂₀), (ζ₁, ζ₂)) :=
        ContinuousAt.comp
          (g := fun p : ℂ × ℂ ↦ doubleCauchyIntegrand β Y X₁₀ X₂₀ p.1 p.2)
          (f := fun q : (Matrix ι ι ℂ × Matrix ι ι ℂ) × (ℂ × ℂ) ↦ q.2)
          (continuousAt_double_cauchy_integrand_fixed hβ hζ₁R hζ₂R hnot₁ hnot₂)
          continuous_snd.continuousAt
      have hH_cont : ContinuousAt H ((X₁₀, X₂₀), (ζ₁, ζ₂)) :=
        continuous_matrix_norm.continuousAt.comp (hG_joint.sub hG0_joint)
      have hH0 : H ((X₁₀, X₂₀), (ζ₁, ζ₂)) = 0 := by simp [H]
      have hmem : H ⁻¹' Set.Iio δ ∈ 𝓝 ((X₁₀, X₂₀), (ζ₁, ζ₂)) :=
        hH_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [hH0] using hδ))
      rw [nhds_prod_eq] at hmem
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmem
      refine ⟨U, hU, V, hV, fun A B w₁ w₂ hAB hw ↦ ?_⟩
      change H ((A, B), (w₁, w₂)) < δ
      exact hUV (Set.mk_mem_prod hAB hw)
    choose U hU V hV hUV using fun p (hp : p ∈ S) ↦ hopen p hp
    have hcov : S ⊆ ⋃ p : S, interior (V p.1 p.2) := fun p hp ↦
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.mpr (hV p hp)⟩
    obtain ⟨s, hs⟩ := hS_cpt.elim_finite_subcover
      (fun p : S ↦ interior (V p.1 p.2)) (fun _ ↦ isOpen_interior) hcov
    have hUint : (⋂ p ∈ s, U p.1 p.2) ∈ 𝓝 (X₁₀, X₂₀) :=
      Filter.biInter_finset_mem s |>.mpr fun p _ ↦ hU p.1 p.2
    have hXprod : Tendsto (fun n ↦ (X₁_seq n, X₂_seq n)) F (𝓝 (X₁₀, X₂₀)) := hX₁.prodMk_nhds hX₂
    have hunif_G : ∀ᶠ n in F, ∀ ζ₁ ∈ Metric.sphere (0 : ℂ) r₁,
        ∀ ζ₂ ∈ Metric.sphere (0 : ℂ) r₂,
          ‖G (X₁_seq n) (X₂_seq n) ζ₁ ζ₂ - G X₁₀ X₂₀ ζ₁ ζ₂‖ ≤ δ := by
      filter_upwards [hXprod hUint] with n hn ζ₁ hζ₁ ζ₂ hζ₂
      have hmem : (ζ₁, ζ₂) ∈ ⋃ i ∈ s, interior (V i.1 i.2) := hs ⟨hζ₁, hζ₂⟩
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨i, his, hzi⟩ := hmem
      exact (hUV i.1 i.2 (X₁_seq n) (X₂_seq n) ζ₁ ζ₂
        (Set.mem_iInter₂.mp hn i his) (interior_subset hzi)).le
    have hcont_sphere : ∀ {A B : Matrix ι ι ℂ},
        (∀ lam ∈ eigFinset A, lam ∈ Metric.ball (0 : ℂ) r₁) →
        (∀ lam ∈ eigFinset B, lam ∈ Metric.ball (0 : ℂ) r₂) →
        ContinuousOn (fun p : ℂ × ℂ ↦ G A B p.1 p.2) S := by
      intro A B hA hB ⟨ζ₁, ζ₂⟩ ⟨hζ₁, hζ₂⟩
      have hζ₁R : ‖ζ₁‖ < R₁ := by rw [Metric.mem_sphere, dist_zero_right] at hζ₁; linarith
      have hζ₂R : ‖ζ₂‖ < R₂ := by rw [Metric.mem_sphere, dist_zero_right] at hζ₂; linarith
      exact (continuousAt_double_cauchy_integrand_fixed hβ hζ₁R hζ₂R
        (notMem_eigFinset_sphere hA hζ₁) (notMem_eigFinset_sphere hB hζ₂)).continuousWithinAt
    have hcont0 : ContinuousOn (fun p : ℂ × ℂ ↦ G X₁₀ X₂₀ p.1 p.2) S :=
      hcont_sphere hX₁₀_r hX₂₀_r
    have hint_outer_0 : CircleIntegrable
        (fun ζ₁ ↦ ∮ ζ₂ in C(0, r₂), G X₁₀ X₂₀ ζ₁ ζ₂) 0 r₁ :=
      ContinuousOn.circleIntegrable hr₁.le
        (continuousOn_circleIntegral_inner hr₁R hr₂ hr₂R hβ hX₁₀_r hX₂₀_r Y)
    filter_upwards [hunif_G, hev₁, hev₂] with n hn h1n h2n
    have hcontn : ContinuousOn (fun p : ℂ × ℂ ↦ G (X₁_seq n) (X₂_seq n) p.1 p.2) S :=
      hcont_sphere h1n h2n
    have hint_inner_n : ∀ ζ₁ ∈ Metric.sphere (0 : ℂ) r₁,
        CircleIntegrable (fun ζ₂ ↦ G (X₁_seq n) (X₂_seq n) ζ₁ ζ₂) 0 r₂ := fun ζ₁ hζ₁ ↦
      ContinuousOn.circleIntegrable hr₂.le
        (hcontn.comp (continuousOn_const.prodMk continuousOn_id) fun ζ₂ hζ₂ ↦ ⟨hζ₁, hζ₂⟩)
    have hint_inner_0 : ∀ ζ₁ ∈ Metric.sphere (0 : ℂ) r₁,
        CircleIntegrable (fun ζ₂ ↦ G X₁₀ X₂₀ ζ₁ ζ₂) 0 r₂ := fun ζ₁ hζ₁ ↦
      ContinuousOn.circleIntegrable hr₂.le
        (hcont0.comp (continuousOn_const.prodMk continuousOn_id) fun ζ₂ hζ₂ ↦ ⟨hζ₁, hζ₂⟩)
    have hinner_diff : ∀ ζ₁ ∈ Metric.sphere (0 : ℂ) r₁,
        ‖(∮ ζ₂ in C(0, r₂), G (X₁_seq n) (X₂_seq n) ζ₁ ζ₂) -
          (∮ ζ₂ in C(0, r₂), G X₁₀ X₂₀ ζ₁ ζ₂)‖ ≤ 2 * Real.pi * r₂ * δ := by
      intro ζ₁ hζ₁
      rw [← circleIntegral.integral_sub (hint_inner_n ζ₁ hζ₁) (hint_inner_0 ζ₁ hζ₁)]
      exact circleIntegral.norm_integral_le_of_norm_le_const hr₂.le fun ζ₂ hζ₂ ↦
        hn ζ₁ hζ₁ ζ₂ hζ₂
    have hint_outer_n : CircleIntegrable
        (fun ζ₁ ↦ ∮ ζ₂ in C(0, r₂), G (X₁_seq n) (X₂_seq n) ζ₁ ζ₂) 0 r₁ :=
      ContinuousOn.circleIntegrable hr₁.le
        (continuousOn_circleIntegral_inner hr₁R hr₂ hr₂R hβ h1n h2n Y)
    have hle : ‖I₂ (X₁_seq n) (X₂_seq n) - I₂ X₁₀ X₂₀‖ ≤
        2 * Real.pi * r₁ * (2 * Real.pi * r₂ * δ) := by
      dsimp only [I₂]
      rw [← circleIntegral.integral_sub hint_outer_n hint_outer_0]
      exact circleIntegral.norm_integral_le_of_norm_le_const hr₁.le hinner_diff
    have hlt : 2 * Real.pi * r₁ * (2 * Real.pi * r₂ * δ) < ε := by
      have hmul_lt : (2 * Real.pi * r₁) * (2 * Real.pi * r₂) < D := by
        dsimp only [D]
        nlinarith [Real.pi_pos, hr₁, hr₂]
      calc 2 * Real.pi * r₁ * (2 * Real.pi * r₂ * δ)
          = ((2 * Real.pi * r₁) * (2 * Real.pi * r₂)) * δ := by ring
        _ < D * δ := mul_lt_mul_of_pos_right hmul_lt hδ
        _ = ε := mul_div_cancel₀ ε hD_pos.ne'
    exact hle.trans_lt hlt
  have htwo : ((2 * (Real.pi : ℂ) * I : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by simp [Real.pi_ne_zero, I_ne_zero])
  have hI_scaled := hI_tend.const_smul (((2 * (Real.pi : ℂ) * I : ℂ) ^ 2)⁻¹)
  have heq₀ : (((2 * (Real.pi : ℂ) * I : ℂ) ^ 2)⁻¹) • I₂ X₁₀ X₂₀ = gdoi β X₁₀ X₂₀ Y := by
    dsimp only [I₂, G, doubleCauchyIntegrand]
    rw [← circleIntegral_resolvent_gdoi hr₁ hr₁R hr₂ hr₂R hβ hX₁₀_r hX₂₀_r Y,
      inv_smul_smul₀ htwo]
  rw [heq₀] at hI_scaled
  refine hI_scaled.congr' ?_
  filter_upwards [hev₁, hev₂] with n h1n h2n
  dsimp only [I₂, G, doubleCauchyIntegrand]
  rw [← circleIntegral_resolvent_gdoi hr₁ hr₁R hr₂ hr₂R hβ h1n h2n Y, inv_smul_smul₀ htwo]

end ResolventAndCauchyGDOI

/-! ### 2. Theorem 9 and Lemma 6 -/

section Theorem9AndLemma6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Theorem 9: when `f` is analytic on `Metric.ball 0 R`
containing `eigFinset X₁₀ ∪ eigFinset X₂₀`, `gdoi (dividedDiff f) (X₁_seq n) (X₂_seq n) Y`
converges to `gdoi (dividedDiff f) X₁₀ X₂₀ Y` along `F`. -/
theorem tendsto_gdoi_dividedDiff {α : Type*} {F : Filter α}
    {X₁_seq X₂_seq : α → Matrix ι ι ℂ} {X₁₀ X₂₀ Y : Matrix ι ι ℂ}
    (hX₁ : Tendsto X₁_seq F (𝓝 X₁₀)) (hX₂ : Tendsto X₂_seq F (𝓝 X₂₀))
    {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R))
    (hX₁₀ : ∀ lam ∈ eigFinset X₁₀, ‖lam‖ < R)
    (hX₂₀ : ∀ lam ∈ eigFinset X₂₀, ‖lam‖ < R) :
    Tendsto (fun n ↦ gdoi (dividedDiff f) (X₁_seq n) (X₂_seq n) Y) F
      (𝓝 (gdoi (dividedDiff f) X₁₀ X₂₀ Y)) := by
  have hdd : AnalyticOnNhd ℂ (dividedDiff f) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R} :=
    fun p hp ↦ analyticAt_dividedDiff hf
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
  exact tendsto_gdoi_of_analyticOnNhd hX₁ hX₂ hR hR hdd hX₁₀ hX₂₀

/-- Independent two-limit formulation of Theorem 9 (`eq2:thm:GDOI continuity dd`):
`Tendsto (fun p ↦ gdoi (dividedDiff f) (X₁_seq p.1) (X₂_seq p.2) Y) (F₁ ×ˢ F₂)`. -/
theorem tendsto_gdoi_dividedDiff_prod {α₁ α₂ : Type*} {F₁ : Filter α₁} {F₂ : Filter α₂}
    {X₁_seq : α₁ → Matrix ι ι ℂ} {X₂_seq : α₂ → Matrix ι ι ℂ} {X₁₀ X₂₀ Y : Matrix ι ι ℂ}
    (hX₁ : Tendsto X₁_seq F₁ (𝓝 X₁₀)) (hX₂ : Tendsto X₂_seq F₂ (𝓝 X₂₀))
    {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R))
    (hX₁₀ : ∀ lam ∈ eigFinset X₁₀, ‖lam‖ < R)
    (hX₂₀ : ∀ lam ∈ eigFinset X₂₀, ‖lam‖ < R) :
    Tendsto (fun p : α₁ × α₂ ↦ gdoi (dividedDiff f) (X₁_seq p.1) (X₂_seq p.2) Y) (F₁ ×ˢ F₂)
      (𝓝 (gdoi (dividedDiff f) X₁₀ X₂₀ Y)) :=
  tendsto_gdoi_dividedDiff (hX₁.comp tendsto_fst) (hX₂.comp tendsto_snd) hR hf hX₁₀ hX₂₀

/-- Lemma 6(i): `Y ↦ gdoi β X₁ X₂ Y` is continuous
in Frobenius norm for arbitrary `β : ℂ × ℂ → ℂ` and `X₁, X₂ : Matrix ι ι ℂ`. -/
theorem tendsto_gdoi_of_tendsto_arg {α : Type*} {F : Filter α}
    (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) {Y_seq : α → Matrix ι ι ℂ} {Y₀ : Matrix ι ι ℂ}
    (hY : Tendsto Y_seq F (𝓝 Y₀)) :
    Tendsto (fun n ↦ gdoi β X₁ X₂ (Y_seq n)) F (𝓝 (gdoi β X₁ X₂ Y₀)) :=
  (gdoiLinearMap β X₁ X₂).continuous_of_finiteDimensional.continuousAt.tendsto.comp hY

/-- Lemma 6(ii) (`\label{lma:continuity ii and iii}`, Hermitian case): when `X₁, X₂` are Hermitian
and `β_seq n` converges uniformly to `β` on `eigFinset X₁ ×ˢ eigFinset X₂`,
`gdoi (β_seq n) X₁ X₂ Y → gdoi β X₁ X₂ Y`. -/
theorem tendsto_gdoi_of_tendsto_symbol_isHermitian {α : Type*} {F : Filter α}
    {β_seq : α → ℂ × ℂ → ℂ} {β : ℂ × ℂ → ℂ}
    {X₁ X₂ Y : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hβ : ∀ ε > 0, ∀ᶠ n in F, ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ‖β_seq n (lam₁, lam₂) - β (lam₁, lam₂)‖ ≤ ε) :
    Tendsto (fun n ↦ gdoi (β_seq n) X₁ X₂ Y) F (𝓝 (gdoi β X₁ X₂ Y)) := by
  refine tendsto_matrix_of_norm_sub_lt fun ε hε ↦ ?_
  let M : ℝ := ε / (2 * (‖Y‖ + 1))
  have hM : 0 < M := div_pos hε (by positivity)
  filter_upwards [hβ M hM] with n hn
  have hdiff : gdoi (β_seq n) X₁ X₂ Y - gdoi β X₁ X₂ Y =
      gdoi (fun p ↦ β_seq n p - β p) X₁ X₂ Y := by
    rw [gdoi_eq_convDOI_of_isHermitian _ hX₁ hX₂, gdoi_eq_convDOI_of_isHermitian _ hX₁ hX₂,
      gdoi_eq_convDOI_of_isHermitian _ hX₁ hX₂, convDOI_def, convDOI_def, convDOI_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
    rw [← sub_smul]
  rw [hdiff]
  have hle := gdoi_norm_le_of_isHermitian (fun p ↦ β_seq n p - β p) hX₁ hX₂ Y hM.le hn
  have hlt : M * ‖Y‖ < ε := by
    dsimp only [M]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg Y]
  exact hle.trans_lt hlt

/-- General non-Hermitian symbol continuity (Lemma 6(ii) jet form): if every partial derivative
`bivarPartialDeriv q₁ q₂ (β_seq n) lam₁ lam₂` appearing in `gdoi` converges to
`bivarPartialDeriv q₁ q₂ β lam₁ lam₂` along `F`, then `gdoi (β_seq n) X₁ X₂ Y → gdoi β X₁ X₂ Y`. -/
theorem tendsto_gdoi_of_tendsto_bivarPartialDeriv {α : Type*} {F : Filter α}
    {β_seq : α → ℂ × ℂ → ℂ} {β : ℂ × ℂ → ℂ} (X₁ X₂ Y : Matrix ι ι ℂ)
    (hβ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∀ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
      Tendsto (fun n ↦ bivarPartialDeriv q₁ q₂ (β_seq n) lam₁ lam₂) F
        (𝓝 (bivarPartialDeriv q₁ q₂ β lam₁ lam₂))) :
    Tendsto (fun n ↦ gdoi (β_seq n) X₁ X₂ Y) F (𝓝 (gdoi β X₁ X₂ Y)) := by
  simp_rw [gdoi_def]
  refine tendsto_finsetSum _ fun lam₁ hl₁ ↦ tendsto_finsetSum _ fun lam₂ hl₂ ↦
    tendsto_finsetSum _ fun q₁ hq₁ ↦ tendsto_finsetSum _ fun q₂ hq₂ ↦ ?_
  exact ((hβ lam₁ hl₁ lam₂ hl₂ q₁ hq₁ q₂ hq₂).div_const _).smul tendsto_const_nhds

/-- Holistic non-Hermitian Lemma 6(ii): for arbitrary
matrices `X₁, X₂, Y : Matrix ι ι ℂ` and an open set `D ⊆ ℂ × ℂ` containing
`eigFinset X₁ ×ˢ eigFinset X₂`, if `β_seq n` is eventually analytic on `D`, `β` is analytic on
`D`, and `TendstoUniformlyOn β_seq β F D`, then `gdoi (β_seq n) X₁ X₂ Y → gdoi β X₁ X₂ Y`. -/
theorem tendsto_gdoi_of_tendsto_symbol_analyticOnNhd {α : Type*} {F : Filter α}
    {β_seq : α → ℂ × ℂ → ℂ} {β : ℂ × ℂ → ℂ} (X₁ X₂ Y : Matrix ι ι ℂ)
    {D : Set (ℂ × ℂ)} (hD : IsOpen D)
    (hspec : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D)
    (hβ_seq : ∀ᶠ n in F, AnalyticOnNhd ℂ (β_seq n) D)
    (hβ : AnalyticOnNhd ℂ β D)
    (hunif : TendstoUniformlyOn β_seq β F D) :
    Tendsto (fun n ↦ gdoi (β_seq n) X₁ X₂ Y) F (𝓝 (gdoi β X₁ X₂ Y)) := by
  refine tendsto_gdoi_of_tendsto_bivarPartialDeriv X₁ X₂ Y fun lam₁ hl₁ lam₂ hl₂ q₁ _ q₂ _ ↦ ?_
  have hlamD : (lam₁, lam₂) ∈ D := hspec (by simp [hl₁, hl₂])
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD (lam₁, lam₂) hlamD
  let U : Set (ℂ × ℂ) := Metric.ball lam₁ (3 * r / 4) ×ˢ Metric.ball lam₂ (3 * r / 4)
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU_sub : U ⊆ D := fun p hp ↦ hball <| Metric.mem_ball.mpr <| by
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp.1).trans (by linarith))
      ((Metric.mem_ball.mp hp.2).trans (by linarith))
  have hcb_sub : Metric.closedBall lam₁ (r / 2) ×ˢ Metric.closedBall lam₂ (r / 2) ⊆ U :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith))
      (Metric.closedBall_subset_ball (by linarith))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let C : ℝ := (q₁.factorial : ℝ) * (q₂.factorial : ℝ) * ((r / 2)⁻¹ ^ q₁ * (r / 2)⁻¹ ^ q₂)
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hβ_seq, Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with n hβn hdist
  rw [dist_eq_norm, ← bivarPartialDeriv_sub (hβn (lam₁, lam₂) hlamD) (hβ (lam₁, lam₂) hlamD)]
  have hsub_an : AnalyticOnNhd ℂ (fun p ↦ β_seq n p - β p) U :=
    fun p hp ↦ (hβn p (hU_sub hp)).sub (hβ p (hU_sub hp))
  have hle := norm_bivarPartialDeriv_le hU_open hsub_an (half_pos hr) (half_pos hr) hcb_sub
    (fun p hp ↦ by
      have hd := hdist p (hU_sub hp)
      rw [dist_comm, dist_eq_norm] at hd
      exact hd.le) q₁ q₂
  have hlt : (q₁.factorial : ℝ) * (q₂.factorial : ℝ) *
      (δ * ((r / 2)⁻¹ ^ q₁ * (r / 2)⁻¹ ^ q₂)) < ε := by
    have heq : (q₁.factorial : ℝ) * (q₂.factorial : ℝ) *
        (δ * ((r / 2)⁻¹ ^ q₁ * (r / 2)⁻¹ ^ q₂)) = ε / 2 := by
      dsimp only [δ, C]; field_simp
    linarith
  exact hle.trans_lt hlt

/-- Explicit sup-norm formulation of holistic non-Hermitian Lemma 6(ii): if `sup_{p ∈ D} ‖β_seq
n p - β p‖ → 0` along `F` on an
open neighborhood `D` of `eigFinset X₁ ×ˢ eigFinset X₂` where `β_seq n` (eventually) and `β` are
analytic, then `gdoi (β_seq n) X₁ X₂ Y → gdoi β X₁ X₂ Y`. -/
theorem tendsto_gdoi_of_uniform_analyticOnNhd {α : Type*} {F : Filter α}
    {β_seq : α → ℂ × ℂ → ℂ} {β : ℂ × ℂ → ℂ} (X₁ X₂ Y : Matrix ι ι ℂ)
    {D : Set (ℂ × ℂ)} (hD : IsOpen D)
    (hspec : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D)
    (hβ_seq : ∀ᶠ n in F, AnalyticOnNhd ℂ (β_seq n) D)
    (hβ : AnalyticOnNhd ℂ β D)
    (hunif : ∀ ε > 0, ∀ᶠ n in F, ∀ p ∈ D, ‖β_seq n p - β p‖ ≤ ε) :
    Tendsto (fun n ↦ gdoi (β_seq n) X₁ X₂ Y) F (𝓝 (gdoi β X₁ X₂ Y)) := by
  refine tendsto_gdoi_of_tendsto_symbol_analyticOnNhd X₁ X₂ Y hD hspec hβ_seq hβ
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_)
  filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn p hp
  rw [dist_comm, dist_eq_norm]
  exact (hn p hp).trans_lt (half_lt_self hε)

private def ceNilpX₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

private lemma ce_nilp_gdoi_eval :
    eigFinset ceNilpX₁ = {0} ∧ eigFinset (0 : Matrix (Fin 2) (Fin 2) ℂ) = {0} ∧ ‖ceNilpX₁‖ = 1 ∧
    ∀ β : ℂ × ℂ → ℂ, β (0, 0) = 0 →
      gdoi β ceNilpX₁ 0 1 = bivarPartialDeriv 1 0 β 0 0 • ceNilpX₁ := by
  have hX₁sq : ceNilpX₁ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, ceNilpX₁, Matrix.mul_apply, Matrix.single]
  have heig₁ : eigFinset ceNilpX₁ = {0} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨l, hl⟩ := eigFinset_nonempty ceNilpX₁
        rwa [(isNilpotent_iff_eigFinset_subset_zero _).mp ⟨2, hX₁sq⟩ l hl] at hl,
     (isNilpotent_iff_eigFinset_subset_zero _).mp ⟨2, hX₁sq⟩⟩
  have heig₂ : eigFinset (0 : Matrix (Fin 2) (Fin 2) ℂ) = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨l, hl⟩ := eigFinset_nonempty (0 : Matrix (Fin 2) (Fin 2) ℂ)
          rwa [(isNilpotent_iff_eigFinset_subset_zero _).mp ⟨1, pow_one _⟩ l hl] at hl,
       (isNilpotent_iff_eigFinset_subset_zero _).mp ⟨1, pow_one _⟩⟩
  have hP₁ : spectralProj ceNilpX₁ 0 = 1 := by
    have h := sum_spectralProj ceNilpX₁; rwa [heig₁, Finset.sum_singleton] at h
  have hP₂ : spectralProj (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 1 := by
    have h := sum_spectralProj (0 : Matrix (Fin 2) (Fin 2) ℂ)
    rwa [heig₂, Finset.sum_singleton] at h
  have hsn₁ : spectralNilp ceNilpX₁ 0 = ceNilpX₁ := by
    simpa [hP₁] using spectralNilp_eq_sub_smul_mul_spectralProj ceNilpX₁ 0
  have hsn₂ : spectralNilp (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
    simpa [hP₂] using spectralNilp_eq_sub_smul_mul_spectralProj (0 : Matrix (Fin 2) (Fin 2) ℂ) 0
  have hidx₁ : nilpotencyClass (spectralNilp ceNilpX₁ 0) = 2 := by
    rw [hsn₁]; refine le_antisymm (Nat.sInf_le hX₁sq) ?_
    have hne1 : ceNilpX₁ ^ 1 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [ceNilpX₁, Matrix.single] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0)
    by_contra! hlt
    exact hne1 (pow_eq_zero_of_le (Nat.lt_succ_iff.mp hlt) (pow_nilpotencyClass ⟨2, hX₁sq⟩))
  have hidx₂ : nilpotencyClass (spectralNilp (0 : Matrix (Fin 2) (Fin 2) ℂ) 0) = 1 := by
    rw [hsn₂, nilpotencyClass_zero]
  have hX₁_norm : ‖ceNilpX₁‖ = 1 := by
    have hsq : ‖ceNilpX₁‖ ^ 2 = 1 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [ceNilpX₁, Matrix.single, Complex.normSq_apply]
    nlinarith [norm_nonneg ceNilpX₁]
  refine ⟨heig₁, heig₂, hX₁_norm, fun β hβ0 ↦ ?_⟩
  rw [gdoi_def, heig₁, heig₂, Finset.sum_singleton, Finset.sum_singleton, hidx₁, hidx₂]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, spectralFactor_zero,
    spectralFactor_of_ne_zero _ _ one_ne_zero, pow_one, hP₁, hP₂, hsn₁]
  have hb00 : bivarPartialDeriv 0 0 β 0 0 = 0 := by simpa [bivarPartialDeriv_def] using hβ0
  rw [hb00, zero_smul, zero_add]

private lemma not_tendsto_of_gdoi_eq_succ_smul {A_seq : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    {A₀ X₁ : Matrix (Fin 2) (Fin 2) ℂ} (hX₁ : ‖X₁‖ = 1)
    (heval : ∀ n : ℕ, A_seq n = ((n : ℂ) + 1) • X₁) :
    ¬ Tendsto A_seq atTop (𝓝 A₀) := by
  intro htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.norm (isOpen_Iio.mem_nhds (lt_add_one ‖A₀‖)))
  obtain ⟨M, hM⟩ := exists_nat_gt (‖A₀‖ + 1)
  have hlt : ‖A_seq (max N M)‖ < ‖A₀‖ + 1 := hN (max N M) (le_max_left N M)
  have hcast : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right N M)
  have hpos : (0 : ℝ) ≤ ((max N M : ℕ) : ℝ) + 1 := by positivity
  have hnorm : ‖A_seq (max N M)‖ = ((max N M : ℕ) : ℝ) + 1 := by
    rw [heval (max N M), norm_smul, hX₁, mul_one]
    simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] using
      Complex.norm_of_nonneg hpos
  linarith

/-- Counterexample showing that for non-Hermitian matrices with nilpotent parts (even with purely
real spectra `{0}`), uniform convergence of **entire** symbols on `ℝ × ℝ` alone does not imply
convergence of `gdoi`: taking `β_n(z₁, z₂) = (1 / (n + 1)) * sin ((n + 1)² z₁)` and `β₀ ≡ 0` on
`X₁ = Matrix.single 0 1 1`, `X₂ = 0`, `Y = 1`, every `β_n` and `β₀` is entire on `ℂ × ℂ` and
`‖β_n(x₁, x₂) - β₀(x₁, x₂)‖ ≤ 1 / (n + 1)` on `ℝ × ℝ`, yet `gdoi (β_n) X₁ X₂ Y = (n + 1) • X₁`
diverges as `n → ∞`. -/
theorem counterexample_lemma_continuity_symbol_nonHermitian :
    ∃ (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) (β_seq : ℕ → ℂ × ℂ → ℂ) (β₀ : ℂ × ℂ → ℂ),
      (∀ n : ℕ, AnalyticOnNhd ℂ (β_seq n) Set.univ) ∧
      AnalyticOnNhd ℂ β₀ Set.univ ∧
      ((eigFinset X₁ : Set ℂ) ⊆ Set.range Complex.ofReal ∧
        (eigFinset X₂ : Set ℂ) ⊆ Set.range Complex.ofReal) ∧
      (∀ (n : ℕ) (x₁ x₂ : ℝ), ‖β_seq n (x₁, x₂) - β₀ (x₁, x₂)‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      ¬ Tendsto (fun n ↦ gdoi (β_seq n) X₁ X₂ Y) atTop (𝓝 (gdoi β₀ X₁ X₂ Y)) := by
  let β_seq : ℕ → ℂ × ℂ → ℂ := fun n p ↦
    (1 / ((n : ℂ) + 1)) * Complex.sin (((n : ℂ) + 1) ^ 2 * p.1)
  let β₀ : ℂ × ℂ → ℂ := fun _ ↦ 0
  obtain ⟨heig₁, heig₂, hX₁_norm, hgdoi⟩ := ce_nilp_gdoi_eval
  refine ⟨ceNilpX₁, 0, 1, β_seq, β₀, ?_, fun _ _ ↦ analyticAt_const, ?_, ?_, ?_⟩
  · intro n p _
    exact analyticAt_const.mul
      ((Complex.differentiable_sin.analyticAt _).comp (analyticAt_const.mul analyticAt_fst))
  · refine ⟨?_, ?_⟩ <;> [rw [heig₁]; rw [heig₂]] <;>
      (rintro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
       exact ⟨0, by simp [hz]⟩)
  · intro n x₁ x₂
    dsimp only [β_seq, β₀]; rw [sub_zero, norm_mul]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hnc : ‖(1 / ((n : ℂ) + 1))‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_div, norm_one]; congr 1
      simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] using
        Complex.norm_of_nonneg hpos
    have harg : ((n : ℂ) + 1) ^ 2 * (x₁ : ℂ) = ((((n : ℝ) + 1) ^ 2 * x₁ : ℝ) : ℂ) := by
      push_cast; ring
    have hsin : ‖Complex.sin (((n : ℂ) + 1) ^ 2 * (x₁ : ℂ))‖ ≤ 1 := by
      rw [harg, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    rw [hnc]; exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq (mul_one _)
  · refine not_tendsto_of_gdoi_eq_succ_smul hX₁_norm fun n ↦ ?_
    rw [hgdoi (β_seq n) (by simp [β_seq]), bivarPartialDeriv_zero_right, iteratedDeriv_one]
    have hc_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hd_in : HasDerivAt (fun w₁ : ℂ ↦ ((n : ℂ) + 1) ^ 2 * w₁) (((n : ℂ) + 1) ^ 2 * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (((n : ℂ) + 1) ^ 2)
    have hd := ((Complex.hasDerivAt_sin (((n : ℂ) + 1) ^ 2 * 0)).comp 0 hd_in).const_mul
      (1 / ((n : ℂ) + 1))
    change HasDerivAt (fun w₁ : ℂ ↦ β_seq n (w₁, 0)) _ 0 at hd
    rw [hd.deriv, mul_zero, Complex.cos_zero, one_mul, mul_one]; congr 1; field_simp [hc_ne]

/-- Counterexample showing that global uniform convergence on all of `ℂ × ℂ` of continuous
(non-analytic) symbols fails to preserve `gdoi` on non-Hermitian matrices with nilpotent parts:
taking `β_n(z₁, z₂) = (n + 1) z₁ / (1 + (n + 1)⁴ ‖z₁‖²)` and `β₀ ≡ 0` on
`X₁ = Matrix.single 0 1 1`, `X₂ = 0`, `Y = 1`, we have `‖β_n(p) - β₀(p)‖ ≤ 1 / (n + 1)` for all
`p ∈ ℂ × ℂ`, yet `∂_{z₁} β_n(0, 0) = n + 1` so `gdoi (β_n) X₁ X₂ Y = (n + 1) • X₁` diverges. -/
theorem counterexample_lemma_continuity_symbol_global_continuous :
    ∃ (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) (β_seq : ℕ → ℂ × ℂ → ℂ) (β₀ : ℂ × ℂ → ℂ),
      ((∀ n : ℕ, Continuous (β_seq n)) ∧ Continuous β₀) ∧
      (∀ (n : ℕ) (p : ℂ × ℂ), ‖β_seq n p - β₀ p‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      ¬ Tendsto (fun n ↦ gdoi (β_seq n) X₁ X₂ Y) atTop (𝓝 (gdoi β₀ X₁ X₂ Y)) := by
  let β_seq : ℕ → ℂ × ℂ → ℂ := fun n p ↦
    ((n : ℂ) + 1) * p.1 / ((1 : ℂ) + (((n : ℝ) + 1) ^ 4 * ‖p.1‖ ^ 2 : ℝ))
  let β₀ : ℂ × ℂ → ℂ := fun _ ↦ 0
  obtain ⟨_, _, hX₁_norm, hgdoi⟩ := ce_nilp_gdoi_eval
  have hden_eq : ∀ (n : ℕ) (z : ℂ), (1 : ℂ) + (((n : ℝ) + 1) ^ 4 * ‖z‖ ^ 2 : ℝ) =
      ((1 + ((n : ℝ) + 1) ^ 4 * ‖z‖ ^ 2 : ℝ) : ℂ) := fun _ _ ↦ by push_cast; rfl
  have hden_ne : ∀ (n : ℕ) (z : ℂ), (1 : ℂ) + (((n : ℝ) + 1) ^ 4 * ‖z‖ ^ 2 : ℝ) ≠ 0 :=
    fun n z ↦ by rw [hden_eq, ne_eq, Complex.ofReal_eq_zero]; positivity
  refine ⟨ceNilpX₁, 0, 1, β_seq, β₀, ⟨?_, continuous_const⟩, ?_, ?_⟩
  · intro n
    refine Continuous.div (continuous_const.mul continuous_fst) ?_ fun p ↦ hden_ne n p.1
    exact continuous_const.add (Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)))
  · intro n p
    dsimp only [β_seq, β₀]; rw [sub_zero, hden_eq, norm_div, norm_mul, Complex.norm_real]
    let a : ℝ := (n : ℝ) + 1
    have ha : 0 < a := by positivity
    have hden_pos : 0 < 1 + a ^ 4 * ‖p.1‖ ^ 2 := by positivity
    have hnc : ‖((n : ℂ) + 1)‖ = a := by
      simpa [a, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] using
        Complex.norm_of_nonneg ha.le
    rw [hnc, Real.norm_of_nonneg hden_pos.le, div_le_div_iff₀ hden_pos ha]
    nlinarith [sq_nonneg (1 - a ^ 2 * ‖p.1‖), mul_nonneg (sq_nonneg a) (norm_nonneg p.1)]
  · refine not_tendsto_of_gdoi_eq_succ_smul hX₁_norm fun n ↦ ?_
    rw [hgdoi (β_seq n) (by simp [β_seq]), bivarPartialDeriv_zero_right, iteratedDeriv_one]
    have hd : HasDerivAt (fun w₁ : ℂ ↦ β_seq n (w₁, 0)) ((n : ℂ) + 1) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      let g : ℂ → ℂ := fun t ↦ ((n : ℂ) + 1) / ((1 : ℂ) + (((n : ℝ) + 1) ^ 4 * ‖t‖ ^ 2 : ℝ))
      have hg_cont : Continuous g := Continuous.div continuous_const
        (continuous_const.add (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.pow 2)))) (hden_ne n)
      have hg0 : g 0 = (n : ℂ) + 1 := by simp [g]
      have htend : Tendsto g (𝓝[≠] 0) (𝓝 ((n : ℂ) + 1)) :=
        hg0 ▸ (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine htend.congr'
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
      dsimp only [g, β_seq]
      have ht' : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Complex.ofReal_zero, add_zero, div_one, sub_zero, smul_eq_mul]
      field_simp [ht', hden_ne n t]
    rw [hd.deriv]

end Theorem9AndLemma6

/-! ### 3. Theorem 10: Continuity on Hermitian Matrices and Non-Analytic Counterexample -/

section Theorem10Continuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_bivar_poly_analytic_near (β : ℂ × ℂ → ℂ)
    (hβ : Continuous (fun p : ℝ × ℝ ↦ β ((p.1 : ℂ), (p.2 : ℂ))))
    {M ε : ℝ} (hε : 0 < ε) :
    ∃ βt : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ βt Set.univ ∧
      ∀ x y : ℝ, x ∈ Set.Icc (-M) M → y ∈ Set.Icc (-M) M →
        ‖βt ((x : ℂ), (y : ℂ)) - β ((x : ℂ), (y : ℂ))‖ < ε := by
  let S : Set C(ℝ × ℝ, ℝ) := {ContinuousMap.fst, ContinuousMap.snd}
  let A : Subalgebra ℝ C(ℝ × ℝ, ℝ) := Algebra.adjoin ℝ S
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      exact ⟨ContinuousMap.snd, ⟨ContinuousMap.snd,
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl), rfl⟩, h2⟩
    · exact ⟨ContinuousMap.fst, ⟨ContinuousMap.fst,
        Algebra.subset_adjoin (Set.mem_insert _ _), rfl⟩, h1⟩
  let K : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let f_re : C(ℝ × ℝ, ℝ) :=
    ⟨fun p ↦ (β ((p.1 : ℂ), (p.2 : ℂ))).re, Complex.continuous_re.comp hβ⟩
  let f_im : C(ℝ × ℝ, ℝ) :=
    ⟨fun p ↦ (β ((p.1 : ℂ), (p.2 : ℂ))).im, Complex.continuous_im.comp hβ⟩
  obtain ⟨g_re, hg_reA, hg_re_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep f_re hK (half_pos hε)
  obtain ⟨g_im, hg_imA, hg_im_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep f_im hK (half_pos hε)
  have hlift : ∀ g : C(ℝ × ℝ, ℝ), g ∈ A →
      ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G Set.univ ∧
        ∀ p : ℝ × ℝ, G ((p.1 : ℂ), (p.2 : ℂ)) = (g p : ℂ) := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Prod.fst, fun _ _ ↦ analyticAt_fst, fun _ ↦ rfl⟩
      · exact ⟨Prod.snd, fun _ _ ↦ analyticAt_snd, fun _ ↦ rfl⟩
    | algebraMap r =>
      exact ⟨fun _ ↦ (r : ℂ), fun _ _ ↦ analyticAt_const, fun _ ↦ rfl⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨Gx, hGx, hx⟩ := ihx
      obtain ⟨Gy, hGy, hy⟩ := ihy
      refine ⟨fun z ↦ Gx z + Gy z, fun z _ ↦ (hGx z trivial).add (hGy z trivial), fun p ↦ ?_⟩
      simp [hx p, hy p]
    | mul x y _ _ ihx ihy =>
      obtain ⟨Gx, hGx, hx⟩ := ihx
      obtain ⟨Gy, hGy, hy⟩ := ihy
      refine ⟨fun z ↦ Gx z * Gy z, fun z _ ↦ (hGx z trivial).mul (hGy z trivial), fun p ↦ ?_⟩
      simp [hx p, hy p]
  obtain ⟨G_re, hG_re, hre_eq⟩ := hlift g_re hg_reA
  obtain ⟨G_im, hG_im, him_eq⟩ := hlift g_im hg_imA
  refine ⟨fun z ↦ G_re z + I * G_im z,
    fun z _ ↦ (hG_re z trivial).add (analyticAt_const.mul (hG_im z trivial)),
    fun x y hx hy ↦ ?_⟩
  have hpt : (x, y) ∈ K := ⟨hx, hy⟩
  have hre : ‖g_re (x, y) - f_re (x, y)‖ < ε / 2 := hg_re_near (x, y) hpt
  have him : ‖g_im (x, y) - f_im (x, y)‖ < ε / 2 := hg_im_near (x, y) hpt
  have hsplit : (G_re ((x : ℂ), (y : ℂ)) + I * G_im ((x : ℂ), (y : ℂ))) -
      β ((x : ℂ), (y : ℂ)) =
      ((g_re (x, y) - f_re (x, y) : ℝ) : ℂ) +
        I * ((g_im (x, y) - f_im (x, y) : ℝ) : ℂ) := by
    rw [hre_eq (x, y), him_eq (x, y)]
    dsimp only [f_re, f_im, ContinuousMap.coe_mk]
    calc ((g_re (x, y) : ℂ) + I * (g_im (x, y) : ℂ)) - β (↑x, ↑y)
        = ((g_re (x, y) : ℂ) + I * (g_im (x, y) : ℂ)) -
            ((β (↑x, ↑y)).re + (β (↑x, ↑y)).im * I) := by rw [Complex.re_add_im]
      _ = _ := by push_cast; ring
  rw [hsplit]
  calc ‖((g_re (x, y) - f_re (x, y) : ℝ) : ℂ) + I * ((g_im (x, y) - f_im (x, y) : ℝ) : ℂ)‖
      ≤ ‖((g_re (x, y) - f_re (x, y) : ℝ) : ℂ)‖ +
          ‖I * ((g_im (x, y) - f_im (x, y) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖g_re (x, y) - f_re (x, y)‖ + ‖g_im (x, y) - f_im (x, y)‖ := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    _ < ε / 2 + ε / 2 := add_lt_add hre him
    _ = ε := add_halves ε

/-- Theorem 10 (`\label{thm:GDOI continuity}`, Hermitian case): for Hermitian matrices
`X₁_seq n → X₁₀` and `X₂_seq n → X₂₀` and any symbol `β : ℂ × ℂ → ℂ` continuous on `ℝ × ℝ`,
`gdoi β (X₁_seq n) (X₂_seq n) Y → gdoi β X₁₀ X₂₀ Y` in Frobenius norm. -/
theorem tendsto_gdoi_of_isHermitian {α : Type*} {F : Filter α}
    {X₁_seq X₂_seq : α → Matrix ι ι ℂ} {X₁₀ X₂₀ Y : Matrix ι ι ℂ}
    (hX₁ : Tendsto X₁_seq F (𝓝 X₁₀)) (hX₂ : Tendsto X₂_seq F (𝓝 X₂₀))
    (hHerm₁ : ∀ᶠ n in F, (X₁_seq n).IsHermitian) (hHerm₁₀ : X₁₀.IsHermitian)
    (hHerm₂ : ∀ᶠ n in F, (X₂_seq n).IsHermitian) (hHerm₂₀ : X₂₀.IsHermitian)
    {β : ℂ × ℂ → ℂ} (hβ : Continuous (fun p : ℝ × ℝ ↦ β ((p.1 : ℂ), (p.2 : ℂ)))) :
    Tendsto (fun n ↦ gdoi β (X₁_seq n) (X₂_seq n) Y) F (𝓝 (gdoi β X₁₀ X₂₀ Y)) := by
  by_cases hι : IsEmpty ι
  · exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  let M : ℝ := max (‖X₁₀‖ * ‖(1 : Matrix ι ι ℂ)‖) (‖X₂₀‖ * ‖(1 : Matrix ι ι ℂ)‖) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (le_max_of_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))) one_pos
  have hX₁₀_M : ∀ lam ∈ eigFinset X₁₀, lam ∈ Metric.ball (0 : ℂ) M := fun lam hl ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hle := spectrum.norm_le_norm_mul_of_mem (mem_eigFinset_iff.mp hl)
    have hm : ‖X₁₀‖ * ‖(1 : Matrix ι ι ℂ)‖ < M := by
      dsimp only [M]
      linarith [le_max_left (‖X₁₀‖ * ‖(1 : Matrix ι ι ℂ)‖) (‖X₂₀‖ * ‖(1 : Matrix ι ι ℂ)‖)]
    exact hle.trans_lt hm
  have hX₂₀_M : ∀ lam ∈ eigFinset X₂₀, lam ∈ Metric.ball (0 : ℂ) M := fun lam hl ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hle := spectrum.norm_le_norm_mul_of_mem (mem_eigFinset_iff.mp hl)
    have hm : ‖X₂₀‖ * ‖(1 : Matrix ι ι ℂ)‖ < M := by
      dsimp only [M]
      linarith [le_max_right (‖X₁₀‖ * ‖(1 : Matrix ι ι ℂ)‖) (‖X₂₀‖ * ‖(1 : Matrix ι ι ℂ)‖)]
    exact hle.trans_lt hm
  have hev₁ := eventually_eigFinset_subset_ball_of_tendsto hX₁ hM hX₁₀_M
  have hev₂ := eventually_eigFinset_subset_ball_of_tendsto hX₂ hM hX₂₀_M
  refine tendsto_matrix_of_norm_sub_lt fun ε hε ↦ ?_
  let δ : ℝ := ε / (3 * (‖Y‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨βt, hβt_an, hβt_near⟩ := exists_bivar_poly_analytic_near β hβ (M := M) hδ
  have h_unif : ∀ {A B : Matrix ι ι ℂ}, A.IsHermitian → B.IsHermitian →
      (∀ lam ∈ eigFinset A, lam ∈ Metric.ball (0 : ℂ) M) →
      (∀ lam ∈ eigFinset B, lam ∈ Metric.ball (0 : ℂ) M) →
      ‖gdoi β A B Y - gdoi βt A B Y‖ ≤ δ * ‖Y‖ := by
    intro A B hA hB hAM hBM
    have hdiff : gdoi β A B Y - gdoi βt A B Y = gdoi (fun p ↦ β p - βt p) A B Y := by
      rw [gdoi_eq_convDOI_of_isHermitian _ hA hB, gdoi_eq_convDOI_of_isHermitian _ hA hB,
        gdoi_eq_convDOI_of_isHermitian _ hA hB, convDOI_def, convDOI_def, convDOI_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
      rw [← sub_smul]
    rw [hdiff]
    refine gdoi_norm_le_of_isHermitian (fun p ↦ β p - βt p) hA hB Y hδ.le fun l₁ hl₁ l₂ hl₂ ↦ ?_
    have him1 := im_eq_zero_of_mem_eigFinset_of_isHermitian hA hl₁
    have him2 := im_eq_zero_of_mem_eigFinset_of_isHermitian hB hl₂
    have hl1_eq : (l₁.re : ℂ) = l₁ := Complex.ext rfl (by simp [him1])
    have hl2_eq : (l₂.re : ℂ) = l₂ := Complex.ext rfl (by simp [him2])
    have hx1 : l₁.re ∈ Set.Icc (-M) M := by
      have hm := hAM l₁ hl₁
      rw [Metric.mem_ball, dist_zero_right] at hm
      have hre : |l₁.re| ≤ ‖l₁‖ := Complex.abs_re_le_norm l₁
      exact abs_le.mp (hre.trans hm.le)
    have hx2 : l₂.re ∈ Set.Icc (-M) M := by
      have hm := hBM l₂ hl₂
      rw [Metric.mem_ball, dist_zero_right] at hm
      have hre : |l₂.re| ≤ ‖l₂‖ := Complex.abs_re_le_norm l₂
      exact abs_le.mp (hre.trans hm.le)
    rw [← hl1_eq, ← hl2_eq, norm_sub_rev]
    exact (hβt_near l₁.re l₂.re hx1 hx2).le
  have hβt_tend := tendsto_gdoi_of_analyticOnNhd hX₁ hX₂ hM hM (Y := Y)
    (fun p _ ↦ hβt_an p trivial)
    (fun l hl ↦ by simpa [Metric.mem_ball, dist_zero_right] using hX₁₀_M l hl)
    (fun l hl ↦ by simpa [Metric.mem_ball, dist_zero_right] using hX₂₀_M l hl)
  have hev_mid : ∀ᶠ n in F, ‖gdoi βt (X₁_seq n) (X₂_seq n) Y - gdoi βt X₁₀ X₂₀ Y‖ < ε / 3 := by
    have hnorm : Tendsto (fun n ↦ ‖gdoi βt (X₁_seq n) (X₂_seq n) Y - gdoi βt X₁₀ X₂₀ Y‖)
        F (𝓝 ‖gdoi βt X₁₀ X₂₀ Y - gdoi βt X₁₀ X₂₀ Y‖) :=
      (hβt_tend.sub tendsto_const_nhds).norm
    rw [sub_self, norm_zero] at hnorm
    exact hnorm (isOpen_Iio.mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
  filter_upwards [hHerm₁, hHerm₂, hev₁, hev₂, hev_mid] with n h1h h2h h1m h2m hmid
  have hp1 : ‖gdoi β (X₁_seq n) (X₂_seq n) Y - gdoi βt (X₁_seq n) (X₂_seq n) Y‖ ≤ δ * ‖Y‖ :=
    h_unif h1h h2h h1m h2m
  have hp3 : ‖gdoi βt X₁₀ X₂₀ Y - gdoi β X₁₀ X₂₀ Y‖ ≤ δ * ‖Y‖ := by
    rw [norm_sub_rev]
    exact h_unif hHerm₁₀ hHerm₂₀ hX₁₀_M hX₂₀_M
  have hδY : δ * ‖Y‖ < ε / 3 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) three_pos]
    nlinarith [norm_nonneg Y]
  calc ‖gdoi β (X₁_seq n) (X₂_seq n) Y - gdoi β X₁₀ X₂₀ Y‖
      = ‖(gdoi β (X₁_seq n) (X₂_seq n) Y - gdoi βt (X₁_seq n) (X₂_seq n) Y +
            (gdoi βt (X₁_seq n) (X₂_seq n) Y - gdoi βt X₁₀ X₂₀ Y)) +
          (gdoi βt X₁₀ X₂₀ Y - gdoi β X₁₀ X₂₀ Y)‖ := by
        congr 1; abel
    _ ≤ ‖gdoi β (X₁_seq n) (X₂_seq n) Y - gdoi βt (X₁_seq n) (X₂_seq n) Y +
            (gdoi βt (X₁_seq n) (X₂_seq n) Y - gdoi βt X₁₀ X₂₀ Y)‖ +
          ‖gdoi βt X₁₀ X₂₀ Y - gdoi β X₁₀ X₂₀ Y‖ := norm_add_le _ _
    _ ≤ ‖gdoi β (X₁_seq n) (X₂_seq n) Y - gdoi βt (X₁_seq n) (X₂_seq n) Y‖ +
          ‖gdoi βt (X₁_seq n) (X₂_seq n) Y - gdoi βt X₁₀ X₂₀ Y‖ +
          ‖gdoi βt X₁₀ X₂₀ Y - gdoi β X₁₀ X₂₀ Y‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (hp1.trans_lt hδY) hmid)
        (hp3.trans_lt hδY)
    _ = ε := by ring

/-- Independent two-limit formulation of Theorem 10 (`eq2:thm:GDOI continuity`) for Hermitian
matrices. -/
theorem tendsto_gdoi_of_isHermitian_prod {α₁ α₂ : Type*} {F₁ : Filter α₁} {F₂ : Filter α₂}
    {X₁_seq : α₁ → Matrix ι ι ℂ} {X₂_seq : α₂ → Matrix ι ι ℂ} {X₁₀ X₂₀ Y : Matrix ι ι ℂ}
    (hX₁ : Tendsto X₁_seq F₁ (𝓝 X₁₀)) (hX₂ : Tendsto X₂_seq F₂ (𝓝 X₂₀))
    (hHerm₁ : ∀ᶠ n in F₁, (X₁_seq n).IsHermitian) (hHerm₁₀ : X₁₀.IsHermitian)
    (hHerm₂ : ∀ᶠ n in F₂, (X₂_seq n).IsHermitian) (hHerm₂₀ : X₂₀.IsHermitian)
    {β : ℂ × ℂ → ℂ} (hβ : Continuous (fun p : ℝ × ℝ ↦ β ((p.1 : ℂ), (p.2 : ℂ)))) :
    Tendsto (fun p : α₁ × α₂ ↦ gdoi β (X₁_seq p.1) (X₂_seq p.2) Y) (F₁ ×ˢ F₂)
      (𝓝 (gdoi β X₁₀ X₂₀ Y)) :=
  tendsto_gdoi_of_isHermitian (hX₁.comp tendsto_fst) (hX₂.comp tendsto_snd)
    ((hHerm₁.comap Prod.fst).filter_mono inf_le_left) hHerm₁₀
    ((hHerm₂.comap Prod.snd).filter_mono inf_le_right) hHerm₂₀ hβ

private lemma ce_upper_spectral {c : ℂ} (hc : c ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![c, 1], ![0, 0]]
    eigFinset A = {0, c} ∧
    spectralNilp A 0 = 0 ∧
    spectralNilp A c = 0 ∧
    spectralProj A c = c⁻¹ • A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![c, 1], ![0, 0]]
  have heig : eigFinset A = {0, c} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_insert, Finset.mem_singleton]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = z * (z - c) := by
      simp [A, Matrix.det_fin_two]; ring
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero]
  have hA1 : A * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two]
  have hA2 : (A - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two]
  have hnilp0 : (spectralNilp A 0) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp A 0)
  have hnilpc : (spectralNilp A c) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp A c)
  have hN0 : spectralNilp A 0 = 0 := by
    have hkill : spectralNilp A 0 * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, zero_smul, sub_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc A, (commute_self_spectralProj A 0).eq, Matrix.mul_assoc, hA1, mul_zero]
    have hP0_mul : A * spectralProj A 0 = spectralNilp A 0 := by
      simpa only [zero_smul, zero_add] using mul_spectralProj_eq A 0
    have hkill' : spectralNilp A 0 * (c • spectralProj A 0 - spectralNilp A 0) = 0 := by
      calc spectralNilp A 0 * (c • spectralProj A 0 - spectralNilp A 0)
          = spectralNilp A 0 * ((c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) * spectralProj A 0) := by
            rw [sub_mul, smul_mul_assoc, one_mul, hP0_mul]
        _ = (spectralNilp A 0 * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)) * spectralProj A 0 := by
            rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_sub, mul_smul_comm, spectralNilp_mul_spectralProj A 0 0, ite_eq_left rfl, ← sq,
      hnilp0, sub_zero] at hkill'
    calc spectralNilp A 0 = c⁻¹ • (c • spectralNilp A 0) := by rw [inv_smul_smul₀ hc]
      _ = 0 := by rw [hkill', smul_zero]
  have hNc : spectralNilp A c = 0 := by
    have hkill : spectralNilp A c * A = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (A - c • 1),
        ((commute_self_spectralProj A c).sub_left (Commute.one_left _ |>.smul_left _)).eq,
        Matrix.mul_assoc, hA2, mul_zero]
    have hPc_mul : A * spectralProj A c = c • spectralProj A c + spectralNilp A c :=
      mul_spectralProj_eq A c
    have hkill' : spectralNilp A c * (c • spectralProj A c + spectralNilp A c) = 0 := by
      rw [← hPc_mul, ← Matrix.mul_assoc, hkill, zero_mul]
    rw [mul_add, mul_smul_comm, spectralNilp_mul_spectralProj A c c, ite_eq_left rfl, ← sq,
      hnilpc, add_zero] at hkill'
    calc spectralNilp A c = c⁻¹ • (c • spectralNilp A c) := by rw [inv_smul_smul₀ hc]
      _ = 0 := by rw [hkill', smul_zero]
  have hPc : spectralProj A c = c⁻¹ • A := by
    have hX := eq_sum_spectralProj_add_sum_spectralNilp A
    rw [heig, Finset.sum_pair hc.symm, Finset.sum_pair hc.symm, zero_smul, hN0, hNc, add_zero,
      zero_add, add_zero] at hX
    calc spectralProj A c = c⁻¹ • (c • spectralProj A c) := by rw [inv_smul_smul₀ hc]
      _ = c⁻¹ • A := by rw [← hX]
  exact ⟨heig, hN0, hNc, hPc⟩

/-- Counterexample showing that Theorem 10 fails for non-Hermitian matrices when the symbol `β` is
continuous but not analytic near the limit spectrum, even when every approximating matrix `X₁_seq n`
is diagonalizable with simple eigenvalues: with `β (z₁, z₂) = Real.sqrt ‖z₁‖`,
`X₁_seq n = !![1 / (n + 1), 1; 0, 0] → !![0, 1; 0, 0]`, `X₂_seq n = 0`, `Y = 1`, we have
`‖gdoi β (X₁_seq n) (X₂_seq n) Y‖ ≥ Real.sqrt (n + 1) → ∞`, so it cannot converge to any limit. -/
theorem counterexample_thm_continuity_nonanalytic_nonHermitian :
    ∃ (X₁_seq X₂_seq : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (X₁₀ X₂₀ Y : Matrix (Fin 2) (Fin 2) ℂ)
      (β : ℂ × ℂ → ℂ),
      Continuous β ∧
      Tendsto X₁_seq atTop (𝓝 X₁₀) ∧
      Tendsto X₂_seq atTop (𝓝 X₂₀) ∧
      (∀ n lam₁, lam₁ ∈ eigFinset (X₁_seq n) → spectralNilp (X₁_seq n) lam₁ = 0) ∧
      (∀ n lam₂, lam₂ ∈ eigFinset (X₂_seq n) → spectralNilp (X₂_seq n) lam₂ = 0) ∧
      (∀ n : ℕ, Real.sqrt ((n : ℝ) + 1) ≤ ‖gdoi β (X₁_seq n) (X₂_seq n) Y‖) ∧
      ∀ L : Matrix (Fin 2) (Fin 2) ℂ,
        ¬ Tendsto (fun n ↦ gdoi β (X₁_seq n) (X₂_seq n) Y) atTop (𝓝 L) := by
  let X₁_seq : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n ↦ Matrix.of ![![1 / ((n : ℂ) + 1), 1], ![0, 0]]
  let X₂_seq : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
  let X₁₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let X₂₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
  let Y : Matrix (Fin 2) (Fin 2) ℂ := 1
  let β : ℂ × ℂ → ℂ := fun p ↦ (Real.sqrt ‖p.1‖ : ℂ)
  have hβ_cont : Continuous β :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_norm.comp continuous_fst))
  have hc_ne : ∀ n : ℕ, (1 / ((n : ℂ) + 1)) ≠ 0 := fun n ↦
    one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have hX₁_tend : Tendsto X₁_seq atTop (𝓝 X₁₀) := by
    have h00 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℂ) + 1)) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℂ)) := by
        simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hr
      have heq : (Complex.ofReal ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ 1 / ((n : ℂ) + 1) := by ext n; dsimp only [Function.comp_def]; push_cast; rfl
      rwa [heq] at hc
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> [simpa [X₁_seq, X₁₀] using h00; simp [X₁_seq, X₁₀];
      simp [X₁_seq, X₁₀]; simp [X₁_seq, X₁₀]]
  have hnorm_ge : ∀ n : ℕ, Real.sqrt ((n : ℝ) + 1) ≤ ‖gdoi β (X₁_seq n) (X₂_seq n) Y‖ := by
    intro n
    let c : ℂ := 1 / ((n : ℂ) + 1)
    obtain ⟨heig, hN0, hNc, hPc⟩ := ce_upper_spectral (hc_ne n)
    have hXeq : X₁_seq n = Matrix.of ![![c, 1], ![0, 0]] := rfl
    have heig2 : eigFinset (X₂_seq n) = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨l, hl⟩ := eigFinset_nonempty (X₂_seq n)
          rwa [(isNilpotent_iff_eigFinset_subset_zero _).mp ⟨1, pow_one _⟩ l hl] at hl,
       (isNilpotent_iff_eigFinset_subset_zero _).mp ⟨1, pow_one _⟩⟩
    have hP₂ : spectralProj (X₂_seq n) 0 = 1 := by
      have h := sum_spectralProj (X₂_seq n); rwa [heig2, Finset.sum_singleton] at h
    have hN₂ : spectralNilp (X₂_seq n) 0 = 0 :=
      spectralNilp_eq_zero_of_isHermitian Matrix.isHermitian_zero 0
    have hidx1 : ∀ lam ∈ eigFinset (X₁_seq n),
        nilpotencyClass (spectralNilp (X₁_seq n) lam) = 1 := fun lam hl ↦ by
      rw [hXeq, heig, Finset.mem_insert, Finset.mem_singleton] at hl
      exact nilpotencyClass_eq_one.mpr (by rcases hl with rfl | rfl; exacts [hN0, hNc])
    have hidx2 : nilpotencyClass (spectralNilp (X₂_seq n) 0) = 1 := by
      rw [hN₂, nilpotencyClass_zero]
    have hg : gdoi β (X₁_seq n) (X₂_seq n) Y = (Real.sqrt ‖c‖ : ℂ) • (c⁻¹ • X₁_seq n) := by
      rw [gdoi_def, heig2]; simp_rw [Finset.sum_singleton]
      have hs : ∀ lam₁ ∈ eigFinset (X₁_seq n),
          (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp (X₁_seq n) lam₁)),
            ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp (X₂_seq n) 0)),
              (bivarPartialDeriv q₁ q₂ β lam₁ 0 /
                ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
                (spectralFactor (X₁_seq n) lam₁ q₁ * Y * spectralFactor (X₂_seq n) 0 q₂)) =
          β (lam₁, 0) • spectralProj (X₁_seq n) lam₁ := fun lam₁ hl₁ ↦ by
        rw [hidx1 lam₁ hl₁, hidx2]; simp [spectralFactor_zero, hP₂, Y]
      have hβ0 : β (0, 0) = 0 := by simp [β]
      rw [Finset.sum_congr rfl hs, hXeq, heig, Finset.sum_pair (hc_ne n).symm, hβ0, zero_smul,
        zero_add, hPc, ← hXeq]
    have h01 : ‖(gdoi β (X₁_seq n) (X₂_seq n) Y) 0 1‖ = Real.sqrt ((n : ℝ) + 1) := by
      rw [hg]
      simp only [Matrix.smul_apply, smul_eq_mul, X₁_seq, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, c]
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hc_norm : ‖(1 / ((n : ℂ) + 1))‖ = 1 / ((n : ℝ) + 1) := by
        rw [norm_div, norm_one]; congr 1
        simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] using
          Complex.norm_of_nonneg hpos.le
      have hc_inv_norm : ‖(1 / ((n : ℂ) + 1))⁻¹‖ = (n : ℝ) + 1 := by
        rw [norm_inv, hc_norm, one_div, inv_inv]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hc_norm,
        hc_inv_norm]
      calc Real.sqrt (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1)
          = (1 / Real.sqrt ((n : ℝ) + 1)) *
              (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.mul_self_sqrt hpos.le]
        _ = Real.sqrt ((n : ℝ) + 1) := by field_simp
    exact h01 ▸ Matrix.norm_apply_le_frobenius_norm _ 0 1
  refine ⟨X₁_seq, X₂_seq, X₁₀, X₂₀, Y, β, hβ_cont, hX₁_tend, tendsto_const_nhds, ?_, ?_,
    hnorm_ge, ?_⟩
  · intro n lam₁ hl₁
    obtain ⟨heig, hN0, hNc, _⟩ := ce_upper_spectral (hc_ne n)
    change eigFinset (X₁_seq n) = {0, 1 / ((n : ℂ) + 1)} at heig
    rw [heig, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rcases hl₁ with rfl | rfl <;> assumption
  · intro n _ _; exact spectralNilp_eq_zero_of_isHermitian Matrix.isHermitian_zero _
  · intro L htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.norm (isOpen_Iio.mem_nhds (lt_add_one ‖L‖)))
    obtain ⟨M, hM⟩ := exists_nat_gt ((‖L‖ + 1) ^ 2)
    have hlt : ‖gdoi β (X₁_seq (max N M)) (X₂_seq (max N M)) Y‖ < ‖L‖ + 1 :=
      hN (max N M) (le_max_left N M)
    have hcast : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right N M)
    have h2 : ‖L‖ + 1 ≤ Real.sqrt (((max N M : ℕ) : ℝ) + 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith [h2.trans (hnorm_ge (max N M))]

end Theorem10Continuity

end Papers.arxiv_2503_16239
