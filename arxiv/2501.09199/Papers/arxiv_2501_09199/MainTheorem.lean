module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.ArcsineEquilibrium
public import Papers.arxiv_2501_09199.ContourEstimate

import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Main Theorem: Weak-* Limit of Iterated-Derivative Zero-Counting Measures

Proof of `Theorem mainthm0` (`main.tex:181-200`, completed at `main.tex:442-443`) of
Martínez-Finkelshtein and Rakhmanov (2025), *"Weighted equilibrium and the flow of derivatives of
polynomials"*, `arXiv:2501.09199`.

## Main declarations

* `Papers.arxiv_2501_09199.instIsFiniteMeasureMuTMeasure`: finiteness of `muTMeasure t`.
* `Papers.arxiv_2501_09199.mainthm0`: for any sequence `Q n` of degree-`n` polynomials with all
  roots in `[-1, 1]` whose zero-counting measures `σ_{n, 0}` converge weak-* to the arcsine law
  `equilibriumArcsineMeasure`, and any `k n / n → t ∈ [0, 1)`, the iterated-derivative
  zero-counting measures `σ_{n, k n}` converge weak-* to `muTMeasure t`, which is absolutely
  continuous with respect to Lebesgue measure with explicit density `\eqref{eqArcsine}` supported
  on `[-√(1 - t²), √(1 - t²)]`.
* `Papers.arxiv_2501_09199.exists_mainthm0_witness`: non-vacuity witness showing the hypotheses of
  `mainthm0` hold jointly on the Chebyshev polynomials `T_n` with `k n = ⌊t * n⌋₊`.

## Source correspondence

Formalizes `Theorem \ref{mainthm0}` (`\eqref{arcsined}`, `\eqref{eq:defSigmaNK}`,
`\eqref{eqArcsine}`, `main.tex:181-200` and `main.tex:442-443`) of
`main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Polynomial ProbabilityTheory Set TauCeti Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-- For every `t : ℝ`, `muTMeasure t` is a finite Borel measure on `ℝ`. -/
noncomputable instance instIsFiniteMeasureMuTMeasure (t : ℝ) : IsFiniteMeasure (muTMeasure t) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [muTMeasure_zero]; infer_instance
  · obtain ⟨c, hc⟩ := muTMeasure_le_smul_uniformMeasure (abs_pos.2 ht0)
    have heq : muTMeasure |t| = muTMeasure t := by
      rw [muTMeasure_def, muTMeasure_def]
      congr 1; ext x; simp [muTDensity_def, sq_abs]
    rw [← heq]
    exact isFiniteMeasure_of_le_smul_uniformMeasure hc

/-- **Main Theorem** (`Theorem \ref{mainthm0}`, `\eqref{eqArcsine}`):
if `(Q n).natDegree = n` eventually, all roots of `Q n` lie in `deltaSet = [-1, 1]`, the
zero-counting measures `σ_{n, 0}` converge weak-* to `equilibriumArcsineMeasure`, and
`k n / n → t ∈ [0, 1)`, then `σ_{n, k n}` converges weak-* to `muTMeasure t`, which is
absolutely continuous with density `muTDensity t` (`(1/π) √(1 - t² - x²) / (1 - x²)`) supported on
`[-√(1 - t²), √(1 - t²)]`. -/
theorem mainthm0 {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨equilibriumArcsineMeasure, inferInstance⟩))
    {k : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) (k n), inferInstance⟩)
      atTop (𝓝 ⟨muTMeasure t, inferInstance⟩) ∧
      muTMeasure t ≪ volume ∧
      muTMeasure t = volume.withDensity (fun x ↦ ENNReal.ofReal (muTDensity t x)) ∧
      muTMeasure t (Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)))ᶜ = 0 ∧
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        muTDensity t x = Real.pi⁻¹ * (Real.sqrt (1 - t ^ 2 - x ^ 2) / (1 - x ^ 2)) := by
  have hident := identifyEquilibrium_muT ht.1 ht.2
  refine ⟨?_, ?_, muTMeasure_def t, muTMeasure_compl_Icc_sqrt_eq_zero t,
    fun x hx ↦ by simp [muTDensity_def, hx]⟩
  · let μs : ℕ → Measure ℝ := fun n ↦ realIteratedDerivMeasure (Q n) (k n)
    let τs : ℕ → ℝ := fun n ↦ (μs n).real Set.univ
    have hlt1 : ∀ᶠ n in atTop, (k n : ℝ) / (n : ℝ) < 1 := hk (Iio_mem_nhds ht.2)
    have hev_kn : ∀ᶠ n in atTop, 0 < (Q n).natDegree ∧ k n ≤ (Q n).natDegree := by
      filter_upwards [hdeg, hlt1, eventually_ge_atTop 1] with n hdn hkn hn1
      rw [hdn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
      have hkn_lt : (k n : ℝ) < (n : ℝ) := (div_lt_one hn_pos).1 hkn
      exact ⟨hn1, Nat.le_of_lt (Nat.cast_lt.1 hkn_lt)⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_kn
    have hτ_tend : Tendsto τs atTop (𝓝 (1 - t)) := by
      have h1mt : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / n) atTop (𝓝 (1 - t)) :=
        tendsto_const_nhds.sub hk
      refine h1mt.congr' ?_
      filter_upwards [hdeg, hev_kn] with n hdn ⟨hdpos, hkn⟩
      dsimp only [τs, μs]
      have hkn' : k n ≤ n := hkn.trans_eq hdn
      rw [realIteratedDerivMeasure_univ hdpos hkn, hdn, Nat.cast_sub hkn']
      have hn_ne : (n : ℝ) ≠ 0 := by
        rw [hdn] at hdpos; exact Nat.cast_ne_zero.2 hdpos.ne'
      field_simp [hn_ne]
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
    change Tendsto (fun n ↦ ∫ x : ℝ, g x ∂(μs n)) atTop (𝓝 (∫ x : ℝ, g x ∂(muTMeasure t)))
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose next_idx hnext_ge hnext_bad using hbad
    let s : ℕ → ℕ := Nat.rec (next_idx N₀) (fun _ prev ↦ next_idx (prev + 1))
    have hs_ge : ∀ m : ℕ, N₀ ≤ s m := by
      intro m
      induction m with
      | zero => exact hnext_ge N₀
      | succ m ih => exact ih.trans ((Nat.le_succ (s m)).trans (hnext_ge (s m + 1)))
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun m ↦ hnext_ge (s m + 1)
    have hs_bad : ∀ m : ℕ, ε ≤ dist (∫ x : ℝ, g x ∂(μs (s m))) (∫ x : ℝ, g x ∂(muTMeasure t)) :=
      fun m ↦ by
        cases m with
        | zero => exact hnext_bad N₀
        | succ m => exact hnext_bad (s m + 1)
    have hsupp_s : ∀ m : ℕ, IsMassSupported (τs (s m)) (μs (s m)) deltaSet := fun m ↦ by
      refine (isMassSupported_iff _ _ _).2 ⟨measureReal_nonneg, inferInstance, ?_,
        realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots (s m)) (k (s m))⟩
      rw [show τs (s m) = (μs (s m)).real Set.univ from rfl, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hτs_tend : Tendsto (fun m ↦ τs (s m)) atTop (𝓝 (1 - t)) :=
      hτ_tend.comp hs_mono.tendsto_atTop
    obtain ⟨s', ν, hs', hν_supp, hν_tend⟩ :=
      exists_subseq_tendsto_isMassSupported hsupp_s hτs_tend (sub_nonneg.2 ht.2.le)
    have : IsFiniteMeasure ν := hν_supp.isFiniteMeasure
    let s₂ : ℕ → ℕ := s ∘ s'
    have hs₂ : StrictMono s₂ := hs_mono.comp hs'
    have hν_tend' : Tendsto (β := FiniteMeasure ℝ)
        (fun m ↦ ⟨realIteratedDerivMeasure (Q (s₂ m)) (k (s₂ m)), inferInstance⟩)
        atTop (𝓝 ⟨ν, inferInstance⟩) := by
      simpa [s₂, μs, Function.comp_def] using hν_tend
    obtain ⟨E, hE_cap, hE_bd⟩ := lowerEstimate_arcsine hdeg hroots hσ₀ ht hk hs₂ hν_tend'
    have hν_eq_eqm : ν = weightedEquilibriumMeasure (1 - t) (phiField t) := by
      refine eq_weightedEquilibriumMeasure_of_qe_le (sub_pos.2 ht.2)
        (isContinuousField_phiField ht.1) hν_supp ⟨E, hE_cap, fun x hx ↦ ?_⟩
      rw [hident.2]
      exact hE_bd x hx
    have hν_eq_μt : ν = muTMeasure t := hν_eq_eqm.trans hident.1.symm
    have hlim_g := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hν_tend') g
    change Tendsto (fun m ↦ ∫ x : ℝ, g x ∂(μs (s₂ m))) atTop (𝓝 (∫ x : ℝ, g x ∂ν)) at hlim_g
    rw [hν_eq_μt] at hlim_g
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim_g ε hε
    exact not_lt_of_ge (hs_bad (s' M)) (hM M le_rfl)
  · rw [muTMeasure_def]; exact withDensity_absolutelyContinuous _ _

private noncomputable def chebyshevAngle (n j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ))

private lemma chebyshevAngle_mem_Ioo {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    chebyshevAngle n j ∈ Set.Ioo 0 Real.pi := by
  dsimp only [chebyshevAngle]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (2 : ℝ) * j + 1 < 2 * n := by
    have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    linarith
  exact ⟨div_pos (mul_pos (by positivity) Real.pi_pos) (by positivity),
    (div_lt_iff₀ (by positivity)).2 (by nlinarith [Real.pi_pos])⟩

private lemma chebyshevAngle_injOn (n : ℕ) (hn : 0 < n) :
    Set.InjOn (fun j ↦ (Real.cos (chebyshevAngle n j) : ℂ)) (Finset.range n) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hcos : Real.cos (chebyshevAngle n j₁) = Real.cos (chebyshevAngle n j₂) :=
    Complex.ofReal_injective heq
  have hm₁ := Set.Ioo_subset_Icc_self (chebyshevAngle_mem_Ioo hn (Finset.mem_range.1 hj₁))
  have hm₂ := Set.Ioo_subset_Icc_self (chebyshevAngle_mem_Ioo hn (Finset.mem_range.1 hj₂))
  have hang := Real.strictAntiOn_cos.injOn hm₁ hm₂ hcos
  dsimp only [chebyshevAngle] at hang
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmul := congrArg (· * (2 * (n : ℝ)) / Real.pi) hang
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity),
    mul_div_cancel_right₀ _ Real.pi_pos.ne', mul_div_cancel_right₀ _ Real.pi_pos.ne'] at hmul
  exact Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ))

private lemma chebyshevT_roots_eq {n : ℕ} (hn : 0 < n) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).roots =
      ((Finset.range n).image (fun j ↦ (Real.cos (chebyshevAngle n j) : ℂ))).val := by
  let S : Finset ℂ := (Finset.range n).image (fun j ↦ (Real.cos (chebyshevAngle n j) : ℂ))
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injOn (chebyshevAngle_injOn n hn), Finset.card_range]
  have hsub : S.val ≤ (Polynomial.Chebyshev.T ℂ (n : ℤ)).roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro w hw
    rcases Finset.mem_image.1 (Finset.mem_val.mp hw) with ⟨j, _, rfl⟩
    rw [Polynomial.mem_roots (Polynomial.Chebyshev.T_ne_zero ℂ (n : ℤ)), Polynomial.IsRoot.def,
      Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hmul : ((n : ℤ) : ℂ) * (chebyshevAngle n j : ℂ) =
        (((j : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
      dsimp only [chebyshevAngle]
      push_cast; field_simp [hnC]
    rw [hmul, ← Complex.ofReal_cos, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero,
      Complex.ofReal_zero]
  have hcard_le : (Polynomial.Chebyshev.T ℂ (n : ℤ)).roots.card ≤ S.val.card := by
    calc (Polynomial.Chebyshev.T ℂ (n : ℤ)).roots.card
        ≤ (Polynomial.Chebyshev.T ℂ (n : ℤ)).natDegree := Polynomial.card_roots' _
      _ = n := by simp [Polynomial.Chebyshev.natDegree_T]
      _ = S.val.card := hcard.symm
  exact (Multiset.eq_of_le_of_card_le hsub hcard_le).symm

/-- **Non-vacuity of `mainthm0`**: for every `t ∈ [0, 1)`, the Chebyshev polynomials
`Q n = T_n` and step sequence `k n = ⌊t * n⌋₊` satisfy all hypotheses of `mainthm0`. -/
theorem exists_mainthm0_witness {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (Q : ℕ → ℂ[X]) (k : ℕ → ℕ),
      (∀ᶠ n in atTop, (Q n).natDegree = n) ∧
      (∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet) ∧
      Tendsto (β := FiniteMeasure ℝ)
        (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
        atTop (𝓝 ⟨equilibriumArcsineMeasure, inferInstance⟩) ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t) := by
  let Q : ℕ → ℂ[X] := fun n ↦ Polynomial.Chebyshev.T ℂ (n : ℤ)
  let k : ℕ → ℕ := fun n ↦ Nat.floor (t * n)
  refine ⟨Q, k, Eventually.of_forall fun n ↦ ?_, fun n w hw ↦ ?_, ?_, ?_⟩
  · simp [Q, Polynomial.Chebyshev.natDegree_T]
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [Q, Polynomial.Chebyshev.T_zero] at hw
    · have hne : Q n ≠ 0 := Polynomial.Chebyshev.T_ne_zero ℂ (n : ℤ)
      have hw' : w ∈ (Q n).roots := (Polynomial.mem_roots hne).2 (by
        simpa [Polynomial.IsRoot, Polynomial.aeval_def] using
          (Polynomial.mem_rootSet_of_ne hne).1 hw)
      rw [show Q n = Polynomial.Chebyshev.T ℂ (n : ℤ) from rfl,
        chebyshevT_roots_eq (Nat.pos_of_ne_zero hn0)] at hw'
      rcases Finset.mem_image.1 (Finset.mem_val.mp hw') with ⟨j, _, rfl⟩
      exact ⟨Real.cos (chebyshevAngle n j),
        (mem_deltaSet_iff _).2 ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, rfl⟩
  · refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
    simp only [FiniteMeasure.toMeasure_mk]
    have hint_eq (n : ℕ) (hn : 0 < n) :
        ∫ x : ℝ, g x ∂realIteratedDerivMeasure (Q n) 0 =
          (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (Real.cos (chebyshevAngle n j)) := by
      rw [realIteratedDerivMeasure_def, integral_map Complex.continuous_re.aemeasurable
        g.continuous.aestronglyMeasurable, Polynomial.empiricalIteratedDerivMeasure_zero]
      have hdeg : (Q n).natDegree = n := by simp [Q, Polynomial.Chebyshev.natDegree_T]
      rw [hdeg, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
        Polynomial.integral_zeroCountingMeasure, show Q n = Polynomial.Chebyshev.T ℂ (n : ℤ)
          from rfl, chebyshevT_roots_eq hn]
      congr 1
      change (∑ z ∈ (Finset.range n).image (fun j ↦ (Real.cos (chebyshevAngle n j) : ℂ)),
        g z.re) = _
      rw [Finset.sum_image (chebyshevAngle_injOn n hn)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_re]
    rw [integral_equilibriumArcsineMeasure_eq_integral_cos, Metric.tendsto_atTop]
    intro ε hε
    let F : ℝ → ℝ := fun θ ↦ g (Real.cos θ)
    have hF_cont : Continuous F := g.continuous.comp Real.continuous_cos
    have hF_uc : UniformContinuousOn F (Set.Icc 0 Real.pi) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hF_uc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / δ)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn0 : 0 < n := (le_max_right N 1).trans hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hnN : (N : ℝ) ≤ n := Nat.cast_le.2 ((le_max_left N 1).trans hn)
    have hstep_lt : Real.pi / n < δ := by
      have h1 : Real.pi / δ < n := hN.trans_le hnN
      exact (div_lt_iff₀ hnR).2 (by rwa [div_lt_iff₀ hδ, mul_comm] at h1)
    rw [hint_eq n hn0]
    let a : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / n
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = Real.pi := by dsimp [a]; field_simp [hnR.ne']
    have hint_adj : ∑ j ∈ Finset.range n, ∫ θ in a j..a (j + 1), F θ =
        ∫ θ in (0 : ℝ)..Real.pi, F θ := by
      rw [← ha0, ← han]
      exact intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
        hF_cont.intervalIntegrable _ _
    have hint_mid (j : ℕ) :
        (Real.pi / n) * F (chebyshevAngle n j) =
          ∫ _θ in a j..a (j + 1), F (chebyshevAngle n j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : a (j + 1) - a j = Real.pi / n := by dsimp [a]; push_cast; ring
      rw [hlen, mul_comm]
    have hdiff_eq :
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, F (chebyshevAngle n j) -
            Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, F θ =
          Real.pi⁻¹ * ∑ j ∈ Finset.range n,
            ∫ θ in a j..a (j + 1), (F (chebyshevAngle n j) - F θ) := by
      have hsub : ∀ j ∈ Finset.range n,
          ∫ θ in a j..a (j + 1), (F (chebyshevAngle n j) - F θ) =
            (∫ _θ in a j..a (j + 1), F (chebyshevAngle n j)) -
              ∫ θ in a j..a (j + 1), F θ := fun j _ ↦
        intervalIntegral.integral_sub intervalIntegrable_const (hF_cont.intervalIntegrable _ _)
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, hint_adj, mul_sub]
      congr 1
      have hsum_mid : ∑ j ∈ Finset.range n, ∫ _θ in a j..a (j + 1), F (chebyshevAngle n j) =
          (Real.pi / n) * ∑ j ∈ Finset.range n, F (chebyshevAngle n j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (hint_mid j).symm
      rw [hsum_mid]
      field_simp [Real.pi_pos.ne', hnR.ne']
    rw [Real.dist_eq, show (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (Real.cos (chebyshevAngle n j)) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, F (chebyshevAngle n j) from rfl, hdiff_eq, abs_mul,
      abs_of_pos (inv_pos.2 Real.pi_pos)]
    have hbound_j : ∀ j ∈ Finset.range n,
        |∫ θ in a j..a (j + 1), (F (chebyshevAngle n j) - F θ)| ≤
          (ε / 2) * (Real.pi / n) := fun j hj ↦ by
      have hle_a : a j ≤ a (j + 1) := by dsimp [a]; gcongr; norm_num
      have ha_len : a (j + 1) - a j = Real.pi / n := by dsimp [a]; push_cast; ring
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun θ ↦ F (chebyshevAngle n j) - F θ) (a := a j) (b := a (j + 1)) (C := ε / 2)
        fun θ hθ ↦ by
          rw [Set.uIoc_of_le hle_a] at hθ
          have hθ_Icc : θ ∈ Set.Icc (a j) (a (j + 1)) := Set.Ioc_subset_Icc_self hθ
          have hm_j : chebyshevAngle n j ∈ Set.Icc (0 : ℝ) Real.pi :=
            Set.Ioo_subset_Icc_self (chebyshevAngle_mem_Ioo hn0 (Finset.mem_range.1 hj))
          have hj_le : j + 1 ≤ n := Finset.mem_range.1 hj
          have hθ_0pi : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
            refine ⟨le_trans (by dsimp [a]; positivity) hθ_Icc.1, hθ_Icc.2.trans ?_⟩
            rw [← han]; dsimp [a]; gcongr
          have hmid_mem : chebyshevAngle n j ∈ Set.Icc (a j) (a (j + 1)) := by
            dsimp [a, chebyshevAngle]
            constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
              (push_cast; nlinarith [Real.pi_pos])
          have hdist_θ : dist (chebyshevAngle n j) θ < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hθ_Icc.1, hθ_Icc.2, hmid_mem.1, hmid_mem.2]
          simpa [Real.norm_eq_abs, Real.dist_eq] using
            (hδ_uc (chebyshevAngle n j) hm_j θ hθ_0pi hdist_θ).le
      rw [ha_len, abs_of_pos (div_pos Real.pi_pos hnR)] at hnorm_le
      exact hnorm_le
    have hsum_le : |∑ j ∈ Finset.range n, ∫ θ in a j..a (j + 1), (F (chebyshevAngle n j) - F θ)| ≤
        n * ((ε / 2) * (Real.pi / n)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound_j).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hlt_ε : Real.pi⁻¹ * (n * ((ε / 2) * (Real.pi / n))) < ε := by
      have heq : Real.pi⁻¹ * (n * ((ε / 2) * (Real.pi / n))) = ε / 2 := by
        field_simp [Real.pi_pos.ne', hnR.ne']
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 Real.pi_pos.le)).trans_lt hlt_ε
  · have hinv : Tendsto (fun n : ℕ ↦ t - (n : ℝ)⁻¹) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hlt : t * n - 1 < (k n : ℝ) := by
        dsimp [k]; linarith [Nat.lt_floor_add_one (t * n)]
      have hdiv := div_lt_div_of_pos_right hlt hnR
      rw [sub_div, mul_div_cancel_right₀ _ hnR.ne', one_div] at hdiv
      exact hdiv.le
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hle : (k n : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg ht.1 hnR.le)
      exact (div_le_iff₀ hnR).2 hle

end Papers.arxiv_2501_09199
