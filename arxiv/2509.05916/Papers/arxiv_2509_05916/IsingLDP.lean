module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Ground state energies of
   multipartite $p$-spin models -- partially lifted RDT view", arXiv:2509.05916,
   https://arxiv.org/abs/2509.05916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05916.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2509_05916.MainBounds
import Papers.arxiv_2509_05916.SeparableSlepian
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Ising Large Deviation Principle and Ground State Energy Upper Bounds

Formalization of the Ising spin specialization of Stojnic (`arXiv:2509.05916`, Section 3.2):

1. Exact evaluation of the hypercube linear supremum `⨆ x ∈ isingCube n, g ⬝ x`, the folded
   standard Gaussian moment generating function `E[exp (a * |X|)] = exp (a^2 / 2) erfc (-a / √2)`,
   and the finite-`n` log-MGF identity `(eq:ldpeq21)`.
2. Disproof of the literal optimization problem `(eq:thmeq00a)` (`phiIsingObjLit` has no minimum
   on its natural log-domain `D`, on `(0, ∞)`, or on `ℝ`), plus an explicit witness at
   `p = 2, u = 2, c3 = 1` leaving the log-domain.
3. Derivative, stationarity equivalence, coercivity/existence of a positive minimizer for
   `√(2p / π) < u`, non-vacuity at `p = 2, u = 2`, tail positivity, finite-`n` Chernoff bound,
   and asymptotic `limsup` bound for the repaired `Theorem 4`.
4. Equivalence between the threshold variational formulation and `uGSSk`, strict positivity
   `0 < uGSSk p`, single-partite and multipartite Ising ground-state energy upper bounds
   `(eq:ldpeq26)`–`(eq:ldpeq27)`, and exact evaluation of the first-level lifting prediction
   `ξ^{(1)}_{sk}(p) = p √(2 / π)` (`Table 2`).

## Main declarations

* `Papers.arxiv_2509_05916.iSup_isingCube_inner_eq_sum_abs`,
  `Papers.arxiv_2509_05916.integral_exp_mul_abs_gaussianReal`,
  `Papers.arxiv_2509_05916.log_integral_exp_isingCube_eq`: Ising supremum and log-MGF.
* `Papers.arxiv_2509_05916.phiIsingObjLit_no_minOn`,
  `Papers.arxiv_2509_05916.phiIsingObjLit_no_minOn_Ioi`,
  `Papers.arxiv_2509_05916.phiIsingObjLit_no_minOn_univ`,
  `Papers.arxiv_2509_05916.phiIsingObjLit_witness_p2_u2`: literal `(eq:thmeq00a)` disproof.
* `Papers.arxiv_2509_05916.hasDerivAt_phiIsingObj`,
  `Papers.arxiv_2509_05916.phiIsingObj_crit_equiv`,
  `Papers.arxiv_2509_05916.phiIsingObj_eq_of_crit`,
  `Papers.arxiv_2509_05916.exists_isMinOn_phiIsingObj`,
  `Papers.arxiv_2509_05916.theorem_4_nonvacuous`,
  `Papers.arxiv_2509_05916.measureReal_zeta_isingCube_pos`,
  `Papers.arxiv_2509_05916.inv_n_log_measureReal_zeta_isingCube_le`,
  `Papers.arxiv_2509_05916.theorem_4_finite`,
  `Papers.arxiv_2509_05916.theorem_4`,
  `Papers.arxiv_2509_05916.theorem_4_of_tendsto`,
  `Papers.arxiv_2509_05916.theorem_4_of_threshold`: repaired `Theorem 4`.
* `Papers.arxiv_2509_05916.isingGSObj_lt_iff`,
  `Papers.arxiv_2509_05916.bddBelow_isingGSObj_image`,
  `Papers.arxiv_2509_05916.uGSSk_pos`,
  `Papers.arxiv_2509_05916.expectation_zeta_isingCube_le_uGSSk`,
  `Papers.arxiv_2509_05916.ising_gse_upper_bound`,
  `Papers.arxiv_2509_05916.integral_abs_gaussianReal`,
  `Papers.arxiv_2509_05916.xiSkOne_eq`,
  `Papers.arxiv_2509_05916.xiSkOne_iSup_eq`: Ising GSE upper bounds and `ξ^{(1)}_{sk}(p)`.

## Source correspondence

* `multpartsph.tex`: Section 3.2 (`\label{sec:ldpising}`,
  L1770–1927), `Theorem 4`, `(eq:thmeq00a)`–`(eq:thm4eq1)`,
  `(eq:ldpeq20)`–`(eq:ldpeq27)`, and `Table 2`.

## Formalization Notes

* `(eq:thmeq00a)` (`multpartsph.tex:1781`) places `-c_3 u` inside `\log(...)`, yielding an
  objective `phiIsingObjLit` that drops out of the logarithm domain `(0, ∞)` and is unbounded
  below (`phiIsingObjLit_no_minOn`, `phiIsingObjLit_witness_p2_u2`). Repaired `Theorem 4` uses
  `phiIsingObj` with `-c_3 u` outside the logarithm, matching `(eq:thm4eq0)` and `(eq:ldpeq21)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2509_05916

/-! ### Ising Supremum and Folded-Gaussian MGF -/

/-- The supremum of a linear form `g ⬝ x` over the binary hypercube `isingCube n` equals
`(√n)⁻¹ ∑ i, |g i|`. -/
theorem iSup_isingCube_inner_eq_sum_abs {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    (⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i| := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_nonneg : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg n)
  have : Nonempty ↥(isingCube n) :=
    ⟨⟨(isingCube_nonempty n).some, (isingCube_nonempty n).some_mem⟩⟩
  have hbound : ∀ x : ↥(isingCube n),
      ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i ≤
        (Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i| := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : ((x : EuclideanSpace ℝ (Fin n)) i) ^ 2 = ((Real.sqrt n)⁻¹) ^ 2 := by
      rw [mem_isingCube_iff.mp x.2 i, inv_pow, Real.sq_sqrt hn_pos.le]
    have habs : |(x : EuclideanSpace ℝ (Fin n)) i| = (Real.sqrt n)⁻¹ := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq, Real.sqrt_sq hsrn_nonneg]
    calc
      g i * (x : EuclideanSpace ℝ (Fin n)) i ≤ |g i * (x : EuclideanSpace ℝ (Fin n)) i| :=
        le_abs_self _
      _ = |g i| * |(x : EuclideanSpace ℝ (Fin n)) i| := abs_mul _ _
      _ = (Real.sqrt n)⁻¹ * |g i| := by rw [habs, mul_comm]
  have hbdd : BddAbove (Set.range fun x : ↥(isingCube n) ↦
      ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) :=
    ⟨(Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i|, by rintro _ ⟨x, rfl⟩; exact hbound x⟩
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if 0 ≤ g i then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹)
  have hx₀_mem : x₀ ∈ isingCube n := by
    rw [mem_isingCube_iff]
    intro i
    by_cases hgi : 0 ≤ g i <;> simp [x₀, hgi, inv_pow, Real.sq_sqrt hn_pos.le]
  have hx₀_val : (∑ i : Fin n, g i * x₀ i) = (Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hgi : 0 ≤ g i
    · simp [x₀, hgi, abs_of_nonneg hgi, mul_comm]
    · simp [x₀, hgi, abs_of_neg (lt_of_not_ge hgi)]; ring
  refine le_antisymm (ciSup_le hbound) ?_
  calc
    (Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i| = ∑ i : Fin n, g i * x₀ i := hx₀_val.symm
    _ ≤ ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i :=
      le_ciSup hbdd ⟨x₀, hx₀_mem⟩

private lemma integral_eq_two_mul_integral_Ioi_of_even {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_even : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi 0, f x := by
  have hsplit := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hf_int
  rw [Set.compl_Iio, MeasureTheory.integral_Ici_eq_integral_Ioi] at hsplit
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hneg := hmp.setIntegral_preimage_emb hemb f (Set.Ioi 0)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
  rw [hpre] at hneg
  have hcongr : ∫ x in Set.Iio 0, f (-x) = ∫ x in Set.Iio 0, f x :=
    setIntegral_congr_fun measurableSet_Iio fun x _ ↦ hf_even x
  linarith [hneg, hcongr]

/-- Folded-Gaussian exponential moment
`∫ x, exp (a * |x|) ∂N(0, 1) = exp (a^2 / 2) erfc (-a / √2)`. -/
theorem integral_exp_mul_abs_gaussianReal (a : ℝ) :
    ∫ x : ℝ, Real.exp (a * |x|) ∂gaussianReal 0 1 =
      Real.exp (a ^ 2 / 2) * TauCeti.Real.erfc (-a / Real.sqrt 2) := by
  let f : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * Real.exp (a * |x|)
  have hint : Integrable f volume := by
    simpa only [f, smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (integrable_exp_mul_abs_gaussianReal a)
  have heven : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    simp only [f, TauCeti.Probability.gaussianPDFReal_zero_neg, abs_neg]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change ∫ x : ℝ, f x = _
  rw [integral_eq_two_mul_integral_Ioi_of_even hint heven]
  have hshift : ∫ x in Set.Ioi 0, f x =
      Real.exp (a ^ 2 / 2) * ∫ x in Set.Ioi 0, gaussianPDFReal a 1 x := by
    have hcongr : ∫ x in Set.Ioi 0, f x =
        ∫ x in Set.Ioi 0, Real.exp (a ^ 2 / 2) * gaussianPDFReal a 1 x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      dsimp only [f]
      rw [abs_of_pos hx, gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [hcongr, integral_const_mul]
  have hcdf : ∫ x in Set.Ioi 0, gaussianPDFReal a 1 x =
      TauCeti.Real.erfc (-a / Real.sqrt 2) / 2 := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf a one_ne_zero 0,
      ← TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf a one_ne_zero 0,
      TauCeti.Probability.measureReal_Ioi_gaussianReal a one_ne_zero 0]
    simp only [NNReal.coe_one, mul_one, zero_sub]
  rw [hshift, hcdf]
  ring

/-- Log-MGF identity `(eq:ldpeq21)` for the Ising hypercube `isingCube n`:
`-(c3^2 / 2)(p - 1) + n⁻¹ log E[exp (c3 √(np) ⨆ x ∈ isingCube n, g ⬝ x)] =
c3^2 / 2 + log (erfc (-c3 √p / √2))`. -/
theorem log_integral_exp_isingCube_eq {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (c3 : ℝ) :
    -(c3 ^ 2 / 2) * ((p : ℝ) - 1) + (n : ℝ)⁻¹ * Real.log (∫ g : Fin n → ℝ,
        Real.exp (c3 * Real.sqrt n * Real.sqrt p *
          ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
        ∂stdGaussianOn (Fin n)) =
      c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hint_rew :
      (∫ g : Fin n → ℝ, Real.exp (c3 * Real.sqrt n * Real.sqrt p *
          ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin n)) =
        (Real.exp ((c3 * Real.sqrt p) ^ 2 / 2) *
          TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) ^ n := by
    have hfun : (fun g : Fin n → ℝ ↦ Real.exp (c3 * Real.sqrt n * Real.sqrt p *
          ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)) =
        fun g : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp ((c3 * Real.sqrt p) * |g i|) := by
      ext g
      rw [iSup_isingCube_inner_eq_sum_abs hn g]
      have harg : c3 * Real.sqrt n * Real.sqrt p * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i|) =
          ∑ i : Fin n, (c3 * Real.sqrt p) * |g i| := by
        rw [← Finset.mul_sum]; field_simp [hsrn_ne]
      rw [harg, Real.exp_sum]
    rw [hfun, stdGaussianOn_def,
      integral_fintype_prod_eq_prod (fun (_ : Fin n) (x : ℝ) ↦ Real.exp ((c3 * Real.sqrt p) * |x|))]
    simp only [Finset.prod_const, Finset.card_fin]
    rw [integral_exp_mul_abs_gaussianReal (c3 * Real.sqrt p)]
    ring_nf
  rw [hint_rew, Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (TauCeti.Real.erfc_pos _).ne', Real.log_exp,
    mul_pow, Real.sq_sqrt hp_pos.le]
  field_simp [hn_pos.ne']
  ring

/-! ### Literal `(eq:thmeq00a)` Disproof (`multpartsph.tex:1781`) -/

private lemma exists_mem_phiIsingObjLit_lt {p : ℕ} {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ∃ c ∈ {c3 : ℝ | 0 < c3 ∧
        0 < TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2) - c3 * u},
      phiIsingObjLit p u c < phiIsingObjLit p u y := by
  let f : ℝ → ℝ := fun c ↦ TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2) - c * u
  have hf_cont : Continuous f := by
    have h1 : Continuous fun c : ℝ ↦ -c * Real.sqrt p / Real.sqrt 2 := by fun_prop
    exact (TauCeti.Real.continuous_erfc.comp h1).sub (continuous_id.mul continuous_const)
  have hf0 : f 0 = 1 := by simp [f]
  have hfb : f (2 / u) < 0 := by
    have hlt := TauCeti.Real.erfc_lt_two (-(2 / u) * Real.sqrt p / Real.sqrt 2)
    dsimp only [f]
    rw [div_mul_cancel₀ _ hu.ne']
    linarith
  let S : Set ℝ := Set.Icc 0 (2 / u) ∩ f ⁻¹' Set.Iic 0
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hf_cont)
  have hS_ne : S.Nonempty := ⟨2 / u, ⟨⟨by positivity, le_rfl⟩, hfb.le⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  let c₀ : ℝ := sInf S
  have hc₀_mem : c₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀_mem.1.1 fun h0 ↦ by
    have hle := hc₀_mem.2
    simp only [Set.mem_preimage, Set.mem_Iic, ← h0, hf0] at hle
    linarith
  have hD_sub : ∀ c ∈ Set.Ioo 0 c₀,
      0 < c ∧ 0 < TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2) - c * u := by
    intro c hc
    refine ⟨hc.1, ?_⟩
    have hc_not : c ∉ S := fun hmem ↦ (csInf_le hS_bdd hmem).not_gt hc.2
    have hc_Icc : c ∈ Set.Icc 0 (2 / u) := ⟨hc.1.le, hc.2.le.trans hc₀_mem.1.2⟩
    by_contra hle
    exact hc_not ⟨hc_Icc, by simpa [S, f] using not_lt.mp hle⟩
  have hfc₀ : f c₀ = 0 := by
    have ht : Tendsto f (𝓝[<] c₀) (𝓝 (f c₀)) :=
      (hf_cont.continuousAt (x := c₀)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ c in 𝓝[<] c₀, 0 ≤ f c := by
      filter_upwards [Ioo_mem_nhdsLT hc₀_pos] with c hc
      exact (hD_sub c hc).2.le
    exact le_antisymm hc₀_mem.2 (ge_of_tendsto ht hev)
  have ht_pos : Tendsto f (𝓝[<] c₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [hfc₀] using
        (hf_cont.continuousAt (x := c₀)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hc₀_pos] with c hc
      exact (hD_sub c hc).2
  have ht_log : Tendsto (fun c : ℝ ↦ Real.log (f c)) (𝓝[<] c₀) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ht_pos
  have ht_sq : Tendsto (fun c : ℝ ↦ c ^ 2 / 2) (𝓝[<] c₀) (𝓝 (c₀ ^ 2 / 2)) :=
    ((continuous_pow 2).div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_sum : Tendsto (phiIsingObjLit p u) (𝓝[<] c₀) atBot :=
    (ht_sq.add_atBot ht_log).congr fun c ↦ (phiIsingObjLit_def p u c).symm
  have hlt_ev : ∀ᶠ c in 𝓝[<] c₀, phiIsingObjLit p u c < phiIsingObjLit p u y :=
    (tendsto_atBot.mp ht_sum) (phiIsingObjLit p u y - 1) |>.mono fun _ h ↦ by linarith
  have h_all : ∀ᶠ c in 𝓝[<] c₀, c ∈ Set.Ioo 0 c₀ ∧ phiIsingObjLit p u c < phiIsingObjLit p u y :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hc₀_pos) hlt_ev
  obtain ⟨c, hc_mem, hc_lt⟩ := h_all.exists
  exact ⟨c, hD_sub c hc_mem, hc_lt⟩

/-- Literal `(eq:thmeq00a)` (`multpartsph.tex:1781`) has no minimizer on its natural logarithm
domain `D = {c3 > 0 | 0 < erfc(-c3 √p / √2) - c3 u}` for any `p : ℕ` and `0 < u`. -/
theorem phiIsingObjLit_no_minOn {p : ℕ} {u : ℝ} (hu : 0 < u) :
    ¬ ∃ c3 ∈ {c : ℝ | 0 < c ∧
          0 < TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2) - c * u},
        IsMinOn (phiIsingObjLit p u)
          {c : ℝ | 0 < c ∧ 0 < TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2) - c * u} c3 := by
  rintro ⟨y, _, hy⟩
  obtain ⟨c, hc_mem, hc_lt⟩ := exists_mem_phiIsingObjLit_lt (p := p) hu y
  exact (hy hc_mem).not_gt hc_lt

/-- Literal `(eq:thmeq00a)` (`multpartsph.tex:1781`) has no minimizer on `Set.Ioi 0`. -/
theorem phiIsingObjLit_no_minOn_Ioi {p : ℕ} {u : ℝ} (hu : 0 < u) :
    ¬ ∃ c3 ∈ Set.Ioi 0, IsMinOn (phiIsingObjLit p u) (Set.Ioi 0) c3 := by
  rintro ⟨y, _, hy⟩
  obtain ⟨c, hc_mem, hc_lt⟩ := exists_mem_phiIsingObjLit_lt (p := p) hu y
  exact (hy hc_mem.1).not_gt hc_lt

/-- Literal `(eq:thmeq00a)` (`multpartsph.tex:1781`) has no global minimizer on `Set.univ`. -/
theorem phiIsingObjLit_no_minOn_univ {p : ℕ} {u : ℝ} (hu : 0 < u) :
    ¬ ∃ c3, IsMinOn (phiIsingObjLit p u) Set.univ c3 := by
  rintro ⟨y, hy⟩
  obtain ⟨c, _, hc_lt⟩ := exists_mem_phiIsingObjLit_lt (p := p) hu y
  exact (hy (Set.mem_univ c)).not_gt hc_lt

/-- Explicit counterexample at `p = 2, u = 2, c3 = 1` for literal `(eq:thmeq00a)`: the argument of
`log` becomes `TauCeti.Real.erfc (-1) - 2 < 0` (leaving the logarithm domain `(0, ∞)`),
`phiIsingObjLit 2 2 1 = 1 / 2 + Real.log (TauCeti.Real.erfc 1)`, `phiIsingObj 2 2 1 < 0`, and
`phiIsingObjLit 2 2` is not minimized at `1` on `Set.Ioi 0`. -/
theorem phiIsingObjLit_witness_p2_u2 :
    TauCeti.Real.erfc (-1 * Real.sqrt (2 : ℕ) / Real.sqrt 2) - 1 * 2 =
        TauCeti.Real.erfc (-1) - 2 ∧
      TauCeti.Real.erfc (-1) - 2 < 0 ∧
      phiIsingObjLit 2 2 1 = 1 / 2 + Real.log (TauCeti.Real.erfc 1) ∧
      phiIsingObj 2 2 1 < 0 ∧
      ¬ IsMinOn (phiIsingObjLit 2 2) (Set.Ioi 0) 1 := by
  have harg : -1 * Real.sqrt (2 : ℕ) / Real.sqrt 2 = -1 := by norm_num
  have hlt : TauCeti.Real.erfc (-1) - 2 < 0 := by linarith [TauCeti.Real.erfc_lt_two (-1)]
  have hlit : phiIsingObjLit 2 2 1 = 1 / 2 + Real.log (TauCeti.Real.erfc 1) := by
    rw [phiIsingObjLit_def, harg, TauCeti.Real.erfc_neg 1,
      show (2 : ℝ) - TauCeti.Real.erfc 1 - 1 * 2 = -TauCeti.Real.erfc 1 by ring,
      Real.log_neg_eq_log]
    norm_num
  have hphi_neg : phiIsingObj 2 2 1 < 0 := by
    rw [phiIsingObj_def, harg]
    have hlog : Real.log (TauCeti.Real.erfc (-1)) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (TauCeti.Real.erfc_pos (-1))
      linarith [TauCeti.Real.erfc_lt_two (-1)]
    norm_num at *
    linarith
  have hno_min : ¬ IsMinOn (phiIsingObjLit 2 2) (Set.Ioi 0) 1 := fun hmin ↦
    phiIsingObjLit_no_minOn_Ioi zero_lt_two ⟨1, one_pos, hmin⟩
  exact ⟨by rw [harg]; ring, hlt, hlit, hphi_neg, hno_min⟩

/-! ### Repaired Theorem 4 (`\label{thm:thm4}`, `eq:thmeq00`–`eq:thm4eq1`) -/

/-- Derivative of the Ising tilt objective `phiIsingObj p u` (`eq:ldpeq22`). -/
theorem hasDerivAt_phiIsingObj {p : ℕ} (u c3 : ℝ) :
    HasDerivAt (phiIsingObj p u)
      (c3 + Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3 ^ 2 * p / 2)) /
        TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2) - u) c3 := by
  have hfun : phiIsingObj p u = fun c ↦
      c ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2)) - c * u :=
    funext (phiIsingObj_def p u)
  rw [hfun]
  have hsq : HasDerivAt (fun c : ℝ ↦ c ^ 2 / 2) c3 c3 := by
    convert ((hasDerivAt_id' c3).pow 2).div_const 2 using 1
    ring
  have hin : HasDerivAt (fun c : ℝ ↦ -c * Real.sqrt p / Real.sqrt 2)
      (-(Real.sqrt p / Real.sqrt 2)) c3 := by
    convert (((hasDerivAt_id' c3).neg).mul_const (Real.sqrt p)).div_const (Real.sqrt 2) using 1
    ring
  have herfc : HasDerivAt (fun c : ℝ ↦ TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2))
      (Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3 ^ 2 * p / 2))) c3 := by
    have hc := (TauCeti.Real.hasDerivAt_erfc (-c3 * Real.sqrt p / Real.sqrt 2)).comp c3 hin
    have hcoeff : -(2 / Real.sqrt Real.pi *
        Real.exp (-(-c3 * Real.sqrt p / Real.sqrt 2) ^ 2)) * -(Real.sqrt p / Real.sqrt 2) =
        Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3 ^ 2 * p / 2)) := by
      have hsr2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsrpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hexp : (-c3 * Real.sqrt p / Real.sqrt 2) ^ 2 = c3 ^ 2 * p / 2 := by
        rw [div_pow, mul_pow, neg_pow_two, Real.sq_sqrt (Nat.cast_nonneg p),
          Real.sq_sqrt zero_le_two]
      have hpre : 2 / Real.sqrt Real.pi * (Real.sqrt p / Real.sqrt 2) =
          Real.sqrt (2 * p / Real.pi) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
        have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
        calc
          2 / Real.sqrt Real.pi * (Real.sqrt p / Real.sqrt 2) =
              Real.sqrt 2 * Real.sqrt 2 / Real.sqrt Real.pi * (Real.sqrt p / Real.sqrt 2) := by
            rw [← h2]
          _ = Real.sqrt 2 * Real.sqrt p / Real.sqrt Real.pi := by field_simp [hsr2_ne, hsrpi_ne]
      rw [hexp]
      calc
        -(2 / Real.sqrt Real.pi * Real.exp (-(c3 ^ 2 * p / 2))) *
            -(Real.sqrt p / Real.sqrt 2) =
            (2 / Real.sqrt Real.pi * (Real.sqrt p / Real.sqrt 2)) *
              Real.exp (-(c3 ^ 2 * p / 2)) := by ring
        _ = Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3 ^ 2 * p / 2)) := by rw [hpre]
    simpa only [Function.comp_def, hcoeff] using hc
  have hlin : HasDerivAt (fun c : ℝ ↦ c * u) u c3 := by
    convert (hasDerivAt_id' c3).mul_const u using 1
    ring
  exact (hsq.add (herfc.log (TauCeti.Real.erfc_pos _).ne')).sub hlin

/-- Stationarity equivalence `(eq:thmeq00)` and rate-function equality `(eq:thm4eq0)`,
`(eq:ldpeq24)` whenever the derivative of `phiIsingObj p u` vanishes at `c3hat`. -/
theorem phiIsingObj_crit_equiv {p : ℕ} (hp : 1 ≤ p) {u c3hat : ℝ}
    (hcrit : c3hat + Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3hat ^ 2 * p / 2)) /
      TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) - u = 0) :
    (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
        Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p)) ∧
      c3hat < u ∧
      phiIsing p u c3hat = phiIsingObj p u c3hat := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hE_pos : 0 < TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) :=
    TauCeti.Real.erfc_pos _
  have hS_pos : 0 < Real.sqrt (2 * p / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) Real.pi_pos)
  have hdiff_eq : u - c3hat =
      Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3hat ^ 2 * p / 2)) /
        TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) := by linarith
  have hlt : c3hat < u := by
    have hpos : 0 < u - c3hat := by
      rw [hdiff_eq]; exact div_pos (mul_pos hS_pos (Real.exp_pos _)) hE_pos
    linarith
  have hinv_sqrt : Real.sqrt (Real.pi / (2 * p)) = (Real.sqrt (2 * p / Real.pi))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have heq00 : (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
      Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p)) := by
    rw [hdiff_eq, hinv_sqrt, Real.exp_neg]
    field_simp [hE_pos.ne', hS_pos.ne', (Real.exp_pos (c3hat ^ 2 * p / 2)).ne']
  have hphi : phiIsing p u c3hat = phiIsingObj p u c3hat := by
    rw [phiIsing_def, phiIsingObj_def]
    have hlogE : Real.log (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2)) =
        -(c3hat ^ 2 * p / 2 + Real.log (u - c3hat) + 2⁻¹ * Real.log (Real.pi / (2 * p))) := by
      have hu_sub : 0 < u - c3hat := sub_pos.mpr hlt
      have hpi2p : 0 < Real.pi / (2 * p) := div_pos Real.pi_pos (by positivity)
      have hlog_inv : Real.log ((TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹) =
          c3hat ^ 2 * p / 2 + Real.log (u - c3hat) + 2⁻¹ * Real.log (Real.pi / (2 * p)) := by
        rw [heq00, Real.log_mul (mul_pos (Real.exp_pos _) hu_sub).ne'
            (Real.sqrt_pos.mpr hpi2p).ne',
          Real.log_mul (Real.exp_pos _).ne' hu_sub.ne', Real.log_exp,
          Real.log_sqrt hpi2p.le]
        ring
      rw [Real.log_inv] at hlog_inv
      linarith
    rw [hlogE]
    ring
  exact ⟨heq00, hlt, hphi⟩

/-- Converse deduction from `(eq:thmeq00)`: any point satisfying `(eq:thmeq00)` satisfies
`c3hat < u`, zero derivative of `phiIsingObj p u`, and `phiIsing p u c3hat = phiIsingObj p u c3hat`.
-/
theorem phiIsingObj_eq_of_crit {p : ℕ} (hp : 1 ≤ p) {u c3hat : ℝ}
    (heq00 : (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
      Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p))) :
    c3hat < u ∧
      (c3hat + Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3hat ^ 2 * p / 2)) /
        TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) - u = 0) ∧
      phiIsing p u c3hat = phiIsingObj p u c3hat := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hE_pos : 0 < TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) :=
    TauCeti.Real.erfc_pos _
  have hpi2p : 0 < Real.pi / (2 * p) := div_pos Real.pi_pos (by positivity)
  have hS_pos : 0 < Real.sqrt (Real.pi / (2 * p)) := Real.sqrt_pos.mpr hpi2p
  have hu_sub : 0 < u - c3hat := by
    by_contra hle
    have hnonpos : u - c3hat ≤ 0 := not_lt.mp hle
    have hrhs_nonpos :
        Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos) hS_pos.le
    rw [← heq00] at hrhs_nonpos
    linarith [inv_pos.mpr hE_pos]
  have hsqrt_inv : Real.sqrt (2 * p / Real.pi) = (Real.sqrt (Real.pi / (2 * p)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hcrit : c3hat + Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3hat ^ 2 * p / 2)) /
      TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) - u = 0 := by
    have hdiff : u - c3hat = Real.sqrt (2 * p / Real.pi) * Real.exp (-(c3hat ^ 2 * p / 2)) /
        TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) := by
      rw [hsqrt_inv, Real.exp_neg]
      have h1 := congrArg (· * (Real.exp (c3hat ^ 2 * p / 2))⁻¹ *
        (Real.sqrt (Real.pi / (2 * p)))⁻¹) heq00
      have h1' : (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ *
          (Real.exp (c3hat ^ 2 * p / 2))⁻¹ * (Real.sqrt (Real.pi / (2 * p)))⁻¹ = u - c3hat := by
        calc
          _ = (Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p))) *
              (Real.exp (c3hat ^ 2 * p / 2))⁻¹ * (Real.sqrt (Real.pi / (2 * p)))⁻¹ := h1
          _ = u - c3hat := by
            field_simp [(Real.exp_pos (c3hat ^ 2 * p / 2)).ne', hS_pos.ne']
      linarith [show (Real.sqrt (Real.pi / (2 * p)))⁻¹ * (Real.exp (c3hat ^ 2 * p / 2))⁻¹ /
          TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2) =
          (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ *
            (Real.exp (c3hat ^ 2 * p / 2))⁻¹ * (Real.sqrt (Real.pi / (2 * p)))⁻¹ by ring]
    linarith
  have ⟨_, hlt, hphi⟩ := phiIsingObj_crit_equiv hp hcrit
  exact ⟨hlt, hcrit, hphi⟩

/-- Existence of a positive minimizer `c3hat > 0` of `phiIsingObj p u` on `Set.Ioi 0` satisfying
`(eq:thmeq00)` and `phiIsing p u c3hat = phiIsingObj p u c3hat` whenever `√(2p / π) < u`. -/
theorem exists_isMinOn_phiIsingObj {p : ℕ} (hp : 1 ≤ p) {u : ℝ}
    (hu : Real.sqrt (2 * p / Real.pi) < u) :
    ∃ c3hat > 0, IsMinOn (phiIsingObj p u) (Set.Ioi 0) c3hat ∧
      (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
        Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p)) ∧
      phiIsing p u c3hat = phiIsingObj p u c3hat := by
  have hu_pos : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg _) hu
  have hF_cont : Continuous (phiIsingObj p u) := by
    have hfun : phiIsingObj p u = fun c ↦
        c ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2)) - c * u :=
      funext (phiIsingObj_def p u)
    rw [hfun]
    have h1 : Continuous fun c : ℝ ↦ -c * Real.sqrt p / Real.sqrt 2 := by fun_prop
    exact (((continuous_pow 2).div_const 2).add
      ((TauCeti.Real.continuous_erfc.comp h1).log fun c ↦
        (TauCeti.Real.erfc_pos _).ne')).sub (continuous_id.mul continuous_const)
  have hF0 : phiIsingObj p u 0 = 0 := by simp [phiIsingObj_def]
  have hd0 : HasDerivAt (phiIsingObj p u) (Real.sqrt (2 * p / Real.pi) - u) 0 := by
    simpa [zero_pow two_ne_zero] using hasDerivAt_phiIsingObj (p := p) u 0
  have hslope : Tendsto (slope (phiIsingObj p u) 0) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * p / Real.pi) - u)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev_neg : ∀ᶠ c in 𝓝[>] 0, slope (phiIsingObj p u) 0 c < 0 :=
    hslope.eventually (gt_mem_nhds (sub_neg.mpr hu))
  have hc₁_ev : ∀ᶠ c in 𝓝[>] 0, slope (phiIsingObj p u) 0 c < 0 ∧ c ∈ Set.Ioo 0 (2 * u + 1) :=
    Filter.Eventually.and hev_neg (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * u + 1))
  obtain ⟨c₁, hc₁_slope, hc₁_Ioo⟩ := hc₁_ev.exists
  have hc₁_neg : phiIsingObj p u c₁ < 0 := by
    rw [slope_def_field, sub_zero, hF0, sub_zero] at hc₁_slope
    rcases div_neg_iff.mp hc₁_slope with ⟨_, hc⟩ | ⟨hneg, _⟩
    · linarith [hc₁_Ioo.1]
    · exact hneg
  have hF_lower : ∀ c ≥ 0, c ^ 2 / 2 - c * u ≤ phiIsingObj p u c := by
    intro c hc
    rw [phiIsingObj_def]
    have harg : -c * Real.sqrt p / Real.sqrt 2 ≤ 0 := by
      rw [neg_mul, neg_div, neg_nonpos]; positivity
    have herfc : 1 ≤ TauCeti.Real.erfc (-c * Real.sqrt p / Real.sqrt 2) := by
      simpa only [TauCeti.Real.erfc_zero] using TauCeti.Real.strictAnti_erfc.antitone harg
    linarith [Real.log_nonneg herfc]
  have hF_tail : ∀ c ≥ 2 * u + 1, 0 ≤ phiIsingObj p u c := by
    intro c hc
    have h1 := hF_lower c (by linarith)
    have h2 : 0 ≤ c * (c / 2 - u) := mul_nonneg (by linarith) (by linarith)
    linarith
  let K : Set ℝ := Set.Icc 0 (2 * u + 1)
  have hK_ne : K.Nonempty := ⟨0, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨c3hat, hc3hat_K, hc3hat_minK⟩ :=
    isCompact_Icc.exists_isMinOn hK_ne hF_cont.continuousOn
  have hc3hat_neg : phiIsingObj p u c3hat < 0 :=
    lt_of_le_of_lt (hc3hat_minK ⟨hc₁_Ioo.1.le, hc₁_Ioo.2.le⟩) hc₁_neg
  have hc3hat_pos : 0 < c3hat :=
    lt_of_le_of_ne hc3hat_K.1 fun h0 ↦ by rw [← h0, hF0] at hc3hat_neg; linarith
  have hc3hat_min : IsMinOn (phiIsingObj p u) (Set.Ioi 0) c3hat := by
    intro c hc
    by_cases hle : c ≤ 2 * u + 1
    · exact hc3hat_minK ⟨hc.le, hle⟩
    · exact hc3hat_neg.le.trans (hF_tail c (by linarith))
  have hloc : IsLocalMin (phiIsingObj p u) c3hat :=
    hc3hat_min.isLocalMin (Ioi_mem_nhds hc3hat_pos)
  have hderiv0 := hloc.hasDerivAt_eq_zero (hasDerivAt_phiIsingObj u c3hat)
  obtain ⟨heq00, _, hphi⟩ := phiIsingObj_crit_equiv hp hderiv0
  exact ⟨c3hat, hc3hat_pos, hc3hat_min, heq00, hphi⟩

/-- Non-vacuity witness for `exists_isMinOn_phiIsingObj` at `p = 2, u = 2`: `√(2 * 2 / π) < 2`,
so a positive minimizer satisfying `(eq:thmeq00)` and `phiIsing 2 2 c3hat = phiIsingObj 2 2 c3hat`
exists. -/
theorem theorem_4_nonvacuous :
    Real.sqrt (2 * ((2 : ℕ) : ℝ) / Real.pi) < 2 ∧
      ∃ c3hat > 0, IsMinOn (phiIsingObj 2 2) (Set.Ioi 0) c3hat ∧
        (TauCeti.Real.erfc (-c3hat * Real.sqrt (2 : ℕ) / Real.sqrt 2))⁻¹ =
          Real.exp (c3hat ^ 2 * (2 : ℕ) / 2) * (2 - c3hat) *
            Real.sqrt (Real.pi / (2 * (2 : ℕ))) ∧
        phiIsing 2 2 c3hat = phiIsingObj 2 2 c3hat := by
  have hlt : Real.sqrt (2 * ((2 : ℕ) : ℝ) / Real.pi) < 2 := by
    have h4 : 2 * ((2 : ℕ) : ℝ) / Real.pi < 2 ^ 2 := by
      norm_num
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    calc
      Real.sqrt (2 * ((2 : ℕ) : ℝ) / Real.pi) < Real.sqrt (2 ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) h4
      _ = 2 := Real.sqrt_sq zero_le_two
  exact ⟨hlt, exists_isMinOn_phiIsingObj (by omega : 1 ≤ 2) hlt⟩

private lemma isingCube_coord_abs_le_one {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ isingCube n) (i : Fin n) : |x i| ≤ 1 := by
  have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hsq : x i ^ 2 ≤ 1 := by rw [mem_isingCube_iff.mp hx i]; exact hinv
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + 1)], by nlinarith [sq_nonneg (x i - 1)]⟩

private lemma bddAbove_singleSpinForm_isingCube {p n : ℕ} (hn : 1 ≤ n)
    (A : (Fin p → Fin n) → ℝ) :
    BddAbove (Set.range fun x : ↥(isingCube n) ↦
      singleSpinForm A (x : EuclideanSpace ℝ (Fin n))) := by
  refine ⟨∑ idx : Fin p → Fin n, |A idx|, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [singleSpinForm_def]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have hprod : |∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun k _ ↦ isingCube_coord_abs_le_one hn x.2 (idx k)
  calc
    A idx * ∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k) ≤
        |A idx * ∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)| := le_abs_self _
    _ = |A idx| * |∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)| := abs_mul _ _
    _ ≤ |A idx| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = |A idx| := mul_one _

private lemma continuous_isingCube_prod {p n : ℕ} (idx : Fin p → Fin n) :
    Continuous fun x : ↥(isingCube n) ↦ ∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k) :=
  continuous_finsetProd Finset.univ fun k _ ↦
    (EuclideanSpace.proj (idx k)).continuous.comp continuous_subtype_val

private lemma abs_isingCube_prod_le_one {p n : ℕ} (hn : 1 ≤ n)
    (x : ↥(isingCube n)) (idx : Fin p → Fin n) :
    |∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
    fun k _ ↦ isingCube_coord_abs_le_one hn x.2 (idx k)

private lemma zeta_isingCube_eq_iSup {p n : ℕ} (A : (Fin p → Fin n) → ℝ) :
    zeta p n (isingCube n) A = (Real.sqrt n)⁻¹ * ⨆ x : ↥(isingCube n),
      ∑ idx : Fin p → Fin n, (∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)) * A idx := by
  rw [zeta_def]
  congr 2; ext x
  rw [singleSpinForm_def]
  exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

private lemma integrable_zeta_isingCube {p n : ℕ} (hn : 1 ≤ n) :
    Integrable (zeta p n (isingCube n)) (stdGaussianOn (Fin p → Fin n)) := by
  have : Nonempty ↥(isingCube n) :=
    ⟨⟨(isingCube_nonempty n).some, (isingCube_nonempty n).some_mem⟩⟩
  rw [show zeta p n (isingCube n) = fun A ↦ (Real.sqrt n)⁻¹ * ⨆ x : ↥(isingCube n),
      ∑ idx : Fin p → Fin n, (∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)) * A idx from
    funext zeta_isingCube_eq_iSup]
  exact (integrable_iSup_linear_pi _ continuous_isingCube_prod
    (abs_isingCube_prod_le_one hn)).const_mul (Real.sqrt n)⁻¹

private lemma integrable_exp_mul_zeta_isingCube {p n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    Integrable (fun A ↦ Real.exp (c * zeta p n (isingCube n) A))
      (stdGaussianOn (Fin p → Fin n)) := by
  have : Nonempty ↥(isingCube n) :=
    ⟨⟨(isingCube_nonempty n).some, (isingCube_nonempty n).some_mem⟩⟩
  rw [show (fun A ↦ Real.exp (c * zeta p n (isingCube n) A)) = fun A ↦
      Real.exp ((c * (Real.sqrt n)⁻¹) * ⨆ x : ↥(isingCube n), ∑ idx : Fin p → Fin n,
        (∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)) * A idx) from
    funext fun A ↦ by rw [zeta_isingCube_eq_iSup, mul_assoc]]
  exact integrable_exp_mul_iSup_linear_pi _ continuous_isingCube_prod
    (abs_isingCube_prod_le_one hn) (c * (Real.sqrt n)⁻¹)

private lemma inv_sqrt_mul_sum_le_zeta_isingCube {p n : ℕ} (hn : 1 ≤ n)
    (A : (Fin p → Fin n) → ℝ) :
    ((Real.sqrt n)⁻¹) ^ (p + 1) * ∑ idx : Fin p → Fin n, A idx ≤
      zeta p n (isingCube n) A := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
  have hx₀ : x₀ ∈ isingCube n := by
    rw [mem_isingCube_iff]
    intro i
    simp [x₀, inv_pow, Real.sq_sqrt hn_pos.le]
  have hval : ((Real.sqrt n)⁻¹) ^ (p + 1) * ∑ idx : Fin p → Fin n, A idx =
      (Real.sqrt n)⁻¹ * singleSpinForm A x₀ := by
    rw [singleSpinForm_def]
    have hsum : (∑ idx : Fin p → Fin n, A idx * ∏ k : Fin p, x₀ (idx k)) =
        ((Real.sqrt n)⁻¹) ^ p * ∑ idx : Fin p → Fin n, A idx := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp [x₀, Finset.prod_const, mul_comm]
    rw [hsum, ← mul_assoc, pow_succ']
  rw [hval, zeta_def]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_singleSpinForm_isingCube hn A) ⟨x₀, hx₀⟩)
    (inv_nonneg.mpr (Real.sqrt_nonneg n))

/-- Strict positivity of the finite-`n` Ising tail probability
`(stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}` for `1 ≤ n`,
ensuring `Real.log` is evaluated strictly inside `(0, ∞)`. -/
theorem measureReal_zeta_isingCube_pos {p n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    0 < (stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ι := Fin p → Fin n
  let c : ℝ := ((Real.sqrt n)⁻¹) ^ (p + 1)
  have hc_pos : 0 < c := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)) _
  let N : ℝ := Fintype.card ι
  have hN_pos : 0 < N := by
    dsimp only [N]
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨fun _ ↦ ⟨0, hn⟩⟩
  let M : ℝ := (|u| + 1) / (c * N)
  let U : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioi M
  have hU_sub : U ⊆ {A | u ≤ zeta p n (isingCube n) A} := by
    intro A hA
    have hsum : N * M ≤ ∑ idx : ι, A idx := by
      have hconst : N * M = ∑ _ : ι, M := by simp [N]
      rw [hconst]
      exact Finset.sum_le_sum fun idx _ ↦ (hA idx (Set.mem_univ idx)).le
    have hc_mul : u ≤ c * ∑ idx : ι, A idx := by
      have h1 : |u| + 1 = c * (N * M) := by
        dsimp only [M]
        field_simp [hc_pos.ne', hN_pos.ne']
      calc
        u ≤ |u| + 1 := by linarith [le_abs_self u]
        _ = c * (N * M) := h1
        _ ≤ c * ∑ idx : ι, A idx := mul_le_mul_of_nonneg_left hsum hc_pos.le
    exact hc_mul.trans (inv_sqrt_mul_sum_le_zeta_isingCube hn A)
  have hU_meas : (stdGaussianOn ι) U = ∏ _ : ι, (gaussianReal 0 1) (Set.Ioi M) := by
    rw [stdGaussianOn_def]
    exact Measure.pi_pi (fun _ : ι ↦ gaussianReal 0 1) (fun _ : ι ↦ Set.Ioi M)
  have hfac_ne : (gaussianReal 0 1) (Set.Ioi M) ≠ 0 := by
    have hpos_real : 0 < (gaussianReal 0 1).real (Set.Ioi M) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero M]
      exact div_pos (TauCeti.Real.erfc_pos _) zero_lt_two
    exact fun h0 ↦ by simp [measureReal_def, h0] at hpos_real
  have hU_ne : (stdGaussianOn ι) U ≠ 0 := by
    rw [hU_meas]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hfac_ne
  have hU_pos : 0 < (stdGaussianOn ι).real U :=
    ENNReal.toReal_pos hU_ne (measure_ne_top _ _)
  exact hU_pos.trans_le (measureReal_mono hU_sub)

/-- Finite-`n` Chernoff upper bound `(eq:ldpeq21)` for any `c3 > 0`:
`n⁻¹ log P(zeta p n (isingCube n) A ≥ u) ≤ phiIsingObj p u c3`. -/
theorem inv_n_log_measureReal_zeta_isingCube_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (u : ℝ) {c3 : ℝ} (hc3 : 0 < c3) :
    (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}) ≤
      phiIsingObj p u c3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μ := stdGaussianOn (Fin p → Fin n)
  let f : ((Fin p → Fin n) → ℝ) → ℝ := fun A ↦
    Real.exp (c3 * (n : ℝ) * zeta p n (isingCube n) A)
  have hf_int : Integrable f μ := by
    simpa only [f, mul_assoc] using integrable_exp_mul_zeta_isingCube hn (c3 * (n : ℝ))
  have hset : {A | u ≤ zeta p n (isingCube n) A} = {A | Real.exp (c3 * (n : ℝ) * u) ≤ f A} := by
    ext A
    simp only [Set.mem_ofPred_eq, f, Real.exp_le_exp]
    exact (mul_le_mul_iff_right₀ (mul_pos hc3 hn_pos)).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun A ↦ (Real.exp_pos _).le) hf_int (Real.exp (c3 * (n : ℝ) * u))
  rw [← hset] at hmarkov
  have hP_pos : 0 < μ.real {A | u ≤ zeta p n (isingCube n) A} :=
    measureReal_zeta_isingCube_pos hn u
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hP_pos) hmarkov
  rw [Real.log_mul (Real.exp_pos _).ne' hP_pos.ne', Real.log_exp] at hlog
  have hinv_log : (n : ℝ)⁻¹ * Real.log (μ.real {A | u ≤ zeta p n (isingCube n) A}) ≤
      (n : ℝ)⁻¹ * Real.log (∫ A, f A ∂μ) - c3 * u := by
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    have hsimp : (n : ℝ)⁻¹ * (c3 * (n : ℝ) * u +
        Real.log (μ.real {A | u ≤ zeta p n (isingCube n) A})) =
        c3 * u + (n : ℝ)⁻¹ * Real.log (μ.real {A | u ≤ zeta p n (isingCube n) A}) := by
      field_simp [hn_pos.ne']
    linarith [hmul, hsimp]
  have hcor := log_integral_exp_n_zeta_le hp hn
    (isingCube_nonempty n) (isingCube_subset_unitSphere hn) hc3
  rw [log_integral_exp_isingCube_eq hp hn c3] at hcor
  have hfin : (n : ℝ)⁻¹ * Real.log (∫ A, f A ∂μ) ≤
      c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) := hcor
  rw [phiIsingObj_def]
  linarith

/-- Finite-`n` **Theorem 4** (`\label{thm:thm4}`, `eq:thm4eq1`): for all `1 ≤ p`, `1 ≤ n`, and any
`c3hat > 0` satisfying `(eq:thmeq00)`,
`n⁻¹ log P(zeta p n (isingCube n) A ≥ u) ≤ phiIsing p u c3hat`. -/
theorem theorem_4_finite {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {u c3hat : ℝ} (hc3 : 0 < c3hat)
    (hcrit : (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
      Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p))) :
    (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}) ≤
      phiIsing p u c3hat := by
  have ⟨_, _, hphi⟩ := phiIsingObj_eq_of_crit hp hcrit
  rw [hphi]
  exact inv_n_log_measureReal_zeta_isingCube_le hp hn u hc3

private lemma hasLaw_sum_stdGaussianOn {ι : Type*} [Fintype ι] :
    HasLaw (fun A : ι → ℝ ↦ ∑ idx : ι, A idx) (gaussianReal 0 (Fintype.card ι : ℝ≥0))
      (stdGaussianOn ι) := by
  let Z : (ι → ℝ) → ℝ := fun A ↦ ∑ idx : ι, A idx
  have hZ_meas : Measurable Z := by fun_prop
  refine ⟨hZ_meas.aemeasurable, Measure.ext_of_charFun ?_⟩
  ext t
  rw [MeasureTheory.charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]
  have hexp : (fun A : ι → ℝ ↦ Complex.exp ((t : ℂ) * (Z A : ℂ) * Complex.I)) =
      fun A : ι → ℝ ↦ ∏ idx : ι, Complex.exp ((t : ℂ) * (A idx : ℂ) * Complex.I) := by
    ext A
    rw [← Complex.exp_sum]
    congr 1
    simp only [Z, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hexp, stdGaussianOn_def,
    integral_fintype_prod_eq_prod
      (fun (_ : ι) (x : ℝ) ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))]
  have hterm :
      (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1) =
        Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [← MeasureTheory.charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ]
  rw [← Complex.exp_nat_mul, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_natCast]
  congr 1
  push_cast
  ring

private lemma isCoboundedUnder_inv_n_log_zeta (p : ℕ) (u : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A})) := by
  let B : ℝ := -((max u 0 + 1) ^ 2 / 2)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, B ≤ (n : ℝ)⁻¹ * Real.log
      ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}) := by
    filter_upwards [Filter.eventually_ge_atTop 8] with n hn8
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let ι := Fin p → Fin n
    let c : ℝ := ((Real.sqrt n)⁻¹) ^ (p + 1)
    let Z : (ι → ℝ) → ℝ := fun A ↦ c * ∑ idx : ι, A idx
    have hlaw_Z : HasLaw Z (gaussianReal (c * 0) (.mk (c ^ 2) (sq_nonneg _) * Fintype.card ι))
        (stdGaussianOn ι) :=
      gaussianReal_const_mul hasLaw_sum_stdGaussianOn c
    have hvar : (.mk (c ^ 2) (sq_nonneg _) * (Fintype.card ι : ℝ≥0)) = ((n : ℝ)⁻¹).toNNReal := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast]
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hn_pos.le)]
      have hcard : (Fintype.card ι : ℝ) = (n : ℝ) ^ p := by simp [ι]
      rw [hcard]
      dsimp only [c]
      rw [← pow_mul, mul_comm (p + 1) 2, pow_mul, inv_pow, Real.sq_sqrt hn_pos.le,
        inv_pow, pow_succ']
      field_simp [hn_pos.ne']
    rw [mul_zero, hvar] at hlaw_Z
    let v : ℝ≥0 := ((n : ℝ)⁻¹).toNNReal
    have hv_coe : (v : ℝ) = (n : ℝ)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hn_pos.le)
    have hsub : {A : ι → ℝ | Z A ∈ Set.Ioi (max u 0)} ⊆ {A | u ≤ zeta p n (isingCube n) A} := by
      intro A hA
      have h1 : u ≤ Z A := (le_max_left u 0).trans (Set.mem_Ioi.mp hA).le
      exact h1.trans (inv_sqrt_mul_sum_le_zeta_isingCube hn A)
    have hmeas_eq : (gaussianReal 0 v).real (Set.Ioi (max u 0)) =
        (stdGaussianOn ι).real {A : ι → ℝ | Z A ∈ Set.Ioi (max u 0)} :=
      (hlaw_Z.measureReal_eq (p := fun y : ℝ ↦ y ∈ Set.Ioi (max u 0)) measurableSet_Ioi).symm
    have hpdf_le : gaussianPDFReal 0 v (max u 0 + 1) ≤
        (stdGaussianOn ι).real {A | u ≤ zeta p n (isingCube n) A} := by
      have h1 := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
        (m := 0) (s := max u 0) (t := 1) v (le_max_right u 0)
      rw [one_mul, hmeas_eq] at h1
      exact h1.trans (measureReal_mono hsub)
    have hsqrt_le : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one, hv_coe]
      have hn_real : (8 : ℝ) ≤ n := by exact_mod_cast hn8
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      calc
        2 * Real.pi * (n : ℝ)⁻¹ ≤ 2 * 4 * 8⁻¹ := by gcongr
        _ = 1 := by norm_num
    have hexp_le : Real.exp (-((max u 0 + 1) ^ 2 / 2) * n) ≤
        gaussianPDFReal 0 v (max u 0 + 1) := by
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_zero]
      have h1 : 1 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
        rw [one_le_inv₀ (Real.sqrt_pos.mpr (by rw [hv_coe]; positivity))]
        exact hsqrt_le
      have hexp_eq : -((max u 0 + 1) ^ 2 / 2) * n = -(max u 0 + 1) ^ 2 / (2 * (v : ℝ)) := by
        rw [hv_coe]; field_simp [hn_pos.ne']
      rw [hexp_eq]
      exact le_mul_of_one_le_left (Real.exp_pos _).le h1
    have hlog := Real.log_le_log (Real.exp_pos _) (hexp_le.trans hpdf_le)
    rw [Real.log_exp] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    have hB : (n : ℝ)⁻¹ * (-((max u 0 + 1) ^ 2 / 2) * n) = B := by
      dsimp only [B]; field_simp [hn_pos.ne']
    linarith [hdiv, hB]
  exact Filter.IsBoundedUnder.isCoboundedUnder_le ⟨B, hev⟩

/-- Asymptotic **Theorem 4** (`\label{thm:thm4}`, `eq:thm4eq1`, `multpartsph.tex:1802`): for `1 ≤ p`
and any `c3hat > 0` satisfying `(eq:thmeq00)`,
`limsup_{n → ∞} n⁻¹ log P(zeta p n (isingCube n) A ≥ u) ≤ phiIsing p u c3hat`. -/
theorem theorem_4 {p : ℕ} (hp : 1 ≤ p) {u c3hat : ℝ} (hc3 : 0 < c3hat)
    (hcrit : (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
      Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p))) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}))
      Filter.atTop ≤ phiIsing p u c3hat := by
  refine Filter.limsup_le_of_le (isCoboundedUnder_inv_n_log_zeta p u) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact theorem_4_finite hp hn hc3 hcrit

/-- Limit form of `Theorem 4`: whenever the large-deviation limit `L` exists,
`L ≤ phiIsing p u c3hat`. -/
theorem theorem_4_of_tendsto {p : ℕ} (hp : 1 ≤ p) {u c3hat L : ℝ} (hc3 : 0 < c3hat)
    (hcrit : (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
      Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p)))
    (ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}))
      Filter.atTop (𝓝 L)) :
    L ≤ phiIsing p u c3hat := by
  refine le_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact theorem_4_finite hp hn hc3 hcrit

/-- Combined `Theorem 4` above the threshold `√(2p / π) < u`: guarantees existence of the positive
minimizer `c3hat > 0` satisfying `(eq:thmeq00)` together with the asymptotic LDP upper bound
`(eq:thm4eq1)`. -/
theorem theorem_4_of_threshold {p : ℕ} (hp : 1 ≤ p) {u : ℝ}
    (hu : Real.sqrt (2 * p / Real.pi) < u) :
    ∃ c3hat > 0, IsMinOn (phiIsingObj p u) (Set.Ioi 0) c3hat ∧
      (TauCeti.Real.erfc (-c3hat * Real.sqrt p / Real.sqrt 2))⁻¹ =
        Real.exp (c3hat ^ 2 * p / 2) * (u - c3hat) * Real.sqrt (Real.pi / (2 * p)) ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
          ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (isingCube n) A}))
        Filter.atTop ≤ phiIsing p u c3hat := by
  obtain ⟨c3hat, hc3_pos, hmin, heq00, _⟩ := exists_isMinOn_phiIsingObj hp hu
  exact ⟨c3hat, hc3_pos, hmin, heq00, theorem_4 hp hc3_pos heq00⟩

/-! ### Ising Ground State Energy Upper Bound (`eq:ldpeq25`–`eq:ldpeq27`) and `Table 2` -/

/-- Equivalence between `isingGSObj p c3 < u` and `phiIsingObj p u c3 < 0` for `0 < c3`
(`eq:ldpeq25`). -/
theorem isingGSObj_lt_iff {p : ℕ} {u c3 : ℝ} (hc3 : 0 < c3) :
    isingGSObj p c3 < u ↔ phiIsingObj p u c3 < 0 := by
  rw [isingGSObj_def, phiIsingObj_def]
  have heq : c3 * (c3 / 2 + c3⁻¹ * Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2))) =
      c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) := by
    field_simp [hc3.ne']
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hc3
    rw [heq] at hmul
    linarith
  · intro h
    have hmul : c3 * (c3 / 2 + c3⁻¹ *
        Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2))) < c3 * u := by
      rw [heq]; linarith
    exact lt_of_mul_lt_mul_left hmul hc3.le

/-- Uniform lower bound `0` and `BddBelow` for `isingGSObj p '' Set.Ioi 0` for all `p : ℕ`. -/
theorem bddBelow_isingGSObj_image (p : ℕ) :
    BddBelow (isingGSObj p '' Set.Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c3, hc3, rfl⟩
  have hc3_pos : 0 < c3 := hc3
  rw [isingGSObj_def]
  have harg : -c3 * Real.sqrt p / Real.sqrt 2 ≤ 0 := by
    rw [neg_mul, neg_div, neg_nonpos]; positivity
  have herfc : 1 ≤ TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2) := by
    simpa only [TauCeti.Real.erfc_zero] using TauCeti.Real.strictAnti_erfc.antitone harg
  have hlog : 0 ≤ Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) :=
    Real.log_nonneg herfc
  positivity

/-- Strict positivity `0 < uGSSk p` of the Ising ground-state upper bound for all `1 ≤ p`. -/
theorem uGSSk_pos {p : ℕ} (hp : 1 ≤ p) : 0 < uGSSk p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let δ₁ : ℝ := (Real.sqrt (2 * p))⁻¹
  let δ₂ : ℝ := Real.sqrt (p / (2 * Real.pi)) * Real.exp (-1)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := by
    have h1 : 0 < δ₁ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h2 : 0 < δ₂ :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hp_pos (by positivity))) (Real.exp_pos _)
    exact lt_min h1 h2
  have hlow : ∀ c3 ∈ Set.Ioi (0 : ℝ), δ ≤ isingGSObj p c3 := by
    intro c3 hc3
    have hc3_pos : 0 < c3 := hc3
    rw [isingGSObj_def]
    let t : ℝ := c3 * Real.sqrt p / Real.sqrt 2
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have harg : -c3 * Real.sqrt p / Real.sqrt 2 = -t := by dsimp only [t]; ring
    rw [harg]
    have hnt : -t ≤ 0 := by linarith
    have herfc_gt1 : 1 ≤ TauCeti.Real.erfc (-t) := by
      simpa only [TauCeti.Real.erfc_zero] using TauCeti.Real.strictAnti_erfc.antitone hnt
    have hlog_nonneg : 0 ≤ Real.log (TauCeti.Real.erfc (-t)) := Real.log_nonneg herfc_gt1
    by_cases ht1 : 1 ≤ t
    · have hc3_ge : Real.sqrt 2 / Real.sqrt p ≤ c3 := by
        dsimp only [t] at ht1
        rw [div_le_iff₀ hsrp_pos]
        simpa only [one_mul] using (le_div_iff₀ hsr2_pos).mp ht1
      have hhalf : δ₁ ≤ c3 / 2 := by
        have hsq : Real.sqrt 2 / Real.sqrt p / 2 = δ₁ := by
          dsimp only [δ₁]
          rw [Real.sqrt_mul zero_le_two]
          have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
          calc
            Real.sqrt 2 / Real.sqrt p / 2 =
                Real.sqrt 2 / Real.sqrt p / (Real.sqrt 2 * Real.sqrt 2) := by rw [← h2]
            _ = (Real.sqrt 2 * Real.sqrt p)⁻¹ := by
              field_simp [hsr2_pos.ne', hsrp_pos.ne']
        linarith
      have hnonneg : 0 ≤ c3⁻¹ * Real.log (TauCeti.Real.erfc (-t)) :=
        mul_nonneg (inv_nonneg.mpr hc3_pos.le) hlog_nonneg
      exact (min_le_left δ₁ δ₂).trans (by linarith)
    · have ht_lt1 : t < 1 := lt_of_not_ge ht1
      have hlog_ge : TauCeti.Real.erf t / 2 ≤ Real.log (TauCeti.Real.erfc (-t)) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (TauCeti.Real.erfc_pos (-t)))
        rw [Real.log_inv] at hinv
        have hge : 1 - (TauCeti.Real.erfc (-t))⁻¹ ≤ Real.log (TauCeti.Real.erfc (-t)) := by
          linarith
        have herfc_neg : TauCeti.Real.erfc (-t) = 1 + TauCeti.Real.erf t := by
          rw [TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]; ring
        have herf_nonneg : 0 ≤ TauCeti.Real.erf t := TauCeti.Real.erf_nonneg ht_pos.le
        have herfc_lt2 : TauCeti.Real.erfc (-t) < 2 := TauCeti.Real.erfc_lt_two (-t)
        have hfrac : TauCeti.Real.erf t / 2 ≤ 1 - (TauCeti.Real.erfc (-t))⁻¹ := by
          rw [show 1 - (TauCeti.Real.erfc (-t))⁻¹ =
              TauCeti.Real.erf t / TauCeti.Real.erfc (-t) by
            rw [herfc_neg]; field_simp [(by linarith : 1 + TauCeti.Real.erf t ≠ 0)]; ring]
          exact div_le_div_of_nonneg_left herf_nonneg (by positivity) herfc_lt2.le
        exact hfrac.trans hge
      have herf_ge : 2 / Real.sqrt Real.pi * (t * Real.exp (-1)) ≤ TauCeti.Real.erf t := by
        rw [TauCeti.Real.erf_def]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint : t * Real.exp (-1) = ∫ _ in (0 : ℝ)..t, Real.exp (-1) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        rw [hint]
        refine intervalIntegral.integral_mono_on ht_pos.le intervalIntegrable_const
          ((continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable 0 t)
          fun s hs ↦ ?_
        rw [Real.exp_le_exp]
        have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        linarith
      have hterm_ge : δ₂ ≤ c3⁻¹ * Real.log (TauCeti.Real.erfc (-t)) := by
        have h1 : c3⁻¹ * (TauCeti.Real.erf t / 2) ≤ c3⁻¹ * Real.log (TauCeti.Real.erfc (-t)) :=
          mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hc3_pos.le)
        have h2 : δ₂ = c3⁻¹ * (2 / Real.sqrt Real.pi * (t * Real.exp (-1)) / 2) := by
          dsimp only [δ₂, t]
          rw [Real.sqrt_div hp_pos.le, Real.sqrt_mul zero_le_two]
          field_simp [hc3_pos.ne', hsr2_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        have h3 : c3⁻¹ * (2 / Real.sqrt Real.pi * (t * Real.exp (-1)) / 2) ≤
            c3⁻¹ * (TauCeti.Real.erf t / 2) := by
          gcongr
        linarith
      exact (min_le_right δ₁ δ₂).trans (by linarith)
  have hne : (isingGSObj p '' Set.Ioi 0).Nonempty := ⟨isingGSObj p 1, 1, one_pos, rfl⟩
  rw [uGSSk_def]
  exact hδ_pos.trans_le (le_csInf hne (by rintro _ ⟨c3, hc3, rfl⟩; exact hlow c3 hc3))

/-- Single-partite Ising GSE upper bound `(eq:ldpeq26)`: for all `1 ≤ p` and `1 ≤ n`,
`E[zeta p n (isingCube n) A] ≤ uGSSk p`. -/
theorem expectation_zeta_isingCube_le_uGSSk {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (∫ A, zeta p n (isingCube n) A ∂stdGaussianOn (Fin p → Fin n)) ≤ uGSSk p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μ := stdGaussianOn (Fin p → Fin n)
  have hzeta_int : Integrable (zeta p n (isingCube n)) μ := integrable_zeta_isingCube hn
  rw [uGSSk_def]
  refine le_csInf ⟨isingGSObj p 1, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨c3, hc3, rfl⟩
  have hexp_int : Integrable (fun A ↦ Real.exp (c3 * (n : ℝ) * zeta p n (isingCube n) A)) μ := by
    simpa only [mul_assoc] using integrable_exp_mul_zeta_isingCube hn (c3 * (n : ℝ))
  have hjensen := integral_le_inv_mul_log_integral_exp hzeta_int (mul_pos hc3 hn_pos)
    (by simpa only [mul_assoc] using hexp_int)
  have hcor := log_integral_exp_n_zeta_le hp hn
    (isingCube_nonempty n) (isingCube_subset_unitSphere hn) hc3
  rw [log_integral_exp_isingCube_eq hp hn c3] at hcor
  have hbound : (n : ℝ)⁻¹ *
      Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n (isingCube n) A) ∂μ) ≤
      c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) := hcor
  have hmul_c3 := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc3.le)
  have hlhs : (c3 * (n : ℝ))⁻¹ *
        Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n (isingCube n) A) ∂μ) =
      c3⁻¹ * ((n : ℝ)⁻¹ *
        Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n (isingCube n) A) ∂μ)) := by
    rw [mul_inv, mul_assoc]
  have hrhs : c3⁻¹ * (c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2))) =
      isingGSObj p c3 := by
    rw [isingGSObj_def]
    field_simp [hc3.ne']
  rw [hlhs] at hjensen
  linarith [hjensen, hmul_c3, hrhs]

/-- Equivalence between the two characterizations of `uGSSk` in `(eq:ldpeq25)`
(`multpartsph.tex:1859, 1866`):
`uGSSk p = sInf {u : ℝ | ∃ c3 > 0, phiIsingObj p u c3 < 0}`. -/
theorem uGSSk_eq_sInf_phiIsingObj_lt_zero (p : ℕ) :
    uGSSk p = sInf {u : ℝ | ∃ c3 > 0, phiIsingObj p u c3 < 0} := by
  let S : Set ℝ := {u : ℝ | ∃ c3 > 0, phiIsingObj p u c3 < 0}
  have hS_ne : S.Nonempty := ⟨isingGSObj p 1 + 1, 1, one_pos,
    (isingGSObj_lt_iff one_pos).mp (by linarith)⟩
  have hS_bdd : BddBelow S := by
    refine ⟨uGSSk p, ?_⟩
    rintro u ⟨c3, hc3, hphi⟩
    have hlt : isingGSObj p c3 < u := (isingGSObj_lt_iff hc3).mpr hphi
    have hle : uGSSk p ≤ isingGSObj p c3 := by
      rw [uGSSk_def]
      exact csInf_le (bddBelow_isingGSObj_image p) ⟨c3, hc3, rfl⟩
    linarith
  refine le_antisymm (le_csInf hS_ne fun u hu ↦ ?_) ?_
  · rcases hu with ⟨c3, hc3, hphi⟩
    have hle : uGSSk p ≤ isingGSObj p c3 := by
      rw [uGSSk_def]
      exact csInf_le (bddBelow_isingGSObj_image p) ⟨c3, hc3, rfl⟩
    exact le_of_lt (hle.trans_lt ((isingGSObj_lt_iff hc3).mpr hphi))
  · rw [uGSSk_def]
    refine le_csInf ⟨isingGSObj p 1, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨c3, hc3, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hS_bdd ⟨c3, hc3, (isingGSObj_lt_iff hc3).mp (by linarith)⟩

/-- Exact finite-`n` evaluation of the `2-spl RDT` upper-bound functional on the Ising hypercube:
for all `1 ≤ p`, `1 ≤ n`, and `0 < c3`,
`(√p)⁻¹ * xiU0 p n (isingCube n) (c3 * √n) = isingGSObj p c3`. -/
theorem inv_sqrt_p_mul_xiU0_isingCube_eq {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (Real.sqrt p)⁻¹ * xiU0 p n (isingCube n) (c3 * Real.sqrt n) = isingGSObj p c3 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [xiU0_def, isingGSObj_def]
  have hlog : (Real.sqrt p)⁻¹ * ((Real.sqrt p / Real.sqrt n) *
      (-(c3 * Real.sqrt n / 2) * ((p : ℝ) - 1) +
        (c3 * Real.sqrt n)⁻¹ * Real.log (∫ g : Fin n → ℝ,
          Real.exp (c3 * Real.sqrt n * Real.sqrt p *
            ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin n)))) =
      c3⁻¹ * (-(c3 ^ 2 / 2) * ((p : ℝ) - 1) + (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin n → ℝ, Real.exp (c3 * Real.sqrt n * Real.sqrt p *
          ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin n))) := by
    field_simp [hsrp_pos.ne', hsrn_pos.ne', hc3.ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  rw [hlog, log_integral_exp_isingCube_eq hp hn c3]
  field_simp [hc3.ne']

/-- Ising GSE upper bounds `(eq:ldpeq26)` and `(eq:ldpeq27)`: for all `1 ≤ p` and `1 ≤ n`,
`E[zeta p n (isingCube n) A] ≤ uGSSk p` and
`(√n)⁻¹ E[varphi p n (fun _ ↦ isingCube n) A] ≤ √p * uGSSk p`. -/
theorem ising_gse_upper_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (∫ A, zeta p n (isingCube n) A ∂stdGaussianOn (Fin p → Fin n)) ≤ uGSSk p ∧
      (Real.sqrt n)⁻¹ *
        ∫ A, varphi p n (fun _ ↦ isingCube n) A ∂stdGaussianOn (Fin p → Fin n) ≤
          Real.sqrt p * uGSSk p := by
  refine ⟨expectation_zeta_isingCube_le_uGSSk hp hn, ?_⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hle_uGSSk : (Real.sqrt p)⁻¹ * ((Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ isingCube n) A ∂stdGaussianOn (Fin p → Fin n)) ≤ uGSSk p := by
    rw [uGSSk_def]
    refine le_csInf ⟨isingGSObj p 1, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨c3, hc3, rfl⟩
    have hsand := expectation_varphi_le_xiU0 hp
      (isingCube_nonempty n) (isingCube_subset_unitSphere hn) (mul_pos hc3 hsrn_pos)
    have hmul := mul_le_mul_of_nonneg_left hsand (inv_nonneg.mpr hsrp_pos.le)
    rwa [inv_sqrt_p_mul_xiU0_isingCube_eq hp hn hc3] at hmul
  have hmul := mul_le_mul_of_nonneg_left hle_uGSSk hsrp_pos.le
  have hlhs : Real.sqrt p * ((Real.sqrt p)⁻¹ * ((Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ isingCube n) A ∂stdGaussianOn (Fin p → Fin n))) =
      (Real.sqrt n)⁻¹ *
        ∫ A, varphi p n (fun _ ↦ isingCube n) A ∂stdGaussianOn (Fin p → Fin n) := by
    field_simp [hsrp_pos.ne']
  rwa [hlhs] at hmul

/-- Instantiation of `Corollary 3` on the Ising hypercube (`multpartsph.tex:1882, 1966`):
for even `1 ≤ p`, if the single-partite Ising GSE achieves the second-partial-lifting bound
`uGSSk p`, then the multipartite Ising GSE equals `√p * uGSSk p`. -/
theorem ising_multipartite_gse_of_single_partite {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    (hSP : Tendsto (fun n ↦ ∫ A, zeta p n (isingCube n) A ∂stdGaussianOn (Fin p → Fin n))
      atTop (𝓝 (uGSSk p))) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ isingCube n) A ∂stdGaussianOn (Fin p → Fin n))
      atTop (𝓝 (Real.sqrt p * uGSSk p)) := by
  refine corollary_3_multipartite_gse hp hp_even isingCube
    (fun n _ ↦ isingCube_nonempty n) (fun n hn ↦ isingCube_subset_unitSphere hn) hSP ?_
  intro ε hε
  have hne : (isingGSObj p '' Set.Ioi 0).Nonempty := ⟨isingGSObj p 1, 1, one_pos, rfl⟩
  have hlt : sInf (isingGSObj p '' Set.Ioi 0) < uGSSk p + ε := by rw [← uGSSk_def]; linarith
  obtain ⟨_, ⟨c3, hc3, rfl⟩, hc3_lt⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨c3, hc3, isingGSObj p c3, ?_, hc3_lt.le⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (inv_sqrt_p_mul_xiU0_isingCube_eq hp hn hc3).symm

/-- First absolute moment of a standard Gaussian: `∫ x, |x| ∂N(0, 1) = √(2 / π)`. -/
theorem integral_abs_gaussianReal :
    ∫ x : ℝ, |x| ∂gaussianReal 0 1 = Real.sqrt (2 / Real.pi) := by
  let f : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * |x|
  have hint0 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  have hint : Integrable f volume := by
    simpa only [f, smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp hint0
  have heven : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    simp only [f, TauCeti.Probability.gaussianPDFReal_zero_neg, abs_neg]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change ∫ x : ℝ, f x = _
  rw [integral_eq_two_mul_integral_Ioi_of_even hint heven]
  let G : ℝ → ℝ := fun x ↦ -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt G (f x) x := by
    intro x hx
    have h0 : 0 ≤ x := hx
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
        (-x * Real.exp (-(x ^ 2 / 2))) x := by
      have hin : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
        convert (((hasDerivAt_id' x).pow 2).div_const 2).neg using 1
        ring
      simpa only [mul_comm] using hin.exp
    have hG := hexp.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    have hval : -(Real.sqrt (2 * Real.pi))⁻¹ * (-x * Real.exp (-(x ^ 2 / 2))) = f x := by
      dsimp only [f]
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_of_nonneg h0]
      ring
    simpa only [G, hval] using hG
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := fun x _ ↦
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (abs_nonneg x)
  have htend_arg : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two)
  have htend : Tendsto G atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp htend_arg).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    simpa only [G, Function.comp_def, mul_zero] using h
  have hint_Ioi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  have hG0 : G 0 = -(Real.sqrt (2 * Real.pi))⁻¹ := by simp [G]
  rw [hint_Ioi, hG0, zero_sub, neg_neg]
  have hlhs_nn : 0 ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hsq : (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = (Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  exact (sq_eq_sq₀ hlhs_nn (Real.sqrt_nonneg _)).mp hsq

/-- First-lifting (replica symmetric) prediction `ξ^{(1)}_{sk}(p) = p √(2 / π)` from `Table 2`
(`multpartsph.tex:1920`). -/
theorem xiSkOne_eq {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (Real.sqrt p / Real.sqrt n) * ∫ g : Fin n → ℝ,
        Real.sqrt p * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, |g i|) ∂stdGaussianOn (Fin n) =
      (p : ℝ) * Real.sqrt (2 / Real.pi) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hint_i (i : Fin n) : Integrable (fun g : Fin n → ℝ ↦ |g i|) (stdGaussianOn (Fin n)) := by
    have hev := (measurePreserving_eval
      (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
    simpa only [stdGaussianOn_def, Function.comp_def, id_eq] using hev
  have heq_i (i : Fin n) :
      (∫ g : Fin n → ℝ, |g i| ∂stdGaussianOn (Fin n)) = Real.sqrt (2 / Real.pi) := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have him := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact continuous_abs.aestronglyMeasurable)
    rw [hmp.map_eq] at him
    rw [stdGaussianOn_def]
    exact him.symm.trans integral_abs_gaussianReal
  rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [heq_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsrp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
  have hsrn_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  calc
    (Real.sqrt p / Real.sqrt n) * (Real.sqrt p * ((Real.sqrt n)⁻¹ *
        ((n : ℝ) * Real.sqrt (2 / Real.pi)))) =
        (Real.sqrt p * Real.sqrt p) * ((n : ℝ) / (Real.sqrt n * Real.sqrt n)) *
          Real.sqrt (2 / Real.pi) := by ring
    _ = (p : ℝ) * ((n : ℝ) / (n : ℝ)) * Real.sqrt (2 / Real.pi) := by rw [hsrp_sq, hsrn_sq]
    _ = (p : ℝ) * Real.sqrt (2 / Real.pi) := by field_simp [hn_pos.ne']

/-- Supremum form of `xiSkOne_eq`:
`(√p / √n) ∫ g, √p (⨆ x ∈ isingCube n, g ⬝ x) ∂stdGaussianOn (Fin n) = p √(2 / π)`. -/
theorem xiSkOne_iSup_eq {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (Real.sqrt p / Real.sqrt n) * ∫ g : Fin n → ℝ,
        Real.sqrt p * ⨆ x : ↥(isingCube n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i
        ∂stdGaussianOn (Fin n) =
      (p : ℝ) * Real.sqrt (2 / Real.pi) := by
  simp_rw [iSup_isingCube_inner_eq_sum_abs hn]
  exact xiSkOne_eq hp hn

end Papers.arxiv_2509_05916
