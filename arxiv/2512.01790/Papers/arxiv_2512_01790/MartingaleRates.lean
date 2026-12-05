module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.AlmostSureConvergence
public import PaperLib.Probability.Martingale.Concentration

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Martingale Rates of Convergence and Cesàro Recurrence for HSNA

This module formalizes the martingale concentration and Cesàro recurrence components of Appendix B
of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for
logistic regression"* (`arXiv:2512.01790v1`):

1. **Freedman–Borel–Cantelli logarithmic law (`martingale_eventually_abs_le_const_mul_sqrt_log`)**:
   any real-valued martingale starting at `0` with uniformly bounded increments
   `|X_{k+1} - X_k| ≤ b` almost surely satisfies
   $|X_n| \le 4 b \sqrt{n \log n}$ eventually almost surely.
2. **Martingale innovation $M_n$ and Hessian-weight martingale $T_n$ (Appendix B, Equations (55),
   (61), (71)–(72), (88), and `\label{hsna_th_rates_eq23}`)**:
   - `martingaleEps`: $\varepsilon_{k+1} = Z_{k+1} - \nabla G(\widehat{\theta}_k)$,
   - `martingaleM`: $M_n = \sum_{k=0}^{n-1} \overline{S}_k^{-1} \varepsilon_{k+1}$ with
     $\|M_n\|^2 = \mathcal{O}(n \log n)$ a.s. via predictable level truncation and Theorem 3.1,
   - `martingaleT`: $T_n = \sum_{k=1}^n (c_k \Phi_k \Phi_k^T - \mathbb{E}[c_k \Phi_k \Phi_k^T
     \mid \mathcal{F}_{k-1}])$ with $\|T_n\|^2 = \mathcal{O}(n \log n)$ a.s.
3. **Cesàro linear recurrence rate (`cesaro_rate_sqrt_log_div`)**:
   if $L_{n+1} \le (1 - \frac{e}{n+1}) L_n + \frac{A}{n+1}\sqrt{\frac{\log n}{n}}$ with $e > 1/2$
   and $A \ge 0$, then $L_n = \mathcal{O}(\sqrt{\log n / n})$.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Elementary Cesàro Recurrence at Rate $\sqrt{\log n / n}$ -/

section DeterministicRateHelpers

/-- **Cesàro linear recurrence at rate $\sqrt{\log n / n}$**
(`main.tex`, Appendix B, Equations (83)–(85),
`\label{hsna_th_rates_eq13b}`–`\label{hsna_th_rates_eq15}`):
if $L_{n+1} \le \left(1 - \frac{e}{n+1}\right) L_n + \frac{A}{n+1} \sqrt{\frac{\log n}{n}}$ for
all $n \ge N_0 \ge 2$ with $e > 1/2$ and $A \ge 0$, then there exists $C > 0$ such that
$L_n \le C \sqrt{\frac{\log n}{n}}$ for all $n \ge 2$. -/
theorem cesaro_rate_sqrt_log_div {L : ℕ → ℝ} {e A : ℝ} {N₀ : ℕ}
    (he : 1 / 2 < e) (hA : 0 ≤ A) (hN₀ : 2 ≤ N₀)
    (hstep : ∀ n ≥ N₀, L (n + 1) ≤
      (1 - e / ((n : ℝ) + 1)) * L n +
        (A / ((n : ℝ) + 1)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2, L n ≤ C * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  let δ : ℝ := (e - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have he_sub : 1 / 2 + δ = e - δ := by dsimp only [δ]; ring
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 / 2 - δ) ^ 2 / (2 * δ) + e + 2)
  let N : ℕ := max N₀ (max N₁ 2)
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_ge_2 : 2 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let initSet : Finset ℕ := Finset.Icc 2 N
  have hinit_ne : initSet.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hN_ge_2⟩⟩
  let Minit : ℝ := initSet.sup' hinit_ne
    (fun k ↦ L k / Real.sqrt (Real.log (k : ℝ) / (k : ℝ)))
  let C : ℝ := max (max Minit (A / δ)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_ge_Minit : Minit ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge_A : A / δ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hAC_le_δ : A / C ≤ δ := by
    rw [div_le_iff₀ hC_pos]
    have h1 := mul_le_mul_of_nonneg_right hC_ge_A hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne', mul_comm] at h1
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  by_cases hnN : n ≤ N
  · have hmem : n ∈ initSet := Finset.mem_Icc.mpr ⟨hn, hnN⟩
    have hsup : L n / Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ Minit :=
      Finset.le_sup' (fun k ↦ L k / Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) hmem
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hlog_pos (by positivity))
    exact (div_le_iff₀ hsqrt_pos).mp (hsup.trans hC_ge_Minit)
  · push Not at hnN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnN.le
    have hbase_N : L N ≤ C * Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) := by
      have hmem : N ∈ initSet := Finset.mem_Icc.mpr ⟨hN_ge_2, le_rfl⟩
      have hsup : L N / Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) ≤ Minit :=
        Finset.le_sup' (fun k ↦ L k / Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) hmem
      have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (Real.log_pos hN_gt1) (by positivity))
      exact (div_le_iff₀ hsqrt_pos).mp (hsup.trans hC_ge_Minit)
    induction m with
    | zero => simpa only [add_zero] using hbase_N
    | succ k ih =>
      have hk_ge_N : N ≤ N + k := Nat.le_add_right N k
      have hk_ge_2 : 2 ≤ N + k := hN_ge_2.trans hk_ge_N
      have hk_ge_N₀ : N₀ ≤ N + k := hN_ge_N₀.trans hk_ge_N
      have ih' : L (N + k) ≤
          C * Real.sqrt (Real.log ((N + k : ℕ) : ℝ) / ((N + k : ℕ) : ℝ)) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa only [add_zero] using hbase_N
        · exact ih hk_ge_2 (by omega)
      let x : ℝ := ((N + k : ℕ) : ℝ)
      have hx_ge_2 : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hk_ge_2
      have hx_ge_N₁ : (N₁ : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (hN_ge_N₁.trans hk_ge_N)
      have hx_pos : 0 < x := by linarith
      have hx1_pos : 0 < x + 1 := by linarith
      have hcoeff_nn : 0 ≤ 1 - e / (x + 1) := by
        rw [sub_nonneg, div_le_one hx1_pos]
        have hnn1 : 0 ≤ (1 / 2 - δ) ^ 2 / (2 * δ) := by positivity
        linarith [hN₁, hx_ge_N₁]
      have hstep_k : L (N + k + 1) ≤
          (1 - e / (x + 1)) * (C * Real.sqrt (Real.log x / x)) +
            (A / (x + 1)) * Real.sqrt (Real.log x / x) := by
        have hs := hstep (N + k) hk_ge_N₀
        dsimp only [x]
        exact hs.trans (add_le_add
          (mul_le_mul_of_nonneg_left ih' hcoeff_nn) le_rfl)
      have hlog_le : Real.log x ≤ Real.log (x + 1) :=
        Real.log_le_log hx_pos (by linarith)
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hpoly : (x + 1 - e + A / C) ^ 2 ≤ x * (x + 1) := by
        have h1 : x + 1 - e + A / C ≤ x + 1 / 2 - δ := by linarith
        have h2 : 0 ≤ x + 1 - e + A / C := by
          have hnn1 : 0 ≤ (1 / 2 - δ) ^ 2 / (2 * δ) := by positivity
          linarith [div_nonneg hA hC_pos.le, hN₁, hx_ge_N₁]
        have hsq1 : (x + 1 - e + A / C) ^ 2 ≤ (x + 1 / 2 - δ) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg h2, abs_of_nonneg (by linarith)]
            exact h1)
        have h2δx : (1 / 2 - δ) ^ 2 ≤ 2 * δ * x := by
          have hlt : (1 / 2 - δ) ^ 2 / (2 * δ) < x := by linarith [hN₁, hx_ge_N₁]
          linarith [(div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hlt]
        have hsq2 : (x + 1 / 2 - δ) ^ 2 ≤ x * (x + 1) := by nlinarith
        exact hsq1.trans hsq2
      have hsqrt_ineq : (x + 1 - e + A / C) * Real.sqrt (Real.log x / x) ≤
          (x + 1) * Real.sqrt (Real.log (x + 1) / (x + 1)) := by
        have hsq_cmp :
            ((x + 1 - e + A / C) * Real.sqrt (Real.log x / x)) ^ 2 ≤
              ((x + 1) * Real.sqrt (Real.log (x + 1) / (x + 1))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hx_pos.le),
            Real.sq_sqrt (div_nonneg (Real.log_nonneg (by linarith)) hx1_pos.le)]
          calc (x + 1 - e + A / C) ^ 2 * (Real.log x / x)
              ≤ (x * (x + 1)) * (Real.log x / x) :=
                mul_le_mul_of_nonneg_right hpoly (div_nonneg hlog_nn hx_pos.le)
            _ = (x + 1) * Real.log x := by field_simp [hx_pos.ne']
            _ ≤ (x + 1) * Real.log (x + 1) :=
                mul_le_mul_of_nonneg_left hlog_le hx1_pos.le
            _ = (x + 1) ^ 2 * (Real.log (x + 1) / (x + 1)) := by field_simp [hx1_pos.ne']
        have habs_le := sq_le_sq.mp hsq_cmp
        have hnn1 : 0 ≤ (1 / 2 - δ) ^ 2 / (2 * δ) := by positivity
        have hfac_nn : 0 ≤ x + 1 - e + A / C := by
          linarith [div_nonneg hA hC_pos.le, hN₁, hx_ge_N₁]
        rw [abs_of_nonneg (mul_nonneg hfac_nn (Real.sqrt_nonneg _)),
          abs_of_nonneg (mul_nonneg hx1_pos.le (Real.sqrt_nonneg _))] at habs_le
        exact habs_le
      have hrhs_eq :
          (1 - e / (x + 1)) * (C * Real.sqrt (Real.log x / x)) +
            (A / (x + 1)) * Real.sqrt (Real.log x / x) =
          (C / (x + 1)) * ((x + 1 - e + A / C) * Real.sqrt (Real.log x / x)) := by
        field_simp [hx1_pos.ne', hC_pos.ne']
      have hfinal :
          (C / (x + 1)) * ((x + 1 - e + A / C) * Real.sqrt (Real.log x / x)) ≤
            C * Real.sqrt (Real.log (x + 1) / (x + 1)) := by
        calc (C / (x + 1)) * ((x + 1 - e + A / C) * Real.sqrt (Real.log x / x))
            ≤ (C / (x + 1)) * ((x + 1) * Real.sqrt (Real.log (x + 1) / (x + 1))) :=
              mul_le_mul_of_nonneg_left hsqrt_ineq (div_nonneg hC_pos.le hx1_pos.le)
          _ = C * Real.sqrt (Real.log (x + 1) / (x + 1)) := by field_simp [hx1_pos.ne']
      have hcast_succ : ((N + (k + 1) : ℕ) : ℝ) = x + 1 := by
        dsimp only [x]; push_cast; ring
      rw [hcast_succ]
      exact hstep_k.trans (hrhs_eq.le.trans hfinal)

end DeterministicRateHelpers

/-! ### 2. Freedman–Borel–Cantelli Logarithmic Bound for Bounded-Increment Martingales -/

section MartingaleFreedmanRate

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

private lemma ennreal_tsum_ne_top_of_tail_lt_top (f : ℕ → ℝ≥0∞) (hf0 : f 0 ≠ ⊤) (hf1 : f 1 ≠ ⊤)
    (htail : (∑' k : ℕ, f (k + 2)) < ⊤) : (∑' N : ℕ, f N) ≠ ⊤ := by
  have hle : (∑' N : ℕ, f N) ≤ f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ ?_
    rcases n with _ | _ | k
    · simp
    · rw [Finset.sum_range_one]
      exact le_self_add.trans le_self_add
    · have hsplit : ∑ i ∈ Finset.range (k + 2), f i =
          f 0 + f 1 + ∑ j ∈ Finset.range k, f (j + 2) := by
        induction k with
        | zero => simp [Finset.sum_range_succ, add_comm]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      rw [hsplit]
      gcongr
      exact sum_le_tsum _
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf0, hf1⟩, htail.ne⟩) hle

/-- **Freedman–Borel–Cantelli logarithmic law for bounded-increment martingales**:
if `X : ℕ → Ω → ℝ` is a martingale adapted to `M.ℱ` with `X 0 =ᵐ[M.μ] 0` and uniformly bounded
increments `|X (k + 1) - X k| ≤ b` almost surely (`0 < b`), then almost surely for all
sufficiently large $n$, $|X_n(\omega)| \le 4 b \sqrt{n \log n}$. -/
theorem martingale_eventually_abs_le_const_mul_sqrt_log {X : ℕ → Ω → ℝ}
    (hX : Martingale X M.ℱ M.μ) (hX0 : X 0 =ᵐ[M.μ] 0) {b : ℝ} (hb_pos : 0 < b)
    (hb : ∀ k : ℕ, ∀ᵐ ω ∂M.μ, |X (k + 1) ω - X k ω| ≤ b) :
    ∀ᵐ ω ∂M.μ, ∀ᶠ n : ℕ in atTop,
      |X n ω| ≤ 4 * b * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hpqv_le : ∀ N : ℕ, ∀ᵐ ω ∂M.μ,
      predictableQuadVariation X M.ℱ M.μ N ω ≤ (N : ℝ) * b ^ 2 := by
    intro N
    have hstep : ∀ k : ℕ,
        M.μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | M.ℱ k] ≤ᵐ[M.μ] fun _ ↦ b ^ 2 := by
      intro k
      have hint_sq : Integrable (fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2) M.μ := by
        refine Integrable.of_bound
          ((((hX.stronglyAdapted (k + 1)).mono (M.ℱ.le (k + 1))).sub
            ((hX.stronglyAdapted k).mono (M.ℱ.le k))).norm.pow 2).aestronglyMeasurable
          (b ^ 2) ?_
        filter_upwards [hb k] with ω' hω'
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact sq_le_sq.mpr (by
          rw [abs_abs, abs_of_pos hb_pos]
          exact hω')
      have hmono := condExp_mono (m := M.ℱ k) hint_sq (integrable_const (b ^ 2))
        (by
          filter_upwards [hb k] with ω' hω'
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_pos hb_pos]
            exact hω'))
      filter_upwards [hmono] with ω' hω'
      rw [condExp_const (M.ℱ.le k) (b ^ 2)] at hω'
      exact hω'
    have hall : ∀ᵐ ω ∂M.μ, ∀ k : Fin N,
        M.μ[fun ω' ↦ ‖X (k.1 + 1) ω' - X k.1 ω'‖ ^ 2 | M.ℱ k.1] ω ≤ b ^ 2 :=
      ae_all_iff.mpr fun k ↦ hstep k.1
    filter_upwards [hall] with ω hω
    rw [predictableQuadVariation_def]
    calc ∑ k ∈ Finset.range N, M.μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | M.ℱ k] ω
        ≤ ∑ _ ∈ Finset.range N, b ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
      _ = (N : ℝ) * b ^ 2 := by simp [nsmul_eq_mul]
  let E : ℕ → Set Ω := fun N ↦
    {ω | 4 * b * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ |X N ω|}
  have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦
    measurableSet_le measurable_const
      ((hX.stronglyAdapted N).mono (M.ℱ.le N)).norm.measurable
  have hE_bound : ∀ N ≥ 2, M.μ (E N) ≤ ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) := by
    intro N hN
    let v : ℝ := (N : ℝ) * b ^ 2
    let ε : ℝ := 4 * b * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hv_pos : 0 < v := mul_pos hN_pos (sq_pos_of_pos hb_pos)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
    have hfreedman := hX.measureReal_exists_abs_ge_and_predictableQuadVariation_le
      hX0 hb_pos.le hb hε_nn hv_pos
    have hsub : E N ⊆
        {ω | ∃ n : ℕ, ε ≤ |X n ω| ∧ predictableQuadVariation X M.ℱ M.μ n ω ≤ v} ∪
          {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} := fun ω hω ↦ by
      by_cases hvN : predictableQuadVariation X M.ℱ M.μ N ω ≤ v
      · exact Or.inl ⟨N, hω, hvN⟩
      · exact Or.inr hvN
    have hnull_v : M.μ {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} = 0 :=
      ae_iff.mp (hpqv_le N)
    have hreal_le : M.μ.real (E N) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
      have h1 : M.μ.real (E N) ≤
          M.μ.real {ω | ∃ n : ℕ, ε ≤ |X n ω| ∧ predictableQuadVariation X M.ℱ M.μ n ω ≤ v} +
            M.μ.real {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have h2 : M.μ.real {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} = 0 := by
        rw [Measure.real, hnull_v, ENNReal.toReal_zero]
      rw [h2, add_zero] at h1
      have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) :=
        (Real.log_le_self hN_pos.le).trans (by linarith)
      have hsqrt_le_N : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) := by
        have h1' : (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
            ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt h1'
          _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
      have hD_le : v + b * ε / 3 ≤ 4 * (N : ℝ) * b ^ 2 := by
        dsimp only [v, ε]
        nlinarith [sq_pos_of_pos hb_pos]
      have hD_pos : 0 < v + b * ε / 3 := by positivity
      have hexp_arg : 2 * Real.log (N : ℝ) ≤ ε ^ 2 / (2 * (v + b * ε / 3)) := by
        rw [le_div_iff₀ (by positivity)]
        have hε_sq : ε ^ 2 = 16 * b ^ 2 * ((N : ℝ) * Real.log (N : ℝ)) := by
          dsimp only [ε]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hlog_pos.le)]
          ring
        rw [hε_sq]
        nlinarith [mul_nonneg hN_pos.le hlog_pos.le, sq_pos_of_pos hb_pos]
      have hexp_le :
          Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) ≤ ((N : ℝ) ^ 2)⁻¹ := by
        have hneg : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -Real.log ((N : ℝ) ^ 2) := by
          rw [Real.log_pow]
          push_cast
          linarith [show -ε ^ 2 / (2 * (v + b * ε / 3)) =
            -(ε ^ 2 / (2 * (v + b * ε / 3))) from by ring]
        calc Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3)))
            ≤ Real.exp (-Real.log ((N : ℝ) ^ 2)) := Real.exp_le_exp.mpr hneg
          _ = (Real.exp (Real.log ((N : ℝ) ^ 2)))⁻¹ := Real.exp_neg _
          _ = ((N : ℝ) ^ 2)⁻¹ := by rw [Real.exp_log (sq_pos_of_pos hN_pos)]
      exact h1.trans (hfreedman.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))
    rw [← ofReal_measureReal (measure_ne_top M.μ (E N))]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsum_top : (∑' N : ℕ, M.μ (E N)) ≠ ⊤ := by
    have hs2 : Summable (fun N : ℕ ↦ 2 * ((N : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      exact (h1.congr fun N ↦ one_div _).mul_left 2
    have htail_le : (∑' k : ℕ, M.μ (E (k + 2))) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      tsum_le_tsum fun k ↦ hE_bound (k + 2) (by omega)
    have htail_eq :
        (∑' k : ℕ, ENNReal.ofReal (2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹)) =
          ENNReal.ofReal (∑' k : ℕ, 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (inv_nonneg.mpr (sq_nonneg _)))
        (hs2.comp_injective (add_left_injective 2))).symm
    have htail_lt : (∑' k : ℕ, M.μ (E (k + 2))) < ⊤ :=
      htail_le.trans_lt (htail_eq ▸ ENNReal.ofReal_lt_top)
    exact ennreal_tsum_ne_top_of_tail_lt_top (fun N ↦ M.μ (E N))
      (measure_ne_top M.μ (E 0)) (measure_ne_top M.μ (E 1)) htail_lt
  have hbc := measure_limsup_atTop_eq_zero hsum_top
  rw [limsup_eq_iInf_iSup_of_nat] at hbc
  have hae_not : ∀ᵐ ω ∂M.μ, ω ∉ ⋂ n : ℕ, ⋃ i ≥ n, E i := by
    rw [ae_iff]
    simp only [not_not]
    exact hbc
  filter_upwards [hae_not] with ω hω
  simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
  obtain ⟨N₀, hN₀⟩ := hω
  refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hnot := hN₀ n hn
  dsimp only [E, Set.mem_ofPred_eq] at hnot
  exact le_of_not_ge hnot

theorem abs_matrix_apply_le_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  have hentry : A i j =
      ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply]
  have hcs : |A i j| ≤
      ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ := by
    rw [hentry]
    exact abs_real_inner_le_norm _ _
  have hop : ‖A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ≤
      ‖A‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ))‖ ≤ _
    exact ContinuousLinearMap.le_opNorm _ _
  have hni : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  calc |A i j| ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ * (‖A‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) :=
        hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
    _ = ‖A‖ := by rw [hni, hnj]; ring

private lemma martingale_of_condExp_increment_eq_zero {X : ℕ → Ω → ℝ}
    (hadp : StronglyAdapted M.ℱ X) (hint : ∀ n, Integrable (X n) M.μ)
    (hstep : ∀ k, M.μ[fun ω ↦ X (k + 1) ω - X k ω | M.ℱ k] =ᵐ[M.μ] 0) :
    Martingale X M.ℱ M.μ := by
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (M.ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    have hfn : X (k + 1) = X k + fun ω ↦ X (k + 1) ω - X k ω := by ext ω; simp
    have hinc_int : Integrable (fun ω ↦ X (k + 1) ω - X k ω) M.μ :=
      (hint (k + 1)).sub (hint k)
    have htower : M.μ[fun ω ↦ X (k + 1) ω - X k ω | M.ℱ s] =ᵐ[M.μ] 0 :=
      (M.ℱ.condExp_condExp _ hsk).symm.trans
        ((condExp_congr_ae (hstep k)).trans (by simp only [condExp_zero]; rfl))
    rw [hfn]
    filter_upwards [condExp_add (hint k) hinc_int (M.ℱ s), ih, htower] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢
    rw [ha, h1, h2, add_zero]

private lemma opNorm_le_sq_card_mul_of_entry_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    ‖A‖ ≤ (n : ℝ) ^ 2 * C := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ (n : ℝ) ^ 2 * C
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hcoord : ∀ i : Fin n, |(A.toEuclideanLin x).ofLp i| ≤ (n : ℝ) * C * ‖x‖ := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, A i j * x.ofLp j|
        ≤ ∑ j : Fin n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, C * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hxj := PiLp.norm_apply_le x j
          rw [Real.norm_eq_abs] at hxj
          exact mul_le_mul (hA i j) hxj (abs_nonneg _) hC
      _ = (n : ℝ) * C * ‖x‖ := by simp [nsmul_eq_mul, mul_assoc]
  have habs_rhs : |(n : ℝ) * C * ‖x‖| = (n : ℝ) * C * ‖x‖ := abs_of_nonneg (by positivity)
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ ((n : ℝ) ^ 2 * C * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i : Fin n, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2
        ≤ ∑ _ : Fin n, ((n : ℝ) * C * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, habs_rhs]
            exact hcoord i)
      _ = (n : ℝ) * ((n : ℝ) * C * ‖x‖) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * C * ‖x‖) ^ 2 := by
          have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith
          exact mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
      _ = ((n : ℝ) ^ 2 * C * ‖x‖) ^ 2 := by ring
  have habs := sq_le_sq.mp hsq
  have habs_tot : |(n : ℝ) ^ 2 * C * ‖x‖| = (n : ℝ) ^ 2 * C * ‖x‖ := abs_of_nonneg (by positivity)
  rwa [abs_of_nonneg (norm_nonneg _), habs_tot] at habs

end MartingaleFreedmanRate

/-! ### 3. Innovation Martingale $M_n$ and Hessian-Weight Martingale $T_n$ -/

section HSNAMartingales

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- Martingale innovation sequence $\varepsilon_{k+1} = Z_{k+1} - \nabla G(\widehat{\theta}_k)$
(`main.tex`, Appendix B, Equation (55), `\label{hsna_th_rates_eq3}`).
-/
def martingaleEps (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  stochGradZ M α β θ₀ k ω - M.gradG (thetaHat M α β θ₀ k ω)

theorem martingaleEps_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    martingaleEps M α β θ₀ k ω =
      stochGradZ M α β θ₀ k ω - M.gradG (thetaHat M α β θ₀ k ω) := by rfl

/-- Multi-dimensional martingale $M_n = \sum_{k=0}^{n-1} \overline{S}_k^{-1} \varepsilon_{k+1}$
(`main.tex`, Appendix B, Equation (61), `\label{hsna_th_rates_eq6}`).
-/
def martingaleM (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range n, (avgSInv M α β θ₀ k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)

theorem martingaleM_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    martingaleM M α β θ₀ n ω =
      ∑ k ∈ Finset.range n,
        (avgSInv M α β θ₀ k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω) := by rfl

/-- Matrix-valued martingale $T_n = \sum_{k=1}^n \big(c_k \Phi_k \Phi_k^T -
\mathbb{E}[c_k \Phi_k \Phi_k^T \mid \mathcal{F}_{k-1}]\big)$
(`main.tex`, Appendix B, Equation (88),
`\label{hsna_th_rates_eq18}`). -/
def martingaleT (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ Finset.range n,
    (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) -
      M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω)

theorem martingaleT_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    martingaleT M α β θ₀ n ω =
      ∑ k ∈ Finset.range n,
        (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω) -
          M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω) := by
  rfl

lemma norm_martingaleEps_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω)
    (hφ : ‖M.Φ (k + 1) ω‖ ≤ M.d_Φ) :
    ‖martingaleEps M α β θ₀ k ω‖ ≤ 4 * M.d_Φ := by
  dsimp only [martingaleEps]
  rw [stochGradZ_def]
  have hy := M.Y_mem_Icc k ω
  have h1 : |Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫,
      Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫, hy.1, hy.2]
  have hZ : ‖(Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) •
      M.Φ (k + 1) ω‖ ≤ 2 * M.d_Φ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h1 hφ (norm_nonneg _) zero_le_two
  calc ‖(Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) •
          M.Φ (k + 1) ω - M.gradG (thetaHat M α β θ₀ k ω)‖
      ≤ ‖(Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) •
          M.Φ (k + 1) ω‖ + ‖M.gradG (thetaHat M α β θ₀ k ω)‖ := norm_sub_le _ _
    _ ≤ 2 * M.d_Φ + 2 * M.d_Φ := add_le_add hZ (M.norm_gradG_le _)
    _ = 4 * M.d_Φ := by ring

lemma ae_norm_martingaleEps_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∀ᵐ ω ∂M.μ, ‖martingaleEps M α β θ₀ k ω‖ ≤ 4 * M.d_Φ := by
  filter_upwards [M.norm_Φ_le_at k] with ω hφ
  exact norm_martingaleEps_le M α β θ₀ k ω hφ

lemma condExp_martingaleEps_coord_ae_eq (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    M.μ[fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp i | M.ℱ k] =ᵐ[M.μ] 0 := by
  have hZ_int : Integrable (stochGradZ M α β θ₀ k) M.μ := by
    refine Integrable.of_bound
      ((((by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
        (((stronglyAdapted_iterates M θ₀ α β).1 k |>.mono (M.ℱ.le k)).inner
          (M.stronglyMeasurable_Φ_ambient k))).sub
        (M.stronglyMeasurable_Y_ambient k)).smul
        (M.stronglyMeasurable_Φ_ambient k)).aestronglyMeasurable
      (2 * M.d_Φ) ?_
    filter_upwards [M.norm_Φ_le_at k] with ω hφ
    rw [stochGradZ_def, norm_smul, Real.norm_eq_abs]
    have hy := M.Y_mem_Icc k ω
    have h1 : |Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_pos ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫,
        Real.sigmoid_lt_one ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫, hy.1, hy.2]
    exact mul_le_mul h1 hφ (norm_nonneg _) zero_le_two
  have hG_sm : StronglyMeasurable[M.ℱ k] (fun ω ↦ (M.gradG (thetaHat M α β θ₀ k ω)).ofLp i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
      (M.continuous_gradG.comp_stronglyMeasurable ((stronglyAdapted_iterates M θ₀ α β).1 k))
  have hG_int : Integrable (fun ω ↦ (M.gradG (thetaHat M α β θ₀ k ω)).ofLp i) M.μ := by
    refine Integrable.of_bound (hG_sm.mono (M.ℱ.le k)).aestronglyMeasurable (2 * M.d_Φ)
      (.of_forall fun ω ↦ ?_)
    have hc := PiLp.norm_apply_le (M.gradG (thetaHat M α β θ₀ k ω)) i
    exact hc.trans (M.norm_gradG_le _)
  have hZ_i_int : Integrable (fun ω ↦ (stochGradZ M α β θ₀ k ω).ofLp i) M.μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hZ_int
  have hZ_i_ce : M.μ[fun ω ↦ (stochGradZ M α β θ₀ k ω).ofLp i | M.ℱ k] =ᵐ[M.μ]
      fun ω ↦ (M.gradG (thetaHat M α β θ₀ k ω)).ofLp i := by
    let Fi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun a φ y ↦ (Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)) *
        if ‖φ‖ ≤ M.d_Φ then φ.ofLp i else 0
    have hFi_meas : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          Fi p.1 p.2.1 p.2.2) := by
      have h1 : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            Real.sigmoid ⟪p.1, p.2.1⟫ - max (-1) (min 1 p.2.2)) :=
        ((by fun_prop : Continuous Real.sigmoid).measurable.comp
          (continuous_fst.inner (continuous_fst.comp continuous_snd)).measurable).sub
          ((measurable_const :
              Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                (-1 : ℝ)).max
            ((measurable_const :
                Measurable fun _ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
                  (1 : ℝ)).min (measurable_snd.comp measurable_snd)))
      have h2 : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            if ‖p.2.1‖ ≤ M.d_Φ then p.2.1.ofLp i else 0) :=
        Measurable.ite (measurableSet_le
          (continuous_norm.comp (continuous_fst.comp continuous_snd)).measurable
          measurable_const)
          ((measurable_pi_apply i).comp
            (((PiLp.continuous_ofLp 2 _).measurable).comp
              (measurable_fst.comp measurable_snd)))
          measurable_const
      exact h1.smul h2
    have hFi_bdd : ∀ a φ y, ‖Fi a φ y‖ ≤ 2 * M.d_Φ := fun a φ y ↦ by
      dsimp only [Fi]
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Real.sigmoid ⟪a, φ⟫ - max (-1) (min 1 y)| ≤ 2 := by
        rw [abs_le]
        constructor
        · linarith [Real.sigmoid_pos ⟪a, φ⟫,
            max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left (1 : ℝ) y)]
        · linarith [Real.sigmoid_lt_one ⟪a, φ⟫, le_max_left (-1 : ℝ) (min 1 y)]
      have h2 : |if ‖φ‖ ≤ M.d_Φ then φ.ofLp i else 0| ≤ M.d_Φ := by
        split_ifs with hφ
        · have hc := PiLp.norm_apply_le φ i
          rw [Real.norm_eq_abs] at hc
          exact hc.trans hφ
        · simp [M.d_Φ_pos.le]
      exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_two
    have hclip : ∀ (m : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂M.μ,
        Fi a (M.Φ (m + 1) ω) (M.Y (m + 1) ω) =
          (Real.sigmoid ⟪a, M.Φ (m + 1) ω⟫ - M.Y (m + 1) ω) * (M.Φ (m + 1) ω).ofLp i := by
      intro m a
      filter_upwards [M.norm_Φ_le_at m] with ω hφ
      have hy := M.Y_mem_Icc m ω
      have hmy : max (-1 : ℝ) (min 1 (M.Y (m + 1) ω)) = M.Y (m + 1) ω := by
        rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
      simp [Fi, hmy, hφ]
    have hce := M.condExp_comp_indep_ae_eq k
      ((stronglyAdapted_iterates M θ₀ α β).1 k).measurable hFi_meas hFi_bdd
    have hlhs : (fun ω ↦ (stochGradZ M α β θ₀ k ω).ofLp i) =ᵐ[M.μ]
        fun ω ↦ Fi (thetaHat M α β θ₀ k ω) (M.Φ (k + 1) ω) (M.Y (k + 1) ω) := by
      filter_upwards [M.norm_Φ_le_at k] with ω hφ
      have hy := M.Y_mem_Icc k ω
      have hmy : max (-1 : ℝ) (min 1 (M.Y (k + 1) ω)) = M.Y (k + 1) ω := by
        rw [min_eq_right hy.2, max_eq_right (by linarith [hy.1])]
      simp [Fi, hmy, hφ, stochGradZ_def]
    refine (condExp_congr_ae hlhs).trans ?_
    filter_upwards [hce] with ω hω
    rw [hω]
    have hint_proj :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (M.integrable_gradG_integrand (thetaHat M α β θ₀ k ω))
    change _ = (M.gradG (thetaHat M α β θ₀ k ω)).ofLp i at hint_proj
    rw [← hint_proj]
    refine integral_congr_ae ?_
    filter_upwards [hclip 0 (thetaHat M α β θ₀ k ω)] with ω' hω'
    simpa [WithLp.ofLp_smul] using hω'
  have hsub := condExp_sub hZ_i_int hG_int (M.ℱ k)
  have hG_ce : M.μ[fun ω ↦ (M.gradG (thetaHat M α β θ₀ k ω)).ofLp i | M.ℱ k] =
      fun ω ↦ (M.gradG (thetaHat M α β θ₀ k ω)).ofLp i :=
    condExp_of_stronglyMeasurable (M.ℱ.le k) hG_sm hG_int
  filter_upwards [hsub, hZ_i_ce] with ω hs hz
  simp only [martingaleEps, WithLp.ofLp_sub, Pi.sub_apply]
  change M.μ[fun ω' ↦ (stochGradZ M α β θ₀ k ω').ofLp i -
    (M.gradG (thetaHat M α β θ₀ k ω')).ofLp i | M.ℱ k] ω = _ at hs
  rw [hs, hG_ce]
  simp only [Pi.sub_apply]
  rw [hz, sub_self]
  rfl

private lemma condExp_matrix_apply_ae_eq
    (k : ℕ) {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hF : Integrable F M.μ) (i j : Fin d) :
    (fun ω ↦ M.μ[F | M.ℱ k] ω i j) =ᵐ[M.μ] M.μ[fun ω ↦ F ω i j | M.ℱ k] := by
  let matEv : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A ↦ A i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp
        (continuous_apply i : Continuous fun A : Fin d → Fin d → ℝ ↦ A i) }
  have hF_ij : Integrable (fun ω ↦ F ω i j) M.μ := matEv.integrable_comp hF
  have hsm : StronglyMeasurable[M.ℱ k] (fun ω ↦ M.μ[F | M.ℱ k] ω i j) :=
    matEv.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp
  have hint_ce : Integrable (M.μ[F | M.ℱ k]) M.μ := integrable_condExp
  have hce := ae_eq_condExp_of_forall_setIntegral_eq (M.ℱ.le k) hF_ij
    (fun s _ _ ↦ (matEv.integrable_comp hint_ce).integrableOn)
    (fun s hs _ ↦ by
      have h1 := matEv.integral_comp_comm (hint_ce.integrableOn (s := s))
      have h2 := matEv.integral_comp_comm (hF.integrableOn (s := s))
      exact h1.trans ((congrArg matEv
        (setIntegral_condExp (m := M.ℱ k) (m₀ := ‹MeasurableSpace Ω›) (M.ℱ.le k) hF hs)).trans
        h2.symm))
    hsm.aestronglyMeasurable
  exact hce

/-- **Logarithmic growth of the innovation martingale $M_n$**
(`main.tex`, Appendix B, Equations (71)–(72),
`\label{hsna_th_rates_eq8b8}`): almost surely there exists $E(\omega) > 0$ such that
$\|M_n(\omega)\| \le E(\omega) \sqrt{n \log n}$ for all $n \ge 2$. -/
theorem ae_exists_norm_martingaleM_le_sqrt_mul_log {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ E : ℝ, 0 < E ∧ ∀ n ≥ 2,
      ‖martingaleM M α β θ₀ n ω‖ ≤ E * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  let W : ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun L k ω ↦
    if ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ) then avgSInv M α β θ₀ k ω else 0
  let ML : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun L n ω ↦
    ∑ k ∈ Finset.range n, (W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)
  have hML_coord : ∀ (L : ℕ) (i : Fin d),
      ∀ᵐ ω ∂M.μ, ∀ᶠ n : ℕ in atTop,
        |(ML L n ω).ofLp i| ≤
          4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    intro L i
    let X : ℕ → Ω → ℝ := fun n ω ↦ (ML L n ω).ofLp i
    have hW_sm : ∀ k : ℕ, StronglyMeasurable[M.ℱ k] (W L k) := fun k ↦ by
      have hS_sm : StronglyMeasurable[M.ℱ k] (avgSInv M α β θ₀ k) := by
        rw [funext (avgSInv_def M θ₀ k)]
        exact ((stronglyAdapted_iterates M θ₀ α β).2.2.1 k).const_smul (k : ℝ)
      have hset : MeasurableSet[M.ℱ k] {ω | ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ)} :=
        measurableSet_le hS_sm.norm.measurable measurable_const
      exact hS_sm.ite hset stronglyMeasurable_const
    have hstep_sm : ∀ k : ℕ, StronglyMeasurable[M.ℱ (k + 1)]
        (fun ω ↦ ((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i) := fun k ↦ by
      have hW_fin : StronglyMeasurable[M.ℱ (k + 1)]
          (fun ω ↦ (W L k ω : Fin d → Fin d → ℝ)) := (hW_sm k).mono (M.ℱ.mono (Nat.le_succ k))
      have heps_sm : StronglyMeasurable[M.ℱ (k + 1)] (martingaleEps M α β θ₀ k) := by
        have heps_eq : martingaleEps M α β θ₀ k = fun ω ↦
            stochGradZ M α β θ₀ k ω - M.gradG (thetaHat M α β θ₀ k ω) := by
          funext ω; exact martingaleEps_def M α β θ₀ k ω
        rw [heps_eq]
        have h1 : StronglyMeasurable[M.ℱ (k + 1)]
            (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
          (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
            ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.mono (Nat.le_succ k))).inner
              (M.stronglyMeasurable_Φ k))
        exact ((h1.sub (M.stronglyMeasurable_Y k)).smul (M.stronglyMeasurable_Φ k)).sub
          ((M.continuous_gradG.comp_stronglyMeasurable
            ((stronglyAdapted_iterates M θ₀ α β).1 k)).mono (M.ℱ.mono (Nat.le_succ k)))
      have heq : (fun ω ↦ ((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i) =
          fun ω ↦ ∑ j : Fin d, W L k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j := by
        ext ω
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
      have hW_i : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ W L k ω i) :=
        (continuous_apply i : Continuous fun A : Fin d → Fin d → ℝ ↦ A i).comp_stronglyMeasurable
          hW_fin
      have hW_ij : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ W L k ω i j) :=
        (continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp_stronglyMeasurable hW_i
      have he_j : StronglyMeasurable[M.ℱ (k + 1)]
          (fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp j) :=
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable heps_sm
      exact hW_ij.mul he_j
    have hstep_bdd : ∀ k, ∀ᵐ ω ∂M.μ,
        |((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i| ≤
          4 * ((L + 1 : ℝ)) * M.d_Φ := fun k ↦ by
      filter_upwards [M.norm_Φ_le_at k] with ω hφ
      have hop : ‖(W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)‖ ≤
          ‖W L k ω‖ * ‖martingaleEps M α β θ₀ k ω‖ := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (W L k ω) (martingaleEps M α β θ₀ k ω)‖ ≤ _
        exact ContinuousLinearMap.le_opNorm _ _
      have hW_norm : ‖W L k ω‖ ≤ (L + 1 : ℝ) := by
        dsimp only [W]
        split_ifs with hle
        · exact hle
        · simp only [norm_zero]; positivity
      have hc := PiLp.norm_apply_le ((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)) i
      rw [Real.norm_eq_abs] at hc
      calc |((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i|
          ≤ ‖(W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)‖ := hc
        _ ≤ ((L + 1 : ℝ)) * (4 * M.d_Φ) :=
            hop.trans (mul_le_mul hW_norm (norm_martingaleEps_le M α β θ₀ k ω hφ)
              (norm_nonneg _) (by positivity))
        _ = 4 * ((L + 1 : ℝ)) * M.d_Φ := by ring
    have hX_adapt : StronglyAdapted M.ℱ X := fun n ↦ by
      induction n with
      | zero =>
        have h0 : X 0 = fun _ ↦ 0 := by ext ω; simp [X, ML]
        rw [h0]; exact stronglyMeasurable_const
      | succ k ih =>
        have hrec : X (k + 1) = fun ω ↦
            X k ω + ((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i := by
          ext ω; simp [X, ML, Finset.sum_range_succ]
        rw [hrec]
        exact (ih.mono (M.ℱ.mono (Nat.le_succ k))).add (hstep_sm k)
    have hX_int : ∀ n, Integrable (X n) M.μ := fun n ↦ by
      induction n with
      | zero =>
        have h0 : X 0 = fun _ ↦ 0 := by ext ω; simp [X, ML]
        rw [h0]; exact integrable_zero _ _ _
      | succ k ih =>
        have hrec : X (k + 1) = fun ω ↦
            X k ω + ((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i := by
          ext ω; simp [X, ML, Finset.sum_range_succ]
        rw [hrec]
        refine ih.add (Integrable.of_bound
          ((hstep_sm k).mono (M.ℱ.le (k + 1))).aestronglyMeasurable
          (4 * ((L + 1 : ℝ)) * M.d_Φ) ?_)
        filter_upwards [hstep_bdd k] with ω hω
        rw [Real.norm_eq_abs]; exact hω
    have hX_mart : Martingale X M.ℱ M.μ := by
      refine martingale_of_condExp_increment_eq_zero M hX_adapt hX_int fun k ↦ ?_
      have hdiff : (fun ω ↦ X (k + 1) ω - X k ω) =
          ∑ j : Fin d, fun ω ↦ W L k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j := by
        ext ω
        simp [X, ML, Finset.sum_range_succ, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hdiff]
      have hWj_sm : ∀ j : Fin d, StronglyMeasurable[M.ℱ k] (fun ω ↦ W L k ω i j) := fun j ↦ by
        have hW_i : StronglyMeasurable[M.ℱ k] (fun ω ↦ W L k ω i) :=
          (continuous_apply i : Continuous fun A : Fin d → Fin d → ℝ ↦ A i).comp_stronglyMeasurable
            (hW_sm k : StronglyMeasurable[M.ℱ k] (fun ω ↦ (W L k ω : Fin d → Fin d → ℝ)))
        exact (continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp_stronglyMeasurable hW_i
      have hej_int : ∀ j : Fin d, Integrable (fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp j) M.μ :=
        fun j ↦ by
          refine Integrable.of_bound
            (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
              (by
                have heps_eq : martingaleEps M α β θ₀ k = fun ω ↦
                    stochGradZ M α β θ₀ k ω - M.gradG (thetaHat M α β θ₀ k ω) := by
                  funext ω; exact martingaleEps_def M α β θ₀ k ω
                rw [heps_eq]
                have h1 : StronglyMeasurable
                    (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
                  (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
                    ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.le k)).inner
                      (M.stronglyMeasurable_Φ_ambient k))
                exact ((h1.sub (M.stronglyMeasurable_Y_ambient k)).smul
                  (M.stronglyMeasurable_Φ_ambient k)).sub
                  (M.continuous_gradG.comp_stronglyMeasurable
                    (((stronglyAdapted_iterates M θ₀ α β).1 k).mono
                      (M.ℱ.le k))))).aestronglyMeasurable
            (4 * M.d_Φ) ?_
          filter_upwards [M.norm_Φ_le_at k] with ω hφ
          exact (PiLp.norm_apply_le (martingaleEps M α β θ₀ k ω) j).trans
            (norm_martingaleEps_le M α β θ₀ k ω hφ)
      have hprod_int : ∀ j : Fin d,
          Integrable (fun ω ↦ W L k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j) M.μ :=
        fun j ↦ (hej_int j).bdd_mul ((hWj_sm j).mono (M.ℱ.le k)).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            have hW_norm : ‖W L k ω‖ ≤ (L + 1 : ℝ) := by
              dsimp only [W]
              split_ifs with hle
              · exact hle
              · simp only [norm_zero]; positivity
            rw [Real.norm_eq_abs]
            exact (abs_matrix_apply_le_opNorm (W L k ω) i j).trans hW_norm)
      suffices hsum : ∀ s : Finset (Fin d),
          Integrable (∑ j ∈ s, fun ω ↦ W L k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j) M.μ ∧
          M.μ[∑ j ∈ s, fun ω ↦ W L k ω i j * (martingaleEps M α β θ₀ k ω).ofLp j | M.ℱ k] =ᵐ[M.μ] 0
        from (hsum Finset.univ).2
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨integrable_zero _ _ _, ?_⟩
        simp only [Finset.sum_empty, condExp_zero, EventuallyEq.rfl]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine ⟨(hprod_int a).add ih.1, ?_⟩
        have hpull := condExp_mul_of_stronglyMeasurable_left (hWj_sm a) (hprod_int a) (hej_int a)
        filter_upwards [condExp_add (hprod_int a) ih.1 (M.ℱ k), ih.2, hpull,
          condExp_martingaleEps_coord_ae_eq M α β θ₀ k a] with ω hadd hs hp he
        simp only [Pi.add_apply, Pi.zero_apply] at hadd hs he ⊢
        rw [hadd, hs, add_zero]
        exact hp.trans (by simp [he])
    have hX0 : X 0 =ᵐ[M.μ] 0 := .of_forall fun ω ↦ by simp [X, ML]
    have hinc : ∀ k, ∀ᵐ ω ∂M.μ, |X (k + 1) ω - X k ω| ≤ 4 * ((L + 1 : ℝ)) * M.d_Φ := fun k ↦ by
      filter_upwards [hstep_bdd k] with ω hω
      have hdiff : X (k + 1) ω - X k ω =
          ((W L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp i := by
        simp [X, ML, Finset.sum_range_succ]
      rw [hdiff]
      exact hω
    exact martingale_eventually_abs_le_const_mul_sqrt_log M hX_mart hX0
      (by have hd := M.d_Φ_pos; positivity) hinc
  have hall_ML : ∀ᵐ ω ∂M.μ, ∀ (L : ℕ) (i : Fin d), ∀ᶠ n : ℕ in atTop,
      |(ML L n ω).ofLp i| ≤
        4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [ae_all_iff]
    intro L
    exact ae_all_iff.mpr fun i ↦ hML_coord L i
  filter_upwards [hall_ML, M.ae_tendsto_avgSInv hα hβ θ₀] with ω hML hSInv
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hSInv 1 zero_lt_one)
  let B₀ : ℝ := max (Finset.sup' (Finset.range (N₁ + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ ‖avgSInv M α β θ₀ k ω‖)) (‖(α + β)⁻¹ • (M.hessianG M.θ)⁻¹‖ + 1)
  have hSInv_bdd : ∀ k : ℕ, ‖avgSInv M α β θ₀ k ω‖ ≤ B₀ := fun k ↦ by
    by_cases hk : k ≤ N₁
    · exact (Finset.le_sup' (fun m ↦ ‖avgSInv M α β θ₀ m ω‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
    · push Not at hk
      have hd := hN₁ k hk.le
      rw [dist_eq_norm] at hd
      have htri : ‖avgSInv M α β θ₀ k ω‖ ≤
          ‖(α + β)⁻¹ • (M.hessianG M.θ)⁻¹‖ +
            ‖avgSInv M α β θ₀ k ω - (α + β)⁻¹ • (M.hessianG M.θ)⁻¹‖ := norm_le_insert' _ _
      linarith [le_max_right
        (Finset.sup' (Finset.range (N₁ + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
          (fun m ↦ ‖avgSInv M α β θ₀ m ω‖))
        (‖(α + β)⁻¹ • (M.hessianG M.θ)⁻¹‖ + 1)]
  obtain ⟨L, hL⟩ := exists_nat_ge B₀
  have hML_eq_M : ∀ n : ℕ, ML L n ω = martingaleM M α β θ₀ n ω := fun n ↦ by
    dsimp only [ML, martingaleM]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ) :=
      (hSInv_bdd k).trans (hL.trans (by linarith))
    simp [W, hle]
  have hfin_ev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d,
      |(ML L n ω).ofLp i| ≤
        4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    eventually_all.mpr fun i ↦ hML L i
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hfin_ev
  let N_tot : ℕ := max N₂ 2
  let C_tail : ℝ := (d : ℝ) * (4 * (4 * ((L + 1 : ℝ)) * M.d_Φ)) + 1
  let initSet : Finset ℕ := Finset.Icc 2 N_tot
  have hinit_ne : initSet.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let C_init : ℝ := initSet.sup' hinit_ne
    (fun n ↦ ‖martingaleM M α β θ₀ n ω‖ / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
  let E : ℝ := max (max C_init C_tail) 1
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨E, hE_pos, fun n hn ↦ ?_⟩
  by_cases hn_tot : n ≤ N_tot
  · have hmem : n ∈ initSet := Finset.mem_Icc.mpr ⟨hn, hn_tot⟩
    have hsup : ‖martingaleM M α β θ₀ n ω‖ / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ C_init :=
      Finset.le_sup'
        (fun m ↦ ‖martingaleM M α β θ₀ m ω‖ / Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) hmem
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos hn_gt1))
    exact (div_le_iff₀ hsqrt_pos).mp (hsup.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · push Not at hn_tot
    have hn_N₂ : N₂ ≤ n := (le_max_left N₂ 2).trans hn_tot.le
    rw [← hML_eq_M n]
    have hnorm_l1 : ‖ML L n ω‖ ≤ ∑ i : Fin d, |(ML L n ω).ofLp i| := by
      have h1 : ML L n ω =
          ∑ i : Fin d, (ML L n ω).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      calc ‖ML L n ω‖
          = ‖∑ i : Fin d, (ML L n ω).ofLp i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← h1]
        _ ≤ ∑ i : Fin d, ‖(ML L n ω).ofLp i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, |(ML L n ω).ofLp i| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    have hsum_le : ∑ i : Fin d, |(ML L n ω).ofLp i| ≤
        (d : ℝ) * (4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
      calc ∑ i : Fin d, |(ML L n ω).ofLp i|
          ≤ ∑ _ : Fin d, 4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
              Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hN₂ n hn_N₂ i
        _ = (d : ℝ) * (4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
              Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by simp [nsmul_eq_mul]
    have hC_le : C_tail ≤ E := (le_max_right _ _).trans (le_max_left _ _)
    calc ‖ML L n ω‖
        ≤ (d : ℝ) * (4 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := hnorm_l1.trans hsum_le
      _ ≤ C_tail * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          dsimp only [C_tail]
          nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
      _ ≤ E * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)

/-- **Logarithmic growth of the Hessian-weight martingale $T_n$**
(`main.tex`, Appendix B, unnumbered equation after
Equation (94), `\label{hsna_th_rates_eq23}`): almost surely there exists $E_T(\omega) > 0$ such
that $\|T_n(\omega)\| \le E_T(\omega) \sqrt{n \log n}$ for all $n \ge 2$. -/
theorem ae_exists_norm_martingaleT_le_sqrt_mul_log {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂M.μ, ∃ E_T : ℝ, 0 < E_T ∧ ∀ n ≥ 2,
      ‖martingaleT M α β θ₀ n ω‖ ≤ E_T * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  let bT : ℝ := 2 * (α + β) * M.d_Φ ^ 2 + 1
  have hbT_pos : 0 < bT := by have hd := M.d_Φ_pos; dsimp only [bT]; positivity
  have hT_entry : ∀ (i j : Fin d), ∀ᵐ ω ∂M.μ, ∀ᶠ n : ℕ in atTop,
      |martingaleT M α β θ₀ n ω i j| ≤ 4 * bT * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    intro i j
    let X : ℕ → Ω → ℝ := fun n ω ↦ martingaleT M α β θ₀ n ω i j
    have hD_sm : ∀ k : ℕ, StronglyMeasurable[M.ℱ (k + 1)]
        (fun ω ↦ (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j) := fun k ↦ by
      have h1 : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ stepWeightC M α β θ₀ k ω) := by
        simp only [stepWeightC_def, stepWeightA_def, stepWeightB_def, logisticVar_def]
        have hs1 : StronglyMeasurable[M.ℱ (k + 1)]
            (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
          (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
            ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.mono (Nat.le_succ k))).inner
              (M.stronglyMeasurable_Φ k))
        exact ((stronglyMeasurable_const.mul
          (hs1.mul (stronglyMeasurable_const.sub hs1)))).add
          (stronglyMeasurable_const.mul ((hs1.sub (M.stronglyMeasurable_Y k)).pow 2))
      have h2 : StronglyMeasurable[M.ℱ (k + 1)]
          (fun ω ↦ (M.Φ (k + 1) ω).ofLp i * (M.Φ (k + 1) ω).ofLp j) :=
        (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
          (M.stronglyMeasurable_Φ k)).mul
          (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
            (M.stronglyMeasurable_Φ k))
      exact h1.mul h2
    have hD_bdd : ∀ k, ∀ᵐ ω ∂M.μ,
        ‖stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)‖ ≤ (α + β) * M.d_Φ ^ 2 :=
      fun k ↦ by
        filter_upwards [M.norm_Φ_le_at k] with ω hφ
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stepWeightC_nonneg M θ₀ hα hβ.le k ω)]
        exact mul_le_mul (stepWeightC_le_add M θ₀ hα hβ.le k ω)
          ((norm_outerSelf_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2))
          (norm_nonneg _) (by linarith)
    have hint_mat : ∀ k, Integrable
        (fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) M.μ := fun k ↦ by
      refine Integrable.of_bound ?_ ((α + β) * M.d_Φ ^ 2) (hD_bdd k)
      have h1 : StronglyMeasurable (fun ω' ↦ stepWeightC M α β θ₀ k ω') := by
        simp only [stepWeightC_def, stepWeightA_def, stepWeightB_def, logisticVar_def]
        have hs1 : StronglyMeasurable
            (fun ω' ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω', M.Φ (k + 1) ω'⟫) :=
          (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
            ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.le k)).inner
              (M.stronglyMeasurable_Φ_ambient k))
        exact ((stronglyMeasurable_const.mul
          (hs1.mul (stronglyMeasurable_const.sub hs1)))).add
          (stronglyMeasurable_const.mul ((hs1.sub (M.stronglyMeasurable_Y_ambient k)).pow 2))
      have hcont_o : Continuous
          (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
        continuous_matrix fun r c ↦
          ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).mul
            ((continuous_apply c).comp (PiLp.continuous_ofLp 2 _))
      exact (h1.smul (hcont_o.comp_stronglyMeasurable
        (M.stronglyMeasurable_Φ_ambient k))).aestronglyMeasurable
    have hint_ij : ∀ k, Integrable
        (fun ω' ↦ (stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) i j) M.μ :=
      fun k ↦ by
        refine Integrable.of_bound ((hD_sm k).mono (M.ℱ.le (k + 1))).aestronglyMeasurable
          ((α + β) * M.d_Φ ^ 2) ?_
        filter_upwards [hD_bdd k] with ω' hD
        rw [Real.norm_eq_abs]
        exact (abs_matrix_apply_le_opNorm
          (stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) i j).trans hD
    have hce_entry_bdd : ∀ k, ∀ᵐ ω ∂M.μ,
        |M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω i j| ≤
          (α + β) * M.d_Φ ^ 2 := fun k ↦ by
      have hcomm := condExp_matrix_apply_ae_eq M k (hint_mat k) i j
      have hle_top := condExp_mono (m := M.ℱ k) (hint_ij k)
        (integrable_const ((α + β) * M.d_Φ ^ 2))
        (by
          filter_upwards [hD_bdd k] with ω' hD
          exact (le_abs_self _).trans
            ((abs_matrix_apply_le_opNorm
              (stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) i j).trans hD))
      have hge_bot := condExp_mono (m := M.ℱ k)
        (integrable_const (-((α + β) * M.d_Φ ^ 2))) (hint_ij k)
        (by
          filter_upwards [hD_bdd k] with ω' hD
          have he := (abs_matrix_apply_le_opNorm
            (stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) i j).trans hD
          linarith [neg_le_abs ((stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) i j)])
      filter_upwards [hcomm, hle_top, hge_bot] with ω' hc htop hbot
      rw [condExp_const (M.ℱ.le k) ((α + β) * M.d_Φ ^ 2)] at htop
      rw [condExp_const (M.ℱ.le k) (-((α + β) * M.d_Φ ^ 2))] at hbot
      rw [hc]
      exact abs_le.mpr ⟨hbot, htop⟩
    have hX_adapt : StronglyAdapted M.ℱ X := fun n ↦ by
      induction n with
      | zero =>
        have h0 : X 0 = fun _ ↦ 0 := by ext ω; simp [X, martingaleT]
        rw [h0]; exact stronglyMeasurable_const
      | succ k ih =>
        have hrec : X (k + 1) = fun ω ↦ X k ω +
            ((stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j -
              M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
                M.ℱ k] ω i j) := by
          ext ω; simp [X, martingaleT, Finset.sum_range_succ]; ring
        rw [hrec]
        have hce_sm : StronglyMeasurable[M.ℱ k]
            (fun ω ↦ M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
              M.ℱ k] ω i j) := by
          have hce_mat : StronglyMeasurable[M.ℱ k]
              (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k]) :=
            stronglyMeasurable_condExp
          have hce_i : StronglyMeasurable[M.ℱ k]
              (fun ω ↦ M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
                M.ℱ k] ω i) :=
            (continuous_apply i :
                Continuous fun A : Fin d → Fin d → ℝ ↦ A i).comp_stronglyMeasurable
              (hce_mat : StronglyMeasurable[M.ℱ k]
                (fun ω ↦ (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
                  M.ℱ k] ω : Fin d → Fin d → ℝ)))
          exact (continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp_stronglyMeasurable
            hce_i
        exact (ih.mono (M.ℱ.mono (Nat.le_succ k))).add
          ((hD_sm k).sub (hce_sm.mono (M.ℱ.mono (Nat.le_succ k))))
    have hinc : ∀ k, ∀ᵐ ω ∂M.μ, |X (k + 1) ω - X k ω| ≤ bT := fun k ↦ by
      filter_upwards [hce_entry_bdd k, hD_bdd k] with ω hce hD
      have hdiff : X (k + 1) ω - X k ω =
          (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j -
            M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
              M.ℱ k] ω i j := by
        simp [X, martingaleT, Finset.sum_range_succ]; ring
      have hD_e : |(stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j| ≤
          (α + β) * M.d_Φ ^ 2 :=
        (abs_matrix_apply_le_opNorm
          (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j).trans hD
      rw [hdiff]
      have habs := abs_sub
        ((stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j)
        (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k] ω i j)
      dsimp only [bT]
      linarith
    have hX_int : ∀ n, Integrable (X n) M.μ := fun n ↦ by
      induction n with
      | zero =>
        have h0 : X 0 = fun _ ↦ 0 := by ext ω; simp [X, martingaleT]
        rw [h0]; exact integrable_zero _ _ _
      | succ k ih =>
        have hrec : X (k + 1) = fun ω ↦ X k ω + (X (k + 1) ω - X k ω) := by ext ω; ring
        rw [hrec]
        refine ih.add (Integrable.of_bound
          ((((hX_adapt (k + 1)).mono (M.ℱ.le (k + 1))).sub
            ((hX_adapt k).mono (M.ℱ.le k)))).aestronglyMeasurable bT ?_)
        filter_upwards [hinc k] with ω hω
        rw [Real.norm_eq_abs]; exact hω
    have hX_mart : Martingale X M.ℱ M.μ := by
      refine martingale_of_condExp_increment_eq_zero M hX_adapt hX_int fun k ↦ ?_
      have hdiff : (fun ω ↦ X (k + 1) ω - X k ω) =
          (fun ω ↦ (stepWeightC M α β θ₀ k ω • outerSelf (M.Φ (k + 1) ω)) i j) -
            (fun ω ↦ M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
              M.ℱ k] ω i j) := by
        ext ω; simp [X, martingaleT, Finset.sum_range_succ]; ring
      rw [hdiff]
      have h2_sm : StronglyMeasurable[M.ℱ k]
          (fun ω ↦ M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
            M.ℱ k] ω i j) := by
        have hce_mat : StronglyMeasurable[M.ℱ k]
            (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') | M.ℱ k]) :=
          stronglyMeasurable_condExp
        have hce_i : StronglyMeasurable[M.ℱ k]
            (fun ω ↦ M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
              M.ℱ k] ω i) :=
          (continuous_apply i :
              Continuous fun A : Fin d → Fin d → ℝ ↦ A i).comp_stronglyMeasurable
            (hce_mat : StronglyMeasurable[M.ℱ k]
              (fun ω ↦ (M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
                M.ℱ k] ω : Fin d → Fin d → ℝ)))
        exact (continuous_apply j : Continuous fun r : Fin d → ℝ ↦ r j).comp_stronglyMeasurable
          hce_i
      have h2_int : Integrable
          (fun ω ↦ M.μ[fun ω' ↦ stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω') |
            M.ℱ k] ω i j) M.μ := by
        refine Integrable.of_bound (h2_sm.mono (M.ℱ.le k)).aestronglyMeasurable
          ((α + β) * M.d_Φ ^ 2) ?_
        filter_upwards [hce_entry_bdd k] with ω hω
        rw [Real.norm_eq_abs]; exact hω
      have hcomm := condExp_matrix_apply_ae_eq M k (hint_mat k) i j
      have hself := condExp_of_stronglyMeasurable (M.ℱ.le k) h2_sm h2_int
      filter_upwards [condExp_sub (hint_ij k) h2_int (M.ℱ k), hcomm] with ω hsub hc
      change M.μ[(fun ω' ↦ (stepWeightC M α β θ₀ k ω' • outerSelf (M.Φ (k + 1) ω')) i j) -
        (fun ω' ↦ M.μ[fun ω'' ↦ stepWeightC M α β θ₀ k ω'' • outerSelf (M.Φ (k + 1) ω'') |
          M.ℱ k] ω' i j) | M.ℱ k] ω = _ at hsub
      rw [hsub, hself]
      exact sub_eq_zero.mpr (hc.symm)
    have hX0 : X 0 =ᵐ[M.μ] 0 := .of_forall fun ω ↦ by simp [X, martingaleT]
    exact martingale_eventually_abs_le_const_mul_sqrt_log M hX_mart hX0 hbT_pos hinc
  have hall_T : ∀ᵐ ω ∂M.μ, ∀ (i j : Fin d), ∀ᶠ n : ℕ in atTop,
      |martingaleT M α β θ₀ n ω i j| ≤ 4 * bT * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hT_entry i j
  filter_upwards [hall_T] with ω hT
  have hfin_ev : ∀ᶠ n : ℕ in atTop, ∀ (i j : Fin d),
      |martingaleT M α β θ₀ n ω i j| ≤ 4 * bT * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hT i j
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfin_ev
  let N_tot : ℕ := max N₀ 2
  let C_tail : ℝ := (d : ℝ) ^ 2 * (4 * bT) + 1
  let initSet : Finset ℕ := Finset.Icc 2 N_tot
  have hinit_ne : initSet.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let C_init : ℝ := initSet.sup' hinit_ne
    (fun n ↦ ‖martingaleT M α β θ₀ n ω‖ / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
  let E_T : ℝ := max (max C_init C_tail) 1
  have hET_pos : 0 < E_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨E_T, hET_pos, fun n hn ↦ ?_⟩
  by_cases hn_tot : n ≤ N_tot
  · have hmem : n ∈ initSet := Finset.mem_Icc.mpr ⟨hn, hn_tot⟩
    have hsup : ‖martingaleT M α β θ₀ n ω‖ / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ C_init :=
      Finset.le_sup'
        (fun m ↦ ‖martingaleT M α β θ₀ m ω‖ / Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) hmem
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos hn_gt1))
    exact (div_le_iff₀ hsqrt_pos).mp (hsup.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · push Not at hn_tot
    have hn_N₀ : N₀ ≤ n := (le_max_left N₀ 2).trans hn_tot.le
    have h_op_le : ‖martingaleT M α β θ₀ n ω‖ ≤
        (d : ℝ) ^ 2 * (4 * bT * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
      opNorm_le_sq_card_mul_of_entry_abs_le (martingaleT M α β θ₀ n ω)
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (hN₀ n hn_N₀)
    have hC_le : C_tail ≤ E_T := (le_max_right _ _).trans (le_max_left _ _)
    calc ‖martingaleT M α β θ₀ n ω‖
        ≤ (d : ℝ) ^ 2 * (4 * bT * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := h_op_le
      _ ≤ C_tail * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          dsimp only [C_tail]
          nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
      _ ≤ E_T * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)

end HSNAMartingales

end Papers.arxiv_2512_01790

end
