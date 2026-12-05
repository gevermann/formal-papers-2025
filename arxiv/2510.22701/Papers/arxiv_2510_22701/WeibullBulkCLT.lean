module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.WeibullBulkMeanVar
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.CentralLimitTheorem.McLeishOptional
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.MartingaleDecomp
import Papers.arxiv_2510_22701.MartingaleDiffBounds
import Papers.arxiv_2510_22701.WeibullBulkQuadVar
import Papers.arxiv_2510_22701.WeibullCritVariance
import Papers.arxiv_2510_22701.WeibullVariance

/-!
# Weibull Bulk Martingale Central Limit Theorem

Bulk central limit theorem for the Weibull$(d)$ matching cost $W_{n,2}$ (Theorem 5.3) for both
$d > 2$ (with $0 < \alpha < 1/2$ and
$\log^4 n \le \kappa_n \ll n^{(d - 2)/(2(d - 1))}$) and the critical dimension $d = 2$ (with
$0 < \alpha < 1/2$, $\log^4 n \le \kappa_n$, and $\log \kappa_n / \log n \to 0$), proved via
McLeish's optional quadratic variation martingale central limit theorem under standard Lean axioms
(`arXiv:2510.22701v2`). Mean and variance ratio limits are provided by
`Papers.arxiv_2510_22701.WeibullBulkMeanVar`.

## Main declarations

* `Papers.arxiv_2510_22701.tendstoInDistribution_bulkCost`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_bulkCost_gaussianReal`: bulk central limit
  theorem $(W_{n,2} - \mathbb{E} W_{n,2}) / \sqrt{\mathrm{Var}(W_{n,2})} \stackrel{d}{\to}
  \mathcal{N}(0, 1)$ for $d > 2$.
* `Papers.arxiv_2510_22701.tendstoInDistribution_bulkCost_two`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_bulkCost_gaussianReal_two`: critical $d = 2$
  bulk central limit theorem $(W_{n,2} - \mathbb{E} W_{n,2}) / \sqrt{\mathrm{Var}(W_{n,2})}
  \stackrel{d}{\to} \mathcal{N}(0, 1)$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 5: Theorem 5.3, and `\label{CC2}` (both $d > 2$ and $d = 2$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Auxiliary Chebyshev and Maximum-Over-Index Helpers -/

private lemma measureReal_abs_sub_integral_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |X ω - ∫ ω', X ω' ∂μ|} ≤ Var[X; μ] / c ^ 2 := by
  have hmeas := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))
    (meas_ge_le_variance_div_sq hX hc)
  simpa only [Measure.real] using hmeas

private lemma pow4_fold_max_zero_abs_le_sum_pow4 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.fold max (0 : ℝ) fun j ↦ |f j|) ^ 4 ≤ ∑ j ∈ s, f j ^ 4 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.fold_insert_idem, Finset.sum_insert hat]
    have hsum_nn : 0 ≤ ∑ j ∈ t, f j ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sq_nonneg _) 2 |>.trans_eq (by ring)
    rcases le_total |f a| (t.fold max (0 : ℝ) fun j ↦ |f j|) with hle | hge
    · rw [max_eq_right hle]
      have ha4 : 0 ≤ f a ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
      linarith
    · rw [max_eq_left hge, show |f a| ^ 4 = f a ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      linarith

private lemma sq_fold_max_zero_abs_le_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.fold max (0 : ℝ) fun j ↦ |f j|) ^ 2 ≤ ∑ j ∈ s, f j ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.fold_insert_idem, Finset.sum_insert hat]
    have hsum_nn : 0 ≤ ∑ j ∈ t, f j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases le_total |f a| (t.fold max (0 : ℝ) fun j ↦ |f j|) with hle | hge
    · rw [max_eq_right hle]; linarith [ih, sq_nonneg (f a)]
    · rw [max_eq_left hge, sq_abs]; linarith

private lemma stronglyMeasurable_fold_max_zero {Ω₀ ι : Type*} [MeasurableSpace Ω₀] (s : Finset ι)
    {g : ι → Ω₀ → ℝ} (hg : ∀ j ∈ s, StronglyMeasurable (g j)) :
    StronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) fun j ↦ g j ω) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using stronglyMeasurable_const
  | insert a t _ ih =>
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) fun j ↦ g j ω) =
        fun ω ↦ max (g a ω) (t.fold max (0 : ℝ) fun j ↦ g j ω) := by
      ext ω; exact Finset.fold_insert_idem
    rw [heq]
    exact continuous_max.comp_stronglyMeasurable <|
      (hg a (Finset.mem_insert_self a t)).prodMk
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private def bulkFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ExpResampleSample n)) where
  seq k := MeasurableSpace.comap (expPrefix k) inferInstance
  mono' j k hjk := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    let trunc : ExpSample n → ExpSample n := fun x i ↦ if i.1 < j then x i else 0
    have htrunc : Measurable trunc := Measurable.of_eval fun i : Fin n ↦ by
      by_cases hi : i.1 < j
      · have hfn : (fun x : ExpSample n ↦ trunc x i) = Function.eval i := by
          ext x; simp [trunc, hi]
        rw [hfn]; exact measurable_pi_apply i
      · have hfn : (fun x : ExpSample n ↦ trunc x i) = fun _ ↦ 0 := by
          ext x; simp [trunc, hi]
        rw [hfn]; exact measurable_const
    refine ⟨trunc ⁻¹' t, ht.preimage htrunc, ?_⟩
    ext ω
    simp only [mem_preimage]
    have heq : trunc (expPrefix k ω) = expPrefix j ω := by
      ext i
      by_cases hi : i.1 < j
      · have hik : i.1 < k := lt_of_lt_of_le hi hjk
        simp [trunc, expPrefix_def, hi, hik]
      · simp [trunc, expPrefix_def, hi]
    rw [heq]
  le' k := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    have hmeas : Measurable (expPrefix k : ExpResampleSample n → ExpSample n) :=
      Measurable.of_eval fun i : Fin n ↦ by
        by_cases hi : i.1 < k
        · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) =
              (fun x : ExpSample n ↦ x i) ∘ Prod.fst := by
            ext ω; simp [expPrefix_def, hi]
          rw [hfn]
          exact (measurable_pi_apply i).comp measurable_fst
        · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) = fun _ ↦ 0 := by
            ext ω; simp [expPrefix_def, hi]
          rw [hfn]; exact measurable_const
    exact ht.preimage hmeas

/-! ### Theorem 5.3: Bulk Central Limit Theorem -/

/-- **Theorem 5.3**: bulk central limit theorem for Weibull$(d)$
matching costs when $d > 2$, $0 < \alpha < 1/2$, and
$(\log n)^4 \le \kappa_n \ll n^{(d-2)/(2(d-1))}$, toward any standard normal random variable `Z`
(`HasLaw Z (gaussianReal 0 1) P'`). -/
theorem tendstoInDistribution_bulkCost {d α : ℝ} (hd : 2 < d) (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_lil : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) ^ ((d - 2) / (2 * (d - 1))))
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦
        (bulkCost (n := n) d α (κ n) ω -
            ∫ ω', bulkCost (n := n) d α (κ n) ω' ∂expResampleMeasure n) /
          Real.sqrt (Var[bulkCost (n := n) d α (κ n); expResampleMeasure n]))
      atTop Z expResampleMeasure P' := by
  have hd0 : 0 < d := by linarith
  have hd1 : 1 < d := by linarith
  obtain ⟨hκ_top, hκ_div, _⟩ := kappa_asymptotics hd hκ_log hκ_lil
  let P : (n : ℕ) → Measure (ExpResampleSample n) := expResampleMeasure
  let σ2 : ℕ → ℝ := fun n ↦ Var[bulkCost (n := n) d α (κ n); P n]
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (σ2 n)
  let m : ℕ → ℕ := fun n ↦ bulkCutoff n (κ n)
  let Δ : (n : ℕ) → ℕ → ExpResampleSample n → ℝ := fun n k ω ↦
    if 0 < σ2 n then martingaleDiff d α (κ n) k ω / σ n else 0
  have hbulk_var := tendsto_variance_bulkCost_div hd hα0 hα hκ_top hκ_log hκ_div
  have hgam := gammaConst_pos hd
  have hσ_ev : ∀ᶠ n : ℕ in atTop, 0 < σ2 n ∧ (gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d) ≤ σ2 n := by
    filter_upwards [eventually_ge_atTop 1,
      hbulk_var.eventually (Ici_mem_nhds (by linarith : gammaConst d / 2 < gammaConst d))] with
      n hn1 hratio
    have hnr : 0 < (n : ℝ) ^ (1 - 2 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
    have hge : (gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d) ≤ σ2 n := (le_div_iff₀ hnr).mp hratio
    exact ⟨lt_of_lt_of_le (by positivity) hge, hge⟩
  have hΔ_meas : ∀ n j, 1 ≤ j → j ≤ m n → StronglyMeasurable[bulkFiltration n j] (Δ n j) := by
    intro n j _ _
    by_cases hσ : 0 < σ2 n
    · simp only [Δ, hσ, ite_true, div_eq_inv_mul]
      exact (stronglyMeasurable_comap_expPrefix_martingaleDiff d α (κ n) j).const_mul _
    · simp only [Δ, hσ, ite_false]; exact stronglyMeasurable_const
  have hΔ_mem : ∀ n j, 1 ≤ j → j ≤ m n → MemLp (Δ n j) 2 (P n) := by
    intro n j _ _
    by_cases hσ : 0 < σ2 n
    · simp only [Δ, hσ, ite_true, div_eq_inv_mul]
      exact (memLp_two_martingaleDiff hd0 α (κ n) j).const_mul _
    · simp only [Δ, hσ, ite_false]; exact memLp_const 0
  have hΔ_cond : ∀ n j, 1 ≤ j → j ≤ m n → (P n)[Δ n j | bulkFiltration n (j - 1)] =ᵐ[P n] 0 := by
    intro n j hj1 _
    by_cases hσ : 0 < σ2 n
    · have heq : Δ n j = (σ n)⁻¹ • martingaleDiff d α (κ n) j := by
        ext ω; simp [Δ, hσ, div_eq_inv_mul]
      rw [heq]
      refine (condExp_smul (μ := P n) (σ n)⁻¹ (martingaleDiff d α (κ n) j)
        (bulkFiltration n (j - 1))).trans ?_
      filter_upwards [condExp_comap_expPrefix_martingaleDiff_ae_eq_zero hd0 α (κ n) j hj1] with
        ω hω
      rw [Pi.smul_apply, smul_eq_mul]
      change (σ n)⁻¹ * (P n)[martingaleDiff d α (κ n) j |
        MeasurableSpace.comap (expPrefix (n := n) (j - 1)) inferInstance] ω = 0
      exact mul_eq_zero_of_right _ (by simpa only [P, Pi.zero_apply] using hω)
    · have heq : Δ n j = 0 := by ext ω; simp [Δ, hσ]
      rw [heq, condExp_zero]
  have hmax_sq : ∃ B : ℝ, ∀ n,
      ∫ ω, ((Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) ^ 2 ∂P n ≤ B := by
    refine ⟨1, fun n ↦ ?_⟩
    by_cases hσ : 0 < σ2 n
    · have hsm : StronglyMeasurable
          (fun ω ↦ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) :=
        stronglyMeasurable_fold_max_zero _ fun j _ ↦ by
          simp only [Δ, hσ, ite_true, div_eq_inv_mul]
          exact ((stronglyMeasurable_martingaleDiff_ambient d α (κ n) j).const_mul _).norm
      have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2) (P n) :=
        integrable_finsetSum _ fun j hj ↦
          (hΔ_mem n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).integrable_sq
      have hint_max : Integrable
          (fun ω ↦ ((Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) ^ 2) (P n) :=
        hint_sum.mono' (hsm.pow 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_fold_max_zero_abs_le_sum_sq _ _)
      have hmono := integral_mono hint_max hint_sum fun ω ↦
        sq_fold_max_zero_abs_le_sum_sq (Finset.Icc 1 (m n)) fun j ↦ Δ n j ω
      have hsum_eq : ∫ ω, ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2 ∂P n = 1 := by
        rw [integral_finsetSum _ fun j hj ↦
          (hΔ_mem n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).integrable_sq]
        have hterm : ∀ j ∈ Finset.Icc 1 (m n),
            ∫ ω, Δ n j ω ^ 2 ∂P n =
              (∫ ω, (martingaleDiff d α (κ n) j ω) ^ 2 ∂P n) / σ2 n := fun j _ ↦ by
          simp only [Δ, hσ, ite_true]
          dsimp only [σ]
          simp_rw [div_pow, Real.sq_sqrt hσ.le, div_eq_mul_inv]
          rw [integral_mul_const]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
          ← variance_bulkCost_eq_sum_martingaleDiff_sq hd0 α (κ n)]
        exact div_self hσ.ne'
      exact hmono.trans_eq hsum_eq
    · have hzero : (fun ω ↦ ((Finset.Icc 1 (m n)).fold max (0 : ℝ)
          (fun j ↦ |Δ n j ω|)) ^ 2) = fun _ ↦ 0 := by
        ext ω
        have hz : (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|) = 0 := by
          refine le_antisymm ?_ ?_
          · classical
            induction Finset.Icc 1 (m n) using Finset.induction with
            | empty => simp
            | insert a t _ ih =>
              rw [Finset.fold_insert_idem]; exact max_le (by simp [Δ, hσ]) ih
          · classical
            induction Finset.Icc 1 (m n) using Finset.induction with
            | empty => simp
            | insert a t _ ih =>
              rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih
        rw [hz]; norm_num
      rw [hzero, integral_zero]; exact zero_le_one
  have hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨C₄, hC₄_pos, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
    let K : ℝ := C₄ * (gammaConst d / 2) ^ (-2 : ℝ) / ε ^ 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_sum_Icc_rpow_neg_four_div_zero hd).const_mul K)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hσ_ev, hκ_log, eventually_cutoff_bounds hα hκ_div] with
      n ⟨hσ_pos, hσ_lb⟩ hlog ⟨hn2, _, _, hbn, _⟩
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let M : ExpResampleSample n → ℝ := fun ω ↦
      ((Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) ^ 4
    have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ by
      dsimp [M]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
    have hint_sum4 : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 4) (P n) :=
      integrable_finsetSum _ fun j hj ↦ by
        simp only [Δ, hσ_pos, ite_true]
        simp_rw [div_pow, div_eq_mul_inv]
        exact (hΔ4 n (κ n) j hlog (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1.mul_const _
    have hM_sm : StronglyMeasurable M := by
      refine (stronglyMeasurable_fold_max_zero _ fun j _ ↦ ?_).pow 4
      simp only [Δ, hσ_pos, ite_true, div_eq_inv_mul]
      exact ((stronglyMeasurable_martingaleDiff_ambient d α (κ n) j).const_mul _).norm
    have hM_int : Integrable M (P n) :=
      hint_sum4.mono' hM_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hM_nn ω)]
        exact pow4_fold_max_zero_abs_le_sum_pow4 _ _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM_nn) hM_int (ε ^ 4)
    have hsub : {ω | ε ≤ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)} ⊆
        {ω | ε ^ 4 ≤ M ω} := fun ω hω ↦ by
      dsimp [M]; exact pow_le_pow_left₀ hε.le hω 4
    have hM_le : (P n).real {ω | ε ^ 4 ≤ M ω} ≤
        (∫ ω, M ω ∂P n) / ε ^ 4 := by
      rw [le_div_iff₀' (by positivity : 0 < ε ^ 4)]
      exact hmarkov
    have hsum_le : ∫ ω, M ω ∂P n ≤
        (C₄ / σ2 n ^ 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) := by
      have h1 : ∫ ω, M ω ∂P n ≤ ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, Δ n j ω ^ 4 ∂P n :=
        (integral_mono hM_int hint_sum4 fun ω ↦
          pow4_fold_max_zero_abs_le_sum_pow4 _ _).trans_eq
          (integral_finsetSum _ fun j hj ↦ by
            simp only [Δ, hσ_pos, ite_true]
            simp_rw [div_pow, div_eq_mul_inv]
            exact (hΔ4 n (κ n) j hlog (Finset.mem_Icc.mp hj).1
              (Finset.mem_Icc.mp hj).2).1.mul_const _)
      have h2 : ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, Δ n j ω ^ 4 ∂P n ≤
          (C₄ / σ2 n ^ 2) * ∑ j ∈ Finset.Icc 1 (m n), ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        have hσ4 : σ n ^ 4 = σ2 n ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hσ_pos.le]
        simp only [Δ, hσ_pos, ite_true]
        simp_rw [div_pow, hσ4, div_eq_mul_inv]
        rw [integral_mul_const]
        have h4 := (hΔ4 n (κ n) j hlog hj_mem.1 hj_mem.2).2
        have heq : (C₄ * ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d)) * (σ2 n ^ 2)⁻¹ =
            C₄ / σ2 n ^ 2 * ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) := by ring
        exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq heq
      have h3 : ∑ j ∈ Finset.Icc 1 (m n), ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) ≤
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) := by
        refine Finset.sum_le_sum_of_injOn (fun j ↦ n - j + 1)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            dsimp only at h
            simp only [Finset.mem_coe, m, Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            dsimp only [m] at hj
            rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hσ_inv : C₄ / σ2 n ^ 2 / ε ^ 4 ≤ K / (n : ℝ) ^ (2 * (1 - 2 / d)) := by
      have hsq : ((gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d)) ^ 2 ≤ σ2 n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hσ_lb 2
      have hpow : ((n : ℝ) ^ (1 - 2 / d)) ^ 2 = (n : ℝ) ^ (2 * (1 - 2 / d)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr.le]; congr 1; ring
      have hdiv : (1 : ℝ) / σ2 n ^ 2 ≤
          (gammaConst d / 2) ^ (-2 : ℝ) / (n : ℝ) ^ (2 * (1 - 2 / d)) := by
        have hneg2 : (gammaConst d / 2) ^ (-2 : ℝ) = ((gammaConst d / 2) ^ 2)⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two]
        refine (one_div_le_one_div_of_le (by positivity) hsq).trans_eq ?_
        rw [mul_pow, hpow, hneg2]; ring
      calc C₄ / σ2 n ^ 2 / ε ^ 4
          = (C₄ / ε ^ 4) * (1 / σ2 n ^ 2) := by ring
        _ ≤ (C₄ / ε ^ 4) * ((gammaConst d / 2) ^ (-2 : ℝ) / (n : ℝ) ^ (2 * (1 - 2 / d))) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = K / (n : ℝ) ^ (2 * (1 - 2 / d)) := by dsimp [K]; ring
    calc (P n).real {ω | ε ≤ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)}
        ≤ (P n).real {ω | ε ^ 4 ≤ M ω} := measureReal_mono hsub
      _ ≤ (∫ ω, M ω ∂P n) / ε ^ 4 := hM_le
      _ ≤ ((C₄ / σ2 n ^ 2) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d)) / ε ^ 4 :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (C₄ / σ2 n ^ 2 / ε ^ 4) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) := by ring
      _ ≤ (K / (n : ℝ) ^ (2 * (1 - 2 / d))) *
            ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) :=
          mul_le_mul_of_nonneg_right hσ_inv
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = K * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d)) / (n : ℝ) ^ (2 * (1 - 2 / d))) := by
          ring
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ |(∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2) - ((1 : ℝ≥0) : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨_, _, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
    have hvar_zero := tendsto_variance_sum_martingaleDiff_sq_div hd hα0 hα hκ_top hκ_log hκ_div
    let K : ℝ := (gammaConst d / 2) ^ (-2 : ℝ) / ε ^ 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hvar_zero.const_mul K)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hσ_ev, hκ_log, eventually_ge_atTop 1] with n ⟨hσ_pos, hσ_lb⟩ hlog hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let Q : ExpResampleSample n → ℝ := fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2
    have hQ_mem : MemLp Q 2 (P n) := memLp_finsetSum _ fun j hj ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      have hmem4 : MemLp (fun ω ↦ (martingaleDiff d α (κ n) j ω) ^ 2) 2 (P n) :=
        (memLp_two_iff_integrable_sq
          (((stronglyMeasurable_martingaleDiff_ambient d α (κ n) j).pow
            2).aestronglyMeasurable)).mpr
          ((hΔ4 n (κ n) j hlog hj_mem.1 hj_mem.2).1.congr
            (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.pow_apply]; ring))
      have hfun : (fun ω ↦ Δ n j ω ^ 2) =
          fun ω ↦ (martingaleDiff d α (κ n) j ω) ^ 2 * (σ2 n)⁻¹ := by
        ext ω; simp only [Δ, hσ_pos, ite_true]; dsimp only [σ]
        rw [div_pow, Real.sq_sqrt hσ_pos.le, div_eq_mul_inv]
      rw [hfun]; exact hmem4.mul_const _
    have hQ_mean : ∫ ω, Q ω ∂P n = 1 := by
      dsimp [Q]
      rw [integral_finsetSum _ fun j hj ↦
        (hΔ_mem n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).integrable_sq]
      have hterm : ∀ j ∈ Finset.Icc 1 (m n),
          ∫ ω, Δ n j ω ^ 2 ∂P n = (∫ ω, (martingaleDiff d α (κ n) j ω) ^ 2 ∂P n) / σ2 n :=
        fun j _ ↦ by
          simp only [Δ, hσ_pos, ite_true]; dsimp only [σ]
          simp_rw [div_pow, Real.sq_sqrt hσ_pos.le, div_eq_mul_inv]
          rw [integral_mul_const]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
        ← variance_bulkCost_eq_sum_martingaleDiff_sq hd0 α (κ n), div_self hσ_pos.ne']
    have hcheb := measureReal_abs_sub_integral_ge_le hQ_mem hε
    rw [hQ_mean] at hcheb
    have hQ_var : Var[Q; P n] =
        Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff d α (κ n) k ω) ^ 2; P n] /
          σ2 n ^ 2 := by
      have hfun : Q = fun ω ↦ (σ2 n)⁻¹ *
          ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff d α (κ n) k ω) ^ 2 := by
        ext ω; dsimp [Q]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Δ, hσ_pos, ite_true]; dsimp only [σ]
        rw [div_pow, Real.sq_sqrt hσ_pos.le]; ring
      rw [hfun, variance_const_mul, inv_pow, inv_mul_eq_div]
    have hσ_inv : 1 / σ2 n ^ 2 / ε ^ 2 ≤ K / (n : ℝ) ^ (2 * (1 - 2 / d)) := by
      have hsq : ((gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d)) ^ 2 ≤ σ2 n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hσ_lb 2
      have hpow : ((n : ℝ) ^ (1 - 2 / d)) ^ 2 = (n : ℝ) ^ (2 * (1 - 2 / d)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr.le]; congr 1; ring
      have hdiv := one_div_le_one_div_of_le (by positivity) hsq
      rw [mul_pow, hpow] at hdiv
      have hneg2 : (gammaConst d / 2) ^ (-2 : ℝ) = ((gammaConst d / 2) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
      calc 1 / σ2 n ^ 2 / ε ^ 2
          = (1 / ε ^ 2) * (1 / σ2 n ^ 2) := by ring
        _ ≤ (1 / ε ^ 2) * (1 / ((gammaConst d / 2) ^ 2 * (n : ℝ) ^ (2 * (1 - 2 / d)))) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = K / (n : ℝ) ^ (2 * (1 - 2 / d)) := by dsimp [K]; rw [hneg2]; ring
    simp only [NNReal.coe_one]
    refine hcheb.trans ?_
    rw [hQ_var]
    calc Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff d α (κ n) k ω) ^ 2; P n] /
          σ2 n ^ 2 / ε ^ 2
        = (1 / σ2 n ^ 2 / ε ^ 2) *
            Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff d α (κ n) k ω) ^ 2; P n] := by
          ring
      _ ≤ (K / (n : ℝ) ^ (2 * (1 - 2 / d))) *
            Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff d α (κ n) k ω) ^ 2; P n] :=
          mul_le_mul_of_nonneg_right hσ_inv (variance_nonneg _ _)
      _ = K * (Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)),
              (martingaleDiff d α (κ n) k ω) ^ 2; expResampleMeasure n] /
            (n : ℝ) ^ (2 * (1 - 2 / d))) := by dsimp only [m, P]; ring
  have hmcleish := tendstoInDistribution_sum_Icc_one_of_optionalQuadVar
    hΔ_meas hΔ_mem hΔ_cond hmax_sq hmax_prob hV_prob hZ
  have hmeas_bulk : ∀ n, Measurable (bulkCost (n := n) d α (κ n)) := fun n ↦ by
    rw [show bulkCost (n := n) d α (κ n) = fun ω ↦
        ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)), weibullMatchedCost d k ω
      from funext (bulkCost_def d α (κ n))]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k
  refine ⟨fun n ↦ (((hmeas_bulk n).sub measurable_const).div_const (σ n)).aemeasurable,
    hZ.aemeasurable, hmcleish.tendsto.congr' ?_⟩
  filter_upwards [hσ_ev] with n ⟨hσ_pos, _⟩
  have hsum : (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω) = fun ω ↦
      (bulkCost (n := n) d α (κ n) ω - ∫ ω', bulkCost (n := n) d α (κ n) ω' ∂P n) / σ n := by
    ext ω; dsimp [Δ]
    simp only [hσ_pos, ite_true, ← Finset.sum_div, m, sum_martingaleDiff_eq, P]
  exact Subtype.ext (by dsimp only; rw [hsum])

/-- Canonical `gaussianReal 0 1` specialization of `tendstoInDistribution_bulkCost`
(**Theorem 5.3**). -/
theorem tendstoInDistribution_bulkCost_gaussianReal {d α : ℝ} (hd : 2 < d) (hα0 : 0 < α)
    (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_lil : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) ^ ((d - 2) / (2 * (d - 1))))
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦
        (bulkCost (n := n) d α (κ n) ω -
            ∫ ω', bulkCost (n := n) d α (κ n) ω' ∂expResampleMeasure n) /
          Real.sqrt (Var[bulkCost (n := n) d α (κ n); expResampleMeasure n]))
      atTop (id : ℝ → ℝ) expResampleMeasure (gaussianReal 0 1) :=
  tendstoInDistribution_bulkCost hd hα0 hα hκ_log hκ_lil (HasLaw.id (μ := gaussianReal 0 1))

private lemma sum_Icc_rpow_neg_four_div_two_le {n : ℕ} (hn1 : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / 2) ≤ 2 := by
  have hsub : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / 2) ≤ 2 - (n : ℝ)⁻¹ := by
    induction n, hn1 using Nat.le_induction with
    | base => simp; norm_num
    | succ j hj ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hterm : ((j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) =
          (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by
        rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj1_pos.le,
          Real.rpow_natCast, sq]
      have hdiff : (j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ = ((j : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp; ring
      have hmul : (j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hj1_pos.le
      have hle : ((j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) ≤ (j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hterm, hdiff]
        exact inv_anti₀ (mul_pos hj_pos hj1_pos) hmul
      linarith
  have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  linarith

/-- **Theorem 5.3** (`\label{Tclt1}`, regime $d = 2$): bulk central limit theorem
for Weibull$(2)$ matching costs when $0 < \alpha < 1/2$, $(\log n)^4 \le \kappa_n$ eventually,
and $\log \kappa_n / \log n \to 0$, toward any standard normal random variable `Z`
(`HasLaw Z (gaussianReal 0 1) P'`). -/
theorem tendstoInDistribution_bulkCost_two {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_log_div : Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦
        (bulkCost (n := n) 2 α (κ n) ω -
            ∫ ω', bulkCost (n := n) 2 α (κ n) ω' ∂expResampleMeasure n) /
          Real.sqrt (Var[bulkCost (n := n) 2 α (κ n); expResampleMeasure n]))
      atTop Z expResampleMeasure P' := by
  have hd0 : (0 : ℝ) < 2 := two_pos
  have hd1 : (1 : ℝ) < 2 := one_lt_two
  obtain ⟨hκ_top, hκ_div, _⟩ := kappa_asymptotics_two hκ_log hκ_log_div
  let P : (n : ℕ) → Measure (ExpResampleSample n) := expResampleMeasure
  let σ2 : ℕ → ℝ := fun n ↦ Var[bulkCost (n := n) 2 α (κ n); P n]
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (σ2 n)
  let m : ℕ → ℕ := fun n ↦ bulkCutoff n (κ n)
  let Δ : (n : ℕ) → ℕ → ExpResampleSample n → ℝ := fun n k ω ↦
    if 0 < σ2 n then martingaleDiff 2 α (κ n) k ω / σ n else 0
  have hbulk_var := tendsto_variance_bulkCost_div_two hα0 hα hκ_top hκ_log hκ_div hκ_log_div
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hσ_ev : ∀ᶠ n : ℕ in atTop, 0 < σ2 n ∧ (1 / 18 : ℝ) * Real.log (n : ℝ) ≤ σ2 n := by
    filter_upwards [eventually_ge_atTop 2,
      hbulk_var.eventually (Ici_mem_nhds (by norm_num : (1 / 18 : ℝ) < 1 / 9))] with
      n hn2 hratio
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hge : (1 / 18 : ℝ) * Real.log (n : ℝ) ≤ σ2 n := (le_div_iff₀ hlog_pos).mp hratio
    exact ⟨lt_of_lt_of_le (by positivity) hge, hge⟩
  have hΔ_meas : ∀ n j, 1 ≤ j → j ≤ m n → StronglyMeasurable[bulkFiltration n j] (Δ n j) := by
    intro n j _ _
    by_cases hσ : 0 < σ2 n
    · simp only [Δ, hσ, ite_true, div_eq_inv_mul]
      exact (stronglyMeasurable_comap_expPrefix_martingaleDiff 2 α (κ n) j).const_mul _
    · simp only [Δ, hσ, ite_false]; exact stronglyMeasurable_const
  have hΔ_mem : ∀ n j, 1 ≤ j → j ≤ m n → MemLp (Δ n j) 2 (P n) := by
    intro n j _ _
    by_cases hσ : 0 < σ2 n
    · simp only [Δ, hσ, ite_true, div_eq_inv_mul]
      exact (memLp_two_martingaleDiff hd0 α (κ n) j).const_mul _
    · simp only [Δ, hσ, ite_false]; exact memLp_const 0
  have hΔ_cond : ∀ n j, 1 ≤ j → j ≤ m n → (P n)[Δ n j | bulkFiltration n (j - 1)] =ᵐ[P n] 0 := by
    intro n j hj1 _
    by_cases hσ : 0 < σ2 n
    · have heq : Δ n j = (σ n)⁻¹ • martingaleDiff 2 α (κ n) j := by
        ext ω; simp [Δ, hσ, div_eq_inv_mul]
      rw [heq]
      refine (condExp_smul (μ := P n) (σ n)⁻¹ (martingaleDiff 2 α (κ n) j)
        (bulkFiltration n (j - 1))).trans ?_
      filter_upwards [condExp_comap_expPrefix_martingaleDiff_ae_eq_zero hd0 α (κ n) j hj1] with
        ω hω
      rw [Pi.smul_apply, smul_eq_mul]
      change (σ n)⁻¹ * (P n)[martingaleDiff 2 α (κ n) j |
        MeasurableSpace.comap (expPrefix (n := n) (j - 1)) inferInstance] ω = 0
      exact mul_eq_zero_of_right _ (by simpa only [P, Pi.zero_apply] using hω)
    · have heq : Δ n j = 0 := by ext ω; simp [Δ, hσ]
      rw [heq, condExp_zero]
  have hmax_sq : ∃ B : ℝ, ∀ n,
      ∫ ω, ((Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) ^ 2 ∂P n ≤ B := by
    refine ⟨1, fun n ↦ ?_⟩
    by_cases hσ : 0 < σ2 n
    · have hsm : StronglyMeasurable
          (fun ω ↦ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) :=
        stronglyMeasurable_fold_max_zero _ fun j _ ↦ by
          simp only [Δ, hσ, ite_true, div_eq_inv_mul]
          exact ((stronglyMeasurable_martingaleDiff_ambient 2 α (κ n) j).const_mul _).norm
      have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2) (P n) :=
        integrable_finsetSum _ fun j hj ↦
          (hΔ_mem n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).integrable_sq
      have hint_max : Integrable
          (fun ω ↦ ((Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) ^ 2) (P n) :=
        hint_sum.mono' (hsm.pow 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_fold_max_zero_abs_le_sum_sq _ _)
      have hmono := integral_mono hint_max hint_sum fun ω ↦
        sq_fold_max_zero_abs_le_sum_sq (Finset.Icc 1 (m n)) fun j ↦ Δ n j ω
      have hsum_eq : ∫ ω, ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2 ∂P n = 1 := by
        rw [integral_finsetSum _ fun j hj ↦
          (hΔ_mem n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).integrable_sq]
        have hterm : ∀ j ∈ Finset.Icc 1 (m n),
            ∫ ω, Δ n j ω ^ 2 ∂P n =
              (∫ ω, (martingaleDiff 2 α (κ n) j ω) ^ 2 ∂P n) / σ2 n := fun j _ ↦ by
          simp only [Δ, hσ, ite_true]
          dsimp only [σ]
          simp_rw [div_pow, Real.sq_sqrt hσ.le, div_eq_mul_inv]
          rw [integral_mul_const]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
          ← variance_bulkCost_eq_sum_martingaleDiff_sq hd0 α (κ n)]
        exact div_self hσ.ne'
      exact hmono.trans_eq hsum_eq
    · have hzero : (fun ω ↦ ((Finset.Icc 1 (m n)).fold max (0 : ℝ)
          (fun j ↦ |Δ n j ω|)) ^ 2) = fun _ ↦ 0 := by
        ext ω
        have hz : (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|) = 0 := by
          refine le_antisymm ?_ ?_
          · classical
            induction Finset.Icc 1 (m n) using Finset.induction with
            | empty => simp
            | insert a t _ ih =>
              rw [Finset.fold_insert_idem]; exact max_le (by simp [Δ, hσ]) ih
          · classical
            induction Finset.Icc 1 (m n) using Finset.induction with
            | empty => simp
            | insert a t _ ih =>
              rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih
        rw [hz]; norm_num
      rw [hzero, integral_zero]; exact zero_le_one
  have hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨C₄, hC₄_pos, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
    let K : ℝ := 2 * C₄ * (1 / 18 : ℝ) ^ (-2 : ℝ) / ε ^ 4
    have hlog_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog_top
    have hlog_inv_sq : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hlog_inv.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hlog_inv_sq.const_mul K)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hσ_ev, hκ_log, eventually_cutoff_bounds hα hκ_div] with
      n ⟨hσ_pos, hσ_lb⟩ hlog ⟨hn2, _, _, hbn, _⟩
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let M : ExpResampleSample n → ℝ := fun ω ↦
      ((Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)) ^ 4
    have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ by
      dsimp [M]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
    have hint_sum4 : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 4) (P n) :=
      integrable_finsetSum _ fun j hj ↦ by
        simp only [Δ, hσ_pos, ite_true]
        simp_rw [div_pow, div_eq_mul_inv]
        exact (hΔ4 n (κ n) j hlog (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1.mul_const _
    have hM_sm : StronglyMeasurable M := by
      refine (stronglyMeasurable_fold_max_zero _ fun j _ ↦ ?_).pow 4
      simp only [Δ, hσ_pos, ite_true, div_eq_inv_mul]
      exact ((stronglyMeasurable_martingaleDiff_ambient 2 α (κ n) j).const_mul _).norm
    have hM_int : Integrable M (P n) :=
      hint_sum4.mono' hM_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hM_nn ω)]
        exact pow4_fold_max_zero_abs_le_sum_pow4 _ _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM_nn) hM_int (ε ^ 4)
    have hsub : {ω | ε ≤ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)} ⊆
        {ω | ε ^ 4 ≤ M ω} := fun ω hω ↦ by
      dsimp [M]; exact pow_le_pow_left₀ hε.le hω 4
    have hM_le : (P n).real {ω | ε ^ 4 ≤ M ω} ≤
        (∫ ω, M ω ∂P n) / ε ^ 4 := by
      rw [le_div_iff₀' (by positivity : 0 < ε ^ 4)]
      exact hmarkov
    have hsum_le : ∫ ω, M ω ∂P n ≤ (2 * C₄) / σ2 n ^ 2 := by
      have h1 : ∫ ω, M ω ∂P n ≤ ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, Δ n j ω ^ 4 ∂P n :=
        (integral_mono hM_int hint_sum4 fun ω ↦
          pow4_fold_max_zero_abs_le_sum_pow4 _ _).trans_eq
          (integral_finsetSum _ fun j hj ↦ by
            simp only [Δ, hσ_pos, ite_true]
            simp_rw [div_pow, div_eq_mul_inv]
            exact (hΔ4 n (κ n) j hlog (Finset.mem_Icc.mp hj).1
              (Finset.mem_Icc.mp hj).2).1.mul_const _)
      have h2 : ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, Δ n j ω ^ 4 ∂P n ≤
          (C₄ / σ2 n ^ 2) * ∑ j ∈ Finset.Icc 1 (m n), ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        have hσ4 : σ n ^ 4 = σ2 n ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hσ_pos.le]
        simp only [Δ, hσ_pos, ite_true]
        simp_rw [div_pow, hσ4, div_eq_mul_inv]
        rw [integral_mul_const]
        have h4 := (hΔ4 n (κ n) j hlog hj_mem.1 hj_mem.2).2
        have heq : (C₄ * ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2)) * (σ2 n ^ 2)⁻¹ =
            C₄ / σ2 n ^ 2 * ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) := by ring
        exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq heq
      have h3 : ∑ j ∈ Finset.Icc 1 (m n), ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) ≤
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / 2) := by
        refine Finset.sum_le_sum_of_injOn (fun j ↦ n - j + 1)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            dsimp only at h
            simp only [Finset.mem_coe, m, Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            dsimp only [m] at hj
            rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
      exact (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))).trans
        ((mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_four_div_two_le (by omega))
          (by positivity)).trans_eq (by ring))
    have hσ_inv : (2 * C₄) / σ2 n ^ 2 / ε ^ 4 ≤ K * ((1 : ℝ) / Real.log (n : ℝ)) ^ 2 := by
      have hsq : ((1 / 18 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ σ2 n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hσ_lb 2
      have hdiv : (1 : ℝ) / σ2 n ^ 2 ≤
          (1 / 18 : ℝ) ^ (-2 : ℝ) * ((1 : ℝ) / Real.log (n : ℝ)) ^ 2 := by
        have hneg2 : (1 / 18 : ℝ) ^ (-2 : ℝ) = ((1 / 18 : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two]
        refine (one_div_le_one_div_of_le (by positivity) hsq).trans_eq ?_
        rw [mul_pow, hneg2]; ring
      calc (2 * C₄) / σ2 n ^ 2 / ε ^ 4
          = (2 * C₄ / ε ^ 4) * (1 / σ2 n ^ 2) := by ring
        _ ≤ (2 * C₄ / ε ^ 4) * ((1 / 18 : ℝ) ^ (-2 : ℝ) * ((1 : ℝ) / Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = K * ((1 : ℝ) / Real.log (n : ℝ)) ^ 2 := by dsimp [K]; ring
    calc (P n).real {ω | ε ≤ (Finset.Icc 1 (m n)).fold max (0 : ℝ) (fun j ↦ |Δ n j ω|)}
        ≤ (P n).real {ω | ε ^ 4 ≤ M ω} := measureReal_mono hsub
      _ ≤ (∫ ω, M ω ∂P n) / ε ^ 4 := hM_le
      _ ≤ (2 * C₄) / σ2 n ^ 2 / ε ^ 4 := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ ≤ K * ((1 : ℝ) / Real.log (n : ℝ)) ^ 2 := hσ_inv
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ |(∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2) - ((1 : ℝ≥0) : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨_, _, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
    have hvar_zero :=
      tendsto_variance_sum_martingaleDiff_sq_div_two hα0 hα hκ_top hκ_log hκ_div hκ_log_div
    let K : ℝ := (1 / 18 : ℝ) ^ (-2 : ℝ) / ε ^ 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hvar_zero.const_mul K)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hσ_ev, hκ_log, eventually_ge_atTop 2] with n ⟨hσ_pos, hσ_lb⟩ hlog hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let Q : ExpResampleSample n → ℝ := fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2
    have hQ_mem : MemLp Q 2 (P n) := memLp_finsetSum _ fun j hj ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      have hmem4 : MemLp (fun ω ↦ (martingaleDiff 2 α (κ n) j ω) ^ 2) 2 (P n) :=
        (memLp_two_iff_integrable_sq
          (((stronglyMeasurable_martingaleDiff_ambient 2 α (κ n) j).pow
            2).aestronglyMeasurable)).mpr
          ((hΔ4 n (κ n) j hlog hj_mem.1 hj_mem.2).1.congr
            (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.pow_apply]; ring))
      have hfun : (fun ω ↦ Δ n j ω ^ 2) =
          fun ω ↦ (martingaleDiff 2 α (κ n) j ω) ^ 2 * (σ2 n)⁻¹ := by
        ext ω; simp only [Δ, hσ_pos, ite_true]; dsimp only [σ]
        rw [div_pow, Real.sq_sqrt hσ_pos.le, div_eq_mul_inv]
      rw [hfun]; exact hmem4.mul_const _
    have hQ_mean : ∫ ω, Q ω ∂P n = 1 := by
      dsimp [Q]
      rw [integral_finsetSum _ fun j hj ↦
        (hΔ_mem n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).integrable_sq]
      have hterm : ∀ j ∈ Finset.Icc 1 (m n),
          ∫ ω, Δ n j ω ^ 2 ∂P n = (∫ ω, (martingaleDiff 2 α (κ n) j ω) ^ 2 ∂P n) / σ2 n :=
        fun j _ ↦ by
          simp only [Δ, hσ_pos, ite_true]; dsimp only [σ]
          simp_rw [div_pow, Real.sq_sqrt hσ_pos.le, div_eq_mul_inv]
          rw [integral_mul_const]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
        ← variance_bulkCost_eq_sum_martingaleDiff_sq hd0 α (κ n), div_self hσ_pos.ne']
    have hcheb := measureReal_abs_sub_integral_ge_le hQ_mem hε
    rw [hQ_mean] at hcheb
    have hQ_var : Var[Q; P n] =
        Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff 2 α (κ n) k ω) ^ 2; P n] /
          σ2 n ^ 2 := by
      have hfun : Q = fun ω ↦ (σ2 n)⁻¹ *
          ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff 2 α (κ n) k ω) ^ 2 := by
        ext ω; dsimp [Q]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Δ, hσ_pos, ite_true]; dsimp only [σ]
        rw [div_pow, Real.sq_sqrt hσ_pos.le]; ring
      rw [hfun, variance_const_mul, inv_pow, inv_mul_eq_div]
    have hσ_inv : 1 / σ2 n ^ 2 / ε ^ 2 ≤ K / (Real.log (n : ℝ)) ^ 2 := by
      have hsq : ((1 / 18 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ σ2 n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hσ_lb 2
      have hdiv := one_div_le_one_div_of_le (by positivity) hsq
      rw [mul_pow] at hdiv
      have hneg2 : (1 / 18 : ℝ) ^ (-2 : ℝ) = ((1 / 18 : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
      calc 1 / σ2 n ^ 2 / ε ^ 2
          = (1 / ε ^ 2) * (1 / σ2 n ^ 2) := by ring
        _ ≤ (1 / ε ^ 2) * (1 / ((1 / 18 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = K / (Real.log (n : ℝ)) ^ 2 := by dsimp [K]; rw [hneg2]; ring
    simp only [NNReal.coe_one]
    refine hcheb.trans ?_
    rw [hQ_var]
    calc Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff 2 α (κ n) k ω) ^ 2; P n] /
          σ2 n ^ 2 / ε ^ 2
        = (1 / σ2 n ^ 2 / ε ^ 2) *
            Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff 2 α (κ n) k ω) ^ 2; P n] := by
          ring
      _ ≤ (K / (Real.log (n : ℝ)) ^ 2) *
            Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (m n), (martingaleDiff 2 α (κ n) k ω) ^ 2; P n] :=
          mul_le_mul_of_nonneg_right hσ_inv (variance_nonneg _ _)
      _ = K * (Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)),
              (martingaleDiff 2 α (κ n) k ω) ^ 2; expResampleMeasure n] /
            (Real.log (n : ℝ)) ^ 2) := by dsimp only [m, P]; ring
  have hmcleish := tendstoInDistribution_sum_Icc_one_of_optionalQuadVar
    hΔ_meas hΔ_mem hΔ_cond hmax_sq hmax_prob hV_prob hZ
  have hmeas_bulk : ∀ n, Measurable (bulkCost (n := n) 2 α (κ n)) := fun n ↦ by
    rw [show bulkCost (n := n) 2 α (κ n) = fun ω ↦
        ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)), weibullMatchedCost 2 k ω
      from funext (bulkCost_def 2 α (κ n))]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost 2 k
  refine ⟨fun n ↦ (((hmeas_bulk n).sub measurable_const).div_const (σ n)).aemeasurable,
    hZ.aemeasurable, hmcleish.tendsto.congr' ?_⟩
  filter_upwards [hσ_ev] with n ⟨hσ_pos, _⟩
  have hsum : (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω) = fun ω ↦
      (bulkCost (n := n) 2 α (κ n) ω - ∫ ω', bulkCost (n := n) 2 α (κ n) ω' ∂P n) / σ n := by
    ext ω; dsimp [Δ]
    simp only [hσ_pos, ite_true, ← Finset.sum_div, m, sum_martingaleDiff_eq, P]
  exact Subtype.ext (by dsimp only; rw [hsum])

/-- Canonical `gaussianReal 0 1` specialization of `tendstoInDistribution_bulkCost_two`
(**Theorem 5.3**, critical regime $d = 2$). -/
theorem tendstoInDistribution_bulkCost_gaussianReal_two {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_log_div : Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦
        (bulkCost (n := n) 2 α (κ n) ω -
            ∫ ω', bulkCost (n := n) 2 α (κ n) ω' ∂expResampleMeasure n) /
          Real.sqrt (Var[bulkCost (n := n) 2 α (κ n); expResampleMeasure n]))
      atTop (id : ℝ → ℝ) expResampleMeasure (gaussianReal 0 1) :=
  tendstoInDistribution_bulkCost_two hα0 hα hκ_log hκ_log_div (HasLaw.id (μ := gaussianReal 0 1))

end Papers.arxiv_2510_22701
