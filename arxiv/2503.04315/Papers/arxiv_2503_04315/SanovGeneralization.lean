module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2503_04315.Defs
public import Papers.arxiv_2503_04315.Discrepancies
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Sym.Card
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Covering Bounds, Sanov Concentration, and Generalization Certificates (`arXiv:2503.04315v1`)

This module formalizes the finite-sample concentration and generalization theory of
Liu–Wang–Zhu–Miao–Gao, *Provable Robust Overfitting Mitigation in Wasserstein Distributionally
Robust Optimization* (`arXiv:2503.04315v1`):

1. **Simplex covering bound**: $m_{\mathrm{LP}}(\mathcal{P}(\mathcal{Z}), r) \le
   (4 / r)^{m(\mathcal{Z}, r)}$ for $r \in (0, 1]$ on compact $\mathcal{Z}$, and
   $m_{\mathrm{LP}}(\mathcal{A}, \delta) \le (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$ for
   $\mathcal{A} \subseteq \mathcal{P}(\mathcal{Z})$ and $\delta \in (0, 2]$.
2. **Convex-ball Sanov inequality**: finite-sample exponential concentration on closed
   Lévy–Prokhorov balls via Donsker–Varadhan duality and noncompact–compact Sion minimax.
3. **Repaired Lemma 17, Theorems 3, 5, and 18**: ambiguity-set concentration, benign and
   adversarial generalization certificates, KL–LP shift swap (`kl_lp_shift_swap`), and
   distribution-shift certificates, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04315.coveringNumber_levyProkhorov_probabilityMeasure_le`,
  `Papers.arxiv_2503_04315.coveringNumber_subset_levyProkhorov_probabilityMeasure_le`
- `Papers.arxiv_2503_04315.prob_empiricalMeasure_mem_closedBall_le_of_lt`,
  `Papers.arxiv_2503_04315.prob_empiricalMeasure_mem_closedBall_le`
- `Papers.arxiv_2503_04315.sanov_ambiguity_concentration`,
  `Papers.arxiv_2503_04315.sanov_ambiguity_concentration_compl`
- `Papers.arxiv_2503_04315.generalization_certificate_ennreal`,
  `Papers.arxiv_2503_04315.generalization_certificate`
- `Papers.arxiv_2503_04315.kl_lp_shift_swap`,
  `Papers.arxiv_2503_04315.robust_shift_certificate_ennreal`,
  `Papers.arxiv_2503_04315.robust_shift_certificate`
- `Papers.arxiv_2503_04315.robustness_certificate_ennreal`,
  `Papers.arxiv_2503_04315.robustness_certificate`

## Source correspondence

- `main.tex:1121-1134`: `coveringNumber_levyProkhorov_probabilityMeasure_le`,
  `coveringNumber_subset_levyProkhorov_probabilityMeasure_le`,
  `prob_empiricalMeasure_mem_closedBall_le`.
- `main.tex:1101-1134`: `sanov_ambiguity_concentration`.
- `main.tex:299-307`, `1137-1153`: `generalization_certificate_ennreal`,
  `generalization_certificate`.
- `main.tex:347-356`, `1169-1204`: `robustness_certificate_ennreal`,
  `robustness_certificate`.
- `main.tex:1206-1222`: `kl_lp_shift_swap`,
  `robust_shift_certificate_ennreal`, `robust_shift_certificate`.

## Formalization Notes

See `README.md#formalization-notes` for the `4 / δ` vs `8 / δ` and `m(Z, δ)` vs `m(Z, δ / 2)`
covering-number discrepancy in Lemma 17 and Theorems 3, 5, and 18.
-/

public section

namespace Papers.arxiv_2503_04315

open MeasureTheory ProbabilityTheory InformationTheory Metric Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section SimplexCovering

private lemma coveringNumber_univ_ne_top {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    {r : ℝ≥0} (hr : 0 < r) : Metric.coveringNumber r (Set.univ : Set Z) ≠ ⊤ := by
  obtain ⟨C, -, hC_fin, hC_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hr.ne' (isCompact_univ (X := Z))
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hC_fin)
    (hC_cov.coveringNumber_le_encard (Set.subset_univ _))

private lemma exists_finset_largest_card {α : Type*} [Fintype α] (f : α → ℝ)
    {R : ℕ} (hR : R ≤ Fintype.card α) :
    ∃ U : Finset α, U.card = R ∧ ∀ i ∈ U, ∀ j ∉ U, f j ≤ f i := by
  classical
  induction R with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ R ih =>
    obtain ⟨U, hUc, hU⟩ := ih (Nat.le_of_succ_le hR)
    have hsdiff : (Finset.univ \ U).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]; omega)
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.univ \ U) f hsdiff
    have hj₀_not : j₀ ∉ U := (Finset.mem_sdiff.mp hj₀_mem).2
    refine ⟨insert j₀ U, by rw [Finset.card_insert_of_notMem hj₀_not, hUc], fun i hi j hj ↦ ?_⟩
    have hj_notU : j ∉ U := fun h ↦ hj (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hi with rfl | hiU
    · exact hj₀_max j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notU⟩)
    · exact hU i hiU j hj_notU

private lemma rounding_tv_bound {k : ℕ} (hk : 1 ≤ k) (M : ℕ) (hM : 1 ≤ M) (p : Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) :
    ∃ a : Fin k → ℕ, (∑ i, a i = M) ∧
      ∀ S : Finset (Fin k), ∑ i ∈ S, (p i - (a i : ℝ) / M) ≤ (k : ℝ) / (4 * M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let fl : Fin k → ℕ := fun i ↦ Nat.floor ((M : ℝ) * p i)
  let f : Fin k → ℝ := fun i ↦ (M : ℝ) * p i - (fl i : ℝ)
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ sub_nonneg.mpr (Nat.floor_le (mul_nonneg hM_pos.le (hp0 i)))
  have hf1 : ∀ i, f i < 1 := fun i ↦ sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hfl_sum_le : ∑ i, fl i ≤ M := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    exact (Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg hM_pos.le (hp0 i))).trans_eq
      (by rw [← Finset.mul_sum, hpsum, mul_one])
  let R : ℕ := M - ∑ i, fl i
  have hR_real : (R : ℝ) = ∑ i, f i := by
    rw [Nat.cast_sub hfl_sum_le, Nat.cast_sum]
    simp [f, Finset.sum_sub_distrib, ← Finset.mul_sum, hpsum]
  have hR_lt_k : R < k := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    exact_mod_cast (hR_real.trans_lt
      ((Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hf1 i).trans_eq (by simp)) : (R : ℝ) < k)
  obtain ⟨U, hU_card, hU_max⟩ := exists_finset_largest_card f (by simpa using hR_lt_k.le)
  classical
  let a : Fin k → ℕ := fun i ↦ if i ∈ U then fl i + 1 else fl i
  refine ⟨a, ?_, fun S ↦ ?_⟩
  · have hite : ∀ i : Fin k, a i = fl i + (if i ∈ U then 1 else 0) :=
      fun i ↦ by by_cases hi : i ∈ U <;> simp [a, hi]
    rw [Finset.sum_congr rfl (fun i _ ↦ hite i), Finset.sum_add_distrib,
      show ∑ i : Fin k, (if i ∈ U then (1 : ℕ) else 0) = U.card by simp, hU_card, add_comm,
      Nat.sub_add_cancel hfl_sum_le]
  · have hdiff_nonpos : ∀ i ∈ U, p i - (a i : ℝ) / M ≤ 0 := fun i hi ↦ by
      have h1 : (M : ℝ) * p i ≤ (fl i : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      rw [show (a i : ℝ) = (fl i : ℝ) + 1 by simp [a, hi], sub_nonpos, le_div_iff₀ hM_pos]
      linarith
    have hdiff_notin : ∀ i ∉ U, p i - (a i : ℝ) / M = f i / M := fun i hi ↦ by
      rw [show (a i : ℝ) = (fl i : ℝ) by simp [a, hi]]; dsimp only [f]; field_simp
    let Uc : Finset (Fin k) := Finset.univ \ U
    have hS_le : ∑ i ∈ S, (p i - (a i : ℝ) / M) ≤ ∑ i ∈ Uc, f i / M := by
      rw [← Finset.sum_inter_add_sum_sdiff S U]
      refine (add_le_add (Finset.sum_nonpos fun i hi ↦ hdiff_nonpos i (Finset.mem_inter.mp hi).2)
        (Finset.sum_le_sum fun i hi ↦ (hdiff_notin i (Finset.mem_sdiff.mp hi).2).le)).trans ?_
      rw [zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩)
        (fun i _ _ ↦ div_nonneg (hf0 i) hM_pos.le)
    let T : ℝ := ∑ j ∈ Uc, f j
    have hT_eq : T = ∑ i ∈ U, (1 - f i) := by
      have hsplit : ∑ i : Fin k, f i = (∑ i ∈ U, f i) + T := by
        rw [← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
      rw [Finset.sum_sub_distrib, show ∑ _i ∈ U, (1 : ℝ) = R by simp [hU_card]]
      linarith [hR_real]
    have hT_le : T ≤ (k : ℝ) / 4 := by
      by_cases hR0 : R = 0
      · have hU0 : U = ∅ := Finset.card_eq_zero.mp (by rw [hU_card, hR0])
        rw [hT_eq, hU0, Finset.sum_empty]; positivity
      · have hcard_Uc : Uc.card = k - R := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
            Fintype.card_fin, hU_card]
        obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
          Finset.exists_max_image Uc f (Finset.card_pos.mp (by omega))
        have hT_ub1 : T ≤ ((k : ℝ) - (R : ℝ)) * f j₀ := (Finset.sum_le_sum fun j hj ↦
          hj₀_max j hj).trans_eq (by simp [hcard_Uc, Nat.cast_sub hR_lt_k.le])
        have hT_ub2 : T ≤ (R : ℝ) * (1 - f j₀) := hT_eq.trans_le
          ((Finset.sum_le_sum fun i hi ↦ sub_le_sub_left
            (hU_max i hi j₀ (Finset.mem_sdiff.mp hj₀_mem).2) 1).trans_eq
            (by simp [hU_card]; ring))
        have h1 := mul_le_mul_of_nonneg_left hT_ub1 (Nat.cast_nonneg R)
        have h2 := mul_le_mul_of_nonneg_left hT_ub2 (sub_nonneg.mpr (Nat.cast_le.mpr hR_lt_k.le))
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        nlinarith [sq_nonneg ((R : ℝ) - ((k : ℝ) - (R : ℝ)))]
    exact hS_le.trans_eq (Finset.sum_div _ _ _).symm |>.trans
      ((div_le_div_of_nonneg_right hT_le hM_pos.le).trans_eq (by ring))

private lemma card_natSimplex_le_choose (k M : ℕ) (hk : 1 ≤ k) :
    ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (M + 1)).filter
      fun a ↦ ∑ i, a i = M).card ≤ (M + k - 1).choose (k - 1) := by
  let G : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.range (M + 1)).filter fun a ↦ ∑ i, a i = M
  let φ : G → Sym (Fin k) M := fun a ↦ ⟨∑ i : Fin k, Multiset.replicate (a.1 i) i,
    by simp [Multiset.card_sum, (Finset.mem_filter.mp a.2).2]⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦ Subtype.ext <| funext fun i ↦ by
    have hc : ∀ c : Fin k → ℕ,
        Multiset.count i (∑ j : Fin k, Multiset.replicate (c j) j) = c i := fun c ↦ by
      rw [Multiset.count_sum']; simp only [Multiset.count_replicate]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
    have hcount' : Multiset.count i (∑ j : Fin k, Multiset.replicate (a.1 j) j) =
        Multiset.count i (∑ j : Fin k, Multiset.replicate (b.1 j) j) :=
      congrArg (fun s : Sym (Fin k) M ↦ Multiset.count i (s : Multiset (Fin k))) hab
    rwa [hc, hc] at hcount'
  have hcard : G.card ≤ Fintype.card (Sym (Fin k) M) := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  rwa [Sym.card_sym_eq_choose, Fintype.card_fin, add_comm k M,
    Nat.choose_symm_of_eq_add (by omega : M + k - 1 = M + (k - 1))] at hcard

private lemma choose_grid_le_pow {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {r : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hM_ub : (M : ℝ) < (k : ℝ) / (4 * (r : ℝ)) + 1) :
    ((M + k - 1).choose (k - 1) : ℝ) ≤ (4 / (r : ℝ)) ^ k := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr0
  have hr_le : (r : ℝ) ≤ 1 := hr1
  have hbinom : ((M + k - 1).choose (k - 1) : ℝ) * ((r : ℝ) / 2) ^ (k - 1) ≤
      (1 + (r : ℝ) / 2) ^ (M + k - 1) := by
    have hadd := add_pow ((r : ℝ) / 2) (1 : ℝ) (M + k - 1)
    rw [add_comm ((r : ℝ) / 2) 1] at hadd
    have hsingle := Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by omega : k - 1 ≤ M + k - 1)) :
      k - 1 ∈ Finset.range (M + k - 1 + 1)) (f := fun m ↦
        ((r : ℝ) / 2) ^ m * (1 : ℝ) ^ (M + k - 1 - m) * ((M + k - 1).choose m : ℝ))
    rw [one_pow, mul_one, mul_comm] at hsingle; exact hsingle.trans_eq hadd.symm
  have hexp58 : Real.exp (5 / 8 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 8 (by positivity) <| by
    rw [show Real.exp (5 / 8 : ℝ) ^ 8 = Real.exp 1 ^ 5 by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by omega)).trans
      (by norm_num)
  have h1le : 1 + (r : ℝ) / 2 ≤ Real.exp ((r : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((r : ℝ) / 2)]
  have hexp_bound : (1 + (r : ℝ) / 2) ^ (M + k - 1) ≤ Real.exp (5 / 8 : ℝ) ^ k := by
    refine (pow_le_pow_left₀ (by positivity) h1le _).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp,
      Nat.cast_sub (by omega : 1 ≤ M + k), Nat.cast_add, Nat.cast_one]
    have h1 : (M : ℝ) + (k : ℝ) - 1 ≤ (k : ℝ) / (4 * (r : ℝ)) + (k : ℝ) := by linarith
    have h2 : ((k : ℝ) / (4 * (r : ℝ)) + (k : ℝ)) * ((r : ℝ) / 2) =
        (k : ℝ) / 8 + (k : ℝ) * ((r : ℝ) / 2) := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (r : ℝ) / 2 ≤ 1 / 2) (Nat.cast_nonneg k)
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (r : ℝ) / 2)]
  have hk1 : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hk2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have h_id : Real.exp (5 / 8 : ℝ) ^ k / ((r : ℝ) / 2) ^ (k - 1) =
      ((r : ℝ) / 2) * (2 * Real.exp (5 / 8 : ℝ) / (r : ℝ)) ^ k := by
    rw [div_pow, div_pow, mul_pow, hk1, hk2]; field_simp
  have hr2_le : (r : ℝ) / 2 ≤ 1 / 2 := by linarith
  have h2exp_le : 2 * Real.exp (5 / 8 : ℝ) ≤ 4 := by linarith
  have hpow_nn : (0 : ℝ) ≤ (4 / (r : ℝ)) ^ k := by positivity
  exact ((le_div_iff₀ (by positivity)).mpr (hbinom.trans hexp_bound)).trans_eq h_id |>.trans
    ((mul_le_mul hr2_le (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right h2exp_le hr_pos.le) k) (by positivity) (by positivity)).trans
      (by linarith))

private noncomputable def gridProbMeasure {Z : Type*} [MeasurableSpace Z] {k : ℕ}
    (z : Fin k → Z) (M : ℕ) (hM : 1 ≤ M) (a : Fin k → ℕ) (ha : ∑ i, a i = M) :
    ProbabilityMeasure Z :=
  ⟨∑ i : Fin k, (((a i : ℝ≥0) / (M : ℝ≥0) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (z i), ⟨by
    have hM0 : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ENNReal.coe_div hM0, ENNReal.coe_natCast]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, show (∑ i : Fin k, ((a i : ℕ) : ℝ≥0∞)) = M by exact_mod_cast ha,
      ← div_eq_mul_inv, ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top M)]⟩⟩

private lemma levyProkhorovEDist_le_of_partition_cover {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {k : ℕ} (hk : 1 ≤ k) (z : Fin k → Z)
    {r : ℝ≥0} (E : Fin k → Set Z) (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j)) (hE_cover : (⋃ i, E i) = Set.univ)
    (hE_sub : ∀ i, E i ⊆ Metric.closedBall (z i) r) (M : ℕ) (hM : 1 ≤ M)
    (hMr : (k : ℝ) / (4 * M) ≤ (r : ℝ)) (μ : ProbabilityMeasure Z) :
    ∃ a : Fin k → ℕ, ∃ ha : ∑ i, a i = M,
      levyProkhorovEDist μ.toMeasure (gridProbMeasure z M hM a ha).toMeasure ≤ r := by
  have hpsum : ∑ i : Fin k, (μ : Measure Z).real (E i) = 1 := by
    have hsum := measure_iUnion (μ := (μ : Measure Z)) hE_disj hE_meas
    rw [hE_cover, measure_univ] at hsum
    have hreal := congrArg ENNReal.toReal hsum.symm
    rw [ENNReal.toReal_one, tsum_fintype, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      at hreal
    simpa only [measureReal_def] using hreal
  obtain ⟨a, ha, ha_tv⟩ := rounding_tv_bound hk M hM (fun i ↦ (μ : Measure Z).real (E i))
    (fun _ ↦ measureReal_nonneg) hpsum
  refine ⟨a, ha, levyProkhorovEDist_le_of_forall_le _ _ (r : ℝ≥0∞) fun ε B hε hε_top hB ↦ ?_⟩
  have hε_real : (r : ℝ) < ε.toReal := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_strict_mono hε_top.ne hε
  classical
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (B ∩ E i).Nonempty
  have hμB_real : (μ : Measure Z).real B ≤ ∑ i ∈ I, (μ : Measure Z).real (E i) := by
    have hmeas_sum : (μ : Measure Z) B = ∑ i : Fin k, (μ : Measure Z) (B ∩ E i) := by
      conv_lhs => rw [show B = ⋃ i : Fin k, B ∩ E i by
        rw [← Set.inter_iUnion, hE_cover, Set.inter_univ]]
      rw [measure_iUnion (fun i j hij ↦ (hE_disj hij).mono inter_subset_right inter_subset_right)
        (fun i ↦ hB.inter (hE_meas i)), tsum_fintype]
    simp only [measureReal_def, hmeas_sum, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm.trans_le
      (Finset.sum_le_sum fun i _ ↦ measureReal_mono inter_subset_right)
    simp [Set.not_nonempty_iff_eq_empty.mp (by simpa [I] using hi)]
  have htv : ∑ i ∈ I, (μ : Measure Z).real (E i) ≤ (∑ i ∈ I, (a i : ℝ) / M) + (r : ℝ) := by
    have h1 := (ha_tv I).trans hMr; rw [Finset.sum_sub_distrib] at h1; linarith
  have hzi : ∀ i ∈ I, z i ∈ Metric.thickening ε.toReal B := fun i hi ↦ by
    obtain ⟨x, hxB, hxE⟩ := (Finset.mem_filter.mp hi).2
    exact Metric.mem_thickening_iff.mpr ⟨x, hxB,
      (dist_comm (z i) x ▸ (Metric.mem_closedBall.mp (hE_sub i hxE))).trans_lt hε_real⟩
  let ν := gridProbMeasure z M hM a ha
  have hM0 : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hν_ge : ENNReal.ofReal (∑ i ∈ I, (a i : ℝ) / M) ≤
      (ν : Measure Z) (Metric.thickening ε.toReal B) := by
    have hν_sum : (ν : Measure Z) (Metric.thickening ε.toReal B) = ∑ i : Fin k,
        (((a i : ℝ≥0) / (M : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
          Measure.dirac (z i) (Metric.thickening ε.toReal B) := by
      dsimp only [ν, gridProbMeasure]
      simp only [ProbabilityMeasure.coe_mk, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [hν_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ I))
    rw [Measure.dirac_apply' _ Metric.isOpen_thickening.measurableSet,
      Set.indicator_of_mem (hzi i hi), Pi.one_apply, mul_one, ENNReal.coe_div hM0,
      ENNReal.coe_natCast, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hM),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]; rfl
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure Z) B), ← measureReal_def]
  exact (ENNReal.ofReal_le_ofReal (hμB_real.trans htv)).trans
    (ENNReal.ofReal_add_le.trans (by
      rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hν_ge hε.le))

private lemma coveringNumber_toNat_le_of_ennreal {α : Type*} [PseudoEMetricSpace α]
    {r : ℝ≥0} {s : Set α} {c : ℝ≥0} {k : ℕ}
    (he : (Metric.coveringNumber r s : ℝ≥0∞) ≤ (c / (r : ℝ≥0∞)) ^ k) (hr0 : 0 < r) :
    Metric.coveringNumber r s ≠ ⊤ ∧
      ((Metric.coveringNumber r s).toNat : ℝ) ≤ (c / (r : ℝ)) ^ k := by
  have hrhs_ne_top : (c / (r : ℝ≥0∞)) ^ k ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr hr0.ne'))
  have hne_top : Metric.coveringNumber r s ≠ ⊤ :=
    ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top hrhs_ne_top he)
  refine ⟨hne_top, ?_⟩
  have he' := ENNReal.toReal_mono hrhs_ne_top he
  conv_lhs at he' => rw [← ENat.natCast_toNat hne_top, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rwa [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal] at he'

/-- **Simplex covering bound (extended nonnegative reals)**: on a nonempty compact Borel metric
space $\mathcal{Z}$, for any radius $0 < r \le 1$, the Lévy–Prokhorov internal covering number
of $\mathcal{P}(\mathcal{Z})$ is bounded by $(4 / r)^{m(\mathcal{Z}, r)}$. -/
theorem coveringNumber_levyProkhorov_probabilityMeasure_le_ennreal {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {r : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (Metric.coveringNumber r
        (Set.univ : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z))) : ℝ≥0∞) ≤
      (4 / (r : ℝ≥0∞)) ^ (Metric.coveringNumber r (Set.univ : Set Z)).toNat := by
  have hcovZ_top := coveringNumber_univ_ne_top (Z := Z) hr0
  let k : ℕ := (Metric.coveringNumber r (Set.univ : Set Z)).toNat
  have hk : 1 ≤ k :=
    ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne' hcovZ_top
  obtain ⟨C, -, hC_fin, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcovZ_top
  have hC_card_eq : hC_fin.toFinset.card = k := by
    have h1 : (hC_fin.toFinset.card : ℕ∞) = Metric.coveringNumber r (Set.univ : Set Z) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hC_fin.coe_toFinset, hC_card]
    simpa only [ENat.toNat_natCast] using congrArg ENat.toNat h1
  let e : Fin k ≃ hC_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by simpa using hC_card_eq)).symm
  let z : Fin k → Z := fun i ↦ (e i).1
  have hz_cover : ∀ x : Z, ∃ i : Fin k, x ∈ Metric.closedBall (z i) r := fun x ↦ by
    obtain ⟨c, hcC, hcx⟩ := hC_cov (Set.mem_univ x)
    refine ⟨e.symm ⟨c, hC_fin.mem_toFinset.mpr hcC⟩, ?_⟩
    dsimp only [z]; rw [Metric.mem_closedBall, dist_edist, Equiv.apply_symm_apply]
    exact ENNReal.toReal_le_of_le_ofReal hr0.le (by simpa using hcx)
  let B : Fin k → Set Z := fun i ↦ Metric.closedBall (z i) r
  let E : Fin k → Set Z := fun i ↦ B i \ ⋃ (j : Fin k) (_ : j < i), B j
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    Metric.isClosed_closedBall.measurableSet.diff (MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hE_cover : (⋃ i, E i) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    classical
    have hex : ∃ n : ℕ, ∃ hn : n < k, x ∈ B ⟨n, hn⟩ := by
      obtain ⟨i, hi⟩ := hz_cover x; exact ⟨i.1, i.2, hi⟩
    let n₀ := Nat.find hex; have hn₀ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨n₀, hn₀.1⟩, hn₀.2, fun hx_prev ↦ ?_⟩
    obtain ⟨j, hj_lt, hjB⟩ := Set.mem_iUnion₂.mp hx_prev
    exact Nat.find_min hex hj_lt ⟨j.2, hjB⟩
  let M : ℕ := Nat.ceil ((k : ℝ) / (4 * (r : ℝ)))
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr0
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hMr : (k : ℝ) / (4 * M) ≤ (r : ℝ) := by
    have hceil : (k : ℝ) / (4 * (r : ℝ)) ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at hceil ⊢; linarith
  have hM_ub : (M : ℝ) < (k : ℝ) / (4 * (r : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  classical
  let G_nat : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.range (M + 1)).filter fun a ↦ ∑ i, a i = M
  let G : Finset (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) :=
    G_nat.attach.image fun a ↦ MeasureTheory.LevyProkhorov.ofMeasure
      (gridProbMeasure z M hM a.1 (by
        have ha := a.2; dsimp only [G_nat] at ha; exact (Finset.mem_filter.mp ha).2))
  have hG_cover : Metric.IsCover r
      (Set.univ : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z))) (G : Set _) := by
    intro μ _
    obtain ⟨a, ha, hlp⟩ := levyProkhorovEDist_le_of_partition_cover hk z E hE_meas hE_disj
      hE_cover (fun _ ↦ Set.sdiff_subset) M hM hMr μ.toMeasure
    have ha_mem : a ∈ G_nat := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [← ha] using Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))),
      ha⟩
    exact ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, rfl⟩),
      hlp⟩
  have hG_card : (G.card : ℝ) ≤ (4 / (r : ℝ)) ^ k :=
    (by exact_mod_cast (Finset.card_image_le.trans_eq Finset.card_attach) :
        (G.card : ℝ) ≤ G_nat.card).trans
      ((by exact_mod_cast card_natSimplex_le_choose k M hk :
          (G_nat.card : ℝ) ≤ (M + k - 1).choose (k - 1)).trans
        (choose_grid_le_pow hk hM hr0 hr1 hM_ub))
  refine ((ENat.toENNReal_le.mpr (hG_cover.coveringNumber_le_encard (Set.subset_univ _))).trans_eq
    (by simp)).trans ((ENNReal.ofReal_le_ofReal hG_card).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hr_pos,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

/-- **Simplex covering bound (finiteness and real-valued bound)**: on a nonempty compact Borel
metric space $\mathcal{Z}$, for any radius $0 < r \le 1$, the Lévy–Prokhorov internal covering
number of $\mathcal{P}(\mathcal{Z})$ is finite and satisfies
$m_{\mathrm{LP}}(\mathcal{P}(\mathcal{Z}), r) \le (4 / r)^{m(\mathcal{Z}, r)}$. -/
theorem coveringNumber_levyProkhorov_probabilityMeasure_le {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {r : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Metric.coveringNumber r
        (Set.univ : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z))) ≠ ⊤ ∧
      ((Metric.coveringNumber r
          (Set.univ : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)))).toNat : ℝ) ≤
        (4 / (r : ℝ)) ^ (Metric.coveringNumber r (Set.univ : Set Z)).toNat := by
  simpa using coveringNumber_toNat_le_of_ennreal
    (coveringNumber_levyProkhorov_probabilityMeasure_le_ennreal hr0 hr1) hr0

/-- **Subset Lévy–Prokhorov covering bound (extended nonnegative reals)**: for any subset
$\mathcal{A} \subseteq \mathcal{P}(\mathcal{Z})$ and $0 < \delta \le 2$,
$m_{\mathrm{LP}}(\mathcal{A}, \delta) \le (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$. -/
theorem coveringNumber_subset_levyProkhorov_probabilityMeasure_le_ennreal {Z : Type*}
    [MetricSpace Z] [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {δ : ℝ≥0}
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (A : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z))) :
    (Metric.coveringNumber δ A : ℝ≥0∞) ≤
      (8 / (δ : ℝ≥0∞)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat := by
  have hr1 : δ / 2 ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; have : (δ : ℝ) ≤ 2 := hδ2; linarith
  have h8 : (4 : ℝ≥0∞) / ((δ / 2 : ℝ≥0) : ℝ≥0∞) = 8 / (δ : ℝ≥0∞) := by
    have h4' := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by field_simp; ring : (4 : ℝ≥0) / (δ / 2) = 8 / δ)
    rwa [ENNReal.coe_div (half_pos hδ0).ne', ENNReal.coe_div hδ0.ne',
      ENNReal.coe_ofNat, ENNReal.coe_ofNat] at h4'
  refine (ENat.toENNReal_le.mpr
    (Metric.coveringNumber_subset_le (Set.subset_univ A) (ε := δ))).trans ?_
  exact (coveringNumber_levyProkhorov_probabilityMeasure_le_ennreal (Z := Z) (half_pos hδ0)
    hr1).trans_eq (by rw [h8])

/-- **Subset Lévy–Prokhorov covering bound (real-valued)**: for any subset
$\mathcal{A} \subseteq \mathcal{P}(\mathcal{Z})$ and $0 < \delta \le 2$,
$m_{\mathrm{LP}}(\mathcal{A}, \delta) < \infty$ and
$m_{\mathrm{LP}}(\mathcal{A}, \delta) \le (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$. -/
theorem coveringNumber_subset_levyProkhorov_probabilityMeasure_le {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {δ : ℝ≥0}
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (A : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z))) :
    Metric.coveringNumber δ A ≠ ⊤ ∧
      ((Metric.coveringNumber δ A).toNat : ℝ) ≤
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat := by
  simpa using coveringNumber_toNat_le_of_ennreal
    (coveringNumber_subset_levyProkhorov_probabilityMeasure_le_ennreal hδ0 hδ2 A) hδ0

end SimplexCovering

section SanovConcentration

private noncomputable def logMgf {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    (D : ProbabilityMeasure Z) (f : Z →ᵇ ℝ) : ℝ :=
  Real.log (∫ z, Real.exp (f z) ∂(D : Measure Z))

private lemma integrable_exp_bcf {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] (D : ProbabilityMeasure Z) (f : Z →ᵇ ℝ) :
    Integrable (fun z ↦ Real.exp (f z)) (D : Measure Z) :=
  Integrable.of_mem_Icc 0 (Real.exp ‖f‖) f.continuous.measurable.exp.aemeasurable
    (.of_forall fun z ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm z)))⟩)

private lemma integral_exp_bcf_pos {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] (D : ProbabilityMeasure Z) (f : Z →ᵇ ℝ) :
    0 < ∫ z, Real.exp (f z) ∂(D : Measure Z) :=
  MeasureTheory.integral_exp_pos (integrable_exp_bcf D f)

private lemma lipschitz_logMgf {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] (D : ProbabilityMeasure Z) :
    LipschitzWith 1 (logMgf D) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  have hle : ∀ u v : Z →ᵇ ℝ, logMgf D u - logMgf D v ≤ dist u v := fun u v ↦ by
    have hpt : ∀ z : Z, Real.exp (u z) ≤ Real.exp (dist u v) * Real.exp (v z) := fun z ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsub : u z - v z ≤ dist u v := (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le
          ((u - v).norm_coe_le_norm z |>.trans_eq (dist_eq_norm u v).symm))
      linarith
    have hint := (integral_mono (integrable_exp_bcf D u) ((integrable_exp_bcf D v).const_mul _)
      hpt).trans_eq (integral_const_mul _ _)
    have hlog := Real.log_le_log (integral_exp_bcf_pos D u) hint
    rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_bcf_pos D v).ne', Real.log_exp] at hlog
    dsimp only [logMgf]; linarith
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  exact ⟨hle f g, dist_comm f g ▸ hle g f⟩

private lemma convexOn_logMgf {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] (D : ProbabilityMeasure Z) :
    ConvexOn ℝ Set.univ (logMgf D) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  set A := ∫ z, Real.exp (f z) ∂(D : Measure Z)
  set B := ∫ z, Real.exp (g z) ∂(D : Measure Z)
  have hA : 0 < A := integral_exp_bcf_pos D f
  have hB : 0 < B := integral_exp_bcf_pos D g
  have hpt : ∀ z : Z, Real.exp ((a • f + b • g) z) / (A ^ a * B ^ b) ≤
      a * (Real.exp (f z) / A) + b * (Real.exp (g z) / B) := fun z ↦ by
    have hpow : Real.exp ((a • f + b • g) z) / (A ^ a * B ^ b) =
        (Real.exp (f z) / A) ^ a * (Real.exp (g z) / B) ^ b := by
      rw [Real.div_rpow (Real.exp_pos _).le hA.le, Real.div_rpow (Real.exp_pos _).le hB.le,
        ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
      simp [mul_comm a (f z), mul_comm b (g z)]
    rw [hpow]
    exact Real.geom_mean_le_arith_mean2_weighted ha hb (div_nonneg (Real.exp_pos _).le hA.le)
      (div_nonneg (Real.exp_pos _).le hB.le) hab
  have hf_int := (integrable_exp_bcf D f).div_const A |>.const_mul a
  have hg_int := (integrable_exp_bcf D g).div_const B |>.const_mul b
  have h1 := integral_mono ((integrable_exp_bcf D (a • f + b • g)).div_const _)
    (hf_int.add hg_int) hpt
  rw [integral_div] at h1
  have hrhs : (∫ z, (a * (Real.exp (f z) / A) + b * (Real.exp (g z) / B)) ∂(D : Measure Z)) =
      1 := by
    rw [integral_add hf_int hg_int, integral_const_mul, integral_const_mul, integral_div,
      integral_div, div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab]
  have hlog := Real.log_le_log (integral_exp_bcf_pos D (a • f + b • g))
    ((div_le_one (mul_pos (Real.rpow_pos_of_pos hA a) (Real.rpow_pos_of_pos hB b))).mp
      (h1.trans_eq hrhs))
  rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
    Real.log_rpow hA, Real.log_rpow hB] at hlog
  simpa only [logMgf, smul_eq_mul] using hlog

private lemma isCompact_preimage_closedBall_probabilityMeasure {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ₀ : MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) (δ : ℝ≥0) :
    IsCompact (MeasureTheory.LevyProkhorov.ofMeasure ⁻¹' Metric.closedBall μ₀ (δ : ℝ)) :=
  (Metric.isClosed_closedBall.preimage
    MeasureTheory.LevyProkhorov.continuous_ofMeasure_probabilityMeasure).isCompact

private lemma convex_toMeasure_preimage_closedBall {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ₀ : MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) (δ : ℝ≥0) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Z → Measure Z) ''
      (MeasureTheory.LevyProkhorov.ofMeasure ⁻¹' Metric.closedBall μ₀ (δ : ℝ))) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • (μ₁ : Measure Z) + b • (μ₂ : Measure Z)) := ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ,
      mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  let ν : ProbabilityMeasure Z := ⟨a • (μ₁ : Measure Z) + b • (μ₂ : Measure Z), hprob⟩
  refine ⟨ν, ?_, rfl⟩
  change dist (MeasureTheory.LevyProkhorov.ofMeasure ν) μ₀ ≤ (δ : ℝ)
  rw [MeasureTheory.LevyProkhorov.dist_probabilityMeasure_def]
  refine MeasureTheory.levyProkhorovDist_le_of_forall_le ν.toMeasure μ₀.toMeasure.toMeasure
    δ.coe_nonneg fun ε B hε hB ↦ ?_
  have hε_pos : 0 < ε := lt_of_le_of_lt δ.coe_nonneg hε
  have hlt_lp : ∀ μ : ProbabilityMeasure Z,
      MeasureTheory.LevyProkhorov.ofMeasure μ ∈ Metric.closedBall μ₀ (δ : ℝ) →
        levyProkhorovEDist μ.toMeasure μ₀.toMeasure.toMeasure < ENNReal.ofReal ε := fun μ hμ ↦ by
    have hlt_real : levyProkhorovDist μ.toMeasure μ₀.toMeasure.toMeasure < ε :=
      (hμ : levyProkhorovDist μ.toMeasure μ₀.toMeasure.toMeasure ≤ (δ : ℝ)).trans_lt hε
    rw [levyProkhorovDist] at hlt_real
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr hlt_real |>.trans_eq'
      (ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _))
  have h1 := left_measure_le_of_levyProkhorovEDist_lt (hlt_lp μ₁ hμ₁) hB
  have h2 := left_measure_le_of_levyProkhorovEDist_lt (hlt_lp μ₂ hμ₂) hB
  rw [ENNReal.toReal_ofReal hε_pos.le] at h1 h2
  rw [show ν.toMeasure B = (a : ℝ≥0∞) * μ₁.toMeasure B + (b : ℝ≥0∞) * μ₂.toMeasure B by simp [ν]]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
  rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

private lemma exists_bcf_forall_lt_of_forall_lt_klDiv {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (D : ProbabilityMeasure Z)
    (μ₀ : MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) (δ : ℝ≥0) {r : ℝ}
    (hr : ∀ ν : ProbabilityMeasure Z,
      MeasureTheory.LevyProkhorov.ofMeasure ν ∈ Metric.closedBall μ₀ (δ : ℝ) →
        ENNReal.ofReal r < klDiv ν.toMeasure D.toMeasure) :
    ∃ fStar : Z →ᵇ ℝ, ∀ ν : ProbabilityMeasure Z,
      MeasureTheory.LevyProkhorov.ofMeasure ν ∈ Metric.closedBall μ₀ (δ : ℝ) →
        r < ν.toWeakDualBCF fStar - logMgf D fStar := by
  rcases lt_or_ge r 0 with hr_neg | _
  · exact ⟨0, fun ν _ ↦ by simpa [logMgf] using hr_neg⟩
  let K : Set (ProbabilityMeasure Z) :=
    MeasureTheory.LevyProkhorov.ofMeasure ⁻¹' Metric.closedBall μ₀ (δ : ℝ)
  have hK_ne : K.Nonempty := ⟨μ₀.toMeasure, by simp [K]⟩
  let Y : Set (WeakDual ℝ (Z →ᵇ ℝ)) := ProbabilityMeasure.toWeakDualBCF '' K
  have hY_conv : Convex ℝ Y :=
    convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_preimage_closedBall μ₀ δ)
  let M : (Z →ᵇ ℝ) → WeakDual ℝ (Z →ᵇ ℝ) → ℝ := fun f ℓ ↦ logMgf D f - ℓ f
  have hM_lsc : ∀ ℓ ∈ Y, LowerSemicontinuousOn (fun f ↦ M f ℓ) Set.univ := fun ℓ _ ↦
    ((lipschitz_logMgf D).continuous.sub (WeakDual.toStrongDual ℓ).continuous)
      |>.continuousOn.lowerSemicontinuousOn
  have hM_qconv : ∀ ℓ ∈ Y, QuasiconvexOn ℝ Set.univ (fun f ↦ M f ℓ) := fun ℓ _ ↦ by
    refine ConvexOn.quasiconvexOn ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
    have hcv := (convexOn_logMgf D).2 (Set.mem_univ f) (Set.mem_univ g) ha hb hab
    have hlin : ℓ (a • f + b • g) = a * ℓ f + b * ℓ g := by
      simp only [← WeakDual.toStrongDual_apply, map_add, map_smul, smul_eq_mul]
    simp only [M, smul_eq_mul] at hcv ⊢; rw [hlin]; linarith
  have hM_usc : ∀ f ∈ (Set.univ : Set (Z →ᵇ ℝ)), UpperSemicontinuousOn (fun ℓ ↦ M f ℓ) Y :=
    fun f _ ↦ (continuous_const.sub (WeakDual.eval_continuous f)).continuousOn
      |>.upperSemicontinuousOn
  have hM_qconc : ∀ f ∈ (Set.univ : Set (Z →ᵇ ℝ)), QuasiconcaveOn ℝ Y (fun ℓ ↦ M f ℓ) :=
    fun f _ ↦ ConcaveOn.quasiconcaveOn ⟨hY_conv, fun ℓ₁ _ ℓ₂ _ a b ha hb hab ↦ by
      have heval : (a • ℓ₁ + b • ℓ₂) f = a * ℓ₁ f + b * ℓ₂ f := by
        change WeakDual.toStrongDual (a • ℓ₁ + b • ℓ₂) f = _
        simp [map_add, map_smul, smul_eq_mul]
      simp only [M, smul_eq_mul]
      exact ge_of_eq (by rw [heval]; linear_combination -(logMgf D f) * hab)⟩
  obtain ⟨ℓStar, ⟨νStar, hνStarK, rfl⟩, hminimax⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      (hK_ne.image _) hY_conv ((isCompact_preimage_closedBall_probabilityMeasure μ₀ δ).image
        continuous_toWeakDualBCF) hM_lsc hM_qconv hM_usc hM_qconc
  have hkl_lt : ENNReal.ofReal r < klDiv νStar.toMeasure D.toMeasure := hr νStar hνStarK
  rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp,
    lt_iSup_iff] at hkl_lt
  obtain ⟨f₀, hf₀⟩ := hkl_lt
  have hM_lt : M f₀ νStar.toWeakDualBCF < -r := by
    have hf₀_real : r < νStar.toWeakDualBCF f₀ - logMgf D f₀ := by
      by_contra hle; push Not at hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hf₀
    dsimp only [M]; linarith
  have hinf_lt : (⨅ f ∈ (Set.univ : Set (Z →ᵇ ℝ)), ⨆ ℓ ∈ Y, (M f ℓ : EReal)) < (-r : EReal) := by
    rw [← hminimax]
    exact lt_of_le_of_lt (iInf₂_le f₀ (Set.mem_univ f₀)) (EReal.coe_lt_coe_iff.mpr hM_lt)
  rw [iInf_lt_iff] at hinf_lt; obtain ⟨fStar, hfStar⟩ := hinf_lt
  rw [iInf_lt_iff] at hfStar; obtain ⟨-, hfStar⟩ := hfStar
  refine ⟨fStar, fun ν hν ↦ ?_⟩
  have hM_real : M fStar ν.toWeakDualBCF < -r := EReal.coe_lt_coe_iff.mp
    (lt_of_le_of_lt (le_iSup₂_of_le ν.toWeakDualBCF ⟨ν, hν, rfl⟩ le_rfl) hfStar)
  dsimp only [M] at hM_real; linarith

/-- **Convex-ball Sanov inequality (strict KL lower bound)**: for i.i.d. samples
$X_1, \dots, X_n$ with common law $\mathcal{D}$ on a compact Borel metric space $\mathcal{Z}$,
if $\mathrm{KL}(\nu \Vert \mathcal{D}) > r$ for every $\nu$ in the closed Lévy–Prokhorov ball
$B_{\mathrm{LP}}(\mu_0, \delta)$, then the probability that the empirical measure falls in
$B_{\mathrm{LP}}(\mu_0, \delta)$ is at most $\exp(-n r)$. -/
theorem prob_empiricalMeasure_mem_closedBall_le_of_lt {Z Ω : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    (μ₀ : MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) (δ : ℝ≥0) {r : ℝ}
    (hr : ∀ ν : ProbabilityMeasure Z,
      MeasureTheory.LevyProkhorov.ofMeasure ν ∈ Metric.closedBall μ₀ (δ : ℝ) →
        ENNReal.ofReal r < klDiv ν.toMeasure D.toMeasure) :
    P {ω | MeasureTheory.LevyProkhorov.ofMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)) ∈
        Metric.closedBall μ₀ (δ : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := by
  obtain ⟨fStar, hfStar⟩ := exists_bcf_forall_lt_of_forall_lt_klDiv D μ₀ δ hr
  let c : ℝ := logMgf D fStar
  let g : Z → ℝ := fun z ↦ Real.exp (fStar z - c)
  let G : Ω → ℝ := fun ω ↦ ∏ i : Fin n, g (X i ω)
  have hg_meas : Measurable g := (by fun_prop : Continuous g).measurable
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦ (Real.exp_pos _).le
  have hg_ub : ∀ z, g z ≤ Real.exp (‖fStar‖ - c) := fun z ↦ Real.exp_le_exp.mpr
    (sub_le_sub_right ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (fStar.norm_coe_le_norm z))) c)
  have hG_int : Integrable G P := Integrable.of_mem_Icc 0 (Real.exp (‖fStar‖ - c) ^ n)
    (Finset.aemeasurable_fun_prod _ fun i _ ↦ hg_meas.comp_aemeasurable (hX_law i).aemeasurable)
    (.of_forall fun ω ↦ ⟨Finset.prod_nonneg fun i _ ↦ hg_nonneg _,
      (Finset.prod_le_prod₀ (fun i _ ↦ hg_nonneg (X i ω))
        (fun i _ ↦ hg_ub (X i ω))).trans_eq (by simp)⟩)
  have hg_map_int : ∀ i, Integrable g (P.map (X i)) := fun i ↦ by
    rw [(hX_law i).map_eq]
    exact Integrable.of_mem_Icc 0 (Real.exp (‖fStar‖ - c)) hg_meas.aemeasurable
      (.of_forall fun z ↦ ⟨hg_nonneg z, hg_ub z⟩)
  have hG_exp : ∫ ω, G ω ∂P = 1 := by
    have hprod : ∫ ω, G ω ∂P = ∏ i : Fin n, ∫ ω, g (X i ω) ∂P := by
      simpa only [Finset.prod_apply, Function.comp_apply] using
        hX_indep.integral_prod_comp (fun i ↦ (hX_law i).aemeasurable)
          (fun i ↦ (hg_map_int i).aestronglyMeasurable)
    have hfactor : ∀ i : Fin n, ∫ ω, g (X i ω) ∂P = 1 := fun i ↦ by
      rw [← integral_map (hX_law i).aemeasurable (hg_map_int i).aestronglyMeasurable,
        (hX_law i).map_eq]
      have hdiv : g = fun z ↦ Real.exp (fStar z) / ∫ w, Real.exp (fStar w) ∂D := by
        ext z; simp only [g, c, logMgf, Real.exp_sub, Real.exp_log (integral_exp_bcf_pos D fStar)]
      rw [hdiv, integral_div, div_self (integral_exp_bcf_pos D fStar).ne']
    rw [hprod]; simp [hfactor]
  let S : Set Ω := {ω | MeasureTheory.LevyProkhorov.ofMeasure
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)) ∈
    Metric.closedBall μ₀ (δ : ℝ)}
  have hS_sub : S ⊆ {ω | Real.exp ((n : ℝ) * r) ≤ G ω} := fun ω hω ↦ by
    let ν := TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)
    have hν : r < ν.toWeakDualBCF fStar - c := hfStar ν hω
    rw [ProbabilityMeasure.toWeakDualBCF_apply,
      TauCeti.Probability.integral_empiricalMeasureOfFintype fStar.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul] at hν
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hsum_gt : (n : ℝ) * r < ∑ i : Fin n, (fStar (X i ω) - c) := by
      have hm := mul_lt_mul_of_pos_left hν hn_pos
      have hcancel : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, fStar (X i ω) - c) =
          ∑ i : Fin n, (fStar (X i ω) - c) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith
    exact ((Real.exp_lt_exp.mpr hsum_gt).trans_eq (Real.exp_sum _ _)).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ Finset.prod_nonneg fun i _ ↦ hg_nonneg _) hG_int (Real.exp ((n : ℝ) * r))
  rw [hG_exp] at hmarkov
  have hS_real : P.real S ≤ Real.exp (-((n : ℝ) * r)) := by
    have hmono : Real.exp ((n : ℝ) * r) * P.real S ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hS_sub) (Real.exp_pos _).le).trans hmarkov
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmono
  rw [← ENNReal.ofReal_toReal (measure_ne_top P S), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hS_real

/-- **Convex-ball Sanov inequality**: for i.i.d. samples $X_1, \dots, X_n$ with common law
$\mathcal{D}$ on a compact Borel metric space $\mathcal{Z}$, if
$\mathrm{KL}(\nu \Vert \mathcal{D}) \ge r$ for every $\nu$ in the closed Lévy–Prokhorov ball
$B_{\mathrm{LP}}(\mu_0, \delta)$, then the probability that the empirical measure falls in
$B_{\mathrm{LP}}(\mu_0, \delta)$ is at most $\exp(-n r)$. -/
theorem prob_empiricalMeasure_mem_closedBall_le {Z Ω : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    (μ₀ : MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) (δ : ℝ≥0) {r : ℝ}
    (hr : ∀ ν : ProbabilityMeasure Z,
      MeasureTheory.LevyProkhorov.ofMeasure ν ∈ Metric.closedBall μ₀ (δ : ℝ) →
        ENNReal.ofReal r ≤ klDiv ν.toMeasure D.toMeasure) :
    P {ω | MeasureTheory.LevyProkhorov.ofMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)) ∈
        Metric.closedBall μ₀ (δ : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * r))) := by
  rcases le_or_gt r 0 with hr0 | hr_pos
  · exact (prob_le_one (μ := P)).trans (ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hr0))))
  · refine ge_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp <|
        Real.continuous_exp.tendsto _ |>.comp <| Tendsto.neg <| tendsto_const_nhds.mul <| by
          simpa only [sub_zero, one_div] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Eventually.of_forall fun m : ℕ ↦
        prob_empiricalMeasure_mem_closedBall_le_of_lt hX_indep hX_law μ₀ δ fun ν hν ↦
          ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (sub_lt_self r (by positivity))).trans_le
            (hr ν hν))

end SanovConcentration

section AmbiguityConcentration

/-- When the Wasserstein radius $\varepsilon$ is at least the diameter of $\mathcal{Z}$, the
ambiguity set contains the true distribution $\mathcal{D}$ deterministically, so failure has
probability zero. -/
theorem sanov_ambiguity_concentration_of_diam_le {Z Ω : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [NeZero n]
    {X : Fin n → Ω → Z} {D : ProbabilityMeasure Z} {p ε γ : ℝ≥0} (hp : 1 ≤ p)
    (hdiam : Metric.diam (Set.univ : Set Z) ≤ (ε : ℝ)) :
    P {ω | D ∉ ambiguitySet p ε γ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} = 0 := by
  rw [show {ω | D ∉ ambiguitySet p ε γ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} = ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
      mem_ambiguitySet_iff]
    exact ⟨D, (wassersteinEDist_le_diam p hp _ D).trans
      ((ENNReal.ofReal_le_ofReal hdiam).trans_eq ENNReal.ofReal_coe_nnreal), by simp⟩,
    measure_empty]

/-- **Repaired Lemma 17**: for i.i.d. samples $X_1, \dots, X_n$ from
$\mathcal{D}$ on a nonempty compact Borel metric space $\mathcal{Z}$, $p \ge 1$,
$\varepsilon > 0$, and $\gamma \ge 0$, setting
$\delta = (\varepsilon / (\mathrm{diam}(\mathcal{Z}) + 1))^p$,
$\mathbb{P}(\mathcal{D} \notin \mathcal{U}(\mathcal{D}_n)) \le
e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$. -/
theorem sanov_ambiguity_concentration {Z Ω : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε γ : ℝ≥0} (hp : 1 ≤ p) (hε : 0 < ε) :
    let δ : ℝ≥0 :=
      ⟨((ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    P {ω | D ∉ ambiguitySet p ε γ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} ≤
      ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) := by
  intro δ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiam1_pos : 0 < Metric.diam (Set.univ : Set Z) + 1 := by
    linarith [Metric.diam_nonneg (s := (Set.univ : Set Z))]
  have hδ0 : 0 < δ := by
    rw [← NNReal.coe_pos]; exact Real.rpow_pos_of_pos (div_pos hε hdiam1_pos) _
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hratio1 : 1 ≤ (ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1) := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (hδ1 : (1 : ℝ) ≤ (δ : ℝ))
        (Real.rpow_lt_one (div_nonneg ε.coe_nonneg hdiam1_pos.le) hlt hp_pos)
    have hdiam : Metric.diam (Set.univ : Set Z) ≤ (ε : ℝ) := by
      rw [le_div_iff₀ hdiam1_pos] at hratio1; linarith
    rw [sanov_ambiguity_concentration_of_diam_le hp hdiam]; exact bot_le
  · let A : Set (MeasureTheory.LevyProkhorov (ProbabilityMeasure Z)) :=
      {μ | D ∉ ambiguitySet p ε γ μ.toMeasure}
    obtain ⟨hcovA_top, hcovA_le⟩ :=
      coveringNumber_subset_levyProkhorov_probabilityMeasure_le (Z := Z) hδ0
        (hδ1.le.trans one_le_two) A
    obtain ⟨C, hCA, hC_fin, hC_cov, hC_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hcovA_top
    have hC_card_eq : (hC_fin.toFinset.card : ℝ) = ((Metric.coveringNumber δ A).toNat : ℝ) := by
      have h1 : (hC_fin.toFinset.card : ℕ∞) = Metric.coveringNumber δ A := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hC_fin.coe_toFinset, hC_card]
      have h2 := congrArg ENat.toNat h1; simp only [ENat.toNat_natCast] at h2; exact_mod_cast h2
    have hsub_union :
        {ω | D ∉ ambiguitySet p ε γ
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} ⊆
          ⋃ μ₀ ∈ hC_fin.toFinset, {ω | MeasureTheory.LevyProkhorov.ofMeasure
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)) ∈
            Metric.closedBall μ₀ (δ : ℝ)} := fun ω hω ↦ by
      obtain ⟨μ₀, hμ₀C, hdist⟩ := hC_cov hω
      refine Set.mem_iUnion₂.mpr ⟨μ₀, hC_fin.mem_toFinset.mpr hμ₀C, ?_⟩
      change dist _ μ₀ ≤ (δ : ℝ); rw [dist_edist]
      exact ENNReal.toReal_le_of_le_ofReal hδ0.le (by simpa using hdist)
    have hball_kl : ∀ μ₀ ∈ hC_fin.toFinset, ∀ ν : ProbabilityMeasure Z,
        MeasureTheory.LevyProkhorov.ofMeasure ν ∈ Metric.closedBall μ₀ (δ : ℝ) →
          ENNReal.ofReal (γ : ℝ) < klDiv ν.toMeasure D.toMeasure := by
      intro μ₀ hμ₀ ν hν_ball
      by_contra hle; push Not at hle
      have hkl : klDiv ν.toMeasure D.toMeasure ≤ γ := by
        simpa only [ENNReal.ofReal_coe_nnreal] using hle
      have hlp_edist : levyProkhorovEDist μ₀.toMeasure.toMeasure ν.toMeasure ≤ δ := by
        have hd : levyProkhorovDist ν.toMeasure μ₀.toMeasure.toMeasure ≤ (δ : ℝ) := hν_ball
        rw [levyProkhorovDist_comm, levyProkhorovDist] at hd
        have h1 := ENNReal.ofReal_le_ofReal hd
        rwa [ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _), ENNReal.ofReal_coe_nnreal]
          at h1
      have hval : (Metric.diam (Set.univ : Set Z) + 1) * (δ : ℝ) ^ (1 / (p : ℝ)) = (ε : ℝ) := by
        have hδ_coe : (δ : ℝ) =
            ((ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ) := rfl
        rw [hδ_coe, ← Real.rpow_mul (div_nonneg ε.coe_nonneg hdiam1_pos.le),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hdiam1_pos.ne']
      have hW_le :
          TauCeti.wassersteinEDist (p : ℝ≥0∞) μ₀.toMeasure.toMeasure ν.toMeasure ≤ ε := by
        have h1 : ENNReal.ofReal (Metric.diam (Set.univ : Set Z) + 1) *
            levyProkhorovEDist μ₀.toMeasure.toMeasure ν.toMeasure ^ (1 / (p : ℝ)) ≤
            ENNReal.ofReal (Metric.diam (Set.univ : Set Z) + 1) *
              (δ : ℝ≥0∞) ^ (1 / (p : ℝ)) := by gcongr
        refine (wassersteinEDist_le_diam_add_one_mul_levyProkhorovEDist_rpow p hp μ₀.toMeasure
          ν).trans (h1.trans_eq ?_)
        rw [← ENNReal.ofReal_coe_nnreal (p := δ),
          ENNReal.ofReal_rpow_of_nonneg δ.coe_nonneg (by positivity),
          ← ENNReal.ofReal_mul hdiam1_pos.le, hval, ENNReal.ofReal_coe_nnreal]
      exact (hCA (hC_fin.mem_toFinset.mp hμ₀)) (mem_ambiguitySet_iff.mpr ⟨ν, hW_le, hkl⟩)
    refine ((measure_mono hsub_union).trans (measure_biUnion_finset_le _ _)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ)))))
      fun μ₀ hμ₀ ↦ ?_).trans ?_
    · rw [mul_comm (γ : ℝ) (n : ℝ)]
      exact prob_empiricalMeasure_mem_closedBall_le_of_lt hX_indep hX_law μ₀ δ (hball_kl μ₀ hμ₀)
    · simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hC_card_eq, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hcovA_le (Real.exp_pos _).le

/-- **Repaired Lemma 17 (, high-probability form)**: the empirical ambiguity
set contains the true distribution $\mathcal{D}$ with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$. -/
theorem sanov_ambiguity_concentration_compl {Z Ω : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε γ : ℝ≥0} (hp : 1 ≤ p) (hε : 0 < ε) :
    let δ : ℝ≥0 :=
      ⟨((ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | D ∈ ambiguitySet p ε γ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} := by
  intro δ
  rw [tsub_le_iff_right]
  refine ((measure_univ (μ := P)).symm.trans_le ?_).trans
    (add_le_add le_rfl (sanov_ambiguity_concentration hX_indep hX_law hp hε (γ := γ)))
  rw [← Set.union_compl_self {ω | D ∈ ambiguitySet p ε γ
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))}]
  exact measure_union_le _ _

end AmbiguityConcentration

section GeneralizationAndRobustness

/-- **Repaired Theorem 3 (, extended-nonnegative form)**: for any parameter
space $\Theta$ and any nonnegative loss $L : \Theta \to \mathcal{Z} \to [0, \infty]$,
simultaneously for all $\theta \in \Theta$, $\mathbb{E}_{\mathcal{D}}[L(\theta, z)] \le
\mathcal{L}_{\varepsilon, \gamma}(L(\theta), \mathcal{D}_n)$ with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$, without Lipschitz or
boundedness assumptions on $L$. -/
theorem generalization_certificate_ennreal {Z Ω Θ : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε γ : ℝ≥0} (hp : 1 ≤ p) (hε : 0 < ε) (L : Θ → Z → ℝ≥0∞) :
    let δ : ℝ≥0 :=
      ⟨((ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ, ∫⁻ z, L θ z ∂D.toMeasure ≤
        srWdroELoss p ε γ (L θ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} :=
  (sanov_ambiguity_concentration_compl hX_indep hX_law hp hε (γ := γ)).trans
    (measure_mono fun _ hω _ ↦ lintegral_le_srWdroELoss hω)

/-- **Repaired Theorem 3 (, real-valued form)**: for any parameter space
$\Theta$ and real-valued loss $L : \Theta \to \mathcal{Z} \to \mathbb{R}$ whose ambiguity-set
expectations are bounded above, $\forall \theta \in \Theta$,
$\mathbb{E}_{\mathcal{D}}[L(\theta, z)] \le \mathcal{L}_{\varepsilon, \gamma}(L(\theta),
\mathcal{D}_n)$ holds with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$. -/
theorem generalization_certificate {Z Ω Θ : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε γ : ℝ≥0} (hp : 1 ≤ p) (hε : 0 < ε) {L : Θ → Z → ℝ}
    (hL_bdd : ∀ θ (μ₀ : ProbabilityMeasure Z),
      BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, L θ z ∂(μ : Measure Z)) ''
        ambiguitySet p ε γ μ₀)) :
    let δ : ℝ≥0 :=
      ⟨((ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ, ∫ z, L θ z ∂D.toMeasure ≤
        srWdroLoss p ε γ (L θ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} :=
  (sanov_ambiguity_concentration_compl hX_indep hX_law hp hε (γ := γ)).trans
    (measure_mono fun _ hω θ ↦ integral_le_srWdroLoss (hL_bdd θ _) hω)

/-- Specialization of `generalization_certificate` to uniformly bounded measurable losses. -/
theorem generalization_certificate_of_bdd_measurable {Z Ω Θ : Type*} [MetricSpace Z]
    [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε γ : ℝ≥0} (hp : 1 ≤ p) (hε : 0 < ε) {L : Θ → Z → ℝ}
    (hL_meas : ∀ θ, Measurable (L θ)) (hL_bdd : ∀ θ, ∃ M : ℝ, ∀ z, |L θ z| ≤ M) :
    let δ : ℝ≥0 :=
      ⟨((ε : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ, ∫ z, L θ z ∂D.toMeasure ≤
        srWdroLoss p ε γ (L θ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} := by
  refine generalization_certificate hX_indep hX_law hp hε fun θ _ ↦ ?_
  obtain ⟨M, hM⟩ := hL_bdd θ
  refine ⟨M, ?_⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (integral_mono (Integrable.of_bound (hL_meas θ).aestronglyMeasurable M (ae_of_all _ hM))
    (integrable_const M) fun z ↦ (le_abs_self _).trans (hM z)).trans_eq (by simp)

/-- **KL–LP shift swap (Bennouna–Van Parys Lemma C.3)**: if $\mathrm{LP}_{\varepsilon}(
\mathcal{D}, \mathcal{D}_{\mathrm{test}}) = 0$ and there exists $\mathcal{D}'$ with
$W_p(\mathcal{D}_n, \mathcal{D}') \le \sigma$ and $\mathrm{KL}(\mathcal{D}' \Vert \mathcal{D})
\le \gamma$, then $\mathcal{D}_{\mathrm{test}} \in \mathcal{U}_{\varepsilon + \sigma, \gamma}
(\mathcal{D}_n)$. -/
theorem kl_lp_shift_swap {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {p ε_shift σ γ : ℝ≥0} (hp : 1 ≤ p) {D_n D D_test D' : ProbabilityMeasure Z}
    (hW : TauCeti.wassersteinEDist (p : ℝ≥0∞) D_n.toMeasure D'.toMeasure ≤ σ)
    (hKL : klDiv D'.toMeasure D.toMeasure ≤ γ)
    (hLP : lpShiftDiscrepancy ε_shift D.toMeasure D_test.toMeasure = 0) :
    D_test ∈ ambiguitySet p (ε_shift + σ) γ D_n := by
  have : StandardBorelSpace Z := inferInstance
  have : Nonempty Z := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : D.toMeasure Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set Z), measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨π, hπ, hπ_ae⟩ :=
    (lpShiftDiscrepancy_eq_zero_iff_exists_coupling ε_shift D D_test).mp hLP
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let κ : Kernel Z Z := π.condKernel
  have hπ_dis : D.toMeasure ⊗ₘ κ = π := (by rw [hπ.fst_eq] : D.toMeasure ⊗ₘ κ = π.fst ⊗ₘ κ).trans
    (Measure.disintegrate π κ)
  have hκ_D : κ ∘ₘ D.toMeasure = D_test.toMeasure := by
    rw [← Measure.snd_compProd, hπ_dis, hπ.snd_eq]
  let D'' : ProbabilityMeasure Z := ⟨κ ∘ₘ D'.toMeasure, inferInstance⟩
  have hKL_D'' : klDiv D''.toMeasure D_test.toMeasure ≤ γ :=
    (show klDiv D''.toMeasure D_test.toMeasure = klDiv (κ ∘ₘ D'.toMeasure) (κ ∘ₘ D.toMeasure) by
      rw [hκ_D]; rfl).trans_le ((InformationTheory.klDiv_comp_right_le _ _ κ).trans hKL)
  have hD'D_ac : D'.toMeasure ≪ D.toMeasure :=
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hKL)).1
  let ρ : Measure (Z × Z) := D'.toMeasure ⊗ₘ κ
  have hρ_coup : TauCeti.IsCoupling ρ D'.toMeasure D''.toMeasure :=
    ⟨Measure.fst_compProd D'.toMeasure κ, Measure.snd_compProd D'.toMeasure κ⟩
  have hρ_ac : ρ ≪ π := hπ_dis ▸ Measure.AbsolutelyContinuous.compProd hD'D_ac
    (Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl)
  have hW_D'D'' : TauCeti.wassersteinEDist (p : ℝ≥0∞) D'.toMeasure D''.toMeasure ≤ ε_shift := by
    have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
    have hρ_ae : ∀ᵐ z ∂ρ, ‖edist z.1 z.2‖ₑ ≤ ‖(ε_shift : ℝ≥0∞)‖ₑ := by
      filter_upwards [hρ_ac hπ_ae] with z hz
      simpa only [eNorm_eq_self, edist_dist, ← ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal hz
    have : IsProbabilityMeasure ρ := hρ_coup.isProbabilityMeasure
    exact (TauCeti.wassersteinEDist_le hρ_coup (p : ℝ≥0∞)).trans
      ((eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable hρ_ae).trans_eq (by
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero ρ), eNorm_eq_self, measure_univ,
          ENNReal.one_rpow, mul_one]))
  have hp_ge1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  exact mem_ambiguitySet_iff.mpr ⟨D'',
    (TauCeti.wassersteinEDist_triangle measurable_edist hp_ge1 _ _ _).trans
      ((add_le_add hW hW_D'D'').trans_eq (by rw [add_comm, ENNReal.coe_add])), hKL_D''⟩

/-- **Repaired Theorem 18 (, extended-nonnegative form)**: under a
general test shift satisfying $\mathrm{LP}_{\varepsilon_{\mathrm{shift}}}(\mathcal{D},
\mathcal{D}_{\mathrm{test}}) = 0$, simultaneously for all $\theta \in \Theta$,
$\mathbb{E}_{\mathcal{D}_{\mathrm{test}}}[L(\theta, z)] \le
\mathcal{L}_{\varepsilon_{\mathrm{shift}} + \sigma, \gamma}(L(\theta), \mathcal{D}_n)$
holds with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$, where
$\delta = (\sigma / (\mathrm{diam}(\mathcal{Z}) + 1))^p$. -/
theorem robust_shift_certificate_ennreal {Z Ω Θ : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε_shift σ γ : ℝ≥0} (hp : 1 ≤ p) (hσ : 0 < σ)
    {D_test : ProbabilityMeasure Z}
    (hshift : lpShiftDiscrepancy ε_shift D.toMeasure D_test.toMeasure = 0)
    (L : Θ → Z → ℝ≥0∞) :
    let δ : ℝ≥0 :=
      ⟨((σ : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ, ∫⁻ z, L θ z ∂D_test.toMeasure ≤
        srWdroELoss p (ε_shift + σ) γ (L θ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} := by
  refine (sanov_ambiguity_concentration_compl hX_indep hX_law hp hσ (γ := γ)).trans
    (measure_mono fun ω hω θ ↦ ?_)
  obtain ⟨D', hW, hKL⟩ := mem_ambiguitySet_iff.mp hω
  exact lintegral_le_srWdroELoss (kl_lp_shift_swap hp hW hKL hshift)

/-- **Repaired Theorem 18 (, real-valued form)**: under a general
test shift satisfying $\mathrm{LP}_{\varepsilon_{\mathrm{shift}}}(\mathcal{D},
\mathcal{D}_{\mathrm{test}}) = 0$, simultaneously for all $\theta \in \Theta$,
$\mathbb{E}_{\mathcal{D}_{\mathrm{test}}}[L(\theta, z)] \le
\mathcal{L}_{\varepsilon_{\mathrm{shift}} + \sigma, \gamma}(L(\theta), \mathcal{D}_n)$
holds with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$. -/
theorem robust_shift_certificate {Z Ω Θ : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε_shift σ γ : ℝ≥0} (hp : 1 ≤ p) (hσ : 0 < σ)
    {D_test : ProbabilityMeasure Z}
    (hshift : lpShiftDiscrepancy ε_shift D.toMeasure D_test.toMeasure = 0)
    {L : Θ → Z → ℝ}
    (hL_bdd : ∀ θ (μ₀ : ProbabilityMeasure Z),
      BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, L θ z ∂(μ : Measure Z)) ''
        ambiguitySet p (ε_shift + σ) γ μ₀)) :
    let δ : ℝ≥0 :=
      ⟨((σ : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ, ∫ z, L θ z ∂D_test.toMeasure ≤
        srWdroLoss p (ε_shift + σ) γ (L θ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} := by
  refine (sanov_ambiguity_concentration_compl hX_indep hX_law hp hσ (γ := γ)).trans
    (measure_mono fun ω hω θ ↦ ?_)
  obtain ⟨D', hW, hKL⟩ := mem_ambiguitySet_iff.mp hω
  exact integral_le_srWdroLoss (hL_bdd θ _) (kl_lp_shift_swap hp hW hKL hshift)

private lemma upperHemicontinuous_closedBall {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (r : ℝ≥0) : UpperHemicontinuous (fun z : Z ↦ Metric.closedBall z (r : ℝ)) := by
  refine MeasureTheory.upperHemicontinuous_of_forall_seq_exists_subseq fun x u hu a ha ↦ ?_
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact fun n ↦ Set.mem_univ (a n)
  exact ⟨y, le_of_tendsto (hφ_lim.dist (hu.comp hφ_mono.tendsto_atTop))
    (Eventually.of_forall fun k ↦ ha (φ k)), φ, hφ_mono, hφ_lim⟩

private lemma exists_measurable_advSelector_pushforward {Z : Type*} [MetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (ε_adv : ℝ≥0)
    (D : ProbabilityMeasure Z) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f) :
    ∃ D_adv : ProbabilityMeasure Z,
      lpShiftDiscrepancy ε_adv D.toMeasure D_adv.toMeasure = 0 ∧
        ∃ M : Z → Z, Measurable M ∧ D_adv = D.map M ∧
          ∀ z, dist z (M z) ≤ (ε_adv : ℝ) ∧ advLoss ε_adv f z = f (M z) := by
  have hF : UpperSemicontinuous (Function.uncurry fun (_ : Z) z' ↦ f z') :=
    hf_usc.comp continuous_snd
  obtain ⟨M, hM_meas, hM_max, hM_mem, -⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
      (fun z ↦ ⟨z, Metric.mem_closedBall_self ε_adv.coe_nonneg⟩)
      (fun _ ↦ Metric.isClosed_closedBall.isCompact) (upperHemicontinuous_closedBall ε_adv) hF
  let D_adv : ProbabilityMeasure Z := D.map M
  let π : Measure (Z × Z) := D.toMeasure.map fun z ↦ (z, M z)
  have hg_meas : Measurable fun z : Z ↦ (z, M z) := measurable_id.prodMk hM_meas
  have hπ_coup : TauCeti.IsCoupling π D.toMeasure D_adv.toMeasure :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hg_meas]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hg_meas, ProbabilityMeasure.toMeasure_map]
        rfl⟩
  have hπ_ae : ∀ᵐ p ∂π, dist p.1 p.2 ≤ (ε_adv : ℝ) := by
    rw [ae_map_iff hg_meas.aemeasurable
      (isClosed_le continuous_dist continuous_const).measurableSet]
    exact ae_of_all _ fun z ↦ dist_comm z (M z) ▸ Metric.mem_closedBall.mp (hM_mem z)
  exact ⟨D_adv, (lpShiftDiscrepancy_eq_zero_iff_exists_coupling ε_adv D D_adv).mpr
      ⟨π, hπ_coup, hπ_ae⟩, M, hM_meas, rfl, fun z ↦ ⟨dist_comm z (M z) ▸
    Metric.mem_closedBall.mp (hM_mem z), advLoss_eq_of_isMaxOn (hM_mem z)
      (MeasureTheory.mem_argmaxCorrespondence_iff.mp (hM_max z)).2⟩⟩

/-- **Repaired Theorem 5 (, extended-nonnegative form)**: for any
parameter space $\Theta$ and upper semicontinuous loss
$L : \Theta \to \mathcal{Z} \to \mathbb{R}$, simultaneously for all $\theta \in \Theta$,
$\mathbb{E}_{\mathcal{D}}[\sup_{z' \in B(z; \varepsilon_{\mathrm{adv}})}
\max(L(\theta, z'), 0)] \le \mathcal{L}_{\varepsilon_{\mathrm{adv}} + \sigma, \gamma}
(\max(L(\theta), 0), \mathcal{D}_n)$ holds with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$, where
$\delta = (\sigma / (\mathrm{diam}(\mathcal{Z}) + 1))^p$. -/
theorem robustness_certificate_ennreal {Z Ω Θ : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε_adv σ γ : ℝ≥0} (hp : 1 ≤ p) (hσ : 0 < σ) {L : Θ → Z → ℝ}
    (hL_usc : ∀ θ, UpperSemicontinuous (L θ)) :
    let δ : ℝ≥0 :=
      ⟨((σ : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ,
        ∫⁻ z, advELoss ε_adv (fun w ↦ ENNReal.ofReal (L θ w)) z ∂D.toMeasure ≤
          srWdroELoss p (ε_adv + σ) γ (fun w ↦ ENNReal.ofReal (L θ w))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} := by
  refine (sanov_ambiguity_concentration_compl hX_indep hX_law hp hσ (γ := γ)).trans
    (measure_mono fun ω hω θ ↦ ?_)
  obtain ⟨D', hW, hKL⟩ := mem_ambiguitySet_iff.mp hω
  obtain ⟨D_adv, hlp, M, hM_meas, rfl, hM_spec⟩ :=
    exists_measurable_advSelector_pushforward ε_adv D (hL_usc θ)
  have hbdd : ∀ z : Z, BddAbove (L θ '' Metric.closedBall z (ε_adv : ℝ)) := fun z ↦
    ((hL_usc θ).upperSemicontinuousOn _).bddAbove_of_isCompact
      Metric.isClosed_closedBall.isCompact
  have hint_eq :
      ∫⁻ z, advELoss ε_adv (fun w ↦ ENNReal.ofReal (L θ w)) z ∂D.toMeasure =
        ∫⁻ z, ENNReal.ofReal (L θ z) ∂(D.map M).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (f := fun w ↦ ENNReal.ofReal (L θ w))
      (ENNReal.measurable_ofReal.comp (hL_usc θ).measurable) hM_meas]
    exact lintegral_congr fun z ↦ by
      rw [advELoss_ofReal_eq_ofReal_advLoss (hbdd z), (hM_spec z).2]
  rw [hint_eq]
  exact lintegral_le_srWdroELoss (kl_lp_shift_swap hp hW hKL hlp)

/-- **Repaired Theorem 5 (, real-valued form)**: for any parameter
space $\Theta$ and nonnegative upper semicontinuous loss
$L : \Theta \to \mathcal{Z} \to \mathbb{R}_{\ge 0}$, simultaneously for all $\theta \in \Theta$,
$\mathbb{E}_{\mathcal{D}}[\sup_{z' \in B(z; \varepsilon_{\mathrm{adv}})} L(\theta, z')] \le
\mathcal{L}_{\varepsilon_{\mathrm{adv}} + \sigma, \gamma}(L(\theta), \mathcal{D}_n)$
holds with probability at least
$1 - e^{-\gamma n} (8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$, where
$\delta = (\sigma / (\mathrm{diam}(\mathcal{Z}) + 1))^p$. -/
theorem robustness_certificate {Z Ω Θ : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Fin n → Ω → Z}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {D : ProbabilityMeasure Z} (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) D.toMeasure P)
    {p ε_adv σ γ : ℝ≥0} (hp : 1 ≤ p) (hσ : 0 < σ) {L : Θ → Z → ℝ}
    (hL_nonneg : ∀ θ z, 0 ≤ L θ z) (hL_usc : ∀ θ, UpperSemicontinuous (L θ)) :
    let δ : ℝ≥0 :=
      ⟨((σ : ℝ) / (Metric.diam (Set.univ : Set Z) + 1)) ^ (p : ℝ), by positivity⟩
    1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (n : ℝ))) *
        (8 / (δ : ℝ)) ^ (Metric.coveringNumber (δ / 2) (Set.univ : Set Z)).toNat) ≤
      P {ω | ∀ θ : Θ, ∫ z, advLoss ε_adv (L θ) z ∂D.toMeasure ≤
        srWdroLoss p (ε_adv + σ) γ (L θ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))} := by
  refine (sanov_ambiguity_concentration_compl hX_indep hX_law hp hσ (γ := γ)).trans
    (measure_mono fun ω hω θ ↦ ?_)
  obtain ⟨D', hW, hKL⟩ := mem_ambiguitySet_iff.mp hω
  obtain ⟨D_adv, hlp, M, hM_meas, rfl, hM_spec⟩ :=
    exists_measurable_advSelector_pushforward ε_adv D (hL_usc θ)
  obtain ⟨U, hU⟩ :=
    ((hL_usc θ).upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  have hL_ub : ∀ z, L θ z ≤ U := fun z ↦ hU ⟨z, Set.mem_univ z, rfl⟩
  have hbdd_set :
      BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, L θ z ∂(μ : Measure Z)) ''
        ambiguitySet p (ε_adv + σ) γ
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω))) := by
    refine ⟨U, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    have hL_int : Integrable (L θ) (μ : Measure Z) := Integrable.of_mem_Icc 0 U
      (hL_usc θ).measurable.aemeasurable (.of_forall fun z ↦ ⟨hL_nonneg θ z, hL_ub z⟩)
    exact (integral_mono hL_int (integrable_const U) hL_ub).trans_eq (by simp)
  have hint_eq :
      ∫ z, advLoss ε_adv (L θ) z ∂D.toMeasure = ∫ z, L θ z ∂(D.map M).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hM_meas.aemeasurable (hL_usc θ).measurable.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun z ↦ by rw [(hM_spec z).2])
  rw [hint_eq]
  exact integral_le_srWdroLoss hbdd_set (kl_lp_shift_swap hp hW hKL hlp)

end GeneralizationAndRobustness

end Papers.arxiv_2503_04315
