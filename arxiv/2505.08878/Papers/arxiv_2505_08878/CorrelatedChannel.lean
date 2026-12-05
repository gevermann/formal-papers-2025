module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Haim Permuter, Flavio P. Calmon, "Optimized Couplings for Watermarking
   Large Language Models", arXiv:2505.08878 (v1), https://arxiv.org/abs/2505.08878. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08878.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.InformationTheory.DifferentialPrivacy.Replicability

/-!
# Correlated Channel Watermarking, Closed-Form Detection, and Sequential Hellinger Bounds

Formalizes correlated-channel (CC) watermarking, maximal-coupling optimality, binary Z-channel
transitions, zero perception, deterministic null-match moments, closed-form $R_d$, binary LRT
equivalence, a $k = 3$ witness, and sequential Hellinger bounds under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2505.08878v1`)
- §3.1 (`\label{prop:optimal_coupling}`, `\label{fig:Z-channel}`):
  `ccOptimalCoupling_eq_maximalCoupling`, `isDiscreteCoupling_ccOptimalCoupling`,
  `sum_diag_ccOptimalCoupling`, `ccOptimalCoupling_maximizes_eq_prob`, `zChannelBeta`.
- §3.1 (`\label{alg:correlated_Channel}`, `\label{eq:wm_dist_channel}`) & §6 (`\label{eq:zscore}`,
  Remark 3): `isDiscreteMarkovKernel_ccChannelKernel`, `isDiscreteMarkovKernel_ccWatermarkKernel`,
  `marginalWatermarkDist_ccWatermarkKernel`, `indepJointDist_match_eq_inv_card`, `iidJointDist`,
  `seqMatchCount`, `mean_seqMatchCount_null`, `var_seqMatchCount_null`.
- §3.2 (`\label{thm:detection_close_form}`,`\label{eq:Rd_cc}`,`\label{thm:detection_test_optimal}`)
  & Appendix `\label{proof:tvq_as_tvy}`: `ccDetectionProb_eq`, `ccDetectionProb_eq_partitionL1Dev`,
  `tvInfo_ccWatermarkKernel_eq`, `ccDetectionProb_fin_two_eq_tvInfo`,
  `ccDetectionProb_fin_two_eq_min`, `ccChannelKernel_fin_two_ge_half_iff`,
  `counterexample_prop_detection_close_form_fin_three`.
- §4 (`\label{prop:sequential_Rd_bound}`) & Appendix `\label{eq:hellinger_bounds}`:
  `ccHellingerFun`, `seqCCOptDetectionProb`, `hellingerAffinity_ccWatermarkKernel_fin_two`,
  `seqCCOptDetectionProb_bounds`.

## Formalization notes
In `\label{thm:detection_close_form}` (`arXiv:2505.08878v1`, Eq. `\eqref{eq:Rd_cc}`), the closed
form $R_d = 1 - \frac{1}{2k} - \frac{1}{2} d_{\mathrm{TV}}(P_Y, P_S)$ (`ccDetectionProb_eq`) and TV
reduction (`tvInfo_ccWatermarkKernel_eq`) hold for all $k \ge 1$ and agree for $k = 2$
(`ccDetectionProb_fin_two_eq_tvInfo`), while for $k = 3$ equality with $\frac{1}{2}(1+\mathrm{TV})$
fails (`3 / 5 ≠ 19 / 30` in `counterexample_prop_detection_close_form_fin_three`).
-/

@[expose] public section
namespace Papers.arxiv_2505_08878
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
variable {X S : Type*}
private lemma if_true {α : Type*} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := ite_eq_left_iff.mpr fun h ↦ absurd hc h
private lemma if_false {α : Type*} {c : Prop} [Decidable c] (hnc : ¬c) (t e : α) :
    (if c then t else e) = e := ite_eq_right_iff.mpr fun h ↦ absurd h hnc
/-- Pointwise identity bridging `ccOptimalCoupling PY` to `maximalCoupling PY (unifProbDist S)`. -/
theorem ccOptimalCoupling_eq_maximalCoupling [Fintype S] (PY : S → ℝ) :
    ccOptimalCoupling PY = maximalCoupling PY (unifProbDist S) := by
  ext ⟨y, s⟩; by_cases hys : y = s
  · subst hys; rw [ccOptimalCoupling_diag, maximalCoupling_diag, min_comm]
  · rw [maximalCoupling_apply, Set.indicator_of_notMem (show (y, s) ∉ {q | q.1 = q.2} from hys),
      zero_add, finTvDist_comm PY (unifProbDist S)]
    by_cases hm : unifProbDist S y ≤ PY y ∧ PY s < unifProbDist S s
    · rw [ccOptimalCoupling_offDiag_of_mem PY hys hm.1 hm.2, min_eq_right hm.1,
        min_eq_left hm.2.le]; ring
    · rw [ccOptimalCoupling_offDiag_of_not PY hys hm]; by_cases hy : unifProbDist S y ≤ PY y
      · rw [min_eq_right (le_of_not_gt fun hlt ↦ hm ⟨hy, hlt⟩), sub_self, mul_zero, zero_div]
      · rw [min_eq_left (le_of_not_ge hy), sub_self, zero_mul, zero_div]
/-- `ccOptimalCoupling PY` is a discrete coupling of $P_Y$ and `unifProbDist S`. -/
theorem isDiscreteCoupling_ccOptimalCoupling [Fintype S] [Nonempty S] {PY : S → ℝ}
    (hPY : IsProbDist PY) : IsDiscreteCoupling (ccOptimalCoupling PY) PY (unifProbDist S) := by
  rw [ccOptimalCoupling_eq_maximalCoupling]
  exact isDiscreteCoupling_maximalCoupling hPY isProbDist_unifProbDist
/-- Exact diagonal match probability $1 - d_{\mathrm{TV}}(P_S, P_Y)$ of `ccOptimalCoupling PY`. -/
theorem sum_diag_ccOptimalCoupling [Fintype S] [Nonempty S] {PY : S → ℝ} (hPY : IsProbDist PY) :
    ∑ s : S, ccOptimalCoupling PY (s, s) = 1 - finTvDist (unifProbDist S) PY := by
  simp_rw [ccOptimalCoupling_diag]; exact sum_min_eq_one_sub_finTvDist isProbDist_unifProbDist hPY
/-- `ccOptimalCoupling PY` maximizes $\sum_s \pi(s, s)$ among couplings of $P_Y$ and $P_S$. -/
theorem ccOptimalCoupling_maximizes_eq_prob [Fintype S] [Nonempty S] {PY : S → ℝ}
    (hPY : IsProbDist PY) {π : S × S → ℝ} (hπ : IsDiscreteCoupling π PY (unifProbDist S)) :
    ∑ s : S, π (s, s) ≤ ∑ s : S, ccOptimalCoupling PY (s, s) := by
  have hle := finTvDist_le_couplingDisagreementProb hπ hPY
  rw [couplingDisagreementProb_eq_one_sub_sum_diag hπ hPY, finTvDist_comm PY (unifProbDist S)]
    at hle; rw [sum_diag_ccOptimalCoupling hPY]; linarith
/-- Crossover probability $\beta(p) = \frac{2p - 1}{2p}$ of the binary Z-channel. -/
noncomputable def zChannelBeta (p : ℝ) : ℝ := (2 * p - 1) / (2 * p)
lemma zChannelBeta_def (p : ℝ) : zChannelBeta p = (2 * p - 1) / (2 * p) := rfl
@[simp, grind =] lemma zChannelBeta_apply (p : ℝ) : zChannelBeta p = (2 * p - 1) / (2 * p) := rfl
private lemma fin_two_prob_sum {PY : Fin 2 → ℝ} (hPY : IsProbDist PY) : PY 0 + PY 1 = 1 := by
  have h := hPY.sum_eq_one; rwa [Fin.sum_univ_two] at h
private lemma unifProbDist_fin_two (s : Fin 2) : unifProbDist (Fin 2) s = 1 / 2 := by
  rw [unifProbDist_apply]; norm_num
private lemma finTvDist_unif_fin_two_of_snd_le {PY : Fin 2 → ℝ} (hPY : IsProbDist PY)
    (h1 : PY 1 ≤ 1 / 2) : finTvDist (unifProbDist (Fin 2)) PY = PY 0 - 1 / 2 := by
  have hsum := fin_two_prob_sum hPY
  rw [finTvDist_apply, Fin.sum_univ_two, unifProbDist_fin_two, unifProbDist_fin_two,
    abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
private lemma ccOptimalCoupling_fin_two_of_snd_le {PY : Fin 2 → ℝ} (hPY : IsProbDist PY)
    (h1 : PY 1 ≤ 1 / 2) : ccOptimalCoupling PY (0, 0) = 1 / 2 ∧
      ccOptimalCoupling PY (0, 1) = PY 0 - 1 / 2 ∧
      ccOptimalCoupling PY (1, 0) = 0 ∧ ccOptimalCoupling PY (1, 1) = PY 1 := by
  have hsum := fin_two_prob_sum hPY
  refine ⟨by rw [ccOptimalCoupling_diag, unifProbDist_fin_two, min_eq_left (by linarith)], ?_,
    ccOptimalCoupling_offDiag_of_not PY (by decide) fun ⟨_, hlt⟩ ↦ by
      rw [unifProbDist_fin_two] at hlt; linarith,
    by rw [ccOptimalCoupling_diag, unifProbDist_fin_two, min_eq_right h1]⟩
  rcases h1.eq_or_lt with h1eq | h1lt
  · rw [ccOptimalCoupling_offDiag_of_not PY (by decide) fun ⟨_, hlt⟩ ↦ by
        rw [unifProbDist_fin_two] at hlt; linarith, show PY 0 = 1 / 2 by linarith, sub_self]
  · rw [ccOptimalCoupling_offDiag_of_mem PY (by decide) (by rw [unifProbDist_fin_two]; linarith)
        (by rwa [unifProbDist_fin_two]), finTvDist_unif_fin_two_of_snd_le hPY h1,
      unifProbDist_fin_two, unifProbDist_fin_two,
      show (1 / 2 - PY 0) * (PY 1 - 1 / 2) = (PY 0 - 1 / 2) * (PY 0 - 1 / 2) by nlinarith,
      mul_div_cancel_right₀ _ (by linarith)]
private lemma ccOptimalCoupling_fin_two_of_fst_le {PY : Fin 2 → ℝ} (hPY : IsProbDist PY)
    (h0 : PY 0 ≤ 1 / 2) : ccOptimalCoupling PY (0, 0) = PY 0 ∧ ccOptimalCoupling PY (0, 1) = 0 ∧
      ccOptimalCoupling PY (1, 0) = PY 1 - 1 / 2 ∧ ccOptimalCoupling PY (1, 1) = 1 / 2 := by
  let swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1; let Q : Fin 2 → ℝ := PY ∘ swap
  have htv : finTvDist (unifProbDist (Fin 2)) Q = finTvDist (unifProbDist (Fin 2)) PY := by
    rw [finTvDist_apply, finTvDist_apply, ← Equiv.sum_comp swap]; congr 1
  have hswap (y s : Fin 2) :
      ccOptimalCoupling PY (y, s) = ccOptimalCoupling Q (swap y, swap s) := by
    by_cases hys : y = s
    · subst hys; simp [Q, swap]
    · rw [ccOptimalCoupling_offDiag PY hys, ccOptimalCoupling_offDiag Q (swap.injective.ne hys),
        htv]; simp [Q, swap]
  obtain ⟨h00, h01, h10, h11⟩ :=
    ccOptimalCoupling_fin_two_of_snd_le (hPY.comp_equiv swap) (by simpa [Q, swap] using h0)
  exact ⟨by rw [hswap 0 0]; simpa [Q, swap] using h11, by rw [hswap 0 1]; simpa [Q, swap] using h10,
    by rw [hswap 1 0]; simpa [Q, swap] using h01, by rw [hswap 1 1]; simpa [Q, swap] using h00⟩
/-- Binary Z-channel transitions when $P_Y(1) \le 1 / 2$. -/
theorem zChannel_ccChannelKernel_of_snd_le_half {PY : Fin 2 → ℝ} (hPY : IsProbDist PY)
    (h1 : PY 1 ≤ 1 / 2) : ccChannelKernel PY 0 1 = zChannelBeta (PY 0) ∧
      ccChannelKernel PY 0 0 = 1 - zChannelBeta (PY 0) ∧
      (0 < PY 1 → ccChannelKernel PY 1 1 = 1 ∧ ccChannelKernel PY 1 0 = 0) := by
  have hsum := fin_two_prob_sum hPY; have h0pos : 0 < PY 0 := by linarith
  obtain ⟨hc00, hc01, hc10, hc11⟩ := ccOptimalCoupling_fin_two_of_snd_le hPY h1
  exact ⟨by rw [ccChannelKernel_apply, if_false h0pos.ne', hc01, zChannelBeta_apply]; field_simp,
    by rw [ccChannelKernel_apply, if_false h0pos.ne', hc00, zChannelBeta_apply]; field_simp; ring,
    fun h1pos ↦ ⟨by rw [ccChannelKernel_apply, if_false h1pos.ne', hc11, div_self h1pos.ne'],
      by rw [ccChannelKernel_apply, if_false h1pos.ne', hc10, zero_div]⟩⟩
/-- Symmetric binary Z-channel transitions when $P_Y(0) \le 1 / 2$. -/
theorem zChannel_ccChannelKernel_of_fst_le_half {PY : Fin 2 → ℝ} (hPY : IsProbDist PY)
    (h0 : PY 0 ≤ 1 / 2) : ccChannelKernel PY 1 0 = zChannelBeta (PY 1) ∧
      ccChannelKernel PY 1 1 = 1 - zChannelBeta (PY 1) ∧
      (0 < PY 0 → ccChannelKernel PY 0 0 = 1 ∧ ccChannelKernel PY 0 1 = 0) := by
  have hsum := fin_two_prob_sum hPY; have h1pos : 0 < PY 1 := by linarith
  obtain ⟨hc00, hc01, hc10, hc11⟩ := ccOptimalCoupling_fin_two_of_fst_le hPY h0
  exact ⟨by rw [ccChannelKernel_apply, if_false h1pos.ne', hc10, zChannelBeta_apply]; field_simp,
    by rw [ccChannelKernel_apply, if_false h1pos.ne', hc11, zChannelBeta_apply]; field_simp; ring,
    fun h0pos ↦ ⟨by rw [ccChannelKernel_apply, if_false h0pos.ne', hc00, div_self h0pos.ne'],
      by rw [ccChannelKernel_apply, if_false h0pos.ne', hc01, zero_div]⟩⟩
/-- Joint-law identity $P_Y(y) P_{S \mid Y}(s \mid y) = \pi(y, s)$ for all $(y, s)$. -/
lemma mul_ccChannelKernel [Fintype S] [Nonempty S] {PY : S → ℝ} (hPY : IsProbDist PY) (y s : S) :
    PY y * ccChannelKernel PY y s = ccOptimalCoupling PY (y, s) := by
  have hcoupl := isDiscreteCoupling_ccOptimalCoupling hPY; by_cases hy : PY y = 0
  · rw [hy, zero_mul]
    have hle := Finset.single_le_sum (fun s' _ ↦ hcoupl.nonneg (y, s')) (Finset.mem_univ s)
    rw [hcoupl.sum_snd_eq y, hy] at hle; exact (le_antisymm hle (hcoupl.nonneg (y, s))).symm
  · rw [ccChannelKernel_apply, if_false hy, mul_div_cancel₀ _ hy]
/-- `ccChannelKernel PY` is a discrete Markov kernel when $P_Y$ is a probability distribution. -/
theorem isDiscreteMarkovKernel_ccChannelKernel [Fintype S] [Nonempty S] {PY : S → ℝ}
    (hPY : IsProbDist PY) : IsDiscreteMarkovKernel (ccChannelKernel PY) := by
  have hcoupl := isDiscreteCoupling_ccOptimalCoupling hPY
  refine isDiscreteMarkovKernel_iff.mpr fun y ↦ ?_; by_cases hy : PY y = 0
  · rw [show ccChannelKernel PY y = unifProbDist S from
      funext fun s ↦ by rw [ccChannelKernel_apply, if_true hy]]; exact isProbDist_unifProbDist
  · have hypos : 0 < PY y := lt_of_le_of_ne (hPY.nonneg y) (Ne.symm hy)
    refine isProbDist_iff.mpr ⟨fun s ↦ ?_, ?_⟩
    · rw [ccChannelKernel_apply, if_false hy]; exact div_nonneg (hcoupl.nonneg (y, s)) hypos.le
    · simp_rw [ccChannelKernel_apply, if_false hy, ← Finset.sum_div]
      rw [hcoupl.sum_snd_eq y, div_self hy]
/-- Pushing $P_Y$ through `ccChannelKernel PY` yields `unifProbDist S`. -/
theorem sum_mul_ccChannelKernel [Fintype S] [Nonempty S] {PY : S → ℝ} (hPY : IsProbDist PY)
    (s : S) : ∑ y : S, PY y * ccChannelKernel PY y s = unifProbDist S s := by
  simp_rw [mul_ccChannelKernel hPY]; exact (isDiscreteCoupling_ccOptimalCoupling hPY).sum_fst_eq s
/-- `ccWatermarkKernel QX b` is a valid discrete Markov kernel from $S$ to $X$. -/
theorem isDiscreteMarkovKernel_ccWatermarkKernel [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : IsDiscreteMarkovKernel (ccWatermarkKernel QX b) := by
  have hPY := isProbDist_partitionDist hQX b; have hK := isDiscreteMarkovKernel_ccChannelKernel hPY
  refine isDiscreteMarkovKernel_iff.mpr fun s ↦ isProbDist_iff.mpr ⟨(fun x ↦ by
    rw [ccWatermarkKernel_apply]
    exact mul_nonneg (hQX.nonneg x) (div_nonneg (hK.nonneg (b x) s) (unifProbDist_nonneg s))), ?_⟩
  simp_rw [ccWatermarkKernel_apply, ← mul_div_assoc, ← Finset.sum_div]
  rw [sum_mul_comp_eq_sum_partitionDist QX b (fun y ↦ ccChannelKernel (partitionDist QX b) y s),
    sum_mul_ccChannelKernel hPY s, div_self (unifProbDist_pos s).ne']
/-- Zero perception: averaging `ccWatermarkKernel QX b` over `unifProbDist S` equals $Q_X$. -/
theorem marginalWatermarkDist_ccWatermarkKernel [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) :
    marginalWatermarkDist (unifProbDist S) (ccWatermarkKernel QX b) = QX := by
  have hK := isDiscreteMarkovKernel_ccChannelKernel (isProbDist_partitionDist hQX b)
  ext x; rw [marginalWatermarkDist_apply]
  have hpt (s : S) : unifProbDist S s * ccWatermarkKernel QX b s x =
      QX x * ccChannelKernel (partitionDist QX b) (b x) s := by
    rw [ccWatermarkKernel_apply, mul_comm (unifProbDist S s), mul_assoc,
      div_mul_cancel₀ _ (unifProbDist_pos s).ne']
  simp_rw [hpt, ← Finset.mul_sum, hK.sum_eq_one (b x), mul_one]
/-- Optimal perception probability of `ccWatermarkKernel QX b` equals $1 / 2$. -/
theorem optPerceptionProb_ccWatermarkKernel [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : optPerceptionProb (unifProbDist S) QX
      (ccWatermarkKernel QX b) = 1 / 2 := by
  rw [optPerceptionProb_eq_half_add_finTvDist isProbDist_unifProbDist hQX
      (isDiscreteMarkovKernel_ccWatermarkKernel hQX b),
    marginalWatermarkDist_ccWatermarkKernel hQX b, finTvDist_self]; ring
/-- Averaging the marginal watermarked law over any partition distribution $P_B$ preserves $Q_X$. -/
theorem sum_marginalWatermarkDist_ccWatermarkKernel [Fintype X] [DecidableEq X] [Fintype S]
    [Nonempty S] {QX : X → ℝ} (hQX : IsProbDist QX) {PB : (X → S) → ℝ} (hPB : IsProbDist PB)
    (x : X) : ∑ b : X → S,
      PB b * marginalWatermarkDist (unifProbDist S) (ccWatermarkKernel QX b) x = QX x := by
  simp_rw [marginalWatermarkDist_ccWatermarkKernel hQX, ← Finset.sum_mul, hPB.sum_eq_one, one_mul]
/-- Under $Q_X \otimes \mathrm{Unif}(S)$, any partition $f : X \to S$ has match rate $|S|^{-1}$. -/
theorem indepJointDist_match_eq_inv_card [Fintype X] [Fintype S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (f : X → S) :
    ∑ p : X × S, {q : X × S | f q.1 = q.2}.indicator (indepJointDist QX (unifProbDist S)) p =
      (Fintype.card S : ℝ)⁻¹ := by
  classical
  rw [Fintype.sum_prod_type]
  have hinner (x : X) : ∑ s : S,
      {q : X × S | f q.1 = q.2}.indicator (indepJointDist QX (unifProbDist S)) (x, s) =
        QX x * (Fintype.card S : ℝ)⁻¹ := by
    trans ∑ s : S, if f x = s then QX x * (Fintype.card S : ℝ)⁻¹ else 0
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; by_cases h : f x = s
      · rw [Set.indicator_of_mem h, indepJointDist_apply, unifProbDist_apply, if_true h]
      · rw [Set.indicator_of_notMem h, if_false h]
    · rw [Finset.sum_ite_eq]; simp
  simp_rw [hinner, ← Finset.sum_mul, hQX.sum_eq_one, one_mul]
/-- Expectation of `ccIndicatorTest f` under $Q_X \otimes \mathrm{Unif}(S)$. -/
lemma sum_indepJointDist_mul_ccIndicatorTest [Fintype X] [Fintype S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (f : X → S) : ∑ p : X × S,
      indepJointDist QX (unifProbDist S) p * ccIndicatorTest f p = (Fintype.card S : ℝ)⁻¹ := by
  rw [← indepJointDist_match_eq_inv_card hQX f]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : f p.1 = p.2
  · rw [ccIndicatorTest_of_eq f hp, mul_one, Set.indicator_of_mem hp]
  · rw [ccIndicatorTest_of_ne f hp, mul_zero, Set.indicator_of_notMem hp]
/-- Product point-mass function $P^{\otimes n}(\mathrm{seq}) = \prod_i P(\mathrm{seq}_i)$. -/
def iidJointDist {α : Type*} (n : ℕ) (P : α → ℝ) (seq : Fin n → α) : ℝ := ∏ i : Fin n, P (seq i)
lemma iidJointDist_def {α : Type*} (n : ℕ) (P : α → ℝ) :
    iidJointDist n P = fun seq ↦ ∏ i : Fin n, P (seq i) := rfl
@[simp, grind =] lemma iidJointDist_apply {α : Type*} (n : ℕ) (P : α → ℝ) (seq : Fin n → α) :
    iidJointDist n P seq = ∏ i : Fin n, P (seq i) := rfl
/-- `iidJointDist n P` is a probability distribution whenever $P$ is. -/
lemma isProbDist_iidJointDist {α : Type*} [Fintype α] (n : ℕ) {P : α → ℝ} (hP : IsProbDist P) :
    IsProbDist (iidJointDist n P) := by
  refine isProbDist_iff.mpr ⟨fun seq ↦ Finset.prod_nonneg fun i _ ↦ hP.nonneg (seq i), ?_⟩
  simp_rw [iidJointDist_apply]; rw [← Fintype.prod_sum fun _ a ↦ P a]; simp [hP.sum_eq_one]
private lemma sum_iidJointDist_coord {α : Type*} [Fintype α] {n : ℕ} {P : α → ℝ}
    (hP : IsProbDist P) (i : Fin n) (g : α → ℝ) :
    ∑ seq : Fin n → α, iidJointDist n P seq * g (seq i) = ∑ a : α, P a * g a := by
  let h : Fin n → α → ℝ := fun r a ↦ if r = i then P a * g a else P a
  have hprod (seq : Fin n → α) : iidJointDist n P seq * g (seq i) = ∏ r : Fin n, h r (seq r) := by
    rw [iidJointDist_apply,
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ P (seq r)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ h r (seq r)) (Finset.mem_univ i)]
    have herase : ∏ r ∈ Finset.univ.erase i, h r (seq r) = ∏ r ∈ Finset.univ.erase i, P (seq r) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [h, (Finset.mem_erase.mp hr).1]
    simp only [h, ↓reduceIte, herase]; ring
  simp_rw [hprod]; rw [← Fintype.prod_sum h,
    ← Finset.mul_prod_erase Finset.univ (fun r ↦ ∑ a : α, h r a) (Finset.mem_univ i)]
  rw [Finset.prod_eq_one fun r hr ↦ by simp [h, (Finset.mem_erase.mp hr).1, hP.sum_eq_one],
    mul_one]; simp [h]
private lemma sum_iidJointDist_pair_of_ne {α : Type*} [Fintype α] {n : ℕ} {P : α → ℝ}
    (hP : IsProbDist P) {i j : Fin n} (hij : i ≠ j) (g₁ g₂ : α → ℝ) :
    ∑ seq : Fin n → α, iidJointDist n P seq * (g₁ (seq i) * g₂ (seq j)) =
      (∑ a : α, P a * g₁ a) * ∑ a : α, P a * g₂ a := by
  let h : Fin n → α → ℝ := fun r a ↦ if r = i then P a * g₁ a else if r = j then P a * g₂ a else P a
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod (seq : Fin n → α) :
      iidJointDist n P seq * (g₁ (seq i) * g₂ (seq j)) = ∏ r : Fin n, h r (seq r) := by
    rw [iidJointDist_apply,
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ P (seq r)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun r ↦ P (seq r)) hj_mem,
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ h r (seq r)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun r ↦ h r (seq r)) hj_mem]
    have herase : ∏ r ∈ (Finset.univ.erase i).erase j, h r (seq r) =
        ∏ r ∈ (Finset.univ.erase i).erase j, P (seq r) := Finset.prod_congr rfl fun r hr ↦ by
      simp [h, (Finset.mem_erase.mp hr).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]
    simp only [h, ↓reduceIte, hij.symm, herase]; ring
  simp_rw [hprod]; rw [← Fintype.prod_sum h,
    ← Finset.mul_prod_erase Finset.univ (fun r ↦ ∑ a : α, h r a) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun r ↦ ∑ a : α, h r a) hj_mem]
  rw [Finset.prod_eq_one fun r hr ↦ by
      simp [h, (Finset.mem_erase.mp hr).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        hP.sum_eq_one], mul_one]; simp [h, hij.symm]
/-- Sequential match-count statistic $Z = \sum_{i=1}^T \mathbf{1}_{\{f_i(A_i) = S_i\}}$. -/
noncomputable def seqMatchCount (T : ℕ) (f : Fin T → X → S) (seq : Fin T → X × S) : ℝ :=
  ∑ i : Fin T, ccIndicatorTest (f i) (seq i)
lemma seqMatchCount_def (T : ℕ) (f : Fin T → X → S) :
    seqMatchCount T f = fun seq ↦ ∑ i : Fin T, ccIndicatorTest (f i) (seq i) := rfl
@[grind =] lemma seqMatchCount_apply (T : ℕ) (f : Fin T → X → S) (seq : Fin T → X × S) :
    seqMatchCount T f seq = ∑ i : Fin T, ccIndicatorTest (f i) (seq i) := rfl
/-- Null-hypothesis mean $T / |S|$ of `seqMatchCount` across $T$ independent tokens. -/
theorem mean_seqMatchCount_null [Fintype X] [Fintype S] [Nonempty S] (T : ℕ) {QX : X → ℝ}
    (hQX : IsProbDist QX) (f : Fin T → X → S) : ∑ seq : Fin T → X × S,
      iidJointDist T (indepJointDist QX (unifProbDist S)) seq * seqMatchCount T f seq =
        (T : ℝ) * (Fintype.card S : ℝ)⁻¹ := by
  have hP0 := isProbDist_indepJointDist hQX (isProbDist_unifProbDist (S := S))
  simp_rw [seqMatchCount_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcoord (i : Fin T) : ∑ seq : Fin T → X × S,
      iidJointDist T (indepJointDist QX (unifProbDist S)) seq * ccIndicatorTest (f i) (seq i) =
        (Fintype.card S : ℝ)⁻¹ := by rw [sum_iidJointDist_coord hP0 i (ccIndicatorTest (f i)),
    sum_indepJointDist_mul_ccIndicatorTest hQX]
  simp_rw [hcoord]; simp
/-- Null-hypothesis variance $T |S|^{-1} (1 - |S|^{-1})$ of `seqMatchCount` across $T$ tokens. -/
theorem var_seqMatchCount_null [Fintype X] [Fintype S] [Nonempty S] (T : ℕ) {QX : X → ℝ}
    (hQX : IsProbDist QX) (f : Fin T → X → S) :
    ∑ seq : Fin T → X × S, iidJointDist T (indepJointDist QX (unifProbDist S)) seq *
      (seqMatchCount T f seq - (T : ℝ) * (Fintype.card S : ℝ)⁻¹) ^ 2 =
        (T : ℝ) * (Fintype.card S : ℝ)⁻¹ * (1 - (Fintype.card S : ℝ)⁻¹) := by
  set γ : ℝ := (Fintype.card S : ℝ)⁻¹
  have hP0 := isProbDist_indepJointDist hQX (isProbDist_unifProbDist (S := S))
  have hcent (s : Fin T → X × S) : seqMatchCount T f s - (T : ℝ) * γ =
      ∑ i : Fin T, (ccIndicatorTest (f i) (s i) - γ) := by
    rw [seqMatchCount_apply, Finset.sum_sub_distrib]; simp
  have hsq (s : Fin T → X × S) : (∑ i : Fin T, (ccIndicatorTest (f i) (s i) - γ)) ^ 2 =
      ∑ i, ∑ j, (ccIndicatorTest (f i) (s i) - γ) * (ccIndicatorTest (f j) (s j) - γ) := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hcent, hsq, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin T → X × S))]
  have hterm (i j : Fin T) : ∑ s : Fin T → X × S, iidJointDist T
        (indepJointDist QX (unifProbDist S)) s *
        ((ccIndicatorTest (f i) (s i) - γ) * (ccIndicatorTest (f j) (s j) - γ)) =
      if i = j then γ * (1 - γ) else 0 := by
    have hmean (r : Fin T) : ∑ p : X × S,
        indepJointDist QX (unifProbDist S) p * (ccIndicatorTest (f r) p - γ) = 0 := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, sum_indepJointDist_mul_ccIndicatorTest hQX,
        ← Finset.sum_mul, hP0.sum_eq_one, one_mul, sub_self]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [sum_iidJointDist_coord hP0 i
        (fun p ↦ (ccIndicatorTest (f i) p - γ) * (ccIndicatorTest (f i) p - γ))]
      have hexp (p : X × S) : indepJointDist QX (unifProbDist S) p *
            ((ccIndicatorTest (f i) p - γ) * (ccIndicatorTest (f i) p - γ)) =
          indepJointDist QX (unifProbDist S) p * ccIndicatorTest (f i) p * (1 - 2 * γ) +
            indepJointDist QX (unifProbDist S) p * γ ^ 2 :=
        calc _ = indepJointDist QX (unifProbDist S) p *
              (ccIndicatorTest (f i) p ^ 2 - 2 * γ * ccIndicatorTest (f i) p + γ ^ 2) := by ring
          _ = _ := by rw [(isBinaryTest_ccIndicatorTest (f i)).sq_eq_self p]; ring
      simp_rw [hexp]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_indepJointDist_mul_ccIndicatorTest hQX, hP0.sum_eq_one]; dsimp [γ]; ring
    · simp only [hij, ↓reduceIte]; rw [sum_iidJointDist_pair_of_ne hP0 hij
        (fun p ↦ ccIndicatorTest (f i) p - γ) (fun p ↦ ccIndicatorTest (f j) p - γ), hmean i,
        zero_mul]
  simp_rw [hterm, Finset.sum_ite_eq]; simp [mul_assoc]
/-- Closed-form $R_d = 1 - \frac{1}{2 |S|} - \frac{1}{2} d_{\mathrm{TV}}(P_Y, P_S)$. -/
theorem ccDetectionProb_eq [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → S) : ccDetectionProb QX b = 1 - 1 / (2 * (Fintype.card S : ℝ)) -
      (1 / 2 : ℝ) * finTvDist (partitionDist QX b) (unifProbDist S) := by
  have hPY := isProbDist_partitionDist hQX b; rw [ccDetectionProb_apply, detectionProb_apply]
  have hP0 := isProbDist_indepJointDist hQX (isProbDist_unifProbDist (S := S))
  have hnull : ∑ p : X × S, indepJointDist QX (unifProbDist S) p * (1 - ccIndicatorTest b p) =
      1 - (Fintype.card S : ℝ)⁻¹ := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hP0.sum_eq_one, sum_indepJointDist_mul_ccIndicatorTest hQX]
  have halt : ∑ p : X × S,
      jointWatermarkDist (unifProbDist S) (ccWatermarkKernel QX b) p * ccIndicatorTest b p =
        1 - finTvDist (unifProbDist S) (partitionDist QX b) := by
    classical
    rw [Fintype.sum_prod_type]
    have hinner (x : X) : ∑ s : S,
        jointWatermarkDist (unifProbDist S) (ccWatermarkKernel QX b) (x, s) *
          ccIndicatorTest b (x, s) = QX x * ccChannelKernel (partitionDist QX b) (b x) (b x) := by
      trans ∑ s : S, if b x = s then QX x * ccChannelKernel (partitionDist QX b) (b x) s else 0
      · refine Finset.sum_congr rfl fun s _ ↦ ?_; by_cases h : b x = s
        · rw [ccIndicatorTest_of_eq b h, mul_one, jointWatermarkDist_apply,
            ccWatermarkKernel_apply, mul_comm (unifProbDist S s), mul_assoc,
            div_mul_cancel₀ _ (unifProbDist_pos s).ne', if_true h]
        · rw [ccIndicatorTest_of_ne b h, mul_zero, if_false h]
      · rw [Finset.sum_ite_eq]; simp
    simp_rw [hinner]
    rw [sum_mul_comp_eq_sum_partitionDist QX b (fun y ↦ ccChannelKernel (partitionDist QX b) y y)]
    simp_rw [mul_ccChannelKernel hPY]; exact sum_diag_ccOptimalCoupling hPY
  rw [hnull, halt, finTvDist_comm (unifProbDist S) (partitionDist QX b)]; ring
/-- $\ell^1$-deviation form $R_d(Q_X, b) = 1 - \frac{1}{2 |S|} - \frac{1}{4} g(Q_X, b)$. -/
theorem ccDetectionProb_eq_partitionL1Dev [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : ccDetectionProb QX b =
      1 - 1 / (2 * (Fintype.card S : ℝ)) - (1 / 4 : ℝ) * partitionL1Dev QX b := by
  rw [ccDetectionProb_eq hQX b, partitionL1Dev_eq_two_mul_finTvDist]; ring
/-- Channel TV reduction: token TV-information equals $d_{\mathrm{TV}}(\pi, P_Y \otimes P_S)$. -/
theorem tvInfo_ccWatermarkKernel_eq [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : tvInfo (unifProbDist S) (ccWatermarkKernel QX b) QX =
      finTvDist (ccOptimalCoupling (partitionDist QX b))
        (fun p : S × S ↦ partitionDist QX b p.1 * unifProbDist S p.2) := by
  set PY := partitionDist QX b; have hPY : IsProbDist PY := isProbDist_partitionDist hQX b
  rw [tvInfo_apply, finTvDist_apply, finTvDist_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1; have hpt (x : X) (s : S) :
      |jointWatermarkDist (unifProbDist S) (ccWatermarkKernel QX b) (x, s) -
          indepJointDist QX (unifProbDist S) (x, s)| =
        QX x * |ccChannelKernel PY (b x) s - unifProbDist S s| := by
    rw [jointWatermarkDist_apply, ccWatermarkKernel_apply, indepJointDist_apply,
      mul_comm (unifProbDist S s), mul_assoc, div_mul_cancel₀ _ (unifProbDist_pos s).ne',
      ← mul_sub, abs_mul, abs_of_nonneg (hQX.nonneg x)]
  simp_rw [hpt, ← Finset.mul_sum]; rw [sum_mul_comp_eq_sum_partitionDist QX b
    (fun y ↦ ∑ s : S, |ccChannelKernel PY y s - unifProbDist S s|)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc partitionDist QX b y * |ccChannelKernel PY y s - unifProbDist S s|
      = |PY y| * |ccChannelKernel PY y s - unifProbDist S s| := by rw [abs_of_nonneg (hPY.nonneg y)]
    _ = |ccOptimalCoupling PY (y, s) - PY y * unifProbDist S s| := by
        rw [← abs_mul, mul_sub, mul_ccChannelKernel hPY y s]
/-- Channel TV-information identity $\mathrm{TV}(Q_{X \mid S}, Q_X \mid P_S) =
\mathrm{TV}(P_{S \mid Y}, P_S \mid P_Y)$. -/
theorem tvInfo_ccWatermarkKernel_eq_channel_tvInfo [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : tvInfo (unifProbDist S) (ccWatermarkKernel QX b) QX =
      tvInfo (partitionDist QX b) (ccChannelKernel (partitionDist QX b)) (unifProbDist S) := by
  have hPY := isProbDist_partitionDist hQX b
  rw [tvInfo_ccWatermarkKernel_eq hQX b, tvInfo_apply, finTvDist_apply, finTvDist_apply,
    ← Equiv.sum_comp (Equiv.prodComm S S)]; congr 1; refine Finset.sum_congr rfl fun ⟨y, s⟩ _ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, jointWatermarkDist_apply,
    indepJointDist_apply]; rw [mul_ccChannelKernel hPY s y, mul_comm (unifProbDist S y)]
/-- Universal upper bound $R_d(Q_X, b) \le \frac{1}{2}(1 + \mathrm{TV})$ for all $k \ge 1$. -/
theorem ccDetectionProb_le_half_one_add_tvInfo [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : ccDetectionProb QX b ≤
      (1 / 2 : ℝ) * (1 + tvInfo (unifProbDist S) (ccWatermarkKernel QX b) QX) := by
  rw [ccDetectionProb_apply, ← optDetectionProb_half_eq_tvInfo isProbDist_unifProbDist hQX
    (isDiscreteMarkovKernel_ccWatermarkKernel hQX b)]
  exact le_optDetectionProb_of_isBinaryTest (isBinaryTest_ccIndicatorTest b)
/-- On $S = \mathrm{Fin}\,2$, $R_d(Q_X, b) = \frac{1}{2}(1 + \min(P_Y(0), P_Y(1)))$. -/
theorem ccDetectionProb_fin_two_eq_min [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → Fin 2) : ccDetectionProb QX b =
      (1 / 2 : ℝ) * (1 + min (partitionDist QX b 0) (partitionDist QX b 1)) := by
  have hsum := fin_two_prob_sum (isProbDist_partitionDist hQX b)
  rw [ccDetectionProb_eq hQX b, Fintype.card_fin, finTvDist_apply, Fin.sum_univ_two,
    unifProbDist_fin_two, unifProbDist_fin_two]
  rcases le_total (partitionDist QX b 1) (1 / 2) with h1 | h1
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
private lemma tvInfo_ccWatermarkKernel_fin_two_eq_min [Fintype X] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → Fin 2) :
    tvInfo (unifProbDist (Fin 2)) (ccWatermarkKernel QX b) QX =
      min (partitionDist QX b 0) (partitionDist QX b 1) := by
  set PY := partitionDist QX b; have hPY : IsProbDist PY := isProbDist_partitionDist hQX b
  have hsum := fin_two_prob_sum hPY; have h0_nn := hPY.nonneg 0; have h1_nn := hPY.nonneg 1
  rw [tvInfo_ccWatermarkKernel_eq hQX b, finTvDist_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp only [unifProbDist_fin_two]
  rcases le_total (PY 1) (1 / 2) with h1 | h1
  · obtain ⟨hc00, hc01, hc10, hc11⟩ := ccOptimalCoupling_fin_two_of_snd_le hPY h1
    rw [hc00, hc01, hc10, hc11, min_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨hc00, hc01, hc10, hc11⟩ := ccOptimalCoupling_fin_two_of_fst_le hPY (by linarith)
    rw [hc00, hc01, hc10, hc11, min_eq_left (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
/-- On $S = \mathrm{Fin}\,2$, `ccDetectionProb QX b` achieves the full TV-information bound. -/
theorem ccDetectionProb_fin_two_eq_tvInfo [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → Fin 2) : ccDetectionProb QX b =
      (1 / 2 : ℝ) * (1 + tvInfo (unifProbDist (Fin 2)) (ccWatermarkKernel QX b) QX) := by
  rw [ccDetectionProb_fin_two_eq_min hQX b, tvInfo_ccWatermarkKernel_fin_two_eq_min hQX b]
/-- On $S = \mathrm{Fin}\,2$, single-token `ccDetectionProb QX b` is at most $3 / 4$. -/
theorem ccDetectionProb_fin_two_le_three_quarters [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → Fin 2) : ccDetectionProb QX b ≤ 3 / 4 := by
  have hsum := fin_two_prob_sum (isProbDist_partitionDist hQX b)
  rw [ccDetectionProb_fin_two_eq_min hQX b]
  rcases le_total (partitionDist QX b 0) (partitionDist QX b 1) with h | h <;>
    [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
/-- On $S = \mathrm{Fin}\,2$, `ccDetectionProb QX b = 3 / 4` iff $P_Y(0) = 1 / 2$. -/
theorem ccDetectionProb_fin_two_eq_three_quarters_iff [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → Fin 2) : ccDetectionProb QX b = 3 / 4 ↔ partitionDist QX b 0 = 1 / 2 := by
  have hsum := fin_two_prob_sum (isProbDist_partitionDist hQX b)
  rw [ccDetectionProb_fin_two_eq_min hQX b]; refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · have hmin : min (partitionDist QX b 0) (partitionDist QX b 1) = 1 / 2 := by linarith
    have h0 : 1 / 2 ≤ partitionDist QX b 0 := hmin ▸ min_le_left _ _
    have h1 : 1 / 2 ≤ partitionDist QX b 1 := hmin ▸ min_le_right _ _; linarith
  · rw [h0, show partitionDist QX b 1 = 1 / 2 by linarith, min_self]; norm_num
/-- Binary LRT: for $P_Y(0), P_Y(1) > 0$, $1 / 2 \le P_{S \mid Y}(s \mid b(x)) \iff s = b(x)$. -/
theorem ccChannelKernel_fin_two_ge_half_iff [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    {b : X → Fin 2} (h0 : 0 < partitionDist QX b 0) (h1 : 0 < partitionDist QX b 1)
    (x : X) (s : Fin 2) : 1 / 2 ≤ ccChannelKernel (partitionDist QX b) (b x) s ↔ s = b x := by
  set PY := partitionDist QX b; have hPY : IsProbDist PY := isProbDist_partitionDist hQX b
  have hsum := fin_two_prob_sum hPY; rcases le_total (PY 1) (1 / 2) with h1le | h1ge
  · obtain ⟨hz01, hz00, hz1⟩ := zChannel_ccChannelKernel_of_snd_le_half hPY h1le
    obtain ⟨hz11, hz10⟩ := hz1 h1; generalize b x = y; fin_cases y <;> fin_cases s
    · simp only [Fin.zero_eta, iff_true]; rw [hz00, zChannelBeta_apply,
        show 1 - (2 * PY 0 - 1) / (2 * PY 0) = 1 / (2 * PY 0) by field_simp [h0.ne']; ring]
      exact (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, iff_false]; rw [hz01, zChannelBeta_apply]
      exact not_le.mpr ((div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    · simp only [Fin.mk_one, Fin.zero_eta, zero_ne_one, iff_false, hz10]; norm_num
    · simp only [Fin.mk_one, iff_true, hz11]; norm_num
  · obtain ⟨hz10, hz11, hz0⟩ := zChannel_ccChannelKernel_of_fst_le_half hPY (by linarith)
    obtain ⟨hz00, hz01⟩ := hz0 h0; generalize b x = y; fin_cases y <;> fin_cases s
    · simp only [Fin.zero_eta, iff_true, hz00]; norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, iff_false, hz01]; norm_num
    · simp only [Fin.mk_one, Fin.zero_eta, zero_ne_one, iff_false]; rw [hz10, zChannelBeta_apply]
      exact not_le.mpr ((div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    · simp only [Fin.mk_one, iff_true]; rw [hz11, zChannelBeta_apply,
        show 1 - (2 * PY 1 - 1) / (2 * PY 1) = 1 / (2 * PY 1) by field_simp [h1.ne']; ring]
      exact (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
/-- Token LRT ($k = 2$): for $Q_X(x) > 0$, $Q_X(x) \le Q_{X \mid S, b}(s, x) \iff s = b(x)$. -/
theorem ccWatermarkKernel_fin_two_ge_iff [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    {b : X → Fin 2} (h0 : 0 < partitionDist QX b 0) (h1 : 0 < partitionDist QX b 1)
    {x : X} (hx : 0 < QX x) (s : Fin 2) : QX x ≤ ccWatermarkKernel QX b s x ↔ s = b x := by
  rw [ccWatermarkKernel_apply, unifProbDist_fin_two,
    show ccChannelKernel (partitionDist QX b) (b x) s / (1 / 2 : ℝ) =
      2 * ccChannelKernel (partitionDist QX b) (b x) s by ring]
  refine ⟨fun h ↦ (ccChannelKernel_fin_two_ge_half_iff hQX h0 h1 x s).mp ?_, fun h ↦ ?_⟩
  · linarith [le_of_mul_le_mul_left
      (show QX x * 1 ≤ QX x * (2 * ccChannelKernel (partitionDist QX b) (b x) s) by linarith) hx]
  · have hge := (ccChannelKernel_fin_two_ge_half_iff hQX h0 h1 x s).mpr h; nlinarith
/-- Three-symbol distribution $(4 / 5, 1 / 5, 0)$ separating `ccDetectionProb` from LRT TV-info. -/
noncomputable def counterexampleDistFinThree : Fin 3 → ℝ := ![4 / 5, 1 / 5, 0]
lemma counterexampleDistFinThree_def : counterexampleDistFinThree = ![4 / 5, 1 / 5, 0] := rfl
/-- On $X = S = \mathrm{Fin}\,3$, $Q_X = (4 / 5, 1 / 5, 0)$ gives $R_d = 3 / 5 \ne 19 / 30$. -/
theorem counterexample_prop_detection_close_form_fin_three :
    IsProbDist counterexampleDistFinThree ∧ ccDetectionProb counterexampleDistFinThree id = 3 / 5 ∧
      (1 / 2 : ℝ) * (1 + tvInfo (unifProbDist (Fin 3))
        (ccWatermarkKernel counterexampleDistFinThree id) counterexampleDistFinThree) = 19 / 30 ∧
      ccDetectionProb counterexampleDistFinThree id ≠ (1 / 2 : ℝ) *
        (1 + tvInfo (unifProbDist (Fin 3))
          (ccWatermarkKernel counterexampleDistFinThree id) counterexampleDistFinThree) := by
  have hu (s : Fin 3) : unifProbDist (Fin 3) s = 1 / 3 := by rw [unifProbDist_apply]; norm_num
  have hQX : IsProbDist counterexampleDistFinThree := by
    rw [isProbDist_iff, Fin.sum_univ_three, counterexampleDistFinThree_def]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  have hpart : partitionDist counterexampleDistFinThree id = counterexampleDistFinThree := by
    ext s; rw [partitionDist_apply, Fin.sum_univ_three, counterexampleDistFinThree_def]
    fin_cases s <;> simp
  have htv_unif : finTvDist (unifProbDist (Fin 3)) counterexampleDistFinThree = 7 / 15 := by
    rw [finTvDist_apply, Fin.sum_univ_three, hu, hu, hu, counterexampleDistFinThree_def]; norm_num
  have hdet : ccDetectionProb counterexampleDistFinThree id = 3 / 5 := by
    rw [ccDetectionProb_eq hQX id, hpart, finTvDist_comm, htv_unif, Fintype.card_fin]; norm_num
  have htv_info : tvInfo (unifProbDist (Fin 3))
      (ccWatermarkKernel counterexampleDistFinThree id) counterexampleDistFinThree = 4 / 15 := by
    rw [tvInfo_ccWatermarkKernel_eq hQX id, hpart, finTvDist_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have hc0 (s : Fin 3) (hs : (0 : Fin 3) ≠ s) (hlt : counterexampleDistFinThree s < 1 / 3) :
        ccOptimalCoupling counterexampleDistFinThree (0, s) =
          (1 / 3 - 4 / 5) * (counterexampleDistFinThree s - 1 / 3) / (7 / 15) := by
      rw [ccOptimalCoupling_offDiag_of_mem _ hs
          (by rw [hu, counterexampleDistFinThree_def]; norm_num) (by rwa [hu]),
        htv_unif, hu, hu]; simp [counterexampleDistFinThree_def]
    have hc_lo (y s : Fin 3) (hy : y ≠ s) (hny : ¬ (1 / 3 ≤ counterexampleDistFinThree y)) :
        ccOptimalCoupling counterexampleDistFinThree (y, s) = 0 :=
      ccOptimalCoupling_offDiag_of_not _ hy fun ⟨h, _⟩ ↦ hny (by rwa [hu] at h)
    have h1n : ¬ (1 / 3 ≤ counterexampleDistFinThree 1) := by
      rw [counterexampleDistFinThree_def]; norm_num
    have h2n : ¬ (1 / 3 ≤ counterexampleDistFinThree 2) := by
      rw [counterexampleDistFinThree_def]; norm_num
    rw [hc0 1 (by decide) (by rw [counterexampleDistFinThree_def]; norm_num),
      hc0 2 (by decide) (by rw [counterexampleDistFinThree_def]; norm_num),
      hc_lo 1 0 (by decide) h1n, hc_lo 1 2 (by decide) h1n,
      hc_lo 2 0 (by decide) h2n, hc_lo 2 1 (by decide) h2n]
    simp only [ccOptimalCoupling_diag, hu, counterexampleDistFinThree_def]; norm_num
  exact ⟨hQX, hdet, by rw [htv_info]; norm_num, by rw [hdet, htv_info]; norm_num⟩
/-- Hellinger profile $g(p) = p + \sqrt{\frac{1 - p}{2}}(1 + \sqrt{1 - 2p})$. -/
noncomputable def ccHellingerFun (p : ℝ) : ℝ :=
  p + Real.sqrt ((1 - p) / 2) * (1 + Real.sqrt (1 - 2 * p))
lemma ccHellingerFun_def (p : ℝ) :
    ccHellingerFun p = p + Real.sqrt ((1 - p) / 2) * (1 + Real.sqrt (1 - 2 * p)) := rfl
@[grind =] lemma ccHellingerFun_apply (p : ℝ) :
    ccHellingerFun p = p + Real.sqrt ((1 - p) / 2) * (1 + Real.sqrt (1 - 2 * p)) := rfl
/-- Bridge from `finTvDist` of `iidJointDist` to `probTvDist` of `Measure.pi`. -/
theorem finTvDist_iidJointDist_eq_probTvDist_pi {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    finTvDist (iidJointDist n P) (iidJointDist n Q) =
      probTvDist (Measure.pi fun _ : Fin n ↦ hP.toPMF.toMeasure)
        (Measure.pi fun _ : Fin n ↦ hQ.toPMF.toMeasure) := by
  rw [probTvDist_eq_half_sum_abs, finTvDist_apply]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← sampleMeasure_def, ← sampleMeasure_def, sampleMeasure_real_singleton,
    sampleMeasure_real_singleton, iidJointDist_apply, iidJointDist_apply]
  simp_rw [hP.measureReal_toMeasure_toPMF_singleton, hQ.measureReal_toMeasure_toPMF_singleton]
/-- Optimal $n$-step Bayesian sequential detection probability under i.i.d. binary CC watermark. -/
noncomputable def seqCCOptDetectionProb [Fintype X] (n : ℕ) (QX : X → ℝ) (b : X → Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (1 + finTvDist
    (iidJointDist n (jointWatermarkDist (unifProbDist (Fin 2)) (ccWatermarkKernel QX b)))
    (iidJointDist n (indepJointDist QX (unifProbDist (Fin 2)))))
lemma seqCCOptDetectionProb_def [Fintype X] (n : ℕ) (QX : X → ℝ) (b : X → Fin 2) :
    seqCCOptDetectionProb n QX b = (1 / 2 : ℝ) * (1 + finTvDist
      (iidJointDist n (jointWatermarkDist (unifProbDist (Fin 2)) (ccWatermarkKernel QX b)))
      (iidJointDist n (indepJointDist QX (unifProbDist (Fin 2))))) := rfl
@[grind =] lemma seqCCOptDetectionProb_apply [Fintype X] (n : ℕ) (QX : X → ℝ) (b : X → Fin 2) :
    seqCCOptDetectionProb n QX b = (1 / 2 : ℝ) * (1 + finTvDist
      (iidJointDist n (jointWatermarkDist (unifProbDist (Fin 2)) (ccWatermarkKernel QX b)))
      (iidJointDist n (indepJointDist QX (unifProbDist (Fin 2))))) := rfl
/-- Equivalence of `seqCCOptDetectionProb` with `optDetectionProb` of the product channel. -/
theorem seqCCOptDetectionProb_eq_optDetectionProb [Fintype X] (n : ℕ) {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → Fin 2) : seqCCOptDetectionProb n QX b =
      optDetectionProb (1 / 2) (1 / 2) (iidJointDist n (unifProbDist (Fin 2))) (iidJointDist n QX)
        (fun sSeq xSeq ↦ ∏ i : Fin n, ccWatermarkKernel QX b (sSeq i) (xSeq i)) := by
  have hPSn := isProbDist_iidJointDist n (isProbDist_unifProbDist (S := Fin 2))
  have hK := isDiscreteMarkovKernel_ccWatermarkKernel hQX b
  have hKn : IsDiscreteMarkovKernel (fun (sSeq : Fin n → Fin 2) (xSeq : Fin n → X) ↦
      ∏ i : Fin n, ccWatermarkKernel QX b (sSeq i) (xSeq i)) :=
    isDiscreteMarkovKernel_iff.mpr fun sSeq ↦ isProbDist_iff.mpr
      ⟨fun xSeq ↦ Finset.prod_nonneg fun i _ ↦ hK.nonneg (sSeq i) (xSeq i), by
        rw [← Fintype.prod_sum fun i x ↦ ccWatermarkKernel QX b (sSeq i) x]; simp [hK.sum_eq_one]⟩
  let ev : (Fin n → X × Fin 2) ≃ (Fin n → X) × (Fin n → Fin 2) :=
    { toFun := fun s ↦ (fun i ↦ (s i).1, fun i ↦ (s i).2), invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [optDetectionProb_half_eq_tvInfo hPSn (isProbDist_iidJointDist n hQX) hKn,
    seqCCOptDetectionProb_apply, tvInfo_apply, finTvDist_apply, finTvDist_apply,
    ← Equiv.sum_comp ev]; congr 3; refine Finset.sum_congr rfl fun seq _ ↦ ?_
  simp only [ev, Equiv.coe_fn_mk, jointWatermarkDist_apply, indepJointDist_apply,
    iidJointDist_apply, ← Finset.prod_mul_distrib]
private lemma sum_sqrt_ccWatermarkKernel_fin_two [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → Fin 2) : ∑ p : X × Fin 2, Real.sqrt
        (jointWatermarkDist (unifProbDist (Fin 2)) (ccWatermarkKernel QX b) p *
          indepJointDist QX (unifProbDist (Fin 2)) p) =
      ccHellingerFun (min (partitionDist QX b 0) (partitionDist QX b 1)) / Real.sqrt 2 := by
  set PY := partitionDist QX b; have hPY : IsProbDist PY := isProbDist_partitionDist hQX b
  have hsum := fin_two_prob_sum hPY; rw [Fintype.sum_prod_type]
  have hpt (x : X) (s : Fin 2) : Real.sqrt
      (jointWatermarkDist (unifProbDist (Fin 2)) (ccWatermarkKernel QX b) (x, s) *
        indepJointDist QX (unifProbDist (Fin 2)) (x, s)) =
      QX x * Real.sqrt (ccChannelKernel PY (b x) s / 2) := by
    rw [jointWatermarkDist_apply, ccWatermarkKernel_apply, indepJointDist_apply,
      unifProbDist_fin_two, show (1 / 2 : ℝ) * (QX x * (ccChannelKernel PY (b x) s / (1 / 2))) *
        (QX x * (1 / 2)) = QX x ^ 2 * (ccChannelKernel PY (b x) s / 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hQX.nonneg x)]
  simp_rw [hpt, ← Finset.mul_sum]; rw [sum_mul_comp_eq_sum_partitionDist QX b
    (fun y ↦ ∑ s : Fin 2, Real.sqrt (ccChannelKernel PY y s / 2))]
  have hfib (y s : Fin 2) : PY y * Real.sqrt (ccChannelKernel PY y s / 2) =
      Real.sqrt (PY y * ccOptimalCoupling PY (y, s)) / Real.sqrt 2 := by
    have hnn := hPY.nonneg y
    calc PY y * Real.sqrt (ccChannelKernel PY y s / 2)
        = Real.sqrt (PY y ^ 2) * Real.sqrt (ccChannelKernel PY y s / 2) := by rw [Real.sqrt_sq hnn]
      _ = Real.sqrt (PY y * (PY y * ccChannelKernel PY y s) / 2) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring
      _ = Real.sqrt (PY y * ccOptimalCoupling PY (y, s)) / Real.sqrt 2 := by
          rw [mul_ccChannelKernel hPY y s]; exact Real.sqrt_div
            (mul_nonneg hnn ((isDiscreteCoupling_ccOptimalCoupling hPY).nonneg (y, s))) 2
  have hrow (y : Fin 2) : partitionDist QX b y * ∑ s : Fin 2, Real.sqrt (ccChannelKernel PY y s / 2)
      = (∑ s : Fin 2, Real.sqrt (PY y * ccOptimalCoupling PY (y, s))) / Real.sqrt 2 := by
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦ hfib y s
  simp_rw [hrow]; rw [← Finset.sum_div]; congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases le_total (PY 1) (1 / 2) with h1 | h1
  · obtain ⟨hc00, hc01, hc10, hc11⟩ := ccOptimalCoupling_fin_two_of_snd_le hPY h1
    rw [hc00, hc01, hc10, hc11, min_eq_right (by linarith), ccHellingerFun_apply,
      show PY 0 = 1 - PY 1 by linarith, mul_zero, Real.sqrt_zero, zero_add,
      Real.sqrt_mul_self (hPY.nonneg 1), show (1 - PY 1) * (1 / 2 : ℝ) = (1 - PY 1) / 2 by ring,
      show (1 - PY 1) * (1 - PY 1 - 1 / 2) = ((1 - PY 1) / 2) * (1 - 2 * PY 1) by ring,
      Real.sqrt_mul (by linarith)]; ring
  · obtain ⟨hc00, hc01, hc10, hc11⟩ := ccOptimalCoupling_fin_two_of_fst_le hPY (by linarith)
    rw [hc00, hc01, hc10, hc11, min_eq_left (by linarith), ccHellingerFun_apply,
      show PY 1 = 1 - PY 0 by linarith, mul_zero, Real.sqrt_zero, add_zero,
      Real.sqrt_mul_self (hPY.nonneg 0), show (1 - PY 0) * (1 / 2 : ℝ) = (1 - PY 0) / 2 by ring,
      show (1 - PY 0) * (1 - PY 0 - 1 / 2) = ((1 - PY 0) / 2) * (1 - 2 * PY 0) by ring,
      Real.sqrt_mul (by linarith)]; ring
/-- Single-step Hellinger affinity $g(\tilde{p}) / \sqrt{2}$ with $\tilde{p} \in [0, 1 / 2]$. -/
theorem hellingerAffinity_ccWatermarkKernel_fin_two [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {QX : X → ℝ} (hQX : IsProbDist QX) (b : X → Fin 2) :
    0 ≤ min (partitionDist QX b 0) (partitionDist QX b 1) ∧
      min (partitionDist QX b 0) (partitionDist QX b 1) ≤ 1 / 2 ∧
      hellingerAffinity
        (isProbDist_jointWatermarkDist isProbDist_unifProbDist
          (isDiscreteMarkovKernel_ccWatermarkKernel hQX b)).toPMF.toMeasure
        (isProbDist_indepJointDist hQX isProbDist_unifProbDist).toPMF.toMeasure =
        ccHellingerFun (min (partitionDist QX b 0) (partitionDist QX b 1)) / Real.sqrt 2 := by
  have hPY := isProbDist_partitionDist hQX b; have hsum := fin_two_prob_sum hPY
  refine ⟨le_min (hPY.nonneg 0) (hPY.nonneg 1), by
    rcases le_total (partitionDist QX b 0) (partitionDist QX b 1) with h | h <;>
      [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith, ?_⟩
  have hP1 := isProbDist_jointWatermarkDist (isProbDist_unifProbDist (S := Fin 2))
    (isDiscreteMarkovKernel_ccWatermarkKernel hQX b)
  have hP0 := isProbDist_indepJointDist hQX (isProbDist_unifProbDist (S := Fin 2))
  rw [hellingerAffinity_eq_sum_sqrt]
  simp_rw [hP1.measureReal_toMeasure_toPMF_singleton, hP0.measureReal_toMeasure_toPMF_singleton]
  exact sum_sqrt_ccWatermarkKernel_fin_two hQX b
private lemma hellingerAffinity_pi_fin {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) : hellingerAffinity (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) =
      hellingerAffinity μ ν ^ n := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [hellingerAffinity_eq_sum_sqrt, hellingerAffinity_eq_sum_sqrt]
  calc ∑ seq : Fin n → α,
        Real.sqrt ((Measure.pi fun _ ↦ μ).real {seq} * (Measure.pi fun _ ↦ ν).real {seq})
      = ∑ seq : Fin n → α, ∏ i : Fin n, Real.sqrt (μ.real {seq i} * ν.real {seq i}) :=
        Finset.sum_congr rfl fun seq _ ↦ by
          rw [← sampleMeasure_def, ← sampleMeasure_def, sampleMeasure_real_singleton,
            sampleMeasure_real_singleton, ← Finset.prod_mul_distrib,
            Real.sqrt_prod _ fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg]
    _ = (∑ a : α, Real.sqrt (μ.real {a} * ν.real {a})) ^ n := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) ↦ Real.sqrt (μ.real {a} * ν.real {a})),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private lemma rpow_two_neg_half_add_one (n : ℕ) (g : ℝ) :
    (1 / 2 : ℝ) * (g / Real.sqrt 2) ^ n = (2 : ℝ) ^ (-(((n : ℝ) / 2) + 1)) * g ^ n := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hpow : ((Real.sqrt 2)⁻¹) ^ n = (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow 2, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le,
      ← Real.rpow_neg h2pos.le]; congr 1; ring
  calc (1 / 2 : ℝ) * (g / Real.sqrt 2) ^ n
      = (2 : ℝ) ^ (-1 : ℝ) * (((Real.sqrt 2)⁻¹) ^ n * g ^ n) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, div_eq_mul_inv, mul_pow,
          mul_comm (g ^ n)]
    _ = (2 : ℝ) ^ (-(((n : ℝ) / 2) + 1)) * g ^ n := by
        rw [hpow, ← mul_assoc, ← Real.rpow_add h2pos]; congr 2; ring
/-- Non-asymptotic lower and upper Hellinger bounds on the $n$-step binary CC detection rate. -/
theorem seqCCOptDetectionProb_bounds [Fintype X] {QX : X → ℝ} (hQX : IsProbDist QX)
    (b : X → Fin 2) (n : ℕ) :
    let p_tilde := min (partitionDist QX b 0) (partitionDist QX b 1)
    1 - (2 : ℝ) ^ (-(((n : ℝ) / 2) + 1)) * ccHellingerFun p_tilde ^ n ≤
        seqCCOptDetectionProb n QX b ∧
      seqCCOptDetectionProb n QX b ≤
        (1 / 2 : ℝ) * (1 + Real.sqrt (1 - (ccHellingerFun p_tilde ^ 2 / 2) ^ n)) := by
  classical
  intro p_tilde; let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let QX' : Fin (Fintype.card X) → ℝ := QX ∘ e.symm; let b' := b ∘ e.symm
  have hQX' : IsProbDist QX' := hQX.comp_equiv e.symm
  have hpart : partitionDist QX' b' = partitionDist QX b := by
    ext s; rw [partitionDist_apply, partitionDist_apply, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : b x = s
      · rw [Set.indicator_of_mem (by simpa [b'] using hx), Set.indicator_of_mem hx]; simp [QX']
      · rw [Set.indicator_of_notMem (by simpa [b'] using hx), Set.indicator_of_notMem hx]
  have hwm (s : Fin 2) (x : X) : ccWatermarkKernel QX' b' s (e x) = ccWatermarkKernel QX b s x := by
    simp [ccWatermarkKernel_apply, QX', b', hpart]
  have hseq : seqCCOptDetectionProb n QX b = seqCCOptDetectionProb n QX' b' := by
    rw [seqCCOptDetectionProb_apply, seqCCOptDetectionProb_apply]
    congr 2; rw [finTvDist_apply, finTvDist_apply]
    let ep : (Fin n → Fin (Fintype.card X) × Fin 2) ≃ (Fin n → X × Fin 2) :=
      { toFun := fun seq i ↦ (e.symm (seq i).1, (seq i).2)
        invFun := fun seq i ↦ (e (seq i).1, (seq i).2)
        left_inv := fun seq ↦ by ext i <;> simp, right_inv := fun seq ↦ by ext i <;> simp }
    rw [← Equiv.sum_comp ep]; congr 1; refine Finset.sum_congr rfl fun seq _ ↦ ?_
    simp only [iidJointDist_apply, jointWatermarkDist_apply, indepJointDist_apply, ep,
      Equiv.coe_fn_mk]
    have hp1 : (∏ i : Fin n, unifProbDist (Fin 2) (seq i).2 *
          ccWatermarkKernel QX b (seq i).2 (e.symm (seq i).1)) =
        ∏ i : Fin n, unifProbDist (Fin 2) (seq i).2 *
          ccWatermarkKernel QX' b' (seq i).2 (seq i).1 :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← hwm (seq i).2 (e.symm (seq i).1), e.apply_symm_apply]
    rw [hp1]; rfl
  have hP1 := isProbDist_jointWatermarkDist (isProbDist_unifProbDist (S := Fin 2))
    (isDiscreteMarkovKernel_ccWatermarkKernel hQX' b')
  have hP0 := isProbDist_indepJointDist hQX' (isProbDist_unifProbDist (S := Fin 2))
  set μ₁ := hP1.toPMF.toMeasure; set μ₀ := hP0.toPMF.toMeasure
  have haff : hellingerAffinity μ₁ μ₀ = ccHellingerFun p_tilde / Real.sqrt 2 := by
    rw [← show min (partitionDist QX' b' 0) (partitionDist QX' b' 1) = p_tilde by rw [hpart]]
    exact (hellingerAffinity_ccWatermarkKernel_fin_two hQX' b').2.2
  rw [hseq, seqCCOptDetectionProb_apply, finTvDist_iidJointDist_eq_probTvDist_pi n hP1 hP0]
  refine ⟨?_, ?_⟩
  · have hlo := one_sub_pow_hellingerAffinity_le_probTvDist_pi μ₁ μ₀ n
    have hrpow := rpow_two_neg_half_add_one n (ccHellingerFun p_tilde); rw [haff] at hlo; linarith
  · set P := Measure.pi fun _ : Fin n ↦ μ₁; set Q := Measure.pi fun _ : Fin n ↦ μ₀
    have hlc := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity P Q
    have hpi : hellingerAffinity P Q ^ 2 = (ccHellingerFun p_tilde ^ 2 / 2) ^ n := by
      rw [hellingerAffinity_pi_fin μ₁ μ₀ n, haff, ← pow_mul, mul_comm n 2, pow_mul, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : probTvDist P Q ^ 2 ≤ 1 - (ccHellingerFun p_tilde ^ 2 / 2) ^ n := by
      rw [probTvDist_def]; rw [hpi] at hlc; linarith
    have htv_le : probTvDist P Q ≤ Real.sqrt (1 - (ccHellingerFun p_tilde ^ 2 / 2) ^ n) := by
      rw [← Real.sqrt_sq (probTvDist_nonneg P Q)]; exact Real.sqrt_le_sqrt hsq
    linarith
end Papers.arxiv_2505_08878
