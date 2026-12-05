module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.ConditionalExpectation

/-!
# Discrete-Time Martingale Maximal and Rescaled Burkholder–Davis–Gundy Bounds

Formalization under standard Lean axioms of the discrete-time martingale maximal inequalities,
Burkholder $L^q$ inequality, and rescaled Burkholder–Davis–Gundy maximal tail bounds from
Appendix A.2 and Appendix C.1 of Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, and
Jose Blanchet, *Robust equilibria in continuous games: From strategic to dynamic robustness*
(`arXiv:2512.08138v1`).

## Main declarations

- **Doob maximal tail inequalities**:
  `Papers.«arxiv-2512.08138».prob_partialSups_norm_gt_le`,
  `Papers.«arxiv-2512.08138».prob_partialSups_abs_gt_le`,
  `Papers.«arxiv-2512.08138».prob_partialSups_gt_le_doob_l1`.
- **Burkholder $L^q$ inequality and rescaled maximal tail bounds**:
  `Papers.«arxiv-2512.08138».integral_abs_martingale_rpow_le`,
  `Papers.«arxiv-2512.08138».bdgTailConst`,
  `Papers.«arxiv-2512.08138».bdgTailConst_def`,
  `Papers.«arxiv-2512.08138».bdgTailConst_pos`,
  `Papers.«arxiv-2512.08138».prob_partialSups_rescaled_martingale_gt_le`,
  `Papers.«arxiv-2512.08138».prob_partialSups_inner_rescaled_martingale_gt_le`,
  `Papers.«arxiv-2512.08138».prob_partialSups_norm_rescaled_martingale_gt_le`.

## Source correspondence

- `Appendix/App-Mirror.tex` (§A.2, lines 209–226): `\cref{thm:Doob}`, `\cref{thm:BDG}`.
- `Appendix/App-Dynamic.tex` (§C.1, lines 78–124): `\cref{lem:BDG}` and equations
  `\eqref{eq:Doob-1}`, `\eqref{eq:BDG-1}`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Section 1: Doob Maximal Tail Inequalities -/

/-- Doob's maximal tail inequality for a Banach-space-valued discrete-time martingale `S` on a
finite measure space: for every threshold `t > 0` and horizon `n : ℕ`, the measure of the event
`{ω | t < sup_{k ≤ n} ‖S k ω‖}` is bounded above by `(∫ ω, ‖S n ω‖ ∂μ) / t`. -/
theorem prob_partialSups_norm_gt_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → E} (hS : Martingale S ℱ μ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    μ.real {ω | t < partialSups (fun k ω' ↦ ‖S k ω'‖) n ω} ≤ (∫ ω, ‖S n ω‖ ∂μ) / t := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ‖S k ω‖
  let ε : ℝ≥0 := ⟨t, ht.le⟩
  have hY : Submartingale Y ℱ μ := hS.submartingale_convex_comp
      (convexOn_norm convex_univ) continuous_norm fun k ↦ (hS.integrable k).norm
  have hmax :=
      hY.mul_measure_partialSups_ge_le_setIntegral (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) n ε
  have hsub : {ω | t < partialSups Y n ω} ⊆ {ω | (ε : ℝ) ≤ partialSups Y n ω} :=
    fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω
  have hmeas_le : (ε : ℝ≥0∞) * μ {ω | t < partialSups Y n ω} ≤
      (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups Y n ω} := by gcongr
  have hmeas_le' : ENNReal.ofReal t * μ {ω | t < partialSups Y n ω} ≤
      (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups Y n ω} := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
    exact hmeas_le
  have hint_le : ∫ ω in {ω | (ε : ℝ) ≤ partialSups Y n ω}, Y n ω ∂μ ≤ ∫ ω, Y n ω ∂μ :=
      setIntegral_le_integral (hS.integrable n).norm (.of_forall fun _ ↦ norm_nonneg _)
  have henn := hmeas_le'.trans (hmax.trans (ENNReal.ofReal_le_ofReal hint_le))
  refine (le_div_iff₀' ht).mpr ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _),
    ENNReal.ofReal_mul ht.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact henn

/-- Doob's maximal tail inequality for a real-valued discrete-time martingale `S` on a finite
measure space: for every threshold `t > 0` and horizon `n : ℕ`, the measure of
`{ω | t < sup_{k ≤ n} |S k ω|}` is at most `(∫ ω, |S n ω| ∂μ) / t`. -/
theorem prob_partialSups_abs_gt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    μ.real {ω | t < partialSups (fun k ω' ↦ |S k ω'|) n ω} ≤ (∫ ω, |S n ω| ∂μ) / t := by
  simpa only [Real.norm_eq_abs] using prob_partialSups_norm_gt_le hS ht n

/-- Doob's $L \log L$ maximal tail inequality for an a.e. nonnegative real-valued martingale `S`
on a finite measure space with `S n * log (S n)` integrable. -/
theorem prob_partialSups_gt_le_doob_l1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ)
    {n : ℕ} (hSn : 0 ≤ᵐ[μ] S n) (hint : Integrable (fun ω ↦ S n ω * Real.log (S n ω)) μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < partialSups S n ω} ≤ ((Real.exp 1 / (Real.exp 1 - 1)) *
        (∫ ω, S n ω * Real.log (S n ω) ∂μ + ∫ ω, S 0 ω ∂μ -
          ∫ ω, S 0 ω * Real.log (S 0 ω) ∂μ)) / t := by
  have hS0 : 0 ≤ᵐ[μ] S 0 := by
    filter_upwards [hS.condExp_ae_eq (Nat.zero_le n), condExp_nonneg (m := ℱ 0) hSn]
      with ω he hce
    simpa only [he] using hce
  have hsup_nn : 0 ≤ᵐ[μ] partialSups S n :=
      hS0.mono fun ω hω ↦ hω.trans (le_partialSups_of_le S (Nat.zero_le n) ω)
  have hsub : {ω | t < partialSups S n ω} ⊆ {ω | t ≤ partialSups S n ω} :=
    fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω
  exact (le_div_iff₀' ht).mpr (((mul_le_mul_of_nonneg_left (measureReal_mono hsub) ht.le).trans
      (mul_meas_ge_le_integral_of_nonneg hsup_nn
        (hS.submartingale.integrable_partialSups n) t)).trans
      (hS.integral_partialSups_le_doob_l1 hSn hint))

/-! ### Section 2: Burkholder's Inequality and Rescaled Maximal Tail Bounds -/

private lemma integrable_of_integrable_norm_rpow {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup F] {f : Ω → F}
    (hf_sm : AEStronglyMeasurable f μ) {q : ℝ} (hq : 1 ≤ q)
    (hf_int : Integrable (fun ω ↦ ‖f ω‖ ^ q) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf_int).mono' hf_sm (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]; rcases le_total ‖f ω‖ 1 with hle | hge
  · linarith [Real.rpow_nonneg (norm_nonneg (f ω)) q]
  · linarith [show ‖f ω‖ ≤ ‖f ω‖ ^ q by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hq]
private lemma martingale_sum_of_diff {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → F} (hD_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k, Integrable (D k) μ) (hD_ce : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, D k ω) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun n ↦ ?_)
    (fun n ↦ integrable_finsetSum (Finset.range n) fun k _ ↦ hD_int k) (fun i ↦ ?_)
  · rw [show (fun ω ↦ ∑ k ∈ Finset.range n, D k ω) = ∑ k ∈ Finset.range n, D k by ext; simp]
    exact Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦
      (hD_sm k).mono (ℱ.mono (Finset.mem_range.mp hk))
  · have hdiff : (fun ω ↦ ∑ k ∈ Finset.range (i + 1), D k ω) -
        (fun ω ↦ ∑ k ∈ Finset.range i, D k ω) = D i := by ext ω; simp [Finset.sum_range_succ]
    exact hdiff ▸ hD_ce i
private lemma quadraticVariation_sum_of_diff {Ω F : Type*} [NormedAddCommGroup F]
    (D : ℕ → Ω → F) (n : ℕ) (ω : Ω) :
    quadraticVariation (fun m ω' ↦ ∑ k ∈ Finset.range m, D k ω') n ω =
      ∑ k ∈ Finset.range n, ‖D k ω‖ ^ 2 := by
  rw [quadraticVariation_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- Burkholder's $L^q$ inequality for discrete-time real martingale difference partial sums:
for an adapted integrable martingale difference sequence `D` and `1 ≤ q`, the $q$-th moment of
`|∑ k < n, D k ω|` is bounded by `discreteBdgConst q` times the `(q / 2)`-th moment of the
quadratic variation `∑ k < n, D k ω ^ 2`. -/
theorem integral_abs_martingale_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    (hD_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) (hD_int : ∀ k, Integrable (D k) μ)
    (hD_ce : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) {q : ℝ} (hq : 1 ≤ q) (n : ℕ)
    (hquad : Integrable (fun ω ↦ (∑ k ∈ Finset.range n, D k ω ^ 2) ^ (q / 2)) μ) :
    ∫ ω, |∑ k ∈ Finset.range n, D k ω| ^ q ∂μ ≤
      discreteBdgConst q * ∫ ω, (∑ k ∈ Finset.range n, D k ω ^ 2) ^ (q / 2) ∂μ := by
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, D k ω
  have hqv : ∀ ω, quadraticVariation S n ω = ∑ k ∈ Finset.range n, D k ω ^ 2 := fun ω ↦ by
    simpa [S, Real.norm_eq_abs, sq_abs] using quadraticVariation_sum_of_diff D n ω
  have hquad' : Integrable (fun ω ↦ quadraticVariation S n ω ^ (q / 2)) μ :=
    hquad.congr (.of_forall fun ω ↦ by dsimp only; rw [hqv ω])
  simpa only [S, hqv] using (martingale_sum_of_diff hD_sm hD_int
    hD_ce).integral_abs_rpow_le_quadraticVariation (.of_forall fun _ ↦ by simp) hq n hquad'

/-- Explicit tail constant `discreteBdgConst q / c ^ q` for rescaled Burkholder–Davis–Gundy
maximal tail inequalities with threshold factor `c` and moment exponent `q`. -/
noncomputable def bdgTailConst (c q : ℝ) : ℝ := discreteBdgConst q / c ^ q
/-- Definitional unfolding of `bdgTailConst`. -/
theorem bdgTailConst_def (c q : ℝ) : bdgTailConst c q = discreteBdgConst q / c ^ q := by rfl
/-- Strict positivity of `bdgTailConst c q` whenever `0 < c`. -/
theorem bdgTailConst_pos {c : ℝ} (hc : 0 < c) (q : ℝ) : 0 < bdgTailConst c q := by
  rw [bdgTailConst_def]; exact div_pos (discreteBdgConst_pos q) (Real.rpow_pos_of_pos hc q)

private lemma sum_rpow_le_card_mul_sum_rpow {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (f : ι → ℝ) (hf : ∀ k ∈ s, 0 ≤ f k) {p : ℝ} (hp : 1 ≤ p) :
    (∑ k ∈ s, f k) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ k ∈ s, f k ^ p := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
  have hsum_w : ∑ _k ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hconv := (convexOn_rpow hp).map_sum_le (fun _ _ ↦ inv_nonneg.2 hcard_pos.le) hsum_w
      (fun k hk ↦ Set.mem_Ici.mpr (hf k hk))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  rw [Real.mul_rpow (inv_nonneg.2 hcard_pos.le) (Finset.sum_nonneg hf)] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_pos_of_pos hcard_pos p).le
  rw [← mul_assoc, ← Real.mul_rpow hcard_pos.le (inv_nonneg.2 hcard_pos.le),
    mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow, one_mul, ← mul_assoc] at hmul
  rw [Real.rpow_sub hcard_pos, Real.rpow_one, div_eq_mul_inv]; exact hmul

/-- Rescaled Burkholder–Davis–Gundy maximal tail inequality for real martingale difference
sequences: if `ξ k` is `ℱ (k + 1)`-measurable with `μ[ξ k | ℱ k] =ᵐ[μ] 0` and
`∫ ω, |ξ k ω| ^ q ∂μ ≤ σ k ^ q` for `2 ≤ q`, then for any `γ > 0`, `c > 0`, `μ_exp : ℝ`, and
`0 < n`, the tail measure of `sup_{m ≤ n} |γ * ∑ k < m, ξ k ω| > c * (γ * n) ^ μ_exp` is at most
`bdgTailConst c q * (γ ^ (q * (1 - μ_exp)) * ∑ k < n, σ k ^ q) / n ^ (1 + q * (μ_exp - 1 / 2))`. -/
theorem prob_partialSups_rescaled_martingale_gt_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    (hξ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ_ce : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    {q : ℝ} (hq : 2 ≤ q) (hξ_int : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ q) μ)
    {σ : ℕ → ℝ} (hξ_bd : ∀ k, ∫ ω, |ξ k ω| ^ q ∂μ ≤ σ k ^ q)
    {γ μ_exp c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    μ.real {ω | c * (γ * n) ^ μ_exp <
        partialSups (fun m ω' ↦ |γ * ∑ k ∈ Finset.range m, ξ k ω'|) n ω} ≤
      bdgTailConst c q * (γ ^ (q * (1 - μ_exp)) * ∑ k ∈ Finset.range n, σ k ^ q) /
        (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2)) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : (1 : ℝ) ≤ q / 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hξ_int1 : ∀ k, Integrable (ξ k) μ := fun k ↦ integrable_of_integrable_norm_rpow
      ((hξ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable hq1 (by simpa using hξ_int k)
  let D : ℕ → Ω → ℝ := fun k ω ↦ γ * ξ k ω
  let M : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, D k ω
  have hM : Martingale M ℱ μ := martingale_sum_of_diff (fun k ↦ (hξ_sm k).const_mul γ)
      (fun k ↦ (hξ_int1 k).const_mul γ) fun k ↦ (condExp_smul γ (ξ k) (ℱ k)).trans
      ((hξ_ce k).mono fun ω hω ↦ by simp [hω])
  have hqv_eq : ∀ ω, quadraticVariation M n ω = γ ^ 2 * ∑ k ∈ Finset.range n, ξ k ω ^ 2 :=
    fun ω ↦ by rw [quadraticVariation_sum_of_diff D n ω]; simp [D, mul_pow, ← Finset.mul_sum]
  have hqv_pt : ∀ ω, quadraticVariation M n ω ^ (q / 2) ≤
      γ ^ q * (n : ℝ) ^ (q / 2 - 1) * ∑ k ∈ Finset.range n, |ξ k ω| ^ q := fun ω ↦ by
    rw [hqv_eq ω, Real.mul_rpow (sq_nonneg γ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      show (γ ^ 2) ^ (q / 2) = γ ^ q by
        rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le]; congr 1; ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hγ.le q)
    have hsum_eq : ∑ k ∈ Finset.range n, (ξ k ω ^ 2) ^ (q / 2) =
        ∑ k ∈ Finset.range n, |ξ k ω| ^ q := Finset.sum_congr rfl fun k _ ↦ by
      rw [← sq_abs (ξ k ω), ← Real.rpow_natCast |ξ k ω| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    simpa only [Finset.card_range, hsum_eq] using sum_rpow_le_card_mul_sum_rpow (Finset.range n)
      (by simpa using hn) (fun k ↦ ξ k ω ^ 2) (fun _ _ ↦ sq_nonneg _) hq2
  have hsum_int : Integrable (fun ω ↦
      γ ^ q * (n : ℝ) ^ (q / 2 - 1) * ∑ k ∈ Finset.range n, |ξ k ω| ^ q) μ :=
    (integrable_finsetSum (Finset.range n) fun k _ ↦ hξ_int k).const_mul _
  have hqv_int : Integrable (fun ω ↦ quadraticVariation M n ω ^ (q / 2)) μ := by
    have h1 : StronglyMeasurable (quadraticVariation M n) := by
      rw [show quadraticVariation M n = fun ω ↦ γ ^ 2 * ∑ k ∈ Finset.range n, ξ k ω ^ 2
        from funext hqv_eq]
      simp_rw [show ∀ ω, ∑ k ∈ Finset.range n, ξ k ω ^ 2 =
        (∑ k ∈ Finset.range n, fun ω' ↦ ξ k ω' ^ 2) ω from fun ω ↦ by simp]
      exact (Finset.stronglyMeasurable_sum (Finset.range n) fun k _ ↦
        ((hξ_sm k).mono (ℱ.le (k + 1))).pow 2).const_mul _
    exact hsum_int.mono'
      ((continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).comp_stronglyMeasurable
        h1).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg M n ω) _)]
          exact hqv_pt ω)
  have hbdg : ∫ ω, partialSups (fun m ω' ↦ |M m ω'|) n ω ^ q ∂μ ≤
      discreteBdgConst q * (γ ^ q * (n : ℝ) ^ (q / 2 - 1) * ∑ k ∈ Finset.range n, σ k ^ q) := by
    refine (hM.integral_partialSups_abs_rpow_le_quadraticVariation (.of_forall fun _ ↦ by simp [M])
      hq1 n hqv_int).trans (mul_le_mul_of_nonneg_left ?_ (discreteBdgConst_pos q).le)
    refine (integral_mono hqv_int hsum_int hqv_pt).trans ?_
    rw [integral_const_mul, integral_finsetSum (Finset.range n) fun k _ ↦ hξ_int k]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hξ_bd k) (by positivity)
  have hU_int : Integrable (fun ω ↦ partialSups (fun m ω' ↦ |M m ω'|) n ω ^ q) μ := by
    have hsup_sm : StronglyMeasurable (partialSups (fun m ω' ↦ |M m ω'|) n) := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦
        continuous_abs.comp_stronglyMeasurable ((hM.stronglyMeasurable k).mono (ℱ.le k))
    have hsumD : Integrable (fun ω ↦ (n : ℝ) ^ (q - 1) * ∑ k ∈ Finset.range n, |D k ω| ^ q) μ :=
      (integrable_finsetSum (Finset.range n) fun k _ ↦ by
        simpa [D, abs_mul, Real.mul_rpow (abs_nonneg γ) (abs_nonneg _)] using
          (hξ_int k).const_mul (|γ| ^ q)).const_mul _
    refine hsumD.mono' (hsup_sm.measurable.pow_const q).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ partialSups (fun m ω' ↦ |M m ω'|) n ω :=
        (abs_nonneg _).trans (le_partialSups_of_le (fun m ω' ↦ |M m ω'|) (Nat.zero_le n) ω)
    have hle_sum : partialSups (fun m ω' ↦ |M m ω'|) n ω ≤ ∑ k ∈ Finset.range n, |D k ω| := by
      rw [Pi.partialSups_apply]
      exact partialSups_le _ _ _ fun m hm ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ abs_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn q)]
    refine (Real.rpow_le_rpow hnn hle_sum hq0.le).trans ?_
    simpa only [Finset.card_range] using sum_rpow_le_card_mul_sum_rpow (Finset.range n)
      (by simpa using hn) (fun k ↦ |D k ω|) (fun _ _ ↦ abs_nonneg _) hq1
  let thresh : ℝ := c * (γ * n) ^ μ_exp
  have hthresh_pos : 0 < thresh := mul_pos hc (Real.rpow_pos_of_pos (mul_pos hγ hn_pos) μ_exp)
  have hpow_pos : 0 < thresh ^ q := Real.rpow_pos_of_pos hthresh_pos q
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ Real.rpow_nonneg
    ((abs_nonneg _).trans (le_partialSups_of_le (fun m ω' ↦ |M m ω'|) (Nat.zero_le n) ω)) q)
    hU_int (thresh ^ q)
  rw [show (fun m ω' ↦ |γ * ∑ k ∈ Finset.range m, ξ k ω'|) = fun m ω' ↦ |M m ω'| from by
    ext m ω'; simp [M, D, Finset.mul_sum]]
  have hsub : {ω | thresh < partialSups (fun m ω' ↦ |M m ω'|) n ω} ⊆
      {ω | thresh ^ q ≤ partialSups (fun m ω' ↦ |M m ω'|) n ω ^ q} := fun _ hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.rpow_le_rpow hthresh_pos.le hω.le hq0.le
  refine ((le_div_iff₀' hpow_pos).mpr ((mul_le_mul_of_nonneg_left (measureReal_mono hsub)
    hpow_pos.le).trans (hmarkov.trans hbdg))).trans_eq ?_
  have hthresh_pow : thresh ^ q = c ^ q * γ ^ (q * μ_exp) * (n : ℝ) ^ (q * μ_exp) := by
    dsimp only [thresh]
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (mul_pos hγ hn_pos).le μ_exp),
      Real.mul_rpow hγ.le hn_pos.le, Real.mul_rpow (Real.rpow_nonneg hγ.le μ_exp)
      (Real.rpow_nonneg hn_pos.le μ_exp), ← Real.rpow_mul hγ.le, ← Real.rpow_mul hn_pos.le,
      mul_comm μ_exp q, ← mul_assoc]
  rw [hthresh_pow, bdgTailConst_def]
  calc (discreteBdgConst q * (γ ^ q * (n : ℝ) ^ (q / 2 - 1) * ∑ k ∈ Finset.range n, σ k ^ q)) /
        (c ^ q * γ ^ (q * μ_exp) * (n : ℝ) ^ (q * μ_exp))
      = (discreteBdgConst q / c ^ q) * ((γ ^ q / γ ^ (q * μ_exp)) *
          ∑ k ∈ Finset.range n, σ k ^ q) *
          ((n : ℝ) ^ (q / 2 - 1) / (n : ℝ) ^ (q * μ_exp)) := by ring
    _ = (discreteBdgConst q / c ^ q) * (γ ^ (q * (1 - μ_exp)) * ∑ k ∈ Finset.range n, σ k ^ q) /
          (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2)) := by
        rw [← Real.rpow_sub hγ, show q - q * μ_exp = q * (1 - μ_exp) by ring,
          ← Real.rpow_sub hn_pos, show q / 2 - 1 - q * μ_exp = -(1 + q * (μ_exp - 1 / 2)) by ring,
          Real.rpow_neg hn_pos.le, ← div_eq_mul_inv _ ((n : ℝ) ^ _)]

/-- Directional inner-product rescaled Burkholder–Davis–Gundy maximal tail inequality in a
finite-dimensional real inner product space `F`: for any vector `z : F` with `‖z‖ ≤ 1`,
`sup_{m ≤ n} |⟪γ • ∑ k < m, U k ω, z⟫_ℝ|` satisfies the scalar rescaled BDG tail bound. -/
theorem prob_partialSups_inner_rescaled_martingale_gt_le {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, μ[U k | ℱ k] =ᵐ[μ] 0)
    {q : ℝ} (hq : 2 ≤ q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) μ)
    {σ : ℕ → ℝ} (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂μ ≤ σ k ^ q)
    {z : F} (hz : ‖z‖ ≤ 1) {γ μ_exp c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    μ.real {ω | c * (γ * n) ^ μ_exp <
        partialSups (fun m ω' ↦ |⟪γ • ∑ k ∈ Finset.range m, U k ω', z⟫_ℝ|) n ω} ≤
      bdgTailConst c q * (γ ^ (q * (1 - μ_exp)) * ∑ k ∈ Finset.range n, σ k ^ q) /
        (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let L : F →L[ℝ] ℝ := (innerSL ℝ).flip z
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ ⟪U k ω, z⟫_ℝ
  have hξ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k) :=
      fun k ↦ L.continuous.comp_stronglyMeasurable (hU_sm k)
  have hU_int1 : ∀ k, Integrable (U k) μ := fun k ↦ integrable_of_integrable_norm_rpow
      ((hU_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by linarith) (hU_int k)
  have hξ_ce : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0 :=
      fun k ↦ (L.comp_condExp_comm (hU_int1 k) (m := ℱ k)).symm.trans
      ((hU_ce k).mono fun ω hω ↦ by simp [L, hω])
  have hpt : ∀ k ω, |ξ k ω| ^ q ≤ ‖U k ω‖ ^ q := fun k ω ↦ Real.rpow_le_rpow (abs_nonneg _)
    ((abs_real_inner_le_norm (U k ω) z).trans (mul_le_of_le_one_right (norm_nonneg _) hz))
    (by linarith)
  have hξ_int : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ q) μ := fun k ↦
    (hU_int k).mono' ((continuous_abs.comp_stronglyMeasurable
      ((hξ_sm k).mono (ℱ.le (k + 1)))).measurable.pow_const q).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
        exact hpt k ω)
  rw [show (fun m ω' ↦ |⟪γ • ∑ k ∈ Finset.range m, U k ω', z⟫_ℝ|) =
      fun m ω' ↦ |γ * ∑ k ∈ Finset.range m, ξ k ω'| from by
    ext m ω'; simp [ξ, inner_smul_left, sum_inner, Finset.mul_sum]]
  exact prob_partialSups_rescaled_martingale_gt_le hξ_sm hξ_ce hq hξ_int
    (fun k ↦ (integral_mono (hξ_int k) (hU_int k) (hpt k)).trans (hU_bd k)) hγ hc hn

/-- Norm-valued rescaled Burkholder–Davis–Gundy maximal tail inequality in a finite-dimensional
real inner product space `F`, obtained by a union bound over an orthonormal basis of `F`. -/
theorem prob_partialSups_norm_rescaled_martingale_gt_le {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, μ[U k | ℱ k] =ᵐ[μ] 0)
    {q : ℝ} (hq : 2 ≤ q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) μ)
    {σ : ℕ → ℝ} (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂μ ≤ σ k ^ q)
    {γ μ_exp c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    μ.real {ω | c * (γ * n) ^ μ_exp <
        partialSups (fun m ω' ↦ ‖γ • ∑ k ∈ Finset.range m, U k ω'‖) n ω} ≤
      (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
        (γ ^ (q * (1 - μ_exp)) * ∑ k ∈ Finset.range n, σ k ^ q) /
          (n : ℝ) ^ (1 + q * (μ_exp - 1 / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hd : Module.finrank ℝ F = 0
  · have : Subsingleton F := Module.finrank_zero_iff.mp hd
    have hthresh : 0 < c * (γ * n) ^ μ_exp :=
      mul_pos hc (Real.rpow_pos_of_pos (mul_pos hγ hn_pos) μ_exp)
    have hempty : {ω | c * (γ * n) ^ μ_exp <
        partialSups (fun m ω' ↦ ‖γ • ∑ k ∈ Finset.range m, U k ω'‖) n ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h0 : partialSups (fun m ω' ↦ ‖γ • ∑ k ∈ Finset.range m, U k ω'‖) n ω = 0 := by
        rw [Pi.partialSups_apply, partialSups_apply]
        exact le_antisymm (Finset.sup'_le _ _ fun m _ ↦ by
          rw [Subsingleton.elim (γ • ∑ k ∈ Finset.range m, U k ω) 0, norm_zero])
          ((norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖γ • ∑ k ∈ Finset.range m, U k ω‖)
            (Finset.mem_Iic.mpr (Nat.zero_le n))))
      exact h0 ▸ hthresh.le
    rw [hempty, measureReal_empty, hd, Nat.cast_zero, Real.zero_rpow (by linarith)]
    simp
  · have hd_pos : 0 < Module.finrank ℝ F := Nat.pos_of_ne_zero hd
    have hd_real : (0 : ℝ) < Module.finrank ℝ F := Nat.cast_pos.mpr hd_pos
    let b := stdOrthonormalBasis ℝ F
    let c' : ℝ := c / Real.sqrt (Module.finrank ℝ F)
    have hc' : 0 < c' := div_pos hc (Real.sqrt_pos.mpr hd_real)
    have hnorm_le : ∀ v : F, ∃ i : Fin (Module.finrank ℝ F),
        ‖v‖ ≤ Real.sqrt (Module.finrank ℝ F) * |⟪v, b i⟫_ℝ| := fun v ↦ by
      have hsq : ‖v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ F), |⟪v, b i⟫_ℝ| ^ 2 := by
        rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin (Module.finrank ℝ F))).Nonempty) fun i ↦ |⟪v, b i⟫_ℝ|
      have hsum_le : ∑ i : Fin (Module.finrank ℝ F), |⟪v, b i⟫_ℝ| ^ 2 ≤
          (Module.finrank ℝ F : ℝ) * |⟪v, b i₀⟫_ℝ| ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _)
          (hi₀ ▸ Finset.le_sup' (fun j ↦ |⟪v, b j⟫_ℝ|) (Finset.mem_univ i)) 2).trans_eq
          (by simp [nsmul_eq_mul])
      refine ⟨i₀, ?_⟩
      have hsqrt := Real.sqrt_le_sqrt (hsq ▸ hsum_le)
      rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul hd_real.le, Real.sqrt_sq (abs_nonneg _)]
        at hsqrt
    have hunion : {ω | c * (γ * n) ^ μ_exp <
        partialSups (fun m ω' ↦ ‖γ • ∑ k ∈ Finset.range m, U k ω'‖) n ω} ⊆
        ⋃ i : Fin (Module.finrank ℝ F), {ω | c' * (γ * n) ^ μ_exp <
          partialSups (fun m ω' ↦ |⟪γ • ∑ k ∈ Finset.range m, U k ω', b i⟫_ℝ|) n ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, Pi.partialSups_apply, partialSups_apply, Finset.lt_sup'_iff] at hω
      rcases hω with ⟨m, hm, hm_gt⟩
      obtain ⟨i, hi⟩ := hnorm_le (γ • ∑ k ∈ Finset.range m, U k ω)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [Set.mem_ofPred_eq, Pi.partialSups_apply, partialSups_apply, Finset.lt_sup'_iff]
      refine ⟨m, hm, ?_⟩
      have hlt := hm_gt.trans_le hi; dsimp only [c']
      rwa [div_mul_eq_mul_div, div_lt_iff₀' (Real.sqrt_pos.mpr hd_real)]
    have hsum_terms := ((measureReal_mono hunion).trans (measureReal_iUnion_fintype_le
        (μ := μ) fun i ↦ {ω | c' * (γ * n) ^ μ_exp <
        partialSups (fun m ω' ↦ |⟪γ • ∑ k ∈ Finset.range m, U k ω', b i⟫_ℝ|) n ω})).trans
      ((Finset.sum_le_sum fun i _ ↦ prob_partialSups_inner_rescaled_martingale_gt_le
        hU_sm hU_ce hq hU_int hU_bd (b.orthonormal.1 i).le hγ hc' hn).trans_eq
        (by simp [nsmul_eq_mul]; rfl))
    have hconst_eq : (Module.finrank ℝ F : ℝ) * bdgTailConst c' q =
        (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q := by
      rw [bdgTailConst_def, bdgTailConst_def]; dsimp only [c']
      have hsqrt_pos : 0 < Real.sqrt (Module.finrank ℝ F) := Real.sqrt_pos.mpr hd_real
      rw [Real.div_rpow hc.le hsqrt_pos.le q,
        show (Real.sqrt (Module.finrank ℝ F)) ^ q = (Module.finrank ℝ F : ℝ) ^ (q / 2) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_real.le, one_div_mul_eq_div]]
      have hd_pow : (Module.finrank ℝ F : ℝ) * (Module.finrank ℝ F : ℝ) ^ (q / 2) =
          (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Module.finrank ℝ F : ℝ)]
        rw [← Real.rpow_add hd_real]
      calc (Module.finrank ℝ F : ℝ) *
            (discreteBdgConst q / (c ^ q / (Module.finrank ℝ F : ℝ) ^ (q / 2)))
          = ((Module.finrank ℝ F : ℝ) * (Module.finrank ℝ F : ℝ) ^ (q / 2)) *
              (discreteBdgConst q / c ^ q) := by field_simp
        _ = (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * (discreteBdgConst q / c ^ q) := by rw [hd_pow]
    refine hsum_terms.trans_eq ?_
    rw [mul_div_assoc, ← mul_assoc (Module.finrank ℝ F : ℝ), hconst_eq, ← mul_div_assoc]
    norm_num

end Papers.arxiv_2512_08138
