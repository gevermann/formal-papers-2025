module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.Independence.BorelCantelli
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Almost Complete Convergence, Kolmogorov Entropy, Small-Ball Bounds, and Bernstein Net Engine

This module develops the probabilistic and metric-entropy infrastructure in Lean with standard
axioms for the uniform convergence theory of bias-reduced functional nonparametric estimators in
Melanie Birke and Tim Greger, *Bias Reduction for nonparametric Estimators applied to functional
Data Analysis* (`arXiv:2511.16389v1`):
1. **Almost complete convergence**: `TendstoAlmostCompletely` and `IsBigOAlmostCompletely`
   ($O_{\mathrm{a.co.}}$), Borel–Cantelli almost-sure bridges, algebraic closure, and guarded
   scalar and supremum ratio transfer lemmas.
2. **Kolmogorov $\varepsilon$-entropy**: `kolmogorovEntropy` ($\Psi_S(\varepsilon) =
   \log N_\varepsilon(S)$), finite internal $\varepsilon$-nets for totally bounded sets, and
   one-dimensional grid covers and monotone bracketing nets on $[-M, M]$.
3. **Uniform small-ball control**: `UniformSmallBallControl` ($B_1$), mean-value linear bound
   $\ell(h) \le M_\ell h$, uniform kernel expectation sandwich, and asymptotic small-ball ratio
   bound $\sup_{\chi \in S} \tau_{0,\chi}(s) \le (\kappa_2 / \kappa_1)\nu_0(s)$.
4. **Finite-net Bernstein engine**: raw-to-centered Bernstein moment bridge, entropy summability
   under conditions $B_3$, $B_5$, and $B_5'$, and the master i.i.d. finite-net Bernstein theorem.

## Main declarations

* `Papers.«arxiv-2511.16389».TendstoAlmostCompletely`,
  `Papers.«arxiv-2511.16389».IsBigOAlmostCompletely`,
  `Papers.«arxiv-2511.16389».IsBigOAlmostCompletely.div_of_denom_sub`,
  `Papers.«arxiv-2511.16389».IsBigOAlmostCompletely.sSup_abs_div_of_denom_sub`,
  `Papers.«arxiv-2511.16389».IsBigOAlmostCompletely.sSup_abs_one_sub_div_of_denom_sub`.
* `Papers.«arxiv-2511.16389».kolmogorovEntropy`,
  `Papers.«arxiv-2511.16389».exists_finset_cover_card_le_exp_kolmogorovEntropy`,
  `Papers.«arxiv-2511.16389».exists_finset_cover_Icc_card_le`,
  `Papers.«arxiv-2511.16389».exists_finset_bracket_Icc_card_le`.
* `Papers.«arxiv-2511.16389».UniformSmallBallControl`,
  `Papers.«arxiv-2511.16389».UniformSmallBallControl.exists_linear_upper_bound`,
  `Papers.«arxiv-2511.16389».UniformSmallBallControl.exists_div_le_mul_div_ell`,
  `Papers.«arxiv-2511.16389».UniformSmallBallControl.integral_kernel_sandwich`,
  `Papers.«arxiv-2511.16389».UniformSmallBallControl.iSup_tau_le_div_mul_nu`.
* `Papers.«arxiv-2511.16389».hasBernsteinMomentBound_sub_integral_of_raw_moments`,
  `Papers.«arxiv-2511.16389».summable_exp_entropy_of_B3`,
  `Papers.«arxiv-2511.16389».exists_summable_rpow_mul_exp_entropy_of_B5`,
  `Papers.«arxiv-2511.16389».exists_summable_div_sq_mul_exp_entropy_of_B5_prime`,
  `Papers.«arxiv-2511.16389».isBigOAlmostCompletely_finset_sup_abs_empirical_sub`.

## Source correspondence

* `biasreduct_check.2_eingereicht.tex`, Section 3.4 (lines 489–607)
  and Appendix A.4 (`ProofGKR`, lines 872–900): conditions $B_1$, $B_3$, $B_5$, $B_5'$,
  equation `EWAbschatzung` (line 511), small-ball ratio bound (line 514), and Theorems
  3.10 (`GKT`), 3.11 (`GLTVF`), and 3.12 (`GLTD`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_16389

/-! ### 1. Ferraty–Vieu almost complete convergence (`TendstoAlmostCompletely` and $O_{a.co.}$) -/

section AlmostComplete

private lemma summable_of_nonneg_of_eventually_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun k ↦ hf (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hg))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost complete convergence to zero (`Z n → 0` a.co. under `P`): for every `ε > 0`,
`fun n ↦ P.real {ω | ε < |Z n ω|}` is summable. -/
def TendstoAlmostCompletely (P : Measure Ω) (Z : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Summable (fun n ↦ P.real {ω | ε < |Z n ω|})

/-- Definitional unfolding of `TendstoAlmostCompletely`. -/
lemma tendstoAlmostCompletely_def (P : Measure Ω) (Z : ℕ → Ω → ℝ) :
    TendstoAlmostCompletely P Z = ∀ ε : ℝ, 0 < ε → Summable (fun n ↦ P.real {ω | ε < |Z n ω|}) := by
  rfl

/-- Characterization of `TendstoAlmostCompletely`. -/
@[simp, grind =]
lemma tendstoAlmostCompletely_iff {P : Measure Ω} {Z : ℕ → Ω → ℝ} :
    TendstoAlmostCompletely P Z ↔ ∀ ε : ℝ, 0 < ε → Summable (fun n ↦ P.real {ω | ε < |Z n ω|}) := by
  rfl

/-- Ferraty–Vieu almost-complete big-$O$ relation (`Z = O_{a.co.}(u)` under `P`). -/
def IsBigOAlmostCompletely (P : Measure Ω) (Z : ℕ → Ω → ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Summable (fun n ↦ P.real {ω | C * u n < |Z n ω|})

/-- Definitional unfolding of `IsBigOAlmostCompletely`. -/
lemma isBigOAlmostCompletely_def (P : Measure Ω) (Z : ℕ → Ω → ℝ) (u : ℕ → ℝ) :
    IsBigOAlmostCompletely P Z u =
      ∃ C : ℝ, 0 < C ∧ Summable (fun n ↦ P.real {ω | C * u n < |Z n ω|}) := by rfl

/-- Characterization of `IsBigOAlmostCompletely`. -/
@[simp, grind =]
lemma isBigOAlmostCompletely_iff {P : Measure Ω} {Z : ℕ → Ω → ℝ} {u : ℕ → ℝ} :
    IsBigOAlmostCompletely P Z u ↔
      ∃ C : ℝ, 0 < C ∧ Summable (fun n ↦ P.real {ω | C * u n < |Z n ω|}) := by rfl

/-- First Borel–Cantelli bridge: almost complete convergence to `0` implies a.s. convergence. -/
theorem TendstoAlmostCompletely.ae_tendsto_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} (h : TendstoAlmostCompletely P Z) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 0) := by
  have hcount : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Z n ω| ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hsum := (tsum_measure_ne_top_iff_summable_measureReal
      (fun n ↦ {ω | ((k : ℝ) + 1)⁻¹ < |Z n ω|})).mpr (h _ (inv_pos.mpr (by positivity)))
    filter_upwards [ae_eventually_notMem hsum] with ω hω using hω.mono fun _ hn ↦ not_lt.mp hn
  filter_upwards [ae_all_iff.mpr hcount] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hk_lt : ((k : ℝ) + 1)⁻¹ < ε := by rw [inv_lt_comm₀ (by positivity) hε]; linarith
  rcases Filter.eventually_atTop.mp (hω k) with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).trans_lt hk_lt⟩

/-- First Borel–Cantelli bridge: `IsBigOAlmostCompletely P Z u` implies a.s. `|Z n ω| ≤ C * u n`
eventually for some `C > 0`. -/
theorem IsBigOAlmostCompletely.ae_eventually_le {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} {u : ℕ → ℝ} (h : IsBigOAlmostCompletely P Z u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Z n ω| ≤ C * u n := by
  obtain ⟨C, hC, hsum⟩ := h
  have hbc := ae_eventually_notMem ((tsum_measure_ne_top_iff_summable_measureReal
    (fun n ↦ {ω | C * u n < |Z n ω|})).mpr hsum)
  exact ⟨C, hC, hbc.mono fun _ hω ↦ hω.mono fun _ hn ↦ not_lt.mp hn⟩

/-- If `Z` is `O_{a.co.}(u)` and `u n → 0`, then `Z` converges almost completely to `0`. -/
theorem IsBigOAlmostCompletely.tendstoAlmostCompletely_of_tendsto_zero {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} {u : ℕ → ℝ} (hZ : IsBigOAlmostCompletely P Z u)
    (hu : Tendsto u atTop (𝓝 0)) : TendstoAlmostCompletely P Z := by
  obtain ⟨C, _, hsum⟩ := hZ; intro ε hε
  have hCu : Tendsto (fun n ↦ C * u n) atTop (𝓝 0) := by simpa [mul_zero] using hu.const_mul C
  refine summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hCu.eventually (gt_mem_nhds hε)] with n hn
  exact measureReal_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hn.trans hω)

/-- Deterministic eventually bounded sequences `|Z n ω| ≤ M * u n` (`0 ≤ M`, `0 ≤ u n` eventually)
satisfy `IsBigOAlmostCompletely P Z u`. -/
theorem IsBigOAlmostCompletely.of_eventually_le {P : Measure Ω} {Z : ℕ → Ω → ℝ} {u : ℕ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hle : ∀ᶠ n in atTop, ∀ ω, |Z n ω| ≤ M * u n) : IsBigOAlmostCompletely P Z u := by
  refine ⟨M + 1, by linarith, summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg)
    ?_ summable_zero⟩
  filter_upwards [hu, hle] with n hun hZn
  rw [show {ω : Ω | (M + 1) * u n < |Z n ω|} = ∅ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; linarith [hZn ω]]
  simp

/-- The zero process is `O_{a.co.}(u)` whenever `0 ≤ u n` eventually. -/
theorem IsBigOAlmostCompletely.zero {P : Measure Ω} {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    IsBigOAlmostCompletely P (fun _ _ ↦ 0) u :=
  IsBigOAlmostCompletely.of_eventually_le le_rfl hu (Eventually.of_forall fun _ _ ↦ by simp)

/-- Pointwise absolute-value domination preserves `IsBigOAlmostCompletely`. -/
theorem IsBigOAlmostCompletely.mono_abs {P : Measure Ω} [IsFiniteMeasure P]
    {Z₁ Z₂ : ℕ → Ω → ℝ} {u : ℕ → ℝ} (hZ₂ : IsBigOAlmostCompletely P Z₂ u)
    (hle : ∀ᶠ n in atTop, ∀ ω, |Z₁ n ω| ≤ |Z₂ n ω|) : IsBigOAlmostCompletely P Z₁ u := by
  obtain ⟨C, hC, hsum⟩ := hZ₂
  refine ⟨C, hC, summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ hsum⟩
  filter_upwards [hle] with n hn
  exact measureReal_mono (ofPred_subset_ofPred.mpr fun ω hω ↦ hω.trans_le (hn ω))

/-- Rate domination `u₁ n ≤ K * u₂ n` (`0 < K`) transfers `O_{a.co.}(u₁)` to `O_{a.co.}(u₂)`. -/
theorem IsBigOAlmostCompletely.mono_right {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} {u₁ u₂ : ℕ → ℝ} (hZ : IsBigOAlmostCompletely P Z u₁)
    {K : ℝ} (hK : 0 < K) (hu : ∀ᶠ n in atTop, u₁ n ≤ K * u₂ n) :
    IsBigOAlmostCompletely P Z u₂ := by
  obtain ⟨C, hC, hsum⟩ := hZ
  refine ⟨C * K, mul_pos hC hK,
    summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ hsum⟩
  filter_upwards [hu] with n hn
  exact measureReal_mono (ofPred_subset_ofPred.mpr fun _ hω ↦
    ((mul_le_mul_of_nonneg_left hn hC.le).trans_eq (mul_assoc C K (u₂ n)).symm).trans_lt hω)

/-- Additive closure of `IsBigOAlmostCompletely` on a finite measure space. -/
theorem IsBigOAlmostCompletely.add {P : Measure Ω} [IsFiniteMeasure P]
    {Z₁ Z₂ : ℕ → Ω → ℝ} {u : ℕ → ℝ} (h₁ : IsBigOAlmostCompletely P Z₁ u)
    (h₂ : IsBigOAlmostCompletely P Z₂ u) :
    IsBigOAlmostCompletely P (fun n ω ↦ Z₁ n ω + Z₂ n ω) u := by
  obtain ⟨C₁, hC₁, hsum₁⟩ := h₁; obtain ⟨C₂, hC₂, hsum₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (s₂ := {ω | C₁ * u n < |Z₁ n ω|} ∪ {ω | C₂ * u n < |Z₂ n ω|})
      fun ω hω ↦ ?_).trans (measureReal_union_le _ _)) (hsum₁.add hsum₂)⟩
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hnot; linarith [abs_add_le (Z₁ n ω) (Z₂ n ω), hnot.1, hnot.2]

/-- Scalar multiplication closure of `IsBigOAlmostCompletely` when `0 ≤ u n` eventually. -/
theorem IsBigOAlmostCompletely.const_mul {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} {u : ℕ → ℝ} (hZ : IsBigOAlmostCompletely P Z u)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n) (c : ℝ) :
    IsBigOAlmostCompletely P (fun n ω ↦ c * Z n ω) u := by
  by_cases hc : c = 0
  · subst hc; simpa only [zero_mul] using IsBigOAlmostCompletely.zero hu
  · obtain ⟨C, hC, hsum⟩ := hZ
    refine ⟨|c| * C, mul_pos (abs_pos.mpr hc) hC, Summable.of_nonneg_of_le
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono (ofPred_subset_ofPred.mpr
        fun _ hω ↦ ?_)) hsum⟩
    rw [abs_mul, mul_assoc] at hω; exact lt_of_mul_lt_mul_left hω (abs_nonneg c)

/-- Finite-sum closure of `IsBigOAlmostCompletely` over an arbitrary `Finset ι`. -/
theorem IsBigOAlmostCompletely.finset_sum {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*}
    (s : Finset ι) {Z : ι → ℕ → Ω → ℝ} {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hZ : ∀ i ∈ s, IsBigOAlmostCompletely P (Z i) u) :
    IsBigOAlmostCompletely P (fun n ω ↦ ∑ i ∈ s, Z i n ω) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBigOAlmostCompletely.zero hu
  | @insert a s ha ih =>
    rw [show (fun n ω ↦ ∑ i ∈ insert a s, Z i n ω) =
      fun n ω ↦ Z a n ω + ∑ i ∈ s, Z i n ω by ext; exact Finset.sum_insert ha]
    exact (hZ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi))

/-- Weighted finite-sum closure of `IsBigOAlmostCompletely`. -/
theorem IsBigOAlmostCompletely.finset_sum_mul {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*}
    (s : Finset ι) (g : ι → ℝ) {Z : ι → ℕ → Ω → ℝ} {u : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 ≤ u n) (hZ : ∀ i ∈ s, IsBigOAlmostCompletely P (Z i) u) :
    IsBigOAlmostCompletely P (fun n ω ↦ ∑ i ∈ s, g i * Z i n ω) u :=
  IsBigOAlmostCompletely.finset_sum s hu fun i hi ↦ (hZ i hi).const_mul hu (g i)

/-- Guarded ratio transfer for `IsBigOAlmostCompletely`: if `N` and `D - μD` are `O_{a.co.}(u)`
with `u n → 0`, `0 ≤ u n`, and `c₀ ≤ μD n` (`c₀ > 0`), then `N / D` is `O_{a.co.}(u)`. -/
theorem IsBigOAlmostCompletely.div_of_denom_sub {P : Measure Ω} [IsFiniteMeasure P]
    {N D : ℕ → Ω → ℝ} {μD u : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hμD : ∀ᶠ n in atTop, c₀ ≤ μD n)
    (hN : IsBigOAlmostCompletely P N u)
    (hD : IsBigOAlmostCompletely P (fun n ω ↦ D n ω - μD n) u)
    (hu0 : Tendsto u atTop (𝓝 0)) (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable (fun n ↦ P.real {ω | D n ω ≤ c₀ / 2}) ∧
      IsBigOAlmostCompletely P (fun n ω ↦ if D n ω = 0 then 0 else N n ω / D n ω) u ∧
      IsBigOAlmostCompletely P (fun n ω ↦ N n ω / D n ω) u := by
  obtain ⟨C_N, hCN, hsumN⟩ := hN; obtain ⟨C_D, hCD, hsumD⟩ := hD
  have hCDu : Tendsto (fun n ↦ C_D * u n) atTop (𝓝 0) := by simpa [mul_zero] using hu0.const_mul C_D
  have hev_small : ∀ᶠ n in atTop, C_D * u n < c₀ / 2 := hCDu.eventually (gt_mem_nhds (half_pos hc₀))
  have hsum_bad : Summable (fun n ↦ P.real {ω | D n ω ≤ c₀ / 2}) := by
    refine summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ hsumD
    filter_upwards [hμD, hev_small] with n hμn hsmall
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq] at hω ⊢
    exact hsmall.trans_le ((by linarith : c₀ / 2 ≤ μD n - D n ω).trans
      (by rw [abs_sub_comm]; exact le_abs_self _))
  have hdiv : IsBigOAlmostCompletely P (fun n ω ↦ N n ω / D n ω) u := by
    refine ⟨(2 / c₀) * C_N, by positivity,
      summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ (hsumD.add hsumN)⟩
    filter_upwards [hμD, hev_small, hu_nn] with n hμn hsmall _
    refine (measureReal_mono (s₂ := {ω | C_D * u n < |D n ω - μD n|} ∪
      {ω | C_N * u n < |N n ω|}) fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hnot
    have hD_lb : c₀ / 2 ≤ D n ω := by linarith [(abs_le.mp hnot.1).1, hsmall.le, hμn]
    have hquot : |N n ω / D n ω| ≤ (2 / c₀) * C_N * u n := by
      rw [abs_div, abs_of_pos ((half_pos hc₀).trans_le hD_lb)]
      exact (div_le_div₀ (by positivity) hnot.2 (half_pos hc₀) hD_lb).trans_eq (by ring)
    linarith
  have hguard : (fun n ω ↦ if D n ω = 0 then 0 else N n ω / D n ω) = fun n ω ↦ N n ω / D n ω := by
    ext n ω; split_ifs with h0 <;> simp [h0]
  exact ⟨hsum_bad, hguard.symm ▸ hdiv, hdiv⟩

/-- Uniform deterministic ratio bound on `R_D ≤ c₀ / 2` over any nonempty set `S`. -/
theorem sSup_ratio_le_of_denom_sub_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    {N D μD : α → ℝ} {R_N R_D c₀ : ℝ} (hc₀ : 0 < c₀) (hRD_le : R_D ≤ c₀ / 2)
    (hμD : ∀ a ∈ S, c₀ ≤ μD a) (hD : ∀ a ∈ S, |D a - μD a| ≤ R_D) (hN : ∀ a ∈ S, |N a| ≤ R_N) :
    (∀ a ∈ S, c₀ / 2 ≤ D a) ∧ BddAbove ((fun a ↦ |if D a = 0 then 0 else N a / D a|) '' S) ∧
      sSup ((fun a ↦ |if D a = 0 then 0 else N a / D a|) '' S) ≤ (2 / c₀) * R_N ∧
      BddAbove ((fun a ↦ |(1 - D a / μD a) / (D a / μD a)|) '' S) ∧
      sSup ((fun a ↦ |(1 - D a / μD a) / (D a / μD a)|) '' S) ≤ (2 / c₀) * R_D := by
  obtain ⟨a₀, ha₀⟩ := hS
  have hRN_nn : 0 ≤ R_N := (abs_nonneg (N a₀)).trans (hN a₀ ha₀)
  have hRD_nn : 0 ≤ R_D := (abs_nonneg (D a₀ - μD a₀)).trans (hD a₀ ha₀)
  have hD_lb : ∀ a ∈ S, c₀ / 2 ≤ D a := fun a ha ↦ by
    linarith [(abs_le.mp (hD a ha)).1, hRD_le, hμD a ha]
  have hbnd₁ : ∀ a ∈ S, |if D a = 0 then 0 else N a / D a| ≤ (2 / c₀) * R_N := fun a ha ↦ by
    have hDa_pos : 0 < D a := (half_pos hc₀).trans_le (hD_lb a ha)
    split_ifs with h0; · linarith
    rw [abs_div, abs_of_pos hDa_pos]
    exact (div_le_div₀ hRN_nn (hN a ha) (half_pos hc₀) (hD_lb a ha)).trans_eq (by ring)
  have hbnd₂ : ∀ a ∈ S, |(1 - D a / μD a) / (D a / μD a)| ≤ (2 / c₀) * R_D := fun a ha ↦ by
    have hDa_pos : 0 < D a := (half_pos hc₀).trans_le (hD_lb a ha)
    have hμa_pos : 0 < μD a := hc₀.trans_le (hμD a ha)
    rw [show (1 - D a / μD a) / (D a / μD a) = (μD a - D a) / D a by
        field_simp [hDa_pos.ne', hμa_pos.ne'], abs_div, abs_sub_comm, abs_of_pos hDa_pos]
    exact (div_le_div₀ hRD_nn (hD a ha) (half_pos hc₀) (hD_lb a ha)).trans_eq (by ring)
  exact ⟨hD_lb, ⟨(2 / c₀) * R_N, by rintro _ ⟨a, ha, rfl⟩; exact hbnd₁ a ha⟩,
    csSup_le ⟨_, mem_image_of_mem _ ha₀⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hbnd₁ a ha),
    ⟨(2 / c₀) * R_D, by rintro _ ⟨a, ha, rfl⟩; exact hbnd₂ a ha⟩,
    csSup_le ⟨_, mem_image_of_mem _ ha₀⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hbnd₂ a ha)⟩

/-- Uniform supremum ratio transfer for `IsBigOAlmostCompletely` over any nonempty set `S`. -/
theorem IsBigOAlmostCompletely.sSup_abs_div_of_denom_sub {P : Measure Ω} [IsFiniteMeasure P]
    {α : Type*} {S : Set α} (hS : S.Nonempty) {N D : ℕ → α → Ω → ℝ} {μD : ℕ → α → ℝ}
    {R_N R_D : ℕ → Ω → ℝ} {u : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hμD : ∀ᶠ n in atTop, ∀ a ∈ S, c₀ ≤ μD n a)
    (hD : ∀ᶠ n in atTop, ∀ ω, ∀ a ∈ S, |D n a ω - μD n a| ≤ R_D n ω)
    (hN : ∀ᶠ n in atTop, ∀ ω, ∀ a ∈ S, |N n a ω| ≤ R_N n ω)
    (hRD : IsBigOAlmostCompletely P R_D u) (hRN : IsBigOAlmostCompletely P R_N u)
    (hu0 : Tendsto u atTop (𝓝 0)) (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun a ↦ |if D n a ω = 0 then 0 else N n a ω / D n a ω|) '' S)) u := by
  obtain ⟨C_N, hCN, hsumN⟩ := hRN; obtain ⟨C_D, hCD, hsumD⟩ := hRD
  have hCDu : Tendsto (fun n ↦ C_D * u n) atTop (𝓝 0) := by simpa [mul_zero] using hu0.const_mul C_D
  refine ⟨(2 / c₀) * C_N, by positivity,
    summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ (hsumD.add hsumN)⟩
  filter_upwards [hμD, hD, hN, hCDu.eventually (gt_mem_nhds (half_pos hc₀)), hu_nn] with
    n hμn hDn hNn hsmall _
  let f : Ω → α → ℝ := fun ω a ↦ |if D n a ω = 0 then 0 else N n a ω / D n a ω|
  refine (measureReal_mono (s₂ := {ω | C_D * u n < |R_D n ω|} ∪ {ω | C_N * u n < |R_N n ω|})
    fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨_, hbdd, hsup, _, _⟩ := sSup_ratio_le_of_denom_sub_le hS hc₀
    ((le_abs_self _).trans (hnot.1.trans hsmall.le)) hμn (hDn ω) (hNn ω)
  have hRN_le : (2 / c₀) * R_N n ω ≤ (2 / c₀) * C_N * u n :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnot.2) (by positivity)).trans_eq (by ring)
  obtain ⟨a₀, ha₀⟩ := hS
  rw [abs_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd (mem_image_of_mem (f ω) ha₀)))] at hω
  change _ < sSup ((fun a ↦ |if D n a ω = 0 then 0 else N n a ω / D n a ω|) '' S) at hω
  linarith

/-- Uniform supremum transfer for `sSup ((fun a ↦ |(1 - D / μD) / (D / μD)|) '' S)`. -/
theorem IsBigOAlmostCompletely.sSup_abs_one_sub_div_of_denom_sub {P : Measure Ω}
    [IsFiniteMeasure P] {α : Type*} {S : Set α} (hS : S.Nonempty)
    {D : ℕ → α → Ω → ℝ} {μD : ℕ → α → ℝ} {R_D : ℕ → Ω → ℝ} {u : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hμD : ∀ᶠ n in atTop, ∀ a ∈ S, c₀ ≤ μD n a)
    (hD : ∀ᶠ n in atTop, ∀ ω, ∀ a ∈ S, |D n a ω - μD n a| ≤ R_D n ω)
    (hRD : IsBigOAlmostCompletely P R_D u)
    (hu0 : Tendsto u atTop (𝓝 0)) (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun a ↦ |(1 - D n a ω / μD n a) / (D n a ω / μD n a)|) '' S)) u := by
  obtain ⟨C_D, hCD, hsumD⟩ := hRD
  have hCDu : Tendsto (fun n ↦ C_D * u n) atTop (𝓝 0) := by simpa [mul_zero] using hu0.const_mul C_D
  refine ⟨(2 / c₀) * C_D, by positivity,
    summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) ?_ hsumD⟩
  filter_upwards [hμD, hD, hCDu.eventually (gt_mem_nhds (half_pos hc₀)), hu_nn] with
    n hμn hDn hsmall _
  let g : Ω → α → ℝ := fun ω a ↦ |(1 - D n a ω / μD n a) / (D n a ω / μD n a)|
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hnot
  obtain ⟨_, _, _, hbdd, hsup⟩ := sSup_ratio_le_of_denom_sub_le (N := fun _ ↦ 0) (R_N := 0)
    hS hc₀ ((le_abs_self _).trans (hnot.trans hsmall.le)) hμn (hDn ω) (fun _ _ ↦ by simp)
  have hRD_u : (2 / c₀) * R_D n ω ≤ (2 / c₀) * C_D * u n :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnot) (by positivity)).trans_eq (by ring)
  obtain ⟨a₀, ha₀⟩ := hS
  rw [abs_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd (mem_image_of_mem (g ω) ha₀)))] at hω
  change _ < sSup ((fun a ↦ |(1 - D n a ω / μD n a) / (D n a ω / μD n a)|) '' S) at hω
  linarith

end AlmostComplete

/-! ### 2. Kolmogorov $\varepsilon$-entropy and finite metric covers -/

section KolmogorovEntropy

/-- Kolmogorov's `ε`-entropy `Ψ_S(ε) = log N_ε(S)` of a subset `S` of a pseudo-metric space `E`,
defined via `Metric.coveringNumber` for `ε > 0` and set to `0` for `ε ≤ 0` (and when the covering
number is `0` or `⊤` via `ENat.toNat`). -/
noncomputable def kolmogorovEntropy {E : Type*} [PseudoMetricSpace E] (S : Set E) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Real.log (((Metric.coveringNumber ⟨ε, h.le⟩ S).toNat : ℝ)) else 0

/-- Definitional unfolding of `kolmogorovEntropy`. -/
lemma kolmogorovEntropy_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (ε : ℝ) :
    kolmogorovEntropy S ε =
      if h : 0 < ε then Real.log (((Metric.coveringNumber ⟨ε, h.le⟩ S).toNat : ℝ)) else 0 := by rfl

/-- Evaluation of `kolmogorovEntropy S ε` for positive radius `ε > 0`. -/
lemma kolmogorovEntropy_of_pos {E : Type*} [PseudoMetricSpace E] (S : Set E) {ε : ℝ}
    (hε : 0 < ε) :
    kolmogorovEntropy S ε = Real.log (((Metric.coveringNumber ⟨ε, hε.le⟩ S).toNat : ℝ)) := by
  rw [kolmogorovEntropy_def]; split_ifs; rfl

/-- Evaluation of `kolmogorovEntropy S ε` for nonpositive radius `ε ≤ 0`. -/
@[simp, grind =]
lemma kolmogorovEntropy_of_nonpos {E : Type*} [PseudoMetricSpace E] (S : Set E) {ε : ℝ}
    (hε : ε ≤ 0) : kolmogorovEntropy S ε = 0 := by
  rw [kolmogorovEntropy_def]; split_ifs with hlt; · linarith
  rfl

/-- Nonnegativity `0 ≤ kolmogorovEntropy S ε` for all sets `S` and radii `ε`. -/
theorem kolmogorovEntropy_nonneg {E : Type*} [PseudoMetricSpace E] (S : Set E) (ε : ℝ) :
    0 ≤ kolmogorovEntropy S ε := by
  rw [kolmogorovEntropy_def]
  split_ifs with hε
  · set m : ℕ := (Metric.coveringNumber ⟨ε, hε.le⟩ S).toNat
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hm)
  · exact le_rfl

/-- Every nonempty totally bounded subset `S` of a pseudo-metric space admits, for every `ε > 0`,
a nonempty finite internal `ε`-net `C : Finset E` (`↑C ⊆ S`) of exact cardinality
`Real.exp (kolmogorovEntropy S ε)`. -/
theorem exists_finset_cover_card_le_exp_kolmogorovEntropy {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS_tb : TotallyBounded S) (hS_ne : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset E, (↑C : Set E) ⊆ S ∧ (∀ x ∈ S, ∃ c ∈ C, dist x c ≤ ε) ∧
      C.Nonempty ∧ (C.card : ℝ) = Real.exp (kolmogorovEntropy S ε) ∧
      (C.card : ℝ) ≤ Real.exp (kolmogorovEntropy S ε) := by
  let ε_nn : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨N₀, hN₀_sub, hN₀_fin, hN₀_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded
    (ne_of_gt (show (0 : ℝ≥0) < ε_nn from hε)) hS_tb
  have hne_top : Metric.coveringNumber ε_nn S ≠ ⊤ :=
    ne_top_of_le_ne_top hN₀_fin.encard_lt_top.ne (hN₀_cov.coveringNumber_le_encard hN₀_sub)
  have hcov : Metric.IsCover ε_nn S (Metric.minimalCover ε_nn S) :=
    Metric.isCover_minimalCover hne_top
  let C : Finset E := (Metric.finite_minimalCover (ε := ε_nn) (A := S)).toFinset
  have hC_coe : (↑C : Set E) = Metric.minimalCover ε_nn S := Set.Finite.coe_toFinset _
  have hC_ne : C.Nonempty := Finset.coe_nonempty.mp (hC_coe ▸ hcov.nonempty hS_ne)
  have hC_dist : ∀ x ∈ S, ∃ c ∈ C, dist x c ≤ ε := fun x hx ↦ by
    have hmem := Metric.isCover_iff_subset_iUnion_closedBall.mp hcov hx
    simp only [mem_iUnion, Metric.mem_closedBall, exists_prop] at hmem
    obtain ⟨c, hc, hdist⟩ := hmem
    exact ⟨c, Finset.mem_coe.mp (hC_coe ▸ hc), hdist⟩
  have hcard_enat : (C.card : ℕ∞) = Metric.coveringNumber ε_nn S := by
    rw [← Set.encard_coe_eq_coe_finsetCard C, hC_coe, Metric.encard_minimalCover hne_top]
  have htoNat : (Metric.coveringNumber ε_nn S).toNat = C.card := by
    rw [← hcard_enat, ENat.toNat_natCast]
  have hexp : (C.card : ℝ) = Real.exp (kolmogorovEntropy S ε) := by
    rw [kolmogorovEntropy_of_pos S hε, htoNat, Real.exp_log (Nat.cast_pos.mpr hC_ne.card_pos)]
  exact ⟨C, hC_coe ▸ Metric.minimalCover_subset, hC_dist, hC_ne, hexp, hexp.le⟩

/-- Monotone bracketing net on a bounded real subset `S_R ⊆ [-M, M]` (`0 ≤ M`, `0 < δ`): there
exists a nonempty `G : Finset ℝ` contained in `[-M, M]` of cardinality at most `2 * M / δ + 3`
such that every `y ∈ S_R` admits grid points `g_lo, g_hi ∈ G` with `g_lo ≤ y ≤ g_hi` and
`g_hi - g_lo ≤ δ` (in particular `g_hi - g_lo ≤ 2 * δ` and `|y - g_lo| ≤ δ`). -/
theorem exists_finset_bracket_Icc_card_le {S_R : Set ℝ} {M δ : ℝ}
    (hS : S_R ⊆ Set.Icc (-M) M) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, G.Nonempty ∧ (↑G : Set ℝ) ⊆ Set.Icc (-M) M ∧
      (G.card : ℝ) ≤ 2 * M / δ + 3 ∧
      ∀ y ∈ S_R, ∃ g_lo ∈ G, ∃ g_hi ∈ G,
        g_lo ≤ y ∧ y ≤ g_hi ∧ g_hi - g_lo ≤ δ := by
  classical
  let clamp : ℝ → ℝ := fun x ↦ max (-M) (min M x)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc (-M) M := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_mono : Monotone clamp := fun _ _ hx ↦ max_le_max_left (-M) (min_le_min_left M hx)
  have hclamp_id : ∀ y ∈ Set.Icc (-M) M, clamp y = y := fun y hy ↦ by
    dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hclamp_lip : ∀ x d : ℝ, 0 ≤ d → clamp (x + d) - clamp x ≤ d := fun x d hd ↦ by
    dsimp [clamp]
    have h1 : min M (x + d) ≤ min M x + d := by
      rcases le_total M x with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h]; exact min_le_right M (x + d)
    have h2 : max (-M) (min M (x + d)) ≤ max (-M) (min M x) + d :=
      max_le (by linarith [le_max_left (-M) (min M x)])
        (by linarith [le_max_right (-M) (min M x)])
    linarith
  let m : ℕ := Nat.floor (2 * M / δ) + 2
  let raw : ℕ → ℝ := fun j ↦ -M - δ + (j : ℝ) * δ
  let G : Finset ℝ := (Finset.range (m + 1)).image (fun j ↦ clamp (raw j))
  have hG_ne : G.Nonempty := ⟨clamp (raw 0), Finset.mem_image_of_mem _ (by simp)⟩
  have hG_sub : (↑G : Set ℝ) ⊆ Set.Icc (-M) M := fun z hz ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, _, rfl⟩; exact hclamp_mem (raw j)
  have hG_card : (G.card : ℝ) ≤ 2 * M / δ + 3 := by
    have hle_nat : G.card ≤ m + 1 := Finset.card_image_le.trans (by simp)
    have hfloor : (Nat.floor (2 * M / δ) : ℝ) ≤ 2 * M / δ :=
      Nat.floor_le (div_nonneg (by positivity) hδ.le)
    calc (G.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      _ = (Nat.floor (2 * M / δ) : ℝ) + 3 := by dsimp [m]; push_cast; ring
      _ ≤ 2 * M / δ + 3 := by linarith
  refine ⟨G, hG_ne, hG_sub, hG_card, fun y hyS ↦ ?_⟩
  have hy : y ∈ Set.Icc (-M) M := hS hyS
  set t : ℝ := (y + M + δ) / δ
  have ht_nn : 0 ≤ t := div_nonneg (by linarith [hy.1]) hδ.le
  let j : ℕ := Nat.floor t
  have hj_lt_m : j < m := by
    have ht_lt : t < (m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * M / δ)
      have hy_le : t ≤ 2 * M / δ + 1 := by
        dsimp [t]; rw [div_le_iff₀ hδ]
        linarith [hy.2, show (2 * M / δ + 1) * δ = 2 * M + δ by field_simp]
      dsimp [m]; push_cast; linarith
    exact Nat.cast_lt.mp ((Nat.floor_le ht_nn).trans_lt ht_lt)
  have hraw_lo : raw j ≤ y := by
    have hle : (j : ℝ) * δ ≤ y + M + δ := (le_div_iff₀ hδ).mp (Nat.floor_le ht_nn)
    dsimp [raw]; linarith
  have hraw_hi : y ≤ raw (j + 1) := by
    have hlt : y + M + δ < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one t)
    dsimp [raw]; push_cast; linarith
  refine ⟨clamp (raw j), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),
    clamp (raw (j + 1)), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),
    hclamp_id y hy ▸ hclamp_mono hraw_lo, hclamp_id y hy ▸ hclamp_mono hraw_hi, ?_⟩
  rw [show raw (j + 1) = raw j + δ by dsimp [raw]; push_cast; ring]
  exact hclamp_lip (raw j) δ hδ.le

/-- One-dimensional `δ`-net on a bounded real subset `S_R ⊆ [-M, M]` (`0 ≤ M`, `0 < δ`): there
exists a nonempty `G : Finset ℝ` contained in `[-M, M]` of cardinality at most `2 * M / δ + 3`
such that every `y ∈ S_R` admits `g ∈ G` with `|y - g| ≤ δ`. -/
theorem exists_finset_cover_Icc_card_le {S_R : Set ℝ} {M δ : ℝ}
    (hS : S_R ⊆ Set.Icc (-M) M) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, G.Nonempty ∧ (↑G : Set ℝ) ⊆ Set.Icc (-M) M ∧
      (G.card : ℝ) ≤ 2 * M / δ + 3 ∧ ∀ y ∈ S_R, ∃ g ∈ G, |y - g| ≤ δ := by
  obtain ⟨G, hG_ne, hG_sub, hG_card, hbr⟩ := exists_finset_bracket_Icc_card_le hS hM hδ
  refine ⟨G, hG_ne, hG_sub, hG_card, fun y hy ↦ ?_⟩
  obtain ⟨g_lo, hg_lo, _, _, hlo, hhi, hdiff⟩ := hbr y hy
  exact ⟨g_lo, hg_lo, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end KolmogorovEntropy

/-! ### 3. Uniform small-ball control, kernel sandwich, and asymptotic ratio bound -/

section SmallBallControl

/-- Uniform small-ball control for a random element `X₀ : Ω → E` over a subset `S ⊆ E` with
reference function `ℓ : ℝ → ℝ`, asymptotic ratio function `ν₀ : ℝ → ℝ`, and constants
`0 < κ₁ ≤ κ₂`:
- `ℓ 0 = 0`, `ℓ h ≥ 0` for `h ≥ 0`, and `ℓ` has a bounded derivative within `[0, η₀)` on some
  interval `[0, η₀)` (`η₀ > 0`);
- for all `χ ∈ S` and `h > 0`, `κ₁ * ℓ h < P.real {ω | ‖X₀ ω - χ‖ ≤ h} < κ₂ * ℓ h`;
- for all `s ∈ [0, 1]`, `ℓ (h * s) / ℓ h → ν₀ s` as `h → 0⁺`. -/
def UniformSmallBallControl {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (S : Set E) (ℓ ν₀ : ℝ → ℝ) (κ₁ κ₂ : ℝ) : Prop :=
  0 < κ₁ ∧ κ₁ ≤ κ₂ ∧ ℓ 0 = 0 ∧ (∀ h, 0 ≤ h → 0 ≤ ℓ h) ∧
    (∃ η₀ > 0, ∃ M_ℓ ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) η₀,
      HasDerivWithinAt ℓ (derivWithin ℓ (Set.Ico 0 η₀) t) (Set.Ico 0 η₀) t ∧
        |derivWithin ℓ (Set.Ico 0 η₀) t| ≤ M_ℓ) ∧
    (∀ χ ∈ S, ∀ h > 0,
      κ₁ * ℓ h < P.real {ω | ‖X₀ ω - χ‖ ≤ h} ∧ P.real {ω | ‖X₀ ω - χ‖ ≤ h} < κ₂ * ℓ h) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun h ↦ ℓ (h * s) / ℓ h) (𝓝[>] 0) (𝓝 (ν₀ s)))

/-- Definitional unfolding of `UniformSmallBallControl`. -/
lemma uniformSmallBallControl_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (S : Set E) (ℓ ν₀ : ℝ → ℝ) (κ₁ κ₂ : ℝ) :
    UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂ =
      (0 < κ₁ ∧ κ₁ ≤ κ₂ ∧ ℓ 0 = 0 ∧ (∀ h, 0 ≤ h → 0 ≤ ℓ h) ∧
        (∃ η₀ > 0, ∃ M_ℓ ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) η₀,
          HasDerivWithinAt ℓ (derivWithin ℓ (Set.Ico 0 η₀) t) (Set.Ico 0 η₀) t ∧
            |derivWithin ℓ (Set.Ico 0 η₀) t| ≤ M_ℓ) ∧
        (∀ χ ∈ S, ∀ h > 0,
          κ₁ * ℓ h < P.real {ω | ‖X₀ ω - χ‖ ≤ h} ∧ P.real {ω | ‖X₀ ω - χ‖ ≤ h} < κ₂ * ℓ h) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun h ↦ ℓ (h * s) / ℓ h) (𝓝[>] 0) (𝓝 (ν₀ s)))) := by rfl

/-- Characterization of `UniformSmallBallControl`. -/
@[simp, grind =]
lemma uniformSmallBallControl_iff {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {S : Set E} {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} :
    UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂ ↔
      0 < κ₁ ∧ κ₁ ≤ κ₂ ∧ ℓ 0 = 0 ∧ (∀ h, 0 ≤ h → 0 ≤ ℓ h) ∧
        (∃ η₀ > 0, ∃ M_ℓ ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) η₀,
          HasDerivWithinAt ℓ (derivWithin ℓ (Set.Ico 0 η₀) t) (Set.Ico 0 η₀) t ∧
            |derivWithin ℓ (Set.Ico 0 η₀) t| ≤ M_ℓ) ∧
        (∀ χ ∈ S, ∀ h > 0,
          κ₁ * ℓ h < P.real {ω | ‖X₀ ω - χ‖ ≤ h} ∧ P.real {ω | ‖X₀ ω - χ‖ ≤ h} < κ₂ * ℓ h) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun h ↦ ℓ (h * s) / ℓ h) (𝓝[>] 0) (𝓝 (ν₀ s))) := by rfl

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
  {P : Measure Ω} {X₀ : Ω → E} {S : Set E} {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ}

/-- Whenever `S` is nonempty, `UniformSmallBallControl` forces `0 < ℓ h` for all `h > 0`. -/
theorem UniformSmallBallControl.ell_pos (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂)
    (hS : S.Nonempty) {h : ℝ} (hh : 0 < h) : 0 < ℓ h := by
  obtain ⟨χ, hχ⟩ := hS
  exact pos_of_mul_pos_right
    (measureReal_nonneg.trans_lt (hB1.2.2.2.2.2.1 χ hχ h hh).2) (hB1.1.trans_le hB1.2.1).le

/-- Positivity of the small-ball probability `P.real {ω | ‖X₀ ω - χ‖ ≤ h}` for `χ ∈ S`, `h > 0`. -/
theorem UniformSmallBallControl.ball_pos (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂)
    {χ : E} (hχ : χ ∈ S) {h : ℝ} (hh : 0 < h) : 0 < P.real {ω | ‖X₀ ω - χ‖ ≤ h} :=
  (mul_pos hB1.1 (hB1.ell_pos ⟨χ, hχ⟩ hh)).trans (hB1.2.2.2.2.2.1 χ hχ h hh).1

/-- Mean-value linear upper bound: under `UniformSmallBallControl`, there exist `η₀ > 0` and
`M_ℓ > 0` such that `ℓ h ≤ M_ℓ * h` for all `h ∈ (0, η₀)`. -/
theorem UniformSmallBallControl.exists_linear_upper_bound
    (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂) :
    ∃ η₀ > 0, ∃ M_ℓ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) η₀, ℓ h ≤ M_ℓ * h := by
  obtain ⟨η₀, hη₀, M₀, _, hderiv⟩ := hB1.2.2.2.2.1
  refine ⟨η₀, hη₀, M₀ + 1, by linarith, fun h hh ↦ ?_⟩
  have hsub : Set.Icc (0 : ℝ) h ⊆ Set.Ico (0 : ℝ) η₀ := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hh.2⟩
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (C := M₀ + 1)
    (fun t ht ↦ (hderiv t (hsub ht)).1.mono hsub)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; linarith [(hderiv t ⟨ht.1, ht.2.trans hh.2⟩).2])
    h ⟨hh.1.le, le_rfl⟩
  rwa [hB1.2.2.1, sub_zero, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (hB1.2.2.2.1 h hh.1.le)] at hmvt

/-- Reciprocal bandwidth comparison: when `S` is nonempty, there exist `η₀ > 0` and `M_ℓ > 0`
such that `a / h ≤ M_ℓ * a / ℓ h` for all `h ∈ (0, η₀)` and `a ≥ 0` (e.g. `a = log n / n`). -/
theorem UniformSmallBallControl.exists_div_le_mul_div_ell
    (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂) (hS : S.Nonempty) :
    ∃ η₀ > 0, ∃ M_ℓ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) η₀, ∀ a : ℝ, 0 ≤ a →
      a / h ≤ M_ℓ * a / ℓ h := by
  obtain ⟨η₀, hη₀, M_ℓ, hM, hlin⟩ := hB1.exists_linear_upper_bound
  refine ⟨η₀, hη₀, M_ℓ, hM, fun h hh a ha ↦ ?_⟩
  rw [div_le_div_iff₀ hh.1 (hB1.ell_pos hS hh.1)]; nlinarith [hlin h hh]

/-- Under `UniformSmallBallControl` on a finite measure space, `P.real {ω | ‖X₀ ω - χ‖ ≤ 0} = 0`
for every `χ ∈ S` (atomlessness of `X₀` at points of `S`). -/
theorem UniformSmallBallControl.measureReal_ball_zero [IsFiniteMeasure P]
    (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂) {χ : E} (hχ : χ ∈ S) :
    P.real {ω | ‖X₀ ω - χ‖ ≤ 0} = 0 := by
  obtain ⟨η₀, hη₀, M_ℓ, _, hlin⟩ := hB1.exists_linear_upper_bound
  have hκ₂ : 0 < κ₂ := hB1.1.trans_le hB1.2.1
  have hle : ∀ h ∈ Set.Ioo (0 : ℝ) η₀, P.real {ω | ‖X₀ ω - χ‖ ≤ 0} ≤ (κ₂ * M_ℓ) * h :=
    fun h hh ↦ ((measureReal_mono fun _ hω ↦ le_trans hω hh.1.le).trans
      ((hB1.2.2.2.2.2.1 χ hχ h hh.1).2.le.trans
        (mul_le_mul_of_nonneg_left (hlin h hh) hκ₂.le))).trans_eq (by ring)
  have hcont : Continuous (fun h : ℝ ↦ (κ₂ * M_ℓ) * h) := by fun_prop
  have htend : Tendsto (fun h : ℝ ↦ (κ₂ * M_ℓ) * h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_antisymm
    (ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hη₀) hle)) measureReal_nonneg

/-- Uniform kernel expectation sandwich: on a finite measure space, if a measurable kernel `K`
satisfies `0 < c_lo`, `c_lo ≤ K t ≤ c_hi` on `[0, 1]`, and `K t = 0` outside `[0, 1]`, then for
every `χ ∈ S` and `h > 0`, `ω ↦ K (‖X₀ ω - χ‖ / h)` is `P`-integrable and its expectation lies
strictly between `(κ₁ * c_lo) * ℓ h` and `(κ₂ * c_hi) * ℓ h`. -/
theorem UniformSmallBallControl.integral_kernel_sandwich [MeasurableSpace E]
    [OpensMeasurableSpace E] [IsFiniteMeasure P]
    (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂) {K : ℝ → ℝ} {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hK_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, c_lo ≤ K t ∧ K t ≤ c_hi)
    (hK_out : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → K t = 0)
    (hK_meas : Measurable K) (hX₀ : AEMeasurable X₀ P)
    {χ : E} (hχ : χ ∈ S) {h : ℝ} (hh : 0 < h) :
    Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h)) P ∧
      (κ₁ * c_lo) * ℓ h < ∫ ω, K (‖X₀ ω - χ‖ / h) ∂P ∧
      ∫ ω, K (‖X₀ ω - χ‖ / h) ∂P < (κ₂ * c_hi) * ℓ h := by
  have hc_hi : 0 < c_hi :=
    hc_lo.trans_le ((hK_Icc 0 ⟨le_rfl, zero_le_one⟩).1.trans (hK_Icc 0 ⟨le_rfl, zero_le_one⟩).2)
  have hK_bnds : ∀ t, 0 ≤ K t ∧ K t ≤ c_hi := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact ⟨hc_lo.le.trans (hK_Icc t ht).1, (hK_Icc t ht).2⟩
    · rw [hK_out t ht]; exact ⟨le_rfl, hc_hi.le⟩
  let g : Ω → ℝ := fun ω ↦ ‖hX₀.mk X₀ ω - χ‖
  have hg_meas : Measurable g :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp hX₀.measurable_mk
  have hg_ae : (fun ω ↦ ‖X₀ ω - χ‖) =ᵐ[P] g := hX₀.ae_eq_mk.mono fun _ hω ↦ by dsimp [g]; rw [hω]
  let A : Set Ω := {ω | ‖X₀ ω - χ‖ ≤ h}
  let A' : Set Ω := {ω | g ω ≤ h}
  have hA'_meas : MeasurableSet A' := measurableSet_Iic.preimage hg_meas
  have hAA' : P.real A' = P.real A :=
    measureReal_congr (hg_ae.symm.mono fun _ hω ↦ by simp only [A, A', Set.mem_ofPred_eq, hω])
  have hf_meas : AEMeasurable (fun ω ↦ K (‖X₀ ω - χ‖ / h)) P :=
    (hK_meas.comp (hg_meas.div_const h)).aemeasurable.congr
      (hg_ae.symm.mono fun _ hω ↦ by dsimp; rw [hω])
  have hf_int : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h)) P :=
    (integrable_const c_hi).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_bnds _).1]; exact (hK_bnds _).2)
  have hlo_ae : A'.indicator (fun _ ↦ c_lo) ≤ᵐ[P] fun ω ↦ K (‖X₀ ω - χ‖ / h) := by
    filter_upwards [hg_ae] with ω hω
    by_cases hmem : ω ∈ A'
    · rw [indicator_of_mem hmem]
      exact (hK_Icc _ ⟨div_nonneg (norm_nonneg _) hh.le, (div_le_one hh).mpr (hω.trans_le hmem)⟩).1
    · rw [indicator_of_notMem hmem]; exact (hK_bnds _).1
  have hhi_ae : (fun ω ↦ K (‖X₀ ω - χ‖ / h)) ≤ᵐ[P] A'.indicator (fun _ ↦ c_hi) := by
    filter_upwards [hg_ae] with ω hω
    by_cases hmem : ω ∈ A'
    · rw [indicator_of_mem hmem]
      exact (hK_Icc _ ⟨div_nonneg (norm_nonneg _) hh.le, (div_le_one hh).mpr (hω.trans_le hmem)⟩).2
    · rw [indicator_of_notMem hmem, hK_out _ fun hc ↦
        hmem (by dsimp [A']; rw [← hω]; exact (div_le_one hh).mp hc.2)]
  have hint_lo := integral_mono_ae ((integrable_const c_lo).indicator hA'_meas) hf_int hlo_ae
  have hint_hi := integral_mono_ae hf_int ((integrable_const c_hi).indicator hA'_meas) hhi_ae
  rw [integral_indicator hA'_meas, setIntegral_const, smul_eq_mul, hAA'] at hint_lo hint_hi
  obtain ⟨hball_lo, hball_hi⟩ := hB1.2.2.2.2.2.1 χ hχ h hh
  exact ⟨hf_int, by linarith [mul_lt_mul_of_pos_right hball_lo hc_lo],
    by linarith [mul_lt_mul_of_pos_right hball_hi hc_hi]⟩

/-- Pointwise asymptotic small-ball ratio inequality: on a finite measure space under
`UniformSmallBallControl`, if `P.real {‖X₀ - χ‖ ≤ h * s} / P.real {‖X₀ - χ‖ ≤ h} → τ₀ χ s` as
`h → 0⁺` for `χ ∈ S` and `s ∈ [0, 1]`, then `τ₀ χ s ≤ (κ₂ / κ₁) * ν₀ s`. -/
theorem UniformSmallBallControl.tau_le_div_mul_nu [IsFiniteMeasure P]
    (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂) {τ₀ : E → ℝ → ℝ}
    {χ : E} (hχ : χ ∈ S) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (htau : Tendsto (fun h ↦ P.real {ω | ‖X₀ ω - χ‖ ≤ h * s} /
      P.real {ω | ‖X₀ ω - χ‖ ≤ h}) (𝓝[>] 0) (𝓝 (τ₀ χ s))) :
    τ₀ χ s ≤ (κ₂ / κ₁) * ν₀ s := by
  have hnu := (hB1.2.2.2.2.2.2 s hs).const_mul (κ₂ / κ₁)
  refine le_of_tendsto_of_tendsto htau hnu
    (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · dsimp only; rw [mul_zero, hB1.measureReal_ball_zero hχ, hB1.2.2.1]; simp
  · have hhs : 0 < h * s := mul_pos hh hs_pos
    exact (div_le_div₀ (by positivity [hB1.2.2.2.1 (h * s) hhs.le, hB1.1.trans_le hB1.2.1])
      (hB1.2.2.2.2.2.1 χ hχ (h * s) hhs).2.le (mul_pos hB1.1 (hB1.ell_pos ⟨χ, hχ⟩ hh))
      (hB1.2.2.2.2.2.1 χ hχ h hh).1.le).trans_eq (by ring)

/-- Uniform supremum small-ball ratio inequality over a nonempty subset `S ⊆ E`:
`⨆ χ : S, τ₀ χ.1 s ≤ (κ₂ / κ₁) * ν₀ s` for all `s ∈ [0, 1]`. -/
theorem UniformSmallBallControl.iSup_tau_le_div_mul_nu [IsFiniteMeasure P]
    (hB1 : UniformSmallBallControl P X₀ S ℓ ν₀ κ₁ κ₂) (hS : S.Nonempty)
    {τ₀ : E → ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (htau : ∀ χ ∈ S, Tendsto (fun h ↦ P.real {ω | ‖X₀ ω - χ‖ ≤ h * s} /
      P.real {ω | ‖X₀ ω - χ‖ ≤ h}) (𝓝[>] 0) (𝓝 (τ₀ χ s))) :
    (⨆ χ : S, τ₀ χ.1 s) ≤ (κ₂ / κ₁) * ν₀ s := by
  let _ : Nonempty S := hS.to_subtype
  exact ciSup_le fun χ ↦ hB1.tau_le_div_mul_nu χ.2 hs (htau χ.1 χ.2)

end SmallBallControl

/-! ### 4. Conditional Bernstein finite-net concentration engine -/

section BernsteinNetEngine

/-- Centering bridge from raw factorial moments to `ProbabilityTheory.HasBernsteinMomentBound`:
if `W` is a.e.-measurable on a probability space `(Ω, P)` with
`∫ |W|^m ∂P ≤ (m! / 2) * M₀^(m - 2) * v₀` for all `m ≥ 2` (`0 ≤ M₀`, `0 ≤ v₀`), then `W` is
integrable, `W - ∫ W ∂P` has mean zero, and `W - ∫ W ∂P` satisfies `HasBernsteinMomentBound` with
variance proxy `4 * v₀` and scale `2 * M₀`. -/
theorem hasBernsteinMomentBound_sub_integral_of_raw_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P)
    {v₀ M₀ : ℝ} (hv₀ : 0 ≤ v₀) (hM₀ : 0 ≤ M₀)
    (hmom : ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |W ω| ^ m) P ∧
      ∫ ω, |W ω| ^ m ∂P ≤ (m ! : ℝ) / 2 * M₀ ^ (m - 2) * v₀) :
    Integrable W P ∧ (∫ ω, (W ω - ∫ ω', W ω' ∂P) ∂P = 0) ∧
      HasBernsteinMomentBound (fun ω ↦ W ω - ∫ ω', W ω' ∂P)
        (Real.toNNReal (4 * v₀)) (Real.toNNReal (2 * M₀)) P := by
  have hW_abs : Integrable (fun ω ↦ |W ω|) P :=
    ((integrable_const (1 : ℝ)).add (hmom 2 le_rfl).1).mono'
      (continuous_abs.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]; nlinarith [sq_nonneg (|W ω| - 1)])
  have hW_int : Integrable W P :=
    hW_abs.mono' hW.aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
  set μW : ℝ := ∫ ω', W ω' ∂P
  have hmean : ∫ ω, (W ω - μW) ∂P = 0 := by
    rw [integral_sub hW_int (integrable_const μW), integral_const, probReal_univ, one_smul,
      sub_self]
  have hWc : AEMeasurable (fun ω ↦ W ω - μW) P := hW.sub aemeasurable_const
  refine ⟨hW_int, hmean, (hasBernsteinMomentBound_iff_integrable_integral hWc).mpr fun m hm ↦ ?_⟩
  obtain ⟨hint_m, hle_m⟩ := hmom m hm
  have h2m : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hdom (ω : Ω) : |W ω - μW| ^ m ≤ (2 : ℝ) ^ (m - 1) * (|W ω| ^ m + |μW| ^ m) := by
    have hcv := (convexOn_pow m).2 (abs_nonneg (W ω)) (abs_nonneg μW)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcv
    rw [show (1 / 2 : ℝ) * |W ω| + (1 / 2 : ℝ) * |μW| = (|W ω| + |μW|) / 2 by ring, div_pow] at hcv
    have hm' := mul_le_mul_of_nonneg_left hcv (pow_nonneg zero_le_two m)
    rw [mul_div_cancel₀ _ (pow_ne_zero m two_ne_zero), h2m] at hm'
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) m).trans (by linarith)
  have hint_dom : Integrable (fun ω ↦ (2 : ℝ) ^ (m - 1) * (|W ω| ^ m + |μW| ^ m)) P :=
    (hint_m.add (integrable_const (|μW| ^ m))).const_mul _
  have hint_c : Integrable (fun ω ↦ |W ω - μW| ^ m) P := hint_dom.mono'
    ((continuous_abs.measurable.comp_aemeasurable hWc).pow_const m).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]; exact hdom ω)
  have h1 : |μW| ≤ ∫ ω, |W ω| ∂P := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm W
  have hjensen : |μW| ^ m ≤ ∫ ω, |W ω| ^ m ∂P :=
    (pow_le_pow_left₀ (abs_nonneg _) h1 m).trans ((convexOn_pow m).map_integral_le
      (continuous_pow m).continuousOn isClosed_Ici (ae_of_all _ fun _ ↦ abs_nonneg _) hW_abs hint_m)
  have hle := integral_mono hint_c hint_dom hdom
  rw [integral_const_mul, integral_add hint_m (integrable_const _)] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have hle2 : ∫ ω, |W ω - μW| ^ m ∂P ≤ (2 : ℝ) ^ m * ∫ ω, |W ω| ^ m ∂P :=
    hle.trans (by rw [h2m]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - 1)])
  refine ⟨hint_c, (hle2.trans (mul_le_mul_of_nonneg_left hle_m (by positivity))).trans_eq ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), mul_pow,
    show (2 : ℝ) ^ m = 2 ^ (m - 2) * 4 by rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num]
  ring

/-- Entropy summability with unit multiplicity: if `1 < β`, `0 ≤ Ψ n` eventually, and
`∑ exp((1 - β) Ψ_n) < ∞`, then for every `c > 0` and `lam` with `β ≤ c * lam ^ 2` (in particular
for some `lam > 0`), `∑ exp(Ψ_n) * exp(-c * lam^2 * Ψ_n) < ∞`. -/
theorem summable_exp_entropy_of_B3 {Ψ : ℕ → ℝ} {β c : ℝ} (hβ : 1 < β)
    (hΨ : ∀ᶠ n in atTop, 0 ≤ Ψ n)
    (hsum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * Ψ n))) (hc : 0 < c) :
    (∀ lam : ℝ, β ≤ c * lam ^ 2 →
        Summable (fun n ↦ Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n))) ∧
      ∃ lam > 0, Summable (fun n ↦ Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n)) := by
  have hall : ∀ lam : ℝ, β ≤ c * lam ^ 2 →
      Summable (fun n ↦ Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n)) := fun lam hlam ↦ by
    refine summable_of_nonneg_of_eventually_le (fun _ ↦ by positivity) ?_ hsum
    filter_upwards [hΨ] with n hn
    rw [← Real.exp_add, show Ψ n + -c * lam ^ 2 * Ψ n = (1 - c * lam ^ 2) * Ψ n by ring]
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨hall, Real.sqrt (β / c), Real.sqrt_pos.mpr (div_pos (by linarith) hc), hall _ ?_⟩
  rw [Real.sq_sqrt (div_nonneg (by linarith) hc.le), mul_div_cancel₀ _ hc.ne']

/-- Polynomial-multiplicity entropy summability: if `0 < k`, `1 < β`, `0 ≤ Ψ n` eventually, and
`∑ n^(k/2) * exp((1 - β) Ψ_n) < ∞`, then for every `γ ≥ 0` and `c > 0` there exists `lam > 0`
such that `∑ (n^γ + 3) * exp(Ψ_n) * exp(-c * lam^2 * Ψ_n) < ∞`. -/
theorem exists_summable_rpow_mul_exp_entropy_of_B5 {Ψ : ℕ → ℝ} {k β γ c : ℝ}
    (hk : 0 < k) (hβ : 1 < β) (hΨ : ∀ᶠ n in atTop, 0 ≤ Ψ n)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (k / 2) * Real.exp ((1 - β) * Ψ n)))
    (hγ : 0 ≤ γ) (hc : 0 < c) :
    ∃ lam > 0, Summable (fun n : ℕ ↦
      ((n : ℝ) ^ γ + 3) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n)) := by
  let q : ℕ := Nat.ceil (2 * (γ + 2) / k) + 1
  have hqk : γ + 2 ≤ (q : ℝ) * (k / 2) := by
    have hmul := (div_le_iff₀ hk).mp (Nat.le_ceil (2 * (γ + 2) / k))
    dsimp [q]; push_cast; linarith
  let lam : ℝ := Real.sqrt ((1 + (q : ℝ) * (β - 1)) / c)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by positivity [sub_pos.mpr hβ]) hc)
  have hclam : c * lam ^ 2 = 1 + (q : ℝ) * (β - 1) := by
    dsimp [lam]
    rw [Real.sq_sqrt (div_nonneg (by positivity [sub_pos.mpr hβ]) hc.le),
      mul_div_cancel₀ _ hc.ne']
  have hp2 : Summable (fun n : ℕ ↦ (4 : ℝ) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4
  refine ⟨lam, hlam_pos, summable_of_nonneg_of_eventually_le
    (fun _ ↦ mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    ?_ hp2⟩
  have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (k / 2) * Real.exp ((1 - β) * Ψ n) ≤ 1 :=
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  filter_upwards [hev1, hΨ, eventually_ge_atTop (1 : ℕ)] with n hn1 _ hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_ge
  have hexp_eq : Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n) =
      (Real.exp ((1 - β) * Ψ n)) ^ q := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; linear_combination -Ψ n * hclam
  have hpow_le : ((n : ℝ) ^ (k / 2)) ^ q * (Real.exp ((1 - β) * Ψ n)) ^ q ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hn1
  have hrpow_q : (n : ℝ) ^ (γ + 2) ≤ ((n : ℝ) ^ (k / 2)) ^ q := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (k / 2)) q, ← Real.rpow_mul hn_pos.le, mul_comm (k / 2)]
    exact Real.rpow_le_rpow_of_exponent_le hn_one hqk
  have hprod_le : (n : ℝ) ^ (γ + 2) * (Real.exp ((1 - β) * Ψ n)) ^ q ≤ 1 :=
    (mul_le_mul_of_nonneg_right hrpow_q (by positivity)).trans hpow_le
  have hsplit : (n : ℝ) ^ (γ + 2) = (n : ℝ) ^ γ * (n : ℝ) ^ 2 := by
    rw [Real.rpow_add hn_pos, Real.rpow_two]
  have hterm : (n : ℝ) ^ γ * (Real.exp ((1 - β) * Ψ n)) ^ q ≤ 1 / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hn_pos 2)]
    linarith [show (n : ℝ) ^ γ * (Real.exp ((1 - β) * Ψ n)) ^ q * (n : ℝ) ^ 2 =
      (n : ℝ) ^ (γ + 2) * (Real.exp ((1 - β) * Ψ n)) ^ q by rw [hsplit]; ring]
  have h3 : (n : ℝ) ^ γ + 3 ≤ 4 * (n : ℝ) ^ γ := by linarith [Real.one_le_rpow hn_one hγ]
  rw [mul_assoc, hexp_eq]
  exact ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hterm (by norm_num))

/-- Bandwidth-multiplicity entropy summability: if `1 < β`, eventually `0 < b n ≤ 1` and
`0 ≤ Ψ n`, and `∑ (n / b_n^(3/2)) * exp((1 - β) Ψ_n) < ∞`, then for every `c > 0` there exists
`lam > 0` such that `∑ (n / b_n^2 + 3) * exp(Ψ_n) * exp(-c * lam^2 * Ψ_n) < ∞`. -/
theorem exists_summable_div_sq_mul_exp_entropy_of_B5_prime {Ψ b : ℕ → ℝ} {β c : ℝ}
    (hβ : 1 < β) (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ 1) (hΨ : ∀ᶠ n in atTop, 0 ≤ Ψ n)
    (hsum : Summable (fun n : ℕ ↦ ((n : ℝ) / b n ^ (3 / 2 : ℝ)) * Real.exp ((1 - β) * Ψ n)))
    (hc : 0 < c) :
    ∃ lam > 0, Summable (fun n : ℕ ↦
      ((n : ℝ) / b n ^ 2 + 3) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n)) := by
  let lam : ℝ := Real.sqrt ((1 + 4 * (β - 1)) / c)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) hc)
  have hclam : c * lam ^ 2 = 1 + 4 * (β - 1) := by
    dsimp [lam]; rw [Real.sq_sqrt (div_nonneg (by linarith) hc.le), mul_div_cancel₀ _ hc.ne']
  have hp2 : Summable (fun n : ℕ ↦ (4 : ℝ) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4
  refine ⟨lam, hlam_pos, summable_of_nonneg_of_eventually_le (fun _ ↦ by positivity) ?_ hp2⟩
  have hev1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) / b n ^ (3 / 2 : ℝ)) * Real.exp ((1 - β) * Ψ n) ≤ 1 :=
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  filter_upwards [hev1, hb, hΨ, eventually_ge_atTop (1 : ℕ)] with n hn1 ⟨hb_pos, hb_le1⟩ _ hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_ge
  have hexp_eq : Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n) =
      (Real.exp ((1 - β) * Ψ n)) ^ 4 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; linear_combination -Ψ n * hclam
  have hpow4 : ((n : ℝ) / b n ^ (3 / 2 : ℝ)) ^ 4 * (Real.exp ((1 - β) * Ψ n)) ^ 4 ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hn1
  have hb6 : (b n ^ (3 / 2 : ℝ)) ^ (4 : ℕ) = b n ^ 6 := by
    rw [← Real.rpow_natCast (b n ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hb_pos.le,
      show (3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb6_le_b2 : b n ^ 6 ≤ b n ^ 2 := by
    nlinarith [pow_le_one₀ hb_pos.le (n := 4) hb_le1, pow_pos hb_pos 2,
      show b n ^ 6 = b n ^ 2 * b n ^ 4 by ring]
  have hfrac_le : ((n : ℝ) / b n ^ 2) * (n : ℝ) ^ 2 ≤ ((n : ℝ) / b n ^ (3 / 2 : ℝ)) ^ 4 := by
    rw [div_pow, hb6, show ((n : ℝ) / b n ^ 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 / b n ^ 2 by ring]
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hb6_le_b2)
    nlinarith [pow_pos hn_pos 3, show (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) by ring]
  have hprod : ((n : ℝ) / b n ^ 2) * (Real.exp ((1 - β) * Ψ n)) ^ 4 ≤ 1 / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hn_pos 2)]
    linarith [(mul_le_mul_of_nonneg_right hfrac_le
      (by positivity : 0 ≤ (Real.exp ((1 - β) * Ψ n)) ^ 4)).trans hpow4]
  have h1_le_nb : 1 ≤ (n : ℝ) / b n ^ 2 :=
    (one_le_div (pow_pos hb_pos 2)).mpr ((pow_le_one₀ hb_pos.le hb_le1).trans hn_one)
  rw [mul_assoc, hexp_eq]
  exact ((mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) / b n ^ 2 + 3 ≤
    4 * ((n : ℝ) / b n ^ 2)) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hprod (by norm_num))

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma measureReal_fold_max_abs_gt_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (F : ι → Ω → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    P.real {ω | θ < |s.fold max 0 (fun r ↦ F r ω)|} ≤ ∑ r ∈ s, P.real {ω | θ < F r ω} := by
  have habs : {ω | θ < |s.fold max 0 (fun r ↦ F r ω)|} =
      {ω | θ < s.fold max 0 (fun r ↦ F r ω)} := by
    ext ω; simp [abs_of_nonneg (fold_max_zero_nonneg s fun r ↦ F r ω)]
  rw [habs]; clear habs
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show {ω : Ω | θ < (∅ : Finset ι).fold max 0 (fun r ↦ F r ω)} = ∅ by
      ext; simp [not_lt.mpr hθ]]
    simp
  | @insert a s ha ih =>
    rw [show {ω | θ < (insert a s).fold max 0 (fun r ↦ F r ω)} =
      {ω | θ < F a ω} ∪ {ω | θ < s.fold max 0 (fun r ↦ F r ω)} by
        ext; simp [Finset.fold_insert ha, lt_max_iff], Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (by gcongr)

/-- **Master finite-net Bernstein concentration theorem**: for i.i.d. observations `ξ k : Ω → α`
on a probability space `(Ω, P)`, positive scaling sequences `ℓ_n, d_n` and entropy proxy `Ψ_n ≥ 0`
with `Ψ_n / (n * d_n * ℓ_n) → 0`, finite index grids `I_n n : Finset ι_grid` satisfying
`∀ c > 0, ∃ lam > 0, Summable (fun n ↦ (I_n n).card * exp(-c * lam^2 * Ψ_n))`, and measurable
test functions `g n r : α → ℝ` obeying uniform raw Bernstein moment bounds with proxy
`v_c * ℓ_n / d_n` (`v_c > 0`) and scale `M_c / d_n` (`M_c ≥ 0`), the finite-net maximum centered
empirical average is `O_{a.co.}(√(Ψ_n / (n * d_n * ℓ_n)))`. -/
theorem isBigOAlmostCompletely_finset_sup_abs_empirical_sub
    {Ω α ι_grid : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → α} (h_indep : iIndepFun ξ P) (h_id : ∀ k : ℕ, IdentDistrib (ξ k) (ξ 0) P P)
    {ℓ_n d_n Ψ_n : ℕ → ℝ} (h_rates : ∀ᶠ n in atTop, 0 < ℓ_n n ∧ 0 < d_n n ∧ 0 ≤ Ψ_n n)
    (h_ratio : Tendsto (fun n ↦ Ψ_n n / ((n : ℝ) * d_n n * ℓ_n n)) atTop (𝓝 0))
    {I_n : ℕ → Finset ι_grid} {g : ℕ → ι_grid → α → ℝ}
    (hg_meas : ∀ n, ∀ r ∈ I_n n, Measurable (g n r))
    {v_c M_c : ℝ} (hv_c : 0 < v_c) (hM_c : 0 ≤ M_c)
    (hmom : ∀ᶠ n in atTop, ∀ r ∈ I_n n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |g n r (ξ 0 ω)| ^ m) P ∧
        ∫ ω, |g n r (ξ 0 ω)| ^ m ∂P ≤
          (m ! : ℝ) / 2 * (M_c / d_n n) ^ (m - 2) * (v_c * ℓ_n n / d_n n))
    (hent : ∀ c : ℝ, 0 < c → ∃ lam : ℝ, 0 < lam ∧
      Summable (fun n ↦ ((I_n n).card : ℝ) * Real.exp (-c * lam ^ 2 * Ψ_n n))) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ (I_n n).fold max 0 (fun r ↦
        |((n : ℝ) * ℓ_n n)⁻¹ *
          (∑ k ∈ Finset.range n, (g n r (ξ k ω) - ∫ ω', g n r (ξ 0 ω') ∂P))|))
      (fun n ↦ Real.sqrt (Ψ_n n / ((n : ℝ) * d_n n * ℓ_n n))) := by
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (Ψ_n n / ((n : ℝ) * d_n n * ℓ_n n))
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h_ratio
  let c : ℝ := (16 * v_c)⁻¹
  obtain ⟨lam, hlam_pos, hsum_ent⟩ := hent c (by dsimp [c]; positivity)
  have hlin_small : ∀ᶠ n in atTop, (2 * M_c * lam) * u n ≤ 4 * v_c := by
    have ht0 : Tendsto (fun n ↦ (2 * M_c * lam) * u n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu_tendsto.const_mul (2 * M_c * lam)
    exact (ht0.eventually (gt_mem_nhds (by positivity : 0 < 4 * v_c))).mono fun _ hn ↦ hn.le
  refine ⟨lam, hlam_pos, summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg)
    ?_ (hsum_ent.mul_left 2)⟩
  filter_upwards [h_rates, hmom, hlin_small, eventually_ge_atTop (1 : ℕ)] with
    n ⟨hℓ_pos, hd_pos, hΨ_nn⟩ hmom_n hsmall_n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnℓ_pos : 0 < (n : ℝ) * ℓ_n n := mul_pos hn_pos hℓ_pos
  let F : ι_grid → Ω → ℝ := fun r ω ↦
    |((n : ℝ) * ℓ_n n)⁻¹ * (∑ k ∈ Finset.range n, (g n r (ξ k ω) - ∫ ω', g n r (ξ 0 ω') ∂P))|
  refine (measureReal_fold_max_abs_gt_le P (I_n n) F
    (mul_nonneg hlam_pos.le (Real.sqrt_nonneg _))).trans ?_
  have hterm_le : ∀ r ∈ I_n n, P.real {ω | lam * u n < F r ω} ≤
      2 * Real.exp (-c * lam ^ 2 * Ψ_n n) := fun r hr ↦ by
    have hgr : Measurable (g n r) := hg_meas n r hr
    set μ0 : ℝ := ∫ ω', g n r (ξ 0 ω') ∂P
    let Y : ℕ → Ω → ℝ := fun k ω ↦ g n r (ξ k ω) - μ0
    have hY_indep : iIndepFun Y P :=
      h_indep.comp (fun _ x ↦ g n r x - μ0) (fun _ ↦ hgr.sub measurable_const)
    have hY_props : ∀ k : ℕ, AEMeasurable (Y k) P ∧ P[Y k] = 0 ∧
        HasBernsteinMomentBound (Y k) (Real.toNNReal (4 * (v_c * ℓ_n n / d_n n)))
          (Real.toNNReal (2 * (M_c / d_n n))) P := fun k ↦ by
      have hid_g : IdentDistrib (fun ω ↦ g n r (ξ k ω)) (fun ω ↦ g n r (ξ 0 ω)) P P :=
        (h_id k).comp hgr
      have hmom_k : ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |g n r (ξ k ω)| ^ m) P ∧
          ∫ ω, |g n r (ξ k ω)| ^ m ∂P ≤
            (m ! : ℝ) / 2 * (M_c / d_n n) ^ (m - 2) * (v_c * ℓ_n n / d_n n) := fun m hm ↦ by
        obtain ⟨hint0, hle0⟩ := hmom_n r hr m hm
        have hid_m := (h_id k).comp ((continuous_abs.measurable.comp hgr).pow_const m)
        exact ⟨hid_m.symm.integrable_snd hint0, hid_m.integral_eq.trans_le hle0⟩
      obtain ⟨_, hmean_k, hbern_k⟩ := hasBernsteinMomentBound_sub_integral_of_raw_moments
        hid_g.aemeasurable_fst (by positivity) (by positivity) hmom_k
      rw [hid_g.integral_eq] at hmean_k hbern_k
      exact ⟨hid_g.aemeasurable_fst.sub aemeasurable_const, hmean_k, hbern_k⟩
    set t : ℝ := lam * ((n : ℝ) * ℓ_n n) * u n
    have ht_nn : 0 ≤ t := by
      dsimp [t]; positivity [Real.sqrt_nonneg (Ψ_n n / ((n : ℝ) * d_n n * ℓ_n n))]
    have hsub_ev : {ω | lam * u n < F r ω} ⊆ {ω | t ≤ |∑ k ∈ Finset.range n, Y k ω|} :=
      fun ω hω ↦ by
        simp only [F, Y, μ0, mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hnℓ_pos] at hω ⊢
        have hlt := (lt_inv_mul_iff₀ hnℓ_pos).mp hω; dsimp [t]; linarith
    let v_step : ℝ≥0 := Real.toNNReal (4 * (v_c * ℓ_n n / d_n n))
    let V : ℝ≥0 := n • v_step
    let M : ℝ≥0 := Real.toNNReal (2 * (M_c / d_n n))
    have hbern_tail := hY_indep.measureReal_abs_sum_ge_le_of_hasBernsteinMomentBound
      (s := Finset.range n) (v := fun _ ↦ v_step) (V := V) (M := M)
      (fun k _ ↦ (hY_props k).1) (fun k _ ↦ (hY_props k).2.1) (fun k _ ↦ (hY_props k).2.2)
      (by simp [V]) ht_nn
    refine (measureReal_mono hsub_ev).trans (hbern_tail.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    set A : ℝ := (n : ℝ) * ℓ_n n / d_n n
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hV_eq : (V : ℝ) = 4 * v_c * A := by
      rw [show (V : ℝ) = (n : ℝ) * (v_step : ℝ) by simp [V],
        show (v_step : ℝ) = 4 * (v_c * ℓ_n n / d_n n) from Real.coe_toNNReal _ (by positivity)]
      dsimp [A]; ring
    have hMt_eq : (M : ℝ) * t = (2 * M_c * lam * u n) * A := by
      rw [show (M : ℝ) = 2 * (M_c / d_n n) from Real.coe_toNNReal _ (by positivity)]
      dsimp [t, A]; ring
    have ht2_eq : t ^ 2 = lam ^ 2 * Ψ_n n * A := by
      have hu2 : u n ^ 2 = Ψ_n n / ((n : ℝ) * d_n n * ℓ_n n) :=
        Real.sq_sqrt (div_nonneg hΨ_nn (by positivity))
      dsimp [t, A]
      calc (lam * ((n : ℝ) * ℓ_n n) * u n) ^ 2
          = lam ^ 2 * ((n : ℝ) * ℓ_n n) ^ 2 * (u n ^ 2) := by ring
        _ = lam ^ 2 * ((n : ℝ) * ℓ_n n) ^ 2 * (Ψ_n n / ((n : ℝ) * d_n n * ℓ_n n)) := by rw [hu2]
        _ = lam ^ 2 * Ψ_n n * ((n : ℝ) * ℓ_n n / d_n n) := by
            field_simp [hn_pos.ne', hd_pos.ne', hℓ_pos.ne']
    have hden_pos : 0 < 2 * ((V : ℝ) + (M : ℝ) * t) := by rw [hV_eq, hMt_eq]; positivity
    have hden_le : 2 * ((V : ℝ) + (M : ℝ) * t) ≤ 16 * v_c * A := by rw [hV_eq, hMt_eq]; nlinarith
    have hquot : c * lam ^ 2 * Ψ_n n ≤ t ^ 2 / (2 * ((V : ℝ) + (M : ℝ) * t)) := by
      rw [show c * lam ^ 2 * Ψ_n n = t ^ 2 / (16 * v_c * A) by
        rw [ht2_eq]; dsimp [c]; field_simp [hv_c.ne', hA_pos.ne']]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
    rw [neg_div]; linarith
  exact (Finset.sum_le_sum fun r hr ↦ hterm_le r hr).trans_eq (by simp [mul_left_comm, mul_comm])

end BernsteinNetEngine

end Papers.arxiv_2511_16389
end
