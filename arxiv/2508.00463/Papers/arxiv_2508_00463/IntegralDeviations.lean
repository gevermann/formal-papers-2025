module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00463.SlowConvergence

/-!
# Pointwise Almost-Everywhere and Integral Deviations (`arXiv:2508.00463`)

This module formalizes two further results from Valery V. Ryzhikov, *"Slow convergence almost
everywhere of ergodic averages"* (`arXiv:2508.00463`, `aa25arx.tex:28–29, 68`):

## Main declarations

- `Papers.«arxiv-2508.00463».exists_slowConvergence_ae_frequently_gt`: **Abstract
  (`aa25arx.tex:28–29`)** — for any ergodic measure-preserving $\mathbb{Z}^n$-action ($n \ge 1$)
  on a countably separated atomless probability space $(X, \mu)$ (with no essential freeness
  assumption), any summable sequence $a_k > 0$, any nonnegative $f_0 \in L^1(X, \mu)$,
  $\varepsilon > 0$, and $M_k$, there exist $N_k > M_k$ and nonnegative $f \in L^1(X, \mu)$ with
  $\int_X |f_0 - f| \, d\mu < \varepsilon$ such that $A(x, K, f) \to \int_X f \, d\mu$ for
  $\mu$-almost every $x \in X$ while $|A(x, N_k, f) - \int_X f \, d\mu| > a_k$ infinitely often
  for $\mu$-almost every $x \in X$.
- `Papers.«arxiv-2508.00463».exists_slowConvergence_integral_deviations`: **Remark 2
  (`aa25arx.tex:68`)** — the sequence of Cesàro-averaged deviations
  $\frac{1}{N_k} \sum_{j=1}^{N_k} |A(x, j, f) - \int_X f \, d\mu|$ exceeds $a_k$ on sets of measure
  tending to $1$, and the integrated deviations
  $\frac{1}{N_k} \sum_{j=1}^{N_k} \int_X |A(x, j, f) - \int_X f \, d\mu| \, d\mu$ exceed $a_k$ for
  all sufficiently large $k$.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2508_00463

public section

private noncomputable def prefixMin (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a

private lemma prefixMin_pos {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (k : ℕ) : 0 < prefixMin a k :=
  (Finset.lt_inf'_iff Finset.nonempty_range_add_one).mpr fun j _ ↦ ha j

private lemma prefixMin_le {a : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) : prefixMin a k ≤ a j :=
  Finset.inf'_le a (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))

private lemma tsum_shift_tendsto_zero {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun k : ℕ ↦ ∑' i : ℕ, a (k + i)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ ∑' i : ℕ, a i - ∑ i ∈ Finset.range k, a i) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ℕ, a i)).sub ha.hasSum.tendsto_sum_nat
  refine h1.congr fun k ↦ ?_
  have hsplit := ha.sum_add_tsum_nat_add k
  have hcomm : ∑' i : ℕ, a (i + k) = ∑' i : ℕ, a (k + i) :=
    tsum_congr fun i ↦ by rw [Nat.add_comm]
  linarith

private lemma measurePreserving_vadd_left {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ] (z : Fin n → ℤ) :
    MeasurePreserving (fun x : X ↦ z +ᵥ x) μ μ := by
  refine ⟨measurable_const_vadd z, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_const_vadd z) hs]
  have hpre : (fun x : X ↦ z +ᵥ x) ⁻¹' s = (-z) +ᵥ s := by
    ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [hpre, measure_vadd]

private lemma integrable_cubicErgodicAverage {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    (N : ℕ) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (cubicErgodicAverage n N f) μ := by
  have hsum : Integrable (fun x : X ↦ ∑ z ∈ cubicSet n N, f (z +ᵥ x)) μ := by
    classical
    induction (cubicSet n N) using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      simp_rw [Finset.sum_insert hz]
      exact (((measurePreserving_vadd_left (μ := μ) z).integrable_comp_emb
        (measurableEmbedding_const_vadd z)).mpr hf).add ih
  have heq : cubicErgodicAverage n N f =
      fun x : X ↦ ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n N, f (z +ᵥ x) :=
    funext fun x ↦ cubicErgodicAverage_apply n N f x
  rw [heq]; exact hsum.const_mul (((N ^ n : ℕ) : ℝ)⁻¹)

private lemma exists_rescaled_summable_bound {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_sum : Summable a) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (K₀ : ℕ) (a' : ℕ → ℝ),
      (∀ k, 0 < a' k) ∧ Summable a' ∧ ∑' i : ℕ, a' i < δ ∧
      ∀ k : ℕ, K₀ ≤ k → a' k = c * a k := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tsum_shift_tendsto_zero (ha_sum.mul_left c)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)))
  let a' : ℕ → ℝ := fun k ↦
    if k < K₀ then min (c * a k) ((δ / 4) * (1 / 2 : ℝ) ^ k) else c * a k
  have ha'_pos : ∀ k, 0 < a' k := fun k ↦ by
    dsimp [a']; split_ifs
    · exact lt_min (mul_pos hc (ha_pos k)) (by positivity)
    · exact mul_pos hc (ha_pos k)
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ha'_sum : Summable a' :=
    Summable.of_nonneg_of_le (fun k ↦ (ha'_pos k).le)
      (fun k ↦ by
        dsimp [a']; split_ifs
        · exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
        · exact le_add_of_nonneg_right (by positivity))
      ((ha_sum.mul_left c).add (hgeom.mul_left (δ / 4)))
  refine ⟨K₀, a', ha'_pos, ha'_sum, ?_, fun k hk ↦ by simp [a', Nat.not_lt.mpr hk]⟩
  rw [← ha'_sum.sum_add_tsum_nat_add K₀]
  have hfin : ∑ i ∈ Finset.range K₀, a' i ≤ δ / 2 := calc
    _ ≤ ∑ i ∈ Finset.range K₀, ((δ / 4) * (1 / 2 : ℝ) ^ i) :=
        Finset.sum_le_sum fun i hi ↦ by
          simp only [a', Finset.mem_range.mp hi, ↓reduceIte]; exact min_le_right _ _
    _ ≤ ∑' i : ℕ, ((δ / 4) * (1 / 2 : ℝ) ^ i) :=
        (hgeom.mul_left (δ / 4)).sum_le_tsum _ fun _ _ ↦ by positivity
    _ = δ / 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have htail : ∑' i : ℕ, a' (i + K₀) = ∑' i : ℕ, c * a (K₀ + i) := by
    congr 1; ext i; dsimp [a']; split_ifs <;> [omega; rw [Nat.add_comm i K₀]]
  linarith [hK₀ K₀ le_rfl]

private lemma cesaro_avg_gt_of_tail_ge {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {g : ℕ → ℝ}
    (hg0 : ∀ j, 0 ≤ g j) {b c : ℝ} (hb : 0 < b) (hc : 5 / 4 < c)
    (hge : ∀ j ∈ Finset.Icc N₀ (5 * N₀), c * b ≤ g j) :
    b < ((5 * N₀ : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (5 * N₀), g j := by
  have hsum : ∑ j ∈ Finset.Icc N₀ (5 * N₀), c * b ≤ ∑ j ∈ Finset.Icc 1 (5 * N₀), g j :=
    (Finset.sum_le_sum hge).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hN₀ le_rfl) fun _ _ _ ↦ hg0 _)
  rw [Finset.sum_const, Nat.card_Icc,
    show 5 * N₀ + 1 - N₀ = 4 * N₀ + 1 by omega, nsmul_eq_mul] at hsum
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hcast : ((5 * N₀ : ℕ) : ℝ) = 5 * (N₀ : ℝ) := by push_cast; ring
  have hcast2 : ((4 * N₀ + 1 : ℕ) : ℝ) = 4 * (N₀ : ℝ) + 1 := by push_cast; ring
  rw [hcast2] at hsum; rw [hcast, lt_inv_mul_iff₀ (by positivity)]
  nlinarith [mul_pos hb hN₀_pos]

/-- **Abstract (`aa25arx.tex:28–29`)**: for an ergodic measure-preserving $\mathbb{Z}^n$-action
($n \ge 1$) on a countably separated atomless probability space $(X, \mu)$ (with no essential
freeness assumption), any summable sequence $a_k > 0$, any nonnegative $f_0 \in L^1(X, \mu)$, any
$\varepsilon > 0$, and any sequence $M_k$, there exist $N_k > M_k$ and nonnegative
$f \in L^1(X, \mu)$ with $\int_X |f_0 - f| \, d\mu < \varepsilon$ such that
$A(x, K, f) \to \int_X f \, d\mu$ for $\mu$-almost every $x \in X$ while
$|A(x, N_k, f) - \int_X f \, d\mu| > a_k$ infinitely often for $\mu$-almost every $x \in X$. -/
theorem exists_slowConvergence_ae_frequently_gt {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, |f₀ x - f x| ∂μ < ε ∧
      (∀ᵐ x ∂μ, Tendsto (fun K : ℕ ↦ cubicErgodicAverage n K f x) atTop (𝓝 (∫ y, f y ∂μ))) ∧
      (∀ᵐ x ∂μ, ∀ K : ℕ, ∃ k ≥ K,
        a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|) := by
  classical
  obtain ⟨N, f, hN_gt, hf_int, hf_nonneg, hnorm_lt, htend⟩ :=
    exists_slowConvergence_cubicErgodicAverage hn hf₀ hf₀_nonneg ha_pos ha_sum hε M
  refine ⟨N, f, hN_gt, hf_int, hf_nonneg, hnorm_lt,
    tendsto_cubicErgodicAverage_ae (n := n) hf_int, ?_⟩
  let f_meas : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf_meas_m : Measurable f_meas := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_vadd : ∀ᵐ x ∂μ, ∀ z : Fin n → ℤ, f (z +ᵥ x) = f_meas (z +ᵥ x) :=
    ae_all_iff.mpr fun z ↦ (measurePreserving_vadd_left (μ :=
      μ) z).quasiMeasurePreserving.ae_eq_comp
      hf_int.aestronglyMeasurable.ae_eq_mk
  let goodMeas : ℕ → Set X := fun k ↦
    {x : X | a k < |cubicErgodicAverage n (N k) f_meas x - ∫ y, f y ∂μ|}
  let badMeas : ℕ → Set X := fun k ↦ Set.univ \ goodMeas k
  have hgood_m : ∀ k, MeasurableSet (goodMeas k) := fun k ↦ by
    have hm_avg : Measurable (cubicErgodicAverage n (N k) f_meas) := by
      have heq : cubicErgodicAverage n (N k) f_meas =
          fun x : X ↦ (((N k) ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n (N k), f_meas (z +ᵥ x) :=
        funext fun x ↦ cubicErgodicAverage_apply n (N k) f_meas x
      rw [heq]; exact (Finset.measurable_sum _ fun z _ ↦
        hf_meas_m.comp (measurable_const_vadd z)).const_mul _
    exact measurableSet_lt measurable_const (hm_avg.sub measurable_const).norm
  have hgood_meas_eq : ∀ k, μ (goodMeas k) =
      μ {x : X | a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|} := fun k ↦ by
    refine measure_congr ?_
    filter_upwards [hae_vadd] with x hx
    have havg : cubicErgodicAverage n (N k) f_meas x = cubicErgodicAverage n (N k) f x := by
      simp only [cubicErgodicAverage_apply]; congr 1
      exact Finset.sum_congr rfl fun z _ ↦ (hx z).symm
    simp only [goodMeas, Set.mem_ofPred_eq, havg]
  have hbad_tendsto : Tendsto (fun k : ℕ ↦ μ (badMeas k)) atTop (𝓝 0) := by
    have hbad_eq : ∀ k : ℕ, μ (badMeas k) = 1 - μ (goodMeas k) := fun k ↦ by
      have h1 := measure_sdiff_add_inter (μ := μ) Set.univ (hgood_m k)
      rw [Set.univ_inter, measure_univ] at h1
      exact (ENNReal.sub_eq_of_eq_add (measure_ne_top μ _) h1.symm).symm
    simp_rw [hbad_eq]
    simpa only [hgood_meas_eq, tsub_self] using
      ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) htend (Or.inr ENNReal.one_ne_top)
  have hex_idx : ∀ (m M_prev : ℕ),
      ∃ k : ℕ, M_prev < k ∧ μ (badMeas k) < (1 / 2 : ℝ≥0∞) ^ (m + 1) := fun m M_prev ↦ by
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (m + 1) := ENNReal.pow_pos (by norm_num) _
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hbad_tendsto.eventually (gt_mem_nhds hpos))
    exact ⟨max K₁ (M_prev + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self M_prev) (le_max_right _ _),
      hK₁ _ (le_max_left _ _)⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex_idx 0 0))
    (fun m prev ↦ Classical.choose (hex_idx (m + 1) prev))
  have hφ_ge : ∀ m, m ≤ φ m := fun m ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      exact Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt ih (Classical.choose_spec (hex_idx (m + 1) (φ m))).1)
  have hφ_bad : ∀ m, μ (badMeas (φ m)) < (1 / 2 : ℝ≥0∞) ^ (m + 1) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hex_idx 0 0)).2
    | succ m => exact (Classical.choose_spec (hex_idx (m + 1) (φ m))).2
  let limsupBad : Set X := ⋂ M₀ : ℕ, ⋃ m ∈ Set.Ici M₀, badMeas (φ m)
  have hlimsup_zero : μ limsupBad = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))
      fun M₀ ↦ ?_) (zero_le (α := ℝ≥0∞))
    have hsub : ⋃ m ∈ Set.Ici M₀, badMeas (φ m) = ⋃ i : ℕ, badMeas (φ (M₀ + i)) := by
      ext x; simp only [mem_iUnion, mem_Ici, exists_prop]
      exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨m - M₀, by rwa [Nat.add_sub_of_le hm]⟩,
        fun ⟨i, hi⟩ ↦ ⟨M₀ + i, Nat.le_add_right M₀ i, hi⟩⟩
    calc μ limsupBad
      _ ≤ μ (⋃ m ∈ Set.Ici M₀, badMeas (φ m)) := measure_mono (Set.iInter_subset _ M₀)
      _ = μ (⋃ i : ℕ, badMeas (φ (M₀ + i))) := by rw [hsub]
      _ ≤ ∑' i : ℕ, μ (badMeas (φ (M₀ + i))) := measure_iUnion_le _
      _ ≤ ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ (M₀ + i + 1) := tsum_le_tsum fun i ↦ (hφ_bad (M₀ + i)).le
      _ = ((1 / 2 : ℝ≥0∞) ^ (M₀ + 1)) * ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ i := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext i
          rw [show M₀ + i + 1 = (M₀ + 1) + i by omega, pow_add]
      _ = (1 / 2 : ℝ≥0∞) ^ M₀ := by
          rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 2⁻¹ by norm_num, inv_inv,
            pow_succ, mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            mul_one]
  filter_upwards [hae_vadd, compl_mem_ae_iff.mpr hlimsup_zero] with x hx_vadd hx_not_lim K
  have hx_ex : ∃ M₀ : ℕ, x ∉ ⋃ m ∈ Set.Ici M₀, badMeas (φ m) := by
    by_contra hall; push Not at hall; exact hx_not_lim (mem_iInter.mpr hall)
  obtain ⟨M₀, hxM₀⟩ := hx_ex
  let m : ℕ := max M₀ K
  have hxm_good : x ∈ goodMeas (φ m) := by
    by_contra hnot; exact hxM₀ (mem_iUnion₂.mpr ⟨m, le_max_left M₀ K, ⟨Set.mem_univ x, hnot⟩⟩)
  have havg_eq : cubicErgodicAverage n (N (φ m)) f_meas x =
    cubicErgodicAverage n (N (φ m)) f x := by
    simp only [cubicErgodicAverage_apply]; congr 1
    exact Finset.sum_congr rfl fun z _ ↦ (hx_vadd z).symm
  refine ⟨φ m, (le_max_right M₀ K).trans (hφ_ge m), ?_⟩
  simpa only [goodMeas, Set.mem_ofPred_eq, havg_eq] using hxm_good

/-- **Normalized Integral Deviations (`aa25arx.tex:68`)**: under `∑' i, b i < 1 / 60` and
`3 / 2 < ∫ x, f₀ x ∂μ ≤ 2` (with no essential freeness assumption), constructs `N k > M k`
(`1 ≤ N k`) and `f` with `∫ x, |f₀ x - f x| ∂μ < 12.07 * ∑' i, b i` satisfying the pointwise,
Cesàro-averaged, and integrated deviation bounds at every stage `k`. -/
private theorem exists_slowConvergence_integral_deviations_normalized {n : ℕ} (hn : 1 ≤ n)
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X}
    [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₀_low : 3 / 2 < ∫ x, f₀ x ∂μ) (hf₀_high : ∫ x, f₀ x ∂μ ≤ 2)
    {b : ℕ → ℝ} (hb_pos : ∀ k, 0 < b k) (hb_sum : Summable b)
    (hb_small : ∑' i : ℕ, b i < 1 / 60) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ (∀ k, 1 ≤ N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, |f₀ x - f x| ∂μ < 12.07 * ∑' i : ℕ, b i ∧
      ∀ k : ℕ,
        ENNReal.ofReal (1 - 6 * ∑' i : ℕ, b (k + i)) <
          μ {x : X | b k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|} ∧
        ENNReal.ofReal (1 - 6 * ∑' i : ℕ, b (k + i)) <
          μ {x : X | b k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
            |cubicErgodicAverage n j f x - ∫ y, f y ∂μ|} ∧
        b k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
          ∫ x, |cubicErgodicAverage n j f x - ∫ y, f y ∂μ| ∂μ := by
  classical
  have hb_lt_sixty : ∀ k, b k < 1 / 60 := fun k ↦
    (hb_sum.le_tsum k fun _ _ ↦ (hb_pos _).le).trans_lt hb_small
  let η_tail : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2) * prefixMin b k
  have hη_pos : ∀ k, 0 < η_tail k := fun k ↦ mul_pos (by positivity) (prefixMin_pos hb_pos k)
  let Inv (k : ℕ) (fk : X → ℝ) : Prop :=
    Integrable fk μ ∧ (∀ x, 0 ≤ fk x) ∧
    (∫ x, f₀ x ∂μ - 12.06 * ∑ j ∈ Finset.range k, b j ≤ ∫ x, fk x ∂μ) ∧
    (∫ x, fk x ∂μ ≤ ∫ x, f₀ x ∂μ)
  let Step (k : ℕ) (fk : X → ℝ) (M_prev N₀k Nk : ℕ) (Uk Ek : Set X) : Prop :=
    max M_prev (M k) < N₀k ∧ Nk = 5 * N₀k ∧ MeasurableSet Uk ∧ MeasurableSet Ek ∧
    let fnext : X → ℝ := fun x ↦ if x ∈ Uk then 0 else fk x
    Inv (k + 1) fnext ∧ μ Uk = ENNReal.ofReal (6 * b k) ∧ μ Ek < ENNReal.ofReal (3 * b k) ∧
    μ (outerSetBoundary n Uk Nk) < ENNReal.ofReal (η_tail k) ∧
    ∀ x ∉ Ek, ∀ j ∈ Finset.Icc N₀k Nk,
      (x ∈ Uk → cubicErgodicAverage n j fnext x = 0) ∧
      (x ∉ Uk → 3 * b k + (3 * b k) / 2 < cubicErgodicAverage n j fnext x - ∫ y, fnext y ∂μ)
  have hstep : ∀ k fk M_prev, Inv k fk → ∃ N₀k Nk Uk Ek, Step k fk M_prev N₀k Nk Uk Ek := by
    intro k fk M_prev ⟨hfk, hfk0, hfk_low, hfk_high⟩
    have hsum_le : 12.06 * ∑ j ∈ Finset.range k, b j ≤ 12.06 * ∑' i : ℕ, b i :=
      mul_le_mul_of_nonneg_left
        (hb_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ (hb_pos _).le) (by norm_num)
    have hfk_gt : 1 + 2 * (3 * b k) < ∫ x, fk x ∂μ := by linarith [hb_lt_sixty k]
    obtain ⟨N₀k, Nk, Uk, Ek, hN₀k_gt, hNk_eq, hUkm, hEkm, hUk_meas, hEk_lt,
      hOut_lt, hfnext_int, hfnext0, _, hdiff_upper, hdev⟩ :=
      exists_interval_tower_perturbation hn hfk hfk0 (mul_pos (by norm_num) (hb_pos k))
        (by linarith [hb_lt_sixty k] : 3 * b k < 1 / 8) (max M_prev (M k))
        (by norm_num : 1 ≤ 5) (hη_pos k)
    have hfnext_eq : (Set.univ \ Uk).indicator fk =
        fun x ↦ if x ∈ Uk then 0 else fk x := by
      ext x; split_ifs with hx
      · exact Set.indicator_of_notMem (fun hm ↦ ((Set.mem_sdiff x).mp hm).2 hx) fk
      · exact Set.indicator_of_mem ((Set.mem_sdiff x).mpr ⟨Set.mem_univ x, hx⟩) fk
    rw [hfnext_eq] at hfnext_int hfnext0 hdiff_upper hdev
    rw [show 2 * (3 * b k) = 6 * b k by ring] at hUk_meas
    refine ⟨N₀k, Nk, Uk, Ek, (le_max_right 1 _).trans_lt hN₀k_gt, hNk_eq, hUkm, hEkm,
      ⟨hfnext_int, hfnext0, ?_, ?_⟩, hUk_meas, hEk_lt, hOut_lt, hdev hfk_gt⟩
    · rw [Finset.sum_range_succ]
      have hfk_le2 : ∫ x, fk x ∂μ ≤ 2 := hfk_high.trans hf₀_high
      have hup := hdiff_upper (by linarith [hb_pos k] : 1 < ∫ x, fk x ∂μ)
      nlinarith [hb_pos k]
    · refine (integral_mono hfnext_int hfk fun x ↦ ?_).trans hfk_high
      dsimp only; split_ifs <;> [exact hfk0 x; exact le_rfl]
  let St := (X → ℝ) × ℕ × ℕ × ℕ × Set X × Set X
  let mkNext : ∀ k (s : St), Inv k s.1 → St := fun k s hs ↦
    let N₀k := Classical.choose (hstep k s.1 s.2.1 hs)
    let Nk := Classical.choose (Classical.choose_spec (hstep k s.1 s.2.1 hs))
    let Uk := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (hstep k s.1 s.2.1 hs)))
    let Ek := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep k s.1 s.2.1 hs))))
    ⟨fun x ↦ if x ∈ Uk then 0 else s.1 x, Nk, N₀k, Nk, Uk, Ek⟩
  have hinv0 : Inv 0 f₀ := ⟨hf₀, hf₀_nonneg, by simp, le_rfl⟩
  let seq : ℕ → St := Nat.rec (mkNext 0 ⟨f₀, 0, 0, 0, ∅, ∅⟩ hinv0) fun k s ↦
    if hs : Inv (k + 1) s.1 then mkNext (k + 1) s hs else s
  have hseq_step : ∀ k, Inv k (if k = 0 then f₀ else (seq (k - 1)).1) ∧
      Step k (if k = 0 then f₀ else (seq (k - 1)).1) (if k = 0 then 0 else (seq (k - 1)).2.1)
        (seq k).2.2.1 (seq k).2.2.2.1 (seq k).2.2.2.2.1 (seq k).2.2.2.2.2 ∧
      (seq k).1 = (fun x ↦ if x ∈ (seq k).2.2.2.2.1 then 0 else
        (if k = 0 then f₀ else (seq (k - 1)).1) x) ∧
      (seq k).2.1 = (seq k).2.2.2.1 := by
    intro k; induction k with
    | zero =>
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep 0 f₀ 0 hinv0))))
      exact ⟨hinv0, hsp, rfl, rfl⟩
    | succ k ih =>
      have hinv_k : Inv (k + 1) (seq k).1 := by rw [ih.2.2.1]; exact ih.2.1.2.2.2.2.1
      have hseq_eq_mk : seq (k + 1) = mkNext (k + 1) (seq k) hinv_k := by
        simp [seq, hinv_k]
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep (k + 1) (seq k).1 (seq k).2.1 hinv_k))))
      refine ⟨hinv_k, ?_, ?_, ?_⟩
      · simpa only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hseq_eq_mk] using hsp
      · simp [hseq_eq_mk, mkNext]
      · simp [hseq_eq_mk, mkNext]
  let f_seq : ℕ → X → ℝ := fun k ↦ if k = 0 then f₀ else (seq (k - 1)).1
  let N₀ : ℕ → ℕ := fun k ↦ (seq k).2.2.1
  let N : ℕ → ℕ := fun k ↦ (seq k).2.2.2.1
  let U : ℕ → Set X := fun k ↦ (seq k).2.2.2.2.1
  let E : ℕ → Set X := fun k ↦ (seq k).2.2.2.2.2
  have hst : ∀ k, Step k (f_seq k) (if k = 0 then 0 else N (k - 1))
      (N₀ k) (N k) (U k) (E k) := fun k ↦ by
    have h1 := (hseq_step k).2.1
    cases k with
    | zero => exact h1
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte] at h1 ⊢
      rwa [(hseq_step k).2.2.2] at h1
  have hN₀_gt : ∀ k, M k < N₀ k := fun k ↦ (le_max_right _ _).trans_lt (hst k).1
  have hN_eq : ∀ k, N k = 5 * N₀ k := fun k ↦ (hst k).2.1
  have hN_succ : ∀ k, N k < N (k + 1) := fun k ↦ by
    have h1 : N k < N₀ (k + 1) := (le_max_left _ _).trans_lt (hst (k + 1)).1
    rw [hN_eq (k + 1)]; omega
  have hf_seq_succ : ∀ k, f_seq (k + 1) =
      fun x ↦ if x ∈ U k then 0 else f_seq k x :=
    fun k ↦ (hseq_step k).2.2.1
  have hUm : ∀ k, MeasurableSet (U k) := fun k ↦ (hst k).2.2.1
  have hseq_eq : ∀ (k : ℕ) (x : X),
      f_seq k x = if x ∈ ⋃ j ∈ Finset.range k, U j then 0 else f₀ x := fun k ↦ by
    induction k with
    | zero => intro x; simp [f_seq]
    | succ k ih =>
      intro x; rw [hf_seq_succ k]; change (if x ∈ U k then 0 else f_seq k x) = _
      rw [ih x, Finset.range_add_one]; by_cases hxU : x ∈ U k <;> simp [hxU]
  let U_all : Set X := ⋃ i : ℕ, U i
  have hU_all_m : MeasurableSet U_all := MeasurableSet.iUnion hUm
  let f : X → ℝ := fun x ↦ if x ∈ U_all then 0 else f₀ x
  have hf_eq : f = (Set.univ \ U_all).indicator f₀ := by
    ext x; by_cases hxU : x ∈ U_all <;> simp [f, hxU]
  have hf_int : Integrable f μ := hf_eq ▸ hf₀.indicator (MeasurableSet.univ.diff hU_all_m)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp [f]; split_ifs <;> [exact le_rfl; exact hf₀_nonneg x]
  have hInt_U_all_lt : ∫ x in U_all, f₀ x ∂μ < 12.07 * ∑' i : ℕ, b i := by
    have hseq_diff : ∀ k : ℕ, ∫ x, f₀ x ∂μ - ∫ x, f_seq k x ∂μ =
        ∫ x in ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ := fun k ↦ by
      have hmS : MeasurableSet (Set.univ \ ⋃ j ∈ Finset.range k, U j) :=
        MeasurableSet.univ.diff (Finset.measurableSet_biUnion _ fun j _ ↦ hUm j)
      have heq : f_seq k = (Set.univ \ ⋃ j ∈ Finset.range k, U j).indicator f₀ := by
        ext x; rw [hseq_eq k x]; split_ifs with hx
        · exact (Set.indicator_of_notMem (fun hm ↦ ((Set.mem_sdiff x).mp hm).2 hx) f₀).symm
        · exact (Set.indicator_of_mem ((Set.mem_sdiff x).mpr ⟨Set.mem_univ x, hx⟩) f₀).symm
      have h2 := setIntegral_union disjoint_sdiff_right hmS hf₀.integrableOn hf₀.integrableOn
      rw [Set.union_sdiff_cancel (Set.subset_univ _), setIntegral_univ] at h2
      rw [heq, integral_indicator hmS]; linarith
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x in ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ)
        atTop (𝓝 (∫ x in U_all, f₀ x ∂μ)) := by
      have hunion_eq : U_all = ⋃ k : ℕ, ⋃ j ∈ Finset.range k, U j := by
        ext x; simp only [U_all, mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩, fun ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩⟩
      rw [hunion_eq]; exact tendsto_setIntegral_of_monotone
        (fun k ↦ Finset.measurableSet_biUnion _ fun j _ ↦ hUm j)
        (fun _ _ hkm ↦ Set.biUnion_mono (Finset.range_mono hkm) fun _ _ ↦ Subset.rfl)
        hf₀.integrableOn
    have hle_tsum : ∫ x in U_all, f₀ x ∂μ ≤ 12.06 * ∑' i : ℕ, b i :=
      le_of_tendsto' hlim_int fun k ↦ by
        have hlow_k : ∫ x, f₀ x ∂μ - 12.06 * ∑ j ∈ Finset.range k, b j ≤ ∫ x, f_seq k x ∂μ :=
          (hseq_step k).1.2.2.1
        have hpart : ∫ x in ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ ≤
            12.06 * ∑ j ∈ Finset.range k, b j := by
          linarith [hlow_k, hseq_diff k]
        exact hpart.trans (mul_le_mul_of_nonneg_left
          (hb_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ (hb_pos _).le) (by norm_num))
    have htsum_pos : 0 < ∑' i : ℕ, b i :=
      (hb_pos 0).trans_le (hb_sum.le_tsum 0 fun _ _ ↦ (hb_pos _).le)
    linarith
  have hnorm_lt : ∫ x, |f₀ x - f x| ∂μ < 12.07 * ∑' i : ℕ, b i := by
    have heq : (fun x ↦ |f₀ x - f x|) = U_all.indicator f₀ := by
      ext x; dsimp [f]; split_ifs with hxU
      · rw [sub_zero, abs_of_nonneg (hf₀_nonneg x), Set.indicator_of_mem hxU]
      · rw [sub_self, abs_zero, Set.indicator_of_notMem hxU]
    rw [heq, integral_indicator hU_all_m]; exact hInt_U_all_lt
  have hN_gt : ∀ k, M k < N k := fun k ↦ (hN₀_gt k).trans_le (by rw [hN_eq k]; omega)
  refine ⟨N, f, hN_gt, fun k ↦ Nat.one_le_of_lt (hN_gt k), hf_int, hf_nonneg, hnorm_lt, fun k ↦ ?_⟩
  have hN_mono : ∀ {j m : ℕ}, j ≤ m → N j ≤ N m := fun hjm ↦ by
    induction hjm with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hN_succ m).le
  let tailEx : ℕ → Set X := fun i ↦
    U (k + 1 + i) ∪ outerSetBoundary n (U (k + 1 + i)) (N k)
  let Bad : Set X := E k ∪ ⋃ i : ℕ, tailEx i
  have hBad_m : MeasurableSet Bad := (hst k).2.2.2.1.union
    (MeasurableSet.iUnion fun i ↦ (hUm _).union
      (measurableSet_outerSetBoundary (hUm (k + 1 + i))))
  have hBad_lt : μ Bad < ENNReal.ofReal (6 * ∑' i : ℕ, b (k + i)) := by
    have htail_bound : ∀ i : ℕ,
        μ (tailEx i) ≤ ENNReal.ofReal (6 * b (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * b k) :=
          fun i ↦ by
      have hout_sub : outerSetBoundary n (U (k + 1 + i)) (N k) ⊆
          outerSetBoundary n (U (k + 1 + i)) (N (k + 1 + i)) :=
        outerSetBoundary_mono (hN_mono (show k ≤ k + 1 + i by omega)) _
      have hη_bound : η_tail (k + 1 + i) ≤ (1 / 2 : ℝ) ^ (i + 2) * b k :=
        mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (prefixMin_le (by omega)) (prefixMin_pos hb_pos _).le (by positivity)
      calc μ (tailEx i)
        _ ≤ μ (U (k + 1 + i)) +
              μ (outerSetBoundary n (U (k + 1 + i)) (N k)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (6 * b (k + 1 + i)) + ENNReal.ofReal (η_tail (k + 1 + i)) := by
            rw [(hst (k + 1 + i)).2.2.2.2.2.1]
            exact add_le_add_right
              ((measure_mono hout_sub).trans (hst (k + 1 + i)).2.2.2.2.2.2.2.1.le) _
        _ ≤ ENNReal.ofReal (6 * b (k + 1 + i)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 2) * b k) :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hη_bound) _
        _ = ENNReal.ofReal (6 * b (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * b k) :=
            (ENNReal.ofReal_add (by positivity [hb_pos (k + 1 +
              i)]) (by positivity [hb_pos k])).symm
    have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum1 : Summable (fun i : ℕ ↦ 6 * b (k + 1 + i)) :=
      (hb_sum.comp_injective (add_right_injective (k + 1))).mul_left 6
    have hsum2 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 2) * b k) :=
      (hgeom.mul_left (b k / 4)).congr fun i ↦ by rw [pow_add (1 / 2 : ℝ) i 2]; ring
    have htsum_tail_eq :
        ∑' i : ℕ, ENNReal.ofReal (6 * b (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * b k) =
        ENNReal.ofReal (6 * ∑' i : ℕ, b (k + 1 + i) + b k / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity [hb_pos (k + 1 + i), hb_pos k])
        (hsum1.add hsum2), hsum1.tsum_add hsum2, tsum_mul_left]
      congr 1
      have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 2) * b k) =
          fun i : ℕ ↦ (b k / 4) * (1 / 2 : ℝ) ^ i := by
        ext i; rw [pow_add (1 / 2 : ℝ) i 2]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have htsum_shift : ∑' i : ℕ, b (k + i) = b k + ∑' i : ℕ, b (k + 1 + i) := by
      have hs : Summable (fun i : ℕ ↦ b (k + i)) := hb_sum.comp_injective (add_right_injective k)
      rw [hs.tsum_eq_zero_add, add_zero]
      exact congrArg (b k + ·) (tsum_congr fun i ↦ by congr 1; omega)
    calc μ Bad
      _ ≤ μ (E k) + ∑' i : ℕ, μ (tailEx i) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le tailEx) _)
      _ < ENNReal.ofReal (3 * b k) +
            ∑' i : ℕ, ENNReal.ofReal (6 * b (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * b k) :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top (htsum_tail_eq ▸ ENNReal.ofReal_ne_top) (tsum_le_tsum htail_bound))
            (hst k).2.2.2.2.2.2.1 (tsum_le_tsum htail_bound)
      _ = ENNReal.ofReal (3 * b k + (6 * ∑' i : ℕ, b (k + 1 + i) + b k / 2)) := by
          rw [htsum_tail_eq, ← ENNReal.ofReal_add (by positivity [hb_pos k])
            (add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ (hb_pos _).le))
              (div_nonneg (hb_pos k).le (by norm_num)))]
      _ ≤ ENNReal.ofReal (6 * ∑' i : ℕ, b (k + i)) :=
          ENNReal.ofReal_le_ofReal (by rw [htsum_shift]; linarith [hb_pos k])
  have htsum_k_lt : 6 * ∑' i : ℕ, b (k + i) < 1 / 10 := by
    have hs : Summable (fun i : ℕ ↦ b (k + i)) := hb_sum.comp_injective (add_right_injective k)
    have hle : ∑' i : ℕ, b (k + i) ≤ ∑' i : ℕ, b i :=
      hs.tsum_le_tsum_of_inj (fun i ↦ k + i) (add_right_injective k)
        (fun j _ ↦ (hb_pos j).le) (fun _ ↦ le_rfl) hb_sum
    linarith
  have hcompl_Bad : ENNReal.ofReal (1 - 6 * ∑' i : ℕ, b (k + i)) < μ (Set.univ \ Bad) := by
    have h1 : μ Bad + μ (Set.univ \ Bad) = 1 := by
      have h2 := measure_sdiff_add_inter (μ := μ) Set.univ hBad_m
      rwa [Set.univ_inter, measure_univ, add_comm] at h2
    have hle1 : ENNReal.ofReal (6 * ∑' i : ℕ, b (k + i)) ≤ 1 :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
    rw [ENNReal.ofReal_sub 1 (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ (hb_pos _).le)),
      ENNReal.ofReal_one]
    refine ENNReal.sub_lt_of_lt_add hle1 ?_
    rw [add_comm, ← h1]; exact ENNReal.add_lt_add_right (measure_ne_top μ _) hBad_lt
  have hgood_dev : ∀ x ∈ Set.univ \ Bad, ∀ j ∈ Finset.Icc (N₀ k) (N k),
      3 * b k < |cubicErgodicAverage n j f x - ∫ y, f y ∂μ| := by
    intro x hx j hj
    have hxEk : x ∉ E k := fun h1 ↦ hx.2 (Or.inl h1)
    have hxtail : ∀ i : ℕ, x ∉ tailEx i := fun i h1 ↦ hx.2 (Or.inr (mem_iUnion.mpr ⟨i, h1⟩))
    have havg_eq : cubicErgodicAverage n j f x = cubicErgodicAverage n j (f_seq (k + 1)) x := by
      simp only [cubicErgodicAverage_apply]; congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [hseq_eq (k + 1) (z +ᵥ x)]; dsimp [f]; split_ifs with hx1 hx2 hx2
      · rfl
      · exfalso; obtain ⟨m, hm⟩ := mem_iUnion.mp hx1
        rcases Nat.lt_or_ge m (k + 1) with hmlt | hmge
        · exact hx2 (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmlt, hm⟩)
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmge
          exact hxtail i (Or.inr (outerSetBoundary_mono (Finset.mem_Icc.mp hj).2 _
            (mem_outerSetBoundary_iff.mpr ⟨fun h1 ↦ hxtail i (Or.inl h1), z, hz, hm⟩)))
      · exfalso; rcases mem_iUnion₂.mp hx2 with ⟨m, _, hm⟩; exact hx1 (mem_iUnion.mpr ⟨m, hm⟩)
      · rfl
    have hInt_f_le : ∫ y, f y ∂μ ≤ ∫ y, f_seq (k + 1) y ∂μ := by
      refine integral_mono hf_int (hseq_step (k + 1)).1.1 fun y ↦ ?_
      rw [hseq_eq (k + 1) y]; dsimp [f]; split_ifs with hy1 hy2 hy2
      · exact le_rfl
      · exact hf₀_nonneg y
      · exfalso; rcases mem_iUnion₂.mp hy2 with ⟨m, _, hm⟩; exact hy1 (mem_iUnion.mpr ⟨m, hm⟩)
      · exact le_rfl
    have hdev_k := (hst k).2.2.2.2.2.2.2.2 x hxEk j hj
    rw [hf_seq_succ k] at havg_eq hInt_f_le
    rw [havg_eq]
    by_cases hxUk : x ∈ U k
    · rw [(hdev_k.1 hxUk), zero_sub, abs_neg]
      have hInt_f_eq : ∫ y, f y ∂μ = ∫ y, f₀ y ∂μ - ∫ y in U_all, f₀ y ∂μ := by
        rw [hf_eq, integral_indicator (MeasurableSet.univ.diff hU_all_m)]
        have h2 := setIntegral_union disjoint_sdiff_right (MeasurableSet.univ.diff hU_all_m)
          hf₀.integrableOn hf₀.integrableOn
        rw [Set.union_sdiff_cancel (Set.subset_univ _), setIntegral_univ] at h2; linarith
      have hInt_f_gt : 1 < ∫ y, f y ∂μ := by linarith
      rw [abs_of_pos ((zero_lt_one).trans hInt_f_gt)]; linarith [hb_lt_sixty k]
    · have hdiff_gt := hdev_k.2 hxUk
      have hbk_pos : 0 < b k := hb_pos k
      exact (by linarith : 3 * b k <
        cubicErgodicAverage n j (fun y ↦ if y ∈ U k then 0 else f_seq k y) x - ∫ y, f y ∂μ).trans_le
        (le_abs_self _)
  have hN₀_1 : 1 ≤ N₀ k := Nat.one_le_of_lt (hN₀_gt k)
  have hN₀_le_N : N₀ k ≤ N k := by rw [hN_eq k]; omega
  refine ⟨?_, ?_, ?_⟩
  · refine hcompl_Bad.trans_le (measure_mono fun x hx ↦ ?_)
    have h3 := hgood_dev x hx (N k) (Finset.right_mem_Icc.mpr hN₀_le_N)
    rw [Set.mem_ofPred_eq]; linarith [hb_pos k]
  · refine hcompl_Bad.trans_le (measure_mono fun x hx ↦ ?_)
    rw [Set.mem_ofPred_eq, hN_eq k]
    exact cesaro_avg_gt_of_tail_ge hN₀_1 (fun _ ↦ abs_nonneg _) (hb_pos k)
      (by norm_num : (5 / 4 : ℝ) < 3) (fun j hj ↦ (hgood_dev x hx j (hN_eq k ▸ hj)).le)
  · have hGk_gt : ENNReal.ofReal (9 / 10) < μ (Set.univ \ Bad) :=
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans hcompl_Bad
    have hGk_real : (9 / 10 : ℝ) ≤ (μ (Set.univ \ Bad)).toReal := by
      rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      exact ENNReal.toReal_mono (measure_ne_top μ _) hGk_gt.le
    have hcomp_int : ∀ j : ℕ, Integrable (fun x ↦ |cubicErgodicAverage n j f x - ∫ y, f y ∂μ|) μ :=
      fun j ↦ ((integrable_cubicErgodicAverage j hf_int).sub (integrable_const _)).abs
    rw [hN_eq k]
    refine cesaro_avg_gt_of_tail_ge hN₀_1 (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (hb_pos k) (by norm_num : (5 / 4 : ℝ) < 27 / 10) fun j hj ↦ ?_
    have hind_int : Integrable ((Set.univ \ Bad).indicator (fun _ ↦ 3 * b k)) μ :=
      (integrable_const (3 * b k)).indicator (MeasurableSet.univ.diff hBad_m)
    have hmono := integral_mono hind_int (hcomp_int j) fun x ↦ by
      by_cases hx : x ∈ Set.univ \ Bad
      · rw [Set.indicator_of_mem hx]; exact (hgood_dev x hx j (hN_eq k ▸ hj)).le
      · rw [Set.indicator_of_notMem hx]; exact abs_nonneg _
    rw [integral_indicator_const (3 * b k) (MeasurableSet.univ.diff hBad_m), smul_eq_mul,
      Measure.real] at hmono
    nlinarith [hb_pos k]

private lemma rescaled_integral_deviations {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a b : ℕ → ℝ} {c s : ℝ} (hs : 0 < s) (hcs : s * c = 1) (hb_sum : Summable b) {K₀ : ℕ}
    (hb_eq : ∀ k, K₀ ≤ k → b k = c * a k) {N : ℕ → ℕ} {f' : X → ℝ}
    (hall : ∀ k : ℕ,
      ENNReal.ofReal (1 - 6 * ∑' i : ℕ, b (k + i)) <
        μ {x : X | b k < |cubicErgodicAverage n (N k) f' x - ∫ y, f' y ∂μ|} ∧
      ENNReal.ofReal (1 - 6 * ∑' i : ℕ, b (k + i)) <
        μ {x : X | b k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
          |cubicErgodicAverage n j f' x - ∫ y, f' y ∂μ|} ∧
      b k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
        ∫ x, |cubicErgodicAverage n j f' x - ∫ y, f' y ∂μ| ∂μ) :
    let f : X → ℝ := fun y ↦ s * f' y
    Tendsto (fun k : ℕ ↦
      μ {x : X | a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|}) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ ↦
      μ {x : X | a k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
        |cubicErgodicAverage n j f x - ∫ y, f y ∂μ|}) atTop (𝓝 1) ∧
    ∀ᶠ k : ℕ in atTop, a k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
      ∫ x, |cubicErgodicAverage n j f x - ∫ y, f y ∂μ| ∂μ := by
  intro f
  have hlim_low : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 6 * ∑' i : ℕ, b (k + i)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 6 * ∑' i : ℕ, b (k + i)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tsum_shift_tendsto_zero hb_sum).const_mul 6)
    simpa [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp h1
  have habs_scale : ∀ (j : ℕ) (x : X),
      |cubicErgodicAverage n j f x - ∫ y, f y ∂μ| =
        s * |cubicErgodicAverage n j f' x - ∫ y, f' y ∂μ| := fun j x ↦ by
    have h1 : cubicErgodicAverage n j f x - ∫ y, f y ∂μ =
        s * (cubicErgodicAverage n j f' x - ∫ y, f' y ∂μ) := by
      change cubicErgodicAverage n j (fun y ↦ s * f' y) x - ∫ y, s * f' y ∂μ = _
      rw [cubicErgodicAverage_smul, integral_const_mul, mul_sub]
    rw [h1, abs_mul, abs_of_pos hs]
  have hscale_a : ∀ {k : ℕ} {v : ℝ}, K₀ ≤ k → b k < v → a k < s * v := fun {k} {v} hk hv ↦ by
    rw [hb_eq k hk] at hv
    calc a k = s * (c * a k) := by rw [← mul_assoc, hcs, one_mul]
      _ < s * v := mul_lt_mul_of_pos_left hv hs
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ prob_le_one)
    filter_upwards [eventually_ge_atTop K₀] with k hk
    refine (hall k).1.le.trans (measure_mono fun x hx ↦ ?_)
    rw [Set.mem_ofPred_eq] at hx ⊢; rw [habs_scale (N k) x]; exact hscale_a hk hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ prob_le_one)
    filter_upwards [eventually_ge_atTop K₀] with k hk
    refine (hall k).2.1.le.trans (measure_mono fun x hx ↦ ?_)
    rw [Set.mem_ofPred_eq] at hx ⊢
    simp_rw [habs_scale _ x]; rw [← Finset.mul_sum, ← mul_left_comm]; exact hscale_a hk hx
  · filter_upwards [eventually_ge_atTop K₀] with k hk
    simp_rw [habs_scale _ _, integral_const_mul, ← Finset.mul_sum, ← mul_left_comm]
    exact hscale_a hk (hall k).2.2

/-- **Remark 2 (`aa25arx.tex:68`)**: for an ergodic measure-preserving $\mathbb{Z}^n$-action
($n \ge 1$) on a countably separated atomless probability space $(X, \mu)$ (with no essential
freeness assumption), any summable sequence $a_k > 0$, any nonnegative $f_0 \in L^1(X, \mu)$, any
$\varepsilon > 0$, and any sequence $M_k$, there exist $N_k > M_k$ ($N_k \ge 1$) and nonnegative
$f \in L^1(X, \mu)$ with $\int_X |f_0 - f| \, d\mu < \varepsilon$ such that
$\mu(\{x : a_k < |A(x, N_k, f) - \int_X f \, d\mu|\}) \to 1$,
$\mu(\{x : a_k < \frac{1}{N_k} \sum_{j=1}^{N_k} |A(x, j, f) - \int_X f \, d\mu|\}) \to 1$, and
$a_k < \frac{1}{N_k} \sum_{j=1}^{N_k} \int_X |A(x, j, f) - \int_X f \, d\mu| \, d\mu$
for all sufficiently large $k$. -/
theorem exists_slowConvergence_integral_deviations {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ (∀ k, 1 ≤ N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, |f₀ x - f x| ∂μ < ε ∧
      Tendsto (fun k : ℕ ↦
        μ {x : X | a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|}) atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ ↦
        μ {x : X | a k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
          |cubicErgodicAverage n j f x - ∫ y, f y ∂μ|}) atTop (𝓝 1) ∧
      ∀ᶠ k : ℕ in atTop, a k < (N k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N k),
        ∫ x, |cubicErgodicAverage n j f x - ∫ y, f y ∂μ| ∂μ := by
  classical
  let I₀ : ℝ := ∫ x, f₀ x ∂μ
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg hf₀_nonneg
  by_cases hI₀_pos : 0 < I₀
  · let lam : ℝ := (7 / 4 : ℝ) / I₀
    have hlam_pos : 0 < lam := div_pos (by norm_num) hI₀_pos
    let f₀' : X → ℝ := fun x ↦ lam * f₀ x
    have hf₀' : Integrable f₀' μ := hf₀.const_mul lam
    have hf₀'_nonneg : ∀ x, 0 ≤ f₀' x := fun x ↦ mul_nonneg hlam_pos.le (hf₀_nonneg x)
    have hInt_f₀' : ∫ x, f₀' x ∂μ = 7 / 4 := by
      dsimp [f₀', lam, I₀]; rw [integral_const_mul, div_mul_cancel₀ _ hI₀_pos.ne']
    let δ₀ : ℝ := min (1 / 60 : ℝ) (lam * ε / 13)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
    obtain ⟨K₀, b, hb_pos, hb_sum, hb_tsum_lt, hb_eq⟩ :=
      exists_rescaled_summable_bound ha_pos ha_sum hlam_pos hδ₀_pos
    obtain ⟨N, f', hN_gt, hN_1, hf'_int, hf'_nonneg, hnorm_f', hdev_all⟩ :=
      exists_slowConvergence_integral_deviations_normalized hn hf₀' hf₀'_nonneg
        (by linarith) (by linarith) hb_pos hb_sum (hb_tsum_lt.trans_le (min_le_left _ _)) M
    let f : X → ℝ := fun x ↦ lam⁻¹ * f' x
    have hnorm_lt : ∫ x, |f₀ x - f x| ∂μ < ε := by
      have heq : (fun x ↦ |f₀ x - f x|) = fun x ↦ lam⁻¹ * |f₀' x - f' x| := by
        ext x; dsimp [f, f₀']
        have h1 : f₀ x - lam⁻¹ * f' x = lam⁻¹ * (lam * f₀ x - f' x) := by
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
        rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
      rw [heq, integral_const_mul]
      have h1 : (∑' i : ℕ, b i) * 13 < lam * ε :=
        (lt_div_iff₀ (by norm_num)).mp (hb_tsum_lt.trans_le (min_le_right _ _))
      have hnn : 0 ≤ ∑' i : ℕ, b i := tsum_nonneg fun _ ↦ (hb_pos _).le
      calc lam⁻¹ * ∫ x, |f₀' x - f' x| ∂μ
        _ ≤ lam⁻¹ * (12.07 * ∑' i : ℕ, b i) :=
            mul_le_mul_of_nonneg_left hnorm_f'.le (inv_nonneg.mpr hlam_pos.le)
        _ < lam⁻¹ * (lam * ε) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hlam_pos)
        _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    obtain ⟨hpt, havg, hint⟩ := rescaled_integral_deviations (inv_pos.mpr hlam_pos)
      (inv_mul_cancel₀ hlam_pos.ne') hb_sum hb_eq hdev_all
    exact ⟨N, f, hN_gt, hN_1, hf'_int.const_mul lam⁻¹,
      fun x ↦ mul_nonneg (inv_nonneg.mpr hlam_pos.le) (hf'_nonneg x), hnorm_lt, hpt, havg, hint⟩
  · have hf₀_ae : f₀ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf₀_nonneg hf₀).mp
      (le_antisymm (not_lt.mp hI₀_pos) hI₀_nonneg)
    let c₀ : ℝ := min (1 / 2 : ℝ) (ε / 4)
    have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
    let f₀' : X → ℝ := fun _ ↦ 5 / 3
    have hf₀' : Integrable f₀' μ := integrable_const (5 / 3)
    have hInt_f₀' : ∫ x, f₀' x ∂μ = 5 / 3 := by simp [f₀']
    obtain ⟨K₀, b, hb_pos, hb_sum, hb_tsum_lt, hb_eq⟩ :=
      exists_rescaled_summable_bound ha_pos ha_sum (inv_pos.mpr hc₀_pos)
        (by norm_num : (0 : ℝ) < 1 / 60)
    obtain ⟨N, f', hN_gt, hN_1, hf'_int, hf'_nonneg, hnorm_f', hdev_all⟩ :=
      exists_slowConvergence_integral_deviations_normalized hn hf₀' (fun _ ↦ by norm_num)
        (by linarith) (by linarith) hb_pos hb_sum hb_tsum_lt M
    let f : X → ℝ := fun x ↦ c₀ * f' x
    have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ mul_nonneg hc₀_pos.le (hf'_nonneg x)
    have hInt_f'_lt2 : ∫ x, f' x ∂μ < 2 := by
      have hle : ∫ x, f' x ∂μ - ∫ x, f₀' x ∂μ ≤ ∫ x, |f₀' x - f' x| ∂μ := by
        calc ∫ x, f' x ∂μ - ∫ x, f₀' x ∂μ
          _ = ∫ x, (f' x - f₀' x) ∂μ := (integral_sub hf'_int hf₀').symm
          _ ≤ ∫ x, |f' x - f₀' x| ∂μ :=
              integral_mono (hf'_int.sub hf₀') (hf'_int.sub hf₀').abs fun x ↦ le_abs_self _
          _ = ∫ x, |f₀' x - f' x| ∂μ :=
              integral_congr_ae (Eventually.of_forall fun x ↦ abs_sub_comm _ _)
      have hle12 : 12.07 * ∑' i : ℕ, b i ≤ 12.07 * (1 / 60 : ℝ) :=
        mul_le_mul_of_nonneg_left hb_tsum_lt.le (by norm_num)
      linarith [hInt_f₀', hnorm_f', hle12, show (12.07 : ℝ) * (1 / 60 : ℝ) < 1 / 3 by norm_num]
    have hnorm_lt : ∫ x, |f₀ x - f x| ∂μ < ε := by
      have hae_eq : (fun x ↦ |f₀ x - f x|) =ᵐ[μ] f := by
        filter_upwards [hf₀_ae] with x hx
        rw [hx, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hf_nonneg x)]
      rw [integral_congr_ae hae_eq]; dsimp [f]; rw [integral_const_mul]
      have hc₀_le : c₀ ≤ ε / 4 := min_le_right _ _
      have hInt_nonneg : 0 ≤ ∫ x, f' x ∂μ := integral_nonneg hf'_nonneg
      nlinarith
    obtain ⟨hpt, havg, hint⟩ := rescaled_integral_deviations hc₀_pos (mul_inv_cancel₀ hc₀_pos.ne')
      hb_sum hb_eq hdev_all
    exact ⟨N, f, hN_gt, hN_1, hf'_int.const_mul c₀, hf_nonneg, hnorm_lt, hpt, havg, hint⟩

end

end Papers.arxiv_2508_00463
