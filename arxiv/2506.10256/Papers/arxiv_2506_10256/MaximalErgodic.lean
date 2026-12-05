module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10256.MovingAverage

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.StrongLaw

/-!
# Maximal Law of Large Numbers for Short-Memory Moving Averages

Maximal weak/strong law of large numbers over linearly growing horizons $[0, \lfloor n \theta
\rfloor]$ for consecutive block partial sums $S_j^n$ of doubly infinite short-memory heavy-tailed
moving averages (`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Main declarations

* `tendsto_measureReal_gt_zero_of_ae_tendsto_zero`: convergence in probability to $0$ from
  almost-sure convergence to $0$.
* `tendsto_exists_partialSum_norm_gt_zero`: for every $\theta \ge 0$ and $\varepsilon > 0$,
  $P(\exists j \in [0, \lfloor n \theta \rfloor],\, \|S_j^n\| > n \varepsilon) \to 0$ as
  $n \to \infty$.

## Source correspondence

Corresponds to `ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`):
* `\label{c:range}` (maximal ergodic negligibility step):
  `tendsto_exists_partialSum_norm_gt_zero`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

section MaximalSLLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

private lemma integrable_finset_fun_sum {G ι : Type*}
    [NormedAddCommGroup G] (s : Finset ι) {f : ι → Ω → G}
    (hf : ∀ k ∈ s, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have h1 : (fun ω ↦ ∑ r ∈ insert k s, f r ω) = fun ω ↦ f k ω + ∑ r ∈ s, f r ω :=
        funext fun _ ↦ Finset.sum_insert hk
      rw [h1]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma integral_finset_fun_sum {G ι : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (s : Finset ι) {f : ι → Ω → G}
    (hf : ∀ k ∈ s, Integrable (f k) P) :
    ∫ ω, (∑ k ∈ s, f k ω) ∂P = ∑ k ∈ s, ∫ ω, f k ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have h1 : (fun ω ↦ ∑ r ∈ insert k s, f r ω) = fun ω ↦ f k ω + ∑ r ∈ s, f r ω :=
        funext fun _ ↦ Finset.sum_insert hk
      rw [h1, Finset.sum_insert hk,
        integral_add (hf k (Finset.mem_insert_self k s))
          (integrable_finset_fun_sum s fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)),
        ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

omit [MeasurableSpace Ω] in
private lemma partialSum_nonneg_eq_sub
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) {j : ℤ} (hj : 0 ≤ j) (ω : Ω) :
    partialSum A Z n j ω =
      partialSum A Z (j.toNat + n) 0 ω - partialSum A Z j.toNat 0 ω := by
  simp only [partialSum_apply, zero_add]
  have hj_cast : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj
  have hjn_cast : ((j.toNat + n : ℕ) : ℤ) = j + (n : ℤ) := by rw [Nat.cast_add, hj_cast]
  rw [hj_cast, hjn_cast]
  have hunion : Finset.Ico (0 : ℤ) (j + (n : ℤ)) =
      Finset.Ico (0 : ℤ) j ∪ Finset.Ico j (j + (n : ℤ)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico (0 : ℤ) j) (Finset.Ico j (j + (n : ℤ))) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Ico] at hk1 hk2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private def prefixWalk
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (q : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ q then ∑ u ∈ Finset.range q.toNat, Z (u : ℤ) ω
  else - ∑ u ∈ Finset.range (-q).toNat, Z (-((u + 1 : ℕ) : ℤ)) ω

omit [MeasurableSpace Ω] in
private lemma prefixWalk_add_one (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (q : ℤ) (ω : Ω) :
    prefixWalk Z (q + 1) ω - prefixWalk Z q ω = Z q ω := by
  dsimp only [prefixWalk]
  rcases lt_trichotomy q (-1) with hlt | rfl | hgt
  · simp only [show ¬ 0 ≤ q + 1 by omega, show ¬ 0 ≤ q by omega, ↓reduceIte]
    rw [show (-q).toNat = (-(q + 1)).toNat + 1 by omega, Finset.sum_range_succ,
      show -(((-(q + 1)).toNat + 1 : ℕ) : ℤ) = q by omega]; abel
  · simp
  · simp only [show 0 ≤ q by omega, show 0 ≤ q + 1 by omega, ↓reduceIte]
    rw [show (q + 1).toNat = q.toNat + 1 by omega, Finset.sum_range_succ,
      Int.toNat_of_nonneg (show 0 ≤ q by omega), add_sub_cancel_left]

omit [MeasurableSpace Ω] in
private lemma sum_Ico_eq_prefixWalk_sub (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    {a b : ℤ} (hab : a ≤ b) (ω : Ω) :
    ∑ u ∈ Finset.Ico a b, Z u ω = prefixWalk Z b ω - prefixWalk Z a ω := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + (m : ℤ) := ⟨(b - a).toNat, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
      have hunion : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
          Finset.Ico a (a + (m : ℤ)) ∪ {a + (m : ℤ)} := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hunion, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton,
        ih (by omega), show a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 by omega,
        ← prefixWalk_add_one Z (a + (m : ℤ)) ω]; abel

private lemma tendsto_sup_range_div_zero_of_tendsto_div_zero
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha_nn : ∀ v, 0 ≤ a v)
    (hlim : Tendsto (fun v : ℕ ↦ a v / (v : ℝ)) atTop (𝓝 0))
    {K : ℕ → ℕ} {C D : ℝ} (hC : 0 ≤ C) (hK : ∀ n : ℕ, 1 ≤ n → (K n : ℝ) ≤ C * (n : ℝ) + D) :
    Tendsto (fun n : ℕ ↦
      ((Finset.range (K n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ a) / (n : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (C + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim η hη)
  let B : ℝ := (Finset.range (V + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ a
  have hB_nn : 0 ≤ B := le_trans (le_of_eq ha0.symm)
    (Finset.le_sup' a (Finset.mem_range.mpr (Nat.zero_lt_succ V)))
  have hlin_lim : Tendsto (fun n : ℕ ↦ (B + η * D) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hηC : η * C ≤ ε / 2 := by
    dsimp only [η]; rw [div_mul_eq_mul_div, mul_comm ε C]
    calc C * ε / (2 * (C + 1)) ≤ (C + 1) * ε / (2 * (C + 1)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hε.le) (by positivity)
      _ = ε / 2 := by field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
  filter_upwards [eventually_ge_atTop 1,
    hlin_lim.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hsmall
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  let S_n : ℝ := (Finset.range (K n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ a
  have hSn_nn : 0 ≤ S_n := le_trans (le_of_eq ha0.symm)
    (Finset.le_sup' a (Finset.mem_range.mpr (Nat.zero_lt_succ (K n))))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hSn_nn hn_pos.le)]
  have hSn_le : S_n ≤ B + η * (C * (n : ℝ) + D) := by
    refine Finset.sup'_le _ _ fun v hv ↦ ?_
    rw [Finset.mem_range] at hv
    by_cases hvV : v ≤ V
    · have h1 := Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hvV))
      linarith [mul_nonneg hη.le (le_trans (Nat.cast_nonneg (K n)) (hK n hn1))]
    · push Not at hvV
      have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le V) hvV)
      have hv_dist := hV v hvV.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ha_nn v) hv_pos.le)] at hv_dist
      have hav : a v ≤ η * (v : ℝ) := (div_lt_iff₀ hv_pos).mp hv_dist |>.le
      have hvK : (v : ℝ) ≤ C * (n : ℝ) + D :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hv)).trans (hK n hn1)
      exact hav.trans ((mul_le_mul_of_nonneg_left hvK hη.le).trans (le_add_of_nonneg_left hB_nn))
  calc S_n / (n : ℝ) ≤ (B + η * (C * (n : ℝ) + D)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hSn_le hn_pos.le
    _ = (B + η * D) / (n : ℝ) + η * C := by field_simp [hn_pos.ne']; ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hsmall hηC
    _ = ε := add_halves ε

/-- Convergence in probability to $0$ of upper tail probabilities $P(g_n > \eta)$ for any almost-
everywhere measurable sequence $(g_n)$ converging almost surely to $0$. -/
theorem tendsto_measureReal_gt_zero_of_ae_tendsto_zero [IsProbabilityMeasure P]
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ n, AEMeasurable (g n) P)
    (hg_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ g n ω) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | η < g n ω}) atTop (𝓝 0) := by
  let g_mk : ℕ → Ω → ℝ := fun n ↦ (hg_meas n).mk (g n)
  let F : ℕ → Ω → ℝ := fun n ω ↦ {ω' | η < g_mk n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω
  have hS_meas : ∀ n, MeasurableSet {ω | η < g_mk n ω} :=
    fun n ↦ measurableSet_lt measurable_const (hg_meas n).measurable_mk
  have hF_lim : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (Filter.Eventually.of_forall fun n ↦ aestronglyMeasurable_const.indicator (hS_meas n))
      ⟨1, Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [F]; by_cases h : ω ∈ {ω' | η < g_mk n ω'} <;> simp [h]⟩ ?_
    filter_upwards [hg_ae, ae_all_iff.mpr fun n ↦ (hg_meas n).ae_eq_mk] with ω hω hmk
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (gt_mem_nhds hη)] with n hn
    exact (Set.indicator_of_notMem (by
      simp only [Set.mem_ofPred_eq, g_mk]
      exact not_lt.mpr (by rw [← hmk n]; exact hn.le)) _).symm
  rw [integral_zero] at hF_lim
  refine hF_lim.congr fun n ↦ ?_
  dsimp only [F]
  rw [integral_indicator (hS_meas n), setIntegral_const, smul_eq_mul, mul_one]
  have hae_set : ({ω | η < g_mk n ω} : Set Ω) =ᵐ[P] {ω | η < g n ω} := by
    filter_upwards [(hg_meas n).ae_eq_mk] with ω hω; simp [g_mk, hω]
  rw [measureReal_def, measureReal_def, measure_congr hae_set]

private lemma markov_measureReal_gt_le [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c < f ω} ≤ (∫ ω, f ω ∂P) / c := by
  let f_mk := hf_int.aemeasurable.mk f
  have hS_meas : MeasurableSet {ω | c < f_mk ω} :=
    measurableSet_lt measurable_const hf_int.aemeasurable.measurable_mk
  have hae_set : ({ω | c < f ω} : Set Ω) =ᵐ[P] {ω | c < f_mk ω} := by
    filter_upwards [hf_int.aemeasurable.ae_eq_mk] with ω hω; simp [f_mk, hω]
  rw [le_div_iff₀ hc, mul_comm, measureReal_def, measure_congr hae_set, ← measureReal_def,
    show c * P.real {ω | c < f_mk ω} = ∫ ω, {ω' | c < f_mk ω'}.indicator (fun _ ↦ c) ω ∂P by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]]
  refine integral_mono_ae
    ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hS_meas) hf_int ?_
  filter_upwards [hf_int.aemeasurable.ae_eq_mk] with ω hω
  by_cases hm : c < f_mk ω
  · have hmem : ω ∈ {ω' | c < f_mk ω'} := hm
    rw [Set.indicator_of_mem hmem]
    have hm' : c < hf_int.aemeasurable.mk f ω := hm
    rw [← hω] at hm'; exact hm'.le
  · have hnmem : ω ∉ {ω' | c < f_mk ω'} := hm
    rw [Set.indicator_of_notMem hnmem]; exact hf_nn ω

private lemma aemeasurable_sup'_range {f : ℕ → Ω → ℝ} (hf : ∀ v, AEMeasurable (f v) P)
    (N : ℕ) :
    AEMeasurable
      (fun ω ↦ (Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun v ↦ f v ω)) P := by
  induction N with
  | zero => simpa using hf 0
  | succ N ih =>
      have heq :
          (fun ω ↦ (Finset.range (N + 1 + 1)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun v ↦ f v ω)) =
          ((fun ω ↦ (Finset.range (N + 1)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun v ↦ f v ω)) ⊔ f (N + 1)) := by
        ext ω
        simp only [Pi.sup_apply]
        refine le_antisymm (Finset.sup'_le _ _ fun v hv ↦ ?_) (max_le ?_ ?_)
        · rcases lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hv) with hlt | rfl
          · exact le_max_of_le_left
              (Finset.le_sup' (fun v ↦ f v ω) (Finset.mem_range.mpr hlt))
          · exact le_max_right _ _
        · exact Finset.sup'_le _ _ fun v hv ↦
            Finset.le_sup' (fun v ↦ f v ω)
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hv)))
        · exact Finset.le_sup' (fun v ↦ f v ω) (Finset.mem_range.mpr (Nat.lt_succ_self _))
      rw [heq]
      exact ih.sup (hf (N + 1))

private def walkAtom (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (v : ℕ) (ω : Ω) : ℝ :=
  ‖∑ u ∈ Finset.range v, Z (u : ℤ) ω‖ +
    ‖∑ u ∈ Finset.range v, Z (-((u + 1 : ℕ) : ℤ)) ω‖

private def walkMax (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun v ↦ walkAtom Z v ω)

omit [MeasurableSpace Ω] in
private lemma walkMax_nonneg (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    0 ≤ walkMax Z N ω := by
  have h0_mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
  have h0_eq : (0 : ℝ) = walkAtom Z 0 ω := by simp [walkAtom]
  exact (le_of_eq h0_eq).trans (Finset.le_sup' (fun v ↦ walkAtom Z v ω) h0_mem)

omit [MeasurableSpace Ω] in
private lemma norm_partialSum_truncCoeffs_le_walkMax
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    {R m N : ℕ} (hmR : m + R ≤ N) (ω : Ω) :
    ‖partialSum (truncCoeffs A R) Z m 0 ω‖ ≤ coeffAbsSum A * (2 * walkMax Z N ω) := by
  simp only [partialSum_apply, zero_add]
  have himg : Finset.Ico (0 : ℤ) (m : ℤ) =
      (Finset.range m).image (fun k : ℕ ↦ (k : ℤ)) := by
    ext u; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨u.toNat, by omega, by omega⟩, fun ⟨k, hk, hu⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image fun a _ b _ hab ↦ Nat.cast_injective hab]
  have hma : ∀ k : ℕ, movingAvg (truncCoeffs A R) Z (k : ℤ) ω =
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), A r (Z ((k : ℤ) - r) ω) := fun k ↦ by
    rw [movingAvg_apply, tsum_eq_sum (s := Finset.Icc (-(R : ℤ)) (R : ℤ)) fun r hr ↦ ?_]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr; simp [truncCoeffs_def, abs_le.mpr hr]
    · rw [Finset.mem_Icc] at hr
      simp [truncCoeffs_def, show ¬ |r| ≤ (R : ℤ) from fun hle ↦ hr (abs_le.mp hle)]
  simp_rw [hma]; rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have hpw_le : ∀ q : ℤ, q.natAbs ≤ N → ‖prefixWalk Z q ω‖ ≤ walkMax Z N ω :=
    fun q hq ↦ by
      dsimp only [prefixWalk, walkMax]
      split_ifs with hq0
      · have hv : q.toNat ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans
          (Finset.le_sup' (fun v ↦ walkAtom Z v ω) hv)
      · rw [norm_neg]
        have hv : (-q).toNat ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans
          (Finset.le_sup' (fun v ↦ walkAtom Z v ω) hv)
  have hterm_le : ∀ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ‖∑ k ∈ Finset.range m, A r (Z ((k : ℤ) - r) ω)‖ ≤
        ‖A r‖ * (2 * walkMax Z N ω) := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr; rw [← map_sum]
    refine ((A r).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have himg_r : (Finset.range m).image (fun k : ℕ ↦ (k : ℤ) - r) =
        Finset.Ico (-r) ((m : ℤ) - r) := by
      ext u; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨k, hk, hu⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨(u + r).toNat, by omega, by omega⟩⟩
    have hsum_eq : ∑ k ∈ Finset.range m, Z ((k : ℤ) - r) ω =
        ∑ u ∈ Finset.Ico (-r) ((m : ℤ) - r), Z u ω := by
      rw [← himg_r, Finset.sum_image (f := fun u ↦ Z u ω) fun a _ b _ hab ↦ by omega]
    rw [hsum_eq, sum_Ico_eq_prefixWalk_sub Z (by omega : -r ≤ (m : ℤ) - r) ω]
    have hq1 : (-r).natAbs ≤ N := by omega
    have hq2 : ((m : ℤ) - r).natAbs ≤ N := by omega
    calc ‖prefixWalk Z ((m : ℤ) - r) ω - prefixWalk Z (-r) ω‖
        ≤ ‖prefixWalk Z ((m : ℤ) - r) ω‖ + ‖prefixWalk Z (-r) ω‖ := norm_sub_le _ _
      _ ≤ walkMax Z N ω + walkMax Z N ω := add_le_add (hpw_le _ hq2) (hpw_le _ hq1)
      _ = 2 * walkMax Z N ω := (two_mul _).symm
  calc ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ‖∑ k ∈ Finset.range m, A r (Z ((k : ℤ) - r) ω)‖
      ≤ ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖A r‖ * (2 * walkMax Z N ω) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖A r‖) * (2 * walkMax Z N ω) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ coeffAbsSum A * (2 * walkMax Z N ω) := by
        rw [coeffAbsSum_def]
        exact mul_le_mul_of_nonneg_right
          (hA_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
          (mul_nonneg zero_le_two (walkMax_nonneg Z N ω))

private def tailSumNormFn
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (R M : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range M, ‖movingAvg (tailCoeffs A R) Z (k : ℤ) ω‖

private lemma ae_tendsto_walkAtom_div_zero
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hZ0_int : Integrable (Z 0) P)
    (hmean0 : ∫ ω, Z 0 ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun v : ℕ ↦ walkAtom Z v ω / (v : ℝ)) atTop (𝓝 0) := by
  have hslln_pos : ∀ᵐ ω ∂P,
      Tendsto (fun v : ℕ ↦ ‖∑ u ∈ Finset.range v, Z (u : ℤ) ω‖ / (v : ℝ)) atTop (𝓝 0) := by
    have h1 := strong_law_ae (fun u : ℕ ↦ Z (u : ℤ)) hZ0_int
      (fun u₁ u₂ hu ↦ h_indep.indepFun (i := (u₁ : ℤ)) (j := (u₂ : ℤ)) (by omega))
      (fun u ↦ h_ident (u : ℤ))
    filter_upwards [h1] with ω hω
    simp only [Nat.cast_zero] at hω; rw [hmean0] at hω
    have hnorm0 := hω.norm
    rw [norm_zero] at hnorm0
    exact hnorm0.congr fun v ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg v)), inv_mul_eq_div]
  have hslln_neg : ∀ᵐ ω ∂P,
      Tendsto (fun v : ℕ ↦
        ‖∑ u ∈ Finset.range v, Z (-((u + 1 : ℕ) : ℤ)) ω‖ / (v : ℝ)) atTop (𝓝 0) := by
    let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun u ω ↦ Z (-((u + 1 : ℕ) : ℤ)) ω
    have hY0 : Y 0 = Z (-1) := rfl
    have hY_int : Integrable (Y 0) P := by
      rw [hY0]; exact (h_ident (-1)).integrable_iff.mpr hZ0_int
    have h1 := strong_law_ae Y hY_int
      (fun u₁ u₂ hu ↦ h_indep.indepFun
        (i := -((u₁ + 1 : ℕ) : ℤ)) (j := -((u₂ + 1 : ℕ) : ℤ)) (by omega))
      (fun u ↦ by
        rw [hY0]; exact (h_ident (-((u + 1 : ℕ) : ℤ))).trans (h_ident (-1)).symm)
    filter_upwards [h1] with ω hω
    rw [hY0, (h_ident (-1)).integral_eq, hmean0] at hω
    have hnorm0 := hω.norm
    rw [norm_zero] at hnorm0
    exact hnorm0.congr fun v ↦ by
      dsimp only [Y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg v)), inv_mul_eq_div]
  filter_upwards [hslln_pos, hslln_neg] with ω hpos hneg
  have hsum := hpos.add hneg; rw [add_zero] at hsum
  exact hsum.congr fun v ↦ by dsimp only [walkAtom]; rw [add_div]

private lemma aemeasurable_walkMax_div
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (N n : ℕ) :
    AEMeasurable (fun ω ↦ walkMax Z N ω / (n : ℝ)) P := by
  have hwalkAtom_meas : ∀ v : ℕ, AEMeasurable (walkAtom Z v) P := fun v ↦ by
    have h1 : AEMeasurable (fun ω ↦ ‖∑ u ∈ Finset.range v, Z (u : ℤ) ω‖) P :=
      (Finset.aemeasurable_fun_sum (Finset.range v)
        fun u _ ↦ (h_ident (u : ℤ)).aemeasurable_fst).norm
    have h2 : AEMeasurable (fun ω ↦ ‖∑ u ∈ Finset.range v, Z (-((u + 1 : ℕ) : ℤ)) ω‖) P :=
      (Finset.aemeasurable_fun_sum (Finset.range v)
        fun u _ ↦ (h_ident (-((u + 1 : ℕ) : ℤ))).aemeasurable_fst).norm
    exact h1.add h2
  exact (aemeasurable_sup'_range hwalkAtom_meas N).div_const (n : ℝ)

private lemma tendsto_walkMax_prob_zero [IsProbabilityMeasure P]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hZ0_int : Integrable (Z 0) P)
    (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (R : ℕ) {c_walk : ℝ} (hc_pos : 0 < c_walk) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | c_walk < walkMax Z (⌊(n : ℝ) * θ⌋₊ + n + R) ω / (n : ℝ)})
      atTop (𝓝 0) := by
  have hwalk_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ walkMax Z (⌊(n : ℝ) * θ⌋₊ + n + R) ω / (n : ℝ)) P :=
    fun n ↦ aemeasurable_walkMax_div h_ident (⌊(n : ℝ) * θ⌋₊ + n + R) n
  have hwalk_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ walkMax Z (⌊(n : ℝ) * θ⌋₊ + n + R) ω / (n : ℝ)) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_walkAtom_div_zero h_indep h_ident hZ0_int hmean0] with ω hω
    have h0 : walkAtom Z 0 ω = 0 := by simp [walkAtom]
    have hK_le : ∀ n : ℕ, 1 ≤ n →
        ((⌊(n : ℝ) * θ⌋₊ + n + R : ℕ) : ℝ) ≤ (θ + 1) * (n : ℝ) + (R : ℝ) := fun n _ ↦ by
      rw [Nat.cast_add, Nat.cast_add, add_mul, one_mul, mul_comm θ (n : ℝ)]
      have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hθ)
      linarith
    exact tendsto_sup_range_div_zero_of_tendsto_div_zero h0
      (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hω (by linarith) hK_le
  exact tendsto_measureReal_gt_zero_of_ae_tendsto_zero hwalk_meas hwalk_ae hc_pos

/-- Maximal strong/weak law of large numbers for moving averages: for every $\theta \ge 0$ and
$\varepsilon > 0$,
$P(\exists j \in [0, \lfloor n \theta \rfloor],\, \|S_j^n\| > n \varepsilon) \to 0$ as
$n \to \infty$. -/
theorem tendsto_exists_partialSum_norm_gt_zero [IsProbabilityMeasure P]
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ P.real
        {ω | ∃ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, (n : ℝ) * ε < ‖partialSum A Z n j ω‖})
      atTop (𝓝 0) := by
  have hZ0_int : Integrable (Z 0) P := integrable_innovation h_ident hRV hα 0
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨EZ, hEZ_def⟩ : ∃ EZ : ℝ, EZ = ∫ ω, ‖Z 0 ω‖ ∂P := ⟨_, rfl⟩
  have hEZ_nn : 0 ≤ EZ := by rw [hEZ_def]; exact integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨C_tail, hC_def⟩ : ∃ C_tail : ℝ, C_tail = 4 * (θ + 1) * (EZ + 1) / ε := ⟨_, rfl⟩
  have hC_pos : 0 < C_tail := by
    rw [hC_def]; exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) hε
  obtain ⟨R, hR_tail⟩ := ((tendsto_tail_norm_A_zero hA_sum).eventually
    (gt_mem_nhds (div_pos (half_pos hδ) hC_pos))).exists
  obtain ⟨c_walk, hc_def⟩ : ∃ c_walk : ℝ, c_walk = ε / (8 * (coeffAbsSum A + 1)) := ⟨_, rfl⟩
  have hc_pos : 0 < c_walk := by
    rw [hc_def]; exact div_pos hε (by linarith [coeffAbsSum_nonneg A])
  have hwalk_prob := tendsto_walkMax_prob_zero h_indep h_ident hZ0_int hmean0 hθ R hc_pos
  have htail_sum := summable_norm_tailCoeffs hA_sum R
  filter_upwards [eventually_ge_atTop 1,
    hwalk_prob.eventually (gt_mem_nhds (half_pos hδ))] with n hn1 hwalk_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  obtain ⟨M_n, hMn_def⟩ : ∃ M_n : ℕ, M_n = ⌊(n : ℝ) * θ⌋₊ + n := ⟨_, rfl⟩
  obtain ⟨K_n, hKn_def⟩ : ∃ K_n : ℕ, K_n = M_n + R := ⟨_, rfl⟩
  have hKn_eq : ⌊(n : ℝ) * θ⌋₊ + n + R = K_n := by rw [hKn_def, hMn_def]
  rw [hKn_eq] at hwalk_lt
  have htail_int : Integrable (tailSumNormFn A Z R M_n) P :=
    integrable_finset_fun_sum _ fun k _ ↦
      (integrable_movingAvg htail_sum h_ident hRV hα (k : ℤ)).norm
  have hae_split := ae_forall_summable_movingAvg hA_sum h_ident hRV hα
  have hsub_event :
      {ω | ∃ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, (n : ℝ) * ε < ‖partialSum A Z n j ω‖} ⊆
        {ω | c_walk < walkMax Z K_n ω / (n : ℝ)} ∪
          {ω | (n : ℝ) * (ε / 4) < tailSumNormFn A Z R M_n ω} ∪
          {ω | ¬ ∀ k : ℤ, Summable fun i : ℤ ↦ A i (Z (k - i) ω)} := by
    intro ω hω
    by_cases hsum_ω : ∀ k : ℤ, Summable fun i : ℤ ↦ A i (Z (k - i) ω)
    swap
    · exact Or.inr hsum_ω
    left
    rcases hω with ⟨j, hj, hgt⟩
    rw [Finset.mem_Icc] at hj
    have hjn_le : j.toNat + n ≤ M_n := by
      have h1 : (j.toNat : ℤ) ≤ ⌊(n : ℝ) * θ⌋ := by rw [Int.toNat_of_nonneg hj.1]; exact hj.2
      have h2 : (⌊(n : ℝ) * θ⌋₊ : ℤ) = ⌊(n : ℝ) * θ⌋ :=
        Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg n) hθ)
      have hfl_eq : j.toNat ≤ ⌊(n : ℝ) * θ⌋₊ := Int.ofNat_le.mp (by omega)
      omega
    rw [partialSum_nonneg_eq_sub A Z n hj.1 ω] at hgt
    have hor_m : (n : ℝ) * (ε / 2) < ‖partialSum A Z (j.toNat + n) 0 ω‖ ∨
        (n : ℝ) * (ε / 2) < ‖partialSum A Z j.toNat 0 ω‖ := by
      by_contra hboth; push Not at hboth
      linarith [norm_sub_le (partialSum A Z (j.toNat + n) 0 ω) (partialSum A Z j.toNat 0 ω)]
    obtain ⟨m, hmM, hgt_m⟩ : ∃ m ≤ M_n, (n : ℝ) * (ε / 2) < ‖partialSum A Z m 0 ω‖ :=
      hor_m.elim (fun h1 ↦ ⟨j.toNat + n, hjn_le, h1⟩)
        (fun h2 ↦ ⟨j.toNat, le_trans (Nat.le_add_right _ _) hjn_le, h2⟩)
    have hsplit_m : partialSum A Z m 0 ω =
        partialSum (truncCoeffs A R) Z m 0 ω + partialSum (tailCoeffs A R) Z m 0 ω := by
      simp only [partialSum_apply, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htr : Summable fun i : ℤ ↦ truncCoeffs A R i (Z (k - i) ω) := by
        refine summable_of_ne_finset_zero (s := Finset.Icc (-(R : ℤ)) (R : ℤ)) fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        simp [truncCoeffs_def, show ¬ |i| ≤ (R : ℤ) from fun hle ↦ hi (abs_le.mp hle)]
      have htl : Summable fun i : ℤ ↦ tailCoeffs A R i (Z (k - i) ω) := by
        have hdiff : ∀ i : ℤ, tailCoeffs A R i (Z (k - i) ω) =
            A i (Z (k - i) ω) - truncCoeffs A R i (Z (k - i) ω) := fun i ↦ by
          rw [← truncCoeffs_add_tailCoeffs (A := A) R i, add_apply, add_sub_cancel_left]
        simp_rw [hdiff]; exact (hsum_ω k).sub htr
      rw [movingAvg_apply, movingAvg_apply, movingAvg_apply, ← (htr.hasSum.add htl.hasSum).tsum_eq]
      exact tsum_congr fun i ↦ by
        rw [← truncCoeffs_add_tailCoeffs (A := A) R i, add_apply]
    rw [hsplit_m] at hgt_m
    have hor_tt : (n : ℝ) * (ε / 4) < ‖partialSum (truncCoeffs A R) Z m 0 ω‖ ∨
        (n : ℝ) * (ε / 4) < ‖partialSum (tailCoeffs A R) Z m 0 ω‖ := by
      by_contra hboth; push Not at hboth
      linarith [norm_add_le (partialSum (truncCoeffs A R) Z m 0 ω)
        (partialSum (tailCoeffs A R) Z m 0 ω)]
    rcases hor_tt with htrunc_gt | htail_gt
    · left
      rw [Set.mem_ofPred_eq, lt_div_iff₀ hn_pos]
      have hwalk_nn : 0 ≤ walkMax Z K_n ω := walkMax_nonneg Z K_n ω
      have htrunc_le : ‖partialSum (truncCoeffs A R) Z m 0 ω‖ ≤
          coeffAbsSum A * (2 * walkMax Z K_n ω) :=
        norm_partialSum_truncCoeffs_le_walkMax hA_sum Z (by omega : m + R ≤ K_n) ω
      have hA1_ne : (coeffAbsSum A + 1 : ℝ) ≠ 0 := by linarith [coeffAbsSum_nonneg A]
      have hc_mul : (2 * (coeffAbsSum A + 1)) * (c_walk * (n : ℝ)) = (n : ℝ) * (ε / 4) := by
        rw [hc_def]; field_simp [hA1_ne]; ring
      by_contra hle_c; push Not at hle_c
      have hbad : (n : ℝ) * (ε / 4) < (n : ℝ) * (ε / 4) := calc
        (n : ℝ) * (ε / 4) < ‖partialSum (truncCoeffs A R) Z m 0 ω‖ := htrunc_gt
        _ ≤ coeffAbsSum A * (2 * walkMax Z K_n ω) := htrunc_le
        _ ≤ (coeffAbsSum A + 1) * (2 * walkMax Z K_n ω) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
              (mul_nonneg zero_le_two hwalk_nn)
        _ = (2 * (coeffAbsSum A + 1)) * walkMax Z K_n ω := by ring
        _ ≤ (2 * (coeffAbsSum A + 1)) * (c_walk * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_c
              (mul_nonneg zero_le_two (add_nonneg (coeffAbsSum_nonneg A) zero_le_one))
        _ = (n : ℝ) * (ε / 4) := hc_mul
      exact lt_irrefl _ hbad
    · right
      refine lt_of_lt_of_le htail_gt ?_
      simp only [partialSum_apply, zero_add, tailSumNormFn]
      have himg : Finset.Ico (0 : ℤ) (m : ℤ) =
          (Finset.range m).image (fun k : ℕ ↦ (k : ℤ)) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨u.toNat, by omega, by omega⟩, fun ⟨k, hk, hu⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image fun a _ b _ hab ↦ Nat.cast_injective hab]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmM) fun _ _ _ ↦ norm_nonneg _)
  have hnull_zero : P.real {ω | ¬ ∀ k : ℤ, Summable fun i : ℤ ↦ A i (Z (k - i) ω)} = 0 := by
    rw [measureReal_def, ae_iff.mp hae_split, ENNReal.toReal_zero]
  have hnε4_pos : 0 < (n : ℝ) * (ε / 4) := mul_pos hn_pos (by linarith)
  have hmarkov : P.real {ω | (n : ℝ) * (ε / 4) < tailSumNormFn A Z R M_n ω} ≤ δ / 2 := by
    have h1 := markov_measureReal_gt_le htail_int
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hnε4_pos
    have hint_le : ∫ ω, tailSumNormFn A Z R M_n ω ∂P ≤
        (M_n : ℝ) * (coeffAbsSum (tailCoeffs A R) * EZ) := by
      dsimp only [tailSumNormFn]
      rw [integral_finset_fun_sum (Finset.range M_n)
        (f := fun (k : ℕ) ω ↦ ‖movingAvg (tailCoeffs A R) Z (k : ℤ) ω‖) fun k _ ↦
        (integrable_movingAvg htail_sum h_ident hRV hα (k : ℤ)).norm]
      have hterm : ∀ k ∈ Finset.range M_n,
          ∫ ω, ‖movingAvg (tailCoeffs A R) Z (k : ℤ) ω‖ ∂P ≤
            coeffAbsSum (tailCoeffs A R) * EZ := fun k _ ↦ by
        have hb := (ae_summable_and_integrable_tsum_op htail_sum
          (fun i ↦ (h_ident ((k : ℤ) - i)).trans (h_ident ((k : ℤ) - 0)).symm)
          (integrable_innovation h_ident hRV hα ((k : ℤ) - 0))).2.2.2.2
        have hEZ_k : ∫ ω, ‖Z ((k : ℤ) - 0) ω‖ ∂P = EZ := by
          rw [hEZ_def]; exact ((h_ident ((k : ℤ) - 0)).comp measurable_norm).integral_eq
        simp_rw [movingAvg_apply]
        rwa [hEZ_k, ← coeffAbsSum_def] at hb
      exact (Finset.sum_le_sum hterm).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hMn_le : (M_n : ℝ) ≤ (n : ℝ) * (θ + 1) := by
      rw [hMn_def, Nat.cast_add]; linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hθ)]
    have htot_bound : (∫ ω, tailSumNormFn A Z R M_n ω ∂P) / ((n : ℝ) * (ε / 4)) ≤
        C_tail * coeffAbsSum (tailCoeffs A R) := by
      rw [div_le_iff₀ hnε4_pos]
      calc ∫ ω, tailSumNormFn A Z R M_n ω ∂P
          ≤ (M_n : ℝ) * (coeffAbsSum (tailCoeffs A R) * EZ) := hint_le
        _ ≤ ((n : ℝ) * (θ + 1)) * (coeffAbsSum (tailCoeffs A R) * (EZ + 1)) :=
            mul_le_mul hMn_le (mul_le_mul_of_nonneg_left (by linarith) (coeffAbsSum_nonneg _))
              (mul_nonneg (coeffAbsSum_nonneg _) hEZ_nn) (mul_nonneg hn_pos.le (by linarith))
        _ = C_tail * coeffAbsSum (tailCoeffs A R) * ((n : ℝ) * (ε / 4)) := by
            rw [hC_def]; field_simp [hε.ne']
    have hR_lt : C_tail * coeffAbsSum (tailCoeffs A R) < δ / 2 := by
      rw [coeffAbsSum_tailCoeffs]; exact (lt_div_iff₀' hC_pos).mp hR_tail
    exact h1.trans (htot_bound.trans hR_lt.le)
  have hunion_le : P.real
      {ω | ∃ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, (n : ℝ) * ε < ‖partialSum A Z n j ω‖} ≤
      P.real {ω | c_walk < walkMax Z K_n ω / (n : ℝ)} +
        P.real {ω | (n : ℝ) * (ε / 4) < tailSumNormFn A Z R M_n ω} +
        P.real {ω | ¬ ∀ k : ℤ, Summable fun i : ℤ ↦ A i (Z (k - i) ω)} :=
    (measureReal_mono hsub_event).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

end MaximalSLLN

end Papers.arxiv_2506_10256

end
