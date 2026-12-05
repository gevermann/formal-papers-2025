module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.CylinderSeparation

/-!
# Kneading Generating Series and Monotonicity on Admissible Hole Pairs

This module introduces the scaled kneading function $\tilde{K}_{\mathbf{a},\mathbf{b}}(t)$ and the
weighted decomposition generating series $Q_{\mathbf{a},\mathbf{b}}(q_0^{-t}, q_1^{-t})$ for binary
open-hole subshifts $\Omega_{\mathbf{a},\mathbf{b}}$, establishing the generating-series identities
and monotonicity properties on the admissible set $W$:

- **Scaled kneading function (`kneadingScaled`)**: zero and positivity criteria for $t > 0$, joint
  continuity on `{t > 0}`, and 1D continuity on `Ioi 0`.
- **Kneading generating series (`holeDecompSum`, `holeDecompSeries`)**: finite-length discrete
  convolution identities on $W$, the generating-series identities
  $L(t) = \frac{1}{q_1^t - 1} + Q(t) A(t)$ and $Q(t) \tilde{K}(t) = 1$ above the critical
  exponent, positivity and monotonicity of $\tilde{K}$, divergence $L(t), Q(t) \to +\infty$ as
  $t \downarrow s$ when $s > 0$, and vanishing $\tilde{K}_{\mathbf{a},\mathbf{b}}(s) = 0$ at a
  positive critical exponent.

## Main declarations

* `kneadingScaled`, `continuousOn_kneadingScaled`,
  `continuousOn_kneadingScaled_Ioi`.
* `holeDecompSum`, `holeDecompSeries`,
  `weightedPrefixSum_succ_eq_decomp`,
  `holeDecompSum_kneading_conv_eq`,
  `tsum_weightedPrefixSum_succ_eq`,
  `holeDecompSeries_mul_kneadingScaled`.
* `kneadingScaled_pos_of_gt`,
  `doubleBaseEval_rpow_lt_of_gt`,
  `kneadingScaled_eq_zero_of_pos`,
  `doubleBaseEval_rpow_eq_of_pos`,
  `kneadingScaled_mono_of_ge`,
  `kneadingScaled_strictMono_of_pos`.

## Source correspondence

* `uniquehd.tex`:
  - , , , :
    `weightedPrefixSum_succ_eq_decomp`, `holeDecompSum_kneading_conv_eq`,
    `tsum_weightedPrefixSum_succ_eq`, `holeDecompSeries_mul_kneadingScaled`,
    `kneadingScaled_pos_of_gt`, `doubleBaseEval_rpow_eq_of_pos`, `kneadingScaled_mono_of_ge`,
    `kneadingScaled_strictMono_of_pos`.

## Formalization Notes

* On line 711 of `uniquehd.tex`,
  $\tilde{K}_{\mathbf{a},\mathbf{b}}(t)$ is stated to be strictly increasing for $t \ge s$ when a
  largest positive root $s > 0$ exists. For $s = 0$ (no positive root), $\tilde{K}$ is nondecreasing
  but need not be strictly increasing: at $(\mathbf{a},\mathbf{b}) = (0^\infty, 1^\infty) \in W$,
  $\tilde{K}_{0^\infty, 1^\infty}(t) = 1$ identically for all $t > 0$. We prove both unconditional
  monotonicity `kneadingScaled_mono_of_ge` for all $s \ge 0$ (`0 < t₁`, `s ≤ t₁ ≤ t₂`) and strict
  monotonicity `kneadingScaled_strictMono_of_pos` whenever $0 < s$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Scaled kneading function `kneadingScaled` -/

/-- Scaled kneading function $\tilde{K}_{\mathbf{a},\mathbf{b}}(t) =
(\pi_{q_0^t,q_1^t}(\mathbf{b}) - \pi_{q_0^t,q_1^t}(\mathbf{a}))(q_1^t - 1)$. -/
def kneadingScaled (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) : ℝ :=
  (doubleBaseEval (q₀ ^ t) (q₁ ^ t) b - doubleBaseEval (q₀ ^ t) (q₁ ^ t) a) * (q₁ ^ t - 1)

/-- Definitional expansion of `kneadingScaled`. -/
theorem kneadingScaled_def (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) :
    kneadingScaled q₀ q₁ a b t =
      (doubleBaseEval (q₀ ^ t) (q₁ ^ t) b - doubleBaseEval (q₀ ^ t) (q₁ ^ t) a) *
        (q₁ ^ t - 1) := rfl

/-- For `1 < q₁` and `0 < t`, `kneadingScaled q₀ q₁ a b t = 0` iff
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`. -/
theorem kneadingScaled_eq_zero_iff {q₀ q₁ : ℝ} (hq₁ : 1 < q₁) (a b : ℕ → Fin 2) {t : ℝ}
    (ht : 0 < t) :
    kneadingScaled q₀ q₁ a b t = 0 ↔
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
  have hq₁t : 0 < q₁ ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hq₁ ht)
  rw [kneadingScaled_def, mul_eq_zero, or_iff_left hq₁t.ne', sub_eq_zero, eq_comm]

/-- For `1 < q₁` and `0 < t`, `0 < kneadingScaled q₀ q₁ a b t` iff
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`. -/
theorem kneadingScaled_pos_iff {q₀ q₁ : ℝ} (hq₁ : 1 < q₁) (a b : ℕ → Fin 2) {t : ℝ}
    (ht : 0 < t) :
    0 < kneadingScaled q₀ q₁ a b t ↔
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
  have hq₁t : 0 < q₁ ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hq₁ ht)
  rw [kneadingScaled_def, mul_pos_iff_of_pos_right hq₁t, sub_pos]

/-- Joint continuity of `(a, b, t) ↦ kneadingScaled q₀ q₁ a b t` on `{p | 0 < p.2.2}` for
`1 < q₀` and `1 < q₁`. -/
theorem continuousOn_kneadingScaled {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousOn
      (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) × ℝ ↦ kneadingScaled q₀ q₁ p.1 p.2.1 p.2.2)
      {p | 0 < p.2.2} := by
  have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  have hr₀_1d : Continuous fun t : ℝ ↦ q₀ ^ t :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ .inl hq₀0.ne'
  have hr₁_1d : Continuous fun t : ℝ ↦ q₁ ^ t :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ .inl hq₁0.ne'
  have hr₀ : Continuous fun p : (ℕ → Fin 2) × (ℕ → Fin 2) × ℝ ↦ q₀ ^ p.2.2 :=
    hr₀_1d.comp (continuous_snd.comp continuous_snd)
  have hr₁ : Continuous fun p : (ℕ → Fin 2) × (ℕ → Fin 2) × ℝ ↦ q₁ ^ p.2.2 :=
    hr₁_1d.comp (continuous_snd.comp continuous_snd)
  have hb : ContinuousOn
      (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) × ℝ ↦
        doubleBaseEval (q₀ ^ p.2.2) (q₁ ^ p.2.2) p.2.1) {p | 0 < p.2.2} :=
    continuousOn_doubleBaseEval.comp
      (hr₀.prodMk (hr₁.prodMk (continuous_fst.comp continuous_snd))).continuousOn
      fun p hp ↦ ⟨Real.one_lt_rpow hq₀ hp, Real.one_lt_rpow hq₁ hp⟩
  have ha : ContinuousOn
      (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) × ℝ ↦
        doubleBaseEval (q₀ ^ p.2.2) (q₁ ^ p.2.2) p.1) {p | 0 < p.2.2} :=
    continuousOn_doubleBaseEval.comp
      (hr₀.prodMk (hr₁.prodMk continuous_fst)).continuousOn
      fun p hp ↦ ⟨Real.one_lt_rpow hq₀ hp, Real.one_lt_rpow hq₁ hp⟩
  exact (hb.sub ha).mul (hr₁.sub continuous_const).continuousOn

/-- Continuity of `t ↦ kneadingScaled q₀ q₁ a b t` on `Ioi 0` for `1 < q₀, 1 < q₁`. -/
theorem continuousOn_kneadingScaled_Ioi {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) :
    ContinuousOn (kneadingScaled q₀ q₁ a b) (Ioi 0) := by
  have hr₀ : Continuous fun t : ℝ ↦ q₀ ^ t :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ .inl (zero_lt_one.trans hq₀).ne'
  have hr₁ : Continuous fun t : ℝ ↦ q₁ ^ t :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ .inl (zero_lt_one.trans hq₁).ne'
  have heval : ∀ x : ℕ → Fin 2,
      ContinuousOn (fun t : ℝ ↦ doubleBaseEval (q₀ ^ t) (q₁ ^ t) x) (Ioi 0) := fun x ↦
    continuousOn_doubleBaseEval.comp (hr₀.prodMk (hr₁.prodMk continuous_const)).continuousOn
      fun _ ht ↦ ⟨Real.one_lt_rpow hq₀ ht, Real.one_lt_rpow hq₁ ht⟩
  exact ((heval b).sub (heval a)).mul (hr₁.sub continuous_const).continuousOn

/-! ### 2. Generating series and the maximal-root kneading lemma -/

/-- Weighted decomposition partition sum
$\sum_{w \in Q_{\mathbf{a},\mathbf{b},n}} (q_{w_1} \cdots q_{w_n})^{-t}$ at length `n`. -/
def holeDecompSum (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (· ∈ holeDecompSet a b n),
    wordWeight (baseInv q₀ q₁) (List.ofFn w) ^ t

/-- Definitional expansion of `holeDecompSum`. -/
theorem holeDecompSum_def (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) (n : ℕ) :
    holeDecompSum q₀ q₁ a b t n = by
      classical
      exact ∑ w ∈ Finset.univ.filter (· ∈ holeDecompSet a b n),
        wordWeight (baseInv q₀ q₁) (List.ofFn w) ^ t := rfl

/-- Generating series $Q_{\mathbf{a},\mathbf{b}}(q_0^{-t}, q_1^{-t}) =
\sum_{n=0}^\infty Q_{\mathbf{a},\mathbf{b},n}(q_0^{-t}, q_1^{-t})$. -/
def holeDecompSeries (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) : ℝ :=
  ∑' n : ℕ, holeDecompSum q₀ q₁ a b t n

/-- Definitional expansion of `holeDecompSeries`. -/
theorem holeDecompSeries_def (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) :
    holeDecompSeries q₀ q₁ a b t = ∑' n : ℕ, holeDecompSum q₀ q₁ a b t n := rfl

/-- At `n = 0`, any admissible pair `(a, b) ∈ admissiblePairs` has `holeDecompSum = 1`. -/
@[simp]
theorem holeDecompSum_zero {q₀ q₁ : ℝ} {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (t : ℝ) :
    holeDecompSum q₀ q₁ a b t 0 = 1 := by
  classical
  rcases mem_admissiblePairs_iff.mp hW with ⟨_, _, ha_mem, hb_mem⟩
  have hflt : Finset.univ.filter (· ∈ holeDecompSet a b 0) =
      (Finset.univ : Finset (Fin 0 → Fin 2)) :=
    Finset.filter_true_of_mem fun w _ ↦ mem_holeDecompSet_iff.mpr
      ⟨mem_holeLang_iff.mpr ⟨a, ha_mem, funext fun i ↦ Fin.elim0 i⟩,
        by simpa using ha_mem, by simpa using hb_mem⟩
  rw [holeDecompSum_def, hflt, Finset.univ_unique]
  simp

/-- Nonnegativity of `holeDecompSum` for `1 < q₀` and `1 < q₁`. -/
theorem holeDecompSum_nonneg {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) (t : ℝ) (n : ℕ) :
    0 ≤ holeDecompSum q₀ q₁ a b t n := by
  classical
  rw [holeDecompSum_def]
  exact Finset.sum_nonneg fun w _ ↦
    Real.rpow_nonneg (wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _) t

/-- Domination `holeDecompSum q₀ q₁ a b t n ≤ weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n`
for `1 < q₀` and `1 < q₁`. -/
theorem holeDecompSum_le_weightedPrefixSum {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) (t : ℝ) (n : ℕ) :
    holeDecompSum q₀ q₁ a b t n ≤
      weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n := by
  classical
  rw [holeDecompSum_def, weightedPrefixSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun w _ _ ↦
    Real.rpow_nonneg (wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _) t
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨Finset.mem_univ w, holeLang_def a b n ▸ (mem_holeDecompSet_iff.mp hw.2).1⟩

/-- Antitonicity of `holeDecompSum` in the exponent `t` for `1 < q₀, 1 < q₁`. -/
theorem holeDecompSum_anti_exp {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (n : ℕ) :
    holeDecompSum q₀ q₁ a b t₂ n ≤ holeDecompSum q₀ q₁ a b t₁ n := by
  classical
  rw [holeDecompSum_def, holeDecompSum_def]
  exact Finset.sum_le_sum fun w _ ↦
    Real.rpow_le_rpow_of_exponent_ge (wordWeight_pos (baseInv_pos hq₀ hq₁) _)
      (wordWeight_le_one (fun i ↦ (baseInv_pos hq₀ hq₁ i).le)
        (fun i ↦ (baseInv_lt_one hq₀ hq₁ i).le) _) ht

private def sumHoleLang (a b : ℕ → Fin 2) (n : ℕ) (F : (Fin n → Fin 2) → ℝ) : ℝ := by
  classical exact ∑ w ∈ Finset.univ.filter (· ∈ holeLang a b n), F w

private def sumHoleDecomp (a b : ℕ → Fin 2) (n : ℕ) (F : (Fin n → Fin 2) → ℝ) : ℝ := by
  classical exact ∑ w ∈ Finset.univ.filter (· ∈ holeDecompSet a b n), F w

private theorem weightedPrefixSum_eq_sumHoleLang (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) (t : ℝ) (n : ℕ) :
    weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n =
      sumHoleLang a b n (fun w ↦ wordWeight (baseInv q₀ q₁) (List.ofFn w) ^ t) := by
  classical
  rw [weightedPrefixSum_def, sumHoleLang]
  refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ ?_) fun _ _ ↦ rfl
  rw [holeLang_def]

private theorem sum_holeLang_succ_left {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (m : ℕ) (F : (Fin (m + 1) → Fin 2) → ℝ) :
    sumHoleLang a b (m + 1) F =
      F (fun _ ↦ 1) +
        ∑ k ∈ Finset.range (m + 1),
          sumHoleDecomp a b k (fun u ↦ F (fun i ↦ prependWord (List.ofFn u) a i.1)) := by
  classical
  rcases mem_admissiblePairs_iff.mp hW with ⟨ha0, _, _, _⟩
  dsimp only [sumHoleLang, sumHoleDecomp]
  let S := Finset.univ.filter (· ∈ holeLang a b (m + 1))
  have h1_mem : (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_holeLang_iff.mpr ⟨oneSeq, oneSeq_mem_holeShift a b, rfl⟩⟩
  rw [← Finset.add_sum_erase S F h1_mem]
  congr 1
  let glue : (Σ k : ℕ, Fin k → Fin 2) → (Fin (m + 1) → Fin 2) :=
    fun p i ↦ prependWord (List.ofFn p.2) a i.1
  rw [← Finset.sum_sigma (Finset.range (m + 1))
    (fun k ↦ Finset.univ.filter (· ∈ holeDecompSet a b k)) (fun p ↦ F (glue p))]
  symm
  refine Finset.sum_bij (fun p _ ↦ glue p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_sigma.mp hp with ⟨hk_range, hu_flt⟩
    have hk_lt : p.1 < m + 1 := Finset.mem_range.mp hk_range
    have hu_Q : p.2 ∈ holeDecompSet a b p.1 := (Finset.mem_filter.mp hu_flt).2
    have hx_mem : prependWord (List.ofFn p.2) a ∈ holeShift a b :=
      (mem_holeDecompSet_iff.mp hu_Q).2.1
    have hw_lang : glue p ∈ holeLang a b (m + 1) :=
      mem_holeLang_iff.mpr ⟨prependWord (List.ofFn p.2) a, hx_mem, rfl⟩
    have hw_ne1 : glue p ≠ fun _ ↦ 1 := fun h1 ↦ by
      have hk_val := congrFun h1 ⟨p.1, hk_lt⟩
      have hglue_k : glue p ⟨p.1, hk_lt⟩ = 0 := by
        dsimp [glue]
        rw [prependWord_apply_of_le (by simp), List.length_ofFn, Nat.sub_self, ha0]
      rw [hglue_k] at hk_val
      exact absurd hk_val (by decide)
    exact Finset.mem_erase.mpr ⟨hw_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lang⟩⟩
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hk₁, hu₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hk₂, hu₂⟩
    have hk₁_lt : p₁.1 < m + 1 := Finset.mem_range.mp hk₁
    have hk₂_lt : p₂.1 < m + 1 := Finset.mem_range.mp hk₂
    have hu₁_Q : p₁.2 ∈ holeDecompSet a b p₁.1 := (Finset.mem_filter.mp hu₁).2
    have hu₂_Q : p₂.2 ∈ holeDecompSet a b p₂.1 := (Finset.mem_filter.mp hu₂).2
    let w := glue p₁
    have hw_lang : w ∈ holeLang a b (m + 1) :=
      mem_holeLang_iff.mpr ⟨_, (mem_holeDecompSet_iff.mp hu₁_Q).2.1, rfl⟩
    have hw_ne1 : w ≠ fun _ ↦ 1 := fun h1 ↦ by
      have hk_val := congrFun h1 ⟨p₁.1, hk₁_lt⟩
      have hglue_k : w ⟨p₁.1, hk₁_lt⟩ = 0 := by
        dsimp [w, glue]
        rw [prependWord_apply_of_le (by simp), List.length_ofFn, Nat.sub_self, ha0]
      rw [hglue_k] at hk_val
      exact absurd hk_val (by decide)
    obtain ⟨_, _, huniq⟩ := holeLang_decomp_left hW hw_lang hw_ne1
    have hsat₁ : (fun i : Fin p₁.1 ↦ w ⟨i.1, i.2.trans hk₁_lt⟩) ∈ holeDecompSet a b p₁.1 ∧
        ∀ j : Fin (m + 1 - p₁.1), w ⟨p₁.1 + j.1, by omega⟩ = a j.1 := by
      refine ⟨?_, fun j ↦ ?_⟩
      · convert hu₁_Q with i
        dsimp [w, glue]
        rw [prependWord_apply_of_lt (by simp), List.getElem_ofFn]
      · dsimp [w, glue]
        have hlen : (List.ofFn p₁.2).length = p₁.1 := List.length_ofFn
        simpa [hlen] using prependWord_apply_length_add (List.ofFn p₁.2) a j.1
    have hsat₂ : (fun i : Fin p₂.1 ↦ w ⟨i.1, i.2.trans hk₂_lt⟩) ∈ holeDecompSet a b p₂.1 ∧
        ∀ j : Fin (m + 1 - p₂.1), w ⟨p₂.1 + j.1, by omega⟩ = a j.1 := by
      have hw₂ : w = glue p₂ := heq
      rw [hw₂]
      refine ⟨?_, fun j ↦ ?_⟩
      · convert hu₂_Q with i
        dsimp [glue]
        rw [prependWord_apply_of_lt (by simp), List.getElem_ofFn]
      · dsimp [glue]
        have hlen : (List.ofFn p₂.2).length = p₂.1 := List.length_ofFn
        simpa [hlen] using prependWord_apply_length_add (List.ofFn p₂.2) a j.1
    have hk_eq : p₁.1 = p₂.1 :=
      congrArg Subtype.val ((huniq ⟨p₁.1, hk₁_lt⟩ hsat₁).trans (huniq ⟨p₂.1, hk₂_lt⟩ hsat₂).symm)
    rcases p₁ with ⟨k₁, u₁⟩
    rcases p₂ with ⟨k₂, u₂⟩
    dsimp only at hk_eq
    subst hk_eq
    congr 1
    funext i
    have hi := congrFun heq ⟨i.1, i.2.trans hk₁_lt⟩
    dsimp [glue] at hi
    rwa [prependWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp),
      List.getElem_ofFn, List.getElem_ofFn] at hi
  · rcases Finset.mem_erase.mp hw with ⟨hw_ne1, hw_flt⟩
    have hw_lang : w ∈ holeLang a b (m + 1) := (Finset.mem_filter.mp hw_flt).2
    obtain ⟨⟨k, hk_lt⟩, ⟨hk_Q, hk_suf⟩, _⟩ := holeLang_decomp_left hW hw_lang hw_ne1
    let u : Fin k → Fin 2 := fun i ↦ w ⟨i.1, i.2.trans hk_lt⟩
    refine ⟨⟨k, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_Q⟩⟩, funext fun ⟨i, hi⟩ ↦ ?_⟩
    dsimp [glue]
    rcases lt_or_ge i k with hik | hik
    · rw [prependWord_apply_of_lt (by simp [hik]), List.getElem_ofFn]
    · rw [prependWord_apply_of_le (by simp [hik]), List.length_ofFn]
      dsimp only at hk_suf
      have hs := hk_suf ⟨i - k, by omega⟩
      have hidx : (⟨k + (i - k), by omega⟩ : Fin (m + 1)) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hs
      exact hs.symm

private theorem sum_holeLang_succ_right {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (m : ℕ) (F : (Fin (m + 1) → Fin 2) → ℝ) :
    sumHoleLang a b (m + 1) F =
      F (fun _ ↦ 0) +
        ∑ k ∈ Finset.range (m + 1),
          sumHoleDecomp a b k (fun u ↦ F (fun i ↦ prependWord (List.ofFn u) b i.1)) := by
  classical
  have hW' : (flipSeq b, flipSeq a) ∈ admissiblePairs := flipSeq_mem_admissiblePairs_iff.mpr hW
  let G : (Fin (m + 1) → Fin 2) → ℝ := fun w ↦ F (flipBit ∘ w)
  have hL := sum_holeLang_succ_left hW' m G
  have hLHS : sumHoleLang (flipSeq b) (flipSeq a) (m + 1) G = sumHoleLang a b (m + 1) F := by
    dsimp only [sumHoleLang]
    refine Finset.sum_bij (fun w _ ↦ flipBit ∘ w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
      (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · have hw' : w ∈ holeLang (flipSeq b) (flipSeq a) (m + 1) := (Finset.mem_filter.mp hw).2
      rw [← mem_holeLang_flipSeq_iff, flipSeq_flipSeq, flipSeq_flipSeq] at hw'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
    · funext i
      simpa [comp_apply] using congrArg flipBit (congrFun h i)
    · refine ⟨flipBit ∘ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_holeLang_flipSeq_iff.mpr (Finset.mem_filter.mp hw).2⟩, funext fun i ↦ ?_⟩
      simp [comp_apply]
  have h0 : G (fun _ ↦ 1) = F (fun _ ↦ 0) := rfl
  rw [hLHS, h0] at hL
  rw [hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [sumHoleDecomp]
  refine Finset.sum_bij (fun u _ ↦ flipBit ∘ u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun u hu ↦ ?_) (fun u _ ↦ ?_)
  · have hu' : u ∈ holeDecompSet (flipSeq b) (flipSeq a) k := (Finset.mem_filter.mp hu).2
    rw [← mem_holeDecompSet_flipSeq_iff, flipSeq_flipSeq, flipSeq_flipSeq] at hu'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩
  · funext i
    simpa [comp_apply] using congrArg flipBit (congrFun h i)
  · refine ⟨flipBit ∘ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_holeDecompSet_flipSeq_iff.mpr (Finset.mem_filter.mp hu).2⟩, funext fun i ↦ ?_⟩
    simp [comp_apply]
  · dsimp only [G]
    congr 1
    funext i
    dsimp only [comp_apply]
    have h1 := congrFun (flipSeq_prependWord (List.ofFn u) (flipSeq b)) i.1
    rw [flipSeq_apply, flipSeq_flipSeq, List.map_ofFn] at h1
    exact h1

private theorem ofFn_prependWord_eq_append (y : ℕ → Fin 2) {m k : ℕ} (hkm : k ≤ m)
    (u : Fin k → Fin 2) :
    (List.ofFn fun i : Fin (m + 1) ↦ prependWord (List.ofFn u) y i.1) =
      List.ofFn u ++ prefixList y (m - k + 1) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
  rw [List.getElem_ofFn]
  dsimp only
  rcases lt_or_ge i k with hik | hik
  · rw [prependWord_apply_of_lt (by simp [hik]), List.getElem_append_left (by simp [hik])]
  · rw [prependWord_apply_of_le (by simp [hik]), List.getElem_append_right (by simp [hik])]
    simp only [List.length_ofFn, getElem_prefixList]

private theorem wordWeight_ofFn_const_one (q₀ q₁ : ℝ) (n : ℕ) :
    wordWeight (baseInv q₀ q₁) (List.ofFn fun _ : Fin n ↦ (1 : Fin 2)) = q₁⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, wordWeight_cons, ih, pow_succ', baseInv_one]

/-- Finite-length decomposition identity for `weightedPrefixSum` on `W`: for `(a, b) ∈ W` and
`1 < q₀, 1 < q₁`, the length-`(m + 1)` weighted partition sum splits into `(q₁⁻¹ ^ t) ^ (m + 1)`
plus the discrete convolution of `holeDecompSum` with prefix weights of `a`. -/
theorem weightedPrefixSum_succ_eq_decomp {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (t : ℝ) (m : ℕ) :
    weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t (m + 1) =
      (q₁⁻¹ ^ t) ^ (m + 1) +
        ∑ k ∈ Finset.range (m + 1),
          holeDecompSum q₀ q₁ a b t k *
            wordWeight (baseInv q₀ q₁) (prefixList a (m - k + 1)) ^ t := by
  classical
  have hr0 : ∀ i, 0 ≤ baseInv q₀ q₁ i := fun i ↦ (baseInv_pos hq₀ hq₁ i).le
  have h1 : wordWeight (baseInv q₀ q₁) (List.ofFn fun _ : Fin (m + 1) ↦ (1 : Fin 2)) ^ t =
      (q₁⁻¹ ^ t) ^ (m + 1) := by
    rw [wordWeight_ofFn_const_one, ← Real.rpow_natCast (q₁⁻¹) (m + 1),
      ← Real.rpow_mul (inv_nonneg.mpr (zero_lt_one.trans hq₁).le), mul_comm,
      Real.rpow_mul (inv_nonneg.mpr (zero_lt_one.trans hq₁).le), Real.rpow_natCast]
  rw [weightedPrefixSum_eq_sumHoleLang, sum_holeLang_succ_left hW m, h1]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [holeDecompSum_def, sumHoleDecomp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ofFn_prependWord_eq_append a hkm u, wordWeight_append,
    Real.mul_rpow (wordWeight_nonneg hr0 _) (wordWeight_nonneg hr0 _)]

/-- Finite-length discrete convolution identity equating `(q₁⁻¹ ^ t) ^ (m + 1)` to the convolution
of `holeDecompSum` with the kneading differences of `b` and `a`. -/
theorem holeDecompSum_kneading_conv_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (t : ℝ) (m : ℕ) :
    (q₁⁻¹ ^ t) ^ (m + 1) =
      ∑ k ∈ Finset.range (m + 1),
        holeDecompSum q₀ q₁ a b t k *
          (((b (m - k)).val : ℝ) *
              wordWeight (baseInv q₀ q₁) (prefixList b (m - k + 1)) ^ t -
            ((a (m - k)).val : ℝ) *
              wordWeight (baseInv q₀ q₁) (prefixList a (m - k + 1)) ^ t) := by
  classical
  have hr0 : ∀ i, 0 ≤ baseInv q₀ q₁ i := fun i ↦ (baseInv_pos hq₀ hq₁ i).le
  let F : (Fin (m + 1) → Fin 2) → ℝ :=
    fun w ↦ ((w (Fin.last m)).val : ℝ) * wordWeight (baseInv q₀ q₁) (List.ofFn w) ^ t
  have hL := sum_holeLang_succ_left hW m F
  have hR := sum_holeLang_succ_right hW m F
  have hF0 : F (fun _ ↦ 0) = 0 := by simp [F]
  have hF1 : F (fun _ ↦ 1) = (q₁⁻¹ ^ t) ^ (m + 1) := by
    dsimp [F]
    rw [Nat.cast_one, one_mul, wordWeight_ofFn_const_one, ← Real.rpow_natCast (q₁⁻¹) (m + 1),
      ← Real.rpow_mul (inv_nonneg.mpr (zero_lt_one.trans hq₁).le), mul_comm,
      Real.rpow_mul (inv_nonneg.mpr (zero_lt_one.trans hq₁).le), Real.rpow_natCast]
  have hglue : ∀ (y : ℕ → Fin 2) (k : ℕ), k ∈ Finset.range (m + 1) →
      sumHoleDecomp a b k (fun u ↦ F (fun i ↦ prependWord (List.ofFn u) y i.1)) =
        holeDecompSum q₀ q₁ a b t k *
          (((y (m - k)).val : ℝ) * wordWeight (baseInv q₀ q₁) (prefixList y (m - k + 1)) ^ t) := by
    intro y k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [holeDecompSum_def, sumHoleDecomp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [F]
    rw [ofFn_prependWord_eq_append y hkm u, wordWeight_append,
      Real.mul_rpow (wordWeight_nonneg hr0 _) (wordWeight_nonneg hr0 _),
      prependWord_apply_of_le (by simp [hkm]), List.length_ofFn]
    ring
  rw [hF1] at hL
  rw [hF0, zero_add] at hR
  have heq := hL.symm.trans hR
  have hsumL : (∑ k ∈ Finset.range (m + 1),
      sumHoleDecomp a b k (fun u ↦ F (fun i ↦ prependWord (List.ofFn u) a i.1))) =
      ∑ k ∈ Finset.range (m + 1), holeDecompSum q₀ q₁ a b t k *
        (((a (m - k)).val : ℝ) * wordWeight (baseInv q₀ q₁) (prefixList a (m - k + 1)) ^ t) :=
    Finset.sum_congr rfl (hglue a)
  have hsumR : (∑ k ∈ Finset.range (m + 1),
      sumHoleDecomp a b k (fun u ↦ F (fun i ↦ prependWord (List.ofFn u) b i.1))) =
      ∑ k ∈ Finset.range (m + 1), holeDecompSum q₀ q₁ a b t k *
        (((b (m - k)).val : ℝ) * wordWeight (baseInv q₀ q₁) (prefixList b (m - k + 1)) ^ t) :=
    Finset.sum_congr rfl (hglue b)
  rw [hsumL, hsumR] at heq
  have hsub : (q₁⁻¹ ^ t) ^ (m + 1) =
      (∑ k ∈ Finset.range (m + 1), holeDecompSum q₀ q₁ a b t k *
          (((b (m - k)).val : ℝ) * wordWeight (baseInv q₀ q₁) (prefixList b (m - k + 1)) ^ t)) -
        ∑ k ∈ Finset.range (m + 1), holeDecompSum q₀ q₁ a b t k *
          (((a (m - k)).val : ℝ) * wordWeight (baseInv q₀ q₁) (prefixList a (m - k + 1)) ^ t) := by
    linarith
  rw [hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Summability of `n ↦ weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n` above the critical
exponent `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`. -/
theorem summable_weightedPrefixSum_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) {t : ℝ}
    (ht : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t) :
    Summable (fun n : ℕ ↦ weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n) := by
  let P := weightedSubshiftPressure (baseInv q₀ q₁) (holeShift a b) t
  have hP_neg : P < 0 := by
    have h := strictAnti_weightedSubshiftPressure (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
      (holeShift_nonempty a b) ht
    rwa [weightedSubshiftPressure_weightedSubshiftDim (baseInv_pos hq₀ hq₁)
      (baseInv_lt_one hq₀ hq₁) (holeShift_nonempty a b)] at h
  have hP2_neg : P / 2 < 0 := by linarith
  have hP_lt : P < P / 2 := by linarith
  have hev := (tendsto_log_weightedPrefixSum_div (baseInv_pos hq₀ hq₁) (holeShift_nonempty a b)
    (mapsTo_shift_holeShift a b 1) t).eventually (gt_mem_nhds hP_lt)
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (P / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hP2_neg)
  refine Summable.of_norm_bounded_eventually hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  refine (hev.and (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hZ_pos := weightedPrefixSum_pos (baseInv_pos hq₀ hq₁) (holeShift_nonempty a b) t n
  rw [Real.norm_of_nonneg hZ_pos.le]
  have hlog : Real.log (weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n) <
      (P / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hn_lt
  calc weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n
      = Real.exp (Real.log (weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t n)) :=
        (Real.exp_log hZ_pos).symm
    _ ≤ Real.exp ((P / 2) * (n : ℝ)) := (Real.exp_lt_exp.mpr hlog).le
    _ = (Real.exp (P / 2)) ^ n := by rw [mul_comm, Real.exp_nat_mul]

/-- Summability of `holeDecompSum q₀ q₁ a b t` above
`weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`. -/
theorem summable_holeDecompSum_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) {t : ℝ}
    (ht : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t) :
    Summable (holeDecompSum q₀ q₁ a b t) :=
  Summable.of_nonneg_of_le (holeDecompSum_nonneg hq₀ hq₁ a b t)
    (holeDecompSum_le_weightedPrefixSum hq₀ hq₁ a b t)
    (summable_weightedPrefixSum_of_gt hq₀ hq₁ a b ht)

/-- For `(a, b) ∈ admissiblePairs` and `t > s`, `1 ≤ holeDecompSeries q₀ q₁ a b t`. -/
theorem one_le_holeDecompSeries_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {t : ℝ}
    (ht : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t) :
    1 ≤ holeDecompSeries q₀ q₁ a b t := by
  rw [holeDecompSeries_def, ← holeDecompSum_zero (q₀ := q₀) (q₁ := q₁) hW t]
  exact (summable_holeDecompSum_of_gt hq₀ hq₁ a b ht).le_tsum 0 fun k _ ↦
    holeDecompSum_nonneg hq₀ hq₁ a b t k

private theorem wordWeight_prefixList_le_pow {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    wordWeight (baseInv q₀ q₁) (prefixList x n) ^ t ≤ ((max q₀⁻¹ q₁⁻¹) ^ t) ^ n := by
  let rmax := max q₀⁻¹ q₁⁻¹
  have hrmax0 : 0 ≤ rmax := le_trans (inv_nonneg.mpr (zero_lt_one.trans hq₀).le) (le_max_left _ _)
  have hw_le : wordWeight (baseInv q₀ q₁) (prefixList x n) ≤ rmax ^ n := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (baseInv q₀ q₁) ≤ rmax :=
      (Finset.sup'_le_iff _ _).mpr fun i _ ↦ baseInv_le_max q₀ q₁ i
    have h1 := wordWeight_le_pow_sup (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) (prefixList x n)
    rw [length_prefixList] at h1
    exact h1.trans (pow_le_pow_left₀
      ((baseInv_pos hq₀ hq₁ 0).le.trans (Finset.le_sup' _ (Finset.mem_univ 0))) hsup n)
  calc wordWeight (baseInv q₀ q₁) (prefixList x n) ^ t
      ≤ (rmax ^ n) ^ t :=
        Real.rpow_le_rpow (wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _) hw_le ht.le
    _ = (rmax ^ t) ^ n := by
        rw [← Real.rpow_natCast rmax n, ← Real.rpow_mul hrmax0, mul_comm,
          Real.rpow_mul hrmax0, Real.rpow_natCast]

private theorem summable_wordWeight_prefixList_succ {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ ↦ wordWeight (baseInv q₀ q₁) (prefixList x (j + 1)) ^ t) := by
  let rmax := max q₀⁻¹ q₁⁻¹
  have hrmax0 : 0 < rmax := lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans hq₀)) (le_max_left _ _)
  have hrmax1 : rmax < 1 := max_lt (inv_lt_one_of_one_lt₀ hq₀) (inv_lt_one_of_one_lt₀ hq₁)
  have hrt0 : 0 ≤ rmax ^ t := Real.rpow_nonneg hrmax0.le t
  have hrt1 : rmax ^ t < 1 := Real.rpow_lt_one hrmax0.le hrmax1 ht
  have hgeom : Summable (fun j : ℕ ↦ (rmax ^ t) ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hrt0 hrt1)
  exact Summable.of_nonneg_of_le
    (fun j ↦ Real.rpow_nonneg (wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _) t)
    (fun j ↦ wordWeight_prefixList_le_pow hq₀ hq₁ x ht (j + 1)) hgeom

private theorem tsum_q1_inv_rpow_succ {q₁ t : ℝ} (hq₁ : 1 < q₁) (ht : 0 < t) :
    (∑' m : ℕ, (q₁⁻¹ ^ t) ^ (m + 1)) = 1 / (q₁ ^ t - 1) := by
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₁t : 1 < q₁ ^ t := Real.one_lt_rpow hq₁ ht
  have hinv_eq : q₁⁻¹ ^ t = (q₁ ^ t)⁻¹ := Real.inv_rpow hq₁0.le t
  have hnn : 0 ≤ (q₁ ^ t)⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hq₁t).le
  have hlt : (q₁ ^ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq₁t
  simp_rw [hinv_eq, pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hnn hlt]
  have hsub : q₁ ^ t - 1 ≠ 0 := (sub_pos.mpr hq₁t).ne'
  have hpos : q₁ ^ t ≠ 0 := (zero_lt_one.trans hq₁t).ne'
  field_simp

private theorem wordWeight_prefixList_rpow_eq_inv_prod {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) (t : ℝ) (n : ℕ) :
    wordWeight (baseInv q₀ q₁) (prefixList x n) ^ t =
      (∏ j ∈ Finset.range n, baseVal (q₀ ^ t) (q₁ ^ t) (x j))⁻¹ := by
  have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  rw [prefixList_def, wordWeight_prefix_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, baseInv q₀ q₁ (x j) :=
      Finset.prod_nonneg fun j _ ↦ (baseInv_pos hq₀ hq₁ (x j)).le
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      Real.mul_rpow hprod_nn (baseInv_pos hq₀ hq₁ (x n)).le, ih, mul_inv]
    congr 1
    have hxn : x n = 0 ∨ x n = 1 := by omega
    rcases hxn with h0 | h1
    · simp [h0, Real.inv_rpow hq₀0.le]
    · simp [h1, Real.inv_rpow hq₁0.le]

/-- **Generating-series identity $L = \frac{1}{q_1^t - 1} + Q A$**: for `(a, b) ∈ W`,
`1 < q₀, 1 < q₁`, `0 < t`, and `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t`, the
series of positive-length partition sums satisfies the exact decomposition equation. -/
theorem tsum_weightedPrefixSum_succ_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {t : ℝ} (ht0 : 0 < t)
    (ht : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t) :
    (∑' m : ℕ, weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t (m + 1)) =
      1 / (q₁ ^ t - 1) +
        holeDecompSeries q₀ q₁ a b t *
          ∑' j : ℕ, wordWeight (baseInv q₀ q₁) (prefixList a (j + 1)) ^ t := by
  have hQ_sum : Summable fun k : ℕ ↦ ‖holeDecompSum q₀ q₁ a b t k‖ :=
    (summable_holeDecompSum_of_gt hq₀ hq₁ a b ht).congr fun k ↦
      (Real.norm_of_nonneg (holeDecompSum_nonneg hq₀ hq₁ a b t k)).symm
  have hA_sum : Summable fun j : ℕ ↦
      ‖wordWeight (baseInv q₀ q₁) (prefixList a (j + 1)) ^ t‖ :=
    (summable_wordWeight_prefixList_succ hq₀ hq₁ a ht0).congr fun j ↦
      (Real.norm_of_nonneg
        (Real.rpow_nonneg (wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _) t)).symm
  have hgeom_sum : Summable fun m : ℕ ↦ (q₁⁻¹ ^ t) ^ (m + 1) := by
    have hq₁t : 1 < q₁ ^ t := Real.one_lt_rpow hq₁ ht0
    rw [show (fun m : ℕ ↦ (q₁⁻¹ ^ t) ^ (m + 1)) = fun m : ℕ ↦ ((q₁ ^ t)⁻¹) ^ (m + 1) by
      ext m; rw [Real.inv_rpow (zero_lt_one.trans hq₁).le]]
    exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hq₁t).le)
        (inv_lt_one_of_one_lt₀ hq₁t))
  have hconv_sum : Summable fun m : ℕ ↦
      ∑ k ∈ Finset.range (m + 1),
        holeDecompSum q₀ q₁ a b t k *
          wordWeight (baseInv q₀ q₁) (prefixList a (m - k + 1)) ^ t :=
    (summable_norm_sum_mul_range_of_summable_norm hQ_sum hA_sum).of_norm
  simp_rw [weightedPrefixSum_succ_eq_decomp hq₀ hq₁ hW t]
  rw [hgeom_sum.tsum_add hconv_sum, tsum_q1_inv_rpow_succ hq₁ ht0, holeDecompSeries_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hQ_sum hA_sum]

/-- **Kneading generating-series identity $Q(t) \tilde{K}(t) = 1$**: for `(a, b) ∈ W`,
`1 < q₀, 1 < q₁`, `0 < t`, and `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t`,
`holeDecompSeries q₀ q₁ a b t * kneadingScaled q₀ q₁ a b t = 1`. -/
theorem holeDecompSeries_mul_kneadingScaled {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {t : ℝ} (ht0 : 0 < t)
    (ht : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t) :
    holeDecompSeries q₀ q₁ a b t * kneadingScaled q₀ q₁ a b t = 1 := by
  have hq₀t : 1 < q₀ ^ t := Real.one_lt_rpow hq₀ ht0
  have hq₁t : 1 < q₁ ^ t := Real.one_lt_rpow hq₁ ht0
  let term : (ℕ → Fin 2) → ℕ → ℝ := fun x j ↦
    ((x j).val : ℝ) * wordWeight (baseInv q₀ q₁) (prefixList x (j + 1)) ^ t
  have hterm_eq : ∀ x j, term x j =
      ((x j).val : ℝ) / ∏ i ∈ Finset.range (j + 1), baseVal (q₀ ^ t) (q₁ ^ t) (x i) :=
    fun x j ↦ by rw [div_eq_mul_inv, ← wordWeight_prefixList_rpow_eq_inv_prod hq₀ hq₁ x t (j + 1)]
  have hterm_sum : ∀ x, Summable (term x) := fun x ↦
    (summable_doubleBaseEval_term hq₀t hq₁t x).congr fun j ↦ (hterm_eq x j).symm
  have hterm_nn : ∀ x j, 0 ≤ term x j := fun x j ↦
    mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _) t)
  let δ : ℕ → ℝ := fun j ↦ term b j - term a j
  have hδ_norm : Summable fun j : ℕ ↦ ‖δ j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (norm_sub_le (term b j) (term a j)).trans_eq
        (by rw [Real.norm_of_nonneg (hterm_nn b j), Real.norm_of_nonneg (hterm_nn a j)]))
      ((hterm_sum b).add (hterm_sum a))
  have hδ_tsum : (∑' j : ℕ, δ j) =
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) b - doubleBaseEval (q₀ ^ t) (q₁ ^ t) a := by
    rw [(hterm_sum b).tsum_sub (hterm_sum a), doubleBaseEval_def, doubleBaseEval_def]
    simp_rw [← hterm_eq b, ← hterm_eq a]
  have hQ_norm : Summable fun k : ℕ ↦ ‖holeDecompSum q₀ q₁ a b t k‖ :=
    (summable_holeDecompSum_of_gt hq₀ hq₁ a b ht).congr fun k ↦
      (Real.norm_of_nonneg (holeDecompSum_nonneg hq₀ hq₁ a b t k)).symm
  have hprod : holeDecompSeries q₀ q₁ a b t *
      (doubleBaseEval (q₀ ^ t) (q₁ ^ t) b - doubleBaseEval (q₀ ^ t) (q₁ ^ t) a) =
      1 / (q₁ ^ t - 1) := by
    rw [holeDecompSeries_def, ← hδ_tsum,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hQ_norm hδ_norm]
    dsimp only [δ, term]
    simp_rw [← holeDecompSum_kneading_conv_eq hq₀ hq₁ hW t]
    exact tsum_q1_inv_rpow_succ hq₁ ht0
  have hsub_ne : q₁ ^ t - 1 ≠ 0 := (sub_pos.mpr hq₁t).ne'
  rw [kneadingScaled_def, ← mul_assoc, hprod, one_div_mul_cancel hsub_ne]

/-- Above `max 0 (weightedSubshiftDim ...)`, `kneadingScaled q₀ q₁ a b t` is strictly positive for
`(a, b) ∈ W` and `1 < q₀, 1 < q₁`. -/
theorem kneadingScaled_pos_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {t : ℝ}
    (ht : max 0 (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) < t) :
    0 < kneadingScaled q₀ q₁ a b t := by
  rcases max_lt_iff.mp ht with ⟨ht0, hst⟩
  have hQ : 0 < holeDecompSeries q₀ q₁ a b t :=
    zero_lt_one.trans_le (one_le_holeDecompSeries_of_gt hq₀ hq₁ hW hst)
  have hmul := holeDecompSeries_mul_kneadingScaled hq₀ hq₁ hW ht0 hst
  by_contra! hle
  linarith [mul_nonpos_of_nonneg_of_nonpos hQ.le hle]

/-- Above `max 0 (weightedSubshiftDim ...)`,
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b` for `(a, b) ∈ W`. -/
theorem doubleBaseEval_rpow_lt_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {t : ℝ}
    (ht : max 0 (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) < t) :
    doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b :=
  (kneadingScaled_pos_iff hq₁ a b (max_lt_iff.mp ht).1).mp
    (kneadingScaled_pos_of_gt hq₀ hq₁ hW ht)

/-- Antitonicity of `holeDecompSeries q₀ q₁ a b` on `(weightedSubshiftDim ..., ∞)`. -/
theorem holeDecompSeries_anti_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) {t₁ t₂ : ℝ}
    (ht₁ : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t₁) (hle : t₁ ≤ t₂) :
    holeDecompSeries q₀ q₁ a b t₂ ≤ holeDecompSeries q₀ q₁ a b t₁ :=
  (summable_holeDecompSum_of_gt hq₀ hq₁ a b (ht₁.trans_le hle)).tsum_le_tsum
    (holeDecompSum_anti_exp hq₀ hq₁ a b hle) (summable_holeDecompSum_of_gt hq₀ hq₁ a b ht₁)

private theorem continuous_finset_sum_real {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_tsum_weightedPrefixSum_atTop {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) :
    Tendsto
      (fun t : ℝ ↦ ∑' m : ℕ, weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t (m + 1))
      (𝓝[>] (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b))) atTop := by
  classical
  let s := weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (B + 1))
  have hBN : B + 1 < (N : ℝ) := (le_max_right 0 (B + 1)).trans_lt hN
  let finSum : ℝ → ℝ := fun t ↦
    ∑ m ∈ Finset.range N, weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t (m + 1)
  have hcont : Continuous finSum := by
    refine continuous_finset_sum_real _ _ fun m _ ↦ ?_
    have heq : (fun t : ℝ ↦ weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t (m + 1)) =
        fun t ↦ ∑ w ∈ Finset.univ.filter (· ∈ prefixBlocks (holeShift a b) (m + 1)),
          wordWeight (baseInv q₀ q₁) (List.ofFn w) ^ t :=
      funext fun t ↦ weightedPrefixSum_def _ _ t (m + 1)
    rw [heq]
    exact continuous_finset_sum_real _ _ fun w _ ↦ Continuous.rpow continuous_const continuous_id
      fun _ ↦ .inl (wordWeight_pos (baseInv_pos hq₀ hq₁) _).ne'
  have hge_s : (N : ℝ) ≤ finSum s := by
    calc (N : ℝ)
        = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.range N, weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) s (m + 1) :=
          Finset.sum_le_sum fun m _ ↦ one_le_weightedPrefixSum_weightedSubshiftDim
            (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) (holeShift_nonempty a b) (m + 1)
  have hgt_B : B < finSum s := by linarith
  have hev_gt : ∀ᶠ t in 𝓝[>] s, B < finSum t :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hgt_B)
  refine (hev_gt.and self_mem_nhdsWithin).mono fun t ⟨htB, hst⟩ ↦ htB.le.trans ?_
  have hsum_succ : Summable fun m : ℕ ↦
      weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) t (m + 1) :=
    (summable_nat_add_iff 1).mpr (summable_weightedPrefixSum_of_gt hq₀ hq₁ a b hst)
  exact hsum_succ.sum_le_tsum (Finset.range N) fun m _ ↦
    weightedPrefixSum_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) _ t (m + 1)

private theorem tendsto_holeDecompSeries_atTop_of_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hs : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) :
    Tendsto (holeDecompSeries q₀ q₁ a b)
      (𝓝[>] (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b))) atTop := by
  let s := weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)
  let rmax := max q₀⁻¹ q₁⁻¹
  have hrmax0 : 0 < rmax := lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans hq₀)) (le_max_left _ _)
  have hrmax1 : rmax < 1 := max_lt (inv_lt_one_of_one_lt₀ hq₀) (inv_lt_one_of_one_lt₀ hq₁)
  have hrs1 : rmax ^ s < 1 := Real.rpow_lt_one hrmax0.le hrmax1 hs
  have hrs0 : 0 ≤ rmax ^ s := Real.rpow_nonneg hrmax0.le s
  let C₁ : ℝ := 1 / (q₁ ^ s - 1)
  let C₂ : ℝ := (1 - rmax ^ s)⁻¹
  have hC₂_pos : 0 < C₂ := inv_pos.mpr (sub_pos.mpr hrs1)
  have hL := tendsto_tsum_weightedPrefixSum_atTop hq₀ hq₁ a b
  refine tendsto_atTop.mpr fun B ↦ ?_
  have hevL := (tendsto_atTop.mp hL (C₁ + C₂ * max 0 B)).and self_mem_nhdsWithin
  refine hevL.mono fun t ⟨htL, hst⟩ ↦ ?_
  have ht0 : 0 < t := hs.trans hst
  have heq := tsum_weightedPrefixSum_succ_eq hq₀ hq₁ hW ht0 hst
  have h1_le : 1 / (q₁ ^ t - 1) ≤ C₁ :=
    one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_rpow hq₁ hs))
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hq₁.le hst.le) 1)
  have hA_le : (∑' j : ℕ, wordWeight (baseInv q₀ q₁) (prefixList a (j + 1)) ^ t) ≤ C₂ := by
    have hgeom : Summable fun j : ℕ ↦ (rmax ^ s) ^ j := summable_geometric_of_lt_one hrs0 hrs1
    calc (∑' j : ℕ, wordWeight (baseInv q₀ q₁) (prefixList a (j + 1)) ^ t)
        ≤ ∑' j : ℕ, (rmax ^ s) ^ j := by
          refine (summable_wordWeight_prefixList_succ hq₀ hq₁ a ht0).tsum_le_tsum (fun j ↦ ?_) hgeom
          calc wordWeight (baseInv q₀ q₁) (prefixList a (j + 1)) ^ t
              ≤ wordWeight (baseInv q₀ q₁) (prefixList a (j + 1)) ^ s :=
                Real.rpow_le_rpow_of_exponent_ge (wordWeight_pos (baseInv_pos hq₀ hq₁) _)
                  (wordWeight_le_one (fun i ↦ (baseInv_pos hq₀ hq₁ i).le)
                    (fun i ↦ (baseInv_lt_one hq₀ hq₁ i).le) _) hst.le
            _ ≤ (rmax ^ s) ^ (j + 1) := wordWeight_prefixList_le_pow hq₀ hq₁ a hs (j + 1)
            _ ≤ (rmax ^ s) ^ j := pow_le_pow_of_le_one hrs0 hrs1.le (Nat.le_succ j)
      _ = C₂ := tsum_geometric_of_lt_one hrs0 hrs1
  have hQ_nn : 0 ≤ holeDecompSeries q₀ q₁ a b t :=
    zero_le_one.trans (one_le_holeDecompSeries_of_gt hq₀ hq₁ hW hst)
  have hcomb : C₁ + C₂ * max 0 B ≤ C₁ + holeDecompSeries q₀ q₁ a b t * C₂ :=
    htL.trans (heq.le.trans (add_le_add h1_le (mul_le_mul_of_nonneg_left hA_le hQ_nn)))
  have hmax_le : max 0 B ≤ holeDecompSeries q₀ q₁ a b t := by
    nlinarith
  exact (le_max_right 0 B).trans hmax_le

/-- When `0 < s = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` and `(a, b) ∈ W`, the
critical exponent `s` is a zero of `kneadingScaled q₀ q₁ a b`. -/
theorem kneadingScaled_eq_zero_of_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hs : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) :
    kneadingScaled q₀ q₁ a b (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) = 0 := by
  let s := weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)
  have htend0 : Tendsto (kneadingScaled q₀ q₁ a b) (𝓝[>] s) (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_holeDecompSeries_atTop_of_pos hq₀ hq₁ hW hs)
    refine hinv.congr' (eventually_of_mem self_mem_nhdsWithin fun t hst ↦ ?_)
    have ht0 : 0 < t := hs.trans hst
    exact (eq_inv_of_mul_eq_one_right
      (holeDecompSeries_mul_kneadingScaled hq₀ hq₁ hW ht0 hst)).symm
  have hcont : ContinuousAt (kneadingScaled q₀ q₁ a b) s :=
    (continuousOn_kneadingScaled_Ioi hq₀ hq₁ a b).continuousAt (isOpen_Ioi.mem_nhds hs)
  have htend_s : Tendsto (kneadingScaled q₀ q₁ a b) (𝓝[>] s) (𝓝 (kneadingScaled q₀ q₁ a b s)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[>] s).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique htend_s htend0

/-- When `0 < s = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` and `(a, b) ∈ W`,
`doubleBaseEval (q₀ ^ s) (q₁ ^ s) a = doubleBaseEval (q₀ ^ s) (q₁ ^ s) b`. -/
theorem doubleBaseEval_rpow_eq_of_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hs : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) :
    doubleBaseEval (q₀ ^ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b))
        (q₁ ^ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) a =
      doubleBaseEval (q₀ ^ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b))
        (q₁ ^ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) b :=
  (kneadingScaled_eq_zero_iff hq₁ a b hs).mp (kneadingScaled_eq_zero_of_pos hq₀ hq₁ hW hs)

/-- **Monotonicity of `kneadingScaled` above `s`**: for `(a, b) ∈ W`, `1 < q₀, 1 < q₁`, `0 < t₁`,
and `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) ≤ t₁ ≤ t₂`,
`kneadingScaled q₀ q₁ a b t₁ ≤ kneadingScaled q₀ q₁ a b t₂`. -/
theorem kneadingScaled_mono_of_ge {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (hst₁ : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) ≤ t₁) (hle : t₁ ≤ t₂) :
    kneadingScaled q₀ q₁ a b t₁ ≤ kneadingScaled q₀ q₁ a b t₂ := by
  rcases hst₁.eq_or_lt with rfl | hlt
  · rcases hle.eq_or_lt with rfl | hlt₂
    · exact le_rfl
    · rw [kneadingScaled_eq_zero_of_pos hq₀ hq₁ hW ht₁]
      exact (kneadingScaled_pos_of_gt hq₀ hq₁ hW (max_lt (ht₁.trans hlt₂) hlt₂)).le
  · have ht₂ : 0 < t₂ := ht₁.trans_le hle
    have hst₂ := hlt.trans_le hle
    have hQ₂_pos : 0 < holeDecompSeries q₀ q₁ a b t₂ :=
      zero_lt_one.trans_le (one_le_holeDecompSeries_of_gt hq₀ hq₁ hW hst₂)
    rw [eq_inv_of_mul_eq_one_right (holeDecompSeries_mul_kneadingScaled hq₀ hq₁ hW ht₁ hlt),
      eq_inv_of_mul_eq_one_right (holeDecompSeries_mul_kneadingScaled hq₀ hq₁ hW ht₂ hst₂)]
    exact inv_anti₀ hQ₂_pos (holeDecompSeries_anti_of_gt hq₀ hq₁ a b hlt hle)

/-- **Strict monotonicity of `kneadingScaled` above a positive critical exponent**: when
`0 < s = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`, `(a, b) ∈ W`, and `1 < q₀, 1 < q₁`,
`s ≤ t₁ → t₁ < t₂ → kneadingScaled q₀ q₁ a b t₁ < kneadingScaled q₀ q₁ a b t₂`. -/
theorem kneadingScaled_strictMono_of_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hs : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b))
    {t₁ t₂ : ℝ} (hst₁ : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) ≤ t₁)
    (hlt : t₁ < t₂) :
    kneadingScaled q₀ q₁ a b t₁ < kneadingScaled q₀ q₁ a b t₂ := by
  classical
  rcases hst₁.eq_or_lt with rfl | hst₁_lt
  · rw [kneadingScaled_eq_zero_of_pos hq₀ hq₁ hW hs]
    exact kneadingScaled_pos_of_gt hq₀ hq₁ hW (max_lt (hs.trans hlt) hlt)
  · have ht₁0 : 0 < t₁ := hs.trans hst₁_lt
    have ht₂0 : 0 < t₂ := ht₁0.trans hlt
    have hst₂ : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) < t₂ := hst₁_lt.trans hlt
    have hex_ne : ∃ n : ℕ, 1 ≤ n ∧ (holeDecompSet a b n).Nonempty := by
      by_contra! hall
      have hQ_eq1 : ∀ t > weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b),
          holeDecompSeries q₀ q₁ a b t = 1 := fun t hst ↦ by
        rw [holeDecompSeries_def, (summable_holeDecompSum_of_gt hq₀ hq₁ a b hst).tsum_eq_zero_add,
          holeDecompSum_zero hW t]
        have htail : (∑' m : ℕ, holeDecompSum q₀ q₁ a b t (m + 1)) = 0 := by
          convert tsum_zero with m
          have hempty : holeDecompSet a b (m + 1) = ∅ := hall (m + 1) (Nat.le_add_left 1 m)
          simp [holeDecompSum_def, hempty]
        linarith
      have htend := tendsto_holeDecompSeries_atTop_of_pos hq₀ hq₁ hW hs
      obtain ⟨t, hgt2, hst⟩ := ((tendsto_atTop.mp htend 2).and self_mem_nhdsWithin).exists
      linarith [hQ_eq1 t hst]
    rcases hex_ne with ⟨n₀, hn₀1, w₀, hw₀⟩
    have hw₀_flt : w₀ ∈ Finset.univ.filter (· ∈ holeDecompSet a b n₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩
    have hw₀_ne : List.ofFn w₀ ≠ [] :=
      List.ne_nil_of_length_pos (by simp; omega)
    have hstrict_n₀ : holeDecompSum q₀ q₁ a b t₂ n₀ < holeDecompSum q₀ q₁ a b t₁ n₀ := by
      rw [holeDecompSum_def, holeDecompSum_def]
      exact Finset.sum_lt_sum (fun w _ ↦
        Real.rpow_le_rpow_of_exponent_ge (wordWeight_pos (baseInv_pos hq₀ hq₁) _)
          (wordWeight_le_one (fun i ↦ (baseInv_pos hq₀ hq₁ i).le)
            (fun i ↦ (baseInv_lt_one hq₀ hq₁ i).le) _) hlt.le)
        ⟨w₀, hw₀_flt, Real.rpow_lt_rpow_of_exponent_gt (wordWeight_pos (baseInv_pos hq₀ hq₁) _)
          (wordWeight_lt_one_of_ne_nil (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) hw₀_ne) hlt⟩
    have hQ_lt : holeDecompSeries q₀ q₁ a b t₂ < holeDecompSeries q₀ q₁ a b t₁ := by
      rw [holeDecompSeries_def, holeDecompSeries_def]
      exact Summable.tsum_lt_tsum (i := n₀) (holeDecompSum_anti_exp hq₀ hq₁ a b hlt.le) hstrict_n₀
        (summable_holeDecompSum_of_gt hq₀ hq₁ a b hst₂)
        (summable_holeDecompSum_of_gt hq₀ hq₁ a b hst₁_lt)
    have hQ₂_pos : 0 < holeDecompSeries q₀ q₁ a b t₂ :=
      zero_lt_one.trans_le (one_le_holeDecompSeries_of_gt hq₀ hq₁ hW hst₂)
    rw [eq_inv_of_mul_eq_one_right (holeDecompSeries_mul_kneadingScaled hq₀ hq₁ hW ht₁0 hst₁_lt),
      eq_inv_of_mul_eq_one_right (holeDecompSeries_mul_kneadingScaled hq₀ hq₁ hW ht₂0 hst₂)]
    exact inv_strictAnti₀ hQ₂_pos hQ_lt

end Papers.arxiv_2509_04227
