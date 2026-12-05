module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Tutberidze, "Maximal operators of $T$
   means with respect to the Vilenkin system", arXiv:2509.19321 (v1),
   https://arxiv.org/abs/2509.19321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19321.Defs

/-!
# Preliminaries: Abel Summation Identities and Concrete Summability Weights

Formalizes the Section 2 algebraic identities and weight estimates of Giorgi Tutberidze,
*Maximal operators of $T$ means with respect to the Vilenkin system* (`arXiv:2509.19321v1`):

- Level-set lower bounds for `eWeakLpNorm` and bounded Vilenkin group supremum properties.
- Convolution representation `tMean_eq_integral_tKernel` and Abel summation identities
  `sumWeight_abel`, `sumWeight_sub_zero_abel`, `tKernel_abel`,
  `tKernel_sub_zero_abel`, `martingaleTMean_abel`, and `tMean_abel`.
- Equivalence of the Big-O condition `\label{Tmeanscond}` with a uniform `C / n` bound.
- Positivity, monotonicity, and growth estimates for $U_n^\alpha$, $V_n^\alpha$,
  $R_n$, and $B_n^{\alpha, \beta}$ (both shifted positive logarithm and clamped natural logarithm).
-/

public section

open Filter MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_19321

/-! ### Section 1: Weak-$L_p$ lower bounds and `supBound` -/

/-- If `‖g(x)‖ ≥ c ≥ 0` for all `x ∈ G_m`, then `‖g‖_{\mathrm{weak}\text{-}L_p} ≥ c / 2`. -/
theorem ofReal_half_le_eWeakLpNorm_of_forall_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    {g : Group m → ℂ} {c : ℝ} (hc : 0 ≤ c) (hpt : ∀ x, c ≤ ‖g x‖) :
    ENNReal.ofReal (c / 2) ≤ eWeakLpNorm m hm p g := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · let t : ℝ≥0 := ⟨c / 2, by positivity⟩
    have ht_eq : (t : ℝ≥0∞) = ENNReal.ofReal (c / 2) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    have huniv : {x : Group m | (t : ℝ≥0∞) < ‖g x‖ₑ} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ht_eq, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by linarith) (hpt x))).2
        (by linarith [hpt x])
    have hle := Vilenkin.le_eWeakLpNorm m hm p (fun x ↦ ‖g x‖ₑ) t
    rwa [huniv, measure_univ, ENNReal.one_rpow, mul_one, ht_eq, ← eWeakLpNorm_def] at hle

/-- Every coordinate base `m k` is bounded above by `supBound m` when `IsBounded m`. -/
theorem le_supBound {m : ℕ → ℕ} (hbdd : IsBounded m) (k : ℕ) : m k ≤ supBound m := by
  rw [supBound_def]; exact le_csSup hbdd ⟨k, rfl⟩

/-- When `∀ k, 2 ≤ m k` and `IsBounded m`, one has `2 ≤ supBound m`. -/
theorem two_le_supBound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    2 ≤ supBound m :=
  (hm 0).trans (le_supBound hbdd 0)

/-- Any non-negative weight sequence `q` satisfying the asymptotic Big-O condition
`q_{n - 1} / Q_n = O(1 / n)` (`\label{Tmeanscond}`, line 436) satisfies a uniform bound
`q_{n - 1} / Q_n ≤ C / n` for all `n ≥ 1`. -/
theorem exists_div_sumWeight_le_of_isBigO {q : ℕ → ℝ} (hq_nonneg : ∀ k, 0 ≤ q k)
    (hO : Asymptotics.IsBigO atTop (fun n : ℕ ↦ q (n - 1) / sumWeight q n)
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → q (n - 1) / sumWeight q n ≤ C / (n : ℝ) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₀, hC₀⟩ := hO
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨N₀, hN₀⟩ := hC₀
  refine ⟨max 1 (max C₀ (N₀ : ℝ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hQ_nn : 0 ≤ sumWeight q n := by
    rw [sumWeight_def]; exact Finset.sum_nonneg fun k _ ↦ hq_nonneg k
  by_cases hN : N₀ ≤ n
  · have hbound := hN₀ n hN
    have hL_nn : 0 ≤ q (n - 1) / sumWeight q n := div_nonneg (hq_nonneg (n - 1)) hQ_nn
    have hR_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hR_nn] at hbound
    have hC₀_le : C₀ ≤ max 1 (max C₀ (N₀ : ℝ)) := (le_max_left _ _).trans (le_max_right _ _)
    calc q (n - 1) / sumWeight q n
        ≤ C₀ * ((1 : ℝ) / (n : ℝ)) := hbound
      _ = C₀ / (n : ℝ) := by ring
      _ ≤ max 1 (max C₀ (N₀ : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hC₀_le hn_pos.le
  · push Not at hN
    rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
    · rw [← hQ0, div_zero]
      have hC_pos : (0 : ℝ) < max 1 (max C₀ (N₀ : ℝ)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    · have hq_le_Q : q (n - 1) ≤ sumWeight q n := by
        rw [sumWeight_def]
        exact Finset.single_le_sum (fun k _ ↦ hq_nonneg k) (Finset.mem_range.2 (by omega))
      have hratio_le_one : q (n - 1) / sumWeight q n ≤ 1 := (div_le_one hQ_pos).2 hq_le_Q
      have hn_le_N : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.2 hN.le
      have hN_le_C : (N₀ : ℝ) ≤ max 1 (max C₀ (N₀ : ℝ)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc q (n - 1) / sumWeight q n
          ≤ 1 := hratio_le_one
        _ = (n : ℝ) / (n : ℝ) := (div_self hn_pos.ne').symm
        _ ≤ max 1 (max C₀ (N₀ : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hn_le_N.trans hN_le_C) hn_pos.le

/-! ### Section 2: General $T$-mean identities and Abel transformation -/

/-- Monotonicity of `sumWeight q` when `∀ k, 0 ≤ q k`. -/
theorem sumWeight_mono {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) : Monotone (sumWeight q) := fun _ _ hmn ↦ by
  rw [sumWeight_def, sumWeight_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ hq k

/-- Positivity `0 < sumWeight q n` when `∀ k, 0 ≤ q k`, `0 < q 0`, and `1 ≤ n`. -/
theorem sumWeight_pos_of_pos_zero {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0)
    {n : ℕ} (hn : 1 ≤ n) : 0 < sumWeight q n :=
  lt_of_lt_of_le (by simpa using hq0) (sumWeight_mono hq hn)

/-- For an integrable function `f : Group m → ℂ`, the martingale partial sums of
`k ↦ partialSum m hm (radix m k) f` coincide with `partialSum m hm n f`. -/
theorem martingalePartialSum_partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (n : ℕ) (x : Group m) :
    martingalePartialSum m hm n (fun k ↦ partialSum m hm (radix m k) f) x =
      partialSum m hm n f x := by
  rw [martingalePartialSum_def, partialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [martingaleFourierCoeff_partialSum_radix hm hf k]

/-- For an integrable function `f : Group m → ℂ`, the martingale $T$ mean of its radix-partial-sum
martingale agrees with `tMean m hm q n f`. -/
theorem martingaleTMean_partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (q : ℕ → ℝ) {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (n : ℕ) (x : Group m) :
    martingaleTMean m hm q n (fun k ↦ partialSum m hm (radix m k) f) x =
      tMean m hm q n f x := by
  rw [martingaleTMean_def, tMean_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [martingalePartialSum_partialSum_radix hm hf k x]

/-- For an integrable function `f : Group m → ℂ`, `tMaximal` on its radix-partial-sum martingale
coincides with `tMaximalFun`. -/
theorem tMaximal_partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (q : ℕ → ℝ) {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    tMaximal m hm q (fun k ↦ partialSum m hm (radix m k) f) x =
      tMaximalFun m hm q f x := by
  rw [tMaximal_def, tMaximalFun_def]
  exact iSup_congr fun n ↦ by rw [martingaleTMean_partialSum_radix hm q hf n x]

/-- Convolution representation of $T$ means:
`T_n f(x) = \int_{G_m} f(t) F_n(x - t)\,d\mu(t)` (Section 2, line 290). -/
theorem tMean_eq_integral_tKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    tMean m hm q n f x = ∫ y, f y * tKernel m q n (x - y) ∂haarMeasure m hm := by
  have hint_k :
      ∀ k ∈ Finset.range n,
        Integrable (fun y ↦ (q k : ℂ) * (f y * dirichletKernel m k (x - y)))
          (haarMeasure m hm) := fun k _ ↦ by
    have hm_sub : Measurable (fun y : Group m ↦ dirichletKernel m k (x - y)) := by
      have heq :
          (fun y : Group m ↦ dirichletKernel m k (x - y)) =
            dirichletKernel m k ∘ (fun y ↦ x + (-y)) := by
        ext y; rw [Function.comp_apply, sub_eq_add_neg]
      rw [heq]
      exact (measurable_dirichletKernel m k).comp ((measurable_const_add x).comp measurable_neg)
    exact (hf.mul_bdd hm_sub.aestronglyMeasurable
      (ae_of_all _ fun y ↦ norm_dirichletKernel_le m k (x - y))).const_mul _
  rw [tMean_def]
  simp_rw [partialSum_eq_integral_dirichletKernel hm _ hf x, ← integral_const_mul]
  rw [← integral_finsetSum _ hint_k, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [tKernel_def, mul_left_comm (f y)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma abel_sum_range_succ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (a : ℕ → R) (A : ℕ → M) (hA0 : A 0 = 0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), a j • (A (j + 1) - A j) =
      (∑ j ∈ Finset.range m, (a j - a (j + 1)) • A (j + 1)) + a m • A (m + 1) := by
  induction m with
  | zero => simp [hA0]
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), ih, Finset.sum_range_succ _ m]
    simp only [smul_sub, sub_smul]
    abel

/-- Exact Abel transformation identity for `Q_n = \sum_{j=0}^{n-1} q_j` (`1 ≤ n`):
`Q_n = \sum_{j=0}^{n-2} (q_j - q_{j+1})(j + 1) + q_{n-1} n`. -/
theorem sumWeight_abel (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sumWeight q n =
      (∑ j ∈ Finset.range (n - 1), (q j - q (j + 1)) * ((j + 1 : ℕ) : ℝ)) +
        q (n - 1) * (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := abel_sum_range_succ q (fun k : ℕ ↦ (k : ℝ)) (Nat.cast_zero) m
  have hterm : ∀ j ∈ Finset.range (m + 1),
      q j • (((j + 1 : ℕ) : ℝ) - (j : ℝ)) = q j := fun j _ ↦ by
    push_cast; simp
  rw [sumWeight_def, ← Finset.sum_congr rfl hterm, h, Nat.add_sub_cancel]
  simp [smul_eq_mul]

/-- Equation `\label{2b}` (Section 2, line 298) for `1 ≤ n`:
`\sum_{j=0}^{n-2} (q_j - q_{j+1}) j + q_{n-1}(n-1) = \sum_{j=1}^{n-1} q_j = Q_n - q_0`. -/
theorem sumWeight_sub_zero_abel (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n - 1), (q j - q (j + 1)) * (j : ℝ)) +
        q (n - 1) * ((n - 1 : ℕ) : ℝ) =
      sumWeight q n - q 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let A : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ((k - 1 : ℕ) : ℝ)
  have hA_succ : ∀ j : ℕ, A (j + 1) = (j : ℝ) := fun j ↦ by simp [A]
  have h := abel_sum_range_succ q A rfl m
  simp_rw [smul_eq_mul] at h
  have hrhs :
      (∑ j ∈ Finset.range m, (q j - q (j + 1)) * A (j + 1)) + q m * A (m + 1) =
        (∑ j ∈ Finset.range m, (q j - q (j + 1)) * (j : ℝ)) + q m * (m : ℝ) := by
    simp_rw [hA_succ]
  rw [Nat.add_sub_cancel, ← hrhs, ← h, sumWeight_def, Finset.sum_range_succ' q m]
  have hdiff : ∀ j : ℕ, A (j + 1 + 1) - A (j + 1) = 1 := fun j ↦ by
    rw [hA_succ (j + 1), hA_succ j]; push_cast; ring
  rw [Finset.sum_range_succ' (fun j ↦ q j * (A (j + 1) - A j)) m]
  simp_rw [hdiff, mul_one]
  simp [A]

/-- Equation `\label{2c}` (Section 2, line 302): Abel transformation of the $T$ kernel $F_n$
in terms of the Vilenkin Fejér kernels `K_j = fejerKernel m j` (`1 ≤ n`). -/
theorem tKernel_abel (m : ℕ → ℕ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Group m) :
    tKernel m q n x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range (n - 1),
            ((q j - q (j + 1) : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * fejerKernel m (j + 1) x) +
          (q (n - 1) : ℂ) * (n : ℂ) * fejerKernel m n x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [tKernel_def]
  congr 1
  let A : ℕ → ℂ := fun j ↦ (j : ℂ) * fejerKernel m j x
  have hA0 : A 0 = 0 := by simp [A]
  have hA_diff : ∀ j : ℕ, A (j + 1) - A j = dirichletKernel m j x := fun j ↦ by
    dsimp only [A]
    rw [natCast_mul_fejerKernel, natCast_mul_fejerKernel, Finset.sum_range_succ,
      add_sub_cancel_left]
  have h := abel_sum_range_succ (fun j ↦ (q j : ℂ)) A hA0 k
  simp_rw [hA_diff, smul_eq_mul] at h
  rw [h, Nat.add_sub_cancel]
  dsimp only [A]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  · ring

/-- Literal right-hand side of equation `\label{2c}` (line 302), which shifts the Dirichlet
coefficients by one index relative to `tKernel`. -/
theorem tKernel_sub_zero_abel (m : ℕ → ℕ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Group m) :
    ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range (n - 1),
            ((q j - q (j + 1) : ℝ) : ℂ) * (j : ℂ) * fejerKernel m j x) +
          (q (n - 1) : ℂ) * ((n - 1 : ℕ) : ℂ) * fejerKernel m (n - 1) x) =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ∑ j ∈ Finset.range (n - 1), (q (j + 1) : ℂ) * dirichletKernel m j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  congr 1
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff : ((k + 1 : ℕ) : ℂ) * fejerKernel m (k + 1) x -
        (k : ℂ) * fejerKernel m k x = dirichletKernel m k x := by
      rw [natCast_mul_fejerKernel, natCast_mul_fejerKernel, Finset.sum_range_succ,
        add_sub_cancel_left]
    push_cast at ih hdiff ⊢
    linear_combination ih + (q (k + 1) : ℂ) * hdiff

/-- Unnormalized Fejér mean identity `n * \sigma_n f(x) = \sum_{k < n} S_k f(x)` for martingales. -/
theorem natCast_mul_martingaleFejerMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    (n : ℂ) * martingaleFejerMean m hm n f x =
      ∑ k ∈ Finset.range n, martingalePartialSum m hm k f x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [martingaleFejerMean_def]
  · rw [martingaleFejerMean_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]

/-- Unnormalized Fejér mean identity `n * \sigma_n f(x) = \sum_{k < n} S_k f(x)` for functions. -/
theorem natCast_mul_fejerMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    (n : ℂ) * fejerMean m hm n f x =
      ∑ k ∈ Finset.range n, partialSum m hm k f x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fejerMean_def]
  · rw [fejerMean_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]

/-- Abel transformation of `martingaleTMean` in terms of `martingaleFejerMean` (`1 ≤ n`). -/
theorem martingaleTMean_abel (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleTMean m hm q n f x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range (n - 1),
            ((q j - q (j + 1) : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
              martingaleFejerMean m hm (j + 1) f x) +
          (q (n - 1) : ℂ) * (n : ℂ) * martingaleFejerMean m hm n f x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [martingaleTMean_def]
  congr 1
  let A : ℕ → ℂ := fun j ↦ (j : ℂ) * martingaleFejerMean m hm j f x
  have hA0 : A 0 = 0 := by simp [A]
  have hA_diff : ∀ j : ℕ, A (j + 1) - A j = martingalePartialSum m hm j f x := fun j ↦ by
    dsimp only [A]
    rw [natCast_mul_martingaleFejerMean, natCast_mul_martingaleFejerMean,
      Finset.sum_range_succ, add_sub_cancel_left]
  have h := abel_sum_range_succ (fun j ↦ (q j : ℂ)) A hA0 k
  simp_rw [hA_diff, smul_eq_mul] at h
  rw [h, Nat.add_sub_cancel]
  dsimp only [A]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  · ring

/-- Abel transformation of `tMean` in terms of `fejerMean` (`1 ≤ n`). -/
theorem tMean_abel (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (f : Group m → ℂ) (x : Group m) :
    tMean m hm q n f x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range (n - 1),
            ((q j - q (j + 1) : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
              fejerMean m hm (j + 1) f x) +
          (q (n - 1) : ℂ) * (n : ℂ) * fejerMean m hm n f x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [tMean_def]
  congr 1
  let A : ℕ → ℂ := fun j ↦ (j : ℂ) * fejerMean m hm j f x
  have hA0 : A 0 = 0 := by simp [A]
  have hA_diff : ∀ j : ℕ, A (j + 1) - A j = partialSum m hm j f x := fun j ↦ by
    dsimp only [A]
    rw [natCast_mul_fejerMean, natCast_mul_fejerMean, Finset.sum_range_succ, add_sub_cancel_left]
  have h := abel_sum_range_succ (fun j ↦ (q j : ℂ)) A hA0 k
  simp_rw [hA_diff, smul_eq_mul] at h
  rw [h, Nat.add_sub_cancel]
  dsimp only [A]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  · ring

/-! ### Section 3: Properties and growth rates of concrete $T$-mean weights -/

theorem cesaroBinom_pos {α : ℝ} (hα : -1 < α) (n : ℕ) : 0 < cesaroBinom α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cesaroBinom_succ]
    refine mul_pos ih (div_pos ?_ (by positivity))
    push_cast; linarith

theorem invCesaroWeight_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < invCesaroWeight α k := by
  rw [invCesaroWeight_def]; exact cesaroBinom_pos (by linarith) k

theorem antitone_invCesaroWeight {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Antitone (invCesaroWeight α) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [invCesaroWeight_def, invCesaroWeight_def, cesaroBinom_succ]
  have hpos : 0 < cesaroBinom (α - 1) k := cesaroBinom_pos (by linarith) k
  have hfrac : (α - 1 + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  nlinarith

theorem natCast_succ_mul_cesaroBinom_sub_one (α : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * cesaroBinom (α - 1) (n + 1) = α * cesaroBinom α n := by
  induction n with
  | zero =>
    rw [cesaroBinom_succ, cesaroBinom_zero]; norm_num
  | succ n ih =>
    rw [cesaroBinom_succ (α - 1) (n + 1), cesaroBinom_succ α n]
    have hpos1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    calc ((n + 1 + 1 : ℕ) : ℝ) *
          (cesaroBinom (α - 1) (n + 1) *
            ((α - 1 + ((n + 1 + 1 : ℕ) : ℝ)) / ((n + 1 + 1 : ℕ) : ℝ)))
        = (((n + 1 : ℕ) : ℝ) * cesaroBinom (α - 1) (n + 1)) *
            ((α + ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
          field_simp; push_cast; ring
      _ = α * (cesaroBinom α n * ((α + ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))) := by
          rw [ih, mul_assoc]

theorem sumWeight_invCesaroWeight_succ (α : ℝ) (n : ℕ) :
    sumWeight (invCesaroWeight α) (n + 1) = cesaroBinom α n := by
  induction n with
  | zero => simp [sumWeight_def, invCesaroWeight_def]
  | succ n ih =>
    rw [sumWeight_succ, ih, invCesaroWeight_def, cesaroBinom_succ α n]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have habs := natCast_succ_mul_cesaroBinom_sub_one α n
    apply mul_left_cancel₀ hpos
    calc ((n + 1 : ℕ) : ℝ) * (cesaroBinom α n + cesaroBinom (α - 1) (n + 1))
        = ((n + 1 : ℕ) : ℝ) * cesaroBinom α n +
            ((n + 1 : ℕ) : ℝ) * cesaroBinom (α - 1) (n + 1) := mul_add _ _ _
      _ = ((n + 1 : ℕ) : ℝ) * cesaroBinom α n + α * cesaroBinom α n := by rw [habs]
      _ = ((n + 1 : ℕ) : ℝ) *
            (cesaroBinom α n * ((α + ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))) := by
          field_simp; ring

/-- Exact scalar relation between `invCesaroMeanPaper` (line 318) and `invCesaroMean` (`n ≥ 1`):
`U_{n, \mathrm{paper}}^\alpha f = \frac{n}{\alpha + n} U_n^\alpha f`. -/
theorem invCesaroMeanPaper_eq_mul_invCesaroMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {α : ℝ}
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (f : Group m → ℂ) (x : Group m) :
    invCesaroMeanPaper m hm α n f x =
      ((((n : ℝ) / (α + (n : ℝ)) : ℝ) : ℂ)) * invCesaroMean m hm α n f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [invCesaroMeanPaper_def, invCesaroMean_def, tMean_def, sumWeight_invCesaroWeight_succ α k,
    cesaroBinom_succ α k, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have hb : 0 < cesaroBinom α k := cesaroBinom_pos (by linarith) k
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : α + ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb.ne', hk1, hden]

/-- Exact scalar relation between `martingaleInvCesaroMeanPaper` and `martingaleInvCesaroMean`
(`n ≥ 1`). -/
theorem martingaleInvCesaroMeanPaper_eq_mul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {α : ℝ}
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleInvCesaroMeanPaper m hm α n f x =
      ((((n : ℝ) / (α + (n : ℝ)) : ℝ) : ℂ)) * martingaleInvCesaroMean m hm α n f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [martingaleInvCesaroMeanPaper_def, martingaleInvCesaroMean_def, martingaleTMean_def,
    sumWeight_invCesaroWeight_succ α k, cesaroBinom_succ α k, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have hb : 0 < cesaroBinom α k := cesaroBinom_pos (by linarith) k
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : α + ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb.ne', hk1, hden]

theorem powerTWeight_pos (α : ℝ) (k : ℕ) : 0 < powerTWeight α k := by
  cases k with
  | zero => norm_num
  | succ k => rw [powerTWeight_succ]; exact Real.rpow_pos_of_pos (by positivity) _

theorem antitone_powerTWeight {α : ℝ} (hα1 : α ≤ 1) :
    Antitone (powerTWeight α) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [powerTWeight_succ, powerTWeight_succ]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (Nat.cast_le.2 (Nat.le_succ (k + 1))) (by linarith)

theorem rieszLogWeight_nonneg (k : ℕ) : 0 ≤ rieszLogWeight k := by
  cases k with
  | zero => simp
  | succ k => rw [rieszLogWeight_succ]; positivity

theorem rieszLogWeight_succ_pos (k : ℕ) : 0 < rieszLogWeight (k + 1) := by
  rw [rieszLogWeight_succ]; positivity

theorem sumWeight_rieszLogWeight_eq (n : ℕ) :
    sumWeight rieszLogWeight n = ∑ k ∈ Finset.Ico 1 n, (k : ℝ)⁻¹ := by
  cases n with
  | zero => simp [sumWeight_def]
  | succ n =>
    rw [sumWeight_def, Finset.sum_range_succ', rieszLogWeight_zero, add_zero]
    symm
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.2 (by omega)
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro j hj
      refine ⟨j + 1, Finset.mem_Ico.2 ⟨Nat.succ_pos j, Nat.succ_lt_succ (Finset.mem_range.1 hj)⟩,
        Nat.add_sub_cancel j 1⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
      rw [Nat.add_sub_cancel, rieszLogWeight_succ]

theorem one_le_sumWeight_rieszLogWeight {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ sumWeight rieszLogWeight n := by
  have h2 : sumWeight rieszLogWeight 2 = 1 := by
    rw [sumWeight_succ, sumWeight_one, rieszLogWeight_zero, rieszLogWeight_succ]; norm_num
  exact h2 ▸ sumWeight_mono rieszLogWeight_nonneg hn

theorem posLog_nonneg (x : ℝ) : 0 ≤ posLog x := by
  rw [posLog_def]; exact Real.log_nonneg (by linarith [le_max_left (0 : ℝ) x])

theorem posLog_pos {x : ℝ} (hx : 0 < x) : 0 < posLog x := by
  rw [posLog_def]; exact Real.log_pos (by linarith [le_max_right (0 : ℝ) x])

theorem monotone_posLog : Monotone posLog := fun x y hxy ↦ by
  rw [posLog_def, posLog_def]
  exact Real.log_le_log (by linarith [le_max_left (0 : ℝ) x])
    (by linarith [max_le_max_left (0 : ℝ) hxy])

theorem posLog_two_mul_le {x : ℝ} (hx : 0 ≤ x) : posLog (2 * x) ≤ 2 * posLog x := by
  rw [posLog_def, posLog_def, max_eq_right hx, max_eq_right (by positivity : 0 ≤ 2 * x)]
  have h1 : 1 + 2 * x ≤ (1 + x) ^ 2 := by nlinarith
  calc Real.log (1 + 2 * x)
      ≤ Real.log ((1 + x) ^ 2) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log (1 + x) := by rw [Real.log_pow]; norm_num

theorem iterPosLog_nonneg {β : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ iterPosLog β x := by
  induction β with
  | zero => rw [iterPosLog_zero]; exact hx
  | succ β _ => rw [iterPosLog_succ]; exact posLog_nonneg _

theorem iterPosLog_pos {β : ℕ} {x : ℝ} (hx : 0 < x) : 0 < iterPosLog β x := by
  induction β with
  | zero => rw [iterPosLog_zero]; exact hx
  | succ β ih => rw [iterPosLog_succ]; exact posLog_pos ih

theorem monotone_iterPosLog (β : ℕ) : Monotone (iterPosLog β) := by
  induction β with
  | zero => intro _ _ hxy; simpa using hxy
  | succ β ih =>
    intro x y hxy; rw [iterPosLog_succ, iterPosLog_succ]; exact monotone_posLog (ih hxy)

theorem iterPosLog_mul_le {β : ℕ} (hβ : 1 ≤ β) {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    iterPosLog β ((2 : ℝ) ^ m * x) ≤ (2 : ℝ) ^ m * iterPosLog β x := by
  have hstep : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → posLog ((2 : ℝ) ^ k * u) ≤ (2 : ℝ) ^ k * posLog u := by
    intro k
    induction k with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      calc posLog ((2 : ℝ) ^ (k + 1) * u)
          = posLog (2 * ((2 : ℝ) ^ k * u)) := by rw [pow_succ', mul_assoc]
        _ ≤ 2 * posLog ((2 : ℝ) ^ k * u) := posLog_two_mul_le (by positivity)
        _ ≤ 2 * ((2 : ℝ) ^ k * posLog u) := mul_le_mul_of_nonneg_left (ih u hu) zero_le_two
        _ = (2 : ℝ) ^ (k + 1) * posLog u := by rw [pow_succ', mul_assoc]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  induction d with
  | zero => simpa [iterPosLog_def] using hstep m x hx
  | succ d ih =>
    rw [iterPosLog_succ (d + 1)]
    calc posLog (iterPosLog (d + 1) ((2 : ℝ) ^ m * x))
        ≤ posLog ((2 : ℝ) ^ m * iterPosLog (d + 1) x) :=
          monotone_posLog (ih (Nat.succ_pos d))
      _ ≤ (2 : ℝ) ^ m * posLog (iterPosLog (d + 1) x) :=
          hstep m _ (iterPosLog_nonneg hx)
      _ = (2 : ℝ) ^ m * iterPosLog (d + 1 + 1) x := by rw [iterPosLog_succ (d + 1)]

theorem iterLogTWeight_nonneg (α : ℝ) (β : ℕ) (k : ℕ) : 0 ≤ iterLogTWeight α β k := by
  cases k with
  | zero => simp
  | succ k => rw [iterLogTWeight_succ]; exact iterPosLog_nonneg (by positivity)

theorem iterLogTWeight_succ_pos (α : ℝ) (β : ℕ) (k : ℕ) : 0 < iterLogTWeight α β (k + 1) := by
  rw [iterLogTWeight_succ]; exact iterPosLog_pos (by positivity)

theorem monotone_iterLogTWeight {α : ℝ} (hα : 0 ≤ α) (β : ℕ) :
    Monotone (iterLogTWeight α β) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases k with
  | zero => rw [iterLogTWeight_zero]; exact iterLogTWeight_nonneg α β 1
  | succ k =>
    rw [iterLogTWeight_succ, iterLogTWeight_succ]
    exact monotone_iterPosLog β
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 (Nat.le_succ (k + 1))) hα)

/-- Sandwich inequality from Section 2, line 360 for
`Q_{n + 1} = \sum_{k=1}^n \log^{(\beta)} k^\alpha`:
`(n - n / 2) \log^{(\beta)}((n / 2 + 1)^\alpha) \le Q_{n + 1} \le n \log^{(\beta)}(n^\alpha)`. -/
theorem sumWeight_iterLogTWeight_bounds {α : ℝ} (hα : 0 ≤ α) (β : ℕ) {n : ℕ} (_ : 1 ≤ n) :
    ((n - n / 2 : ℕ) : ℝ) * iterLogTWeight α β (n / 2 + 1) ≤
        sumWeight (iterLogTWeight α β) (n + 1) ∧
      sumWeight (iterLogTWeight α β) (n + 1) ≤ (n : ℝ) * iterLogTWeight α β n := by
  have hmono := monotone_iterLogTWeight hα β
  constructor
  · have hsub : Finset.Ico (n / 2 + 1) (n + 1) ⊆ Finset.range (n + 1) :=
      fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
    calc ((n - n / 2 : ℕ) : ℝ) * iterLogTWeight α β (n / 2 + 1)
        = ∑ _ ∈ Finset.Ico (n / 2 + 1) (n + 1), iterLogTWeight α β (n / 2 + 1) := by
          rw [Finset.sum_const, Nat.card_Ico,
            show n + 1 - (n / 2 + 1) = n - n / 2 by omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), iterLogTWeight α β k :=
          Finset.sum_le_sum fun k hk ↦ hmono (Finset.mem_Ico.1 hk).1
      _ ≤ ∑ k ∈ Finset.range (n + 1), iterLogTWeight α β k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ iterLogTWeight_nonneg α β k
      _ = sumWeight (iterLogTWeight α β) (n + 1) := (sumWeight_def _ _).symm
  · rw [sumWeight_def, Finset.sum_range_succ' _ n, iterLogTWeight_zero, add_zero]
    calc ∑ k ∈ Finset.range n, iterLogTWeight α β (k + 1)
        ≤ ∑ _ ∈ Finset.range n, iterLogTWeight α β n :=
          Finset.sum_le_sum fun k hk ↦ hmono (Finset.mem_range.1 hk)
      _ = (n : ℝ) * iterLogTWeight α β n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Rate estimate `\label{node00}` (Section 2, line 362): for `0 < α` and `1 ≤ β`, there exists a
constant `C > 0` such that `q_{n - 1} / Q_n \le C / n` for all `n ≥ 1`. -/
theorem iterLogTWeight_div_sumWeight_le {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      iterLogTWeight α β (n - 1) / sumWeight (iterLogTWeight α β) n ≤ C / (n : ℝ) := by
  let m : ℕ := Nat.ceil α
  refine ⟨4 * (2 : ℝ) ^ m, by positivity, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ n = k + 1 := ⟨n - 1, by omega, by omega⟩
    have hbounds := (sumWeight_iterLogTWeight_bounds hα.le β hk1).1
    have hpos_half : 0 < iterLogTWeight α β (k / 2 + 1) := iterLogTWeight_succ_pos α β (k / 2)
    have hcard : ((k + 1 : ℕ) : ℝ) / 4 ≤ ((k - k / 2 : ℕ) : ℝ) := by
      have hk_nat : k + 1 ≤ 4 * (k - k / 2) := by omega
      have hk_real : ((k + 1 : ℕ) : ℝ) ≤ 4 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast hk_nat
      linarith
    have hQ_low :
        ((k + 1 : ℕ) : ℝ) / 4 * iterLogTWeight α β (k / 2 + 1) ≤
          sumWeight (iterLogTWeight α β) (k + 1) :=
      (mul_le_mul_of_nonneg_right hcard hpos_half.le).trans hbounds
    have hQ_pos : 0 < sumWeight (iterLogTWeight α β) (k + 1) :=
      lt_of_lt_of_le (by positivity) hQ_low
    have hpow : (k : ℝ) ^ α ≤ (2 : ℝ) ^ m * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := by
      have hk2 : (k : ℝ) ≤ 2 * ((k / 2 + 1 : ℕ) : ℝ) := by
        have : k ≤ 2 * (k / 2 + 1) := by omega
        exact_mod_cast this
      calc (k : ℝ) ^ α
          ≤ (2 * ((k / 2 + 1 : ℕ) : ℝ)) ^ α :=
            Real.rpow_le_rpow (by positivity) hk2 hα.le
        _ = (2 : ℝ) ^ α * (((k / 2 + 1 : ℕ) : ℝ) ^ α) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ ≤ (2 : ℝ) ^ (m : ℝ) * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := by
            gcongr
            · norm_num
            · exact Nat.le_ceil α
        _ = (2 : ℝ) ^ m * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := by rw [Real.rpow_natCast]
    have hq_le : iterLogTWeight α β k ≤ (2 : ℝ) ^ m * iterLogTWeight α β (k / 2 + 1) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [iterLogTWeight_succ, iterLogTWeight_succ]
      exact (monotone_iterPosLog β hpow).trans (iterPosLog_mul_le hβ (by positivity))
    rw [Nat.add_sub_cancel]
    calc iterLogTWeight α β k / sumWeight (iterLogTWeight α β) (k + 1)
        ≤ ((2 : ℝ) ^ m * iterLogTWeight α β (k / 2 + 1)) /
            (((k + 1 : ℕ) : ℝ) / 4 * iterLogTWeight α β (k / 2 + 1)) :=
          div_le_div₀ (by positivity) hq_le (by positivity) hQ_low
      _ = (4 * (2 : ℝ) ^ m) / ((k + 1 : ℕ) : ℝ) := by
          have hne : iterLogTWeight α β (k / 2 + 1) ≠ 0 := hpos_half.ne'
          have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp

/-- Big-O rate estimate `\label{node00}` (Section 2, line 362) for `iterLogTWeight`. -/
theorem isBigO_iterLogTWeight_div_sumWeight {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ iterLogTWeight α β (n - 1) / sumWeight (iterLogTWeight α β) n)
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ := iterLogTWeight_div_sumWeight_le hα hβ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have hQ_nn : 0 ≤ sumWeight (iterLogTWeight α β) n := by
    rw [sumWeight_def]; exact Finset.sum_nonneg fun k _ ↦ iterLogTWeight_nonneg α β k
  have hL_nn : 0 ≤ iterLogTWeight α β (n - 1) / sumWeight (iterLogTWeight α β) n :=
    div_nonneg (iterLogTWeight_nonneg α β (n - 1)) hQ_nn
  have hR_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hR_nn]
  simpa [div_eq_mul_inv] using hC n hn

/-- Equation `\label{node00}` (Section 2, line 362):
`\lim_{n \to \infty} q_{n - 1} / Q_n = 0` for `B_n^{\alpha, \beta}` (`0 < α`, `1 ≤ β`). -/
theorem tendsto_iterLogTWeight_div_sumWeight {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    Tendsto (fun n : ℕ ↦ iterLogTWeight α β (n - 1) / sumWeight (iterLogTWeight α β) n)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := iterLogTWeight_div_sumWeight_le hα hβ
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun n _ ↦ div_nonneg
      (iterLogTWeight_nonneg α β (n - 1))
      (by rw [sumWeight_def]; exact Finset.sum_nonneg fun k _ ↦ iterLogTWeight_nonneg α β k)⟩)
    (eventually_atTop.2 ⟨1, hC⟩) ?_
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem clampedLog_nonneg (x : ℝ) : 0 ≤ clampedLog x := by
  rw [clampedLog_def]; exact Real.log_nonneg (le_max_left 1 x)

theorem monotone_clampedLog : Monotone clampedLog := fun _ y hxy ↦ by
  rw [clampedLog_def, clampedLog_def]
  exact Real.log_le_log (by positivity) (max_le_max_left 1 hxy)

theorem monotone_clampedIterLog (β : ℕ) : Monotone (clampedIterLog β) := by
  induction β with
  | zero => intro _ _ hxy; simpa using hxy
  | succ k ih =>
    intro a b hab
    rw [clampedIterLog_succ, clampedIterLog_succ]
    exact monotone_clampedLog (ih hab)

theorem clampedLog_two_mul_le {x : ℝ} (hx : 2 ≤ x) : clampedLog (2 * x) ≤ 2 * clampedLog x := by
  have hx1 : 1 ≤ x := by linarith
  have h2x1 : 1 ≤ 2 * x := by linarith
  rw [clampedLog_def, clampedLog_def, max_eq_right h2x1, max_eq_right hx1,
    Real.log_mul (by positivity) (by positivity)]
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith

private noncomputable def expTower : ℕ → ℝ
  | 0 => 2
  | β + 1 => Real.exp (expTower β)

private lemma two_le_expTower (β : ℕ) : 2 ≤ expTower β := by
  induction β with
  | zero => exact le_rfl
  | succ β ih =>
    rw [expTower]
    exact ih.trans (Real.add_one_le_exp (expTower β) |>.trans' (by linarith))

private lemma clampedIterLog_step_and_mul (β : ℕ) :
    ∀ x : ℝ, expTower β ≤ x →
      2 ≤ clampedIterLog β x ∧
      clampedIterLog β x = (Real.log^[β]) x ∧
      ∀ m : ℕ, clampedIterLog β ((2 : ℝ) ^ m * x) ≤ (2 : ℝ) ^ m * clampedIterLog β x := by
  induction β with
  | zero =>
    intro x hx
    exact ⟨by simpa [expTower] using hx, by simp, fun _ ↦ by simp⟩
  | succ β ih =>
    intro x hx
    rw [expTower] at hx
    have h1x : 1 ≤ x := by linarith [Real.add_one_le_exp (expTower β), two_le_expTower β]
    have hcx_eq : clampedLog x = Real.log x := by rw [clampedLog_def, max_eq_right h1x]
    have hcx_ge : expTower β ≤ clampedLog x := by
      rw [hcx_eq]
      exact (Real.log_exp (expTower β)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx)
    have h2x : 2 ≤ x := by linarith [Real.add_one_le_exp (expTower β), two_le_expTower β]
    obtain ⟨hge, heq, hmul⟩ := ih (clampedLog x) hcx_ge
    refine ⟨?_, ?_, fun m ↦ ?_⟩
    · rw [clampedIterLog_def, Function.iterate_succ_apply, ← clampedIterLog_def]; exact hge
    · rw [clampedIterLog_def, Function.iterate_succ_apply, ← clampedIterLog_def,
        Function.iterate_succ_apply, ← hcx_eq]
      exact heq
    · have hstep_eq : ∀ y : ℝ, clampedIterLog (β + 1) y = clampedIterLog β (clampedLog y) :=
        fun y ↦ by rw [clampedIterLog_def, Function.iterate_succ_apply, ← clampedIterLog_def]
      rw [hstep_eq, hstep_eq]
      have hstep : clampedLog ((2 : ℝ) ^ m * x) ≤ (2 : ℝ) ^ m * clampedLog x := by
        induction m with
        | zero => simp
        | succ m ihm =>
          have h2mx : 2 ≤ (2 : ℝ) ^ m * x := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            nlinarith
          calc clampedLog ((2 : ℝ) ^ (m + 1) * x)
              = clampedLog (2 * ((2 : ℝ) ^ m * x)) := by rw [pow_succ', mul_assoc]
            _ ≤ 2 * clampedLog ((2 : ℝ) ^ m * x) := clampedLog_two_mul_le h2mx
            _ ≤ 2 * ((2 : ℝ) ^ m * clampedLog x) := mul_le_mul_of_nonneg_left ihm zero_le_two
            _ = (2 : ℝ) ^ (m + 1) * clampedLog x := by rw [pow_succ', mul_assoc]
      exact (monotone_clampedIterLog β hstep).trans (hmul m)

/-- For all sufficiently large `k`, `clampedIterLogTWeight α β k` coincides literally with the
iterated natural logarithm `(Real.log^[β]) (k ^ α)` (`G.Tuttberidze.tex:345`). -/
theorem eventually_clampedIterLogTWeight_eq_iter_log {α : ℝ} (hα : 0 < α) (β : ℕ) :
    ∀ᶠ k : ℕ in atTop, clampedIterLogTWeight α β k = (Real.log^[β]) ((k : ℝ) ^ α) := by
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (tendsto_atTop.1 htend (expTower β))
  refine eventually_atTop.2 ⟨max 1 K₀, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_left 1 K₀).trans hk)
  rw [clampedIterLogTWeight_succ]
  exact (clampedIterLog_step_and_mul β _ (hK₀ (j + 1) ((le_max_right 1 K₀).trans hk))).2.1

theorem clampedIterLogTWeight_nonneg (α : ℝ) (β : ℕ) (k : ℕ) :
    0 ≤ clampedIterLogTWeight α β k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [clampedIterLogTWeight_succ]
    induction β with
    | zero => rw [clampedIterLog_zero]; positivity
    | succ β _ => rw [clampedIterLog_succ]; exact clampedLog_nonneg _

theorem monotone_clampedIterLogTWeight {α : ℝ} (hα : 0 ≤ α) (β : ℕ) :
    Monotone (clampedIterLogTWeight α β) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases k with
  | zero => rw [clampedIterLogTWeight_zero]; exact clampedIterLogTWeight_nonneg α β 1
  | succ k =>
    rw [clampedIterLogTWeight_succ, clampedIterLogTWeight_succ]
    exact monotone_clampedIterLog β
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 (Nat.le_succ (k + 1))) hα)

/-- Rate estimate `\label{node00}` and eventual positivity for `clampedIterLogTWeight`
(`0 < α`, `1 ≤ β`). -/
theorem clampedIterLogTWeight_growth {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    (∃ k₀, 0 < clampedIterLogTWeight α β k₀) ∧
      Asymptotics.IsBigO atTop
        (fun n : ℕ ↦ clampedIterLogTWeight α β (n - 1) / sumWeight (clampedIterLogTWeight α β) n)
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  have hdiv2 : Tendsto (fun k : ℕ ↦ k / 2 + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have htend : Tendsto (fun k : ℕ ↦ ((k / 2 + 1 : ℕ) : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop.comp hdiv2)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (tendsto_atTop.1 htend (expTower (d + 1)))
  have hK1 : 1 ≤ max 1 K₀ := le_max_left 1 K₀
  set K := max 1 K₀
  have hK_tower : expTower (d + 1) ≤ ((K / 2 + 1 : ℕ) : ℝ) ^ α := hK₀ K (le_max_right 1 K₀)
  have hposK : 0 < clampedIterLogTWeight α (d + 1) (K / 2 + 1) := by
    have h2 : 2 ≤ clampedIterLog (d + 1) (((K / 2 + 1 : ℕ) : ℝ) ^ α) :=
      (clampedIterLog_step_and_mul (d + 1) _ hK_tower).1
    rw [clampedIterLogTWeight_succ]
    linarith
  refine ⟨⟨K / 2 + 1, hposK⟩, ?_⟩
  let m : ℕ := Nat.ceil α
  let C : ℝ := 4 * (2 : ℝ) ^ m
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.2 ⟨K + 1, fun n hn ↦ ?_⟩⟩
  obtain ⟨k, hkK, rfl⟩ : ∃ k : ℕ, K ≤ k ∧ n = k + 1 := ⟨n - 1, by omega, by omega⟩
  have hk1 : 1 ≤ k := hK1.trans hkK
  have hktower : expTower (d + 1) ≤ ((k / 2 + 1 : ℕ) : ℝ) ^ α :=
    hK₀ k ((le_max_right 1 K₀).trans hkK)
  obtain ⟨hge2, _, hmul⟩ := clampedIterLog_step_and_mul (d + 1) _ hktower
  have hpos_half : 0 < clampedIterLogTWeight α (d + 1) (k / 2 + 1) := by
    rw [clampedIterLogTWeight_succ]; linarith
  have hmono := monotone_clampedIterLogTWeight hα.le (d + 1)
  have hsub : Finset.Ico (k / 2 + 1) (k + 1) ⊆ Finset.range (k + 1) :=
    fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  have hbounds : ((k - k / 2 : ℕ) : ℝ) * clampedIterLogTWeight α (d + 1) (k / 2 + 1) ≤
      sumWeight (clampedIterLogTWeight α (d + 1)) (k + 1) := by
    rw [sumWeight_def]
    calc ((k - k / 2 : ℕ) : ℝ) * clampedIterLogTWeight α (d + 1) (k / 2 + 1)
        = ∑ _ ∈ Finset.Ico (k / 2 + 1) (k + 1), clampedIterLogTWeight α (d + 1) (k / 2 + 1) := by
          rw [Finset.sum_const, Nat.card_Ico,
            show k + 1 - (k / 2 + 1) = k - k / 2 by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico (k / 2 + 1) (k + 1), clampedIterLogTWeight α (d + 1) j :=
          Finset.sum_le_sum fun j hj ↦ hmono (Finset.mem_Ico.1 hj).1
      _ ≤ ∑ j ∈ Finset.range (k + 1), clampedIterLogTWeight α (d + 1) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            clampedIterLogTWeight_nonneg α (d + 1) j
  have hcard : ((k + 1 : ℕ) : ℝ) / 4 ≤ ((k - k / 2 : ℕ) : ℝ) := by
    have hk_nat : k + 1 ≤ 4 * (k - k / 2) := by omega
    have hk_real : ((k + 1 : ℕ) : ℝ) ≤ 4 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast hk_nat
    linarith
  have hQ_low : ((k + 1 : ℕ) : ℝ) / 4 * clampedIterLogTWeight α (d + 1) (k / 2 + 1) ≤
      sumWeight (clampedIterLogTWeight α (d + 1)) (k + 1) :=
    (mul_le_mul_of_nonneg_right hcard hpos_half.le).trans hbounds
  have hQ_pos : 0 < sumWeight (clampedIterLogTWeight α (d + 1)) (k + 1) :=
    lt_of_lt_of_le (by positivity) hQ_low
  have hpow : (k : ℝ) ^ α ≤ (2 : ℝ) ^ m * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := by
    have hk2 : (k : ℝ) ≤ 2 * ((k / 2 + 1 : ℕ) : ℝ) := by
      have : k ≤ 2 * (k / 2 + 1) := by omega
      exact_mod_cast this
    calc (k : ℝ) ^ α
        ≤ (2 * ((k / 2 + 1 : ℕ) : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hk2 hα.le
      _ = (2 : ℝ) ^ α * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := by
          gcongr
          · norm_num
          · exact Nat.le_ceil α
      _ = (2 : ℝ) ^ m * (((k / 2 + 1 : ℕ) : ℝ) ^ α) := by rw [Real.rpow_natCast]
  have hq_le : clampedIterLogTWeight α (d + 1) k ≤
      (2 : ℝ) ^ m * clampedIterLogTWeight α (d + 1) (k / 2 + 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [clampedIterLogTWeight_succ, clampedIterLogTWeight_succ]
    exact (monotone_clampedIterLog (d + 1) hpow).trans (hmul m)
  have hratio : clampedIterLogTWeight α (d + 1) (k + 1 - 1) /
      sumWeight (clampedIterLogTWeight α (d + 1)) (k + 1) ≤ C / ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.add_sub_cancel]
    calc clampedIterLogTWeight α (d + 1) k / sumWeight (clampedIterLogTWeight α (d + 1)) (k + 1)
        ≤ ((2 : ℝ) ^ m * clampedIterLogTWeight α (d + 1) (k / 2 + 1)) /
            (((k + 1 : ℕ) : ℝ) / 4 * clampedIterLogTWeight α (d + 1) (k / 2 + 1)) :=
          div_le_div₀ (by positivity) hq_le (by positivity) hQ_low
      _ = C / ((k + 1 : ℕ) : ℝ) := by
          have hne : clampedIterLogTWeight α (d + 1) (k / 2 + 1) ≠ 0 := hpos_half.ne'
          have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only [C]; field_simp
  have hL_nn : 0 ≤ clampedIterLogTWeight α (d + 1) (k + 1 - 1) /
      sumWeight (clampedIterLogTWeight α (d + 1)) (k + 1) :=
    div_nonneg (clampedIterLogTWeight_nonneg _ _ _) hQ_pos.le
  have hR_nn : 0 ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hR_nn]
  simpa [div_eq_mul_inv] using hratio

end Papers.arxiv_2509_19321
