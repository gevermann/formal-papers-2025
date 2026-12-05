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

public import Papers.arxiv_2508_00463.TowerBoundary

/-!
# Main Theorem: Slow Convergence Almost Everywhere of Ergodic Averages (`arXiv:2508.00463`)

This module formalizes Theorem 1 of Valery V. Ryzhikov, *"Slow convergence almost everywhere of
ergodic averages"* (`arXiv:2508.00463`, `aa25arx.tex:45–47, 88–128`).

## Main declarations

- `Papers.«arxiv-2508.00463».exists_slowConvergence_normalized`: inductive tower construction and
  tail deviation bound $m(\{x : |A(x, N_k, f) - \int f \, dm| > a_k\}) > 1 - 2\sum_{i=k}^\infty a_i$
  in the normalized regime (`aa25arx.tex:89–123`).
- `Papers.«arxiv-2508.00463».exists_slowConvergence_cubicErgodicAverage`: **Theorem 1**
  (`aa25arx.tex:45–47, 127–128`) — for any ergodic measure-preserving $\mathbb{Z}^n$-action
  ($n \ge 1$) on a countably separated atomless probability space $(X, \mu)$ (with no essential
  freeness assumption), any summable sequence $a_k > 0$, any nonnegative $f_0 \in L^1(X, \mu)$, any
  $\varepsilon > 0$, and any sequence $M_k$, there exist $N_k > M_k$ and nonnegative
  $f \in L^1(X, \mu)$ with $\int_X |f_0 - f| \, d\mu < \varepsilon$ such that
  $\mu(\{x : a_k < |A(x, N_k, f) - \int_X f \, d\mu|\}) \to 1$ as $k \to \infty$.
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

/-- **Normalized Inductive Construction and Tail Bound (`aa25arx.tex:89–123`)**: under the
normalized regime `∑' i, a i < 1 / 20` and `3 / 2 < ∫ x, f₀ x ∂μ ≤ 2` (with no essential
freeness assumption), constructs sequences `N k > M k` and measurable sets `U k` of measure
`2 * a k` such that `f = f₀ * 1_{X \ ⋃ k, U k}` satisfies `∫ x, |f₀ x - f x| ∂μ < 4.03 * ∑' i, a i`
and `ENNReal.ofReal (1 - 2 * ∑' i, a (k + i)) < μ {x : X | a k < |A(x, N k, f) - ∫ f dμ|}`
for every `k : ℕ`. -/
theorem exists_slowConvergence_normalized {n : ℕ} (hn : 1 ≤ n) {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₀_low : 3 / 2 < ∫ x, f₀ x ∂μ) (hf₀_high : ∫ x, f₀ x ∂μ ≤ 2)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (ha_small : ∑' i : ℕ, a i < 1 / 20) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, |f₀ x - f x| ∂μ < 4.03 * ∑' i : ℕ, a i ∧
      ∀ k : ℕ, ENNReal.ofReal (1 - 2 * ∑' i : ℕ, a (k + i)) <
        μ {x : X | a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|} := by
  classical
  have ha_lt_eighth : ∀ k, a k < 1 / 8 := fun k ↦
    ((ha_sum.le_tsum k fun _ _ ↦ (ha_pos _).le).trans_lt ha_small).trans (by norm_num)
  have ha_lt_twenty : ∀ k, a k < 1 / 20 := fun k ↦
    (ha_sum.le_tsum k fun _ _ ↦ (ha_pos _).le).trans_lt ha_small
  let η_tail : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2) * prefixMin a k
  have hη_pos : ∀ k, 0 < η_tail k := fun k ↦ mul_pos (by positivity) (prefixMin_pos ha_pos k)
  -- Build the inductive sequence of functions f_seq : ℕ → X → ℝ and stage tuples cleanly
  have hstep : ∀ (k : ℕ) (fk : X → ℝ) (hfk : Integrable fk μ) (hfk0 : ∀ x, 0 ≤ fk x)
      (hfk_low : ∫ x, f₀ x ∂μ - 4.02 * ∑ j ∈ Finset.range k, a j ≤ ∫ x, fk x ∂μ)
      (hfk_high : ∫ x, fk x ∂μ ≤ ∫ x, f₀ x ∂μ) (M_prev : ℕ),
      ∃ (Nk : ℕ) (Uk Ek : Set X),
        max M_prev (M k) < Nk ∧ MeasurableSet Uk ∧ MeasurableSet Ek ∧
        let fnext : X → ℝ := fun x ↦ if x ∈ Uk then 0 else fk x
        μ Uk = ENNReal.ofReal (2 * a k) ∧ μ Ek < ENNReal.ofReal (a k) ∧
        μ (outerSetBoundary n Uk Nk) < ENNReal.ofReal (η_tail k) ∧
        Integrable fnext μ ∧ (∀ x, 0 ≤ fnext x) ∧
        (∫ x, f₀ x ∂μ - 4.02 * ∑ j ∈ Finset.range (k + 1), a j ≤ ∫ x, fnext x ∂μ) ∧
        (∫ x, fnext x ∂μ ≤ ∫ x, f₀ x ∂μ) ∧
        (∀ x ∉ Ek, (x ∈ Uk → cubicErgodicAverage n Nk fnext x = 0) ∧
          (x ∉ Uk → a k + a k / 2 < cubicErgodicAverage n Nk fnext x - ∫ y, fnext y ∂μ)) := by
    intro k fk hfk hfk0 hfk_low hfk_high M_prev
    have hsum_le : 4.02 * ∑ j ∈ Finset.range k, a j ≤ 4.02 * ∑' i : ℕ, a i :=
      mul_le_mul_of_nonneg_left
        (ha_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ (ha_pos _).le) (by norm_num)
    have hfk_gt : 1 + 2 * a k < ∫ x, fk x ∂μ := by linarith [ha_lt_twenty k]
    have hfk_gt1 : 1 < ∫ x, fk x ∂μ := by linarith [ha_pos k]
    obtain ⟨Nk, Uk, Ek, hNk_gt, hUkm, hEkm, hUk_meas, hEk_lt, hOut_lt,
      hfnext_int, hfnext0, _, hdiff_upper, hdev⟩ :=
      exists_single_step_tower_perturbation hn hfk hfk0 (ha_pos k) (ha_lt_eighth k)
        (max M_prev (M k)) (hη_pos k)
    have hfnext_eq : (Set.univ \ Uk).indicator fk =
        fun x ↦ if x ∈ Uk then 0 else fk x := by
      ext x; split_ifs with hx
      · exact Set.indicator_of_notMem (fun hm ↦ ((Set.mem_sdiff x).mp hm).2 hx) fk
      · exact Set.indicator_of_mem ((Set.mem_sdiff x).mpr ⟨Set.mem_univ x, hx⟩) fk
    rw [hfnext_eq] at hfnext_int hfnext0 hdiff_upper hdev
    refine ⟨Nk, Uk, Ek, (le_max_right 1 _).trans_lt hNk_gt, hUkm, hEkm,
      hUk_meas, hEk_lt, hOut_lt, hfnext_int, hfnext0, ?_, ?_, hdev hfk_gt⟩
    · rw [Finset.sum_range_succ]
      have hfk_le2 : ∫ x, fk x ∂μ ≤ 2 := hfk_high.trans hf₀_high
      have ha_k_pos : 0 < a k := ha_pos k
      have hup := hdiff_upper hfk_gt1
      nlinarith
    · refine (integral_mono hfnext_int hfk fun x ↦ ?_).trans hfk_high
      dsimp only; split_ifs <;> [exact hfk0 x; exact le_rfl]
  -- Package the inductive sequence via Nat.rec on State
  let State (k : ℕ) := { p : (X → ℝ) × ℕ //
    Integrable p.1 μ ∧ (∀ x, 0 ≤ p.1 x) ∧
    (∫ x, f₀ x ∂μ - 4.02 * ∑ j ∈ Finset.range k, a j ≤ ∫ x, p.1 x ∂μ) ∧
    (∫ x, p.1 x ∂μ ≤ ∫ x, f₀ x ∂μ) }
  have hex_seq : ∃ (N : ℕ → ℕ) (U E : ℕ → Set X) (f_seq : ℕ → X → ℝ),
      (∀ k, M k < N k) ∧ (∀ k, N k < N (k + 1)) ∧
      (∀ k, MeasurableSet (U k)) ∧ (∀ k, MeasurableSet (E k)) ∧
      f_seq 0 = f₀ ∧
      (∀ k, f_seq (k + 1) = fun x ↦ if x ∈ U k then 0 else f_seq k x) ∧
      (∀ k, μ (U k) = ENNReal.ofReal (2 * a k)) ∧
      (∀ k, μ (E k) < ENNReal.ofReal (a k)) ∧
      (∀ k, μ (outerSetBoundary n (U k) (N k)) < ENNReal.ofReal (η_tail k)) ∧
      (∀ k, Integrable (f_seq k) μ) ∧ (∀ k x, 0 ≤ f_seq k x) ∧
      (∀ k, ∫ x, f₀ x ∂μ - 4.02 * ∑ j ∈ Finset.range k, a j ≤ ∫ x, f_seq k x ∂μ) ∧
      (∀ k, ∫ x, f_seq k x ∂μ ≤ ∫ x, f₀ x ∂μ) ∧
      (∀ k, ∀ x ∉ E k,
        (x ∈ U k → cubicErgodicAverage n (N k) (f_seq (k + 1)) x = 0) ∧
        (x ∉ U k → a k + a k / 2 <
          cubicErgodicAverage n (N k) (f_seq (k + 1)) x - ∫ y, f_seq (k + 1) y ∂μ)) := by
    let init : State 0 := ⟨(f₀, 0), hf₀, hf₀_nonneg, by simp, le_rfl⟩
    let StageProp (k : ℕ) (st : State k) (Nk : ℕ) (Uk Ek : Set X)
        (st' : State (k + 1)) : Prop :=
      max st.1.2 (M k) < Nk ∧ st'.1.2 = Nk ∧ MeasurableSet Uk ∧ MeasurableSet Ek ∧
      st'.1.1 = (fun x ↦ if x ∈ Uk then 0 else st.1.1 x) ∧
      μ Uk = ENNReal.ofReal (2 * a k) ∧ μ Ek < ENNReal.ofReal (a k) ∧
      μ (outerSetBoundary n Uk Nk) < ENNReal.ofReal (η_tail k) ∧
      ∀ x ∉ Ek, (x ∈ Uk → cubicErgodicAverage n Nk st'.1.1 x = 0) ∧
        (x ∉ Uk → a k + a k / 2 < cubicErgodicAverage n Nk st'.1.1 x - ∫ y, st'.1.1 y ∂μ)
    let nextFn : ∀ (k : ℕ) (st : State k),
        Σ' (Nk : ℕ) (Uk Ek : Set X) (st' : State (k + 1)),
          StageProp k st Nk Uk Ek st' := by
      intro k st
      obtain ⟨hfk, hfk0, hlow, hhigh⟩ := st.2
      have hex := hstep k st.1.1 hfk hfk0 hlow hhigh st.1.2
      obtain ⟨Nk, h1⟩ := Classical.indefiniteDescription _ hex
      obtain ⟨Uk, h2⟩ := Classical.indefiniteDescription _ h1
      obtain ⟨Ek, hNk_gt, hUkm, hEkm, hUk_meas, hEk_lt, hOut_lt,
        hfnext_int, hfnext0, hlow', hhigh', hdev⟩ := Classical.indefiniteDescription _ h2
      let fnext : X → ℝ := fun x ↦ if x ∈ Uk then 0 else st.1.1 x
      exact ⟨Nk, Uk, Ek, ⟨(fnext, Nk), hfnext_int, hfnext0, hlow', hhigh'⟩,
        hNk_gt, rfl, hUkm, hEkm, rfl, hUk_meas, hEk_lt, hOut_lt, hdev⟩
    let seq : ∀ k : ℕ, State k := Nat.rec init (fun k st ↦ (nextFn k st).2.2.2.1)
    let step := fun k : ℕ ↦ nextFn k (seq k)
    let hp := fun k : ℕ ↦ (step k).2.2.2.2
    have hseq_snd : ∀ k : ℕ, (seq (k + 1)).1.2 = (step k).1 := fun k ↦ (hp k).2.1
    refine ⟨fun k ↦ (step k).1, fun k ↦ (step k).2.1, fun k ↦ (step k).2.2.1,
      fun k ↦ (seq k).1.1,
      fun k ↦ (le_max_right _ _).trans_lt (hp k).1, fun k ↦ ?_,
      fun k ↦ (hp k).2.2.1, fun k ↦ (hp k).2.2.2.1, rfl,
      fun k ↦ (hp k).2.2.2.2.1, fun k ↦ (hp k).2.2.2.2.2.1,
      fun k ↦ (hp k).2.2.2.2.2.2.1, fun k ↦ (hp k).2.2.2.2.2.2.2.1,
      fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1,
      fun k ↦ (seq k).2.2.2.1, fun k ↦ (seq k).2.2.2.2,
      fun k ↦ (hp k).2.2.2.2.2.2.2.2⟩
    have hgt : max (step k).1 (M (k + 1)) < (step (k + 1)).1 := hseq_snd k ▸ (hp (k + 1)).1
    exact (le_max_left _ _).trans_lt hgt
  obtain ⟨N, U, E, f_seq, hN_gt, hN_succ, hUm, hEm, hf_seq_zero, hf_seq_succ,
    hUmeas, hElt, hOut_lt, hf_seq_int, hf_seq_0, hf_seq_low, hf_seq_high, hdev⟩ := hex_seq
  have hseq_eq : ∀ (k : ℕ) (x : X),
      f_seq k x = if x ∈ ⋃ j ∈ Finset.range k, U j then 0 else f₀ x := by
    intro k
    induction k with
    | zero => intro x; simp [hf_seq_zero]
    | succ k ih =>
      intro x; rw [hf_seq_succ k]; dsimp only
      rw [ih x, Finset.range_add_one]
      by_cases hxU : x ∈ U k <;> simp [hxU]
  let U_all : Set X := ⋃ i : ℕ, U i
  have hU_all_m : MeasurableSet U_all := MeasurableSet.iUnion hUm
  let f : X → ℝ := fun x ↦ if x ∈ U_all then 0 else f₀ x
  have hf_eq : f = (Set.univ \ U_all).indicator f₀ := by
    ext x; by_cases hxU : x ∈ U_all <;> simp [f, hxU]
  have hf_int : Integrable f μ := hf_eq ▸ hf₀.indicator (MeasurableSet.univ.diff hU_all_m)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp [f]; split_ifs <;> [exact le_rfl; exact hf₀_nonneg x]
  have hInt_U_all_lt : ∫ x in U_all, f₀ x ∂μ < 4.03 * ∑' i : ℕ, a i := by
    have hseq_diff : ∀ k : ℕ, ∫ x, f₀ x ∂μ - ∫ x, f_seq k x ∂μ =
        ∫ x in ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ := by
      intro k
      have hmS : MeasurableSet (Set.univ \ ⋃ j ∈ Finset.range k, U j) :=
        MeasurableSet.univ.diff (Finset.measurableSet_biUnion _ fun j _ ↦ hUm j)
      have h1 : ∫ x, f_seq k x ∂μ = ∫ x in Set.univ \ ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ := by
        have heq : f_seq k = (Set.univ \ ⋃ j ∈ Finset.range k, U j).indicator f₀ := by
          ext x; rw [hseq_eq k x]; split_ifs with hx
          · exact (Set.indicator_of_notMem (fun hm ↦ ((Set.mem_sdiff x).mp hm).2 hx) f₀).symm
          · exact (Set.indicator_of_mem ((Set.mem_sdiff x).mpr ⟨Set.mem_univ x, hx⟩) f₀).symm
        rw [heq, integral_indicator hmS]
      have h2 := setIntegral_union disjoint_sdiff_right hmS hf₀.integrableOn hf₀.integrableOn
      rw [Set.union_sdiff_cancel (Set.subset_univ _), setIntegral_univ] at h2
      linarith
    have hpart_le : ∀ k : ℕ, ∫ x in ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ ≤
        4.02 * ∑ j ∈ Finset.range k, a j := fun k ↦ by linarith [hf_seq_low k, hseq_diff k]
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x in ⋃ j ∈ Finset.range k, U j, f₀ x ∂μ)
        atTop (𝓝 (∫ x in U_all, f₀ x ∂μ)) := by
      have hunion_eq : U_all = ⋃ k : ℕ, ⋃ j ∈ Finset.range k, U j := by
        ext x; simp only [U_all, mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩, fun ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩⟩
      rw [hunion_eq]
      exact tendsto_setIntegral_of_monotone
        (fun k ↦ Finset.measurableSet_biUnion _ fun j _ ↦ hUm j)
        (fun _ _ hkm ↦ Set.biUnion_mono (Finset.range_mono hkm) fun _ _ ↦ Subset.rfl)
        hf₀.integrableOn
    have hle_tsum : ∫ x in U_all, f₀ x ∂μ ≤ 4.02 * ∑' i : ℕ, a i :=
      le_of_tendsto' hlim_int fun k ↦ (hpart_le k).trans
        (mul_le_mul_of_nonneg_left (ha_sum.sum_le_tsum _ fun _ _ ↦ (ha_pos _).le) (by norm_num))
    have htsum_pos : 0 < ∑' i : ℕ, a i :=
      (ha_pos 0).trans_le (ha_sum.le_tsum 0 fun _ _ ↦ (ha_pos _).le)
    linarith
  have hnorm_lt : ∫ x, |f₀ x - f x| ∂μ < 4.03 * ∑' i : ℕ, a i := by
    have heq : (fun x ↦ |f₀ x - f x|) = U_all.indicator f₀ := by
      ext x; dsimp [f]; split_ifs with hxU
      · rw [sub_zero, abs_of_nonneg (hf₀_nonneg x), Set.indicator_of_mem hxU]
      · rw [sub_self, abs_zero, Set.indicator_of_notMem hxU]
    rw [heq, integral_indicator hU_all_m]
    exact hInt_U_all_lt
  refine ⟨N, f, hN_gt, hf_int, hf_nonneg, hnorm_lt, fun k ↦ ?_⟩
  -- Establish the tail bound for stage k (`aa25arx.tex:119–123`)
  have hN_mono : ∀ {j m : ℕ}, j ≤ m → N j ≤ N m := by
    intro j m hjm
    induction hjm with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hN_succ m).le
  let tailEx : ℕ → Set X := fun i ↦
    U (k + 1 + i) ∪ outerSetBoundary n (U (k + 1 + i)) (N k)
  let Bad : Set X := E k ∪ ⋃ i : ℕ, tailEx i
  have hBad_m : MeasurableSet Bad := (hEm k).union
    (MeasurableSet.iUnion fun i ↦ (hUm _).union (measurableSet_outerSetBoundary (hUm _)))
  have hBad_lt : μ Bad < ENNReal.ofReal (2 * ∑' i : ℕ, a (k + i)) := by
    have htail_bound : ∀ i : ℕ,
        μ (tailEx i) ≤ ENNReal.ofReal (2 * a (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * a k) := by
      intro i
      have hout_sub : outerSetBoundary n (U (k + 1 + i)) (N k) ⊆
          outerSetBoundary n (U (k + 1 + i)) (N (k + 1 + i)) :=
        outerSetBoundary_mono (hN_mono (by omega)) _
      have hη_bound : η_tail (k + 1 + i) ≤ (1 / 2 : ℝ) ^ (i + 2) * a k :=
        mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (prefixMin_le (by omega)) (prefixMin_pos ha_pos _).le (by positivity)
      calc μ (tailEx i)
        _ ≤ μ (U (k + 1 + i)) +
              μ (outerSetBoundary n (U (k + 1 + i)) (N k)) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * a (k + 1 + i)) + ENNReal.ofReal (η_tail (k + 1 + i)) := by
            rw [hUmeas (k + 1 + i)]
            exact add_le_add_right ((measure_mono hout_sub).trans (hOut_lt (k + 1 + i)).le) _
        _ ≤ ENNReal.ofReal (2 * a (k + 1 + i)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 2) * a k) :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hη_bound) _
        _ = ENNReal.ofReal (2 * a (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * a k) :=
            (ENNReal.ofReal_add (by positivity [ha_pos (k + 1 + i)])
              (by positivity [ha_pos k])).symm
    have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum1 : Summable (fun i : ℕ ↦ 2 * a (k + 1 + i)) :=
      (ha_sum.comp_injective (add_right_injective (k + 1))).mul_left 2
    have hsum2 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 2) * a k) :=
      (hgeom.mul_left (a k / 4)).congr fun i ↦ by rw [pow_add (1 / 2 : ℝ) i 2]; ring
    have htsum_tail_eq :
        ∑' i : ℕ, ENNReal.ofReal (2 * a (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * a k) =
        ENNReal.ofReal (2 * ∑' i : ℕ, a (k + 1 + i) + a k / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity [ha_pos (k + 1 + i), ha_pos k])
        (hsum1.add hsum2), hsum1.tsum_add hsum2, tsum_mul_left]
      congr 1
      have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 2) * a k) =
          fun i : ℕ ↦ (a k / 4) * (1 / 2 : ℝ) ^ i := by
        ext i; rw [pow_add (1 / 2 : ℝ) i 2]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have htsum_shift : ∑' i : ℕ, a (k + i) = a k + ∑' i : ℕ, a (k + 1 + i) := by
      have hs : Summable (fun i : ℕ ↦ a (k + i)) := ha_sum.comp_injective (add_right_injective k)
      rw [hs.tsum_eq_zero_add, add_zero]
      exact congrArg (a k + ·) (tsum_congr fun i ↦ by congr 1; omega)
    have htsum_lhs_ne_top : ∑' i : ℕ, μ (tailEx i) ≠ ⊤ :=
      ne_top_of_le_ne_top (htsum_tail_eq ▸ ENNReal.ofReal_ne_top) (tsum_le_tsum htail_bound)
    calc μ Bad
      _ ≤ μ (E k) + μ (⋃ i : ℕ, tailEx i) := measure_union_le _ _
      _ ≤ μ (E k) + ∑' i : ℕ, μ (tailEx i) := add_le_add_right (measure_iUnion_le tailEx) _
      _ < ENNReal.ofReal (a k) +
            ∑' i : ℕ, ENNReal.ofReal (2 * a (k + 1 + i) + (1 / 2 : ℝ) ^ (i + 2) * a k) :=
          ENNReal.add_lt_add_of_lt_of_le htsum_lhs_ne_top (hElt k) (tsum_le_tsum htail_bound)
      _ = ENNReal.ofReal (a k + (2 * ∑' i : ℕ, a (k + 1 + i) + a k / 2)) := by
          rw [htsum_tail_eq, ← ENNReal.ofReal_add (ha_pos k).le
            (add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ (ha_pos _).le))
              (div_nonneg (ha_pos k).le (by norm_num)))]
      _ ≤ ENNReal.ofReal (2 * ∑' i : ℕ, a (k + i)) :=
          ENNReal.ofReal_le_ofReal (by rw [htsum_shift]; linarith [ha_pos k])
  have hsub_good : Set.univ \ Bad ⊆
      {x : X | a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|} := by
    intro x hx
    have hxEk : x ∉ E k := fun h1 ↦ hx.2 (Or.inl h1)
    have hxtail : ∀ i : ℕ, x ∉ tailEx i := fun i h1 ↦ hx.2 (Or.inr (mem_iUnion.mpr ⟨i, h1⟩))
    have havg_eq : cubicErgodicAverage n (N k) f x =
        cubicErgodicAverage n (N k) (f_seq (k + 1)) x := by
      simp only [cubicErgodicAverage_apply]
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [hseq_eq (k + 1) (z +ᵥ x)]
      dsimp [f]
      split_ifs with hx1 hx2 hx2
      · rfl
      · exfalso
        obtain ⟨m, hm⟩ := mem_iUnion.mp hx1
        rcases Nat.lt_or_ge m (k + 1) with hmlt | hmge
        · exact hx2 (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmlt, hm⟩)
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmge
          have hout_mem : x ∈ outerSetBoundary n (U (k + 1 + i)) (N k) := by
            rw [mem_outerSetBoundary_iff]
            exact ⟨fun h1 ↦ hxtail i (Or.inl h1), z, hz, hm⟩
          exact hxtail i (Or.inr hout_mem)
      · exfalso; rcases mem_iUnion₂.mp hx2 with ⟨j, _, hj⟩; exact hx1 (mem_iUnion.mpr ⟨j, hj⟩)
      · rfl
    have hInt_f_le : ∫ y, f y ∂μ ≤ ∫ y, f_seq (k + 1) y ∂μ := by
      refine integral_mono hf_int (hf_seq_int (k + 1)) fun y ↦ ?_
      rw [hseq_eq (k + 1) y]; dsimp [f]
      split_ifs with hy1 hy2 hy2
      · exact le_rfl
      · exact hf₀_nonneg y
      · exfalso; rcases mem_iUnion₂.mp hy2 with ⟨j, _, hj⟩; exact hy1 (mem_iUnion.mpr ⟨j, hj⟩)
      · exact le_rfl
    rw [Set.mem_ofPred_eq, havg_eq]
    by_cases hxUk : x ∈ U k
    · have havg0 : cubicErgodicAverage n (N k) (f_seq (k + 1)) x = 0 :=
        (hdev k x hxEk).1 hxUk
      rw [havg0, zero_sub, abs_neg]
      have hInt_f_eq : ∫ y, f y ∂μ = ∫ y, f₀ y ∂μ - ∫ y in U_all, f₀ y ∂μ := by
        rw [hf_eq, integral_indicator (MeasurableSet.univ.diff hU_all_m)]
        have h2 := setIntegral_union disjoint_sdiff_right (MeasurableSet.univ.diff hU_all_m)
          hf₀.integrableOn hf₀.integrableOn
        rw [Set.union_sdiff_cancel (Set.subset_univ _), setIntegral_univ] at h2
        linarith
      have hInt_f_gt : 1 < ∫ y, f y ∂μ := by linarith
      have hak_lt1 : a k < 1 := (ha_lt_eighth k).trans (by norm_num)
      rw [abs_of_pos ((zero_lt_one).trans hInt_f_gt)]
      linarith
    · have hdiff_gt := (hdev k x hxEk).2 hxUk
      have hak_pos : 0 < a k := ha_pos k
      exact (by linarith : a k < cubicErgodicAverage n (N k) (f_seq (k +
        1)) x - ∫ y, f y ∂μ).trans_le
        (le_abs_self _)
  have htsum_k_le1 : 2 * ∑' i : ℕ, a (k + i) ≤ 1 := by
    have hs : Summable (fun i : ℕ ↦ a (k + i)) := ha_sum.comp_injective (add_right_injective k)
    have hle : ∑' i : ℕ, a (k + i) ≤ ∑' i : ℕ, a i :=
      hs.tsum_le_tsum_of_inj (fun i ↦ k + i) (add_right_injective k)
        (fun j _ ↦ (ha_pos j).le) (fun _ ↦ le_rfl) ha_sum
    linarith
  have htsum_k_nonneg : 0 ≤ 2 * ∑' i : ℕ, a (k + i) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ (ha_pos _).le)
  have hcompl_Bad : ENNReal.ofReal (1 - 2 * ∑' i : ℕ, a (k + i)) < μ (Set.univ \ Bad) := by
    have h1 : μ Bad + μ (Set.univ \ Bad) = 1 := by
      have h2 := measure_sdiff_add_inter (μ := μ) Set.univ hBad_m
      rwa [Set.univ_inter, measure_univ, add_comm] at h2
    have hle1 : ENNReal.ofReal (2 * ∑' i : ℕ, a (k + i)) ≤ 1 :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal htsum_k_le1
    rw [ENNReal.ofReal_sub 1 htsum_k_nonneg, ENNReal.ofReal_one]
    refine ENNReal.sub_lt_of_lt_add hle1 ?_
    rw [add_comm, ← h1]
    exact ENNReal.add_lt_add_right (measure_ne_top μ (Set.univ \ Bad)) hBad_lt
  exact hcompl_Bad.trans_le (measure_mono hsub_good)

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
          simp only [a', Finset.mem_range.mp hi, ↓reduceIte]
          exact min_le_right _ _
    _ ≤ ∑' i : ℕ, ((δ / 4) * (1 / 2 : ℝ) ^ i) :=
        (hgeom.mul_left (δ / 4)).sum_le_tsum _ fun _ _ ↦ by positivity
    _ = δ / 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have htail : ∑' i : ℕ, a' (i + K₀) = ∑' i : ℕ, c * a (K₀ + i) := by
    congr 1; ext i; dsimp [a']
    split_ifs <;> [omega; rw [Nat.add_comm i K₀]]
  linarith [hK₀ K₀ le_rfl]

private lemma tendsto_cubicErgodicAverage_rescaled {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a a' : ℕ → ℝ} {c s : ℝ} (hs : 0 < s) (hcs : s * c = 1) (ha'_sum : Summable a') {K₀ : ℕ}
    (ha'_eq : ∀ k, K₀ ≤ k → a' k = c * a k) {N : ℕ → ℕ} {f' : X → ℝ}
    (htail_good : ∀ k : ℕ, ENNReal.ofReal (1 - 2 * ∑' i : ℕ, a' (k + i)) <
      μ {x : X | a' k < |cubicErgodicAverage n (N k) f' x - ∫ y, f' y ∂μ|}) :
    Tendsto (fun k : ℕ ↦ μ {x : X | a k <
      |cubicErgodicAverage n (N k) (fun y ↦ s * f' y) x - ∫ y, s * f' y ∂μ|})
      atTop (𝓝 1) := by
  have hlim_low : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 2 * ∑' i : ℕ, a' (k + i)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 2 * ∑' i : ℕ, a' (k + i)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tsum_shift_tendsto_zero ha'_sum).const_mul 2)
    simpa [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ prob_le_one)
  filter_upwards [eventually_ge_atTop K₀] with k hk
  refine (htail_good k).le.trans (measure_mono fun x hx ↦ ?_)
  rw [Set.mem_ofPred_eq] at hx ⊢
  rw [ha'_eq k hk] at hx
  have havg : cubicErgodicAverage n (N k) (fun y ↦ s * f' y) x - ∫ y, s * f' y ∂μ =
      s * (cubicErgodicAverage n (N k) f' x - ∫ y, f' y ∂μ) := by
    rw [cubicErgodicAverage_smul, integral_const_mul, mul_sub]
  rw [havg, abs_mul, abs_of_pos hs]
  calc a k = s * (c * a k) := by rw [← mul_assoc, hcs, one_mul]
    _ < s * |cubicErgodicAverage n (N k) f' x - ∫ y, f' y ∂μ| :=
        mul_lt_mul_of_pos_left hx hs

/-- **Theorem 1 (`aa25arx.tex:45–47, 127–128`)**: Given an ergodic measure-preserving
$\mathbb{Z}^n$-action ($n \ge 1$) on a countably separated atomless probability space $(X, \mu)$
(with no essential freeness assumption), any summable sequence $a_k > 0$, any nonnegative
$f_0 \in L^1(X, \mu)$, any $\varepsilon > 0$, and any sequence $M_k$, there exist $N_k > M_k$ and
nonnegative $f \in L^1(X, \mu)$ with $\int_X |f_0 - f| \, d\mu < \varepsilon$ such that
$$\mu\left(\left\{x \in X : a_k < \left|A(x, N_k, f) - \int_X f \, d\mu\right|\right\}\right) \to 1
\quad (k \to \infty).$$ -/
theorem exists_slowConvergence_cubicErgodicAverage {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, |f₀ x - f x| ∂μ < ε ∧
      Tendsto (fun k : ℕ ↦
        μ {x : X | a k < |cubicErgodicAverage n (N k) f x - ∫ y, f y ∂μ|}) atTop (𝓝 1) := by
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
    let δ₀ : ℝ := min (1 / 20 : ℝ) (lam * ε / 5)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
    obtain ⟨K₀, a', ha'_pos, ha'_sum, ha'_tsum_lt, ha'_eq⟩ :=
      exists_rescaled_summable_bound ha_pos ha_sum hlam_pos hδ₀_pos
    obtain ⟨N, f', hN_gt, hf'_int, hf'_nonneg, hnorm_f', htail_good⟩ :=
      exists_slowConvergence_normalized hn hf₀' hf₀'_nonneg (by linarith) (by linarith)
        ha'_pos ha'_sum (ha'_tsum_lt.trans_le (min_le_left _ _)) M
    let f : X → ℝ := fun x ↦ lam⁻¹ * f' x
    have hnorm_lt : ∫ x, |f₀ x - f x| ∂μ < ε := by
      have heq : (fun x ↦ |f₀ x - f x|) = fun x ↦ lam⁻¹ * |f₀' x - f' x| := by
        ext x; dsimp [f, f₀']
        have h1 : f₀ x - lam⁻¹ * f' x = lam⁻¹ * (lam * f₀ x - f' x) := by
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
        rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
      rw [heq, integral_const_mul]
      have h1 : (∑' i : ℕ, a' i) * 5 < lam * ε :=
        (lt_div_iff₀ (by norm_num)).mp (ha'_tsum_lt.trans_le (min_le_right _ _))
      have hnn : 0 ≤ ∑' i : ℕ, a' i := tsum_nonneg fun _ ↦ (ha'_pos _).le
      calc lam⁻¹ * ∫ x, |f₀' x - f' x| ∂μ
        _ ≤ lam⁻¹ * (4.03 * ∑' i : ℕ, a' i) :=
            mul_le_mul_of_nonneg_left hnorm_f'.le (inv_nonneg.mpr hlam_pos.le)
        _ < lam⁻¹ * (lam * ε) :=
            mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hlam_pos)
        _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    exact ⟨N, f, hN_gt, hf'_int.const_mul lam⁻¹,
      fun x ↦ mul_nonneg (inv_nonneg.mpr hlam_pos.le) (hf'_nonneg x), hnorm_lt,
      tendsto_cubicErgodicAverage_rescaled (inv_pos.mpr hlam_pos) (inv_mul_cancel₀ hlam_pos.ne')
        ha'_sum ha'_eq htail_good⟩
  · have hI₀_eq : I₀ = 0 := le_antisymm (not_lt.mp hI₀_pos) hI₀_nonneg
    have hf₀_ae : f₀ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf₀_nonneg hf₀).mp hI₀_eq
    let c₀ : ℝ := min (1 / 2 : ℝ) (ε / 4)
    have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
    let f₀' : X → ℝ := fun _ ↦ 5 / 3
    have hf₀' : Integrable f₀' μ := integrable_const (5 / 3)
    have hf₀'_nonneg : ∀ x, 0 ≤ f₀' x := fun _ ↦ by norm_num
    have hInt_f₀' : ∫ x, f₀' x ∂μ = 5 / 3 := by simp [f₀']
    obtain ⟨K₀, a', ha'_pos, ha'_sum, ha'_tsum_lt, ha'_eq⟩ :=
      exists_rescaled_summable_bound ha_pos ha_sum (inv_pos.mpr hc₀_pos)
        (by norm_num : (0 : ℝ) < 1 / 20)
    obtain ⟨N, f', hN_gt, hf'_int, hf'_nonneg, hnorm_f', htail_good⟩ :=
      exists_slowConvergence_normalized hn hf₀' hf₀'_nonneg (by linarith) (by linarith)
        ha'_pos ha'_sum ha'_tsum_lt M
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
      have hle4 : 4.03 * ∑' i : ℕ, a' i ≤ 4.03 * (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left ha'_tsum_lt.le (by norm_num)
      linarith [hInt_f₀', hnorm_f', hle4, show (4.03 : ℝ) * (1 / 20 : ℝ) < 1 / 3 by norm_num]
    have hnorm_lt : ∫ x, |f₀ x - f x| ∂μ < ε := by
      have hae_eq : (fun x ↦ |f₀ x - f x|) =ᵐ[μ] f := by
        filter_upwards [hf₀_ae] with x hx
        rw [hx, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hf_nonneg x)]
      rw [integral_congr_ae hae_eq]
      dsimp [f]; rw [integral_const_mul]
      have hc₀_le : c₀ ≤ ε / 4 := min_le_right _ _
      have hInt_nonneg : 0 ≤ ∫ x, f' x ∂μ := integral_nonneg hf'_nonneg
      nlinarith
    exact ⟨N, f, hN_gt, hf'_int.const_mul c₀, hf_nonneg, hnorm_lt,
      tendsto_cubicErgodicAverage_rescaled hc₀_pos (mul_inv_cancel₀ hc₀_pos.ne')
        ha'_sum ha'_eq htail_good⟩

end

end Papers.arxiv_2508_00463
