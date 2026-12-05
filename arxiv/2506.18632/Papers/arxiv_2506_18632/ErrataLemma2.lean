module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.MarkovMinMax

/-!
# Counterexamples for Lemma 2 (`ERRATA #2`)

This module formalizes two compiling counterexamples demonstrating why Lemma 2 (`\label{LemMinMax}`,
`Ergodicity.tex:350-403`) requires genuine `ℤ`-translation invariance of the transition kernel
and why the waiting-time walk `(ĵ_t, f̂_t)` in the paper's proof need not admit a finite limit
`R̂ = lim_{t → ∞} E[Ĵ_t]` without irreducibility/aperiodicity. Standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2506_18632.errataLiteralStep`, `errataLiteralKernel`, `errataLiteralInit`:
  deterministic Markov chain on `ℤ × Fin 2` whose step in `F` depends on `j_t`.
* `Papers.arxiv_2506_18632.errata_lemMinMax_literal_counterexample`: proof that the chain on
  `ℤ × Fin 2` satisfies all literal hypotheses of Lemma 2 with `R = -2`, while the right-hand side
  at `t = 0` equals `1 / 2 > -2`.
* `Papers.arxiv_2506_18632.errataHatDelta`, `errataHatStep`, `errataHatInit`,
  `paperWaitingWalk`: `ℤ`-translation-invariant periodic walk on `ℤ × Fin 4` and the waiting-time
  walk from `Ergodicity.tex:364-369`.
* `Papers.arxiv_2506_18632.errata_lemMinMax_proof_hatR_diverges`: proof that `E[J_t] = 0` for all
  `t` (`R = 0`), while `E[Ĵ_t] = (-1)^t / 2` so `lim_{t → ∞} E[Ĵ_t]` does not exist.
-/

public section

namespace Papers.arxiv_2506_18632

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

section ErrataTwoCounterexamples

private lemma markovChainLaw_dirac_deterministic {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (step : α → α) (x₀ : α) :
    markovChainLaw (Measure.dirac x₀) (Kernel.ofPMF fun x ↦ PMF.pure (step x)) =
      Measure.dirac (fun n ↦ step^[n] x₀) := by
  let κ : Kernel α α := Kernel.ofPMF fun x ↦ PMF.pure (step x)
  refine (Measure.eq_markovChainLaw (Measure.dirac x₀) κ ?_ ?_).symm
  · ext s hs
    rw [Measure.map_apply (measurable_pi_apply 0) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hs.preimage (measurable_pi_apply 0))]
    rfl
  · intro n
    have hpre_meas : Measurable fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.1 :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hpair_meas : Measurable (fun x : ℕ → α ↦ (fun i : Fin (n + 1) ↦ x i.1, x (n + 1))) :=
      hpre_meas.prodMk (measurable_pi_apply (n + 1))
    have hmap1 : Measure.map (fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.1)
        (Measure.dirac (fun k ↦ step^[k] x₀)) =
        Measure.dirac (fun i : Fin (n + 1) ↦ step^[i.1] x₀) := by
      ext t ht
      rw [Measure.map_apply hpre_meas ht, Measure.dirac_apply' _ ht,
        Measure.dirac_apply' _ (ht.preimage hpre_meas)]
      rfl
    have hmap2 : Measure.map (fun x : ℕ → α ↦ (fun i : Fin (n + 1) ↦ x i.1, x (n + 1)))
        (Measure.dirac (fun k ↦ step^[k] x₀)) =
        Measure.dirac (fun i : Fin (n + 1) ↦ step^[i.1] x₀, step^[n + 1] x₀) := by
      ext t ht
      rw [Measure.map_apply hpair_meas ht, Measure.dirac_apply' _ ht,
        Measure.dirac_apply' _ (ht.preimage hpair_meas)]
      rfl
    rw [hmap1, hmap2]
    ext s hs
    rw [Measure.dirac_compProd_apply hs, Kernel.comap_apply, Kernel.ofPMF_apply, PMF.toMeasure_pure,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
    simp only [Fin.val_last, Set.indicator, Set.mem_preimage, Pi.one_apply]
    rw [Function.iterate_succ_apply']
    rfl

private lemma markovChainLaw_half_mix {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (a b : α) :
    markovChainLaw ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) κ =
      (1 / 2 : ℝ≥0∞) • markovChainLaw (Measure.dirac a) κ +
        (1 / 2 : ℝ≥0∞) • markovChainLaw (Measure.dirac b) κ := by
  let ν : Measure α := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  rw [Measure.markovChainLaw_eq_comp, Measure.comp_add, Measure.comp_smul,
    Measure.comp_smul, ← Measure.markovChainLaw_eq_comp, ← Measure.markovChainLaw_eq_comp]

private lemma integral_half_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) {f : α → ℝ} (_hf : Measurable f) :
    ∫ z, f z ∂((1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y) =
      (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
  have hint_x : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (f := f) (a := x) eNorm_lt_top).smul_measure (by simp)
  have hint_y : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac y) :=
    (integrable_dirac (f := f) (a := y) eNorm_lt_top).smul_measure (by simp)
  rw [integral_add_measure hint_x hint_y, integral_smul_measure, integral_smul_measure,
    integral_dirac f x, integral_dirac f y]
  simp

private lemma setIntegral_half_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hf : Measurable f) :
    ∫ z in s, f z ∂((1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y) =
      s.indicator (fun z ↦ (1 / 2 : ℝ) * f z) x +
        s.indicator (fun z ↦ (1 / 2 : ℝ) * f z) y := by
  rw [← integral_indicator hs, integral_half_dirac x y (hf.indicator hs)]
  simp [Set.indicator]

private lemma measureReal_half_dirac {α : Type*} [MeasurableSpace α]
    (x y : α) {s : Set α} (hs : MeasurableSet s) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y).real s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) x + s.indicator (fun _ ↦ (1 / 2 : ℝ)) y := by
  classical
  rw [Measure.real_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy, ENNReal.toReal_add]

/-- Deterministic step function for the `ERRATA #2` literal-hypothesis counterexample. -/
def errataLiteralStep : ℤ × Fin 2 → ℤ × Fin 2
  | (k, 0) => (k - 2, if k = 0 then 1 else 0)
  | (k, 1) => (k + 3, 0)

/-- Transition kernel for the `ERRATA #2` literal-hypothesis counterexample. -/
noncomputable def errataLiteralKernel : Kernel (ℤ × Fin 2) (ℤ × Fin 2) :=
  Kernel.ofPMF fun p ↦ PMF.pure (errataLiteralStep p)

instance : IsMarkovKernel errataLiteralKernel := by
  dsimp only [errataLiteralKernel]; infer_instance

/-- Initial distribution putting mass `1/2` at `(0, 0)` and `1/2` at `(0, 1)`. -/
noncomputable def errataLiteralInit : Measure (ℤ × Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0, (0 : Fin 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0, (1 : Fin 2))

instance : IsProbabilityMeasure errataLiteralInit := by
  refine ⟨?_⟩
  simp only [errataLiteralInit, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma errataLiteralStep_iter_zero (t : ℕ) :
    errataLiteralStep^[t] (0, (0 : Fin 2)) =
      match t with | 0 => (0, 0) | 1 => (-2, 1) | n + 2 => (1 - 2 * (n : ℤ), 0) := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, errataLiteralStep]
      have hne : (1 - 2 * (m : ℤ)) ≠ 0 := by omega
      simp [hne]; omega

private lemma errataLiteralStep_iter_one (t : ℕ) :
    errataLiteralStep^[t] (0, (1 : Fin 2)) =
      match t with | 0 => (0, 1) | n + 1 => (3 - 2 * (n : ℤ), 0) := by
  match t with
  | 0 => rfl
  | n + 1 =>
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, errataLiteralStep]
      have hne : (3 - 2 * (m : ℤ)) ≠ 0 := by omega
      simp [hne]; omega

/-- **ERRATA #2 counterexample 1 (missing `j_t`-independence in Lemma 2)**:
The homogeneous Markov chain `markovChainLaw errataLiteralInit errataLiteralKernel` on `ℤ × Fin 2`
satisfies all literal hypotheses of Lemma 2 (`\label{LemMinMax}`, `Ergodicity.tex:350-355`),
namely `E[J_t | f_t = f, j_t = k] = E[j_1 | f_0 = f, j_0 = 0]` for all `f, k, t` and
`R = lim_{t → ∞} E[J_t] = -2` exists and is finite; yet at `t = 0` the right-hand side of
`(eq:rightminmax)` equals `1 / 2 > -2 = R`. -/
theorem errata_lemMinMax_literal_counterexample :
    let P := markovChainLaw errataLiteralInit errataLiteralKernel
    let J : ℕ → (ℕ → ℤ × Fin 2) → ℝ := fun t ω ↦ ((ω (t + 1)).1 - (ω t).1 : ℝ)
    (∀ (f : Fin 2) (k : ℤ),
      ∫ ω, ((ω 1).1 - (ω 0).1 : ℝ)
          ∂(markovChainLaw (Measure.dirac (k, f)) errataLiteralKernel) =
        ∫ ω, ((ω 1).1 - (ω 0).1 : ℝ)
          ∂(markovChainLaw (Measure.dirac (0, f)) errataLiteralKernel)) ∧
    (∀ (f : Fin 2) (k : ℤ) (t : ℕ),
      P {ω | (ω t).2 = f ∧ (ω t).1 = k} ≠ 0 →
      (P.real {ω | (ω t).2 = f ∧ (ω t).1 = k})⁻¹ *
          ∫ ω in {ω | (ω t).2 = f ∧ (ω t).1 = k}, J t ω ∂P =
        ∫ ω, ((ω 1).1 - (ω 0).1 : ℝ)
          ∂(markovChainLaw (Measure.dirac (0, f)) errataLiteralKernel)) ∧
    Tendsto (fun t ↦ ∫ ω, J t ω ∂P) atTop (𝓝 (-2 : ℝ)) ∧
    (Finset.univ.inf' Finset.univ_nonempty fun f : Fin 2 ↦
      max ((P.real {ω | (ω 0).2 = f})⁻¹ * ∫ ω in {ω | (ω 0).2 = f}, J 0 ω ∂P)
        (((P.real {ω | (ω 0).2 = f})⁻¹ *
          ∫ ω in {ω | (ω 0).2 = f}, (J 0 ω + J 1 ω) ∂P) / 2)) = (1 / 2 : ℝ) ∧
    (-2 : ℝ) < (1 / 2 : ℝ) := by
  intro P J
  have hlaw_dirac : ∀ p : ℤ × Fin 2,
      markovChainLaw (Measure.dirac p) errataLiteralKernel =
        Measure.dirac (fun n ↦ errataLiteralStep^[n] p) :=
    markovChainLaw_dirac_deterministic errataLiteralStep
  have hlaw_P : P = (1 / 2 : ℝ≥0∞) • Measure.dirac (fun n ↦ errataLiteralStep^[n] (0, 0)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun n ↦ errataLiteralStep^[n] (0, 1)) := by
    dsimp only [P, errataLiteralInit]; rw [markovChainLaw_half_mix, hlaw_dirac, hlaw_dirac]
  have hstep_val : ∀ (q : ℤ × Fin 2),
      ((errataLiteralStep q).1 : ℝ) - (q.1 : ℝ) = if q.2 = 0 then -2 else 3 := fun (k, f) ↦ by
    fin_cases f <;> simp [errataLiteralStep]
  have hJ_meas : ∀ t, Measurable (J t) := fun t ↦
    ((measurable_of_countable _).comp (measurable_fst.comp (measurable_pi_apply (t + 1)))).sub
      ((measurable_of_countable _).comp (measurable_fst.comp (measurable_pi_apply t)))
  have h0_eq : ∀ (f : Fin 2) (k : ℤ),
      ∫ ω, ((ω 1).1 - (ω 0).1 : ℝ)
          ∂(markovChainLaw (Measure.dirac (k, f)) errataLiteralKernel) =
        if f = 0 then -2 else 3 := fun f k ↦ by
    rw [hlaw_dirac, integral_dirac _ (fun n ↦ errataLiteralStep^[n] (k, f))]
    simpa using hstep_val (k, f)
  refine ⟨fun f k ↦ by rw [h0_eq f k, h0_eq f 0], ?_, ?_, ?_, by norm_num⟩
  · intro f k t hne
    let S : Set (ℕ → ℤ × Fin 2) := {ω | (ω t).2 = f ∧ (ω t).1 = k}
    have hS : MeasurableSet S :=
      (measurableSet_preimage (measurable_snd.comp (measurable_pi_apply t))
        (measurableSet_singleton f)).inter
        (measurableSet_preimage (measurable_fst.comp (measurable_pi_apply t))
          (measurableSet_singleton k))
    rw [hlaw_P, setIntegral_half_dirac _ _ hS (hJ_meas t), measureReal_half_dirac _ _ hS, h0_eq f 0]
    set p0 : ℕ → ℤ × Fin 2 := fun n ↦ errataLiteralStep^[n] (0, (0 : Fin 2))
    set p1 : ℕ → ℤ × Fin 2 := fun n ↦ errataLiteralStep^[n] (0, (1 : Fin 2))
    have hJ0 : p0 ∈ S → J t p0 = if f = 0 then -2 else 3 := fun hp0 ↦ by
      have := hp0.1; dsimp only [J, p0]; rw [Function.iterate_succ_apply', hstep_val, this]
    have hJ1 : p1 ∈ S → J t p1 = if f = 0 then -2 else 3 := fun hp1 ↦ by
      have := hp1.1; dsimp only [J, p1]; rw [Function.iterate_succ_apply', hstep_val, this]
    have hP_pos :
        S.indicator (fun _ ↦ (1 / 2 : ℝ)) p0 + S.indicator (fun _ ↦ (1 / 2 : ℝ)) p1 ≠ 0 :=
      fun h0 ↦ hne ((measureReal_eq_zero_iff (h := measure_ne_top P S)).mp
        (by rw [hlaw_P, measureReal_half_dirac _ _ hS]; exact h0))
    by_cases hp0 : p0 ∈ S <;> by_cases hp1 : p1 ∈ S
    · simp only [Set.indicator_of_mem hp0, Set.indicator_of_mem hp1, hJ0 hp0, hJ1 hp1]
      fin_cases f <;> norm_num
    · simp only [Set.indicator_of_mem hp0, Set.indicator_of_notMem hp1, hJ0 hp0, add_zero]
      fin_cases f <;> norm_num
    · simp only [Set.indicator_of_notMem hp0, Set.indicator_of_mem hp1, hJ1 hp1, zero_add]
      fin_cases f <;> norm_num
    · simp only [Set.indicator_of_notMem hp0, Set.indicator_of_notMem hp1, add_zero] at hP_pos
      exact absurd rfl hP_pos
  · refine tendsto_atTop_of_eventually_const (i₀ := 2) fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hlaw_P, integral_half_dirac _ _ (hJ_meas (2 + m))]
    dsimp only [J]
    rw [show 2 + m + 1 = m + 3 by omega, show 2 + m = m + 2 by omega,
      errataLiteralStep_iter_zero (m + 3), errataLiteralStep_iter_zero (m + 2),
      errataLiteralStep_iter_one (m + 3), errataLiteralStep_iter_one (m + 2)]
    push_cast; ring
  · let g : Fin 2 → ℝ := fun f ↦
        max ((P.real {ω | (ω 0).2 = f})⁻¹ * ∫ ω in {ω | (ω 0).2 = f}, J 0 ω ∂P)
          (((P.real {ω | (ω 0).2 = f})⁻¹ *
            ∫ ω in {ω | (ω 0).2 = f}, (J 0 ω + J 1 ω) ∂P) / 2)
    have hp0_val0 : J 0 (fun n ↦ errataLiteralStep^[n] (0, 0)) = -2 := by
      dsimp only [J]
      rw [errataLiteralStep_iter_zero 1, errataLiteralStep_iter_zero 0]
      norm_num
    have hp0_val1 : J 1 (fun n ↦ errataLiteralStep^[n] (0, 0)) = 3 := by
      dsimp only [J]
      rw [errataLiteralStep_iter_zero 2, errataLiteralStep_iter_zero 1]
      norm_num
    have hp1_val0 : J 0 (fun n ↦ errataLiteralStep^[n] (0, 1)) = 3 := by
      dsimp only [J]
      rw [errataLiteralStep_iter_one 1, errataLiteralStep_iter_one 0]
      norm_num
    have hp1_val1 : J 1 (fun n ↦ errataLiteralStep^[n] (0, 1)) = -2 := by
      dsimp only [J]
      rw [errataLiteralStep_iter_one 2, errataLiteralStep_iter_one 1]
      norm_num
    have heval : ∀ f : Fin 2, g f = if f = 0 then (1 / 2 : ℝ) else 3 := by
      intro f
      let S : Set (ℕ → ℤ × Fin 2) := {ω | (ω 0).2 = f}
      have hS : MeasurableSet S := measurableSet_preimage
        (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton f)
      have hJ01_meas : Measurable (fun ω : ℕ → ℤ × Fin 2 ↦ J 0 ω + J 1 ω) :=
        (hJ_meas 0).add (hJ_meas 1)
      dsimp only [g]
      rw [hlaw_P, setIntegral_half_dirac _ _ hS (hJ_meas 0),
        setIntegral_half_dirac _ _ hS hJ01_meas,
        measureReal_half_dirac _ _ hS]
      fin_cases f
      · have hm0 : (fun n ↦ errataLiteralStep^[n] (0, (0 : Fin 2))) ∈ S := rfl
        have hm1 : (fun n ↦ errataLiteralStep^[n] (0, (1 : Fin 2))) ∉ S := by
          simp [S]
        rw [Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1,
          Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1,
          Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1,
          hp0_val0, hp0_val1]
        norm_num
      · have hm0 : (fun n ↦ errataLiteralStep^[n] (0, (0 : Fin 2))) ∉ S := by
          simp [S]
        have hm1 : (fun n ↦ errataLiteralStep^[n] (0, (1 : Fin 2))) ∈ S := by
          simp [S]
        rw [Set.indicator_of_notMem hm0, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hm0, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hm0, Set.indicator_of_mem hm1,
          hp1_val0, hp1_val1]
        norm_num
    change Finset.univ.inf' Finset.univ_nonempty g = (1 / 2 : ℝ)
    refine le_antisymm ?_ ?_
    · calc Finset.univ.inf' Finset.univ_nonempty g
          ≤ g 0 := Finset.inf'_le g (Finset.mem_univ 0)
        _ = (1 / 2 : ℝ) := by rw [heval 0]; norm_num
    · rw [Finset.le_inf'_iff]
      intro f _
      fin_cases f <;> (rw [heval]; norm_num)

/-- Step increment on `Fin 4` for the `ERRATA #2` non-convergent `R̂` counterexample. -/
def errataHatDelta : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0

/-- Transition-invariant step PMF on `ℤ × Fin 4` cycling `0 → 1 → 2 → 3 → 0` with increments
`(+1, 0, -1, 0)`. -/
noncomputable def errataHatStep : Fin 4 → PMF (ℤ × Fin 4) :=
  fun f ↦ PMF.pure (errataHatDelta f, f + 1)

/-- Initial distribution putting mass `1/2` at `(0, 0)` and `1/2` at `(0, 2)`. -/
noncomputable def errataHatInit : Measure (ℤ × Fin 4) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0, (0 : Fin 4)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0, (2 : Fin 4))

instance : IsProbabilityMeasure errataHatInit := by
  refine ⟨?_⟩
  simp only [errataHatInit, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- The paper's waiting-time walk `(ĵ_t, f̂_t, w_t)` constructed in the proof of Lemma 2
(`Ergodicity.tex:364-369`). -/
def paperWaitingWalk {F : Type*} (isF₂ : F → Bool) (ω : ℕ → ℤ × F) : ℕ → ℤ × F × Bool
  | 0 => ((ω 0).1, (ω 0).2, isF₂ (ω 0).2)
  | t + 1 =>
    if (paperWaitingWalk isF₂ ω t).2.2 then
      ((ω t).1, (ω t).2, false)
    else
      ((ω (t + 1)).1, (ω (t + 1)).2, isF₂ (ω (t + 1)).2)

private lemma fin4_ofNat_mod (t : ℕ) :
    Fin.ofNat 4 t = match t % 4 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3 := by
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · ext; simp [Fin.ofNat, h]
  · ext; simp [Fin.ofNat, h]
  · ext; simp [Fin.ofNat, h]
  · ext; simp [Fin.ofNat, h]

private lemma errataHat_iter_zero (t : ℕ) :
    (fun p : ℤ × Fin 4 ↦ (p.1 + errataHatDelta p.2, p.2 + 1))^[t] (0, 0) =
      (match t % 4 with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 0, Fin.ofNat 4 t) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only
    have hsucc : Fin.ofNat 4 n + 1 = Fin.ofNat 4 (n + 1) := by
      ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [hsucc, fin4_ofNat_mod n]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · simp [h, show (n + 1) % 4 = 1 by omega, errataHatDelta]
    · simp [h, show (n + 1) % 4 = 2 by omega, errataHatDelta]
    · simp [h, show (n + 1) % 4 = 3 by omega, errataHatDelta]
    · simp [h, show (n + 1) % 4 = 0 by omega, errataHatDelta]

private lemma errataHat_iter_two (t : ℕ) :
    (fun p : ℤ × Fin 4 ↦ (p.1 + errataHatDelta p.2, p.2 + 1))^[t] (0, 2) =
      (match t % 4 with | 0 => 0 | 1 => -1 | 2 => -1 | _ => 0, Fin.ofNat 4 (t + 2)) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only
    have hsucc : Fin.ofNat 4 (n + 2) + 1 = Fin.ofNat 4 (n + 1 + 2) := by
      ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]; omega
    rw [hsucc, fin4_ofNat_mod (n + 2)]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have hm : (n + 2) % 4 = 2 := by omega
      simp [h, hm, show (n + 1) % 4 = 1 by omega, errataHatDelta]
    · have hm : (n + 2) % 4 = 3 := by omega
      simp [h, hm, show (n + 1) % 4 = 2 by omega, errataHatDelta]
    · have hm : (n + 2) % 4 = 0 := by omega
      simp [h, hm, show (n + 1) % 4 = 3 by omega, errataHatDelta]
    · have hm : (n + 2) % 4 = 1 := by omega
      simp [h, hm, show (n + 1) % 4 = 0 by omega, errataHatDelta]

/-- **ERRATA #2 counterexample 2 (non-existence of `R̂ = lim_{t → ∞} E[Ĵ_t]` in Lemma 2's proof)**:
On the `ℤ`-translation-invariant Markov chain
`markovChainLaw errataHatInit (transInvStep errataHatStep)` over `ℤ × Fin 4`, `E[J_t] = 0` for
every `t` (so `R = 0` exists and is finite), yet the waiting-chain increments
`Ĵ_t = ĵ_{t+1} - ĵ_t` from `Ergodicity.tex:364-376` have `E[Ĵ_t] = (-1)^t / 2` for all `t`, so
`lim_{t → ∞} E[Ĵ_t]` does not exist. -/
theorem errata_lemMinMax_proof_hatR_diverges :
    let κ := transInvStep errataHatStep
    let P := markovChainLaw errataHatInit κ
    let isF₂ : Fin 4 → Bool := fun a ↦
      decide (stepDrift₁ errataHatStep a <
        (stepDrift₁ errataHatStep a +
          ∑ b : Fin 4, stateTransProb errataHatStep a b * stepDrift₁ errataHatStep b) / 2)
    (∀ t : ℕ, ∫ ω, ((ω (t + 1)).1 - (ω t).1 : ℝ) ∂P = 0) ∧
    Tendsto (fun t ↦ ∫ ω, ((ω (t + 1)).1 - (ω t).1 : ℝ) ∂P) atTop (𝓝 (0 : ℝ)) ∧
    (∀ t : ℕ,
      ∫ ω, (((paperWaitingWalk isF₂ ω (t + 1)).1 : ℝ) -
        ((paperWaitingWalk isF₂ ω t).1 : ℝ)) ∂P = (-1 : ℝ) ^ t / 2) ∧
    ¬ ∃ L : ℝ, Tendsto
      (fun t ↦ ∫ ω, (((paperWaitingWalk isF₂ ω (t + 1)).1 : ℝ) -
        ((paperWaitingWalk isF₂ ω t).1 : ℝ)) ∂P) atTop (𝓝 L) := by
  intro κ P isF₂
  let step : ℤ × Fin 4 → ℤ × Fin 4 := fun p ↦ (p.1 + errataHatDelta p.2, p.2 + 1)
  have hκ_eq : κ = Kernel.ofPMF fun p ↦ PMF.pure (step p) := by
    dsimp only [κ]
    rw [transInvStep_def]
    congr 1
    funext p
    dsimp only [errataHatStep, step]
    rw [PMF.pure_map]
  have hlaw_dirac : ∀ p : ℤ × Fin 4,
      markovChainLaw (Measure.dirac p) κ = Measure.dirac (fun n ↦ step^[n] p) := fun p ↦ by
    have hlaw := markovChainLaw_dirac_deterministic step p
    have heq : κ = Kernel.ofPMF fun x ↦ PMF.pure (step x) := hκ_eq
    simpa only [← heq] using hlaw
  have hlaw_P : P = (1 / 2 : ℝ≥0∞) • Measure.dirac (fun n ↦ step^[n] (0, 0)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun n ↦ step^[n] (0, 2)) := by
    dsimp only [P, errataHatInit]; rw [markovChainLaw_half_mix, hlaw_dirac, hlaw_dirac]
  have hd₁ : ∀ a : Fin 4, stepDrift₁ errataHatStep a = (errataHatDelta a : ℝ) := fun a ↦ by
    rw [stepDrift₁_def]; dsimp only [errataHatStep]; rw [PMF.toMeasure_pure, integral_dirac]
  have hpF : ∀ a b : Fin 4, stateTransProb errataHatStep a b = if b = a + 1 then 1 else 0 :=
    fun a b ↦ by
      rw [stateTransProb_def]; dsimp only [errataHatStep]
      rw [PMF.pure_map, PMF.pure_apply]
      split_ifs <;> simp
  have hisF₂_val : ∀ a : Fin 4, isF₂ a = match a with | 0 => false | 1 => false | _ => true := by
    intro a; dsimp only [isF₂]
    simp only [hd₁, hpF, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    fin_cases a
    · simp only [errataHatDelta]; norm_num
    · simp only [errataHatDelta, Fin.isValue]; norm_num
    · simp only [errataHatDelta, Fin.isValue]; norm_num
    · simp only [errataHatDelta, Fin.isValue]; norm_num
  have hJ_eq : ∀ t : ℕ, ∫ ω, ((ω (t + 1)).1 - (ω t).1 : ℝ) ∂P = 0 := by
    intro t
    have hmeas : Measurable (fun ω : ℕ → ℤ × Fin 4 ↦ ((ω (t + 1)).1 - (ω t).1 : ℝ)) :=
      ((measurable_of_countable _).comp (measurable_fst.comp (measurable_pi_apply (t + 1)))).sub
        ((measurable_of_countable _).comp (measurable_fst.comp (measurable_pi_apply t)))
    rw [hlaw_P, integral_half_dirac _ _ hmeas]
    change (1 / 2 : ℝ) * (((step^[t + 1] (0, (0 : Fin 4))).1 : ℝ) -
          ((step^[t] (0, (0 : Fin 4))).1 : ℝ)) +
        (1 / 2 : ℝ) * (((step^[t + 1] (0, (2 : Fin 4))).1 : ℝ) -
          ((step^[t] (0, (2 : Fin 4))).1 : ℝ)) = 0
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp only [step]
    rw [errataHat_iter_zero t, errataHat_iter_two t]
    dsimp only
    rw [fin4_ofNat_mod t, fin4_ofNat_mod (t + 2)]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h2 : (t + 2) % 4 = 2 := by omega
      simp [h, h2, errataHatDelta]
    · have h2 : (t + 2) % 4 = 3 := by omega
      simp [h, h2, errataHatDelta]
    · have h2 : (t + 2) % 4 = 0 := by omega
      simp [h, h2, errataHatDelta]
    · have h2 : (t + 2) % 4 = 1 := by omega
      simp [h, h2, errataHatDelta]
  let ω₀ := fun n ↦ step^[n] (0, (0 : Fin 4))
  let ω₂ := fun n ↦ step^[n] (0, (2 : Fin 4))
  have hwalk₀ : ∀ t : ℕ, paperWaitingWalk isF₂ ω₀ t =
      match t % 4 with
      | 0 => (0, 0, false) | 1 => (1, 1, false) | 2 => (1, 2, true) | _ => (1, 2, false) := by
    intro t
    induction t with
    | zero => simp [paperWaitingWalk, ω₀, hisF₂_val]
    | succ n ih =>
      rw [paperWaitingWalk, ih]
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hst : ω₀ (n + 1) = (1, 1) := by
          change step^[n + 1] (0, (0 : Fin 4)) = (1, 1)
          rw [errataHat_iter_zero (n + 1), fin4_ofNat_mod (n + 1)]
          simp [show (n + 1) % 4 = 1 by omega]
        simp [h, show (n + 1) % 4 = 1 by omega, hst, hisF₂_val]
      · have hst : ω₀ (n + 1) = (1, 2) := by
          change step^[n + 1] (0, (0 : Fin 4)) = (1, 2)
          rw [errataHat_iter_zero (n + 1), fin4_ofNat_mod (n + 1)]
          simp [show (n + 1) % 4 = 2 by omega]
        simp [h, show (n + 1) % 4 = 2 by omega, hst, hisF₂_val]
      · have hst : ω₀ n = (1, 2) := by
          change step^[n] (0, (0 : Fin 4)) = (1, 2)
          rw [errataHat_iter_zero n, fin4_ofNat_mod n]; simp [h]
        simp [h, show (n + 1) % 4 = 3 by omega, hst]
      · have hst : ω₀ (n + 1) = (0, 0) := by
          change step^[n + 1] (0, (0 : Fin 4)) = (0, 0)
          rw [errataHat_iter_zero (n + 1), fin4_ofNat_mod (n + 1)]
          simp [show (n + 1) % 4 = 0 by omega]
        simp [h, show (n + 1) % 4 = 0 by omega, hst, hisF₂_val]
  have hwalk₂ : ∀ t : ℕ, paperWaitingWalk isF₂ ω₂ t =
      match t % 4 with
      | 0 => (0, 2, true) | 1 => (0, 2, false) | 2 => (-1, 0, false) | _ => (0, 1, false) := by
    intro t
    induction t with
    | zero => simp [paperWaitingWalk, ω₂, hisF₂_val]
    | succ n ih =>
      rw [paperWaitingWalk, ih]
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hst : ω₂ n = (0, 2) := by
          change step^[n] (0, (2 : Fin 4)) = (0, 2)
          rw [errataHat_iter_two n, fin4_ofNat_mod (n + 2)]
          simp [h, show (n + 2) % 4 = 2 by omega]
        simp [h, show (n + 1) % 4 = 1 by omega, hst]
      · have hst : ω₂ (n + 1) = (-1, 0) := by
          change step^[n + 1] (0, (2 : Fin 4)) = (-1, 0)
          rw [errataHat_iter_two (n + 1), fin4_ofNat_mod (n + 1 + 2)]
          have hm : (n + 1 + 2) % 4 = 0 := by omega
          simp [show (n + 1) % 4 = 2 by omega, hm]
        simp [h, show (n + 1) % 4 = 2 by omega, hst, hisF₂_val]
      · have hst : ω₂ (n + 1) = (0, 1) := by
          change step^[n + 1] (0, (2 : Fin 4)) = (0, 1)
          rw [errataHat_iter_two (n + 1), fin4_ofNat_mod (n + 1 + 2)]
          have hm : (n + 1 + 2) % 4 = 1 := by omega
          simp [show (n + 1) % 4 = 3 by omega, hm]
        simp [h, show (n + 1) % 4 = 3 by omega, hst, hisF₂_val]
      · have hst : ω₂ (n + 1) = (0, 2) := by
          change step^[n + 1] (0, (2 : Fin 4)) = (0, 2)
          rw [errataHat_iter_two (n + 1), fin4_ofNat_mod (n + 1 + 2)]
          have hm : (n + 1 + 2) % 4 = 2 := by omega
          simp [show (n + 1) % 4 = 0 by omega, hm]
        simp [h, show (n + 1) % 4 = 0 by omega, hst, hisF₂_val]
  have hJhat : ∀ t : ℕ,
      ∫ ω, (((paperWaitingWalk isF₂ ω (t + 1)).1 : ℝ) -
        ((paperWaitingWalk isF₂ ω t).1 : ℝ)) ∂P = (-1 : ℝ) ^ t / 2 := by
    intro t
    have hwb : ∀ s, Measurable (fun ω : ℕ → ℤ × Fin 4 ↦ (paperWaitingWalk isF₂ ω s).2.2) := by
      intro s
      induction s with
      | zero =>
        exact (measurable_of_countable isF₂).comp (measurable_snd.comp (measurable_pi_apply 0))
      | succ r ihr =>
        have hsucc : (fun ω : ℕ → ℤ × Fin 4 ↦ (paperWaitingWalk isF₂ ω (r + 1)).2.2) =
            fun ω ↦ if (paperWaitingWalk isF₂ ω r).2.2 then false else isF₂ (ω (r + 1)).2 := by
          funext ω; rw [paperWaitingWalk]; split_ifs <;> rfl
        rw [hsucc]
        exact Measurable.ite (measurableSet_preimage ihr (measurableSet_singleton true))
          measurable_const ((measurable_of_countable isF₂).comp
            (measurable_snd.comp (measurable_pi_apply (r + 1))))
    have hm :
        ∀ s, Measurable (fun ω : ℕ → ℤ × Fin 4 ↦ (paperWaitingWalk isF₂ ω s).1) := by
      intro s
      cases s with
      | zero =>
        have hz : (fun ω : ℕ → ℤ × Fin 4 ↦ (paperWaitingWalk isF₂ ω 0).1) =
            fun ω ↦ (ω 0).1 := funext fun ω ↦ rfl
        rw [hz]; exact measurable_fst.comp (measurable_pi_apply 0)
      | succ k =>
        have hsucc : (fun ω : ℕ → ℤ × Fin 4 ↦ (paperWaitingWalk isF₂ ω (k + 1)).1) =
            fun ω ↦ if (paperWaitingWalk isF₂ ω k).2.2 then (ω k).1 else (ω (k + 1)).1 := by
          funext ω; rw [paperWaitingWalk]; split_ifs <;> rfl
        rw [hsucc]
        exact Measurable.ite (measurableSet_preimage (hwb k) (measurableSet_singleton true))
          (measurable_fst.comp (measurable_pi_apply k))
          (measurable_fst.comp (measurable_pi_apply (k + 1)))
    have hmeas : Measurable (fun ω : ℕ → ℤ × Fin 4 ↦
        (((paperWaitingWalk isF₂ ω (t + 1)).1 : ℝ) -
          ((paperWaitingWalk isF₂ ω t).1 : ℝ))) :=
      ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (hm (t + 1))).sub
        ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (hm t))
    rw [hlaw_P, integral_half_dirac _ _ hmeas]
    change (1 / 2 : ℝ) * (((paperWaitingWalk isF₂ ω₀ (t + 1)).1 : ℝ) -
          ((paperWaitingWalk isF₂ ω₀ t).1 : ℝ)) +
        (1 / 2 : ℝ) * (((paperWaitingWalk isF₂ ω₂ (t + 1)).1 : ℝ) -
          ((paperWaitingWalk isF₂ ω₂ t).1 : ℝ)) = (-1 : ℝ) ^ t / 2
    rw [hwalk₀ (t + 1), hwalk₀ t, hwalk₂ (t + 1), hwalk₂ t]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · simp [h, show (t + 1) % 4 = 1 by omega, Even.neg_one_pow (⟨t / 2, by omega⟩ : Even t)]
    · simp [h, show (t + 1) % 4 = 2 by omega, Odd.neg_one_pow (⟨t / 2, by omega⟩ : Odd t)]
      norm_num
    · simp [h, show (t + 1) % 4 = 3 by omega, Even.neg_one_pow (⟨t / 2, by omega⟩ : Even t)]
    · simp [h, show (t + 1) % 4 = 0 by omega, Odd.neg_one_pow (⟨t / 2, by omega⟩ : Odd t)]
      norm_num
  refine ⟨hJ_eq, by simp [hJ_eq], hJhat, ?_⟩
  rintro ⟨L, hL⟩
  have hL' : Tendsto (fun t : ℕ ↦ (-1 : ℝ) ^ t / 2) atTop (𝓝 L) := hL.congr hJhat
  have h2m : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h2m1 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hL1 : L = 1 / 2 := tendsto_nhds_unique (hL'.comp h2m)
    (by
      have hfn : ((fun t : ℕ ↦ (-1 : ℝ) ^ t / 2) ∘ fun n ↦ 2 * n) = fun _ ↦ (1 / 2 : ℝ) := by
        funext n; simp [pow_mul]
      rw [hfn]; exact tendsto_const_nhds)
  have hL2 : L = -1 / 2 := tendsto_nhds_unique (hL'.comp h2m1)
    (by
      have hfn : ((fun t : ℕ ↦ (-1 : ℝ) ^ t / 2) ∘ fun n ↦ 2 * n + 1) =
          fun _ ↦ (-1 / 2 : ℝ) := by
        funext n; simp [pow_add, pow_mul]
      rw [hfn]; exact tendsto_const_nhds)
  linarith

end ErrataTwoCounterexamples

end Papers.arxiv_2506_18632
