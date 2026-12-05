module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05613.UpperBoundCommon

/-!
# Formalization Notes Counterexamples and Sharp Repairs

Machine-checked counterexamples on genuine carriers (satisfying every standing and local
assumption of `arXiv:2505.05613v1`) and sharp repaired statements for the four intermediate proof
discrepancies in compiled `appendix/ub_proof.tex` (`arXiv:2505.05613v1`, lines 252–302, 376–400,
505–506, 603, and 770). Counterexamples and sharp repairs for the two statement-level omissions
(the omitted $\mu^\star(\nu) < 1$ hypothesis in Theorem 5, `sections/lower_bound.tex`, lines 4–17,
and the omitted $\delta = 0$ / geometric $\delta$-slack condition in Proposition 28,
`appendix/usefull_lemmas.tex`, lines 8–13) are formalized in `LowerBound.lean` and
`AdaptivePrivacy.lean`.

See `README.md#formalization-notes` for full bibliographic context and discussion.
-/

@[expose] public section

namespace Papers.arxiv_2505_05613

open Finset InformationTheory Real Set

/-! ### 1. Reversed `δ'` Shift Direction in Pre-Convergence Exponential Moment -/

/-- Counterexample showing that for `ε = 1 > 0`, `μStar = 1/2 ∈ (0, 1)`, `δ = 1/4 ∈ (0, μStar)`,
`δ' = δ / (1 - μStar) = 1/2`, `n_m = 1`, and clipped empirical mean `u = 1/4 ∈ [0, μStar - δ]`,
the inequality `d_ε(u, μStar - δ) ≤ d_ε(u, μStar) - δ'` and its exponential moment form
`n_m exp(n_m d_ε(u, μStar - δ)) ≤ n_m exp(n_m (d_ε(u, μStar) - δ'))` fail strictly. -/
theorem erratum1_counterexample_transportDiv_sub :
    ∃ (ε μStar δ u : ℝ) (n_m : ℕ),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧
      u ∈ Set.Icc 0 (μStar - δ) ∧ 1 ≤ n_m ∧
      let δ' := δ / (1 - μStar)
      privateTransportDiv ε u (μStar - δ) > privateTransportDiv ε u μStar - δ' ∧
      (n_m : ℝ) * Real.exp ((n_m : ℝ) * privateTransportDiv ε u (μStar - δ)) >
        (n_m : ℝ) * Real.exp ((n_m : ℝ) * (privateTransportDiv ε u μStar - δ')) := by
  refine ⟨1, 1 / 2, 1 / 4, 1 / 4, 1, one_pos, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, le_rfl, ?_⟩
  dsimp only
  have hδ' : (1 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 := by norm_num
  have h0 : privateTransportDiv 1 (1 / 4) (1 / 2 - 1 / 4) = 0 := by
    have heq : (1 / 2 - 1 / 4 : ℝ) = 1 / 4 := by norm_num
    rw [heq]
    exact (privateTransportDiv_eq_zero_iff one_pos
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr rfl
  have hle : privateTransportDiv 1 (1 / 4) (1 / 2) ≤ 1 / 4 := by
    have h1 := privateTransportDiv_le_mul_abs_sub zero_le_one (1 / 4)
      (y := 1 / 2) ⟨by norm_num, by norm_num⟩
    have habs : |(1 / 4 : ℝ) - 1 / 2| = 1 / 4 := by norm_num
    linarith
  have hgt : privateTransportDiv 1 (1 / 4) (1 / 2) - (1 / 4) / (1 - 1 / 2) <
      privateTransportDiv 1 (1 / 4) (1 / 2 - 1 / 4) := by linarith
  refine ⟨hgt, ?_⟩
  simpa using Real.exp_lt_exp.mpr (by simpa using hgt)

/-- Strict uniform gap for the shifted private transport divergence: for any `ε > 0`,
`μStar ∈ (0, 1)`, and `0 < δ < μStar`, there exists `η > 0` depending only on `(ε, μStar, δ)`
such that `d_ε(u, μStar - δ) ≤ d_ε(u, μStar) - η` for all `u ∈ [0, μStar - δ]`, yielding
`n_m exp(n_m d_ε(u, μStar - δ)) ≤ n_m exp(n_m (d_ε(u, μStar) - η))`. -/
theorem erratum1_repaired_strict_gap {ε μStar δ : ℝ} (hε : 0 < ε)
    (hμStar : μStar ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ) (hδ_lt : δ < μStar) :
    ∃ η > 0, ∀ u ∈ Set.Icc 0 (μStar - δ), ∀ n_m : ℕ,
      privateTransportDiv ε u (μStar - δ) ≤ privateTransportDiv ε u μStar - η ∧
      (n_m : ℝ) * Real.exp ((n_m : ℝ) * privateTransportDiv ε u (μStar - δ)) ≤
        (n_m : ℝ) * Real.exp ((n_m : ℝ) * (privateTransportDiv ε u μStar - η)) := by
  obtain ⟨η, hη, hgap⟩ := exists_privateTransportDiv_sub_strict_gap hε hμStar hδ_pos hδ_lt
  refine ⟨η, hη, fun u hu n_m ↦ ⟨hgap u hu, ?_⟩⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgap u hu) (Nat.cast_nonneg n_m)))
    (Nat.cast_nonneg n_m)

/-! ### 2. DP-IMED Empirical-Maximum Split and Clipping Dichotomy -/

/-- Counterexample showing that conditioning only on a single optimal arm's mean
`μTilde j < μStar - δ` does not bound `[μTilde^*]_0^1` above by `μStar - δ`: when `K = 3`, `ε = 1`,
`μStar = 3/4`, `δ = 1/4` (`μStar - δ = 1/2`), `j = 0`, and `μTilde = ![1/4, 3/5, 3/4]`, we have
`μTilde j = 1/4 < μStar - δ` yet `[μTilde^*]_0^1 = 3/4 > μStar - δ`, so
`n_m d_ε([μTilde_j]_0^1, [μTilde^*]_0^1) > n_m d_ε([μTilde_j]_0^1, μStar - δ)`. -/
theorem erratum2a_counterexample_imed_pre :
    ∃ (ε μStar δ : ℝ) (B : ℕ → ℕ) (ep : Fin 3 → ℕ) (μTilde : Fin 3 → ℝ) (i j : Fin 3),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧ (∀ m, 0 < B m) ∧
      i ≠ j ∧ μTilde j < μStar - δ ∧
      let maxMean := Finset.univ.sup' Finset.univ_nonempty μTilde
      (cumBatch B (ep j) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ) <
        (cumBatch B (ep j) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde j)) (unitClip maxMean) := by
  refine ⟨1, 3 / 4, 1 / 4, fun _ ↦ 1, fun _ ↦ 0, ![1 / 4, 3 / 5, 3 / 4], 1, 0,
    one_pos, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun _ ↦ one_pos,
    by decide, by norm_num, ?_⟩
  dsimp only
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (![1 / 4, 3 / 5, 3 / 4] : Fin 3 → ℝ) = 3 / 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · fin_cases a <;> norm_num
    · exact Finset.le_sup' (f := (![1 / 4, 3 / 5, 3 / 4] : Fin 3 → ℝ))
        (Finset.mem_univ (2 : Fin 3))
  have hclip14 : unitClip (1 / 4 : ℝ) = 1 / 4 := by
    rw [unitClip_def, min_eq_left (by norm_num), max_eq_right (by norm_num)]
  have hclip34 : unitClip (3 / 4 : ℝ) = 3 / 4 := by
    rw [unitClip_def, min_eq_left (by norm_num), max_eq_right (by norm_num)]
  have hcb : (cumBatch (fun _ ↦ 1) 0 : ℝ) = 1 := by simp
  rw [hmax, hcb, one_mul, one_mul]
  simp only [Matrix.cons_val_zero, hclip14, hclip34]
  obtain ⟨η, hη, hgap⟩ := exists_privateTransportDiv_sub_strict_gap one_pos
    (μStar := (3 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ (δ := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  have h1 := hgap (1 / 4 : ℝ) ⟨by norm_num, by norm_num⟩
  linarith

/-- Counterexample showing that `[μTilde^*]_0^1 ≥ μStar - δ` does not imply
`d_ε([μTilde_i]_0^1, [μTilde^*]_0^1) ≥ d_ε([μTilde_i]_0^1, μStar - δ)` when `[μTilde_i]_0^1`
exceeds `μStar - δ`: for `K = 2`, `ε = 1`, `μStar = 3/4`, `δ = 1/4` (`μStar - δ = 1/2`),
`j = 0`, `i = 1`, and `μTilde = ![3/4, 3/4]`, we have `μTilde j ≥ μStar - δ` and
`[μTilde^*]_0^1 = 3/4`, yet `[μTilde_i]_0^1 = 3/4 > 1/2 = μStar - δ` and
`n_m d_ε([μTilde_i]_0^1, [μTilde^*]_0^1) = 0 < d_1(3/4, 1/2) = n_m d_ε([μTilde_i]_0^1, μStar - δ)`.
-/
theorem erratum2b_counterexample_imed_post :
    ∃ (ε μStar δ : ℝ) (B : ℕ → ℕ) (ep : Fin 2 → ℕ) (μTilde : Fin 2 → ℝ) (i j : Fin 2),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧ (∀ m, 0 < B m) ∧
      i ≠ j ∧ μStar - δ ≤ μTilde j ∧
      let maxMean := Finset.univ.sup' Finset.univ_nonempty μTilde
      (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde i)) (unitClip maxMean) <
        (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) := by
  refine ⟨1, 3 / 4, 1 / 4, fun _ ↦ 1, fun _ ↦ 0, ![3 / 4, 3 / 4], 1, 0,
    one_pos, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun _ ↦ one_pos,
    by decide, by norm_num, ?_⟩
  dsimp only
  have hmax : Finset.univ.sup' Finset.univ_nonempty (![3 / 4, 3 / 4] : Fin 2 → ℝ) = 3 / 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · fin_cases a <;> norm_num
    · exact Finset.le_sup' (f := (![3 / 4, 3 / 4] : Fin 2 → ℝ)) (Finset.mem_univ (0 : Fin 2))
  have hclip34 : unitClip (3 / 4 : ℝ) = 3 / 4 := by
    rw [unitClip_def, min_eq_left (by norm_num), max_eq_right (by norm_num)]
  have hcb : (cumBatch (fun _ ↦ 1) 0 : ℝ) = 1 := by simp
  rw [hmax, hcb, one_mul, one_mul]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hclip34]
  rw [privateTransportDiv_self ⟨by norm_num, by norm_num⟩]
  exact (privateTransportDiv_pos_iff one_pos
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr (by norm_num)

/-- Dichotomy for DP-IMED selection rounds split on `[μTilde^*]_0^1 < μStar - δ` versus
`μStar - δ ≤ [μTilde^*]_0^1`:
(1) when `[μTilde^*]_0^1 < μStar - δ`, `[μTilde_j]_0^1 ≤ [μTilde^*]_0^1 < μStar - δ` and
    `n_{m_j} d_ε([μTilde_j]_0^1, [μTilde^*]_0^1) ≤ n_{m_j} d_ε([μTilde_j]_0^1, μStar - δ)`;
(2) when `μStar - δ ≤ [μTilde^*]_0^1` and `I_i ≤ log T`, either `[μTilde_i]_0^1 ≥ μStar - δ`
    directly or `n_{m_i} d_ε([μTilde_i]_0^1, μStar - δ) ≤ log T`. -/
theorem erratum2_repaired_imed_dichotomy {K : ℕ} [NeZero K] {ε μStar δ : ℝ} (hε : 0 < ε)
    {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) (hμStar : μStar ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ)
    (hδ_lt : δ < μStar) (ep : Fin K → ℕ) (μTilde : Fin K → ℝ) (i j : Fin K)
    (hmin : ∀ k : Fin K, imedArmScore ε B ep μTilde i ≤ imedArmScore ε B ep μTilde k)
    (hlog : imedArmScore ε B ep μTilde i ≤ Real.log ((cumBatch B (ep i) : ℝ)) ∨
      ∃ i' : Fin K, imedArmScore ε B ep μTilde i ≤ Real.log (cumBatch B (ep i') : ℝ)) :
    let maxMean := Finset.univ.sup' Finset.univ_nonempty μTilde
    (unitClip maxMean < μStar - δ →
      μTilde j < μStar - δ ∧
      (cumBatch B (ep i) : ℝ) ≤
        (cumBatch B (ep j) : ℝ) *
          Real.exp ((cumBatch B (ep j) : ℝ) *
            privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ))) ∧
    (μStar - δ ≤ unitClip maxMean →
      μStar - δ ≤ unitClip (μTilde i) ∨
      (cumBatch B (ep i) : ℝ) *
        privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) ≤
          Real.log (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (cumBatch B (ep k) : ℝ)))) := by
  intro maxMean
  have hδ_Icc : μStar - δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hδ_lt.le, by linarith [hμStar.2]⟩
  constructor
  · intro hlt
    have hj_le_max : μTilde j ≤ maxMean := Finset.le_sup' μTilde (Finset.mem_univ j)
    have hclip_j_le : unitClip (μTilde j) ≤ unitClip maxMean := monotone_unitClip hj_le_max
    have hμj_lt : μTilde j < μStar - δ := lt_of_unitClip_lt hδ_Icc.2 (hclip_j_le.trans_lt hlt)
    refine ⟨hμj_lt, ?_⟩
    have h1 := hmin j
    rw [imedArmScore_def, imedArmScore_def] at h1
    have hdiv_le :
        privateTransportDiv ε (unitClip (μTilde j)) (unitClip maxMean) ≤
          privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ) :=
      privateTransportDiv_le_privateTransportDiv_second hε.le (unitClip_nonneg _)
        hclip_j_le hlt.le hδ_Icc.2
    have hlog_i_nn : 0 ≤ Real.log (cumBatch B (ep i) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (cumBatch_pos hB (ep i)))
    have hdiv_i_nn :
        0 ≤ (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde i)) (unitClip maxMean) :=
      mul_nonneg (Nat.cast_nonneg _) (privateTransportDiv_nonneg _ _ _)
    have hmul_j :
        (cumBatch B (ep j) : ℝ) *
            privateTransportDiv ε (unitClip (μTilde j)) (unitClip maxMean) ≤
          (cumBatch B (ep j) : ℝ) *
            privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ) :=
      mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
    have hlog_lt :
        Real.log (cumBatch B (ep i) : ℝ) ≤
          Real.log (cumBatch B (ep j) : ℝ) +
            (cumBatch B (ep j) : ℝ) *
              privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ) := by
      linarith
    have hci_pos : (0 : ℝ) < (cumBatch B (ep i) : ℝ) := Nat.cast_pos.mpr (cumBatch_pos hB (ep i))
    have hcj_pos : (0 : ℝ) < (cumBatch B (ep j) : ℝ) := Nat.cast_pos.mpr (cumBatch_pos hB (ep j))
    calc (cumBatch B (ep i) : ℝ)
        = Real.exp (Real.log (cumBatch B (ep i) : ℝ)) := (Real.exp_log hci_pos).symm
      _ ≤ Real.exp (Real.log (cumBatch B (ep j) : ℝ) +
            (cumBatch B (ep j) : ℝ) *
              privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ)) :=
          Real.exp_le_exp.mpr hlog_lt
      _ = (cumBatch B (ep j) : ℝ) *
            Real.exp ((cumBatch B (ep j) : ℝ) *
              privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ)) := by
          rw [Real.exp_add, Real.exp_log hcj_pos]
  · intro hge
    by_cases hi_ge : μStar - δ ≤ unitClip (μTilde i)
    · exact Or.inl hi_ge
    · right
      have hi_lt : unitClip (μTilde i) < μStar - δ := not_le.mp hi_ge
      have hdiv_le :
          privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) ≤
            privateTransportDiv ε (unitClip (μTilde i)) (unitClip maxMean) :=
        privateTransportDiv_le_privateTransportDiv_second hε.le (unitClip_nonneg _)
          hi_lt.le hge (unitClip_le_one _)
      have hlog_i_nn : 0 ≤ Real.log (cumBatch B (ep i) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (cumBatch_pos hB (ep i)))
      have hIi_le :
          imedArmScore ε B ep μTilde i ≤
            Real.log (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (cumBatch B (ep k) : ℝ))) := by
        rcases hlog with hself | ⟨i', hi'⟩
        · refine hself.trans (Real.log_le_log (Nat.cast_pos.mpr (cumBatch_pos hB (ep i))) ?_)
          exact Finset.le_sup' (f := fun k ↦ (cumBatch B (ep k) : ℝ)) (Finset.mem_univ i)
        · refine hi'.trans (Real.log_le_log (Nat.cast_pos.mpr (cumBatch_pos hB (ep i'))) ?_)
          exact Finset.le_sup' (f := fun k ↦ (cumBatch B (ep k) : ℝ)) (Finset.mem_univ i')
      rw [imedArmScore_def] at hIi_le
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg (α := ℝ) (cumBatch B (ep i)))
      linarith

/-! ### 3. True Arm Mean `μ_i` vs `μStar` in Post-Convergence Exponent -/

/-- Counterexample showing that replacing arm `i`'s true mean `μ_i` by `μStar` in the second
argument of the post-convergence concentration exponent can make the exponent vanish: on the
2-arm Bernoulli bandit `ν = (3/4, 1/4)` (`μStar = 3/4`, `μ_1 = 1/4`) with `ε = 1` and `δ = 1/8`
(`δ' = δ / (1 - μStar) = 1/2`), we have `μ_1 + δ' / ε = 3/4 = μStar`, so
`d_ε(μ_1 + δ'/ε, μStar) = 0` and `d_ε(μ_1 + δ'/ε, μStar) - a' = -a' < 0` for every `a' > 0`. -/
theorem erratum3_counterexample_wrong_mean_exponent :
    ∃ (ν : BernoulliBandit 2) (i : Fin 2) (ε δ : ℝ),
      0 < ε ∧ optimalMean ν ∈ Set.Ioo 0 1 ∧ 0 < suboptimalityGap ν i ∧
      0 < δ ∧ δ < optimalMean ν ∧
      let δ' := δ / (1 - optimalMean ν)
      ν.μ i + δ' / ε ≤ 1 ∧
      privateTransportDiv ε (ν.μ i + δ' / ε) (optimalMean ν) = 0 ∧
      ∀ a' > 0, privateTransportDiv ε (ν.μ i + δ' / ε) (optimalMean ν) - a' < 0 := by
  let ν : BernoulliBandit 2 :=
    { μ := ![3 / 4, 1 / 4], μ_mem_Icc := fun k ↦ by fin_cases k <;> constructor <;> norm_num }
  have hopt_ge : (3 / 4 : ℝ) ≤ optimalMean ν := by simpa [ν] using le_optimalMean ν 0
  have hopt_le : optimalMean ν ≤ 3 / 4 :=
    Finset.sup'_le Finset.univ_nonempty ν.μ fun k _ ↦ by fin_cases k <;> norm_num [ν]
  have hopt_eq : optimalMean ν = 3 / 4 := le_antisymm hopt_le hopt_ge
  have hgap1 : suboptimalityGap ν 1 = 1 / 2 := by
    rw [suboptimalityGap_def, hopt_eq]; simp [ν]; norm_num
  have hμ1 : ν.μ 1 = 1 / 4 := by simp [ν]
  refine ⟨ν, 1, 1, 1 / 8, one_pos, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hopt_eq]; exact ⟨by norm_num, by norm_num⟩
  · linarith
  · rw [hopt_eq]; norm_num
  · rw [hopt_eq, hμ1]; norm_num
  · rw [hopt_eq, hμ1]
    have hval : (1 / 4 : ℝ) + 1 / 8 / (1 - 3 / 4) / 1 = 3 / 4 := by norm_num
    rw [hval]
    exact privateTransportDiv_self ⟨by norm_num, by norm_num⟩
  · intro a' ha'
    rw [hopt_eq, hμ1]
    have hval : (1 / 4 : ℝ) + 1 / 8 / (1 - 3 / 4) / 1 = 3 / 4 := by norm_num
    rw [hval, privateTransportDiv_self ⟨by norm_num, by norm_num⟩]
    linarith

/-- Strict positivity of the post-convergence concentration exponent around arm `i`'s true mean:
using `ν.μ i` in the second argument of `d_ε` guarantees `d_ε(ν.μ i + δ' / ε, ν.μ i) > 0`
whenever `0 < δ'` and `ν.μ i + δ' / ε ≤ 1`, so choosing `a' = d_ε(ν.μ i + δ' / ε, ν.μ i) / 2 > 0`
yields a strictly positive decay rate `d_ε(ν.μ i + δ' / ε, ν.μ i) - a' > 0`. -/
theorem erratum3_repaired_true_mean_exponent {K : ℕ} (ν : BernoulliBandit K)
    (i : Fin K) {ε δ' : ℝ} (hε : 0 < ε) (hδ' : 0 < δ') (hle : ν.μ i + δ' / ε ≤ 1) :
    0 < privateTransportDiv ε (ν.μ i + δ' / ε) (ν.μ i) ∧
    ∃ a' > 0, 0 < privateTransportDiv ε (ν.μ i + δ' / ε) (ν.μ i) - a' := by
  have hx_mem : ν.μ i + δ' / ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (ν.μ_nonneg i) (div_nonneg hδ'.le hε.le), hle⟩
  have hne : ν.μ i + δ' / ε ≠ ν.μ i := by
    have hpos : 0 < δ' / ε := div_pos hδ' hε
    linarith
  have hdiv_pos : 0 < privateTransportDiv ε (ν.μ i + δ' / ε) (ν.μ i) :=
    (privateTransportDiv_pos_iff hε hx_mem (ν.μ_mem_Icc i)).mpr hne
  refine ⟨hdiv_pos, privateTransportDiv ε (ν.μ i + δ' / ε) (ν.μ i) / 2, half_pos hdiv_pos, ?_⟩
  linarith

/-! ### 4. DP-KLUCB Threshold Equivalence -/

/-- Counterexample showing that `klucbArmScore ≥ μStar - δ` does not unconditionally imply
`d_ε([μTilde_i]_0^1, μStar - δ) ≤ log(t + 1) / N_i`: with `ε = 1`, `μStar = 3/4`, `δ = 1/4`
(`μStar - δ = 1/2`), 0-indexed round `t = 0` (`log(t + 1) = log 1 = 0`), prior pull count
`n_m = 1`, and private empirical mean `μTilde_i = 3/4`, the DP-KLUCB index satisfies
`klucbArmScore = 3/4 ≥ 1/2 = μStar - δ`, yet
`d_1([μTilde_i]_0^1, μStar - δ) = d_1(3/4, 1/2) > 0 = log(1) / 1`. -/
theorem erratum4_counterexample_klucb_implication :
    ∃ (ε μStar δ x : ℝ) (B : ℕ → ℕ) (t : ℕ) (ep : Fin 2 → ℕ) (μTilde : Fin 2 → ℝ) (i : Fin 2),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧ (∀ m, 0 < B m) ∧
      μTilde i = x ∧
      μStar - δ ≤ klucbArmScore ε B t ep μTilde i ∧
      Real.log ((t + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ) <
        privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) := by
  refine ⟨1, 3 / 4, 1 / 4, 3 / 4, fun _ ↦ 1, 0, fun _ ↦ 0, ![1 / 4, 3 / 4], 1,
    one_pos, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun _ ↦ one_pos,
    rfl, ?_, ?_⟩
  · rw [klucbArmScore_def]
    have hlog : Real.log ((0 + 1 : ℕ) : ℝ) / (cumBatch (fun _ ↦ 1) 0 : ℝ) = 0 := by simp
    have hval : (![1 / 4, 3 / 4] : Fin 2 → ℝ) 1 = 3 / 4 := by simp
    rw [hlog, hval]
    refine (le_klucbScore_iff zero_le_one (3 / 4) le_rfl ⟨by norm_num, by norm_num⟩).mpr ?_
    left
    rw [unitClip_def, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    norm_num
  · have hlog : Real.log ((0 + 1 : ℕ) : ℝ) / (cumBatch (fun _ ↦ 1) 0 : ℝ) = 0 := by simp
    have hclip34 : unitClip (3 / 4 : ℝ) = 3 / 4 := by
      rw [unitClip_def, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    rw [hlog]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hclip34]
    exact (privateTransportDiv_pos_iff one_pos
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr (by norm_num)

/-- Exact threshold equivalence for the DP-KLUCB index: for any `ε ≥ 0`, `μStar ∈ (0, 1)`,
`0 < δ < μStar`, and `0 < B m`, the event `μStar - δ ≤ klucbArmScore ε B t ep μTilde i` is
equivalent to the disjunction
`μStar - δ ≤ [μTilde i]_0^1 ∨ d_ε([μTilde i]_0^1, μStar - δ) ≤ log(t + 1) / cumBatch B (ep i)`,
which implies
`μStar - δ ≤ μTilde i ∨ cumBatch B (ep i) * d_ε([μTilde i]_0^1, μStar - δ) ≤ log(t + 1)`.
-/
theorem erratum4_repaired_klucb_equivalence {K : ℕ} {ε μStar δ : ℝ} (hε : 0 ≤ ε)
    {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) (hμStar : μStar ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ)
    (hδ_lt : δ < μStar) (t : ℕ) (ep : Fin K → ℕ) (μTilde : Fin K → ℝ) (i : Fin K) :
    (μStar - δ ≤ klucbArmScore ε B t ep μTilde i ↔
      μStar - δ ≤ unitClip (μTilde i) ∨
        privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) ≤
          Real.log ((t + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ)) ∧
    (μStar - δ ≤ klucbArmScore ε B t ep μTilde i →
      μStar - δ ≤ μTilde i ∨
        (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) ≤
            Real.log ((t + 1 : ℕ) : ℝ)) := by
  have hδ_Icc : μStar - δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hδ_lt.le, by linarith [hμStar.2]⟩
  have hδ_pos' : 0 < μStar - δ := sub_pos.mpr hδ_lt
  have hcb_pos : (0 : ℝ) < (cumBatch B (ep i) : ℝ) := Nat.cast_pos.mpr (cumBatch_pos hB (ep i))
  have hlog_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos t))
  have hiff : μStar - δ ≤ klucbArmScore ε B t ep μTilde i ↔
      μStar - δ ≤ unitClip (μTilde i) ∨
        privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ) ≤
          Real.log ((t + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ) :=
    le_klucbScore_iff hε (μTilde i) (div_nonneg hlog_nn hcb_pos.le) hδ_Icc
  refine ⟨hiff, fun hge ↦ ?_⟩
  rcases hiff.mp hge with hclip | hdiv
  · exact Or.inl (le_of_le_unitClip hδ_pos' hclip)
  · right
    have hmul := (le_div_iff₀ hcb_pos).mp hdiv
    linarith

end Papers.arxiv_2505_05613
