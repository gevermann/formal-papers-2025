module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.Propagation
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random Bernoulli Observation Masks: Disproofs of Lemma 6 and Theorem 2

This module formalizes the literal failure bounds and thresholds from Section 3.3 and Appendix
A.2 of
Cifuentes and Li (`arXiv:2511.06062v1`), together with standard-Lean-axioms disproofs and
non-vacuity witnesses under `ProbabilityTheory.setBernoulli`.

Under the paper's literal i.i.d. Bernoulli model `Ω ~ ProbabilityTheory.setBernoulli Set.univ p`,
both Lemma 6 (`lem_nonsym_mat`) and Theorem 2 (`general_hp`) are false as stated: for rectangular
$3 \times 100$ matrices ($d = 2$) and for $3 \times 10^8 \times 10^{16}$ tensors ($d = 3$,
satisfying $n_2 / \sqrt{n_3} = 1 \ge 1$), a single unobserved slice already occurs with probability
strictly exceeding the claimed failure bound.

## Main declarations

* `Papers.arxiv_2511_06062.lemma6Eps`, `Papers.arxiv_2511_06062.theorem2Eps`,
  `Papers.arxiv_2511_06062.theorem2TotalEps`, `Papers.arxiv_2511_06062.theorem2Threshold`,
  `Papers.arxiv_2511_06062.theorem2ConstLower`: literal failure bounds and thresholds from
  Lemma 6 (`lem_nonsym_mat`) and Theorem 2 (`general_hp`).
* `Papers.arxiv_2511_06062.lemma6_hypotheses_inhabited`,
  `Papers.arxiv_2511_06062.not_lemma6_random_matrix_recovery`: non-vacuity witness and disproof
  of Lemma 6 (`lem_nonsym_mat`, `main.tex:1537-1549`).
* `Papers.arxiv_2511_06062.theorem2_hypotheses_inhabited_dim3`,
  `Papers.arxiv_2511_06062.not_theorem2_general_hp_dim3`,
  `Papers.arxiv_2511_06062.not_theorem2_general_hp`: non-vacuity witness and disproofs of
  Theorem 2 (`general_hp`, `main.tex:734-753`) for $d = 3$ and for general $d \ge 2$.

## Source correspondence

* Section 3.3 and Appendix A.2
  (`\label{append:general_hp}`, Lemma `\label{lem_nonsym_mat}`).

## Formalization notes

* Lemma `\label{lem_nonsym_mat}` (`main.tex:1537-1549`, `arXiv:2511.06062v1`) and Theorem
  `\label{general_hp}` (`main.tex:734-753`, `arXiv:2511.06062v1`) are false as stated on i.i.d.
  Bernoulli masks (`not_lemma6_random_matrix_recovery`, `not_theorem2_general_hp`,
  `not_theorem2_general_hp_dim3`). The proofs treat i.i.d. Bernoulli sampling as a product of
  independent coordinate subsets $S_1 \times \dots \times S_d$ (`main.tex:1618-1621`) and replace
  the disconnecting-cut probability across $V_2$ by $(1 - p^2)^{n_1 k(n_2 - k)}$ (`main.tex:1558`).
  In addition, `main.tex:749` prints $k - 1$ for $i - 1$. Repaired bounds on
  `ProbabilityTheory.setBernoulli` are proved in `Papers.arxiv_2511_06062.RandomMasksBounds`.
-/

public section

namespace Papers.arxiv_2511_06062

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal

/-! ### 1. Literal failure bounds and thresholds from Lemma 6 and Theorem 2 -/

/-- Literal failure bound $\varepsilon = 2\max\{n_2^{-C^2\log(n_2)/4},
n_2^{-(C-1)\sqrt{n_2/n_1}}\}$ from Lemma 6 (`lem_nonsym_mat`, `main.tex:1547`) and the $i = 2$
branch of equation `\label{bound whp}` (`main.tex:748`). -/
noncomputable def lemma6Eps (n₁ n₂ : ℕ) (C : ℝ) : ℝ :=
  2 * max ((n₂ : ℝ) ^ (-(C ^ 2 * Real.log n₂ / 4)))
    ((n₂ : ℝ) ^ (-((C - 1) * Real.sqrt ((n₂ : ℝ) / n₁))))

theorem lemma6Eps_def (n₁ n₂ : ℕ) (C : ℝ) :
    lemma6Eps n₁ n₂ C =
      2 * max ((n₂ : ℝ) ^ (-(C ^ 2 * Real.log n₂ / 4)))
        ((n₂ : ℝ) ^ (-((C - 1) * Real.sqrt ((n₂ : ℝ) / n₁)))) := by
  rfl

/-- Per-mode failure term $\varepsilon_i$ in equation `\label{bound whp}` (`main.tex:746-750`)
indexed by 0-based mode index `i : Fin d` (`i.1 = 1` corresponds to $i = 2$, and `i.1 ≥ 2`
corresponds to $i = 3, \dots, d$, reading the `k - 1` print typo in `main.tex:749` as `i - 1` per
`main.tex:1706`). -/
noncomputable def theorem2Eps {d : ℕ} (n : Fin d → ℕ) (C : ℝ) (i : Fin d) : ℝ :=
  if h1 : i.1 = 1 then
    lemma6Eps (n ⟨0, by omega⟩) (n i) C
  else if h2 : 2 ≤ i.1 then
    2 * max ((i.1 : ℝ) * (n i : ℝ) ^ (1 - Real.log (n i)))
      ((n i : ℝ) ^ (1 - (i.1 : ℝ) * ((n ⟨i.1 - 1, by omega⟩ : ℝ) / Real.sqrt (n i))))
  else 0

/-- Total failure bound $\sum_{i=2}^d \varepsilon_i$ from Theorem 2 (`general_hp`). -/
noncomputable def theorem2TotalEps {d : ℕ} (n : Fin d → ℕ) (C : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), theorem2Eps n C i

/-- Probability lower threshold $(C / \sqrt{N}) \prod_{i=2}^d \log(n_i)$ from Theorem 2
(`general_hp`, `main.tex:740-741`). -/
noncomputable def theorem2Threshold {d : ℕ} (n : Fin d → ℕ) (C : ℝ) : ℝ :=
  (C / Real.sqrt (gridSize n)) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), Real.log (n i)

/-- Constant lower bound $2 \prod_{i=3}^d (1 - n_i^{-\sqrt{n_i}})^{-1}$ from Theorem 2
(`general_hp`, `main.tex:738`). -/
noncomputable def theorem2ConstLower {d : ℕ} (n : Fin d → ℕ) : ℝ :=
  2 * ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1),
    (1 - (n i : ℝ) ^ (-Real.sqrt (n i)))⁻¹

/-! ### 2. Single-slice upper bound and disproofs of Lemma 6 and Theorem 2 -/

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace (Set α)]
    [MeasurableSingletonClass (Set α)] (E : Set (Set α)) : MeasurableSet E :=
  E.toFinite.measurableSet

private lemma prob_uniqueRecovery_le_one_sub_disjoint_slice {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) (p : unitInterval) (k₀ : Fin d) (v₀ : Fin (n k₀))
    {m : ℕ} (f : Fin m → TensorGrid n) (hf_inj : Function.Injective f)
    (hf_coord : ∀ j : Fin m, f j k₀ = v₀)
    (hf_surj : ∀ α : TensorGrid n, α k₀ = v₀ → ∃ j : Fin m, f j = α) :
    (setBer((Set.univ : Set (TensorGrid n)), p)).real
        {S : Set (TensorGrid n) | SatisfiesUniqueRecovery (Set.toFinite S).toFinset} ≤
      1 - (1 - (p : ℝ)) ^ m := by
  classical
  let slice : Finset (TensorGrid n) := Finset.univ.filter fun α : TensorGrid n ↦ α k₀ = v₀
  let E_disj : Set (Set (TensorGrid n)) := {S : Set (TensorGrid n) | Disjoint (slice : Set _) S}
  have hsub :
      {S : Set (TensorGrid n) | SatisfiesUniqueRecovery (Set.toFinite S).toFinset} ⊆ E_disjᶜ := by
    intro S hUR hdisj
    have hcov := coversAllModes_of_satisfiesUniqueRecovery hn hUR
    obtain ⟨α, hαS, hαk⟩ := (coversAllModes_iff.mp hcov) k₀ v₀
    have hα_sl : α ∈ (slice : Set (TensorGrid n)) := by
      simp [slice, hαk]
    exact Set.disjoint_left.mp hdisj hα_sl ((Set.Finite.mem_toFinset _).mp hαS)
  have hmeas_disj : MeasurableSet E_disj := measurableSet_of_finite E_disj
  have hcard_eq : slice.card = m := by
    have h_eq : slice = Finset.univ.image f := by
      ext α
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hα ↦ hf_surj α hα, fun ⟨j, hj⟩ ↦ hj ▸ hf_coord j⟩
    rw [h_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  calc (setBer((Set.univ : Set (TensorGrid n)), p)).real
        {S : Set (TensorGrid n) | SatisfiesUniqueRecovery (Set.toFinite S).toFinset}
      ≤ (setBer((Set.univ : Set (TensorGrid n)), p)).real E_disjᶜ :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ = 1 - (setBer((Set.univ : Set (TensorGrid n)), p)).real E_disj :=
        probReal_compl_eq_one_sub hmeas_disj
    _ = 1 - (1 - (p : ℝ)) ^ slice.card := by
        rw [setBernoulli_real_disjoint_finset p (Set.subset_univ _)]
    _ = 1 - (1 - (p : ℝ)) ^ m := by rw [hcard_eq]

private lemma log_100_lt_five : Real.log 100 < 5 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (100 : ℝ) < Real.exp 5 := by
    have h1 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h1
    linarith [show (100 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow

private lemma two_lt_log_100 : (2 : ℝ) < Real.log 100 := by
  have he : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 2 < (100 : ℝ) := by
    have h1 : (Real.exp 1) ^ 2 < (3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h1
    linarith [show (3 : ℝ) ^ 2 < (100 : ℝ) by norm_num]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hpow

private lemma p0_bounds :
    0 ≤ (2 / Real.sqrt ((3 * 100 : ℕ) : ℝ)) * Real.log 100 ∧
      (2 / Real.sqrt ((3 * 100 : ℕ) : ℝ)) * Real.log 100 < 2 / 3 := by
  have hsq17 : (17 : ℝ) < Real.sqrt ((3 * 100 : ℕ) : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_pos : 0 < Real.sqrt ((3 * 100 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlog_pos : 0 ≤ Real.log 100 := le_trans (by norm_num) two_lt_log_100.le
  refine ⟨mul_nonneg (div_nonneg (by norm_num) hsq_pos.le) hlog_pos, ?_⟩
  have hdiv : 2 / Real.sqrt ((3 * 100 : ℕ) : ℝ) < 2 / 17 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq17
  have hdiv_pos : 0 < 2 / Real.sqrt ((3 * 100 : ℕ) : ℝ) := div_pos (by norm_num) hsq_pos
  calc (2 / Real.sqrt ((3 * 100 : ℕ) : ℝ)) * Real.log 100
      < (2 / Real.sqrt ((3 * 100 : ℕ) : ℝ)) * 5 :=
        mul_lt_mul_of_pos_left log_100_lt_five hdiv_pos
    _ < (2 / 17) * 5 := mul_lt_mul_of_pos_right hdiv (by norm_num)
    _ < 2 / 3 := by norm_num

/-- Non-vacuity witness for Lemma 6 (`lem_nonsym_mat`): the parameters `n₁ = 3`, `n₂ = 100`,
`C = 2`, and `p = 2 * log 100 / √300` lie in `[0, 1]` and satisfy all hypotheses of Lemma 6. -/
theorem lemma6_hypotheses_inhabited :
    ∃ (n₁ n₂ : ℕ) (C : ℝ) (p : unitInterval),
      3 ≤ n₁ ∧ n₁ ≤ n₂ ∧ 2 ≤ C ∧
      (C / Real.sqrt ((n₁ * n₂ : ℕ) : ℝ)) * Real.log n₂ ≤ (p : ℝ) ∧
      (p : ℝ) < 2 / 3 := by
  obtain ⟨hp0, hp1⟩ := p0_bounds
  let p : unitInterval :=
    ⟨(2 / Real.sqrt ((3 * 100 : ℕ) : ℝ)) * Real.log 100, hp0, hp1.le.trans (by norm_num)⟩
  exact ⟨3, 100, 2, p, le_rfl, by norm_num, le_rfl, le_rfl, hp1⟩

private lemma lemma6Eps_3_100_2_le : lemma6Eps 3 100 2 ≤ 2 / 10000 := by
  rw [lemma6Eps_def]
  have h100_ge1 : (1 : ℝ) ≤ (100 : ℕ) := by norm_num
  have hterm1 : ((100 : ℕ) : ℝ) ^ (-((2 : ℝ) ^ 2 * Real.log (100 : ℕ) / 4)) ≤ 1 / 10000 := by
    have hexp : -((2 : ℝ) ^ 2 * Real.log (100 : ℕ) / 4) ≤ -2 := by
      have := two_lt_log_100; norm_num at this ⊢; linarith
    calc ((100 : ℕ) : ℝ) ^ (-((2 : ℝ) ^ 2 * Real.log (100 : ℕ) / 4))
        ≤ ((100 : ℕ) : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h100_ge1 hexp
      _ = 1 / 10000 := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hterm2 : ((100 : ℕ) : ℝ) ^ (-(((2 : ℝ) - 1) * Real.sqrt (((100 : ℕ) : ℝ) / (3 : ℕ)))) ≤
      1 / 10000 := by
    have hsq2 : (2 : ℝ) ≤ Real.sqrt (((100 : ℕ) : ℝ) / (3 : ℕ)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hexp : -(((2 : ℝ) - 1) * Real.sqrt (((100 : ℕ) : ℝ) / (3 : ℕ))) ≤ -2 := by linarith
    calc ((100 : ℕ) : ℝ) ^ (-(((2 : ℝ) - 1) * Real.sqrt (((100 : ℕ) : ℝ) / (3 : ℕ))))
        ≤ ((100 : ℕ) : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h100_ge1 hexp
      _ = 1 / 10000 := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hmax : max _ _ ≤ (1 / 10000 : ℝ) := max_le hterm1 hterm2
  linarith

/-- Disproof of Lemma 6 (`lem_nonsym_mat`, `main.tex:1537-1549`, `arXiv:2511.06062v1`) under all
standing and local hypotheses on `ProbabilityTheory.setBernoulli`: for `n₁ = 3`, `n₂ = 100`,
`C = 2`, and `p = 2 * log 100 / √300 < 2 / 3`, a single empty column already occurs with
probability `(1 - p)^3 > 1 / 27`, whereas `lemma6Eps 3 100 2 ≤ 2 / 10000`. -/
theorem not_lemma6_random_matrix_recovery :
    ¬ (∀ (n₁ n₂ : ℕ) (C : ℝ) (p : unitInterval),
      3 ≤ n₁ → n₁ ≤ n₂ → 2 ≤ C →
      (C / Real.sqrt ((n₁ * n₂ : ℕ) : ℝ)) * Real.log n₂ ≤ (p : ℝ) →
      1 - lemma6Eps n₁ n₂ C ≤
        (setBer((Set.univ : Set (TensorGrid ![n₁, n₂])), p)).real
          {S : Set (TensorGrid ![n₁, n₂]) |
            SatisfiesUniqueRecovery (Set.toFinite S).toFinset}) := by
  classical
  intro hClaim
  obtain ⟨hp0, hp1⟩ := p0_bounds
  let p₀ : unitInterval :=
    ⟨(2 / Real.sqrt ((3 * 100 : ℕ) : ℝ)) * Real.log 100, hp0, hp1.le.trans (by norm_num)⟩
  have hlower := hClaim 3 100 2 p₀ le_rfl (by norm_num) le_rfl le_rfl
  have hn : ∀ k : Fin 2, 0 < (![3, 100] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> norm_num
  let f : Fin 3 → TensorGrid ![3, 100] := fun i ↦ matrixPair (n := ![3, 100]) i ⟨0, hn 1⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ (matrixPair_inj.mp h).1
  have hf_coord : ∀ i : Fin 3, f i 1 = ⟨0, hn 1⟩ := fun i ↦
    matrixPair_one (n := ![3, 100]) i ⟨0, hn 1⟩
  have hf_surj : ∀ α : TensorGrid ![3, 100], α 1 = ⟨0, hn 1⟩ → ∃ i : Fin 3, f i = α :=
    fun α hα ↦ ⟨α 0, by
      change matrixPair (α 0) ⟨0, hn 1⟩ = α
      rw [← hα]
      exact matrixPair_eta α⟩
  have hupper := prob_uniqueRecovery_le_one_sub_disjoint_slice hn p₀ (1 : Fin 2) ⟨0, hn 1⟩
    f hf_inj hf_coord hf_surj
  have hfail_gt : (1 / 27 : ℝ) < (1 - (p₀ : ℝ)) ^ 3 := by
    have h1 : (1 / 3 : ℝ) < 1 - (p₀ : ℝ) := by dsimp [p₀]; linarith
    have hpow := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (1 / 3 : ℝ) ^ 3 = 1 / 27 by norm_num]
  have hchain := hlower.trans hupper
  linarith only [hchain, hfail_gt, lemma6Eps_3_100_2_le]

private lemma exists_dim3Counter :
    ∃ n : Fin 3 → ℕ, n 0 = 3 ∧ n 1 = 10 ^ 8 ∧ n 2 = 10 ^ 16 :=
  ⟨![3, 10 ^ 8, 10 ^ 16], rfl, rfl, rfl⟩

private noncomputable def dim3Counter : Fin 3 → ℕ :=
  Classical.choose exists_dim3Counter

private lemma dim3Counter_0 : dim3Counter 0 = 3 :=
  (Classical.choose_spec exists_dim3Counter).1

private lemma dim3Counter_1 : dim3Counter 1 = 10 ^ 8 :=
  (Classical.choose_spec exists_dim3Counter).2.1

private lemma dim3Counter_2 : dim3Counter 2 = 10 ^ 16 :=
  (Classical.choose_spec exists_dim3Counter).2.2

private lemma one_le_ten_pow (m : ℕ) : (1 : ℝ) ≤ ((10 ^ m : ℕ) : ℝ) := by
  exact_mod_cast (Nat.one_le_pow m 10 (by omega) : (1 : ℕ) ≤ 10 ^ m)

private lemma natCast_ten_pow (m : ℕ) : ((10 ^ m : ℕ) : ℝ) = (10 : ℝ) ^ m := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma dim3Counter_ge_three : ∀ i : Fin 3, 3 ≤ dim3Counter i
  | 0 => by rw [dim3Counter_0]
  | 1 => by
      rw [dim3Counter_1]
      exact le_trans (by decide) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 8))
  | 2 => by
      rw [dim3Counter_2]
      exact le_trans (by decide) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 16))

private lemma dim3Counter_mono : ∀ i j : Fin 3, i ≤ j → dim3Counter i ≤ dim3Counter j
  | 0, 0, _ => le_rfl
  | 0, 1, _ => by rw [dim3Counter_0]; exact dim3Counter_ge_three 1
  | 0, 2, _ => by rw [dim3Counter_0]; exact dim3Counter_ge_three 2
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => le_rfl
  | 1, 2, _ => by
      rw [dim3Counter_1, dim3Counter_2]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => le_rfl

private lemma log_ten_lt_five_halves : Real.log 10 < 5 / 2 := by
  have h100 := log_100_lt_five
  have h2 : Real.log 100 = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma two_lt_log_ten_pow_eight : (2 : ℝ) < Real.log ((10 ^ 8 : ℕ) : ℝ) := by
  have h100 := two_lt_log_100
  have hle : (100 : ℝ) ≤ ((10 ^ 8 : ℕ) : ℝ) := by
    rw [show (100 : ℝ) = ((10 ^ 2 : ℕ) : ℝ) by norm_num]
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)
  exact h100.trans_le (Real.log_le_log (by norm_num) hle)

private lemma theorem2ConstLower_dim3_le_three : theorem2ConstLower dim3Counter ≤ 3 := by
  rw [theorem2ConstLower]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ i.1) = {2} := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.prod_singleton, dim3Counter_2]
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((10 ^ 16 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (one_le_ten_pow 16)
  have h3_le : (3 : ℝ) ≤ ((10 ^ 16 : ℕ) : ℝ) := by
    exact_mod_cast (by
      calc 3 ≤ 10 ^ 1 := by decide
        _ ≤ 10 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega))
  have hrpow_le : ((10 ^ 16 : ℕ) : ℝ) ^ (-Real.sqrt ((10 ^ 16 : ℕ) : ℝ)) ≤ 1 / 3 := by
    have h1 : ((10 ^ 16 : ℕ) : ℝ) ^ (-Real.sqrt ((10 ^ 16 : ℕ) : ℝ)) ≤
        ((10 ^ 16 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_ten_pow 16) (by linarith)
    have h2 : ((10 ^ 16 : ℕ) : ℝ) ^ (-1 : ℝ) = ((10 ^ 16 : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
    rw [h2] at h1
    exact h1.trans (by simpa [one_div] using inv_anti₀ (by norm_num) h3_le)
  have hsub_ge : (2 / 3 : ℝ) ≤ 1 - ((10 ^ 16 : ℕ) : ℝ) ^ (-Real.sqrt ((10 ^ 16 : ℕ) : ℝ)) := by
    linarith
  have hinv_le : (1 - ((10 ^ 16 : ℕ) : ℝ) ^ (-Real.sqrt ((10 ^ 16 : ℕ) : ℝ)))⁻¹ ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hsub_ge
  linarith

private lemma theorem2Threshold_dim3_bounds :
    0 ≤ theorem2Threshold dim3Counter 3 ∧
      theorem2Threshold dim3Counter 3 < 2400 / ((10 ^ 12 : ℕ) : ℝ) := by
  rw [theorem2Threshold]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ i.1) = {1, 2} := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hgrid : (gridSize dim3Counter : ℝ) = 3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2 := by
    have hnat : gridSize dim3Counter = 3 * (10 ^ 12) ^ 2 := by
      rw [gridSize_def, Fin.prod_univ_three, dim3Counter_0, dim3Counter_1, dim3Counter_2]
      rw [mul_assoc, ← pow_add, show 8 + 16 = 12 * 2 by rfl, pow_mul]
    rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn1 : (dim3Counter 1 : ℝ) = ((10 ^ 8 : ℕ) : ℝ) := congrArg Nat.cast dim3Counter_1
  have hn2 : (dim3Counter 2 : ℝ) = ((10 ^ 16 : ℕ) : ℝ) := congrArg Nat.cast dim3Counter_2
  rw [hgrid, hn1, hn2]
  have hlog1 : Real.log ((10 ^ 8 : ℕ) : ℝ) < 20 := by
    rw [natCast_ten_pow 8, Real.log_pow]; norm_num; linarith [log_ten_lt_five_halves]
  have hlog2 : Real.log ((10 ^ 16 : ℕ) : ℝ) < 40 := by
    rw [natCast_ten_pow 16, Real.log_pow]; norm_num; linarith [log_ten_lt_five_halves]
  have hlog1_nn : 0 ≤ Real.log ((10 ^ 8 : ℕ) : ℝ) := Real.log_nonneg (one_le_ten_pow 8)
  have hlog2_nn : 0 ≤ Real.log ((10 ^ 16 : ℕ) : ℝ) := Real.log_nonneg (one_le_ten_pow 16)
  have h10_12_pos : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq_gt : ((10 ^ 12 : ℕ) : ℝ) < Real.sqrt (3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq h10_12_pos.le]
    have h1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  refine ⟨mul_nonneg (div_nonneg (by norm_num) hsq_pos.le) (mul_nonneg hlog1_nn hlog2_nn), ?_⟩
  have hprod_lt : Real.log ((10 ^ 8 : ℕ) : ℝ) * Real.log ((10 ^ 16 : ℕ) : ℝ) < 800 := by
    calc Real.log ((10 ^ 8 : ℕ) : ℝ) * Real.log ((10 ^ 16 : ℕ) : ℝ)
        ≤ 20 * Real.log ((10 ^ 16 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hlog1.le hlog2_nn
      _ < 20 * 40 := mul_lt_mul_of_pos_left hlog2 (by norm_num)
      _ = 800 := by norm_num
  have hdiv_lt : 3 / Real.sqrt (3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2) < 3 / ((10 ^ 12 : ℕ) : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) h10_12_pos hsq_gt
  have hdiv_pos : 0 < 3 / Real.sqrt (3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2) := div_pos (by norm_num) hsq_pos
  calc (3 : ℝ) / Real.sqrt (3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2) *
        (Real.log ((10 ^ 8 : ℕ) : ℝ) * Real.log ((10 ^ 16 : ℕ) : ℝ))
      ≤ (3 / Real.sqrt (3 * ((10 ^ 12 : ℕ) : ℝ) ^ 2)) * 800 :=
        mul_le_mul_of_nonneg_left hprod_lt.le hdiv_pos.le
    _ < (3 / ((10 ^ 12 : ℕ) : ℝ)) * 800 :=
        mul_lt_mul_of_pos_right hdiv_lt (by norm_num)
    _ = 2400 / ((10 ^ 12 : ℕ) : ℝ) := by ring

private lemma dim3Counter_ratio :
    ∀ (i : Fin 3) (hi : 2 ≤ i.1),
      (2 : ℝ) / i.1 ≤ (dim3Counter ⟨i.1 - 1, by omega⟩ : ℝ) / Real.sqrt (dim3Counter i) := by
  intro i hi
  have hi2 : i = 2 := Fin.ext (by omega)
  subst hi2
  have hv : (2 : Fin 3).1 = 2 := rfl
  simp only [hv]
  have h1 : (dim3Counter ⟨2 - 1, by omega⟩ : ℝ) = ((10 ^ 8 : ℕ) : ℝ) := by
    rw [show (⟨2 - 1, by omega⟩ : Fin 3) = 1 from rfl, dim3Counter_1]
  have h2 : Real.sqrt (dim3Counter 2 : ℝ) = ((10 ^ 8 : ℕ) : ℝ) := by
    have h16 : (dim3Counter 2 : ℝ) = ((10 ^ 8 : ℕ) : ℝ) ^ 2 := by
      have hnat : dim3Counter 2 = (10 ^ 8) ^ 2 := by
        rw [dim3Counter_2, ← pow_mul]
      rw [hnat, Nat.cast_pow]
    rw [h16, Real.sqrt_sq (by positivity)]
  rw [h1, h2, div_self (by positivity)]; norm_num

private lemma theorem2TotalEps_dim3_le : theorem2TotalEps dim3Counter 3 ≤ 1 / 100 := by
  rw [theorem2TotalEps]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ i.1) = {1, 2} := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have h10_8_ge : (400 : ℝ) ≤ ((10 ^ 8 : ℕ) : ℝ) := by
    have h400 : (400 : ℕ) ≤ 10 ^ 8 := by decide
    exact_mod_cast h400
  have he1 : theorem2Eps dim3Counter 3 1 ≤ 1 / 200 := by
    simp only [theorem2Eps, Fin.val_one, ↓reduceDIte, lemma6Eps_def]
    have hn1_val : (dim3Counter 1 : ℝ) = ((10 ^ 8 : ℕ) : ℝ) := by rw [dim3Counter_1]
    have hn0_val : (dim3Counter ⟨0, by omega⟩ : ℝ) = 3 := by
      rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, dim3Counter_0]; norm_num
    rw [hn1_val, hn0_val]
    have hinv_le : ((10 ^ 8 : ℕ) : ℝ)⁻¹ ≤ 1 / 400 := by
      simpa [one_div] using inv_anti₀ (by norm_num) h10_8_ge
    have h1 : ((10 ^ 8 : ℕ) : ℝ) ^ (-((3 : ℝ) ^ 2 * Real.log ((10 ^ 8 : ℕ) : ℝ) / 4)) ≤
        1 / 400 := by
      set L : ℝ := Real.log ((10 ^ 8 : ℕ) : ℝ)
      have hL : 2 < L := two_lt_log_ten_pow_eight
      have hexp : -((3 : ℝ) ^ 2 * L / 4) ≤ -1 := by linarith
      calc ((10 ^ 8 : ℕ) : ℝ) ^ (-((3 : ℝ) ^ 2 * L / 4))
          ≤ ((10 ^ 8 : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_ten_pow 8) hexp
        _ = ((10 ^ 8 : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 400 := hinv_le
    have h2 : ((10 ^ 8 : ℕ) : ℝ) ^ (-(((3 : ℝ) - 1) *
        Real.sqrt (((10 ^ 8 : ℕ) : ℝ) / 3))) ≤ 1 / 400 := by
      have h3_le8 : (3 : ℝ) ≤ ((10 ^ 8 : ℕ) : ℝ) := by linarith
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (((10 ^ 8 : ℕ) : ℝ) / 3) :=
        Real.one_le_sqrt.mpr ((one_le_div (by norm_num)).mpr h3_le8)
      calc ((10 ^ 8 : ℕ) : ℝ) ^ (-(((3 : ℝ) - 1) * Real.sqrt (((10 ^ 8 : ℕ) : ℝ) / 3)))
          ≤ ((10 ^ 8 : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_ten_pow 8) (by linarith)
        _ = ((10 ^ 8 : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 400 := hinv_le
    have hmax : max _ _ ≤ (1 / 400 : ℝ) := max_le h1 h2
    exact (mul_le_mul_of_nonneg_left hmax zero_le_two).trans (by norm_num)
  have he2 : theorem2Eps dim3Counter 3 2 ≤ 1 / 200 := by
    have hv : (2 : Fin 3).1 = 2 := rfl
    have hn2_val : (dim3Counter 2 : ℝ) = ((10 ^ 16 : ℕ) : ℝ) := by rw [dim3Counter_2]
    have hn1_val : (dim3Counter ⟨2 - 1, by omega⟩ : ℝ) = ((10 ^ 8 : ℕ) : ℝ) := by
      rw [show (⟨2 - 1, by omega⟩ : Fin 3) = 1 from rfl, dim3Counter_1]
    have h400_le : (400 : ℝ) ≤ ((10 ^ 16 : ℕ) : ℝ) := by
      have h400 : (400 : ℕ) ≤ 10 ^ 16 := by
        calc 400 ≤ 10 ^ 3 := by decide
          _ ≤ 10 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h400
    have hinv_le : ((10 ^ 16 : ℕ) : ℝ)⁻¹ ≤ 1 / 400 := by
      simpa [one_div] using inv_anti₀ (by norm_num) h400_le
    have h1 : (2 : ℝ) * ((10 ^ 16 : ℕ) : ℝ) ^ (1 - Real.log ((10 ^ 16 : ℕ) : ℝ)) ≤
        1 / 400 := by
      have h800_le : (800 : ℝ) ≤ ((10 ^ 16 : ℕ) : ℝ) := by
        have h800 : (800 : ℕ) ≤ 10 ^ 16 := by
          calc 800 ≤ 10 ^ 3 := by decide
            _ ≤ 10 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h800
      have hle8_16 : ((10 ^ 8 : ℕ) : ℝ) ≤ ((10 ^ 16 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ 16)
      have hlog : (2 : ℝ) < Real.log ((10 ^ 16 : ℕ) : ℝ) :=
        two_lt_log_ten_pow_eight.trans_le
          (Real.log_le_log (lt_of_lt_of_le (by norm_num) h10_8_ge) hle8_16)
      have hr : ((10 ^ 16 : ℕ) : ℝ) ^ (1 - Real.log ((10 ^ 16 : ℕ) : ℝ)) ≤
          ((10 ^ 16 : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_ten_pow 16) (by linarith)
      rw [Real.rpow_neg_one] at hr
      have hinv800 : ((10 ^ 16 : ℕ) : ℝ)⁻¹ ≤ 1 / 800 := by
        simpa [one_div] using inv_anti₀ (by norm_num) h800_le
      have hr800 : ((10 ^ 16 : ℕ) : ℝ) ^ (1 - Real.log ((10 ^ 16 : ℕ) : ℝ)) ≤ 1 / 800 :=
        hr.trans hinv800
      exact (mul_le_mul_of_nonneg_left hr800 zero_le_two).trans (by norm_num)
    have h2 : ((10 ^ 16 : ℕ) : ℝ) ^ (1 - (2 : ℝ) * (((10 ^ 8 : ℕ) : ℝ) /
        Real.sqrt ((10 ^ 16 : ℕ) : ℝ))) ≤ 1 / 400 := by
      have hsq : Real.sqrt ((10 ^ 16 : ℕ) : ℝ) = ((10 ^ 8 : ℕ) : ℝ) := by
        have h16 : ((10 ^ 16 : ℕ) : ℝ) = ((10 ^ 8 : ℕ) : ℝ) ^ 2 := by
          have hnat : 10 ^ 16 = (10 ^ 8) ^ 2 := (pow_mul 10 8 2).symm
          rw [hnat, Nat.cast_pow]
        rw [h16, Real.sqrt_sq (by positivity)]
      rw [hsq]
      rw [div_self (by positivity), mul_one,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      exact hinv_le
    have hmax : max _ _ ≤ (1 / 400 : ℝ) := max_le h1 h2
    have hcalc : theorem2Eps dim3Counter 3 2 =
        2 * max ((2 : ℝ) * ((10 ^ 16 : ℕ) : ℝ) ^ (1 - Real.log ((10 ^ 16 : ℕ) : ℝ)))
          (((10 ^ 16 : ℕ) : ℝ) ^ (1 - (2 : ℝ) * (((10 ^ 8 : ℕ) : ℝ) /
            Real.sqrt ((10 ^ 16 : ℕ) : ℝ)))) := by
      dsimp only [theorem2Eps]
      split_ifs
      · exfalso; omega
      · simp only [hv, Nat.cast_ofNat, hn2_val, hn1_val]
      · exfalso; omega
    rw [hcalc]
    exact (mul_le_mul_of_nonneg_left hmax zero_le_two).trans (by norm_num)
  exact (add_le_add he1 he2).trans_eq (by norm_num)

private lemma theorem2Threshold_dim3_le_one : theorem2Threshold dim3Counter 3 ≤ 1 := by
  have hp1 := theorem2Threshold_dim3_bounds.2
  have hlt : (2400 : ℝ) ≤ ((10 ^ 12 : ℕ) : ℝ) := by
    have h2400 : (2400 : ℕ) ≤ 10 ^ 12 := by
      calc 2400 ≤ 10 ^ 4 := by decide
        _ ≤ 10 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h2400
  have h10_pos : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
  exact hp1.le.trans ((div_le_one h10_pos).mpr hlt)

/-- Non-vacuity witness for Theorem 2 (`general_hp`) in dimension $d = 3$: `dim3Counter = ![3,
10^8, 10^16]`, `C = 3`, and `p = theorem2Threshold dim3Counter 3` satisfy every hypothesis of
Theorem 2, including the ratio condition $n_2 / \sqrt{n_3} = 1 \ge 2 / (3 - 1)$ and the constant
lower bound $C \ge 2(1 - n_3^{-\sqrt{n_3}})^{-1}$. -/
theorem theorem2_hypotheses_inhabited_dim3 :
    ∃ (n : Fin 3 → ℕ) (C : ℝ) (p : unitInterval),
      (∀ i : Fin 3, 3 ≤ n i) ∧
      (∀ i j : Fin 3, i ≤ j → n i ≤ n j) ∧
      (∀ (i : Fin 3) (hi : 2 ≤ i.1),
        (2 : ℝ) / i.1 ≤ (n ⟨i.1 - 1, by omega⟩ : ℝ) / Real.sqrt (n i)) ∧
      theorem2ConstLower n ≤ C ∧
      theorem2Threshold n C ≤ (p : ℝ) := by
  let p : unitInterval :=
    ⟨theorem2Threshold dim3Counter 3, theorem2Threshold_dim3_bounds.1,
      theorem2Threshold_dim3_le_one⟩
  exact ⟨dim3Counter, 3, p, dim3Counter_ge_three, dim3Counter_mono, dim3Counter_ratio,
    theorem2ConstLower_dim3_le_three, le_rfl⟩

/-- Disproof of Theorem 2 (`general_hp`, `main.tex:734-753`, `arXiv:2511.06062v1`) in dimension
$d = 3$ (where the ratio hypothesis $n_{i-1}/\sqrt{n_i} \ge 2/(i-1)$ is non-vacuous): for
`n = ![3, 10^8, 10^16]`, `C = 3`, and `p = theorem2Threshold n 3`, a single unobserved mode-3 slice
occurs with probability $(1 - p)^{3 \cdot 10^8} > 1 / 4$, whereas
`theorem2TotalEps n 3 ≤ 1 / 100`. -/
theorem not_theorem2_general_hp_dim3 :
    ¬ (∀ (n : Fin 3 → ℕ) (C : ℝ) (p : unitInterval),
      (∀ i : Fin 3, 3 ≤ n i) →
      (∀ i j : Fin 3, i ≤ j → n i ≤ n j) →
      (∀ (i : Fin 3) (hi : 2 ≤ i.1),
        (2 : ℝ) / i.1 ≤ (n ⟨i.1 - 1, by omega⟩ : ℝ) / Real.sqrt (n i)) →
      theorem2ConstLower n ≤ C →
      theorem2Threshold n C ≤ (p : ℝ) →
      1 - theorem2TotalEps n C ≤
        (setBer((Set.univ : Set (TensorGrid n)), p)).real
          {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset}) := by
  classical
  intro hClaim
  have hp1 := theorem2Threshold_dim3_bounds.2
  let p : unitInterval :=
    ⟨theorem2Threshold dim3Counter 3, theorem2Threshold_dim3_bounds.1,
      theorem2Threshold_dim3_le_one⟩
  have hlower := hClaim dim3Counter 3 p dim3Counter_ge_three dim3Counter_mono dim3Counter_ratio
    theorem2ConstLower_dim3_le_three le_rfl
  have hn : ∀ k : Fin 3, 0 < dim3Counter k := fun k ↦ by
    have := dim3Counter_ge_three k; omega
  have hsubA :
      {S : Set (TensorGrid dim3Counter) | SatisfiesAProp (Set.toFinite S).toFinset} ⊆
        {S : Set (TensorGrid dim3Counter) |
          SatisfiesUniqueRecovery (Set.toFinite S).toFinset} :=
    fun S hA ↦ (propagation_implication_chain (by omega) hn _).2.2.2
      (hA.satisfiesSRProp (by omega) hn).satisfiesSProp.satisfiesGSProp
  have hv0 : 0 < dim3Counter 2 := hn 2
  let f : Fin (3 * 10 ^ 8) → TensorGrid dim3Counter := fun t k ↦
    if h0 : k.1 = 0 then ⟨t.1 / 10 ^ 8, by
      have h0eq : dim3Counter k = 3 := by
        have hk : k = 0 := Fin.ext h0
        rw [hk, dim3Counter_0]
      rw [h0eq]
      exact Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using t.2)⟩
    else if h1 : k.1 = 1 then ⟨t.1 % 10 ^ 8, by
      have h1eq : dim3Counter k = 10 ^ 8 := by
        have hk : k = 1 := Fin.ext h1
        rw [hk, dim3Counter_1]
      rw [h1eq]
      exact Nat.mod_lt t.1 (Nat.pow_pos (by omega))⟩
    else ⟨0, hv0.trans_le (by
      have hk2 : k = 2 := Fin.ext (by omega)
      rw [hk2])⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have h0 : t₁.1 / 10 ^ 8 = t₂.1 / 10 ^ 8 := congrArg Fin.val (congrFun h 0)
    have h1 : t₁.1 % 10 ^ 8 = t₂.1 % 10 ^ 8 := congrArg Fin.val (congrFun h 1)
    apply Fin.ext
    rw [← Nat.div_add_mod t₁.1 (10 ^ 8), ← Nat.div_add_mod t₂.1 (10 ^ 8), h0, h1]
  have hf_coord : ∀ t : Fin (3 * 10 ^ 8), f t 2 = ⟨0, hv0⟩ := fun _ ↦ rfl
  have hf_surj : ∀ α : TensorGrid dim3Counter, α 2 = ⟨0, hv0⟩ →
      ∃ t : Fin (3 * 10 ^ 8), f t = α := fun α hα ↦ by
    have ha0 : (α 0).1 < 3 := by simpa only [dim3Counter_0] using (α 0).2
    have ha1 : (α 1).1 < 10 ^ 8 := by simpa only [dim3Counter_1] using (α 1).2
    have ht_lt : (α 0).1 * 10 ^ 8 + (α 1).1 < 3 * 10 ^ 8 := by
      have h10pos : 0 < 10 ^ 8 := Nat.pow_pos (by omega)
      nlinarith
    refine ⟨⟨(α 0).1 * 10 ^ 8 + (α 1).1, ht_lt⟩, ?_⟩
    funext k
    fin_cases k
    · apply Fin.ext
      change ((α 0).1 * 10 ^ 8 + (α 1).1) / 10 ^ 8 = (α 0).1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
        Nat.div_eq_of_lt ha1, zero_add]
    · apply Fin.ext
      change ((α 0).1 * 10 ^ 8 + (α 1).1) % 10 ^ 8 = (α 1).1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha1]
    · exact hα.symm
  have hupper := (measureReal_mono hsubA (measure_ne_top _ _)).trans
    (prob_uniqueRecovery_le_one_sub_disjoint_slice hn p (2 : Fin 3) ⟨0, hv0⟩ f
      hf_inj hf_coord hf_surj)
  have hfail_gt : (1 / 4 : ℝ) < (1 - (p : ℝ)) ^ (3 * 10 ^ 8) := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(p : ℝ) by linarith [p.2.2]) (3 * 10 ^ 8)
    have hp_val : (p : ℝ) < 2400 / ((10 ^ 12 : ℕ) : ℝ) := hp1
    have hlin : (1 / 4 : ℝ) < 1 - ((3 * 10 ^ 8 : ℕ) : ℝ) * (p : ℝ) := by
      have hmul : ((3 * 10 ^ 8 : ℕ) : ℝ) * (p : ℝ) <
          ((3 * 10 ^ 8 : ℕ) : ℝ) * (2400 / ((10 ^ 12 : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hp_val (by positivity)
      have hbound : ((3 * 10 ^ 8 : ℕ) : ℝ) * (2400 / ((10 ^ 12 : ℕ) : ℝ)) < 3 / 4 := by
        have h12 : ((10 ^ 12 : ℕ) : ℝ) = ((10 ^ 8 : ℕ) : ℝ) * 10000 := by
          have hnat : 10 ^ 12 = 10 ^ 8 * 10 ^ 4 := (pow_add 10 8 4).symm
          have h10000 : (10 ^ 4 : ℕ) = 10000 := by decide
          rw [hnat, Nat.cast_mul, h10000, Nat.cast_ofNat]
        have h38 : ((3 * 10 ^ 8 : ℕ) : ℝ) = 3 * ((10 ^ 8 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
        have hpos8 : ((10 ^ 8 : ℕ) : ℝ) ≠ 0 := by positivity
        have hid : ((3 * 10 ^ 8 : ℕ) : ℝ) * (2400 / ((10 ^ 12 : ℕ) : ℝ)) = (72 : ℝ) / 100 := by
          rw [h12, h38]; field_simp; ring
        linarith
      linarith
    calc (1 / 4 : ℝ) < 1 - ((3 * 10 ^ 8 : ℕ) : ℝ) * (p : ℝ) := hlin
      _ = 1 + ((3 * 10 ^ 8 : ℕ) : ℝ) * (-(p : ℝ)) := by rw [mul_neg, sub_eq_add_neg]
      _ ≤ (1 + (-(p : ℝ))) ^ (3 * 10 ^ 8) := hbern
      _ = (1 - (p : ℝ)) ^ (3 * 10 ^ 8) := by rw [← sub_eq_add_neg]
  have hchain : 1 - theorem2TotalEps dim3Counter 3 ≤ 1 - (1 - (p : ℝ)) ^ (3 * 10 ^ 8) :=
    hlower.trans hupper
  have h1 : (1 - (p : ℝ)) ^ (3 * 10 ^ 8) ≤ theorem2TotalEps dim3Counter 3 :=
    (sub_le_sub_iff_left (1 : ℝ)).mp hchain
  exact absurd (hfail_gt.trans_le (h1.trans theorem2TotalEps_dim3_le)) (by norm_num)

/-- Disproof of Theorem 2 (`general_hp`, `main.tex:734-753`, `arXiv:2511.06062v1`) for general
dimensions $d \ge 2$ on `ProbabilityTheory.setBernoulli`. -/
theorem not_theorem2_general_hp :
    ¬ (∀ (d : ℕ) (_hd : 2 ≤ d) (n : Fin d → ℕ) (C : ℝ) (p : unitInterval),
      (∀ i : Fin d, 3 ≤ n i) →
      (∀ i j : Fin d, i ≤ j → n i ≤ n j) →
      (∀ (i : Fin d) (hi : 2 ≤ i.1),
        (2 : ℝ) / i.1 ≤ (n ⟨i.1 - 1, by omega⟩ : ℝ) / Real.sqrt (n i)) →
      theorem2ConstLower n ≤ C →
      theorem2Threshold n C ≤ (p : ℝ) →
      1 - theorem2TotalEps n C ≤
        (setBer((Set.univ : Set (TensorGrid n)), p)).real
          {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset}) :=
  fun h ↦ not_theorem2_general_hp_dim3 (h 3 (by omega))

end Papers.arxiv_2511_06062
