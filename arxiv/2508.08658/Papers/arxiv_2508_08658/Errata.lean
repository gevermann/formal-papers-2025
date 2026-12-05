module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08658.NonVacuity

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples: Convergence Analysis (`arXiv:2508.08658`)

Machine-checked counterexamples on genuine `AssumptionOne`, `AssumptionTwo`, `PropertyOne`, and
`PropertyTwo` instances disproving the three convergence-analysis discrepancies in
`main.tex` (with aggregation-rule counterexamples formalized in
`ErrataAggregation.lean`).

All declarations lie strictly inside `Papers.arxiv_2508_08658` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `erratum_violation_factor_t2`: disproves Eq. `\eqref{proof-t2-23}` (`main.tex:740-748`, factor
  `M / (2 H - M)` is negative when `2 H < M`).
- `erratum_lemma5_squared_rho_chi`: disproves Lemma 5 (`\label{lemma5}`, `\eqref{l5}`,
  `main.tex:958-967`, factor `4 ρ² H + χ²` fails at `t = 1`).
- `erratum_lemma9_unaveraged_sum`: disproves Lemma 9 (`\label{lemma9}`, `\eqref{l9}`,
  `main.tex:2327-2335`, unaveraged sum of dual squares fails at `t = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Erratum 1: Violation Factor `M / (2H - M)` in `\eqref{proof-t2-23}` -/

section Erratum1

/-- Disproof of Eq. `\eqref{proof-t2-23}` (`main.tex:740-748`): when `2 H ≤ M` (here `H = 2`,
`M = 5`), `M / (2 H - M) = -5 < 0`, making the literal claimed upper bound strictly negative while
every hypothesis of Theorem 2 holds. -/
theorem erratum_violation_factor_t2 :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (H : Finset (Fin 5))
      (Ω : Fin 5 → Set (EuclideanSpace ℝ (Fin 1)))
      (C : Fin 5 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix (Fin 5) (Fin 5) ℝ) (E : Matrix ↥H ↥H ℝ)
      (agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 5 → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1))
      (byzMsg : ℕ → ↥H → Fin 5 → EuclideanSpace ℝ (Fin 1))
      (F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ) (T : ℕ)
      (Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin 1)),
      PropertyOne G H agg ρ E ∧ PropertyTwo G H agg ∧
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧ AssumptionTwo G H Etilde E κtilde κ ∧
      D 0 = 0 ∧ 0 < α ∧ 0 < β ∧ 0 < θ ∧ β * θ < 1 ∧ 1 ≤ T ∧
      ρ ≤ (1 - κ) ^ 2 / (64 * (H.card : ℝ)) ∧
      (∀ t ∈ Finset.Icc 1 T, IsInstOptimal H Ω C (Gbenign H D) t (Pstar t)) ∧
      (∀ i : ↥H, Pstar 0 i ∈ Ω i.1) ∧
      let eps := alg2Eps H κ ρ
      let M := (Fintype.card (Fin 5) : ℝ)
      let Hc := (H.card : ℝ)
      let rhs := (M / (2 * Hc - M)) * (2 * Hc * θ * (T : ℝ) + 2 * Hc / β) *
        ((R / α) * ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ +
          (1 / (2 * α)) * ∑ i : ↥H,
            ‖alg2Primal H Ω C D agg byzMsg α β θ 1 i - Pstar 0 i‖ ^ 2 +
          φ ^ 2 * Hc * α * (T : ℝ) +
          (4 * Hc ^ 3 * ψ ^ 2 / (eps * Real.sqrt eps * M ^ 2) +
            Hc ^ 3 * ψ ^ 2 / M ^ 2 + ψ ^ 2 * Hc) * β * (T : ℝ) +
          Hc * ψ ^ 2 / M ^ 2 * (α * (T : ℝ) / θ ^ 2) +
          2 * Hc * F * (T : ℝ) +
          (1 + 1 / eps ^ 3) * (4 * ρ * Hc + skewness H E) *
            (8 * Hc ^ 3 * ψ ^ 2 / M ^ 2) * ((T : ℝ) / θ))
      ¬ (constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ^ 2 ≤
          rhs) := by
  let H : Finset (Fin 5) := {0, 1}
  have hH_ne : H.Nonempty := ⟨0, by simp [H]⟩
  have hH_card : H.card = 2 := by decide
  let E : Matrix ↥H ↥H ℝ := avgMat ↥H
  have hE_ds : E ∈ doublyStochastic ℝ ↥H := by
    rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
      Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
    refine ⟨⟨fun _ _ ↦ by simp [E, avgMat_apply], fun i ↦ ?_⟩,
      ⟨fun _ _ ↦ by simp [E, avgMat_apply], fun j ↦ ?_⟩⟩
    · dsimp only [E]
      simp only [avgMat_apply, Fintype.card_coe, hH_card, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      norm_num
    · dsimp only [E]
      simp only [avgMat_apply, Fintype.card_coe, hH_card, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      norm_num
  have hE_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE_ds).1
  have hκ0 : l2OpNorm (E - avgMat ↥H * E) ^ 2 = 0 := by
    have hmul : avgMat ↥H * E = E := by
      have : Nonempty ↥H := ⟨⟨0, by simp [H]⟩⟩
      dsimp only [E]; rw [avgMat_mul_self]
    rw [hmul, sub_self, l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in simp
  have hA2 := assumptionTwo_top_avgMat H hH_ne E hE_row (by rw [hκ0]; exact zero_lt_one)
  rw [hκ0] at hA2
  have hagg := weightedAgg_propertyOne_two (d := 1) (⊤ : SimpleGraph (Fin 5)) H E
    (fun i j _ ↦ ⟨by simp [E, avgMat_apply, hH_card], by norm_num [E, avgMat_apply, hH_card]⟩)
    (fun i j hj ↦ absurd ((mem_benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H i j).mpr
      ((eq_or_ne j i).elim .inr fun hne ↦ .inl (Subtype.coe_ne_coe.mpr hne.symm))) hj)
    (fun i ↦ (Matrix.mem_rowStochastic_iff_sum.mp hE_row).2 i)
  have hA1 := assumptionOne_closedBall_linear1 (V := Fin 5) H (fun _ ↦ 0)
    (r := 1) (φ := 1) (F := 1) (ψTilde := 1) (ψ := 1)
    one_pos one_pos one_pos one_pos one_pos
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by norm_num) (by norm_num [hH_card])
  let Ω : Fin 5 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
  let C : Fin 5 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let D : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 5 → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
    fun i selfVal msg ↦ ∑ j : ↥H, E i j • (if j = i then selfVal else msg j.1)
  let byzMsg : ℕ → ↥H → Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  refine ⟨⊤, inferInstance, H, Ω, C, D, avgMat (Fin 5), E, agg, byzMsg,
    1, 2, 1, 1, 1, 0, 0, 0, 1, 1, 1 / 2, 1, fun _ _ ↦ 0,
    hagg.1, hagg.2, ?_, hA2, rfl, one_pos, one_pos, by norm_num, by norm_num, le_rfl,
    by norm_num [hH_card], ?_, fun _ ↦ Metric.mem_closedBall_self zero_le_one, ?_⟩
  · simpa using hA1
  · intro t _
    refine ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, by simp [Gbenign_def, D],
      fun _ _ _ ↦ le_rfl⟩
  · intro eps M Hc rhs hle
    have heps : eps = 1 := by simp [eps, alg2Eps_def]
    have hM : M = 5 := by simp [M]
    have hHc : Hc = 2 := by simp [Hc, hH_card]
    have hneg : M / (2 * Hc - M) = -5 := by rw [hM, hHc]; norm_num
    have hfac1 : 2 * Hc * (1 / 2 : ℝ) * (1 : ℕ) + 2 * Hc / (1 : ℝ) = 6 := by rw [hHc]; norm_num
    have hbig : 0 < (2 / 1 : ℝ) * ∑ t ∈ Finset.Icc 1 1, ∑ i : ↥H,
          ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ +
        (1 / (2 * 1)) * ∑ i : ↥H, ‖alg2Primal H Ω C D agg byzMsg 1 1 (1 / 2) 1 i - 0‖ ^ 2 +
        1 ^ 2 * Hc * 1 * (1 : ℕ) +
        (4 * Hc ^ 3 * 1 ^ 2 / (eps * Real.sqrt eps * M ^ 2) +
          Hc ^ 3 * 1 ^ 2 / M ^ 2 + 1 ^ 2 * Hc) * 1 * (1 : ℕ) +
        Hc * 1 ^ 2 / M ^ 2 * (1 * (1 : ℕ) / (1 / 2 : ℝ) ^ 2) +
        2 * Hc * 1 * (1 : ℕ) +
        (1 + 1 / eps ^ 3) * (4 * 0 * Hc + skewness H E) *
          (8 * Hc ^ 3 * 1 ^ 2 / M ^ 2) * ((1 : ℕ) / (1 / 2 : ℝ)) := by
      have h1 : 0 ≤ (2 / 1 : ℝ) * ∑ t ∈ Finset.Icc 1 1, ∑ i : ↥H,
          ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ := by simp
      have h2 : 0 ≤ (1 / (2 * 1 : ℝ)) * ∑ i : ↥H,
          ‖alg2Primal H Ω C D agg byzMsg 1 1 (1 / 2) 1 i - 0‖ ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsk : 0 ≤ skewness H E := skewness_nonneg H E
      rw [heps, hM, hHc]
      simp only [Nat.cast_one, Real.sqrt_one]
      positivity
    have hrhs_neg : rhs < 0 := by
      dsimp only [rhs]; rw [hneg, hfac1]
      exact mul_neg_of_neg_of_pos (by norm_num) hbig
    linarith [sq_nonneg (constraintViolation H (Gbenign H D)
      (alg2Primal H Ω C D agg byzMsg 1 1 (1 / 2)) 1)]

end Erratum1

/-! ### 2. Erratum 2: Squared `(4 ρ² H + χ²)` Factor in Lemma 5 (`\eqref{l5}`) -/

section Erratum2

private noncomputable def lem5H : Finset (Fin 3) := {0, 1}

private lemma lem5H_card : lem5H.card = 2 := by decide

private lemma lem5H_mem_cases (i : ↥lem5H) : i.1 = 0 ∨ i.1 = 1 := by
  have hi := i.2
  simp only [lem5H, Finset.mem_insert, Finset.mem_singleton] at hi
  exact hi

private noncomputable def lem5E : Matrix ↥lem5H ↥lem5H ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then (if j.1 = 0 then 11 / 20 else 9 / 20) else 1 / 2

private noncomputable def lem5I0 : ↥lem5H := ⟨0, by simp [lem5H]⟩

private noncomputable def lem5I1 : ↥lem5H := ⟨1, by simp [lem5H]⟩

private lemma lem5I0_val : lem5I0.1 = 0 := rfl

private lemma lem5I1_val : lem5I1.1 = 1 := rfl

private lemma lem5H_univ : (Finset.univ : Finset ↥lem5H) = {lem5I0, lem5I1} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
    Subtype.ext_iff]
  exact lem5H_mem_cases x

private lemma lem5I0_ne : lem5I0 ≠ lem5I1 := by simp [lem5I0, lem5I1, Subtype.ext_iff]

private lemma lem5E_rowStochastic : lem5E ∈ Matrix.rowStochastic ℝ ↥lem5H := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [lem5E]
    rcases lem5H_mem_cases i with hi | hi <;> rcases lem5H_mem_cases j with hj | hj <;>
      simp [hi, hj] <;> norm_num
  · rw [lem5H_univ, Finset.sum_pair lem5I0_ne]
    rcases lem5H_mem_cases i with hi | hi <;>
      simp [lem5E, lem5I0_val, lem5I1_val, hi] <;> norm_num

private lemma lem5E_skewness : skewness lem5H lem5E = 1 / 400 := by
  rw [skewness_def, lem5H_card, lem5H_univ, Finset.sum_pair lem5I0_ne]
  simp_rw [Finset.sum_pair lem5I0_ne]
  simp only [lem5E, Matrix.of_apply, lem5I0_val, lem5I1_val]
  norm_num

private lemma lem5E_kappa_le : l2OpNorm (lem5E - avgMat ↥lem5H * lem5E) ^ 2 ≤ 1 / 400 := by
  have hcard : Fintype.card ↥lem5H = 2 := by rw [Fintype.card_coe, lem5H_card]
  have h_le := pow_le_pow_left₀ (l2OpNorm_nonneg _)
    (l2OpNorm_le_frobNorm (lem5E - avgMat ↥lem5H * lem5E)) 2
  refine h_le.trans ?_
  rw [frobNorm_sq_eq_sum]
  simp_rw [Matrix.sub_apply, Matrix.mul_apply, avgMat_apply, hcard, lem5H_univ,
    Finset.sum_pair lem5I0_ne]
  simp only [lem5E, Matrix.of_apply, lem5I0_val, lem5I1_val]
  norm_num

/-- Disproof of Lemma 5 (`\label{lemma5}`, Eq. `\eqref{l5}`, `main.tex:958-967`): on `K₃` with
`H = {0, 1}`, `ρ = 0`, `χ = 1 / 400`, `β = 1 / 1000`, `θ = 1 / 10`, at `t = 1` the literal
`(4 ρ² H + χ²)` RHS fails while `ByzantineLemmas.lemma_four` (with `4 ρ H + χ`) holds. -/
theorem erratum_lemma5_squared_rho_chi :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (H : Finset (Fin 3))
      (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)))
      (C : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix (Fin 3) (Fin 3) ℝ) (E : Matrix ↥H ↥H ℝ)
      (agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 3 → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1))
      (byzMsg : ℕ → ↥H → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ) (lam : EuclideanSpace ℝ (Fin 1)),
      PropertyOne G H agg ρ E ∧ PropertyTwo G H agg ∧
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧ AssumptionTwo G H Etilde E κtilde κ ∧
      D 0 = 0 ∧ 0 < α ∧ 0 < β ∧ 0 < θ ∧ β * θ < 1 ∧
      0 ≤ ρ ∧ ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ)) ∧
      let eps := alg2Eps H κ ρ
      let M := (Fintype.card (Fin 3) : ℝ)
      let Hc := (H.card : ℝ)
      let lamBar1 := avgVec (alg2Dual H Ω C D agg byzMsg α β θ 1)
      let lamBar2 := avgVec (alg2Dual H Ω C D agg byzMsg α β θ 2)
      let delta1 := Hc * ‖lamBar2 - lam‖ ^ 2 - Hc * ‖lamBar1 - lam‖ ^ 2
      ¬ ((1 - β * θ) / (2 * β) * delta1 ≤
          (Hc / M) * ∑ i : ↥H, ⟪lamBar1,
            Gbenign H D 1 (alg2Primal H Ω C D agg byzMsg α β θ 1 i)⟫_ℝ -
          (Hc / M) * ∑ i : ↥H, ⟪lam, Gbenign H D 1 (alg2Primal H Ω C D agg byzMsg α β θ 1 i)⟫_ℝ +
          (θ * Hc / 2) * ‖lam‖ ^ 2 + Hc ^ 3 * ψ ^ 2 * β / M ^ 2 + ψ ^ 2 * Hc * β +
          (1 + 1 / eps ^ 3) * (4 * ρ ^ 2 * Hc + skewness H E ^ 2) *
            (8 * Hc ^ 3 * ψ ^ 2 / (M ^ 2 * θ))) := by
  let H := lem5H
  have hH_ne : H.Nonempty := ⟨0, by simp [H, lem5H]⟩
  let i0 : ↥H := lem5I0
  let i1 : ↥H := lem5I1
  have huniv : (Finset.univ : Finset ↥H) = {i0, i1} := lem5H_univ
  have hne : i0 ≠ i1 := lem5I0_ne
  have hκ_lt : l2OpNorm (lem5E - avgMat ↥H * lem5E) ^ 2 < 1 :=
    lem5E_kappa_le.trans_lt (by norm_num)
  have hA2 := assumptionTwo_top_avgMat H hH_ne lem5E lem5E_rowStochastic hκ_lt
  have hE_pos : ∀ i j : ↥H, j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 3)) H i →
      0 < lem5E i j ∧ lem5E i j ≤ 1 := fun i j _ ↦ by
    dsimp [lem5E]
    rcases lem5H_mem_cases i with hi | hi <;> rcases lem5H_mem_cases j with hj | hj <;>
      simp [hi, hj] <;> norm_num
  have hagg := weightedAgg_propertyOne_two (d := 1) (⊤ : SimpleGraph (Fin 3)) H lem5E hE_pos
    (fun i j hj ↦ absurd ((mem_benignClosedNbrs (⊤ : SimpleGraph (Fin 3)) H i j).mpr
      ((eq_or_ne j i).elim .inr fun hn ↦ .inl (Subtype.coe_ne_coe.mpr hn.symm))) hj)
    (fun i ↦ (Matrix.mem_rowStochastic_iff_sum.mp lem5E_rowStochastic).2 i)
  let c : Fin 3 → ℝ := fun k ↦ if k = 0 then -1 else if k = 1 then 1 else 0
  have hc_bd : ∀ k : Fin 3, |c k| ≤ 1 := fun k ↦ by fin_cases k <;> simp [c]
  have hA1 := assumptionOne_closedBall_linear1 H c (r := 1) (φ := 1) (F := 1)
    (ψTilde := 1 / 3) (ψ := 1 / 2) one_pos one_pos one_pos (by norm_num) (by norm_num)
    hc_bd (fun k ↦ by simpa using hc_bd k) (by norm_num) (by norm_num [H, lem5H_card])
  let Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
  let C : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ P ↦ c i * P.ofLp 0
  let D : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 3 → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
    fun i selfVal msg ↦ ∑ j : ↥H, lem5E i j • (if j = i then selfVal else msg j.1)
  let byzMsg : ℕ → ↥H → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  have hρ_bd : (0 : ℝ) < (1 - l2OpNorm (lem5E - avgMat ↥H * lem5E) ^ 2) ^ 2 /
      (64 * (H.card : ℝ)) := by
    have h1 : (0 : ℝ) < 1 - l2OpNorm (lem5E - avgMat ↥H * lem5E) ^ 2 := sub_pos.mpr hκ_lt
    have hH0 : (0 : ℝ) < (H.card : ℝ) := by norm_num [H, lem5H_card]
    positivity
  refine ⟨⊤, inferInstance, H, Ω, C, D, avgMat (Fin 3), lem5E, agg, byzMsg,
    1, 2, 1, 1 / 3, 1 / 2, 0, l2OpNorm (lem5E - avgMat ↥H * lem5E) ^ 2, 0, 1, 1 / 1000, 1 / 10,
    vec1 (-(1 / 6)), hagg.1, hagg.2, by simpa using hA1, hA2, rfl, one_pos, by norm_num,
    by norm_num, by norm_num, le_rfl, hρ_bd, ?_⟩
  have hP1_0 : alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i0 = vec1 1 := by
    rw [alg2Primal_succ, alg2Primal_zero, alg2Dual_zero, primalStep_def]
    dsimp only [Ω, C, i0]
    rw [lem5I0_val, linear1_gradient (c 0), show c 0 = -1 by simp [c], smul_zero, add_zero,
      one_smul, zero_sub, vec1_neg, neg_neg]
    exact metricProj_closedBall_vec1_ge zero_le_one le_rfl
  have hP1_1 : alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i1 = vec1 (-1) := by
    rw [alg2Primal_succ, alg2Primal_zero, alg2Dual_zero, primalStep_def]
    dsimp only [Ω, C, i1]
    rw [lem5I1_val, linear1_gradient (c 1), show c 1 = 1 by simp [c], smul_zero, add_zero,
      one_smul, zero_sub, vec1_neg]
    exact metricProj_closedBall_vec1_le zero_le_one le_rfl
  have hlam1 : ∀ i : ↥H, alg2Dual H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i = 0 :=
    fun i ↦ alg2Dual_one Ω C rfl hagg.2 byzMsg 1 (1 / 1000) (1 / 10) i
  have hlamBar1 : avgVec (alg2Dual H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1) = 0 := by
    rw [avgVec_def, Finset.sum_eq_zero fun i _ ↦ hlam1 i, smul_zero]
  have hG_sum : ∑ i : ↥H, Gbenign H D 1 (alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i) =
      0 := by
    rw [huniv, Finset.sum_pair hne, Gbenign_def, Gbenign_def, hP1_0, hP1_1]
    simp [D, vec1_add, vec1_smul, vec1_zero]
  have hhalf_0 : alg2DualHalf H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i0 = vec1 (1 / 3000) := by
    rw [alg2DualHalf_def, hlam1, Gtilde_def, hP1_0]
    simp only [D, sub_zero, smul_zero, zero_add, Fintype.card_fin]
    rw [vec1_smul, vec1_smul]; norm_num
  have hhalf_1 : alg2DualHalf H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i1 =
      vec1 (-(1 / 3000)) := by
    rw [alg2DualHalf_def, hlam1, Gtilde_def, hP1_1]
    simp only [D, sub_zero, smul_zero, zero_add, Fintype.card_fin]
    rw [vec1_smul, vec1_smul]; norm_num
  have hlam2_0 : alg2Dual H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 2 i0 = vec1 (1 / 30000) := by
    rw [alg2Dual_succ]
    change ∑ j : ↥H, lem5E i0 j • (if j = i0 then _ else _) = vec1 (1 / 30000)
    rw [huniv, Finset.sum_pair hne]
    simp only [eq_self, eq_false hne.symm, ↓reduceIte]
    rw [alg2Received_benign, hhalf_0, hhalf_1]
    dsimp only [i0, i1]
    simp only [lem5E, Matrix.of_apply, lem5I0_val, lem5I1_val]
    rw [vec1_smul, vec1_smul, vec1_add]; congr 1; norm_num
  have hlam2_1 : alg2Dual H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 2 i1 = 0 := by
    rw [alg2Dual_succ]
    change ∑ j : ↥H, lem5E i1 j • (if j = i1 then _ else _) = 0
    rw [huniv, Finset.sum_pair hne]
    simp only [eq_false hne, eq_self, ↓reduceIte]
    rw [alg2Received_benign, hhalf_0, hhalf_1]
    dsimp only [i0, i1]
    simp only [lem5E, Matrix.of_apply, lem5I0_val, lem5I1_val]
    rw [vec1_smul, vec1_smul, vec1_add, ← vec1_zero]
    congr 1; norm_num
  have hlamBar2 : avgVec (alg2Dual H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 2) =
      vec1 (1 / 60000) := by
    rw [avgVec_def, huniv, Finset.sum_pair hne, Fintype.card_coe, lem5H_card, hlam2_0, hlam2_1,
      add_zero, vec1_smul]
    norm_num
  intro eps M Hc lamBar1 lamBar2 delta1 hle
  have hL : (1 - (1 / 1000 : ℝ) * (1 / 10)) / (2 * (1 / 1000)) * delta1 > 55 / 10000 := by
    have hlb1 : lamBar1 = 0 := hlamBar1
    have hlb2 : lamBar2 = vec1 (1 / 60000) := hlamBar2
    have hHc : Hc = 2 := by simp [Hc, H, lem5H_card]
    dsimp only [delta1]
    rw [hlb1, hlb2, hHc, zero_sub, norm_neg, vec1_sub, norm_vec1_sq, norm_vec1_sq]
    norm_num
  have heps_lb : (399 / 400 : ℝ) ≤ eps := by
    dsimp only [eps]
    rw [alg2Eps_def, zero_mul, Real.sqrt_zero, mul_zero, sub_zero]
    linarith [lem5E_kappa_le]
  have heps_inv : 1 + 1 / eps ^ 3 ≤ 3 := by
    have h1 : (399 / 400 : ℝ) ^ 3 ≤ eps ^ 3 := pow_le_pow_left₀ (by norm_num) heps_lb 3
    have h2 : 1 / eps ^ 3 ≤ 1 / (399 / 400 : ℝ) ^ 3 :=
      one_div_le_one_div_of_le (by norm_num) h1
    linarith [show (1 / (399 / 400 : ℝ) ^ 3) ≤ 2 by norm_num]
  have hR_bound : (Hc / M) * ∑ i : ↥H, ⟪lamBar1, Gbenign H D 1
        (alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i)⟫_ℝ -
      (Hc / M) * ∑ i : ↥H, ⟪vec1 (-(1 / 6)), Gbenign H D 1
        (alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i)⟫_ℝ +
      ((1 / 10 : ℝ) * Hc / 2) * ‖vec1 (-(1 / 6))‖ ^ 2 +
      Hc ^ 3 * (1 / 2) ^ 2 * (1 / 1000) / M ^ 2 + (1 / 2) ^ 2 * Hc * (1 / 1000) +
      (1 + 1 / eps ^ 3) * (4 * (0 : ℝ) ^ 2 * Hc + skewness H lem5E ^ 2) *
        (8 * Hc ^ 3 * (1 / 2) ^ 2 / (M ^ 2 * (1 / 10))) < 50 / 10000 := by
    have hlb1 : lamBar1 = 0 := hlamBar1
    have ht1 : ∑ i : ↥H, ⟪lamBar1, Gbenign H D 1
        (alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i)⟫_ℝ = 0 := by
      simp [hlb1]
    have ht2 : ∑ i : ↥H, ⟪vec1 (-(1 / 6)), Gbenign H D 1
        (alg2Primal H Ω C D agg byzMsg 1 (1 / 1000) (1 / 10) 1 i)⟫_ℝ = 0 := by
      rw [← inner_sum, hG_sum, inner_zero_right]
    have hM : M = 3 := by simp [M]
    have hHc : Hc = 2 := by simp [Hc, H, lem5H_card]
    have hsk : skewness H lem5E = 1 / 400 := lem5E_skewness
    rw [ht1, ht2, hM, hHc, hsk, norm_vec1_sq]
    have htail : (1 + 1 / eps ^ 3) * (4 * (0 : ℝ) ^ 2 * 2 + (1 / 400) ^ 2) *
        (8 * 2 ^ 3 * (1 / 2) ^ 2 / (3 ^ 2 * (1 / 10))) ≤ 3 * (1 / 400) ^ 2 * (16 / (9 / 10)) := by
      nlinarith [heps_inv]
    linarith
  linarith

end Erratum2

/-! ### 3. Erratum 5: Unaveraged Dual Sum in Lemma 9 (`\eqref{l9}`) -/

section Erratum5

private noncomputable def lem9Etilde : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![99 / 100, 1 / 100], ![1 / 100, 99 / 100]]

private lemma lem9Etilde_ds : lem9Etilde ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j ↦ ?_, fun j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num [lem9Etilde]
  · fin_cases i <;> simp [lem9Etilde, Fin.sum_univ_two] <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [lem9Etilde]
  · fin_cases j <;> simp [lem9Etilde, Fin.sum_univ_two] <;> norm_num

private lemma lem9_kappa_lt_one : l2OpNorm (lem9Etilde - avgMat (Fin 2)) ^ 2 < 1 := by
  have h1 := pow_le_pow_left₀ (l2OpNorm_nonneg _)
    (l2OpNorm_le_frobNorm (lem9Etilde - avgMat (Fin 2))) 2
  refine h1.trans_lt ?_
  rw [frobNorm_sq_eq_sum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, avgMat_apply, Fintype.card_fin, lem9Etilde,
    Matrix.of_apply]
  norm_num

/-- Disproof of Lemma 9 (`\label{lemma9}`, Eq. `\eqref{l9}`, `main.tex:2327-2335`): replacing
`M ‖\bar{λ}^{t+1} - λ‖² - M ‖\bar{λ}^t - λ‖²` with the unaveraged sum
`∑_{i ∈ M} ‖λ_i^{t+1} - λ‖² - (1 - βθ) ∑_{i ∈ M} ‖λ_i^t - λ‖²` violates `\eqref{l9}` at `t = 3` on
`K₂` (`0.45295... > 0.4`), whereas `AttackFree.lemma_sixteen` (averaged) holds. -/
theorem erratum_lemma9_unaveraged_sum :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (H : Finset (Fin 2))
      (Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (C : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix ↥H ↥H ℝ)
      (F R φ ψTilde ψ κtilde κ α β θ : ℝ) (t : ℕ) (lam : EuclideanSpace ℝ (Fin 1)),
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧ AssumptionTwo G H Etilde E κtilde κ ∧
      D 0 = 0 ∧ 0 < α ∧ 0 < β ∧ 0 < θ ∧ β * θ ≤ 1 ∧
      let lamBar := avgVec (alg1Dual Ω C D Etilde α β θ t)
      let deltaTilde := ∑ i : Fin 2, ‖alg1Dual Ω C D Etilde α β θ (t + 1) i - lam‖ ^ 2 -
        (1 - β * θ) * ∑ i : Fin 2, ‖alg1Dual Ω C D Etilde α β θ t i - lam‖ ^ 2
      ¬ (deltaTilde / (2 * β) ≤
          ∑ i : Fin 2, ⟪lamBar, Gtilde (Fin 2) D t (alg1Primal Ω C D Etilde α β θ t i)⟫_ℝ -
          ∑ i : Fin 2, ⟪lam, Gtilde (Fin 2) D t (alg1Primal Ω C D Etilde α β θ t i)⟫_ℝ +
          2 * ψTilde ^ 2 * (Fintype.card (Fin 2) : ℝ) * β +
          (Fintype.card (Fin 2) : ℝ) * θ / 2 * ‖lam‖ ^ 2) := by
  let H : Finset (Fin 2) := Finset.univ
  have hH_ne : H.Nonempty := ⟨0, Finset.mem_univ _⟩
  let E : Matrix ↥H ↥H ℝ := Matrix.of fun i j ↦ lem9Etilde i.1 j.1
  have hE_ds_row : E ∈ Matrix.rowStochastic ℝ ↥H := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [E, lem9Etilde]
    · simp only [E, Matrix.of_apply]
      have h0 : ∑ x : ↥H, lem9Etilde i.1 x.1 = ∑ x : Fin 2, lem9Etilde i.1 x :=
        Finset.sum_attach H (fun x ↦ lem9Etilde i.1 x)
      rw [h0]
      exact (Matrix.mem_rowStochastic_iff_sum.mp
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp lem9Etilde_ds).1).2 i.1
  have hκ_lt : l2OpNorm (E - avgMat ↥H * E) ^ 2 < 1 := by
    have heq : ∀ i j : ↥H, (E - avgMat ↥H * E) i j =
        (lem9Etilde - avgMat (Fin 2) * lem9Etilde) i.1 j.1 := fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.mul_apply, avgMat_apply, E, Matrix.of_apply]
      have h0 : ∑ x : ↥H, (Fintype.card ↥H : ℝ)⁻¹ * lem9Etilde x.1 j.1 =
          ∑ x : Fin 2, (Fintype.card (Fin 2) : ℝ)⁻¹ * lem9Etilde x j.1 := by
        simp [H]
      exact congrArg (lem9Etilde i.1 j.1 - ·) h0
    have h1 := pow_le_pow_left₀ (l2OpNorm_nonneg _) (l2OpNorm_le_frobNorm (E - avgMat ↥H * E)) 2
    refine h1.trans_lt ?_
    rw [frobNorm_sq_eq_sum]
    have hmul : avgMat (Fin 2) * lem9Etilde = avgMat (Fin 2) :=
      avgMat_mul_of_doublyStochastic lem9Etilde_ds
    have hs : ∑ i : ↥H, ∑ j : ↥H, (E - avgMat ↥H * E) i j ^ 2 =
        ∑ i : Fin 2, ∑ j : Fin 2, (lem9Etilde - avgMat (Fin 2)) i j ^ 2 := by
      have hs1 : ∑ i : ↥H, ∑ j : ↥H, (E - avgMat ↥H * E) i j ^ 2 =
          ∑ i : ↥H, ∑ j : ↥H, (lem9Etilde - avgMat (Fin 2) * lem9Etilde) i.1 j.1 ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [heq i j]
      rw [hs1, hmul]
      calc ∑ i : ↥H, ∑ j : ↥H, (lem9Etilde - avgMat (Fin 2)) i.1 j.1 ^ 2
          = ∑ i : ↥H, ∑ j : Fin 2, (lem9Etilde - avgMat (Fin 2)) i.1 j ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦
              Finset.sum_attach H (fun j ↦ (lem9Etilde - avgMat (Fin 2)) i.1 j ^ 2)
        _ = ∑ i : Fin 2, ∑ j : Fin 2, (lem9Etilde - avgMat (Fin 2)) i j ^ 2 :=
            Finset.sum_attach H (fun i ↦ ∑ j : Fin 2, (lem9Etilde - avgMat (Fin 2)) i j ^ 2)
    rw [hs]
    calc ∑ i : Fin 2, ∑ j : Fin 2, (lem9Etilde - avgMat (Fin 2)) i j ^ 2
        = frobNorm (lem9Etilde - avgMat (Fin 2)) ^ 2 := (frobNorm_sq_eq_sum _).symm
      _ < 1 := by
          rw [frobNorm_sq_eq_sum, Fin.sum_univ_two]
          simp [Fin.sum_univ_two, avgMat_apply, lem9Etilde]; norm_num
  have hA2 : AssumptionTwo (⊤ : SimpleGraph (Fin 2)) H lem9Etilde E
      (l2OpNorm (lem9Etilde - avgMat (Fin 2)) ^ 2) (l2OpNorm (E - avgMat ↥H * E) ^ 2) :=
    ⟨top_fin_connected 2, top_fin_induce_connected H hH_ne, lem9Etilde_ds,
      fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl, fun _ ↦ by
        fin_cases u <;> fin_cases v <;> norm_num [lem9Etilde]⟩,
      hE_ds_row, rfl, lem9_kappa_lt_one, rfl, hκ_lt⟩
  let c : Fin 2 → ℝ := fun k ↦ if k = 0 then -1 else 1
  have hc_bd : ∀ k : Fin 2, |c k| ≤ 1 := fun k ↦ by fin_cases k <;> simp [c]
  have hA1 := assumptionOne_closedBall_linear1 H c (r := 2) (φ := 1) (F := 2)
    (ψTilde := 1) (ψ := 1) (by norm_num) (by norm_num) one_pos one_pos one_pos
    hc_bd (fun k ↦ by simpa using mul_le_mul_of_nonneg_right (hc_bd k) (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num) (by norm_num [H])
  let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 2
  let C : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ P ↦ c i * P.ofLp 0
  let D : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨⊤, inferInstance, H, Ω, C, D, lem9Etilde, E, 2, 4, 1, 1, 1,
    l2OpNorm (lem9Etilde - avgMat (Fin 2)) ^ 2, l2OpNorm (E - avgMat ↥H * E) ^ 2,
    10, 1 / 10, 1 / 100, 3, 0, by rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact hA1, hA2, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have stepP0 : ∀ p x : ℝ, -2 ≤ p → x ≤ 1 / 2 →
      primalStep 2 10 (Metric.closedBall 0 2) (C 0 0) (vec1 p) (vec1 x) = vec1 2 :=
    fun p x hp hx ↦ by
      rw [primalStep_def, linear1_gradient (c 0), show c 0 = -1 by simp [c],
        vec1_smul, vec1_add, vec1_smul, vec1_sub]
      exact metricProj_closedBall_vec1_ge (by norm_num) (by linarith)
  have stepP1 : ∀ p x : ℝ, p ≤ 2 → -1 / 2 ≤ x →
      primalStep 2 10 (Metric.closedBall 0 2) (C 1 0) (vec1 p) (vec1 x) = vec1 (-2) :=
    fun p x hp hx ↦ by
      rw [primalStep_def, linear1_gradient (c 1), show c 1 = 1 by simp [c],
        vec1_smul, vec1_add, vec1_smul, vec1_sub]
      exact metricProj_closedBall_vec1_le (by norm_num) (by linarith)
  have hP1_0 : alg1Primal Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 1 0 = vec1 2 := by
    rw [alg1Primal_succ, alg1Primal_zero, alg1Dual_zero, ← vec1_zero]
    exact stepP0 0 0 (by norm_num) (by norm_num)
  have hP1_1 : alg1Primal Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 1 1 = vec1 (-2) := by
    rw [alg1Primal_succ, alg1Primal_zero, alg1Dual_zero, ← vec1_zero]
    exact stepP1 0 0 (by norm_num) (by norm_num)
  have hL1_0 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 1 0 = vec1 0 := by
    rw [alg1Dual_one Ω C rfl, vec1_zero]
  have hL1_1 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 1 1 = vec1 0 := by
    rw [alg1Dual_one Ω C rfl, vec1_zero]
  have hP2_0 : alg1Primal Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 2 0 = vec1 2 := by
    rw [alg1Primal_succ, hP1_0, hL1_0]; exact stepP0 2 0 (by norm_num) (by norm_num)
  have hP2_1 : alg1Primal Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 2 1 = vec1 (-2) := by
    rw [alg1Primal_succ, hP1_1, hL1_1]; exact stepP1 (-2) 0 (by norm_num) (by norm_num)
  have hL2_0 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 2 0 = vec1 (98 / 1000) := by
    rw [alg1Dual_succ, Fin.sum_univ_two, alg1DualHalf_def, alg1DualHalf_def,
      hL1_0, hL1_1, Gtilde_def, Gtilde_def, hP1_0, hP1_1]
    simp only [D, sub_zero, Fintype.card_fin, vec1_smul, vec1_sub, vec1_add, lem9Etilde,
      Matrix.of_apply]
    congr 1; norm_num
  have hL2_1 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 2 1 = vec1 (-(98 / 1000)) := by
    rw [alg1Dual_succ, Fin.sum_univ_two, alg1DualHalf_def, alg1DualHalf_def,
      hL1_0, hL1_1, Gtilde_def, Gtilde_def, hP1_0, hP1_1]
    simp only [D, sub_zero, Fintype.card_fin, vec1_smul, vec1_sub, vec1_add, lem9Etilde,
      Matrix.of_apply]
    congr 1; norm_num
  have hP3_0 : alg1Primal Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 3 0 = vec1 2 := by
    rw [alg1Primal_succ, hP2_0, hL2_0]; exact stepP0 2 (98 / 1000) (by norm_num) (by norm_num)
  have hP3_1 : alg1Primal Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 3 1 = vec1 (-2) := by
    rw [alg1Primal_succ, hP2_1, hL2_1]
    exact stepP1 (-2) (-(98 / 1000)) (by norm_num) (by norm_num)
  have hL3_0 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 3 0 =
      vec1 (4848599 / 25000000) := by
    rw [alg1Dual_succ, Fin.sum_univ_two, alg1DualHalf_def, alg1DualHalf_def,
      hL2_0, hL2_1, Gtilde_def, Gtilde_def, hP2_0, hP2_1]
    simp only [D, sub_zero, Fintype.card_fin, vec1_smul, vec1_sub, vec1_add, lem9Etilde,
      Matrix.of_apply]
    congr 1; norm_num
  have hL3_1 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 3 1 =
      vec1 (-(4848599 / 25000000)) := by
    rw [alg1Dual_succ, Fin.sum_univ_two, alg1DualHalf_def, alg1DualHalf_def,
      hL2_0, hL2_1, Gtilde_def, Gtilde_def, hP2_0, hP2_1]
    simp only [D, sub_zero, Fintype.card_fin, vec1_smul, vec1_sub, vec1_add, lem9Etilde,
      Matrix.of_apply]
    congr 1; norm_num
  have hL4_0 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 4 0 =
      vec1 (2878750157192 / 10000000000000) := by
    rw [alg1Dual_succ, Fin.sum_univ_two, alg1DualHalf_def, alg1DualHalf_def,
      hL3_0, hL3_1, Gtilde_def, Gtilde_def, hP3_0, hP3_1]
    simp only [D, sub_zero, Fintype.card_fin, vec1_smul, vec1_sub, vec1_add, lem9Etilde,
      Matrix.of_apply]
    congr 1; norm_num
  have hL4_1 : alg1Dual Ω C D lem9Etilde 10 (1 / 10) (1 / 100) 4 1 =
      vec1 (-(2878750157192 / 10000000000000)) := by
    rw [alg1Dual_succ, Fin.sum_univ_two, alg1DualHalf_def, alg1DualHalf_def,
      hL3_0, hL3_1, Gtilde_def, Gtilde_def, hP3_0, hP3_1]
    simp only [D, sub_zero, Fintype.card_fin, vec1_smul, vec1_sub, vec1_add, lem9Etilde,
      Matrix.of_apply]
    congr 1; norm_num
  intro lamBar deltaTilde hle
  have hlamBar0 : lamBar = 0 := by
    dsimp only [lamBar]; rw [avgVec_def, Fin.sum_univ_two, hL3_0, hL3_1, vec1_add]
    simp [vec1_zero]
  rw [hlamBar0] at hle
  simp only [inner_zero_left, Finset.sum_const_zero, sub_zero, norm_zero, sq, mul_zero,
    zero_add, add_zero, Fintype.card_fin] at hle
  dsimp only [deltaTilde] at hle
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hL4_0, hL4_1, hL3_0, hL3_1] at hle
  simp only [sub_zero, norm_vec1_sq] at hle
  norm_num at hle

end Erratum5

end Papers.arxiv_2508_08658
