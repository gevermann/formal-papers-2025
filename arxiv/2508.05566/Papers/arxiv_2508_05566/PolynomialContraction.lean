module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gopinath Janardhanan, Gunaseelan Mani,
Nancy Delaila John Kennedy, and Yaé Ulrich Gaba, "On Fixed Point Theorems in Bipolar Metric
Spaces Involving Polynomial-Type Contractions", arXiv:2508.05566 (v1),
https://arxiv.org/abs/2508.05566. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.BipolarMetricSpace.Contraction

import Mathlib.Tactic

/-!
# Polynomial Contractions and Fixed Point Theorems on Bipolar Metric Spaces

This module formalizes Section 3 ("The class of polynomial contractions(PC)") of Janardhanan,
Mani, John Kennedy, and Gaba (`arXiv:2508.05566v1`): covariant and contravariant polynomial
contraction fixed-point theorems on complete bipolar metric spaces, Picard-continuity
generalizations, automatic continuity when $q_0 \equiv 0$, constant-coefficient corollaries,
concrete asymmetric, discrete, and discontinuous witnesses, and genuine-carrier counterexamples.

## Main declarations

- `Papers.arxiv_2508_05566.polySum`, `Papers.arxiv_2508_05566.IsCovariantPolyContraction`,
  `Papers.arxiv_2508_05566.IsContravariantPolyContraction`,
  `Papers.arxiv_2508_05566.isCovariantPolyContraction_of_isCovariantBanachContraction`,
  `Papers.arxiv_2508_05566.isContravariantPolyContraction_of_isContravariantBanachContraction`.
- `Papers.arxiv_2508_05566.IsCovariantPolyContraction.exists_fixedPt_of_isPicardContinuous`,
  `Papers.arxiv_2508_05566.IsCovariantPolyContraction.exists_fixedPt`,
  `Papers.arxiv_2508_05566.IsContravariantPolyContraction.exists_fixedPt`,
  `Papers.arxiv_2508_05566.IsCovariantPolyContraction.isCovariantContinuous`,
  `Papers.arxiv_2508_05566.IsContravariantPolyContraction.isContravariantContinuous`,
  `Papers.arxiv_2508_05566.IsCovariantPolyContraction.exists_fixedPt_of_q_zero`,
  `Papers.arxiv_2508_05566.exists_fixedPt_of_const_polyContraction`.
- `Papers.arxiv_2508_05566.errata_cor3_4_upper_bound_typo_counterexample`,
  `Papers.arxiv_2508_05566.errata_ex3_6_three_cycle_not_polyContraction`,
  `Papers.arxiv_2508_05566.errata_ex3_6_literal_table_violation`,
  `Papers.arxiv_2508_05566.repairedPolyMapFin5`,
  `Papers.arxiv_2508_05566.exists_fixedPt_repairedPolyMapFin5`,
  `Papers.arxiv_2508_05566.errata_ex3_8_endpoint_escape_counterexample`,
  `Papers.arxiv_2508_05566.intervalPicardStep`,
  `Papers.arxiv_2508_05566.isCovariantPolyContraction_picardDiscontStep`.

## Source correspondence

- `bipolar-poly.tex` (`arXiv:2508.05566v1`), Section 3 (142–598):
  - Definition 3.1 (143–149): `polySum`, `IsCovariantPolyContraction`,
    `IsContravariantPolyContraction`, `isCovariantPolyContraction_of_isCovariantBanachContraction`,
    `isContravariantPolyContraction_of_isContravariantBanachContraction`.
  - Theorems 3.1–3.2 (151–380): `IsCovariantPolyContraction.isCauchyBiseq_iterate`,
    `IsCovariantPolyContraction.eq_of_isFixedPt_central`,
    `IsCovariantPolyContraction.exists_fixedPt`,
    `IsContravariantPolyContraction.isCauchyBiseq_alt_left`,
    `IsContravariantPolyContraction.eq_of_isFixedPt`,
    `IsContravariantPolyContraction.exists_fixedPt`,
    `isContravariantPolyContraction_asymBipolarDist_neg_div_three`,
    `exists_fixedPt_poly_asymBipolarDist_neg_div_three`.
  - Proposition 3.3 & Corollaries 3.4–3.5 (381–442):
    `IsCovariantPolyContraction.isCovariantContinuous`,
    `IsContravariantPolyContraction.isContravariantContinuous`,
    `errata_cor3_4_upper_bound_typo_counterexample`,
    `IsCovariantPolyContraction.exists_fixedPt_of_q_zero`,
    `exists_fixedPt_of_const_polyContraction`.
  - Example 3.6 (443–523): `errata_ex3_6_three_cycle_not_polyContraction`,
    `errata_ex3_6_literal_table_violation`, `discreteBipolarDistFin5`, `repairedPolyMapFin5`,
    `repairedPolyQ0Fin5`, `isCovariantPolyContraction_repairedPolyMapFin5`,
    `not_isCovariantBanachContraction_repairedPolyMapFin5`, `exists_fixedPt_repairedPolyMapFin5`.
  - Definition 3.2, Remark 3.7, Example 3.8 & Theorem 3.9 (526–598): `IsPicardContinuous`,
    `IsCovariantContinuous.isPicardContinuous`, `errata_ex3_8_endpoint_escape_counterexample`,
    `intervalPicardStep`, `isCovariantMap_intervalPicardStep`,
    `isPicardContinuous_intervalPicardStep`, `not_isCovariantContinuous_intervalPicardStep`,
    `IsCovariantPolyContraction.exists_fixedPt_of_isPicardContinuous`,
    `isCovariantPolyContraction_picardDiscontStep`, `exists_fixedPt_picardDiscontStep_separating`.

## Formalization Notes

1. **Corollary 3.4(iii) (line 430)**: $q_\varrho \le \breve{Q}_\varrho$ is printed instead of
   $q_\varrho \ge \breve{Q}_\varrho$ (`errata_cor3_4_upper_bound_typo_counterexample`).
2. **Theorems 3.1–3.2 (lines 146, 224, 279, 283)**: contravariant PCs evaluate at $(F f, F e)$ with
   alternating Picard bisequences, and $\varrho$-th roots precede the quadrilateral inequality.
3. **Example 3.6 (lines 444–520)**: has a $3$-cycle (`errata_ex3_6_three_cycle_not_polyContraction`)
   and fails contraction at $(e_1, f_4)$ (`errata_ex3_6_literal_table_violation`).
4. **Example 3.8 (lines 537–548)**: $(q + w) / 3 \notin [q, w]$ for $q = 4, w = 5$
   (`errata_ex3_8_endpoint_escape_counterexample`); repaired by `intervalPicardStep`.
-/

@[expose] public section
open PaperLib.BipolarMetric Filter Set
open scoped Topology

namespace Papers.arxiv_2508_05566

/-! ### Covariant and Contravariant Polynomial Contractions -/
section Definitions
variable {X : Type*}

/-- Polynomial sum $\sum_{\upsilon = 0}^{\sigma} q_\upsilon(e, f)\,\vartheta(e, f)^\upsilon$. -/
def polySum (σ : ℕ) (q : ℕ → X → X → ℝ) (ϑ : X → X → ℝ) (e f : X) : ℝ :=
  ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ
lemma polySum_def (σ : ℕ) (q : ℕ → X → X → ℝ) (ϑ : X → X → ℝ) (e f : X) :
    polySum σ q ϑ e f = ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ := rfl
@[simp, grind =]
lemma polySum_apply (σ : ℕ) (q : ℕ → X → X → ℝ) (ϑ : X → X → ℝ) (e f : X) :
    polySum σ q ϑ e f = ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ := rfl

/-- Covariant polynomial contraction on $(E, P, \vartheta)$ with factor $\pi \in (0, 1)$, degree
$\sigma \ge 1$, and nonnegative weights $q_\upsilon$ on $E \times P$. -/
def IsCovariantPolyContraction (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (q : ℕ → X → X → ℝ) (F : X → X) : Prop :=
  0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
    (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
        π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ
lemma isCovariantPolyContraction_def (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (q : ℕ → X → X → ℝ) (F : X → X) :
    IsCovariantPolyContraction E P ϑ π σ q F =
      (0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
            π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ) := rfl
@[grind =]
lemma isCovariantPolyContraction_iff {E P : Set X} {ϑ : X → X → ℝ}
    {π : ℝ} {σ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X} :
    IsCovariantPolyContraction E P ϑ π σ q F ↔
      0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsCovariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F e) (F f) * ϑ (F e) (F f) ^ υ) ≤
            π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ := Iff.rfl

/-- Underlying covariant map property of a covariant polynomial contraction. -/
lemma IsCovariantPolyContraction.isCovariantMap {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ}
    {q : ℕ → X → X → ℝ} {F : X → X} (hF : IsCovariantPolyContraction E P ϑ π σ q F) :
    IsCovariantMap E P F := hF.2.2.2.1

/-- Contravariant polynomial contraction on $(E, P, \vartheta)$ with factor $\pi \in (0, 1)$,
degree $\sigma \ge 1$, and nonnegative weights $q_\upsilon$ on $E \times P$. -/
def IsContravariantPolyContraction (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (q : ℕ → X → X → ℝ) (F : X → X) : Prop :=
  0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsContravariantMap E P F ∧
    (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 0 σ, q υ (F f) (F e) * ϑ (F f) (F e) ^ υ) ≤
        π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ
lemma isContravariantPolyContraction_def (E P : Set X) (ϑ : X → X → ℝ)
    (π : ℝ) (σ : ℕ) (q : ℕ → X → X → ℝ) (F : X → X) :
    IsContravariantPolyContraction E P ϑ π σ q F =
      (0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsContravariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F f) (F e) * ϑ (F f) (F e) ^ υ) ≤
            π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ) := rfl
@[grind =]
lemma isContravariantPolyContraction_iff {E P : Set X} {ϑ : X → X → ℝ}
    {π : ℝ} {σ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X} :
    IsContravariantPolyContraction E P ϑ π σ q F ↔
      0 < π ∧ π < 1 ∧ 1 ≤ σ ∧ IsContravariantMap E P F ∧
        (∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f) ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
          (∑ υ ∈ Finset.Icc 0 σ, q υ (F f) (F e) * ϑ (F f) (F e) ^ υ) ≤
            π * ∑ υ ∈ Finset.Icc 0 σ, q υ e f * ϑ e f ^ υ := Iff.rfl

/-- Underlying contravariant map property of a contravariant polynomial contraction. -/
lemma IsContravariantPolyContraction.isContravariantMap {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ}
    {σ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X} (hF : IsContravariantPolyContraction E P ϑ π σ q F) :
    IsContravariantMap E P F := hF.2.2.2.1

/-- Duality of contravariant polynomial contractions under `Function.swap ϑ` and swapped $q$. -/
theorem IsContravariantPolyContraction.dual {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ}
    {q : ℕ → X → X → ℝ} {F : X → X} (hF : IsContravariantPolyContraction E P ϑ π σ q F) :
    IsContravariantPolyContraction P E (Function.swap ϑ) π σ (fun υ ↦ Function.swap (q υ)) F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.isContravariantMap.dual,
    fun υ hυ _ he _ hf ↦ hF.2.2.2.2.1 υ hυ hf he, fun _ he _ hf ↦ hF.2.2.2.2.2 hf he⟩

/-- Every covariant Banach contraction with $k \in (0, 1)$ is a degree-$1$ covariant PC. -/
theorem isCovariantPolyContraction_of_isCovariantBanachContraction {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hF : IsCovariantBanachContraction E P ϑ k F) (hk : 0 < k) :
    IsCovariantPolyContraction E P ϑ k 1 (fun υ _ _ ↦ if υ = 0 then 0 else 1) F :=
  ⟨hk, hF.2.1, le_rfl, hF.isCovariantMap, fun _ _ _ _ _ _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun _ he _ hf ↦ by
      rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
      simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hF.2.2.2 he hf⟩

/-- Every contravariant Banach contraction with $k \in (0, 1)$ is a degree-$1$ contravariant PC. -/
theorem isContravariantPolyContraction_of_isContravariantBanachContraction {E P : Set X}
    {ϑ : X → X → ℝ} {k : ℝ} {F : X → X}
    (hF : IsContravariantBanachContraction E P ϑ k F) (hk : 0 < k) :
    IsContravariantPolyContraction E P ϑ k 1 (fun υ _ _ ↦ if υ = 0 then 0 else 1) F :=
  ⟨hk, hF.2.1, le_rfl, hF.isContravariantMap,
    fun _ _ _ _ _ _ ↦ by dsimp only; split_ifs <;> norm_num, fun _ he _ hf ↦ by
      rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
      simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hF.2.2.2 he hf⟩
end Definitions

/-! ### Covariant Polynomial Contraction Fixed-Point Theorems -/

section CovariantFixedPoint
variable {X : Type*}

private lemma polySum_nonneg {E P : Set X} {ϑ : X → X → ℝ} {σ : ℕ} {q : ℕ → X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ)
    (hq : ∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f)
    {e f : X} (he : e ∈ E) (hf : f ∈ P) : 0 ≤ polySum σ q ϑ e f :=
  Finset.sum_nonneg fun υ hυ ↦ mul_nonneg (hq υ hυ he hf) (pow_nonneg (hϑ.nonneg he hf) υ)

private lemma mul_pow_le_polySum {E P : Set X} {ϑ : X → X → ℝ} {σ ϱ : ℕ} {Q : ℝ}
    {q : ℕ → X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    (hq : ∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f)
    {e f : X} (he : e ∈ E) (hf : f ∈ P) : Q * ϑ e f ^ ϱ ≤ polySum σ q ϑ e f :=
  (mul_le_mul_of_nonneg_right (hQ he hf) (pow_nonneg (hϑ.nonneg he hf) ϱ)).trans
    (Finset.single_le_sum (fun υ hυ ↦ mul_nonneg (hq υ hυ he hf) (pow_nonneg (hϑ.nonneg he hf) υ))
      (Finset.mem_Icc.mpr ⟨Nat.zero_le ϱ, (Finset.mem_Icc.mp hϱ).2⟩))

private lemma eq_zero_of_mul_le_of_le_mul {Q a S r : ℝ} (hQpos : 0 < Q) (ha : 0 ≤ a)
    (hlow : Q * a ≤ S) (hr1 : r < 1) (hle : S ≤ r * S) : a = 0 := by
  by_contra hne; linarith [mul_pos (sub_pos.mpr hr1)
    ((mul_pos hQpos (lt_of_le_of_ne ha (Ne.symm hne))).trans_le hlow)]

private lemma le_of_pow_le_mul_pow {a B π : ℝ} {ϱ m : ℕ}
    (hϱ : 1 ≤ ϱ) (hB : 0 ≤ B) (hπ : 0 ≤ π) (hle : a ^ ϱ ≤ B * π ^ m) :
    a ≤ B ^ (ϱ : ℝ)⁻¹ * (π ^ (ϱ : ℝ)⁻¹) ^ m := by
  have hϱ_pos : (0 : ℝ) < ϱ := by exact_mod_cast (show 0 < ϱ by omega)
  have hpow : ∀ x ≥ (0 : ℝ), (x ^ (ϱ : ℝ)⁻¹) ^ ϱ = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hϱ_pos.ne', Real.rpow_one]
  have hCR_pow : (B ^ (ϱ : ℝ)⁻¹ * (π ^ (ϱ : ℝ)⁻¹) ^ m) ^ ϱ = B * π ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm m ϱ, pow_mul, hpow B hB, hpow π hπ]
  by_contra! hgt
  linarith [pow_lt_pow_left₀ hgt (mul_nonneg (Real.rpow_nonneg hB _)
    (pow_nonneg (Real.rpow_nonneg hπ _) m)) (by omega : ϱ ≠ 0)]

private lemma iterate_polySum_le {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ}
    {q : ℕ → X → X → ℝ} {F : X → X} (hF : IsCovariantPolyContraction E P ϑ π σ q F)
    {e f : X} (he : e ∈ E) (hf : f ∈ P) (κ : ℕ) :
    polySum σ q ϑ (F^[κ] e) (F^[κ] f) ≤ polySum σ q ϑ e f * π ^ κ := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hF.2.2.2.2.2 ((hF.isCovariantMap.1.iterate κ) he)
      ((hF.isCovariantMap.2.iterate κ) hf)).trans
      ((mul_le_mul_of_nonneg_left ih hF.1.le).trans_eq (by rw [pow_succ]; ring))

/-- Every Picard bisequence $(F^{[\kappa]}(g_0), F^{[\kappa]}(h_0))$ ($g_0 \in E$, $h_0 \in P$) of
a covariant PC on $(E, P, \vartheta)$ with $q_\varrho \ge Q > 0$ is a Cauchy bisequence. -/
theorem IsCovariantPolyContraction.isCauchyBiseq_iterate
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hF : IsCovariantPolyContraction E P ϑ π σ q F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f)
    {g₀ h₀ : X} (hg₀ : g₀ ∈ E) (hh₀ : h₀ ∈ P) :
    IsCauchyBiseq ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) := by
  have hcov := hF.isCovariantMap; have hϱ1 : 1 ≤ ϱ := (Finset.mem_Icc.mp hϱ).1
  let invϱ : ℝ := (ϱ : ℝ)⁻¹
  have hinvϱ_pos : 0 < invϱ := inv_pos.mpr (by exact_mod_cast (show 0 < ϱ by omega))
  have hbd : ∀ {f}, f ∈ P → 0 ≤ (polySum σ q ϑ g₀ f / Q) ^ invϱ ∧
      ∀ κ, ϑ (F^[κ] g₀) (F^[κ] f) ≤ (polySum σ q ϑ g₀ f / Q) ^ invϱ * (π ^ invϱ) ^ κ := by
    intro f hf
    have hB := div_nonneg (polySum_nonneg hϑ hF.2.2.2.2.1 hg₀ hf) hQpos.le
    refine ⟨Real.rpow_nonneg hB invϱ, fun κ ↦ le_of_pow_le_mul_pow hϱ1 hB hF.1.le ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith [mul_pow_le_polySum hϑ hF.2.2.2.2.1 hϱ hQ
      ((hcov.1.iterate κ) hg₀) ((hcov.2.iterate κ) hf), iterate_polySum_le hF hg₀ hf κ]
  exact hϑ.isCauchyBiseq_of_geom_decay (hcov.isBiseq_iterate hg₀ hh₀)
    (Real.rpow_nonneg hF.1.le invϱ) (Real.rpow_lt_one hF.1.le hF.2.1 hinvϱ_pos)
    (hbd (hcov.2 hh₀)).1 (hbd hh₀).1
    (fun κ ↦ by rw [Function.iterate_succ, Function.comp_apply]; exact (hbd (hcov.2 hh₀)).2 κ)
    (hbd hh₀).2

/-- Any central fixed point $u \in E \cap P$ of a covariant PC with $q_\varrho \ge Q > 0$
($\varrho \in \{1, \dots, \sigma\}$) equals every fixed point $w \in E \cup P$. -/
theorem IsCovariantPolyContraction.eq_of_isFixedPt_central
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hF : IsCovariantPolyContraction E P ϑ π σ q F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f)
    {u w : X} (hu : u ∈ E ∩ P) (hw : w ∈ E ∪ P)
    (hfix_u : Function.IsFixedPt F u) (hfix_w : Function.IsFixedPt F w) : w = u := by
  have hlr : ∀ {e f}, e ∈ E → f ∈ P → Function.IsFixedPt F e → Function.IsFixedPt F f → e = f :=
    fun {e f} he hf hfe hff ↦ (hϑ.eq_zero_iff he hf).mp (eq_zero_of_pow_eq_zero
      (eq_zero_of_mul_le_of_le_mul hQpos (pow_nonneg (hϑ.nonneg he hf) ϱ)
        (mul_pow_le_polySum hϑ hF.2.2.2.2.1 hϱ hQ he hf) hF.2.1
        (by simpa [polySum_apply, hfe.eq, hff.eq] using hF.2.2.2.2.2 he hf)))
  exact hw.elim (fun hwE ↦ hlr hwE hu.2 hfix_w hfix_u)
    (fun hwP ↦ (hlr hu.1 hwP hfix_u hfix_w).symm)

/-- Fixed-point theorem for Picard-continuous covariant polynomial contractions on complete bipolar
metric spaces with $q_\varrho \ge Q > 0$ at some $\varrho \in \{1, \dots, \sigma\}$. -/
theorem IsCovariantPolyContraction.exists_fixedPt_of_isPicardContinuous
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsCovariantPolyContraction E P ϑ π σ q F) (hpic : IsPicardContinuous E P ϑ F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧ (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u := by
  have horbit : ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P → ∃ v ∈ E ∩ P, Function.IsFixedPt F v ∧
      BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) v := fun g₀ hg₀ h₀ hh₀ ↦ by
    rcases isComplete_iff.mp hcomp _ _ (hF.isCovariantMap.isBiseq_iterate hg₀ hh₀)
      (hF.isCauchyBiseq_iterate hϑ hϱ hQpos hQ hg₀ hh₀) with ⟨v, hv⟩
    exact ⟨v, hv.mem_inter, hϑ.isFixedPt_of_isPicardContinuous hF.isCovariantMap hpic hg₀
      hv.mem_inter hv.leftConvergesTo, hv⟩
  rcases hϑ.left_nonempty with ⟨g₁, hg₁⟩; rcases hϑ.right_nonempty with ⟨h₁, hh₁⟩
  rcases horbit hg₁ hh₁ with ⟨u, hu_mem, hu_fix, _⟩
  have hu_uniq : ∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u :=
    fun w hw hfw ↦ hF.eq_of_isFixedPt_central hϑ hϱ hQpos hQ hu_mem hw hu_fix hfw
  refine ⟨u, hu_mem, hu_fix, hu_uniq, fun g₀ hg₀ h₀ hh₀ ↦ ?_⟩
  rcases horbit hg₀ hh₀ with ⟨v, hv_mem, hv_fix, hv_conv⟩
  exact hu_uniq v (Or.inl hv_mem.1) hv_fix ▸ hv_conv

/-- Fixed-point theorem for covariantly continuous polynomial contractions on complete bipolar
metric spaces with $q_\varrho \ge Q > 0$ at some $\varrho \in \{1, \dots, \sigma\}$. -/
theorem IsCovariantPolyContraction.exists_fixedPt
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsCovariantPolyContraction E P ϑ π σ q F) (hcont : IsCovariantContinuous E P ϑ F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧ (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u :=
  hF.exists_fixedPt_of_isPicardContinuous hϑ hcomp hcont.isPicardContinuous hϱ hQpos hQ
end CovariantFixedPoint

/-! ### Contravariant Polynomial Contraction Fixed-Point Theorem and Asymmetric Witness -/
section ContravariantFixedPoint
variable {X : Type*}

private lemma alt_polySum_bounds {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ}
    {q : ℕ → X → X → ℝ} {F : X → X}
    (hF : IsContravariantPolyContraction E P ϑ π σ q F) {g₀ : X} (hg₀ : g₀ ∈ E) (κ : ℕ) :
    polySum σ q ϑ (F^[2 * κ] g₀) (F^[2 * κ + 1] g₀) ≤ polySum σ q ϑ g₀ (F g₀) * π ^ (2 * κ) ∧
      polySum σ q ϑ (F^[2 * (κ + 1)] g₀) (F^[2 * κ + 1] g₀) ≤
        polySum σ q ϑ g₀ (F g₀) * π ^ (2 * κ + 1) := by
  have hcon := hF.isContravariantMap
  have hstep1 : ∀ m, polySum σ q ϑ (F^[2 * (m + 1)] g₀) (F^[2 * m + 1] g₀) ≤
      π * polySum σ q ϑ (F^[2 * m] g₀) (F^[2 * m + 1] g₀) := fun m ↦ by
    simpa only [polySum_apply, ← Function.iterate_succ_apply' F, Nat.succ_eq_add_one,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega] using
      hF.2.2.2.2.2 (hcon.mem_left_even hg₀ m) (hcon.mem_right_odd hg₀ m)
  have hstep2 : ∀ m, polySum σ q ϑ (F^[2 * (m + 1)] g₀) (F^[2 * (m + 1) + 1] g₀) ≤
      π * polySum σ q ϑ (F^[2 * (m + 1)] g₀) (F^[2 * m + 1] g₀) := fun m ↦ by
    simpa only [polySum_apply, ← Function.iterate_succ_apply' F, Nat.succ_eq_add_one,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega] using
      hF.2.2.2.2.2 (hcon.mem_left_even hg₀ (m + 1)) (hcon.mem_right_odd hg₀ m)
  have heven : polySum σ q ϑ (F^[2 * κ] g₀) (F^[2 * κ + 1] g₀) ≤
      polySum σ q ϑ g₀ (F g₀) * π ^ (2 * κ) := by
    induction κ with
    | zero => simp
    | succ m ih =>
      exact (hstep2 m).trans ((mul_le_mul_of_nonneg_left ((hstep1 m).trans
        (mul_le_mul_of_nonneg_left ih hF.1.le)) hF.1.le).trans_eq
        (by rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ, pow_succ]; ring))
  exact ⟨heven, (hstep1 κ).trans
    ((mul_le_mul_of_nonneg_left heven hF.1.le).trans_eq (by rw [pow_succ]; ring))⟩

/-- Alternating Picard bisequence $(F^{[2\kappa]}(g_0), F^{[2\kappa+1]}(g_0))$ ($g_0 \in E$) of a
contravariant PC with $q_\varrho \ge Q > 0$ is a Cauchy bisequence. -/
theorem IsContravariantPolyContraction.isCauchyBiseq_alt_left
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hF : IsContravariantPolyContraction E P ϑ π σ q F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q)
    (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) {g₀ : X} (hg₀ : g₀ ∈ E) :
    IsCauchyBiseq ϑ (fun κ ↦ F^[2 * κ] g₀) (fun κ ↦ F^[2 * κ + 1] g₀) := by
  have hcon := hF.isContravariantMap; have hq := hF.2.2.2.2.1
  have hϱ1 : 1 ≤ ϱ := (Finset.mem_Icc.mp hϱ).1; let invϱ : ℝ := (ϱ : ℝ)⁻¹
  have hB_nn := div_nonneg (polySum_nonneg hϑ hq hg₀ (hcon.1 hg₀)) hQpos.le
  have hinvϱ_pos : 0 < invϱ := inv_pos.mpr (by exact_mod_cast (show 0 < ϱ by omega))
  refine hϑ.isCauchyBiseq_of_contravariant_geom_decay (hcon.isBiseq_alt_left hg₀)
    (Real.rpow_nonneg hF.1.le invϱ) (Real.rpow_lt_one hF.1.le hF.2.1 hinvϱ_pos)
    (Real.rpow_nonneg hB_nn invϱ) (Real.rpow_nonneg hB_nn invϱ)
    (fun κ ↦ le_of_pow_le_mul_pow hϱ1 hB_nn hF.1.le ?_)
    (fun κ ↦ le_of_pow_le_mul_pow hϱ1 hB_nn hF.1.le ?_)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith [mul_pow_le_polySum hϑ hq hϱ hQ (hcon.mem_left_even hg₀ (κ + 1))
      (hcon.mem_right_odd hg₀ κ), (alt_polySum_bounds hF hg₀ κ).2]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith [mul_pow_le_polySum hϑ hq hϱ hQ (hcon.mem_left_even hg₀ κ)
      (hcon.mem_right_odd hg₀ κ), (alt_polySum_bounds hF hg₀ κ).1]

/-- Global uniqueness of fixed points on $E \cup P$ for a contravariant PC with $q_\varrho \ge Q >
0$ ($\varrho \in \{1, \dots, \sigma\}$), without assuming symmetry of $q$. -/
theorem IsContravariantPolyContraction.eq_of_isFixedPt
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hF : IsContravariantPolyContraction E P ϑ π σ q F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ E ∪ P) (hz₂ : z₂ ∈ E ∪ P)
    (hfix₁ : Function.IsFixedPt F z₁) (hfix₂ : Function.IsFixedPt F z₂) : z₁ = z₂ := by
  have hu₁ := hF.isContravariantMap.fixedPt_mem_inter hz₁ hfix₁
  have hu₂ := hF.isContravariantMap.fixedPt_mem_inter hz₂ hfix₂
  have h12 : polySum σ q ϑ z₂ z₁ ≤ π * polySum σ q ϑ z₁ z₂ := by
    simpa [polySum_apply, hfix₁.eq, hfix₂.eq] using hF.2.2.2.2.2 hu₁.1 hu₂.2
  have h21 : polySum σ q ϑ z₁ z₂ ≤ π * polySum σ q ϑ z₂ z₁ := by
    simpa [polySum_apply, hfix₁.eq, hfix₂.eq] using hF.2.2.2.2.2 hu₂.1 hu₁.2
  exact (hϑ.eq_zero_iff hu₁.1 hu₂.2).mp (eq_zero_of_pow_eq_zero (eq_zero_of_mul_le_of_le_mul hQpos
    (pow_nonneg (hϑ.nonneg hu₁.1 hu₂.2) ϱ) (mul_pow_le_polySum hϑ hF.2.2.2.2.1 hϱ hQ hu₁.1 hu₂.2)
    (pow_lt_one₀ hF.1.le hF.2.1 (by norm_num : 2 ≠ 0))
    (h21.trans ((mul_le_mul_of_nonneg_left h12 hF.1.le).trans_eq (by ring)))))

/-- Fixed-point theorem for contravariantly continuous polynomial contractions on complete bipolar
metric spaces with $q_\varrho \ge Q > 0$ at some $\varrho \in \{1, \dots, \sigma\}$. -/
theorem IsContravariantPolyContraction.exists_fixedPt
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsContravariantPolyContraction E P ϑ π σ q F) (hcont : IsContravariantContinuous E P ϑ F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧ (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      (∀ ⦃g₀⦄, g₀ ∈ E → BiconvergesTo E P ϑ (fun κ ↦ F^[2 * κ] g₀) (fun κ ↦ F^[2 * κ + 1] g₀) u) ∧
      ∀ ⦃h₀⦄, h₀ ∈ P → BiconvergesTo E P ϑ (fun κ ↦ F^[2 * κ + 1] h₀) (fun κ ↦ F^[2 * κ] h₀) u := by
  have hleft : ∀ ⦃g₀⦄, g₀ ∈ E → ∃ v ∈ E ∩ P, Function.IsFixedPt F v ∧
      BiconvergesTo E P ϑ (fun κ ↦ F^[2 * κ] g₀) (fun κ ↦ F^[2 * κ + 1] g₀) v := fun g₀ hg₀ ↦ by
    rcases isComplete_iff.mp hcomp _ _ (hF.isContravariantMap.isBiseq_alt_left hg₀)
      (hF.isCauchyBiseq_alt_left hϑ hϱ hQpos hQ hg₀) with ⟨v, hv⟩
    exact ⟨v, hv.mem_inter, hϑ.isFixedPt_of_isContravariantContinuous hcont hg₀ hv.mem_inter hv, hv⟩
  rcases hϑ.left_nonempty with ⟨g₁, hg₁⟩; rcases hleft hg₁ with ⟨u, hu_mem, hu_fix, _⟩
  have hu_uniq : ∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u :=
    fun w hw hfw ↦ hF.eq_of_isFixedPt hϑ hϱ hQpos hQ hw (Or.inl hu_mem.1) hfw hu_fix
  refine ⟨u, hu_mem, hu_fix, hu_uniq, fun g₀ hg₀ ↦ ?_, fun h₀ hh₀ ↦ ?_⟩
  · rcases hleft hg₀ with ⟨v, hv_mem, hv_fix, hv_conv⟩
    exact hu_uniq v (Or.inl hv_mem.1) hv_fix ▸ hv_conv
  · rcases isComplete_iff.mp hcomp.dual _ _ (hF.dual.isContravariantMap.isBiseq_alt_left hh₀)
      (hF.dual.isCauchyBiseq_alt_left hϑ.dual hϱ hQpos (fun _ he _ hf ↦ hQ hf he) hh₀) with ⟨v, hv⟩
    have hv_fix := hϑ.dual.isFixedPt_of_isContravariantContinuous hcont.dual hh₀ hv.mem_inter hv
    exact biconvergesTo_swap_iff.mp (hu_uniq v (Or.inr hv.mem_inter.1) hv_fix ▸ hv)
end ContravariantFixedPoint

/-- $x \mapsto -x / 3$ is a degree-$2$ contravariant PC with $\pi = 2 / 3$, $q_0 \equiv 0$, and
$q_1 = q_2 \equiv 1$ on $((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$. -/
theorem isContravariantPolyContraction_asymBipolarDist_neg_div_three :
    IsContravariantPolyContraction (Set.Iic 0) (Set.Ici 0) asymBipolarDist (2 / 3) 2
      (fun υ _ _ ↦ if υ = 0 then 0 else 1) (fun x : ℝ ↦ -x / 3) := by
  have hban := isContravariantBanachContraction_asymBipolarDist_neg_div_three
  refine ⟨by norm_num, by norm_num, by decide, hban.isContravariantMap,
    fun υ _ _ _ _ _ ↦ by dsimp only; split_ifs <;> norm_num, fun e he f hf ↦ ?_⟩
  let g : ℕ → ℝ → ℝ := fun υ d ↦ (if υ = 0 then (0 : ℝ) else 1) * d ^ υ
  have hsum : ∀ d, ∑ υ ∈ Finset.Icc 0 2, g υ d = d + d ^ 2 := fun d ↦ by
    rw [show Finset.Icc 0 2 = insert 0 ({1, 2} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [g, ↓reduceIte, Nat.one_ne_zero, (by decide : (2 : ℕ) ≠ 0), zero_mul, one_mul,
      zero_add, pow_one]
  change ∑ υ ∈ Finset.Icc 0 2, g υ _ ≤ (2 / 3) * ∑ υ ∈ Finset.Icc 0 2, g υ _; rw [hsum, hsum]
  have hd_nn : 0 ≤ asymBipolarDist (-f / 3) (-e / 3) := isBipolarMetric_asymBipolarDist.nonneg
    (hban.isContravariantMap.2 hf) (hban.isContravariantMap.1 he)
  have hd_le : asymBipolarDist (-f / 3) (-e / 3) ≤ (2 / 3) * asymBipolarDist e f := hban.2.2.2 he hf
  linarith [(pow_le_pow_left₀ hd_nn hd_le 2).trans ((by ring : ((2 / 3) * asymBipolarDist e f) ^ 2 =
    (4 / 9) * asymBipolarDist e f ^ 2).trans_le
    (mul_le_mul_of_nonneg_right (by norm_num : (4 / 9 : ℝ) ≤ 2 / 3) (sq_nonneg _)))]

/-- Concrete asymmetric instantiation of `IsContravariantPolyContraction.exists_fixedPt` on
$((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$ with $\sigma = 2$ and distinct poles. -/
theorem exists_fixedPt_poly_asymBipolarDist_neg_div_three :
    Set.Iic (0 : ℝ) ≠ Set.Ici 0 ∧ asymBipolarDist (-1) 1 ≠ asymBipolarDist 1 (-1) ∧
      ∃ u ∈ Set.Iic (0 : ℝ) ∩ Set.Ici 0,
        Function.IsFixedPt (fun x : ℝ ↦ -x / 3) u ∧
          (∀ w ∈ Set.Iic (0 : ℝ) ∪ Set.Ici 0, Function.IsFixedPt (fun x : ℝ ↦ -x / 3) w → w = u) ∧
          (∀ ⦃g₀⦄, g₀ ∈ Set.Iic (0 : ℝ) → BiconvergesTo (Set.Iic 0) (Set.Ici 0) asymBipolarDist
            (fun κ ↦ (fun x : ℝ ↦ -x / 3)^[2 * κ] g₀)
            (fun κ ↦ (fun x : ℝ ↦ -x / 3)^[2 * κ + 1] g₀) u) ∧
          ∀ ⦃h₀⦄, h₀ ∈ Set.Ici (0 : ℝ) → BiconvergesTo (Set.Iic 0) (Set.Ici 0) asymBipolarDist
            (fun κ ↦ (fun x : ℝ ↦ -x / 3)^[2 * κ + 1] h₀)
            (fun κ ↦ (fun x : ℝ ↦ -x / 3)^[2 * κ] h₀) u := by
  refine ⟨fun heq ↦ ?_, asymBipolarDist_not_symm,
    isContravariantPolyContraction_asymBipolarDist_neg_div_three.exists_fixedPt
      isBipolarMetric_asymBipolarDist isComplete_asymBipolarDist
      (isContravariantBanachContraction_asymBipolarDist_neg_div_three.isContravariantContinuous
        isBipolarMetric_asymBipolarDist)
      (by decide : 2 ∈ Finset.Icc 1 2) one_pos (fun _ _ _ _ ↦ by norm_num)⟩
  have hmem : (-1 : ℝ) ∈ Set.Iic (0 : ℝ) := mem_Iic.mpr (by norm_num)
  rw [heq] at hmem; linarith [mem_Ici.mp hmem]

/-! ### Automatic Continuity and Zero-Constant-Term Corollaries -/

section ContinuityAndCorollaries
variable {X : Type*}

private lemma tendsto_sum_nhds_zero (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma polySum_eq_sum_Icc_one {σ : ℕ} {q : ℕ → X → X → ℝ} {ϑ : X → X → ℝ} {e f : X}
    (hq₀ : q 0 e f = 0) : polySum σ q ϑ e f = ∑ υ ∈ Finset.Icc 1 σ, q υ e f * ϑ e f ^ υ := by
  rw [polySum_apply, ← Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le 1) le_rfl)]
  intro υ hυ0 hυ1
  rw [show υ = 0 by rcases Finset.mem_Icc.mp hυ0 with ⟨_, _⟩; rw [Finset.mem_Icc] at hυ1; omega,
    hq₀, zero_mul]

private lemma tendsto_zero_of_polySum_le {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ}
    {q : ℕ → X → X → ℝ} (hϑ : IsBipolarMetric E P ϑ)
    (hq : ∀ υ ∈ Finset.Icc 0 σ, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → 0 ≤ q υ e f)
    (hq₀ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 0 e f = 0)
    (hW : ∀ υ ∈ Finset.Icc 1 σ, ∃ W > 0, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q υ e f ≤ W)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q)
    (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f)
    {e₁ f₁ e₂ f₂ : ℕ → X} (he₁ : ∀ κ, e₁ κ ∈ E) (hf₁ : ∀ κ, f₁ κ ∈ P)
    (he₂ : ∀ κ, e₂ κ ∈ E) (hf₂ : ∀ κ, f₂ κ ∈ P)
    (hle : ∀ κ, polySum σ q ϑ (e₂ κ) (f₂ κ) ≤ π * polySum σ q ϑ (e₁ κ) (f₁ κ))
    (hlim : Tendsto (fun κ ↦ ϑ (e₁ κ) (f₁ κ)) atTop (nhds 0)) :
    Tendsto (fun κ ↦ ϑ (e₂ κ) (f₂ κ)) atTop (nhds 0) := by
  have hrhs : Tendsto (fun κ ↦ polySum σ q ϑ (e₁ κ) (f₁ κ)) atTop (nhds 0) := by
    rw [show (fun κ ↦ polySum σ q ϑ (e₁ κ) (f₁ κ)) =
        fun κ ↦ ∑ υ ∈ Finset.Icc 1 σ, q υ (e₁ κ) (f₁ κ) * ϑ (e₁ κ) (f₁ κ) ^ υ from
      funext fun κ ↦ polySum_eq_sum_Icc_one (hq₀ (he₁ κ) (hf₁ κ))]
    exact tendsto_sum_nhds_zero (Finset.Icc 1 σ) _ fun υ hυ ↦ by
      rcases hW υ hυ with ⟨W, _, hWle⟩
      have hυ0 := Finset.mem_Icc.mpr ⟨Nat.zero_le υ, (Finset.mem_Icc.mp hυ).2⟩
      have hυ_ne : υ ≠ 0 := by have := (Finset.mem_Icc.mp hυ).1; omega
      exact squeeze_zero
        (fun κ ↦ mul_nonneg (hq υ hυ0 (he₁ κ) (hf₁ κ)) (pow_nonneg (hϑ.nonneg (he₁ κ) (hf₁ κ)) υ))
        (fun κ ↦ mul_le_mul_of_nonneg_right (hWle (he₁ κ) (hf₁ κ))
          (pow_nonneg (hϑ.nonneg (he₁ κ) (hf₁ κ)) υ))
        (by simpa [zero_pow hυ_ne] using tendsto_const_nhds.mul (hlim.pow υ))
  have hpow : Tendsto (fun κ ↦ ϑ (e₂ κ) (f₂ κ) ^ ϱ) atTop (nhds 0) :=
    squeeze_zero (g := fun κ ↦ (π / Q) * polySum σ q ϑ (e₁ κ) (f₁ κ))
      (fun κ ↦ pow_nonneg (hϑ.nonneg (he₂ κ) (hf₂ κ)) ϱ) (fun κ ↦ by
        rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
        linarith [mul_pow_le_polySum hϑ hq hϱ hQ (he₂ κ) (hf₂ κ), hle κ])
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := π / Q)).mul hrhs)
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε; rcases hpow (ε ^ ϱ) (pow_pos hε ϱ) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hϑ.nonneg (he₂ n) (hf₂ n)) ϱ)] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hϑ.nonneg (he₂ n) (hf₂ n))]
  by_contra! hge; linarith [pow_le_pow_left₀ hε.le hge ϱ]

/-- Every covariant PC on $(E, P, \vartheta)$ with $q_0 \equiv 0$, $q_\upsilon \le W_\upsilon$
($1 \le \upsilon \le \sigma$), and $q_\varrho \ge Q > 0$ is covariantly continuous. -/
theorem IsCovariantPolyContraction.isCovariantContinuous
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hF : IsCovariantPolyContraction E P ϑ π σ q F)
    (hq₀ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 0 e f = 0)
    (hW : ∀ υ ∈ Finset.Icc 1 σ, ∃ W > 0, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q υ e f ≤ W)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) :
    IsCovariantContinuous E P ϑ F :=
  isCovariantContinuous_iff.mpr ⟨hF.isCovariantMap,
    fun _ hg _ hv hlim ↦ tendsto_zero_of_polySum_le hϑ hF.2.2.2.2.1 hq₀ hW hϱ hQpos hQ
      hg (fun _ ↦ hv) (fun κ ↦ hF.isCovariantMap.1 (hg κ)) (fun _ ↦ hF.isCovariantMap.2 hv)
      (fun κ ↦ hF.2.2.2.2.2 (hg κ) hv) hlim,
    fun _ hh _ hu hlim ↦ tendsto_zero_of_polySum_le hϑ hF.2.2.2.2.1 hq₀ hW hϱ hQpos hQ
      (fun _ ↦ hu) hh (fun _ ↦ hF.isCovariantMap.1 hu) (fun κ ↦ hF.isCovariantMap.2 (hh κ))
      (fun κ ↦ hF.2.2.2.2.2 hu (hh κ)) hlim⟩

/-- Every contravariant PC on $(E, P, \vartheta)$ with $q_0 \equiv 0$, $q_\upsilon \le W_\upsilon$
($1 \le \upsilon \le \sigma$), and $q_\varrho \ge Q > 0$ is contravariantly continuous. -/
theorem IsContravariantPolyContraction.isContravariantContinuous
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hF : IsContravariantPolyContraction E P ϑ π σ q F)
    (hq₀ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 0 e f = 0)
    (hW : ∀ υ ∈ Finset.Icc 1 σ, ∃ W > 0, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q υ e f ≤ W)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) :
    IsContravariantContinuous E P ϑ F :=
  isContravariantContinuous_iff.mpr ⟨hF.isContravariantMap,
    fun _ hg _ hv hlim ↦ tendsto_zero_of_polySum_le hϑ hF.2.2.2.2.1 hq₀ hW hϱ hQpos hQ
      hg (fun _ ↦ hv) (fun _ ↦ hF.isContravariantMap.2 hv) (fun κ ↦ hF.isContravariantMap.1 (hg κ))
      (fun κ ↦ hF.2.2.2.2.2 (hg κ) hv) hlim,
    fun _ hh _ hu hlim ↦ tendsto_zero_of_polySum_le hϑ hF.2.2.2.2.1 hq₀ hW hϱ hQpos hQ
      (fun _ ↦ hu) hh (fun κ ↦ hF.isContravariantMap.2 (hh κ)) (fun _ ↦ hF.isContravariantMap.1 hu)
      (fun κ ↦ hF.2.2.2.2.2 hu (hh κ)) hlim⟩

/-- Fixed-point corollary for covariant PCs with $q_0 \equiv 0$, $q_\upsilon \le W_\upsilon$, and
$q_\varrho \ge Q > 0$ at some $\varrho \in \{1, \dots, \sigma\}$ on a complete bipolar MS. -/
theorem IsCovariantPolyContraction.exists_fixedPt_of_q_zero
    {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsCovariantPolyContraction E P ϑ π σ q F)
    (hq₀ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 0 e f = 0)
    (hW : ∀ υ ∈ Finset.Icc 1 σ, ∃ W > 0, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q υ e f ≤ W)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧ (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u :=
  hF.exists_fixedPt hϑ hcomp (hF.isCovariantContinuous hϑ hq₀ hW hϱ hQpos hQ) hϱ hQpos hQ

/-- Fixed-point corollary for positive constant-coefficient covariant PCs on complete bipolar
metric spaces, without assuming prior continuity of $F$. -/
theorem exists_fixedPt_of_const_polyContraction
    {E P : Set X} {ϑ : X → X → ℝ} {π : ℝ} {σ : ℕ} {c : ℕ → ℝ} {F : X → X}
    (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hπ₀ : 0 < π) (hπ₁ : π < 1) (hσ : 1 ≤ σ) (hcov : IsCovariantMap E P F)
    (hc : ∀ υ ∈ Finset.Icc 1 σ, 0 < c υ)
    (hineq : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P →
      (∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ (F e) (F f) ^ υ) ≤ π * ∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ e f ^ υ) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧ (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
        BiconvergesTo E P ϑ (fun κ ↦ F^[κ] g₀) (fun κ ↦ F^[κ] h₀) u := by
  let q : ℕ → X → X → ℝ := fun υ _ _ ↦ if υ = 0 then 0 else c υ
  have hsum_eq : ∀ x y : X,
      (∑ υ ∈ Finset.Icc 0 σ, q υ x y * ϑ x y ^ υ) = ∑ υ ∈ Finset.Icc 1 σ, c υ * ϑ x y ^ υ :=
    fun x y ↦ (polySum_eq_sum_Icc_one (q := q) rfl).trans (Finset.sum_congr rfl fun υ hυ ↦ by
      simp [q, show υ ≠ 0 by have := (Finset.mem_Icc.mp hυ).1; omega])
  have hF : IsCovariantPolyContraction E P ϑ π σ q F := ⟨hπ₀, hπ₁, hσ, hcov, fun υ hυ _ _ _ _ ↦ by
    by_cases h0 : υ = 0
    · simp [q, h0]
    · simp only [q, h0, ↓reduceIte]
      exact (hc υ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hυ).2⟩)).le,
    fun _ he _ hf ↦ by rw [hsum_eq, hsum_eq]; exact hineq he hf⟩
  have h1_mem : 1 ∈ Finset.Icc 1 σ := Finset.mem_Icc.mpr ⟨le_rfl, hσ⟩
  refine hF.exists_fixedPt_of_q_zero hϑ hcomp (fun _ _ _ _ ↦ rfl)
    (fun υ hυ ↦ ⟨c υ, hc υ hυ, fun _ _ _ _ ↦ ?_⟩) h1_mem (hc 1 h1_mem) (fun _ _ _ _ ↦ by simp [q])
  simp [q, show υ ≠ 0 by have := (Finset.mem_Icc.mp hυ).1; omega]
end ContinuityAndCorollaries

/-- Counterexample to the reversed inequality $q_\varrho(e, f) \le Q$: on $(\mathbb{R}, \mathbb{R},
\mathrm{dist})$, $F(x) = x + 1$ with $\pi = 1 / 2$, $\sigma = 1$, $q \equiv 0$, $W_1 = 1$,
$\varrho = 1$, and $Q = 1$ satisfies all literal assumptions yet has no fixed point. -/
theorem errata_cor3_4_upper_bound_typo_counterexample :
    let E : Set ℝ := Set.univ; let P : Set ℝ := Set.univ
    let F : ℝ → ℝ := fun x ↦ x + 1; let q : ℕ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    IsBipolarMetric E P dist ∧ IsComplete E P dist ∧
      IsCovariantPolyContraction E P dist (1 / 2) 1 q F ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 0 e f = 0) ∧
      (∀ υ ∈ Finset.Icc 1 1, ∃ W > 0, ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q υ e f ≤ W) ∧
      (1 ∈ Finset.Icc 1 1 ∧ (0 : ℝ) < 1 ∧ ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → q 1 e f ≤ 1) ∧
      ∀ x : ℝ, ¬ Function.IsFixedPt F x := by
  dsimp only
  exact ⟨isBipolarMetric_univ_dist, isComplete_univ_dist_iff.mpr inferInstance,
    ⟨by norm_num, by norm_num, le_rfl, ⟨mapsTo_univ _ _, mapsTo_univ _ _⟩,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨1, one_pos, fun _ _ _ _ ↦ zero_le_one⟩,
    ⟨by decide, one_pos, fun _ _ _ _ ↦ zero_le_one⟩, fun x hx ↦ by linarith [hx.eq]⟩

/-! ### Five-Point Discrete Analysis, Three-Cycle Obstruction, and Repaired Non-Banach Witness -/

/-- No covariant PC on $(E, P, \vartheta)$ with $q_\varrho \ge Q > 0$ ($\varrho \in \{1, \dots,
\sigma\}$) can have central points $a, b, c \in E \cap P$ with $a \ne b$ and $a \mapsto b \mapsto
c \mapsto a$. -/
theorem errata_ex3_6_three_cycle_not_polyContraction
    {X : Type*} {E P : Set X} {ϑ : X → X → ℝ} {π Q : ℝ} {σ ϱ : ℕ} {q : ℕ → X → X → ℝ}
    {F : X → X} (hϑ : IsBipolarMetric E P ϑ) (hF : IsCovariantPolyContraction E P ϑ π σ q F)
    (hϱ : ϱ ∈ Finset.Icc 1 σ) (hQpos : 0 < Q) (hQ : ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → Q ≤ q ϱ e f)
    {a b c : X} (ha : a ∈ E ∩ P) (hb : b ∈ E ∩ P) (hc : c ∈ E ∩ P)
    (hne : a ≠ b) (hab : F a = b) (hbc : F b = c) (hca : F c = a) : False := by
  have h1 : polySum σ q ϑ b c ≤ π * polySum σ q ϑ a b := by
    simpa [polySum_apply, hab, hbc] using hF.2.2.2.2.2 ha.1 hb.2
  have h2 : polySum σ q ϑ c a ≤ π * polySum σ q ϑ b c := by
    simpa [polySum_apply, hbc, hca] using hF.2.2.2.2.2 hb.1 hc.2
  have h3 : polySum σ q ϑ a b ≤ π * polySum σ q ϑ c a := by
    simpa [polySum_apply, hca, hab] using hF.2.2.2.2.2 hc.1 ha.2
  have hpow_zero := eq_zero_of_mul_le_of_le_mul hQpos (pow_nonneg (hϑ.nonneg ha.1 hb.2) ϱ)
    (mul_pow_le_polySum hϑ hF.2.2.2.2.1 hϱ hQ ha.1 hb.2)
    (pow_lt_one₀ hF.1.le hF.2.1 (by norm_num : 3 ≠ 0))
    (h3.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 hF.1.le))
      hF.1.le).trans_eq (by ring)))
  exact hne ((hϑ.eq_zero_iff ha.1 hb.2).mp (eq_zero_of_pow_eq_zero hpow_zero))

/-- Discrete metric on `Fin 5` (`0..4` indexing `{1, 2, 3, 4, 5}`). -/
def discreteBipolarDistFin5 (x y : Fin 5) : ℝ := if x = y then 0 else 1
lemma discreteBipolarDistFin5_def (x y : Fin 5) :
    discreteBipolarDistFin5 x y = if x = y then 0 else 1 := rfl
@[simp, grind =]
lemma discreteBipolarDistFin5_apply (x y : Fin 5) :
    discreteBipolarDistFin5 x y = if x = y then 0 else 1 := rfl

/-- On `Fin 5`, the literal map `0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1, 4 ↦ 3` has the $3$-cycle
`1 ↦ 2 ↦ 3 ↦ 1` and, for the literal symmetric weight $q_0$ (`q₀ 0 3 = 2`, `q₀ 0 1 = 4`), yields
`q₀ (F 0) (F 3) + discreteBipolarDistFin5 (F 0) (F 3) = 5` at `(0, 3)`, strictly exceeding both
`(1 / 2) * (q₀ 0 3 + discreteBipolarDistFin5 0 3)` and
`(1 / 2) * q₀ 0 3 + discreteBipolarDistFin5 0 3`. -/
theorem errata_ex3_6_literal_table_violation :
    let F : Fin 5 → Fin 5 :=
      fun x ↦ if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 1 else 3
    let q₀ : Fin 5 → Fin 5 → ℝ := fun x y ↦
      let a := min x y; let b := max x y
      if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 4
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) then 3
      else if (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) then 5
      else if a = 0 ∧ b = 3 then 2 else if a = 0 ∧ b = 4 then 1
      else if a = 1 ∧ b = 3 then 7 else 8
    (∀ x y : Fin 5, q₀ x y = q₀ y x) ∧ (∀ x : Fin 5, q₀ x x = 0) ∧
      F 1 = 2 ∧ F 2 = 3 ∧ F 3 = 1 ∧
      q₀ (F 0) (F 3) + discreteBipolarDistFin5 (F 0) (F 3) = 5 ∧
      (1 / 2) * (q₀ 0 3 + discreteBipolarDistFin5 0 3) <
        q₀ (F 0) (F 3) + discreteBipolarDistFin5 (F 0) (F 3) ∧
      (1 / 2) * q₀ 0 3 + discreteBipolarDistFin5 0 3 <
        q₀ (F 0) (F 3) + discreteBipolarDistFin5 (F 0) (F 3) := by
  intro F q₀
  have hq01 : q₀ 0 1 = 4 := by
    simp only [q₀, show min (0 : Fin 5) 1 = 0 by decide, show max (0 : Fin 5) 1 = 1 by decide]
    norm_num
  have hq03 : q₀ 0 3 = 2 := by
    simp only [q₀, show min (0 : Fin 5) 3 = 0 by decide, show max (0 : Fin 5) 3 = 3 by decide]
    norm_num
  refine ⟨fun x y ↦ by simp only [q₀, min_comm x y, max_comm x y], fun x ↦ by simp [q₀],
    rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    (rw [show F 0 = 0 from rfl, show F 3 = 1 from rfl, hq01]; (try rw [hq03])
     norm_num [discreteBipolarDistFin5_apply])

/-- Repaired covariant map on `Fin 5` (`0 ↦ 0, 1 ↦ 0, 2 ↦ 1, 3 ↦ 0, 4 ↦ 3`). -/
def repairedPolyMapFin5 (x : Fin 5) : Fin 5 := if x = 2 then 1 else if x = 4 then 3 else 0
lemma repairedPolyMapFin5_def (x : Fin 5) :
    repairedPolyMapFin5 x = if x = 2 then 1 else if x = 4 then 3 else 0 := rfl
@[simp, grind =]
lemma repairedPolyMapFin5_apply (x : Fin 5) :
    repairedPolyMapFin5 x = if x = 2 then 1 else if x = 4 then 3 else 0 := rfl

/-- Repaired zero-degree weight $q_0$ on `Fin 5` (`0` at `(0, 0)`, `3` on depth-$2$ pairs, `1` on
depth-$1$ pairs). -/
def repairedPolyQ0Fin5 (x y : Fin 5) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else if x = 2 ∨ y = 4 then 3 else 1
lemma repairedPolyQ0Fin5_def (x y : Fin 5) :
    repairedPolyQ0Fin5 x y = if x = 0 ∧ y = 0 then 0 else if x = 2 ∨ y = 4 then 3 else 1 := rfl
@[simp, grind =]
lemma repairedPolyQ0Fin5_apply (x y : Fin 5) :
    repairedPolyQ0Fin5 x y = if x = 0 ∧ y = 0 then 0 else if x = 2 ∨ y = 4 then 3 else 1 := rfl

/-- `discreteBipolarDistFin5` is a bipolar metric on $(\{0, 1, 2\}, \{0, 3, 4\})$. -/
theorem isBipolarMetric_discreteBipolarDistFin5 :
    IsBipolarMetric ({0, 1, 2} : Set (Fin 5)) {0, 3, 4} discreteBipolarDistFin5 := by
  have hnn : ∀ x y, 0 ≤ discreteBipolarDistFin5 x y := fun x y ↦ by
    simp only [discreteBipolarDistFin5_apply]; split_ifs <;> norm_num
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun e _ f _ ↦ hnn e f,
    fun _ _ _ _ ↦ by simp only [discreteBipolarDistFin5_apply]; split_ifs with h <;> simp [h],
    fun _ _ _ _ ↦ by simp only [discreteBipolarDistFin5_apply, eq_comm], fun e _ r _ z _ f _ ↦ ?_⟩
  by_cases hef : e = f
  · linarith [show discreteBipolarDistFin5 e f = 0 by simp [hef], hnn e z, hnn r z, hnn r f]
  · have h1 : discreteBipolarDistFin5 e f = 1 := by simp [hef]
    by_cases hez : e = z
    · by_cases hrz : r = z
      · have hrf : r ≠ f := fun h ↦ hef (hez.trans (hrz.symm.trans h))
        linarith [show discreteBipolarDistFin5 r f = 1 by simp [hrf], hnn e z, hnn r z]
      · linarith [show discreteBipolarDistFin5 r z = 1 by simp [hrz], hnn e z, hnn r f]
    · linarith [show discreteBipolarDistFin5 e z = 1 by simp [hez], hnn r z, hnn r f]

/-- `repairedPolyMapFin5` is covariantly continuous on
$(\{0, 1, 2\}, \{0, 3, 4\}, \mathrm{discreteBipolarDistFin5})$. -/
theorem isCovariantContinuous_repairedPolyMapFin5 :
    IsCovariantContinuous ({0, 1, 2} : Set (Fin 5)) {0, 3, 4}
      discreteBipolarDistFin5 repairedPolyMapFin5 := by
  have hcov : IsCovariantMap ({0, 1, 2} : Set (Fin 5)) {0, 3, 4} repairedPolyMapFin5 :=
    ⟨fun e he ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at he ⊢
      rcases he with rfl | rfl | rfl <;> decide,
    fun f hf ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hf ⊢
      rcases hf with rfl | rfl | rfl <;> decide⟩
  have hnn : ∀ x y, 0 ≤ discreteBipolarDistFin5 x y := fun x y ↦ by
    simp only [discreteBipolarDistFin5_apply]; split_ifs <;> norm_num
  have hle : ∀ x y, discreteBipolarDistFin5 (repairedPolyMapFin5 x) (repairedPolyMapFin5 y) ≤
      discreteBipolarDistFin5 x y := fun x y ↦ by
    by_cases h : x = y
    · subst h; simp
    · simp only [h, discreteBipolarDistFin5_apply, ↓reduceIte]; split_ifs <;> norm_num
  exact isCovariantContinuous_iff.mpr ⟨hcov,
    fun g _ v _ hlim ↦ squeeze_zero (fun n ↦ hnn _ _) (fun n ↦ hle (g n) v) hlim,
    fun h _ u _ hlim ↦ squeeze_zero (fun n ↦ hnn _ _) (fun n ↦ hle u (h n)) hlim⟩

/-- `repairedPolyMapFin5` is a degree-$1$ covariant polynomial contraction with
$\pi = 1 / 2$, $q_0 = \mathrm{repairedPolyQ0Fin5}$, and $q_1 \equiv 1$. -/
theorem isCovariantPolyContraction_repairedPolyMapFin5 :
    IsCovariantPolyContraction ({0, 1, 2} : Set (Fin 5)) {0, 3, 4} discreteBipolarDistFin5
      (1 / 2) 1 (fun υ x y ↦ if υ = 0 then repairedPolyQ0Fin5 x y else 1)
      repairedPolyMapFin5 := by
  refine ⟨by norm_num, by norm_num, le_rfl,
    isCovariantContinuous_repairedPolyMapFin5.isCovariantMap,
    fun υ _ e _ f _ ↦ by simp only [repairedPolyQ0Fin5_apply]; split_ifs <;> norm_num,
    fun e he f hf ↦ ?_⟩
  rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, Nat.one_ne_zero, pow_zero,
    pow_one, mul_one, one_mul]
  simp only [mem_insert_iff, mem_singleton_iff] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    norm_num [repairedPolyMapFin5_apply, repairedPolyQ0Fin5_apply, discreteBipolarDistFin5_apply]

/-- `repairedPolyMapFin5` is not a covariant Banach contraction for any $k : \mathbb{R}$. -/
theorem not_isCovariantBanachContraction_repairedPolyMapFin5 (k : ℝ) :
    ¬ IsCovariantBanachContraction ({0, 1, 2} : Set (Fin 5)) {0, 3, 4}
      discreteBipolarDistFin5 k repairedPolyMapFin5 := fun hban ↦ by
  have h24 := hban.2.2.2 (show (2 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) by simp)
    (show (4 : Fin 5) ∈ ({0, 3, 4} : Set (Fin 5)) by simp)
  norm_num [repairedPolyMapFin5_apply, discreteBipolarDistFin5_apply] at h24; linarith [hban.2.1]

/-- Repaired five-point discrete witness on $E = \{0, 1, 2\}$ and $P = \{0, 3, 4\}$: $(E, P,
\mathrm{discreteBipolarDistFin5})$ is complete with $E \ne P$, `repairedPolyQ0Fin5 2 4 ≠ 0`, and
`repairedPolyMapFin5` is not a Banach contraction for any $k$, yet satisfies all hypotheses of
`IsCovariantPolyContraction.exists_fixedPt` with unique fixed point `0`. -/
theorem exists_fixedPt_repairedPolyMapFin5 :
    let E : Set (Fin 5) := {0, 1, 2}; let P : Set (Fin 5) := {0, 3, 4}
    IsBipolarMetric E P discreteBipolarDistFin5 ∧ IsComplete E P discreteBipolarDistFin5 ∧
      E ≠ P ∧ repairedPolyQ0Fin5 2 4 ≠ 0 ∧
      (∀ k : ℝ, ¬ IsCovariantBanachContraction E P discreteBipolarDistFin5 k repairedPolyMapFin5) ∧
      ∃ u ∈ E ∩ P, Function.IsFixedPt repairedPolyMapFin5 u ∧ u = 0 ∧
        (∀ w ∈ E ∪ P, Function.IsFixedPt repairedPolyMapFin5 w → w = u) ∧
        ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P → BiconvergesTo E P discreteBipolarDistFin5
          (fun κ ↦ repairedPolyMapFin5^[κ] g₀) (fun κ ↦ repairedPolyMapFin5^[κ] h₀) u := by
  dsimp only
  have hϑ := isBipolarMetric_discreteBipolarDistFin5; have hcomp := IsComplete.of_finite hϑ
  have hne : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 3, 4} := fun heq ↦ by
    have h1 : (1 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := by simp
    rw [heq] at h1; simp at h1
  rcases isCovariantPolyContraction_repairedPolyMapFin5.exists_fixedPt hϑ hcomp
    isCovariantContinuous_repairedPolyMapFin5 (by decide : 1 ∈ Finset.Icc 1 1) one_pos
    (fun _ _ _ _ ↦ by norm_num) with ⟨u, hu_mem, hu_fix, hu_uniq, hu_conv⟩
  exact ⟨hϑ, hcomp, hne, by norm_num [repairedPolyQ0Fin5_apply],
    not_isCovariantBanachContraction_repairedPolyMapFin5, u, hu_mem, hu_fix,
    (hu_uniq 0 (Or.inl (by simp)) (by decide : Function.IsFixedPt repairedPolyMapFin5 0)).symm,
    hu_uniq, hu_conv⟩

/-! ### Interval Picard-Continuous Step Family and Picard-Continuity Separation -/

/-- Endpoint-escape counterexample: for $q = 4 < 5 = w$, $(q + w) / 3 = 3 \notin [q, w]$. -/
theorem errata_ex3_8_endpoint_escape_counterexample :
    (4 : ℝ) < 5 ∧ ((4 : ℝ) + 5) / 3 ∉ Set.Icc (4 : ℝ) 5 :=
  ⟨by norm_num, fun h ↦ by norm_num [mem_Icc] at h⟩

/-- Repaired discontinuous step map sending $w$ and $\nu$ to $q + \min(w - q, \nu - q) / 3$ and
all other points to $q$. -/
noncomputable def intervalPicardStep (q w ν x : ℝ) : ℝ :=
  if x = w ∨ x = ν then q + min (w - q) (ν - q) / 3 else q
lemma intervalPicardStep_def (q w ν x : ℝ) :
    intervalPicardStep q w ν x =
      if x = w ∨ x = ν then q + min (w - q) (ν - q) / 3 else q := rfl
@[simp, grind =]
lemma intervalPicardStep_apply (q w ν x : ℝ) :
    intervalPicardStep q w ν x =
      if x = w ∨ x = ν then q + min (w - q) (ν - q) / 3 else q := rfl

private lemma intervalPicardStep_bounds {q w ν : ℝ} (hqw : q < w) (hqν : q < ν) (x : ℝ) :
    q ≤ intervalPicardStep q w ν x ∧
      intervalPicardStep q w ν x < w ∧ intervalPicardStep q w ν x < ν := by
  have hmin_pos : 0 < min (w - q) (ν - q) := lt_min (sub_pos.mpr hqw) (sub_pos.mpr hqν)
  have hmin_w := min_le_left (w - q) (ν - q); have hmin_ν := min_le_right (w - q) (ν - q)
  simp only [intervalPicardStep_apply]; split_ifs
  · exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨le_rfl, hqw, hqν⟩

private lemma intervalPicardStep_iterate_add_two {q w ν : ℝ} (hqw : q < w) (hqν : q < ν)
    (x : ℝ) (κ : ℕ) : (intervalPicardStep q w ν)^[κ + 2] x = q := by
  have hb := intervalPicardStep_bounds hqw hqν x
  have hnot : ¬ (intervalPicardStep q w ν x = w ∨ intervalPicardStep q w ν x = ν) := by
    rintro (hw | hν) <;> linarith [hb.2.1, hb.2.2]
  have hnot_q : ¬ (q = w ∨ q = ν) := by rintro (hw | hν) <;> linarith
  induction κ with
  | zero =>
    rw [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_one,
      intervalPicardStep_apply, ite_eq_right hnot]
  | succ κ ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply', ih, intervalPicardStep_apply,
      ite_eq_right hnot_q]

/-- For all $q < w$ and $q < \nu$, `intervalPicardStep q w ν` is covariant on
$([q, w], [q, \nu])$. -/
theorem isCovariantMap_intervalPicardStep {q w ν : ℝ} (hqw : q < w) (hqν : q < ν) :
    IsCovariantMap (Set.Icc q w) (Set.Icc q ν) (intervalPicardStep q w ν) :=
  let b := intervalPicardStep_bounds hqw hqν
  ⟨fun x _ ↦ ⟨(b x).1, (b x).2.1.le⟩, fun x _ ↦ ⟨(b x).1, (b x).2.2.le⟩⟩

/-- For all $q < w$ and $q < \nu$, `intervalPicardStep q w ν` is Picard-continuous on
$([q, w], [q, \nu], \mathrm{dist})$. -/
theorem isPicardContinuous_intervalPicardStep {q w ν : ℝ} (hqw : q < w) (hqν : q < ν) :
    IsPicardContinuous (Set.Icc q w) (Set.Icc q ν) dist (intervalPicardStep q w ν) := by
  rw [isPicardContinuous_iff]; intro g _ h _ hlim
  have hshift : Tendsto (fun κ ↦ (intervalPicardStep q w ν)^[κ + 2] g) atTop (nhds h) :=
    leftConvergesTo_dist_iff.mp (hlim.shift 2)
  have hconst : Tendsto (fun κ ↦ (intervalPicardStep q w ν)^[κ + 2] g) atTop (nhds q) := by
    simpa only [intervalPicardStep_iterate_add_two hqw hqν] using tendsto_const_nhds
  have hhq : h = q := tendsto_nhds_unique hshift hconst
  have hnot_q : ¬ (q = w ∨ q = ν) := by rintro (hw | hν) <;> linarith
  rw [hhq, leftConvergesTo_dist_iff]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun κ hκ ↦ ?_⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hκ; dsimp only
  rw [← Function.iterate_succ_apply' (intervalPicardStep q w ν) (m + 1) g,
    intervalPicardStep_iterate_add_two hqw hqν, intervalPicardStep_apply, ite_eq_right hnot_q]

/-- For all $q < w$ and $q < \nu$, `intervalPicardStep q w ν` is not covariantly continuous on
$([q, w], [q, \nu], \mathrm{dist})$. -/
theorem not_isCovariantContinuous_intervalPicardStep {q w ν : ℝ} (hqw : q < w) (hqν : q < ν) :
    ¬ IsCovariantContinuous (Set.Icc q w) (Set.Icc q ν) dist (intervalPicardStep q w ν) := by
  intro hcont
  let t : ℝ := min w ν; have hdiff : 0 < t - q := sub_pos.mpr (lt_min hqw hqν)
  let g : ℕ → ℝ := fun n ↦ t - (t - q) / ((n : ℝ) + 2)
  have hg_lt : ∀ n, g n < t := fun n ↦ by
    have hp := div_pos hdiff (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < n + 2)
    dsimp only [g]; linarith
  have hg_mem : ∀ n, g n ∈ Set.Icc q w := fun n ↦ by
    have hle := div_le_self hdiff.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 2)
    exact ⟨by dsimp only [g]; linarith, (hg_lt n).le.trans (min_le_left w ν)⟩
  have hg_lim : Tendsto g atTop (nhds t) := by
    simpa [g] using (tendsto_const_nhds (x := t)).sub ((tendsto_const_nhds (x := t - q)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have himg := leftConvergesTo_dist_iff.mp ((isCovariantContinuous_iff.mp hcont).2.1 g hg_mem
    ⟨(lt_min hqw hqν).le, min_le_right w ν⟩ (leftConvergesTo_dist_iff.mpr hg_lim))
  have heq : (fun n ↦ intervalPicardStep q w ν (g n)) = fun _ ↦ q := funext fun n ↦ by
    rw [intervalPicardStep_apply, ite_eq_right (fun h ↦ h.elim
      (fun hw ↦ by linarith [hg_lt n, min_le_left w ν])
      (fun hν ↦ by linarith [hg_lt n, min_le_right w ν]))]
  have hcontra : intervalPicardStep q w ν t = q :=
    tendsto_nhds_unique himg (heq ▸ tendsto_const_nhds)
  rw [intervalPicardStep_apply, ite_eq_left (min_choice w ν)] at hcontra
  linarith [lt_min (sub_pos.mpr hqw) (sub_pos.mpr hqν)]

/-- `picardDiscontStep` on $([0, 1], [0, 1], \mathrm{dist})$ is a degree-$1$ covariant PC with
$\pi = 1 / 2$, $q_1 \equiv 1$, and $q_0(x, y) = 2$ if $x \ne y \land (x = 1 \lor y = 1)$. -/
theorem isCovariantPolyContraction_picardDiscontStep :
    IsCovariantPolyContraction (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) dist (1 / 2) 1
      (fun υ x y ↦ if υ = 0 then (if x ≠ y ∧ (x = 1 ∨ y = 1) then 2 else 0) else 1)
      picardDiscontStep := by
  refine ⟨by norm_num, by norm_num, le_rfl, isCovariantMap_picardDiscontStep,
    fun υ _ _ _ _ _ ↦ by dsimp only; split_ifs <;> norm_num, fun e _ f _ ↦ ?_⟩
  rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, Nat.one_ne_zero, pow_zero,
    pow_one, mul_one, one_mul]
  have hne1 : ∀ z, picardDiscontStep z ≠ 1 := fun z ↦ by
    simp only [picardDiscontStep_apply]; split_ifs <;> norm_num
  rw [ite_eq_right (fun ⟨_, h⟩ ↦ h.elim (hne1 e) (hne1 f)), zero_add]
  by_cases he1 : e = 1 <;> by_cases hf1 : f = 1
  · subst he1 hf1; simp [picardDiscontStep_apply]
  · rw [ite_eq_left ⟨by rintro rfl; exact hf1 he1, Or.inl he1⟩]
    simp only [picardDiscontStep_apply, he1, hf1, ↓reduceIte, Real.dist_eq]
    norm_num; linarith [abs_nonneg (1 - f)]
  · rw [ite_eq_left ⟨by rintro rfl; exact he1 hf1, Or.inr hf1⟩]
    simp only [picardDiscontStep_apply, he1, hf1, ↓reduceIte, Real.dist_eq]
    norm_num; linarith [abs_nonneg (e - 1)]
  · rw [ite_eq_right (fun ⟨_, h⟩ ↦ h.elim he1 hf1)]
    simp only [picardDiscontStep_apply, he1, hf1, ↓reduceIte, dist_self]
    linarith [dist_nonneg (x := e) (y := f)]

/-- Separating witness: on $([0, 1], [0, 1], \mathrm{dist})$, `picardDiscontStep` satisfies all
hypotheses of `IsCovariantPolyContraction.exists_fixedPt_of_isPicardContinuous` while failing
`IsCovariantContinuous`. -/
theorem exists_fixedPt_picardDiscontStep_separating :
    let E : Set ℝ := Set.Icc 0 1
    let q : ℕ → ℝ → ℝ → ℝ :=
      fun υ x y ↦ if υ = 0 then (if x ≠ y ∧ (x = 1 ∨ y = 1) then 2 else 0) else 1
    IsBipolarMetric E E dist ∧ IsComplete E E dist ∧
      IsCovariantPolyContraction E E dist (1 / 2) 1 q picardDiscontStep ∧
      IsPicardContinuous E E dist picardDiscontStep ∧
      ¬ IsCovariantContinuous E E dist picardDiscontStep ∧
      (∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ E → (1 : ℝ) ≤ q 1 e f) ∧
      ∃ u ∈ E ∩ E, Function.IsFixedPt picardDiscontStep u ∧
        (∀ w ∈ E ∪ E, Function.IsFixedPt picardDiscontStep w → w = u) ∧
        ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ E → BiconvergesTo E E dist
          (fun κ ↦ picardDiscontStep^[κ] g₀) (fun κ ↦ picardDiscontStep^[κ] h₀) u := by
  dsimp only; have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hϑ := isBipolarMetric_dist hne hne
  have hcomp := IsComplete.of_isClosed_metricSpace (E := Set.Icc (0 : ℝ) 1)
    (P := Set.Icc (0 : ℝ) 1) isClosed_Icc isClosed_Icc
  exact ⟨hϑ, hcomp, isCovariantPolyContraction_picardDiscontStep,
    isPicardContinuous_picardDiscontStep, not_isCovariantContinuous_picardDiscontStep,
    fun _ _ _ _ ↦ by norm_num,
    isCovariantPolyContraction_picardDiscontStep.exists_fixedPt_of_isPicardContinuous hϑ hcomp
      isPicardContinuous_picardDiscontStep (by decide : 1 ∈ Finset.Icc 1 1) one_pos
      (fun _ _ _ _ ↦ by norm_num)⟩

end Papers.arxiv_2508_05566
