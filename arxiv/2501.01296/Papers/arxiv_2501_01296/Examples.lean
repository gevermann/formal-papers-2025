module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01296.Defs
public import Papers.arxiv_2501_01296.TreeGraph
public import Papers.arxiv_2501_01296.WeightedShift
public import Papers.arxiv_2501_01296.HyperRange
public import Papers.arxiv_2501_01296.WoldDecomposition
public import Papers.arxiv_2501_01296.QuasiBrownianTree

/-!
# Examples of Analytic Norm-Increasing Weighted Shifts Without Wold-Type Decomposition

This module combines the quasi-Brownian tree calculations from `QuasiBrownianTree` with the
Wold-type decomposition characterization from `WoldDecomposition` to prove Proposition 5.1, the
non-$3$-concavity observation preceding Example 5.2, and Example 5.2, together with explicit
non-degenerate witnesses for both cases of Theorem 1.3 and for Corollary 4.5. All results are
proved under standard Lean axioms.

## Main declarations

* `qbShift_isAnalytic`, `qbShift_not_hasWoldTypeDecomposition`,
  `proposition_qb_analytic_no_wold`: Proposition 5.1 (`prop-exam`).
* `qbShift_not_isMConcave_three`: proof that no shift in Proposition 5.1 is $3$-concave.
* `example_three_expansion_no_wold`, `example_concrete_three_expansion_no_wold`,
  `exists_analytic_normIncreasing_three_expansion_no_wold`: Example 5.2 (`Exam-ce`), both for the
  general quadratic family and for the explicit choice $p_m(n) = 1 + n + n^2$.
* `qbIsoWeights`, `qbIsoShift`, `qbIsoShift_case_i_witness`, `intUnitShift`,
  `intUnitShift_case_ii_witness`: non-degenerate witnesses realizing Case (i) and Case (ii) of
  Theorem 1.3 and Corollary 4.5.

## Source correspondence

Corresponds to Section 5 (Proposition 5.1 / `prop-exam`, the non-$3$-concavity remark, and
Example 5.2 / `Exam-ce`) of Sameer Chavan and Shailesh Trivedi, *Wold-type decomposition for
left-invertible weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.

## Formalization Notes

None in this module (the Section 5 prose sign typo and $\alpha_{\boldsymbol{\lambda}'}((0, 0))$
term discrepancy are documented in `QuasiBrownianTree` and `README.md#formalization-notes`).
-/

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2501_01296

/-! ### Proposition 5.1: Analytic norm-increasing shifts without Wold-type decomposition -/

section Proposition51

/-- For any positive coefficient sequences `a, b : ℤ → ℝ` bounded above, the quasi-Brownian
weighted shift `qbShift a b` is analytic. -/
theorem qbShift_isAnalytic {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b)) :
    IsAnalytic (qbShift a b ha hb hsup_a hsup_b) := by
  have hS := isWeightedShift_qbShift ha hb hsup_a hsup_b
  have hleft := qbShift_isLeftInvertible ha hb hsup_a hsup_b
  rw [isAnalytic_iff_alpha_eq_top hS hleft]
  intro v
  by_contra hne
  have hlt : alpha qbTree (qbWeights a b) v < ⊤ := lt_top_iff_ne_top.mpr hne
  have h0 : alpha qbTree (qbWeights a b) (0, 0) < ⊤ :=
    alpha_lt_top_forall_of_exists hS hleft hlt (0, 0)
  rw [qbWeights_alpha_eq_top ha hb 0] at h0
  exact lt_irrefl ⊤ h0

/-- If additionally $\inf_{m \in \mathbb{Z}} b_m > 0$, then `qbShift a b` does not have a
Wold-type decomposition. -/
theorem qbShift_not_hasWoldTypeDecomposition {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hinf_b : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ, c ≤ b m) :
    ¬ HasWoldTypeDecomposition (qbShift a b ha hb hsup_a hsup_b) := by
  have hS := isWeightedShift_qbShift ha hb hsup_a hsup_b
  have hleft := qbShift_isLeftInvertible ha hb hsup_a hsup_b
  intro hWold
  rw [theorem_wold_type_decomposition hS hleft] at hWold
  rcases hWold with ⟨h1, _⟩ | ⟨h2, _⟩
  · have htop :
        alpha qbTree
          (cauchyDualWeights qbTree (qbWeights a b) (qbShift a b ha hb hsup_a hsup_b))
          (0, 1) = ⊤ := (h1 (0, 1)).2
    have hlt := qbWeights_cauchyDual_alpha_lt_top ha hb hsup_a hsup_b hinf_b
    rw [htop] at hlt
    exact lt_irrefl ⊤ hlt
  · have hlt := h2.1 (0, 0)
    rw [qbWeights_alpha_eq_top ha hb 0] at hlt
    exact lt_irrefl ⊤ hlt

/-- **Proposition 5.1** (`prop-exam`): for every bi-infinite sequence of quadratic polynomials
$p_m(x) = 1 + a_m x + b_m x^2$ with positive coefficients satisfying
$\sup_m a_m < \infty$, $\sup_m b_m < \infty$, and $\inf_m b_m > 0$, the associated weighted shift
$S_{\boldsymbol{\lambda}}$ on $\mathcal{T}_{qb}$ is bounded, analytic, norm-increasing, and lacks
a Wold-type decomposition. -/
theorem proposition_qb_analytic_no_wold {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hinf_b : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ, c ≤ b m) :
    IsAnalytic (qbShift a b ha hb hsup_a hsup_b) ∧
      IsNormIncreasing (qbShift a b ha hb hsup_a hsup_b) ∧
      ¬ HasWoldTypeDecomposition (qbShift a b ha hb hsup_a hsup_b) :=
  ⟨qbShift_isAnalytic ha hb hsup_a hsup_b,
    qbShift_isNormIncreasing ha hb hsup_a hsup_b,
    qbShift_not_hasWoldTypeDecomposition ha hb hsup_a hsup_b hinf_b⟩

/-- None of the weighted shifts in Proposition 5.1 is $3$-concave: $3$-concavity would force
$a_m - a_{m - 1} \ge b_m + b_{m - 1} \ge 2c > 0$ for all $m \ge 4$, contradicting boundedness of
$\{a_m\}_{m \in \mathbb{Z}}$. -/
theorem qbShift_not_isMConcave_three {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hinf_b : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ, c ≤ b m) :
    ¬ IsMConcave 3 (qbShift a b ha hb hsup_a hsup_b) := by
  obtain ⟨c, hc, hcb⟩ := hinf_b
  intro hC
  have hS := isWeightedShift_qbShift ha hb hsup_a hsup_b
  have hbasis := (hS.isMConcave_iff_basisVec 3).mp hC
  have hstep : ∀ m : ℤ, 4 ≤ m → a (m - 1) + 2 * c ≤ a m := by
    intro m hm4
    have hm := hbasis (0, m)
    have hexp :
        (∑ k ∈ Finset.range 4,
          (-1 : ℝ) ^ k * (Nat.choose 3 k : ℝ) *
            ‖((qbShift a b ha hb hsup_a hsup_b) ^ k) (basisVec (0, m))‖ ^ 2) =
        1 - 3 * ‖qbShift a b ha hb hsup_a hsup_b (basisVec (0, m))‖ ^ 2 +
          3 * ‖((qbShift a b ha hb hsup_a hsup_b) ^ 2) (basisVec (0, m))‖ ^ 2 -
          ‖((qbShift a b ha hb hsup_a hsup_b) ^ 3) (basisVec (0, m))‖ ^ 2 := by
      simp [Finset.sum_range_succ, pow_zero, pow_one, ContinuousLinearMap.one_def, norm_basisVec]
      ring
    rw [hexp, qbShift_delta3_zero] at hm
    simp only [hm4, ↓reduceIte] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    have hdiv_nonneg : 0 ≤ (a m - a (m - 1) - b m - b (m - 1)) / (m : ℝ) := by
      norm_num at hm
      linarith
    have hnum_nonneg : 0 ≤ a m - a (m - 1) - b m - b (m - 1) :=
      (div_nonneg_iff.mp hdiv_nonneg).resolve_right (fun h ↦ by linarith [h.2]) |>.1
    linarith [hcb m, hcb (m - 1)]
  have hgrow : ∀ k : ℕ, a 3 + (k : ℝ) * (2 * c) ≤ a (3 + (k : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hm4 : (4 : ℤ) ≤ 3 + ((k + 1 : ℕ) : ℤ) := by omega
      have hpred : 3 + ((k + 1 : ℕ) : ℤ) - 1 = 3 + (k : ℤ) := by omega
      have hs := hstep (3 + ((k + 1 : ℕ) : ℤ)) hm4
      rw [hpred] at hs
      push_cast at hs ⊢
      linarith
  obtain ⟨Ma, hMa⟩ := hsup_a
  obtain ⟨k, hk⟩ := exists_nat_gt ((Ma - a 3) / (2 * c))
  have hle_Ma : a (3 + (k : ℤ)) ≤ Ma := hMa ⟨3 + (k : ℤ), rfl⟩
  have hmul : Ma - a 3 < (k : ℝ) * (2 * c) := (div_lt_iff₀ (by linarith)).mp hk
  linarith [hgrow k]

end Proposition51

/-! ### Example 5.2: Analytic norm-increasing $3$-expansions without Wold-type decomposition -/

section Example52

/-- **Example 5.2** (`Exam-ce`, general quadratic family): under the hypotheses of Proposition 5.1
and the coefficient condition
$a_m - a_{m - 1} + \delta_2(m) \le b_m + b_{m - 1} + \delta_3(m)$, the shift `qbShift a b` is
analytic, norm-increasing, $3$-expansive, not $3$-concave, and has no Wold-type decomposition. -/
theorem example_three_expansion_no_wold {a b : ℤ → ℝ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hsup_a : BddAbove (Set.range a)) (hsup_b : BddAbove (Set.range b))
    (hinf_b : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ, c ≤ b m)
    (hcond : ∀ m : ℤ,
      a m - a (m - 1) + (if m = 2 then (1 : ℝ) else 0) ≤
        b m + b (m - 1) + (if m = 3 then (1 : ℝ) else 0)) :
    IsAnalytic (qbShift a b ha hb hsup_a hsup_b) ∧
      IsNormIncreasing (qbShift a b ha hb hsup_a hsup_b) ∧
      IsMExpansion 3 (qbShift a b ha hb hsup_a hsup_b) ∧
      ¬ IsMConcave 3 (qbShift a b ha hb hsup_a hsup_b) ∧
      ¬ HasWoldTypeDecomposition (qbShift a b ha hb hsup_a hsup_b) :=
  ⟨qbShift_isAnalytic ha hb hsup_a hsup_b,
    qbShift_isNormIncreasing ha hb hsup_a hsup_b,
    qbShift_isMExpansion_three ha hb hsup_a hsup_b hcond,
    qbShift_not_isMConcave_three ha hb hsup_a hsup_b hinf_b,
    qbShift_not_hasWoldTypeDecomposition ha hb hsup_a hsup_b hinf_b⟩

/-- The explicit weighted shift on $\mathcal{T}_{qb}$ corresponding to $p_m(n) = 1 + n + n^2$
($a_m = b_m = 1$) in Example 5.2. -/
def qbConcreteShift : L2 (ℕ × ℤ) →L[ℂ] L2 (ℕ × ℤ) :=
  qbShift (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- **Example 5.2** (`Exam-ce`, concrete choice $p_m(n) = 1 + n + n^2$): the explicit weighted
shift `qbConcreteShift` on $\mathcal{T}_{qb}$ with $a_m = b_m = 1$ for all $m \in \mathbb{Z}$ is
an analytic, norm-increasing $3$-expansion that is not $3$-concave and has no Wold-type
decomposition. -/
theorem example_concrete_three_expansion_no_wold :
    IsWeightedShift qbTree (qbWeights (fun _ ↦ 1) (fun _ ↦ 1)) qbConcreteShift ∧
      IsAnalytic qbConcreteShift ∧
      IsNormIncreasing qbConcreteShift ∧
      IsMExpansion 3 qbConcreteShift ∧
      ¬ IsMConcave 3 qbConcreteShift ∧
      ¬ HasWoldTypeDecomposition qbConcreteShift := by
  have hpos : ∀ _ : ℤ, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hbdd : BddAbove (Set.range (fun _ : ℤ ↦ (1 : ℝ))) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hinf : ∃ c : ℝ, 0 < c ∧ ∀ _ : ℤ, c ≤ (1 : ℝ) := ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
  have hcond : ∀ m : ℤ,
      (1 : ℝ) - 1 + (if m = 2 then (1 : ℝ) else 0) ≤
        1 + 1 + (if m = 3 then (1 : ℝ) else 0) := by
    intro m
    split_ifs <;> norm_num
  have hmain := example_three_expansion_no_wold hpos hpos hbdd hbdd hinf hcond
  exact ⟨isWeightedShift_qbShift hpos hpos hbdd hbdd,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- Existential summary of Example 5.2: there exists a bounded weighted shift on the rootless
quasi-Brownian tree $\mathcal{T}_{qb}$ that is analytic, norm-increasing, $3$-expansive, not
$3$-concave, and without a Wold-type decomposition. -/
theorem exists_analytic_normIncreasing_three_expansion_no_wold :
    ∃ (lam : ℕ × ℤ → ℝ) (S : L2 (ℕ × ℤ) →L[ℂ] L2 (ℕ × ℤ)),
      IsWeightedShift qbTree lam S ∧
        IsAnalytic S ∧
        IsNormIncreasing S ∧
        IsMExpansion 3 S ∧
        ¬ IsMConcave 3 S ∧
        ¬ HasWoldTypeDecomposition S :=
  ⟨qbWeights (fun _ ↦ 1) (fun _ ↦ 1), qbConcreteShift, example_concrete_three_expansion_no_wold⟩

end Example52

/-! ### Non-degenerate witnesses for Theorem 1.3 (Cases (i) and (ii)) and Corollary 4.5 -/

section NonVacuityWitnesses

private theorem tsum_singleton_sub {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x : α} (f : ({x} : Set α) → β) :
    (∑' u : ({x} : Set α), f u) = f ⟨x, rfl⟩ := by
  rw [tsum_eq_single (⟨x, rfl⟩ : ({x} : Set α))]
  intro u hu
  exact absurd (Subtype.ext (Set.mem_singleton_iff.mp u.2)) hu

private theorem summable_singleton_sub {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x : α} (f : ({x} : Set α) → β) :
    Summable f :=
  (hasSum_single (⟨x, rfl⟩ : ({x} : Set α)) fun u hu ↦
    absurd (Subtype.ext (Set.mem_singleton_iff.mp u.2)) hu).summable

private def pairBoolEquiv {α : Type*} {x y : α} (hxy : x ≠ y) :
    Bool ≃ ({x, y} : Set α) where
  toFun b := if b then ⟨x, Or.inl rfl⟩ else ⟨y, Or.inr rfl⟩
  invFun u := by
    classical
    exact if u.1 = x then true else false
  left_inv b := by
    cases b with
    | true => simp
    | false => simp [hxy.symm]
  right_inv u := by
    rcases u with ⟨v, hv⟩
    rcases hv with rfl | rfl
    · simp
    · simp [hxy.symm]

private theorem summable_pair_sub {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x y : α} (hxy : x ≠ y) (f : ({x, y} : Set α) → β) :
    Summable f :=
  (pairBoolEquiv hxy).summable_iff.mp (hasSum_fintype _).summable

private theorem tsum_pair_sub {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {x y : α} (hxy : x ≠ y) (f : ({x, y} : Set α) → β) :
    (∑' u : ({x, y} : Set α), f u) = f ⟨x, Or.inl rfl⟩ + f ⟨y, Or.inr rfl⟩ := by
  rw [← (pairBoolEquiv hxy).tsum_eq, tsum_fintype, Fintype.sum_bool]
  simp [pairBoolEquiv]

/-- Isometric weight system on $\mathcal{T}_{qb}$: weight $1/\sqrt{2}$ on vertices with first
coordinate $0$ or $1$, and weight $1$ on all other vertices. -/
def qbIsoWeights : ℕ × ℤ → ℝ
  | (0, _) => 1 / Real.sqrt 2
  | (1, _) => 1 / Real.sqrt 2
  | (_ + 2, _) => 1

private theorem qbIsoWeights_pos (v : ℕ × ℤ) : 0 < qbIsoWeights v := by
  rcases v with ⟨n, m⟩
  match n with
  | 0 => exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  | 1 => exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  | _ + 2 => exact zero_lt_one

private theorem qbIsoWeights_chi_sum (u : ℕ × ℤ) :
    Summable (fun v : qbTree.chi u ↦ (qbIsoWeights v.1) ^ 2) ∧
      (∑' v : qbTree.chi u, (qbIsoWeights v.1) ^ 2) = 1 := by
  rcases u with ⟨n, m⟩
  match n with
  | 0 =>
    have hne : ((0, m - 1) : ℕ × ℤ) ≠ (1, m) := by simp
    refine ⟨by rw [qbTree_chi_zero]; exact summable_pair_sub hne _, ?_⟩
    rw [qbTree_chi_zero, tsum_pair_sub hne]
    simp only [qbIsoWeights, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  | n + 1 =>
    refine ⟨by rw [qbTree_chi_succ]; exact summable_singleton_sub _, ?_⟩
    rw [qbTree_chi_succ, tsum_singleton_sub]
    simp [qbIsoWeights]

/-- The isometric weighted shift on $\mathcal{T}_{qb}$ with weights `qbIsoWeights`. -/
def qbIsoShift : L2 (ℕ × ℤ) →L[ℂ] L2 (ℕ × ℤ) :=
  mkWeightedShift qbTree qbIsoWeights qbIsoWeights_pos zero_le_one fun u ↦
    ⟨(qbIsoWeights_chi_sum u).1, (qbIsoWeights_chi_sum u).2.le⟩

private theorem qbIsoWeights_weightProd_zero_le_one (n : ℕ) (m : ℤ) :
    weightProd qbTree qbIsoWeights n (0, m) ≤ 1 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [weightProd_succ, qbTree_par_zero]
    have h0 : qbIsoWeights (0, m) ≤ 1 := by
      simp only [qbIsoWeights]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr h1
    calc qbIsoWeights (0, m) * weightProd qbTree qbIsoWeights n (0, m + 1)
        ≤ 1 * 1 := mul_le_mul h0 (ih (m + 1))
          (weightProd_pos qbIsoWeights_pos n (0, m + 1)).le zero_le_one
      _ = 1 := one_mul 1

private theorem qbIsoWeights_weightProd_diag_sq (k : ℕ) (l : ℤ) :
    (weightProd qbTree qbIsoWeights (k + 1) (k + 1, l)) ^ 2 = 1 / 2 := by
  induction k with
  | zero =>
    simp [qbIsoWeights, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  | succ k ih =>
    rw [weightProd_succ, qbTree_par_succ, mul_pow]
    have h1 : qbIsoWeights (k + 2, l) = 1 := rfl
    rw [h1, one_pow, one_mul, ih]

/-- Non-degenerate Case (i) witness for Theorem 1.3: `qbIsoShift` on $\mathcal{T}_{qb}$ is an
analytic isometric weighted shift with $\alpha_{\boldsymbol{\lambda}}(v) =
\alpha_{\boldsymbol{\lambda}'}(v) = \infty$ for all $v$, and it admits a Wold-type
decomposition. -/
theorem qbIsoShift_case_i_witness :
    IsWeightedShift qbTree qbIsoWeights qbIsoShift ∧
      Isometry qbIsoShift ∧
      IsAnalytic qbIsoShift ∧
      (∀ v : ℕ × ℤ, alpha qbTree qbIsoWeights v = ⊤) ∧
      (∀ v : ℕ × ℤ,
        alpha qbTree (cauchyDualWeights qbTree qbIsoWeights qbIsoShift) v = ⊤) ∧
      HasWoldTypeDecomposition qbIsoShift := by
  have hS : IsWeightedShift qbTree qbIsoWeights qbIsoShift :=
    isWeightedShift_mkWeightedShift qbTree qbIsoWeights qbIsoWeights_pos zero_le_one _
  have hiso : Isometry qbIsoShift := by
    rw [hS.isometry_iff]
    intro u
    have hsq : ‖qbIsoShift (basisVec u)‖ ^ 2 = 1 := by
      rw [hS.norm_basisVec_sq, (qbIsoWeights_chi_sum u).2]
    nlinarith [norm_nonneg (qbIsoShift (basisVec u))]
  have hNI : IsNormIncreasing qbIsoShift :=
    isNormIncreasing_iff.mpr fun x ↦ by rw [hiso.norm_map_of_map_zero (map_zero _)]
  have hleft : qbIsoShift.IsLeftInvertible := hNI.isLeftInvertible
  have hdual_eq : cauchyDualWeights qbTree qbIsoWeights qbIsoShift = qbIsoWeights := by
    funext v
    rw [cauchyDualWeights_def, hS.isometry_iff.mp hiso (qbTree.par v), one_pow, div_one]
  have halpha0 : alpha qbTree qbIsoWeights (0, 0) = ⊤ := by
    let term : ℕ → ℝ≥0∞ := fun n ↦
      ∑' u : qbTree.annulus (0, 0) n,
        ENNReal.ofReal
          ((weightProd qbTree qbIsoWeights n u.1 / weightProd qbTree qbIsoWeights n (0, 0)) ^ 2)
    have hterm_ge : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ term (k + 1) := by
      intro k
      dsimp only [term]
      rw [qbTree_annulus_zero, tsum_singleton_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_pow, zero_add, qbIsoWeights_weightProd_diag_sq k ((k + 1 : ℕ) : ℤ)]
      have hden_pos : 0 < weightProd qbTree qbIsoWeights (k + 1) (0, 0) :=
        weightProd_pos qbIsoWeights_pos (k + 1) (0, 0)
      have hden_le : weightProd qbTree qbIsoWeights (k + 1) (0, 0) ≤ 1 :=
        qbIsoWeights_weightProd_zero_le_one (k + 1) 0
      have hden_sq_le : (weightProd qbTree qbIsoWeights (k + 1) (0, 0)) ^ 2 ≤ 1 := by nlinarith
      calc (1 : ℝ) / 2 = ((1 : ℝ) / 2) / 1 := (div_one _).symm
        _ ≤ ((1 : ℝ) / 2) / (weightProd qbTree qbIsoWeights (k + 1) (0, 0)) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hden_pos) hden_sq_le
    have hconst : (∑' _ : ℕ, ENNReal.ofReal (1 / 2)) = ⊤ := by
      rw [ENNReal.tsum_const_eq_top_of_ne_zero]
      simp
    have hle : (∑' _ : ℕ, ENNReal.ofReal (1 / 2)) ≤ alpha qbTree qbIsoWeights (0, 0) := by
      rw [alpha_def]
      calc (∑' _ : ℕ, ENNReal.ofReal (1 / 2))
          ≤ ∑' k : ℕ, term (k + 1) := tsum_le_tsum (Pi.le_def.mpr hterm_ge)
        _ ≤ ∑' n : ℕ, term n := tsum_comp_le_tsum_of_injective Nat.succ_injective term
    rw [hconst] at hle
    exact top_unique hle
  have hall : ∀ v : ℕ × ℤ, alpha qbTree qbIsoWeights v = ⊤ := by
    intro v
    by_contra hne
    have h0 := alpha_lt_top_forall_of_exists hS hleft (lt_top_iff_ne_top.mpr hne) (0, 0)
    rw [halpha0] at h0
    exact lt_irrefl ⊤ h0
  have hA : IsAnalytic qbIsoShift := (isAnalytic_iff_alpha_eq_top hS hleft).mpr hall
  have hall_dual :
      ∀ v : ℕ × ℤ, alpha qbTree (cauchyDualWeights qbTree qbIsoWeights qbIsoShift) v = ⊤ := by
    rw [hdual_eq]
    exact hall
  have hWold : HasWoldTypeDecomposition qbIsoShift := by
    rw [theorem_wold_type_decomposition hS hleft]
    left
    refine ⟨fun v ↦ ⟨hall v, hall_dual v⟩, ?_⟩
    rintro ⟨hfin, _, _⟩
    have h0 := hfin (0, 0)
    rw [halpha0] at h0
    exact lt_irrefl ⊤ h0
  exact ⟨hS, hiso, hA, hall, hall_dual, hWold⟩

/-- The bilateral unweighted shift on `intTree` ($\mathbb{Z}$) with constant weights `1`. -/
def intUnitShift : L2 ℤ →L[ℂ] L2 ℤ :=
  mkWeightedShift intTree (fun _ ↦ 1) (fun _ ↦ zero_lt_one) zero_le_one fun n ↦ by
    refine ⟨by rw [intTree_chi]; exact summable_singleton_sub _, ?_⟩
    rw [intTree_chi, tsum_singleton_sub]
    norm_num

/-- Non-degenerate Case (ii) witness for Theorem 1.3 and witness for Corollary 4.5: `intUnitShift`
on $\mathbb{Z}$ is a non-analytic isometric balanced weighted shift with finite generations,
$\alpha_{\mathbf{1}}(n) = 1 < \infty$, and a Wold-type decomposition. -/
theorem intUnitShift_case_ii_witness :
    IsWeightedShift intTree (fun _ ↦ 1) intUnitShift ∧
      Isometry intUnitShift ∧
      ¬ IsAnalytic intUnitShift ∧
      IsBalanced intTree intUnitShift ∧
      (∀ n : ℤ, (intTree.generation n).Finite) ∧
      (∀ n : ℤ, alpha intTree (fun _ ↦ 1) n = 1) ∧
      HasWoldTypeDecomposition intUnitShift := by
  have hS : IsWeightedShift intTree (fun _ ↦ 1) intUnitShift :=
    isWeightedShift_mkWeightedShift intTree (fun _ ↦ 1) (fun _ ↦ zero_lt_one) zero_le_one _
  have hiso : Isometry intUnitShift := by
    rw [hS.isometry_iff]
    intro n
    have hsq : ‖intUnitShift (basisVec n)‖ ^ 2 = 1 := by
      rw [hS.norm_basisVec_sq, intTree_chi, tsum_singleton_sub]
      norm_num
    nlinarith [norm_nonneg (intUnitShift (basisVec n))]
  have hNI : IsNormIncreasing intUnitShift :=
    isNormIncreasing_iff.mpr fun x ↦ by rw [hiso.norm_map_of_map_zero (map_zero _)]
  have hleft : intUnitShift.IsLeftInvertible := hNI.isLeftInvertible
  have hbal : IsBalanced intTree intUnitShift := by
    rw [isBalanced_iff]
    intro u v _
    rw [hS.isometry_iff.mp hiso u, hS.isometry_iff.mp hiso v]
  have hgen : ∀ n : ℤ, intTree.generation n = {n} := by
    intro n
    ext m
    simp only [RootlessDirectedTree.mem_generation_iff, RootlessDirectedTree.sameGen_iff,
      intTree_parIter, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩; omega
    · rintro rfl; exact ⟨0, rfl⟩
  have hfin_gen : ∀ n : ℤ, (intTree.generation n).Finite := fun n ↦ by
    rw [hgen n]; exact Set.finite_singleton n
  have hann_succ : ∀ (n : ℤ) (k : ℕ), intTree.annulus n (k + 1) = ∅ := by
    intro n k
    ext m
    simp only [RootlessDirectedTree.annulus_succ, Set.mem_sdiff,
      RootlessDirectedTree.mem_chiIter_iff, intTree_parIter, Set.mem_empty_iff_false, iff_false]
    omega
  have halpha : ∀ n : ℤ, alpha intTree (fun _ ↦ 1) n = 1 := by
    intro n
    rw [alpha_def]
    rw [tsum_eq_single 0]
    · rw [RootlessDirectedTree.annulus_zero, tsum_singleton_sub]
      simp
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k =>
        rw [hann_succ n k]
        exact tsum_empty
  have hnonA : ¬ IsAnalytic intUnitShift := by
    intro hA
    have h0 := (isAnalytic_iff_alpha_eq_top hS hleft).mp hA 0
    rw [halpha 0] at h0
    exact ENNReal.one_ne_top h0
  have hWold : HasWoldTypeDecomposition intUnitShift := by
    rw [theorem_wold_type_decomposition hS hleft]
    right
    refine ⟨⟨fun n ↦ by rw [halpha n]; exact ENNReal.one_lt_top, ?_, hbal⟩, ?_⟩
    · intro n
      rw [halpha (intTree.par n), halpha n]
      simp
    · intro h1
      have h0 := (h1 0).1
      rw [halpha 0] at h0
      exact ENNReal.one_ne_top h0
  exact ⟨hS, hiso, hnonA, hbal, hfin_gen, halpha, hWold⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_01296
