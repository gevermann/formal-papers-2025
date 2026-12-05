module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Khatti, Daniel P. Robinson, Frank E.
   Curtis, "Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure
   Surrogates", arXiv:2505.15788 (v3), https://arxiv.org/abs/2505.15788, DOI:
   https://doi.org/10.5281/zenodo.19688444. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Unfairness Measures and Surrogate Bounds

This module formalizes the empirical and surrogate group positive-prediction rates, demographic
parity and disparate impact unfairness measures, the covariance-surrogate proportionality theorem,
the sharp demographic parity and disparate impact surrogate approximation bounds, and the
constrained empirical risk minimization feasibility predicate from Khatti, Robinson, and Curtis
(`arXiv:2505.15788v3`).

## Main declarations
* `Papers.arxiv_2505_15788.groupSet`, `Papers.arxiv_2505_15788.groupCount`:
  sensitive-attribute partition of `Fin N`.
* `Papers.arxiv_2505_15788.empiricalGroupPositiveRate`,
  `Papers.arxiv_2505_15788.surrogateGroupPositiveRate`: group-conditional positive prediction
  rates.
* `Papers.arxiv_2505_15788.empiricalDP`, `Papers.arxiv_2505_15788.surrogateDP`,
  `Papers.arxiv_2505_15788.surrogateDPReg`, `Papers.arxiv_2505_15788.empiricalDPReg`:
  empirical and surrogate demographic parity measures and squared regularizers.
* `Papers.arxiv_2505_15788.empiricalDP_abs_le_of_surrogate`: sharp bound
  `|empiricalDP| ≤ ε + 2 * γ` when `|surrogateDP| ≤ ε` and surrogate values lie in
  `[0, γ] ∪ [1 - γ, 1]`.
* `Papers.arxiv_2505_15788.exists_counterexample_unrepaired_th_surrogate`: disproof of the
  unrepaired bound `ε + γ` stated in `main.tex` Theorem 2.1.
* `Papers.arxiv_2505_15788.covarianceSurrogate_eq_mul_linearSurrogateDP`: exact proportionality
  `c_cov = (N_0 * N_1 / N^2) * c_dp^{ϕ = id}` (`main.tex` Theorem 2.2).
* `Papers.arxiv_2505_15788.surrogateDI`, `Papers.arxiv_2505_15788.empiricalDI`,
  `Papers.arxiv_2505_15788.empiricalDI_le_of_surrogateDI_nonpos`: disparate impact unfairness
  measures and the bound `empiricalDI ≤ (1 + δ) * γ` under `surrogateDI ≤ 0`.
* `Papers.arxiv_2505_15788.fairErmObjective`, `Papers.arxiv_2505_15788.IsFairErpFeasible`:
  constrained empirical risk minimization objective and feasibility predicate.

## Source correspondence
* `main.tex` Section 2.3 (Theorem 2.1, Eq. (2)): `groupSet`, `groupCount`,
  `hardPred`, `empiricalGroupPositiveRate`, `surrogateGroupPositiveRate`, `empiricalDP`,
  `surrogateDP`, `empiricalDP_abs_le_of_surrogate`.
* `supplementary.tex` Appendix A: `posGroupSet`, `negGroupSet`,
  `shiftedSurrogate`, and the step-by-step proof of `empiricalDP_abs_le_of_surrogate`.
* `main.tex` Section 2.3 (Theorem 2.2): `sensitiveMean`, `covarianceSurrogate`,
  `covarianceSurrogate_eq_mul_linearSurrogateDP`.
* `main.tex` Section 3.2 (Eqs. (3)–(5)): `surrogateDPReg`,
  `empiricalDPReg`, `surrogateDI1`, `surrogateDI2`, `surrogateDI`, `empiricalDI1`,
  `empiricalDI2`, `empiricalDI`, `fairErmObjective`, `IsFairErpFeasible`.
-/

public section

namespace Papers.arxiv_2505_15788

/-! ### Sensitive-Attribute Groups and Counts -/

/-- Subset of sample indices in `Fin N` with sensitive attribute value `b`. -/
@[expose] def groupSet {N : ℕ} (s : Fin N → Bool) (b : Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => s i = b)

theorem groupSet_def {N : ℕ} (s : Fin N → Bool) (b : Bool) :
    groupSet s b = Finset.univ.filter (fun i => s i = b) := rfl

/-- Cardinality `N_b` of the group `{i ∈ Fin N : s i = b}`. -/
@[expose] def groupCount {N : ℕ} (s : Fin N → Bool) (b : Bool) : ℕ :=
  (groupSet s b).card

theorem groupCount_def {N : ℕ} (s : Fin N → Bool) (b : Bool) :
    groupCount s b = (groupSet s b).card := rfl

/-- The two sensitive-attribute groups `s i = false` and `s i = true` are disjoint. -/
theorem groupSet_disjoint {N : ℕ} (s : Fin N → Bool) :
    Disjoint (groupSet s false) (groupSet s true) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  rw [groupSet_def, Finset.mem_filter] at hi0 hi1
  rw [hi0.2] at hi1
  exact Bool.false_ne_true hi1.2

/-- Every sample index belongs to either `groupSet s false` or `groupSet s true`. -/
theorem groupSet_union {N : ℕ} (s : Fin N → Bool) :
    groupSet s false ∪ groupSet s true = Finset.univ := by
  ext i
  simp only [groupSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  cases s i <;> simp

/-- Total sample count decomposes as `N_0 + N_1 = N`. -/
theorem groupCount_false_add_true {N : ℕ} (s : Fin N → Bool) :
    groupCount s false + groupCount s true = N := by
  rw [groupCount_def, groupCount_def, ← Finset.card_union_of_disjoint (groupSet_disjoint s),
    groupSet_union, Finset.card_fin]

/-- Any sum over `Fin N` splits into the sum over `s i = false` plus the sum over `s i = true`. -/
theorem sum_groupSet_false_add_true {N : ℕ} (s : Fin N → Bool) (f : Fin N → ℝ) :
    (∑ i ∈ groupSet s false, f i) + (∑ i ∈ groupSet s true, f i) = ∑ i : Fin N, f i := by
  rw [← Finset.sum_union (groupSet_disjoint s), groupSet_union]

/-! ### Empirical and Surrogate Positive Prediction Rates & Demographic Parity -/

/-- Binary threshold indicator `1{netOut > τ}` valued in `{0, 1} ⊆ ℝ`. -/
@[expose] noncomputable def hardPred (netOut τ : ℝ) : ℝ :=
  if netOut > τ then 1 else 0

theorem hardPred_def (netOut τ : ℝ) :
    hardPred netOut τ = if netOut > τ then 1 else 0 := rfl

@[simp]
theorem hardPred_of_gt {netOut τ : ℝ} (h : τ < netOut) :
    hardPred netOut τ = 1 := by
  simp [hardPred, h]

@[simp]
theorem hardPred_of_le {netOut τ : ℝ} (h : netOut ≤ τ) :
    hardPred netOut τ = 0 := by
  simp [hardPred, not_lt.mpr h]

/-- Empirical positive prediction rate `N_b⁻¹ ∑_{s_i = b} 1{N(x_i, s_i, w) > τ}` on group `b`. -/
@[expose] noncomputable def empiricalGroupPositiveRate {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) : ℝ :=
  (∑ i ∈ groupSet s b, hardPred (netOut i) τ) / (groupCount s b : ℝ)

theorem empiricalGroupPositiveRate_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    empiricalGroupPositiveRate s netOut τ b =
      (∑ i ∈ groupSet s b, hardPred (netOut i) τ) / (groupCount s b : ℝ) := rfl

/-- Surrogate positive prediction rate `N_b⁻¹ ∑_{s_i = b} ϕ(N(x_i, s_i, w) - τ)` on group `b`. -/
@[expose] noncomputable def surrogateGroupPositiveRate {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) (b : Bool) : ℝ :=
  (∑ i ∈ groupSet s b, ϕ (netOut i - τ)) / (groupCount s b : ℝ)

theorem surrogateGroupPositiveRate_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) (b : Bool) :
    surrogateGroupPositiveRate s netOut τ ϕ b =
      (∑ i ∈ groupSet s b, ϕ (netOut i - τ)) / (groupCount s b : ℝ) := rfl

/-- Empirical demographic parity violation `c̄_dp(w)` (`main.tex` Theorem 2.1). -/
@[expose] noncomputable def empiricalDP {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) : ℝ :=
  empiricalGroupPositiveRate s netOut τ true - empiricalGroupPositiveRate s netOut τ false

theorem empiricalDP_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) :
    empiricalDP s netOut τ =
      empiricalGroupPositiveRate s netOut τ true -
        empiricalGroupPositiveRate s netOut τ false := rfl

/-- Surrogate demographic parity violation `c_dp(w)` (`main.tex` Eq. (2) and Eq. (4)). -/
@[expose] noncomputable def surrogateDP {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  surrogateGroupPositiveRate s netOut τ ϕ true - surrogateGroupPositiveRate s netOut τ ϕ false

theorem surrogateDP_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDP s netOut τ ϕ =
      surrogateGroupPositiveRate s netOut τ ϕ true -
        surrogateGroupPositiveRate s netOut τ ϕ false := rfl

/-- Squared demographic parity surrogate regularizer `r_dp(w) = q(w)^2` (`main.tex` §3.2). -/
@[expose] noncomputable def surrogateDPReg {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  (surrogateDP s netOut τ ϕ) ^ 2

theorem surrogateDPReg_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDPReg s netOut τ ϕ = (surrogateDP s netOut τ ϕ) ^ 2 := rfl

/-- Squared empirical demographic parity metric `r̄_dp(w) = c̄_dp(w)^2` (`main.tex` §3.2). -/
@[expose] noncomputable def empiricalDPReg {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) : ℝ :=
  (empiricalDP s netOut τ) ^ 2

theorem empiricalDPReg_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) :
    empiricalDPReg s netOut τ = (empiricalDP s netOut τ) ^ 2 := rfl

/-! ### Appendix A Decomposition and Sharp Theorem 2.1 Bound -/

/-- Subset `N_b^+` of group `b` receiving a positive hard prediction `netOut i > τ`. -/
@[expose] noncomputable def posGroupSet {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) : Finset (Fin N) :=
  (groupSet s b).filter (fun i => τ < netOut i)

theorem posGroupSet_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    posGroupSet s netOut τ b = (groupSet s b).filter (fun i => τ < netOut i) := rfl

/-- Subset `N_b^-` of group `b` receiving a zero hard prediction `netOut i ≤ τ`. -/
@[expose] noncomputable def negGroupSet {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) : Finset (Fin N) :=
  (groupSet s b).filter (fun i => netOut i ≤ τ)

theorem negGroupSet_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    negGroupSet s netOut τ b = (groupSet s b).filter (fun i => netOut i ≤ τ) := rfl

private lemma posGroupSet_disjoint_negGroupSet {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    Disjoint (posGroupSet s netOut τ b) (negGroupSet s netOut τ b) := by
  rw [Finset.disjoint_left]
  intro i hpos hneg
  rw [posGroupSet_def, Finset.mem_filter] at hpos
  rw [negGroupSet_def, Finset.mem_filter] at hneg
  linarith [hpos.2, hneg.2]

private lemma posGroupSet_union_negGroupSet {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    posGroupSet s netOut τ b ∪ negGroupSet s netOut τ b = groupSet s b := by
  ext i
  simp only [posGroupSet_def, negGroupSet_def, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases lt_or_ge τ (netOut i) with hlt | hle
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hle⟩

/-- Group size splits as `N_b = N_b^+ + N_b^-`. -/
theorem posGroupSet_card_add_negGroupSet_card {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    (posGroupSet s netOut τ b).card + (negGroupSet s netOut τ b).card = groupCount s b := by
  rw [← Finset.card_union_of_disjoint (posGroupSet_disjoint_negGroupSet s netOut τ b),
    posGroupSet_union_negGroupSet, groupCount_def]

/-- Empirical group positive rate equals `N_b^+ / N_b`. -/
theorem empiricalGroupPositiveRate_eq_card_div {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (b : Bool) :
    empiricalGroupPositiveRate s netOut τ b =
      ((posGroupSet s netOut τ b).card : ℝ) / (groupCount s b : ℝ) := by
  rw [empiricalGroupPositiveRate_def, ← posGroupSet_union_negGroupSet s netOut τ b,
    Finset.sum_union (posGroupSet_disjoint_negGroupSet s netOut τ b)]
  have hpos : ∑ i ∈ posGroupSet s netOut τ b, hardPred (netOut i) τ =
      ((posGroupSet s netOut τ b).card : ℝ) := by
    have h1 : ∀ i ∈ posGroupSet s netOut τ b, hardPred (netOut i) τ = 1 := by
      intro i hi
      rw [posGroupSet_def, Finset.mem_filter] at hi
      exact hardPred_of_gt hi.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hneg : ∑ i ∈ negGroupSet s netOut τ b, hardPred (netOut i) τ = 0 := by
    have h0 : ∀ i ∈ negGroupSet s netOut τ b, hardPred (netOut i) τ = 0 := by
      intro i hi
      rw [negGroupSet_def, Finset.mem_filter] at hi
      exact hardPred_of_le hi.2
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
  rw [hpos, hneg, add_zero]

/-- Centered and rescaled surrogate `φ(t) = 2(ϕ(t) - 1/2) = 2ϕ(t) - 1`
(`supplementary.tex` App. A). -/
@[expose] def shiftedSurrogate (ϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ϕ t - 1

theorem shiftedSurrogate_def (ϕ : ℝ → ℝ) (t : ℝ) :
    shiftedSurrogate ϕ t = 2 * ϕ t - 1 := rfl

/-- Origin symmetry of `ϕ - 1/2` implies `φ(-t) = -φ(t)`. -/
theorem shiftedSurrogate_neg {ϕ : ℝ → ℝ}
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2)) (t : ℝ) :
    shiftedSurrogate ϕ (-t) = -shiftedSurrogate ϕ t := by
  rw [shiftedSurrogate_def, shiftedSurrogate_def]
  linarith [hϕ_symm t]

/-- Origin symmetry of `ϕ - 1/2` implies `φ(0) = 0`. -/
theorem shiftedSurrogate_zero {ϕ : ℝ → ℝ}
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2)) :
    shiftedSurrogate ϕ 0 = 0 := by
  have h := shiftedSurrogate_neg hϕ_symm 0
  rw [neg_zero] at h
  linarith

/-- If `ϕ(t) ∈ [0, γ] ∪ [1 - γ, 1]` with `γ < 1/2` and `ϕ(t) ≥ 1/2` for `t > 0`, then `t ≠ 0` and
`φ(|t|) ∈ [1 - 2γ, 1]`. -/
theorem shiftedSurrogate_abs_mem_Icc {ϕ : ℝ → ℝ} {γ t : ℝ}
    (hϕ_mem : ∀ u, ϕ u ∈ Set.Icc (0 : ℝ) 1)
    (hϕ_symm : ∀ u, ϕ (-u) - 1 / 2 = -(ϕ u - 1 / 2))
    (hϕ_half : ∀ u, 0 < u → 1 / 2 ≤ ϕ u)
    (hγ1 : γ < 1 / 2)
    (hgap : ϕ t ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1) :
    t ≠ 0 ∧ shiftedSurrogate ϕ |t| ∈ Set.Icc (1 - 2 * γ) 1 := by
  have h0 : ϕ 0 = 1 / 2 := by
    have h := shiftedSurrogate_zero hϕ_symm
    rw [shiftedSurrogate_def] at h
    linarith
  have ht_ne : t ≠ 0 := by
    intro htz
    subst htz
    rw [h0] at hgap
    rcases hgap with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  have habs_pos : 0 < |t| := abs_pos.mpr ht_ne
  have hhalf : 1 / 2 ≤ ϕ |t| := hϕ_half |t| habs_pos
  have habs_gap : ϕ |t| ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1 := by
    rcases le_total 0 t with hpos | hneg
    · rwa [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hneg]
      have hsym := hϕ_symm t
      rcases hgap with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  have hphi_hi : 1 - γ ≤ ϕ |t| := by
    rcases habs_gap with ⟨_, hle⟩ | ⟨hge, _⟩
    · linarith
    · exact hge
  have hphi_one : ϕ |t| ≤ 1 := (hϕ_mem |t|).2
  refine ⟨ht_ne, ?_, ?_⟩
  · rw [shiftedSurrogate_def]
    linarith
  · rw [shiftedSurrogate_def]
    linarith

private lemma two_mul_surrogateGroupPositiveRate_eq {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ)
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2)) (b : Bool)
    (hNb : 0 < groupCount s b) :
    2 * surrogateGroupPositiveRate s netOut τ ϕ b =
      ((∑ i ∈ posGroupSet s netOut τ b, shiftedSurrogate ϕ |netOut i - τ|) -
        (∑ i ∈ negGroupSet s netOut τ b, shiftedSurrogate ϕ |netOut i - τ|)) /
        (groupCount s b : ℝ) + 1 := by
  rw [surrogateGroupPositiveRate_def, mul_div_assoc', Finset.mul_sum]
  have hsplit : ∑ i ∈ groupSet s b, 2 * ϕ (netOut i - τ) =
      (∑ i ∈ groupSet s b, shiftedSurrogate ϕ (netOut i - τ)) + (groupCount s b : ℝ) := by
    have hterm : ∀ i ∈ groupSet s b,
        2 * ϕ (netOut i - τ) = shiftedSurrogate ϕ (netOut i - τ) + 1 := by
      intro i _
      rw [shiftedSurrogate_def]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, groupCount_def]
  rw [hsplit]
  have hcard_ne : (groupCount s b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNb)
  rw [add_div, div_self hcard_ne]
  congr 2
  rw [← posGroupSet_union_negGroupSet s netOut τ b,
    Finset.sum_union (posGroupSet_disjoint_negGroupSet s netOut τ b), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [posGroupSet_def, Finset.mem_filter] at hi
    rw [abs_of_pos (sub_pos.mpr hi.2)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [negGroupSet_def, Finset.mem_filter] at hi
    have hle : netOut i - τ ≤ 0 := sub_nonpos.mpr hi.2
    rw [abs_of_nonpos hle, shiftedSurrogate_neg hϕ_symm, neg_neg]

private lemma two_mul_surrogateDP_eq {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ)
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2))
    (hN0 : 0 < groupCount s false) (hN1 : 0 < groupCount s true) :
    2 * surrogateDP s netOut τ ϕ =
      ((∑ i ∈ posGroupSet s netOut τ true, shiftedSurrogate ϕ |netOut i - τ|) -
        (∑ i ∈ negGroupSet s netOut τ true, shiftedSurrogate ϕ |netOut i - τ|)) /
        (groupCount s true : ℝ) -
      ((∑ i ∈ posGroupSet s netOut τ false, shiftedSurrogate ϕ |netOut i - τ|) -
        (∑ i ∈ negGroupSet s netOut τ false, shiftedSurrogate ϕ |netOut i - τ|)) /
        (groupCount s false : ℝ) := by
  rw [surrogateDP_def, mul_sub,
    two_mul_surrogateGroupPositiveRate_eq s netOut τ ϕ hϕ_symm true hN1,
    two_mul_surrogateGroupPositiveRate_eq s netOut τ ϕ hϕ_symm false hN0]
  ring

private lemma two_mul_empiricalDP_eq {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ)
    (hN0 : 0 < groupCount s false) (hN1 : 0 < groupCount s true) :
    2 * empiricalDP s netOut τ =
      (((posGroupSet s netOut τ true).card : ℝ) - ((negGroupSet s netOut τ true).card : ℝ)) /
        (groupCount s true : ℝ) -
      (((posGroupSet s netOut τ false).card : ℝ) - ((negGroupSet s netOut τ false).card : ℝ)) /
        (groupCount s false : ℝ) := by
  rw [empiricalDP_def, empiricalGroupPositiveRate_eq_card_div,
    empiricalGroupPositiveRate_eq_card_div]
  have hc1 := posGroupSet_card_add_negGroupSet_card s netOut τ true
  have hc0 := posGroupSet_card_add_negGroupSet_card s netOut τ false
  have h1 : (groupCount s true : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1)
  have h0 : (groupCount s false : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN0)
  have hc1' : ((posGroupSet s netOut τ true).card : ℝ) +
      ((negGroupSet s netOut τ true).card : ℝ) = (groupCount s true : ℝ) := by exact_mod_cast hc1
  have hc0' : ((posGroupSet s netOut τ false).card : ℝ) +
      ((negGroupSet s netOut τ false).card : ℝ) = (groupCount s false : ℝ) := by exact_mod_cast hc0
  field_simp
  rw [← hc1', ← hc0']
  ring

private lemma residual_group_abs_le {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) (γ : ℝ) (b : Bool)
    (hNb : 0 < groupCount s b)
    (hϕ_mem : ∀ u, ϕ u ∈ Set.Icc (0 : ℝ) 1)
    (hϕ_symm : ∀ u, ϕ (-u) - 1 / 2 = -(ϕ u - 1 / 2))
    (hϕ_half : ∀ u, 0 < u → 1 / 2 ≤ ϕ u)
    (hγ1 : γ < 1 / 2)
    (hgap : ∀ i, ϕ (netOut i - τ) ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1) :
    |((∑ i ∈ posGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1)) -
      (∑ i ∈ negGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1))) /
      (groupCount s b : ℝ)| ≤ 2 * γ := by
  have hterm : ∀ i, shiftedSurrogate ϕ |netOut i - τ| - 1 ∈ Set.Icc (-2 * γ) 0 := by
    intro i
    have hmem := (shiftedSurrogate_abs_mem_Icc hϕ_mem hϕ_symm hϕ_half hγ1 (hgap i)).2
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hSpos_lo : -2 * γ * ((posGroupSet s netOut τ b).card : ℝ) ≤
      ∑ i ∈ posGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1) := by
    calc -2 * γ * ((posGroupSet s netOut τ b).card : ℝ)
        = ∑ _i ∈ posGroupSet s netOut τ b, (-2 * γ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ posGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1) :=
          Finset.sum_le_sum fun i _ => (hterm i).1
  have hSpos_hi :
      (∑ i ∈ posGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1)) ≤ 0 := by
    calc (∑ i ∈ posGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1))
        ≤ ∑ _i ∈ posGroupSet s netOut τ b, (0 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hterm i).2
      _ = 0 := Finset.sum_const_zero
  have hSneg_lo : -2 * γ * ((negGroupSet s netOut τ b).card : ℝ) ≤
      ∑ i ∈ negGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1) := by
    calc -2 * γ * ((negGroupSet s netOut τ b).card : ℝ)
        = ∑ _i ∈ negGroupSet s netOut τ b, (-2 * γ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ negGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1) :=
          Finset.sum_le_sum fun i _ => (hterm i).1
  have hSneg_hi :
      (∑ i ∈ negGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1)) ≤ 0 := by
    calc (∑ i ∈ negGroupSet s netOut τ b, (shiftedSurrogate ϕ |netOut i - τ| - 1))
        ≤ ∑ _i ∈ negGroupSet s netOut τ b, (0 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hterm i).2
      _ = 0 := Finset.sum_const_zero
  have hc_sum : ((posGroupSet s netOut τ b).card : ℝ) +
      ((negGroupSet s netOut τ b).card : ℝ) = (groupCount s b : ℝ) := by
    exact_mod_cast posGroupSet_card_add_negGroupSet_card s netOut τ b
  have hNb_pos : (0 : ℝ) < (groupCount s b : ℝ) := Nat.cast_pos.mpr hNb
  rw [abs_div, abs_of_pos hNb_pos, div_le_iff₀ hNb_pos, abs_le]
  have hpos_nonneg : (0 : ℝ) ≤ ((posGroupSet s netOut τ b).card : ℝ) := Nat.cast_nonneg _
  have hneg_nonneg : (0 : ℝ) ≤ ((negGroupSet s netOut τ b).card : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- **Theorem 2.1 (Sharp Demographic Parity Surrogate Bound, `main.tex` §2.3 & `supplementary.tex`
App. A).** If `ϕ : ℝ → [0, 1]` has origin-symmetric `ϕ - 1/2`, satisfies `ϕ(t) ≥ 1/2` for `t > 0`,
takes values in `[0, γ] ∪ [1 - γ, 1]` with `γ ∈ (0, 1/2)` at every sample margin `t_i`, and
`|c_dp(w)| ≤ ε`, then `|c̄_dp(w)| ≤ ε + 2γ`. -/
theorem empiricalDP_abs_le_of_surrogate {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) (γ ε : ℝ)
    (hN0 : 0 < groupCount s false) (hN1 : 0 < groupCount s true)
    (hϕ_mem : ∀ t, ϕ t ∈ Set.Icc (0 : ℝ) 1)
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2))
    (hϕ_half : ∀ t, 0 < t → 1 / 2 ≤ ϕ t)
    (_hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hgap : ∀ i, ϕ (netOut i - τ) ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1)
    (_hε : 0 < ε) (hbound : |surrogateDP s netOut τ ϕ| ≤ ε) :
    |empiricalDP s netOut τ| ≤ ε + 2 * γ := by
  set S1p := ∑ i ∈ posGroupSet s netOut τ true, (shiftedSurrogate ϕ |netOut i - τ| - 1)
  set S1m := ∑ i ∈ negGroupSet s netOut τ true, (shiftedSurrogate ϕ |netOut i - τ| - 1)
  set S0p := ∑ i ∈ posGroupSet s netOut τ false, (shiftedSurrogate ϕ |netOut i - τ| - 1)
  set S0m := ∑ i ∈ negGroupSet s netOut τ false, (shiftedSurrogate ϕ |netOut i - τ| - 1)
  set B := (S1p - S1m) / (groupCount s true : ℝ) - (S0p - S0m) / (groupCount s false : ℝ)
  have hB_eq : 2 * surrogateDP s netOut τ ϕ - 2 * empiricalDP s netOut τ = B := by
    rw [two_mul_surrogateDP_eq s netOut τ ϕ hϕ_symm hN0 hN1,
      two_mul_empiricalDP_eq s netOut τ hN0 hN1]
    have hS1p : S1p = (∑ i ∈ posGroupSet s netOut τ true, shiftedSurrogate ϕ |netOut i - τ|) -
        ((posGroupSet s netOut τ true).card : ℝ) := by
      simp [S1p, Finset.sum_sub_distrib]
    have hS1m : S1m = (∑ i ∈ negGroupSet s netOut τ true, shiftedSurrogate ϕ |netOut i - τ|) -
        ((negGroupSet s netOut τ true).card : ℝ) := by
      simp [S1m, Finset.sum_sub_distrib]
    have hS0p : S0p = (∑ i ∈ posGroupSet s netOut τ false, shiftedSurrogate ϕ |netOut i - τ|) -
        ((posGroupSet s netOut τ false).card : ℝ) := by
      simp [S0p, Finset.sum_sub_distrib]
    have hS0m : S0m = (∑ i ∈ negGroupSet s netOut τ false, shiftedSurrogate ϕ |netOut i - τ|) -
        ((negGroupSet s netOut τ false).card : ℝ) := by
      simp [S0m, Finset.sum_sub_distrib]
    have h1 : (groupCount s true : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1)
    have h0 : (groupCount s false : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN0)
    dsimp only [B]
    rw [hS1p, hS1m, hS0p, hS0m]
    field_simp
    ring
  have hR1 : |(S1p - S1m) / (groupCount s true : ℝ)| ≤ 2 * γ :=
    residual_group_abs_le s netOut τ ϕ γ true hN1 hϕ_mem hϕ_symm hϕ_half hγ1 hgap
  have hR0 : |(S0p - S0m) / (groupCount s false : ℝ)| ≤ 2 * γ :=
    residual_group_abs_le s netOut τ ϕ γ false hN0 hϕ_mem hϕ_symm hϕ_half hγ1 hgap
  have hB_abs : |B| ≤ 4 * γ := by
    have htri := abs_sub ((S1p - S1m) / (groupCount s true : ℝ))
      ((S0p - S0m) / (groupCount s false : ℝ))
    linarith
  have h2emp : |2 * empiricalDP s netOut τ| ≤ |2 * surrogateDP s netOut τ ϕ| + |B| := by
    have heq : 2 * empiricalDP s netOut τ = 2 * surrogateDP s netOut τ ϕ - B := by linarith
    rw [heq]
    exact abs_sub _ _
  have h2surr : |2 * surrogateDP s netOut τ ϕ| ≤ 2 * ε := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2emp
  linarith

/-- **Counterexample to the Unrepaired Theorem 2.1 Bound `ε + γ` (`main.tex` §2.3).** With
`N = 2`, `s = ![true, false]`, `netOut = ![1, -1]`, `τ = 0`, `γ = 1/5`, `ε = 3/5`, and a symmetric
piecewise-linear surrogate `ϕ`, all hypotheses of Theorem 2.1 (including `ϕ(t) ≥ 1/2` for `t > 0`)
hold with `|c_dp| = 3/5 ≤ ε`, yet `|c̄_dp| = 1 > 4/5 = ε + γ`. -/
theorem exists_counterexample_unrepaired_th_surrogate :
    ∃ (N : ℕ) (s : Fin N → Bool) (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) (γ ε : ℝ),
      0 < groupCount s false ∧ 0 < groupCount s true ∧
      (∀ t, ϕ t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2)) ∧
      (∀ t, 0 < t → 1 / 2 ≤ ϕ t) ∧
      0 < γ ∧ γ < 1 / 2 ∧
      (∀ i, ϕ (netOut i - τ) ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1) ∧
      0 < ε ∧ |surrogateDP s netOut τ ϕ| ≤ ε ∧
      ε + γ < |empiricalDP s netOut τ| := by
  let s : Fin 2 → Bool := ![true, false]
  let netOut : Fin 2 → ℝ := ![1, -1]
  let ϕ : ℝ → ℝ := fun t =>
    if 1 ≤ t then 4 / 5 else if t ≤ -1 then 1 / 5 else 1 / 2 + (3 / 10) * t
  refine ⟨2, s, netOut, 0, ϕ, 1 / 5, 3 / 5, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    ?_, by norm_num, ?_, ?_⟩
  · have h : groupSet s false = {1} := by decide
    simp [groupCount_def, h]
  · have h : groupSet s true = {0} := by decide
    simp [groupCount_def, h]
  · intro t
    dsimp only [ϕ]
    split_ifs with h1 h2
    · constructor <;> norm_num
    · constructor <;> norm_num
    · push Not at h1 h2
      constructor <;> linarith
  · intro t
    dsimp only [ϕ]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> linarith
  · intro t ht
    dsimp only [ϕ]
    split_ifs with h1 h2 <;> linarith
  · intro i
    fin_cases i
    · change ϕ (netOut 0 - 0) ∈ _
      right
      have h : ϕ (netOut 0 - 0) = 4 / 5 := by
        dsimp only [ϕ, netOut]
        norm_num
      rw [h]
      constructor <;> norm_num
    · change ϕ (netOut 1 - 0) ∈ _
      left
      have h : ϕ (netOut 1 - 0) = 1 / 5 := by
        dsimp only [ϕ, netOut]
        norm_num
      rw [h]
      constructor <;> norm_num
  · have hs0 : groupSet s false = {1} := by decide
    have hs1 : groupSet s true = {0} := by decide
    have hc0 : groupCount s false = 1 := by simp [groupCount_def, hs0]
    have hc1 : groupCount s true = 1 := by simp [groupCount_def, hs1]
    have hv0 : ϕ (netOut 1) = 1 / 5 := by dsimp only [ϕ, netOut]; norm_num
    have hv1 : ϕ (netOut 0) = 4 / 5 := by dsimp only [ϕ, netOut]; norm_num
    rw [surrogateDP_def, surrogateGroupPositiveRate_def, surrogateGroupPositiveRate_def,
      hs0, hs1, hc0, hc1]
    simp only [Finset.sum_singleton, sub_zero, Nat.cast_one, div_one, hv0, hv1]
    norm_num
  · have hs0 : groupSet s false = {1} := by decide
    have hs1 : groupSet s true = {0} := by decide
    have hc0 : groupCount s false = 1 := by simp [groupCount_def, hs0]
    have hc1 : groupCount s true = 1 := by simp [groupCount_def, hs1]
    have hp0 : hardPred (netOut 1) 0 = 0 := hardPred_of_le (by simp [netOut])
    have hp1 : hardPred (netOut 0) 0 = 1 := hardPred_of_gt (by simp [netOut])
    rw [empiricalDP_def, empiricalGroupPositiveRate_def, empiricalGroupPositiveRate_def,
      hs0, hs1, hc0, hc1]
    simp only [Finset.sum_singleton, Nat.cast_one, div_one, hp0, hp1]
    norm_num

/-! ### Theorem 2.2: Covariance Surrogate Proportionality (`main.tex` §2.3) -/

/-- Sample mean `s̄ = N⁻¹ ∑_{i ∈ Fin N} s_i` of the binary sensitive attribute. -/
@[expose] noncomputable def sensitiveMean {N : ℕ} (s : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, if s i then (1 : ℝ) else 0) / (N : ℝ)

theorem sensitiveMean_def {N : ℕ} (s : Fin N → Bool) :
    sensitiveMean s = (∑ i : Fin N, if s i then (1 : ℝ) else 0) / (N : ℝ) := rfl

/-- Sample mean of the sensitive attribute equals `N_1 / N`. -/
theorem sensitiveMean_eq_groupCount_div {N : ℕ} (s : Fin N → Bool) :
    sensitiveMean s = (groupCount s true : ℝ) / (N : ℝ) := by
  rw [sensitiveMean_def, ← sum_groupSet_false_add_true s]
  have h0 : ∑ i ∈ groupSet s false, (if s i then (1 : ℝ) else 0) = 0 := by
    have hterm : ∀ i ∈ groupSet s false, (if s i then (1 : ℝ) else 0) = 0 := by
      intro i hi
      rw [groupSet_def, Finset.mem_filter] at hi
      simp [hi.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
  have h1 : ∑ i ∈ groupSet s true, (if s i then (1 : ℝ) else 0) = (groupCount s true : ℝ) := by
    have hterm : ∀ i ∈ groupSet s true, (if s i then (1 : ℝ) else 0) = 1 := by
      intro i hi
      rw [groupSet_def, Finset.mem_filter] at hi
      simp [hi.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, groupCount_def]
  rw [h0, h1, zero_add]

/-- Covariance-based unfairness surrogate `c_cov(w) = N⁻¹ ∑_{i ∈ Fin N} (s_i - s̄) · N(x_i, s_i, w)`
(`main.tex` §2.3). -/
@[expose] noncomputable def covarianceSurrogate {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ((if s i then (1 : ℝ) else 0) - sensitiveMean s) * netOut i) / (N : ℝ)

theorem covarianceSurrogate_def {N : ℕ} (s : Fin N → Bool) (netOut : Fin N → ℝ) :
    covarianceSurrogate s netOut =
      (∑ i : Fin N, ((if s i then (1 : ℝ) else 0) - sensitiveMean s) * netOut i) / (N : ℝ) := rfl

/-- **Theorem 2.2 (Covariance Surrogate Identity, `main.tex` §2.3).** Whenever both sensitive groups
are nonempty, `c_cov(w) = (N_0 * N_1 / N^2) * c_dp^{ϕ(t) = t}(w)` for every threshold `τ`. -/
theorem covarianceSurrogate_eq_mul_linearSurrogateDP {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ)
    (hN0 : 0 < groupCount s false) (hN1 : 0 < groupCount s true) :
    covarianceSurrogate s netOut =
      ((groupCount s false : ℝ) * (groupCount s true : ℝ) / (N : ℝ) ^ 2) *
        surrogateDP s netOut τ id := by
  have hN_eq : (groupCount s false : ℝ) + (groupCount s true : ℝ) = (N : ℝ) := by
    exact_mod_cast groupCount_false_add_true s
  have hN0_ne : (groupCount s false : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN0)
  have hN1_ne : (groupCount s true : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1)
  have hN_pos : 0 < N := by
    have := groupCount_false_add_true s
    omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
  have hmean : sensitiveMean s = (groupCount s true : ℝ) / (N : ℝ) :=
    sensitiveMean_eq_groupCount_div s
  rw [covarianceSurrogate_def, ← sum_groupSet_false_add_true s]
  have hsum0 : ∑ i ∈ groupSet s false,
      ((if s i then (1 : ℝ) else 0) - sensitiveMean s) * netOut i =
      -((groupCount s true : ℝ) / (N : ℝ)) * ∑ i ∈ groupSet s false, netOut i := by
    have hterm : ∀ i ∈ groupSet s false,
        ((if s i then (1 : ℝ) else 0) - sensitiveMean s) * netOut i =
          -((groupCount s true : ℝ) / (N : ℝ)) * netOut i := by
      intro i hi
      rw [groupSet_def, Finset.mem_filter] at hi
      simp [hi.2, hmean]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum1 : ∑ i ∈ groupSet s true,
      ((if s i then (1 : ℝ) else 0) - sensitiveMean s) * netOut i =
      ((groupCount s false : ℝ) / (N : ℝ)) * ∑ i ∈ groupSet s true, netOut i := by
    have hterm : ∀ i ∈ groupSet s true,
        ((if s i then (1 : ℝ) else 0) - sensitiveMean s) * netOut i =
          ((groupCount s false : ℝ) / (N : ℝ)) * netOut i := by
      intro i hi
      rw [groupSet_def, Finset.mem_filter] at hi
      simp only [hi.2, ↓reduceIte, hmean]
      have h1 : 1 - (groupCount s true : ℝ) / (N : ℝ) = (groupCount s false : ℝ) / (N : ℝ) := by
        field_simp
        linarith
      rw [h1]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [hsum0, hsum1, surrogateDP_def, surrogateGroupPositiveRate_def,
    surrogateGroupPositiveRate_def]
  have hid0 : ∑ i ∈ groupSet s false, id (netOut i - τ) =
      (∑ i ∈ groupSet s false, netOut i) - (groupCount s false : ℝ) * τ := by
    simp [Finset.sum_sub_distrib, groupCount_def]
  have hid1 : ∑ i ∈ groupSet s true, id (netOut i - τ) =
      (∑ i ∈ groupSet s true, netOut i) - (groupCount s true : ℝ) * τ := by
    simp [Finset.sum_sub_distrib, groupCount_def]
  rw [hid0, hid1]
  field_simp
  ring

/-! ### Disparate Impact Constraints and Constrained ERM (`main.tex` §3.2) -/

/-- First surrogate disparate impact constraint `c_{di,1}(w) = δ r_0(w) - r_1(w)` (`main.tex`
Eq. (5)). -/
@[expose] noncomputable def surrogateDI1 {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  δ * surrogateGroupPositiveRate s netOut τ ϕ false -
    surrogateGroupPositiveRate s netOut τ ϕ true

theorem surrogateDI1_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDI1 s netOut τ δ ϕ =
      δ * surrogateGroupPositiveRate s netOut τ ϕ false -
        surrogateGroupPositiveRate s netOut τ ϕ true := rfl

/-- Second surrogate disparate impact constraint `c_{di,2}(w) = δ r_1(w) - r_0(w)` (`main.tex`
Eq. (5)). -/
@[expose] noncomputable def surrogateDI2 {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  δ * surrogateGroupPositiveRate s netOut τ ϕ true -
    surrogateGroupPositiveRate s netOut τ ϕ false

theorem surrogateDI2_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDI2 s netOut τ δ ϕ =
      δ * surrogateGroupPositiveRate s netOut τ ϕ true -
        surrogateGroupPositiveRate s netOut τ ϕ false := rfl

/-- Maximum surrogate disparate impact violation `c_di(w) = max {c_{di,1}(w), c_{di,2}(w)}`
(`main.tex` §3.2). -/
@[expose] noncomputable def surrogateDI {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  max (surrogateDI1 s netOut τ δ ϕ) (surrogateDI2 s netOut τ δ ϕ)

theorem surrogateDI_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDI s netOut τ δ ϕ =
      max (surrogateDI1 s netOut τ δ ϕ) (surrogateDI2 s netOut τ δ ϕ) := rfl

/-- First empirical disparate impact violation `c̄_{di,1}(w) = δ r̄_0(w) - r̄_1(w)` (`main.tex`
§3.2). -/
@[expose] noncomputable def empiricalDI1 {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) : ℝ :=
  δ * empiricalGroupPositiveRate s netOut τ false -
    empiricalGroupPositiveRate s netOut τ true

theorem empiricalDI1_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) :
    empiricalDI1 s netOut τ δ =
      δ * empiricalGroupPositiveRate s netOut τ false -
        empiricalGroupPositiveRate s netOut τ true := rfl

/-- Second empirical disparate impact violation `c̄_{di,2}(w) = δ r̄_1(w) - r̄_0(w)` (`main.tex`
§3.2). -/
@[expose] noncomputable def empiricalDI2 {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) : ℝ :=
  δ * empiricalGroupPositiveRate s netOut τ true -
    empiricalGroupPositiveRate s netOut τ false

theorem empiricalDI2_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) :
    empiricalDI2 s netOut τ δ =
      δ * empiricalGroupPositiveRate s netOut τ true -
        empiricalGroupPositiveRate s netOut τ false := rfl

/-- Maximum empirical disparate impact violation `c̄_di(w) = max {c̄_{di,1}(w), c̄_{di,2}(w)}`
(`main.tex` §3.2). -/
@[expose] noncomputable def empiricalDI {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) : ℝ :=
  max (empiricalDI1 s netOut τ δ) (empiricalDI2 s netOut τ δ)

theorem empiricalDI_def {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) :
    empiricalDI s netOut τ δ =
      max (empiricalDI1 s netOut τ δ) (empiricalDI2 s netOut τ δ) := rfl

/-- Surrogate disparate impact constraints hold iff `c_di(w) ≤ 0`. -/
theorem surrogateDI_nonpos_iff {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDI s netOut τ δ ϕ ≤ 0 ↔
      surrogateDI1 s netOut τ δ ϕ ≤ 0 ∧ surrogateDI2 s netOut τ δ ϕ ≤ 0 := by
  rw [surrogateDI_def, max_le_iff]

/-- At `δ = 1`, surrogate disparate impact violation equals `|c_dp(w)|`. -/
theorem surrogateDI_one_eq_abs_surrogateDP {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) :
    surrogateDI s netOut τ 1 ϕ = |surrogateDP s netOut τ ϕ| := by
  rw [surrogateDI_def, surrogateDI1_def, surrogateDI2_def, surrogateDP_def, one_mul, one_mul]
  rcases le_total (surrogateGroupPositiveRate s netOut τ ϕ false)
    (surrogateGroupPositiveRate s netOut τ ϕ true) with hle | hge
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- At `δ = 1`, empirical disparate impact violation equals `|c̄_dp(w)|`. -/
theorem empiricalDI_one_eq_abs_empiricalDP {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) :
    empiricalDI s netOut τ 1 = |empiricalDP s netOut τ| := by
  rw [empiricalDI_def, empiricalDI1_def, empiricalDI2_def, empiricalDP_def, one_mul, one_mul]
  rcases le_total (empiricalGroupPositiveRate s netOut τ false)
    (empiricalGroupPositiveRate s netOut τ true) with hle | hge
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- Group-wise positive-prediction rate discrepancy `|r̄_b - r_b| ≤ γ` under the margin-gap
condition `ϕ(t_i) ∈ [0, γ] ∪ [1 - γ, 1]`. -/
theorem abs_empiricalGroupPositiveRate_sub_surrogate_le {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ : ℝ) (ϕ : ℝ → ℝ) (γ : ℝ) (b : Bool)
    (hNb : 0 < groupCount s b)
    (hϕ_mem : ∀ t, ϕ t ∈ Set.Icc (0 : ℝ) 1)
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2))
    (hϕ_half : ∀ t, 0 < t → 1 / 2 ≤ ϕ t)
    (hγ1 : γ < 1 / 2)
    (hgap : ∀ i, ϕ (netOut i - τ) ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1) :
    |empiricalGroupPositiveRate s netOut τ b -
      surrogateGroupPositiveRate s netOut τ ϕ b| ≤ γ := by
  have hpoint : ∀ i, |hardPred (netOut i) τ - ϕ (netOut i - τ)| ≤ γ := by
    intro i
    have hshift := shiftedSurrogate_abs_mem_Icc hϕ_mem hϕ_symm hϕ_half hγ1 (hgap i)
    rw [shiftedSurrogate_def] at hshift
    rcases lt_or_ge τ (netOut i) with hgt | hle
    · rw [hardPred_of_gt hgt, abs_of_pos (sub_pos.mpr hgt)] at *
      rw [abs_le]
      constructor <;> linarith [hshift.2.1, hshift.2.2]
    · rw [hardPred_of_le hle, abs_of_nonpos (sub_nonpos.mpr hle)] at *
      have hsym := hϕ_symm (netOut i - τ)
      rw [abs_le]
      constructor <;> linarith [hshift.2.1, hshift.2.2, hsym]
  have hNb_pos : (0 : ℝ) < (groupCount s b : ℝ) := Nat.cast_pos.mpr hNb
  rw [empiricalGroupPositiveRate_def, surrogateGroupPositiveRate_def, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNb_pos, div_le_iff₀ hNb_pos]
  calc |∑ i ∈ groupSet s b, (hardPred (netOut i) τ - ϕ (netOut i - τ))|
      ≤ ∑ i ∈ groupSet s b, |hardPred (netOut i) τ - ϕ (netOut i - τ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ groupSet s b, γ := Finset.sum_le_sum fun i _ => hpoint i
    _ = γ * (groupCount s b : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, groupCount_def]

/-- **Disparate Impact Surrogate Guarantee (`main.tex` §3.2).** If `δ ≥ 0`, `c_di(w) ≤ 0`, and
every sample margin satisfies `ϕ(t_i) ∈ [0, γ] ∪ [1 - γ, 1]` with `γ ∈ (0, 1/2)`, then the
empirical disparate impact violation satisfies `c̄_di(w) ≤ (1 + δ) γ`. -/
theorem empiricalDI_le_of_surrogateDI_nonpos {N : ℕ} (s : Fin N → Bool)
    (netOut : Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) (γ : ℝ)
    (hN0 : 0 < groupCount s false) (hN1 : 0 < groupCount s true)
    (hδ : 0 ≤ δ)
    (hϕ_mem : ∀ t, ϕ t ∈ Set.Icc (0 : ℝ) 1)
    (hϕ_symm : ∀ t, ϕ (-t) - 1 / 2 = -(ϕ t - 1 / 2))
    (hϕ_half : ∀ t, 0 < t → 1 / 2 ≤ ϕ t)
    (_hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hgap : ∀ i, ϕ (netOut i - τ) ∈ Set.Icc 0 γ ∪ Set.Icc (1 - γ) 1)
    (hdi : surrogateDI s netOut τ δ ϕ ≤ 0) :
    empiricalDI s netOut τ δ ≤ (1 + δ) * γ := by
  have hr0 := abs_empiricalGroupPositiveRate_sub_surrogate_le s netOut τ ϕ γ false
    hN0 hϕ_mem hϕ_symm hϕ_half hγ1 hgap
  have hr1 := abs_empiricalGroupPositiveRate_sub_surrogate_le s netOut τ ϕ γ true
    hN1 hϕ_mem hϕ_symm hϕ_half hγ1 hgap
  rw [abs_le] at hr0 hr1
  obtain ⟨hdi1, hdi2⟩ := (surrogateDI_nonpos_iff s netOut τ δ ϕ).mp hdi
  rw [surrogateDI1_def] at hdi1
  rw [surrogateDI2_def] at hdi2
  rw [empiricalDI_def, empiricalDI1_def, empiricalDI2_def, max_le_iff]
  constructor <;> nlinarith [hr0.1, hr0.2, hr1.1, hr1.2]

/-- Constrained empirical risk minimization objective `∑_{i ∈ Fin N} ℓ(N(x_i, s_i, w), y_i) +
λ⁻¹ r(w)` (`main.tex` Eq. (3)). -/
@[expose] noncomputable def fairErmObjective {W X Y : Type*} {N : ℕ} (x : Fin N → X)
    (s : Fin N → Bool) (y : Fin N → Y) (net : X → Bool → W → ℝ) (loss : ℝ → Y → ℝ)
    (reg : W → ℝ) (lam : ℝ) (w : W) : ℝ :=
  (∑ i : Fin N, loss (net (x i) (s i) w) (y i)) + (1 / lam) * reg w

theorem fairErmObjective_def {W X Y : Type*} {N : ℕ} (x : Fin N → X) (s : Fin N → Bool)
    (y : Fin N → Y) (net : X → Bool → W → ℝ) (loss : ℝ → Y → ℝ)
    (reg : W → ℝ) (lam : ℝ) (w : W) :
    fairErmObjective x s y net loss reg lam w =
      (∑ i : Fin N, loss (net (x i) (s i) w) (y i)) + (1 / lam) * reg w := rfl

/-- Hard-constraint feasibility predicate `l ≤ c(w) ≤ u` for the fair empirical risk minimization
problem (`main.tex` Eq. (3)). -/
@[expose] def IsFairErpFeasible {W : Type*} {m : ℕ} (c : W → Fin m → ℝ)
    (l u : Fin m → ℝ) (w : W) : Prop :=
  ∀ j : Fin m, l j ≤ c w j ∧ c w j ≤ u j

theorem isFairErpFeasible_def {W : Type*} {m : ℕ} (c : W → Fin m → ℝ)
    (l u : Fin m → ℝ) (w : W) :
    IsFairErpFeasible c l u w ↔ ∀ j : Fin m, l j ≤ c w j ∧ c w j ≤ u j := Iff.rfl

/-- Feasibility of the two disparate impact constraints `c(w) = (c_{di,1}(w), c_{di,2}(w)) ≤ (0, 0)`
is equivalent to `c_di(w) ≤ 0` whenever the lower bounds `l` are inactive. -/
theorem isFairErpFeasible_di_iff {W : Type*} {N : ℕ} (s : Fin N → Bool)
    (netOut : W → Fin N → ℝ) (τ δ : ℝ) (ϕ : ℝ → ℝ) (l : Fin 2 → ℝ) (w : W)
    (hl0 : l 0 ≤ surrogateDI1 s (netOut w) τ δ ϕ)
    (hl1 : l 1 ≤ surrogateDI2 s (netOut w) τ δ ϕ) :
    IsFairErpFeasible
      (fun u => ![surrogateDI1 s (netOut u) τ δ ϕ, surrogateDI2 s (netOut u) τ δ ϕ])
      l ![0, 0] w ↔
      surrogateDI s (netOut w) τ δ ϕ ≤ 0 := by
  rw [isFairErpFeasible_def, surrogateDI_nonpos_iff]
  constructor
  · intro h
    exact ⟨(h 0).2, (h 1).2⟩
  · intro ⟨h0, h1⟩ j
    fin_cases j
    · exact ⟨hl0, h0⟩
    · exact ⟨hl1, h1⟩

end Papers.arxiv_2505_15788
