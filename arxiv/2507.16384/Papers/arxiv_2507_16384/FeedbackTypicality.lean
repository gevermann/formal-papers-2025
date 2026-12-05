module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16384.OptimalStrategy
public import Papers.arxiv_2507_16384.ISACModel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kolmogorov Maximal Inequality, Feedback Typicality (Lemma 1), and SDMC Type Concentration

Formalization of the finite-sample typicality bounds from Section 2.1.2 and Section 3.1 of
*Typicality with Feedback* (`arXiv:2507.16384v1`) under standard Lean axioms:

- **Kolmogorov maximal inequality for centered Bernoulli sums (`eq:bound`)**: elementary
  first-exit cylinder decomposition proving `kolmogorov_maximal_ineq_bernoulli`.
- **Proposition 1 (`main.tex:334-363`)**: `prop1_optimalStrategy_exceed_le`, bounding
  `P(|S_n(h*, a, b)| > n μ) ≤ 1 / (4 n μ^2)` for the repaired optimal strategy `h*`.
- **Lemma 1 (`\label{lemmimp}`, `main.tex:154-160`)**: `lemma1_feedback_typicality`, bounding
  `P(|π_{X^n Y^n}(a, b) - π_{X^n}(a) W(b|a)| > μ) ≤ 1 / (4 n μ^2)` for all feedback strategies.
- **3-variable SDMC type concentration (`eq:b`, `main.tex:501-505`)**:
  `sdmc_triple_type_concentrate` and the source-errata counterexample `eqb_literal_counterexample`.

## Main declarations

- `iidBernoulliScore`, `iidBernoulliScore_def`.
- `kolmogorov_maximal_ineq_bernoulli`, `prop1_optimalStrategy_exceed_le`,
  `lemma1_feedback_typicality`, `sdmc_triple_type_concentrate`, `eqb_literal_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Proposition 1 (`main.tex:334-363`, eq. `\eqref{eq:bound}`): `iidBernoulliScore`,
  `kolmogorov_maximal_ineq_bernoulli`, `prop1_optimalStrategy_exceed_le`.
- Lemma `\label{lemmimp}` (`main.tex:154-160`): `lemma1_feedback_typicality`.
- Section 3.1 (`main.tex:501-505`, eq. `\eqref{eq:b}`): `sdmc_triple_type_concentrate`,
  `eqb_literal_counterexample`.

## Formalization Notes

- In Section 3.1 (`main.tex:501-505`, eq. `\eqref{eq:b}`), the centering term is written
  `\pi_{X^n}(a) P_{Y|X}(b|a) P_S(c)` instead of `\pi_{X^n}(a) P_S(c) P_{Y|XS}(b|a,c)`.
  `eqb_literal_counterexample` demonstrates on `X = Y = S = Bool` with `P_S(true) = 2/5`,
  `W(y|x,s) = 1{y = s}`, `n = 1`, `μ = 4/5` that the literal bound `2/5 ≤ 25/64` fails.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2507_16384

/-! ### Kolmogorov maximal inequality for centered Bernoulli sums (`eq:bound`) -/

section KolmogorovMaximal

variable {Y : Type*}

/-- Centered Bernoulli cumulative score `∑_{i=1}^k (1{y_i = b} - q(b))` on `p : Fin k → Y`. -/
@[expose] def iidBernoulliScore [DecidableEq Y] (q : PMF Y) (b : Y) {k : ℕ} (p : Fin k → Y) : ℝ :=
  ∑ i : Fin k, ((if p i = b then (1 : ℝ) else 0) - (q b).toReal)

/-- Definitional unfolding of `iidBernoulliScore`. -/
lemma iidBernoulliScore_def [DecidableEq Y] (q : PMF Y) (b : Y) {k : ℕ} (p : Fin k → Y) :
    iidBernoulliScore q b p =
      ∑ i : Fin k, ((if p i = b then (1 : ℝ) else 0) - (q b).toReal) := rfl

private def bernoulliStep [DecidableEq Y] (q : PMF Y) (b : Y) (x : Y) : ℝ :=
  (if x = b then (1 : ℝ) else 0) - (q b).toReal

private lemma sum_bernoulliStep_eq_zero [Fintype Y] [DecidableEq Y] (q : PMF Y) (b : Y) :
    ∑ x : Y, (q x).toReal * bernoulliStep q b x = 0 := by
  simp_rw [bernoulliStep, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    q.sum_toReal_eq_one, one_mul]
  have h1 : (∑ x : Y, (q x).toReal * if x = b then (1 : ℝ) else 0) = (q b).toReal := by
    rw [Finset.sum_eq_single b] <;> simp_all
  linarith

private lemma sum_bernoulliStep_sq_le [Fintype Y] [DecidableEq Y] (q : PMF Y) (b : Y) :
    ∑ x : Y, (q x).toReal * (bernoulliStep q b x) ^ 2 ≤ 1 / 4 := by
  have heq : ∑ x : Y, (q x).toReal * (bernoulliStep q b x) ^ 2 =
      (q b).toReal * (1 - (q b).toReal) := by
    have hterm : ∀ x : Y, (q x).toReal * (bernoulliStep q b x) ^ 2 =
        (if x = b then (q b).toReal * (1 - 2 * (q b).toReal) else 0) +
          (q x).toReal * (q b).toReal ^ 2 := fun x ↦ by
      by_cases hx : x = b
      · subst hx; dsimp [bernoulliStep]; simp only [↓reduceIte]; ring
      · dsimp [bernoulliStep]; simp only [hx, ↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ b))),
      ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    ring
  rw [heq]
  nlinarith [sq_nonneg ((q b).toReal - 1 / 2)]

private lemma piSplit_const_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : PMF Y) (i : ι)
    (a : Y) (rest : {j : ι // j ≠ i} → Y) :
    (PMF.pi (fun _ : ι ↦ q) ((Equiv.piSplitAt i (fun _ ↦ Y)).symm (a, rest))).toReal =
      (q a).toReal * (PMF.pi (fun _ : {j : ι // j ≠ i} ↦ q) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ Y)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi, ← Finset.prod_coe_sort (Finset.univ.erase i)]
  congr 1
  let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : eqv (a, rest) j.1 = rest j := by simp [eqv, j.2]
  change (q (eqv (a, rest) j.1)).toReal = (q (rest j)).toReal
  rw [hj]

private lemma sum_pi_eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (q : PMF Y) (f : Y → ℝ) (i : ι) :
    (∑ y : ι → Y, (PMF.pi (fun _ : ι ↦ q) y).toReal * f (y i)) =
      ∑ a : Y, (q a).toReal * f a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ Y)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : Y) (rest : {j : ι // j ≠ i} → Y),
      (PMF.pi (fun _ : ι ↦ q) (eqv (a, rest))).toReal * f (eqv (a, rest) i) =
        ((q a).toReal * f a) * (PMF.pi (fun _ : {j : ι // j ≠ i} ↦ q) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_const_toReal q i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {j : ι // j ≠ i} ↦ q)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul [Fintype Y] {n : ℕ} (q : PMF Y) {i j : Fin n} (hne : j ≠ i)
    (f g : Y → ℝ) :
    (∑ y : Fin n → Y, (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (f (y i) * g (y j))) =
      (∑ a : Y, (q a).toReal * f a) * (∑ b : Y, (q b).toReal * g b) := by
  let eqv1 := (Equiv.piSplitAt i (fun _ : Fin n ↦ Y)).symm
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : Y) (rest : {k : Fin n // k ≠ i} → Y),
      (PMF.pi (fun _ : Fin n ↦ q) (eqv1 (a, rest))).toReal *
          (f (eqv1 (a, rest) i) * g (eqv1 (a, rest) j)) =
        ((q a).toReal * f a) *
          ((PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ q) rest).toReal * g (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_const_toReal q i a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum, ← Finset.sum_mul]
  exact congrArg _ (sum_pi_eval_mul q g j₀)

private lemma sum_pi_bernoulliScore_eq_zero [Fintype Y] [DecidableEq Y] (q : PMF Y) (b : Y)
    (n : ℕ) :
    (∑ y : Fin n → Y, (PMF.pi (fun _ : Fin n ↦ q) y).toReal * iidBernoulliScore q b y) = 0 := by
  have hmul : ∀ y : Fin n → Y,
      (PMF.pi (fun _ : Fin n ↦ q) y).toReal * iidBernoulliScore q b y =
        ∑ i : Fin n, (PMF.pi (fun _ : Fin n ↦ q) y).toReal * bernoulliStep q b (y i) :=
    fun y ↦ by rw [iidBernoulliScore_def, Finset.mul_sum]; rfl
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [sum_pi_eval_mul q (bernoulliStep q b) i, sum_bernoulliStep_eq_zero]

private lemma sum_pi_bernoulliScore_sq_le [Fintype Y] [DecidableEq Y] (q : PMF Y) (b : Y)
    (n : ℕ) :
    (∑ y : Fin n → Y,
      (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2) ≤ (n : ℝ) / 4 := by
  have hexp : ∀ y : Fin n → Y,
      (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (PMF.pi (fun _ : Fin n ↦ q) y).toReal *
            (bernoulliStep q b (y i) * bernoulliStep q b (y j)) := fun y ↦ by
    rw [iidBernoulliScore_def, sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hdiag : ∀ i : Fin n,
      (∑ j : Fin n, ∑ y : Fin n → Y,
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal *
          (bernoulliStep q b (y i) * bernoulliStep q b (y j))) ≤ 1 / 4 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp_rw [← sq]
      rw [sum_pi_eval_mul q (fun a ↦ (bernoulliStep q b a) ^ 2) i]
      exact sum_bernoulliStep_sq_le q b
    · intro j _ hji
      rw [sum_pi_pair_mul q hji (bernoulliStep q b) (bernoulliStep q b),
        sum_bernoulliStep_eq_zero, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  calc ∑ i : Fin n, ∑ y : Fin n → Y, ∑ j : Fin n,
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal *
          (bernoulliStep q b (y i) * bernoulliStep q b (y j))
      = ∑ i : Fin n, ∑ j : Fin n, ∑ y : Fin n → Y,
          (PMF.pi (fun _ : Fin n ↦ q) y).toReal *
            (bernoulliStep q b (y i) * bernoulliStep q b (y j)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]

private def splitAtEquiv {k n : ℕ} (hk : k ≤ n) :
    (Fin n → Y) ≃ (Fin k → Y) × (Fin (n - k) → Y) where
  toFun y := (fun j : Fin k ↦ y ⟨j.1, j.2.trans_le hk⟩,
    fun i : Fin (n - k) ↦ y ⟨k + i.1, by omega⟩)
  invFun pr i := if hi : i.1 < k then pr.1 ⟨i.1, hi⟩ else pr.2 ⟨i.1 - k, by omega⟩
  left_inv y := funext fun i ↦ by
    dsimp only; split_ifs with hi
    · rfl
    · congr 1; ext; dsimp only; omega
  right_inv pr := Prod.ext
    (funext fun j ↦ by dsimp only; exact dite_eq_left j.2)
    (funext fun i ↦ by
      dsimp only; rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k i.1))]
      exact congrArg pr.2 (Fin.ext (Nat.add_sub_cancel_left k i.1)))

private lemma splitAtEquiv_prefix_iff {k n : ℕ} (hk : k ≤ n) (p' p : Fin k → Y)
    (r : Fin (n - k) → Y) :
    (∀ j : Fin k, (splitAtEquiv hk).symm (p', r) ⟨j.1, j.2.trans_le hk⟩ = p j) ↔ p' = p := by
  have h1 : (fun j : Fin k ↦ (splitAtEquiv hk).symm (p', r) ⟨j.1, j.2.trans_le hk⟩) = p' :=
    congrArg Prod.fst ((splitAtEquiv hk).apply_symm_apply (p', r))
  refine ⟨fun hall ↦ h1 ▸ funext hall, ?_⟩
  rintro rfl
  exact fun j ↦ congrFun h1 j

private lemma pi_splitAtEquiv_symm_toReal (q : PMF Y) {k n : ℕ} (hk : k ≤ n)
    (p : Fin k → Y) (r : Fin (n - k) → Y) :
    (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm (p, r))).toReal =
      (∏ j : Fin k, (q (p j)).toReal) * (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal := by
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
  congr 1
  · refine Finset.prod_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ ↦ ⟨⟨j.1, j.isLt.trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩) fun i hi ↦ ?_
    have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
    change (q (if hi' : i.1 < k then p ⟨i.1, hi'⟩ else r ⟨i.1 - k, by omega⟩)).toReal = _
    split_ifs; rfl
  · refine Finset.prod_bij (fun i hi ↦ (⟨i.1 - k, by
        have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - k = i₂.1 - k := congrArg (Fin.val : Fin (n - k) → ℕ) h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨k + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩) fun i hi ↦ ?_
    have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
    change (q (if hi' : i.1 < k then p ⟨i.1, hi'⟩ else r ⟨i.1 - k, by omega⟩)).toReal = _
    split_ifs; rfl

private lemma iidBernoulliScore_splitAtEquiv_symm [DecidableEq Y] (q : PMF Y) (b : Y)
    {k n : ℕ} (hk : k ≤ n) (p : Fin k → Y) (r : Fin (n - k) → Y) :
    iidBernoulliScore q b ((splitAtEquiv hk).symm (p, r)) =
      iidBernoulliScore q b p + iidBernoulliScore q b r := by
  rw [iidBernoulliScore_def, iidBernoulliScore_def, iidBernoulliScore_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ ↦ ⟨⟨j.1, j.isLt.trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩) fun i hi ↦ ?_
    have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
    change ((if (if hi' : i.1 < k then p ⟨i.1, hi'⟩ else r ⟨i.1 - k, by omega⟩) = b
      then (1 : ℝ) else 0) - (q b).toReal) = _
    split_ifs <;> rfl
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.1 - k, by
        have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - k = i₂.1 - k := congrArg (Fin.val : Fin (n - k) → ℕ) h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨k + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩) fun i hi ↦ ?_
    have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
    change ((if (if hi' : i.1 < k then p ⟨i.1, hi'⟩ else r ⟨i.1 - k, by omega⟩) = b
      then (1 : ℝ) else 0) - (q b).toReal) = _
    split_ifs <;> rfl

private lemma sq_mul_sum_pi_cylinder_le [Fintype Y] [DecidableEq Y] (q : PMF Y) (b : Y)
    {k n : ℕ} (hk : k ≤ n) (p : Fin k → Y) :
    (iidBernoulliScore q b p) ^ 2 *
      (∑ y : Fin n → Y,
        if ∀ j : Fin k, y ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) y).toReal
        else 0) ≤
    ∑ y : Fin n → Y,
      if ∀ j : Fin k, y ⟨j.1, j.2.trans_le hk⟩ = p j then
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2
      else 0 := by
  have hcomp1 :
      (∑ y : Fin n → Y,
        if ∀ j : Fin k, y ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) y).toReal
        else 0) =
      ∑ pr : (Fin k → Y) × (Fin (n - k) → Y),
        if ∀ j : Fin k, (splitAtEquiv hk).symm pr ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm pr)).toReal
        else 0 := by
    convert ((splitAtEquiv hk).symm.sum_comp (fun y : Fin n → Y ↦
      if ∀ j : Fin k, y ⟨j.1, j.2.trans_le hk⟩ = p j then
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal
      else 0)).symm
  have hcomp2 :
      (∑ y : Fin n → Y,
        if ∀ j : Fin k, y ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2
        else 0) =
      ∑ pr : (Fin k → Y) × (Fin (n - k) → Y),
        if ∀ j : Fin k, (splitAtEquiv hk).symm pr ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm pr)).toReal *
            (iidBernoulliScore q b ((splitAtEquiv hk).symm pr)) ^ 2
        else 0 := by
    convert ((splitAtEquiv hk).symm.sum_comp (fun y : Fin n → Y ↦
      if ∀ j : Fin k, y ⟨j.1, j.2.trans_le hk⟩ = p j then
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2
      else 0)).symm
  rw [hcomp1, hcomp2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hinner1 : ∀ p' : Fin k → Y,
      (∑ r : Fin (n - k) → Y,
        if ∀ j : Fin k, (splitAtEquiv hk).symm (p', r) ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm (p', r))).toReal
        else 0) = if p' = p then ∏ j : Fin k, (q (p j)).toReal else 0 := fun p' ↦ by
    by_cases hp : p' = p
    · subst hp
      have hterm : ∀ r : Fin (n - k) → Y,
          (if ∀ j : Fin k, (splitAtEquiv hk).symm (p', r) ⟨j.1, j.2.trans_le hk⟩ = p' j then
            (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm (p', r))).toReal
          else 0) =
          (∏ j : Fin k, (q (p' j)).toReal) * (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal :=
        fun r ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦
            False.elim (h ((splitAtEquiv_prefix_iff hk p' p' r).mpr rfl)),
            pi_splitAtEquiv_symm_toReal]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      simp_rw [hterm, ← Finset.mul_sum,
        (PMF.pi (fun _ : Fin (n - k) ↦ q)).sum_toReal_eq_one, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
      exact Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hp ((splitAtEquiv_prefix_iff hk p' p r).mp h))
  have hinner2 : ∀ p' : Fin k → Y,
      (∑ r : Fin (n - k) → Y,
        if ∀ j : Fin k, (splitAtEquiv hk).symm (p', r) ⟨j.1, j.2.trans_le hk⟩ = p j then
          (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm (p', r))).toReal *
            (iidBernoulliScore q b ((splitAtEquiv hk).symm (p', r))) ^ 2
        else 0) =
      if p' = p then
        (∏ j : Fin k, (q (p j)).toReal) *
          ((iidBernoulliScore q b p) ^ 2 +
            ∑ r : Fin (n - k) → Y,
              (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal * (iidBernoulliScore q b r) ^ 2)
      else 0 := fun p' ↦ by
    by_cases hp : p' = p
    · subst hp
      have hterm : ∀ r : Fin (n - k) → Y,
          (if ∀ j : Fin k, (splitAtEquiv hk).symm (p', r) ⟨j.1, j.2.trans_le hk⟩ = p' j then
            (PMF.pi (fun _ : Fin n ↦ q) ((splitAtEquiv hk).symm (p', r))).toReal *
              (iidBernoulliScore q b ((splitAtEquiv hk).symm (p', r))) ^ 2
          else 0) =
          (∏ j : Fin k, (q (p' j)).toReal) *
            ((PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal *
              (iidBernoulliScore q b p' + iidBernoulliScore q b r) ^ 2) := fun r ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦
          False.elim (h ((splitAtEquiv_prefix_iff hk p' p' r).mpr rfl)),
          pi_splitAtEquiv_symm_toReal, iidBernoulliScore_splitAtEquiv_symm, mul_assoc]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hsq : ∀ r : Fin (n - k) → Y,
          (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal *
              (iidBernoulliScore q b p' + iidBernoulliScore q b r) ^ 2 =
            (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal * (iidBernoulliScore q b p') ^ 2 +
              2 * iidBernoulliScore q b p' *
                ((PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal * iidBernoulliScore q b r) +
              (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal * (iidBernoulliScore q b r) ^ 2 :=
        fun r ↦ by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        (PMF.pi (fun _ : Fin (n - k) ↦ q)).sum_toReal_eq_one, one_mul,
        sum_pi_bernoulliScore_eq_zero, mul_zero, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
      exact Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hp ((splitAtEquiv_prefix_iff hk p' p r).mp h))
  simp_rw [hinner1, hinner2, Finset.sum_ite_eq' Finset.univ p,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ p)))]
  have hprod_nonneg : 0 ≤ ∏ j : Fin k, (q (p j)).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hrem_nonneg : 0 ≤ ∑ r : Fin (n - k) → Y,
      (PMF.pi (fun _ : Fin (n - k) ↦ q) r).toReal * (iidBernoulliScore q b r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  nlinarith

private def IsFirstExit [DecidableEq Y] (q : PMF Y) (b : Y) (t : ℝ) (n : ℕ)
    (k : Fin (n + 1)) (p : Fin k.1 → Y) : Prop :=
  t < |iidBernoulliScore q b p| ∧
    ∀ (j : ℕ) (hj : j < k.1),
      |iidBernoulliScore q b (fun i : Fin j ↦ p ⟨i.1, i.2.trans hj⟩)| ≤ t

/-- **Kolmogorov maximal inequality for centered Bernoulli sums (`Durrett Theorem 2.5.5`,
`eq:bound`, `main.tex:340-347`)**: for i.i.d. `Y_1, ..., Y_n ~ q` and any `t > 0`,
`P(max_{k ≤ n} |∑_{i=1}^k (1{Y_i = b} - q(b))| > t) ≤ n / (4 t^2)`. -/
theorem kolmogorov_maximal_ineq_bernoulli [Fintype Y] [DecidableEq Y] (q : PMF Y) (b : Y)
    {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (∑ y : Fin n → Y,
      if ∃ (k : ℕ) (hk : k ≤ n),
        t < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) - (q b).toReal)|
      then (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0) ≤
    (n : ℝ) / (4 * t ^ 2) := by
  classical
  let P := Σ k : Fin (n + 1), (Fin k.1 → Y)
  let Extends : P → (Fin n → Y) → Prop := fun kp y ↦
    ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j
  have hex_unique : ∀ (y : Fin n → Y)
      (hex : ∃ (k : ℕ) (hk : k ≤ n),
        t < |iidBernoulliScore q b (fun i : Fin k ↦ y ⟨i.1, i.2.trans_le hk⟩)|),
      ∃! kp : P, IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y := by
    intro y hex
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    let kp₀ : P := ⟨⟨m, Nat.lt_succ_of_le hm_spec.1⟩, fun j ↦ y ⟨j.1, j.2.trans_le hm_spec.1⟩⟩
    refine ⟨kp₀, ⟨⟨hm_spec.2, fun j hj ↦ ?_⟩, fun _ ↦ rfl⟩, ?_⟩
    · by_contra hgt; push Not at hgt
      exact Nat.find_min hex hj ⟨hj.le.trans hm_spec.1, hgt⟩
    · rintro ⟨k, p⟩ ⟨hmin, hext⟩
      have heq_m : k.1 = m := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have hle := hmin.2 m hgt
          have hpre : (fun i : Fin m ↦ p ⟨i.1, i.2.trans hgt⟩) =
              (fun i : Fin m ↦ y ⟨i.1, i.2.trans_le hm_spec.1⟩) :=
            funext fun i ↦ (hext ⟨i.1, i.2.trans hgt⟩).symm
          rw [hpre] at hle; exact not_le.mpr hm_spec.2 hle
        · refine Nat.find_min' hex ⟨Nat.le_of_lt_succ k.isLt, ?_⟩
          have hpre : (fun i : Fin k.1 ↦ y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ k.isLt)⟩) = p :=
            funext hext
          rw [hpre]; exact hmin.1
      have hk_eq : k = kp₀.1 := Fin.ext heq_m
      subst hk_eq
      have hp_eq : p = kp₀.2 := funext fun j ↦ (hext j).symm
      subst hp_eq; rfl
  have hpart : ∀ y : Fin n → Y,
      (if ∃ (k : ℕ) (hk : k ≤ n),
        t < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) - (q b).toReal)|
       then (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0) =
      ∑ kp : P, if IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y then
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0 := fun y ↦ by
    change (if ∃ (k : ℕ) (hk : k ≤ n),
      t < |iidBernoulliScore q b (fun i : Fin k ↦ y ⟨i.1, i.2.trans_le hk⟩)|
      then (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0) = _
    by_cases hex : ∃ (k : ℕ) (hk : k ≤ n),
        t < |iidBernoulliScore q b (fun i : Fin k ↦ y ⟨i.1, i.2.trans_le hk⟩)|
    · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hex)]
      obtain ⟨kp₀, hkp₀, huniq⟩ := hex_unique y hex
      have hrew : ∀ kp : P,
          (if IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y then
            (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0) =
          if kp = kp₀ then (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0 := fun kp ↦ by
        by_cases hkp : kp = kp₀
        · subst hkp
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkp₀),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        · have hnot : ¬ (IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y) :=
            fun h ↦ hkp (huniq kp h)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hkp h)]
      simp_rw [hrew, Finset.sum_ite_eq' Finset.univ kp₀,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ kp₀)))]
    · rw [ite_eq_right_iff.mpr fun hpos ↦ False.elim (hex hpos)]
      refine (Finset.sum_eq_zero fun kp _ ↦ ?_).symm
      refine ite_eq_right_iff.mpr fun ⟨hmin, hext⟩ ↦ False.elim (hex ?_)
      refine ⟨kp.1.1, Nat.le_of_lt_succ kp.1.isLt, ?_⟩
      have hpre : (fun i : Fin kp.1.1 ↦ y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩) =
          kp.2 := funext hext
      rw [hpre]; exact hmin.1
  have hterm_le : ∀ kp : P,
      t ^ 2 * (∑ y : Fin n → Y, if IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y then
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0) ≤
      ∑ y : Fin n → Y, if IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y then
        (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2 else 0 := fun kp ↦ by
    by_cases hmin : IsFirstExit q b t n kp.1 kp.2
    · simp_rw [hmin, true_and]
      have hsq_le : t ^ 2 ≤ (iidBernoulliScore q b kp.2) ^ 2 := by
        rw [← sq_abs (iidBernoulliScore q b kp.2)]
        exact pow_le_pow_left₀ ht.le hmin.1.le 2
      have hsum_nonneg : 0 ≤ ∑ y : Fin n → Y,
          if Extends kp y then (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0 :=
        Finset.sum_nonneg fun y _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      exact (mul_le_mul_of_nonneg_right hsq_le hsum_nonneg).trans
        (sq_mul_sum_pi_cylinder_le q b (Nat.le_of_lt_succ kp.1.isLt) kp.2)
    · simp [hmin]
  have hmul_le :
      t ^ 2 * (∑ y : Fin n → Y,
        if ∃ (k : ℕ) (hk : k ≤ n),
          t < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) - (q b).toReal)|
        then (PMF.pi (fun _ : Fin n ↦ q) y).toReal else 0) ≤
      (n : ℝ) / 4 := by
    simp_rw [hpart]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun kp _ ↦ hterm_le kp).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (sum_pi_bernoulliScore_sq_le q b n)
    by_cases hex : ∃ (k : ℕ) (hk : k ≤ n),
        t < |iidBernoulliScore q b (fun i : Fin k ↦ y ⟨i.1, i.2.trans_le hk⟩)|
    · obtain ⟨kp₀, hkp₀, huniq⟩ := hex_unique y hex
      have hrew : ∀ kp : P,
          (if IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y then
            (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2 else 0) =
          if kp = kp₀ then
            (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2
          else 0 := fun kp ↦ by
        by_cases hkp : kp = kp₀
        · subst hkp
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkp₀),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        · have hnot : ¬ (IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y) :=
            fun h ↦ hkp (huniq kp h)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hkp h)]
      simp_rw [hrew, Finset.sum_ite_eq' Finset.univ kp₀,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ kp₀))), le_rfl]
    · have hzero : (∑ kp : P, if IsFirstExit q b t n kp.1 kp.2 ∧ Extends kp y then
          (PMF.pi (fun _ : Fin n ↦ q) y).toReal * (iidBernoulliScore q b y) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun kp _ ↦
          ite_eq_right_iff.mpr fun ⟨hmin, hext⟩ ↦ False.elim (hex ⟨kp.1.1,
            Nat.le_of_lt_succ kp.1.isLt, by
              have hpre : (fun i : Fin kp.1.1 ↦
                  y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩) = kp.2 := funext hext
              rw [hpre]; exact hmin.1⟩)
      rw [hzero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith [hmul_le]

end KolmogorovMaximal

/-! ### Proposition 1 and Lemma 1 (`lemmimp`, `main.tex:154-160`, `334-363`) -/

section FeedbackTypicality

variable {X Y : Type*}

/-- **Proposition 1 (`main.tex:334-363`, eq. `\eqref{eq:bound}`)**: for `a' ≠ a`, `n > 0`, and
`μ > 0`, `P(|S_n(h*, a, b)| > n μ) ≤ 1 / (4 n μ^2)` for `h* = optimalStrategy W a a' b μ n`. -/
theorem prop1_optimalStrategy_exceed_le [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {a a' : X} (ha' : a' ≠ a) (b : Y)
    {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ) :
    feedbackExceedProb W a b μ (optimalStrategy W a a' b μ n) ≤
      1 / (4 * (n : ℝ) * μ ^ 2) := by
  let hStar := optimalStrategy W a a' b μ n
  let π := PMF.pi (fun _ : Fin n ↦ W a)
  have ht : 0 < (n : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hn) hμ
  have hsum_h :
      feedbackExceedProb W a b μ hStar +
        (∑ y : Fin n → Y,
          if |feedbackScore W a b hStar y| ≤ (n : ℝ) * μ then
            (feedbackOutputPMF W hStar y).toReal
          else 0) = 1 := by
    rw [feedbackExceedProb_def, ← Finset.sum_add_distrib]
    calc (∑ y : Fin n → Y,
          ((if |feedbackScore W a b hStar y| > (n : ℝ) * μ then
              (feedbackOutputPMF W hStar y).toReal else 0) +
            if |feedbackScore W a b hStar y| ≤ (n : ℝ) * μ then
              (feedbackOutputPMF W hStar y).toReal else 0))
        = ∑ y : Fin n → Y, (feedbackOutputPMF W hStar y).toReal := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hgt : |feedbackScore W a b hStar y| > (n : ℝ) * μ
            · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt)),
                ite_eq_right_iff.mpr (fun hle ↦ False.elim (not_lt.mpr hle hgt)), add_zero]
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h)),
                ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (not_lt.mp hgt))), zero_add]
      _ = 1 := (feedbackOutputPMF W hStar).sum_toReal_eq_one
  have hsum_pi :
      (∑ y : Fin n → Y,
        if ∃ (k : ℕ) (hk : k ≤ n),
          (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
            (W a b).toReal)|
        then (π y).toReal else 0) +
      (∑ y : Fin n → Y,
        if ∀ (k : ℕ) (hk : k ≤ n),
          |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
            (W a b).toReal)| ≤ (n : ℝ) * μ
        then (π y).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc (∑ y : Fin n → Y,
          ((if ∃ (k : ℕ) (hk : k ≤ n),
              (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                (W a b).toReal)| then (π y).toReal else 0) +
            if ∀ (k : ℕ) (hk : k ≤ n),
              |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                (W a b).toReal)| ≤ (n : ℝ) * μ then (π y).toReal else 0))
        = ∑ y : Fin n → Y, (π y).toReal := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hex : ∃ (k : ℕ) (hk : k ≤ n),
                (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                  (W a b).toReal)|
            · have hnot_all : ¬ ∀ (k : ℕ) (hk : k ≤ n),
                  |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                    (W a b).toReal)| ≤ (n : ℝ) * μ := by push Not; exact hex
              have h1 : (if ∃ (k : ℕ) (hk : k ≤ n),
                  (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0)
                    - (W a b).toReal)| then (π y).toReal else 0) = (π y).toReal :=
                ite_eq_left_iff.mpr fun h ↦ False.elim (h hex)
              have h2 : (if ∀ (k : ℕ) (hk : k ≤ n),
                  |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                    (W a b).toReal)| ≤ (n : ℝ) * μ then (π y).toReal else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_all h)
              rw [h1, h2, add_zero]
            · have hall : ∀ (k : ℕ) (hk : k ≤ n),
                  |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                    (W a b).toReal)| ≤ (n : ℝ) * μ := by push Not at hex; exact hex
              have h1 : (if ∃ (k : ℕ) (hk : k ≤ n),
                  (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0)
                    - (W a b).toReal)| then (π y).toReal else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)
              have h2 : (if ∀ (k : ℕ) (hk : k ≤ n),
                  |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                    (W a b).toReal)| ≤ (n : ℝ) * μ then (π y).toReal else 0) = (π y).toReal :=
                ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)
              rw [h1, h2, zero_add]
      _ = 1 := π.sum_toReal_eq_one
  have hcomp_ge :
      (∑ y : Fin n → Y,
        if ∀ (k : ℕ) (hk : k ≤ n),
          |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
            (W a b).toReal)| ≤ (n : ℝ) * μ
        then (π y).toReal else 0) ≤
      ∑ y : Fin n → Y,
        if |feedbackScore W a b hStar y| ≤ (n : ℝ) * μ then
          (feedbackOutputPMF W hStar y).toReal
        else 0 := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hall : ∀ (k : ℕ) (hk : k ≤ n),
        |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
          (W a b).toReal)| ≤ (n : ℝ) * μ
    · obtain ⟨hall_a, hsc_eq⟩ := prefixScore_optimalStrategy_of_all_le W ha' b μ le_rfl y hall
      have hle_sc : |feedbackScore W a b hStar y| ≤ (n : ℝ) * μ := by
        rw [feedbackScore_def, hsc_eq]; exact hall n le_rfl
      have h1 : (if ∀ (k : ℕ) (hk : k ≤ n),
          |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
            (W a b).toReal)| ≤ (n : ℝ) * μ then (π y).toReal else 0) = (π y).toReal :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)
      have h2 : (if |feedbackScore W a b hStar y| ≤ (n : ℝ) * μ then
          (feedbackOutputPMF W hStar y).toReal else 0) = (feedbackOutputPMF W hStar y).toReal :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hle_sc)
      rw [h1, h2, toReal_feedbackOutputPMF_apply, PMF.pi_apply, ENNReal.toReal_prod]
      refine le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
      have hja : strategyInputs hStar y j = a := hall_a j
      rw [hja]
    · have h1 : (if ∀ (k : ℕ) (hk : k ≤ n),
          |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
            (W a b).toReal)| ≤ (n : ℝ) * μ then (π y).toReal else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)
      rw [h1]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hkolm := kolmogorov_maximal_ineq_bernoulli (W a) b (n := n) ht
  have hdiv : (n : ℝ) / (4 * ((n : ℝ) * μ) ^ 2) = 1 / (4 * (n : ℝ) * μ ^ 2) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  linarith [hsum_h, hsum_pi, hcomp_ge, hkolm, hdiv]

/-- **Lemma 1 (`\label{lemmimp}`, `main.tex:154-160`)**: for every causal feedback strategy
`h : FeedbackStrategy X Y n` (`n > 0`), `(a, b) ∈ X × Y`, and `μ > 0`,
`P(|π_{X^n Y^n}(a, b) - π_{X^n}(a) W(b|a)| > μ) ≤ 1 / (4 n μ^2)`. -/
theorem lemma1_feedback_typicality [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (a : X) (b : Y) (h : FeedbackStrategy X Y n) :
    (∑ y : Fin n → Y,
      if |jointEmpType (strategyInputs h y) y a b -
          empType (strategyInputs h y) a * (W a b).toReal| > μ then
        (feedbackOutputPMF W h y).toReal
      else 0) ≤
    1 / (4 * (n : ℝ) * μ ^ 2) := by
  have hlhs_eq :
      (∑ y : Fin n → Y,
        if |jointEmpType (strategyInputs h y) y a b -
            empType (strategyInputs h y) a * (W a b).toReal| > μ then
          (feedbackOutputPMF W h y).toReal
        else 0) =
      feedbackExceedProb W a b μ h := by
    rw [feedbackExceedProb_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have heq :
        (|jointEmpType (strategyInputs h y) y a b -
            empType (strategyInputs h y) a * (W a b).toReal| > μ) ↔
        (|feedbackScore W a b h y| > (n : ℝ) * μ) := by
      rw [feedbackScore_eq_empType_sub W hn a b h y, abs_mul,
        abs_of_pos (a := (n : ℝ)) (Nat.cast_pos.mpr hn), gt_iff_lt, gt_iff_lt,
        mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hn)]
    by_cases hgt : |feedbackScore W a b h y| > (n : ℝ) * μ
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (heq.mpr hgt))),
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hgt))]
    · rw [ite_eq_right_iff.mpr (fun hpos ↦ False.elim (hgt (heq.mp hpos))),
        ite_eq_right_iff.mpr (fun hpos ↦ False.elim (hgt hpos))]
  rw [hlhs_eq]
  by_cases hex : ∃ a' : X, a' ≠ a
  · obtain ⟨a', ha'⟩ := hex
    exact (optimalStrategy_maximizes_feedbackExceedProb W a a' ha' b μ n h).trans
      (prop1_optimalStrategy_exceed_le W ha' b hn hμ)
  · push Not at hex
    have ht : 0 < (n : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hn) hμ
    have hle_pi :
        feedbackExceedProb W a b μ h ≤
          ∑ y : Fin n → Y,
            if ∃ (k : ℕ) (hk : k ≤ n),
              (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
                (W a b).toReal)|
            then (PMF.pi (fun _ : Fin n ↦ W a) y).toReal else 0 := by
      rw [feedbackExceedProb_def]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hgt : |feedbackScore W a b h y| > (n : ℝ) * μ
      · have hsc : feedbackScore W a b h y =
            ∑ i : Fin n, ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal) := by
          rw [feedbackScore_eq_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [hex (strategyInputs h y i)]
        have hex_k : ∃ (k : ℕ) (hk : k ≤ n),
            (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
              (W a b).toReal)| := ⟨n, le_rfl, by simpa [hsc] using hgt⟩
        have h1 : (if |feedbackScore W a b h y| > (n : ℝ) * μ then
            (feedbackOutputPMF W h y).toReal else 0) = (feedbackOutputPMF W h y).toReal :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hgt)
        have h2 : (if ∃ (k : ℕ) (hk : k ≤ n),
            (n : ℝ) * μ < |∑ i : Fin k, ((if y ⟨i.1, i.2.trans_le hk⟩ = b then (1 : ℝ) else 0) -
              (W a b).toReal)| then (PMF.pi (fun _ : Fin n ↦ W a) y).toReal else 0) =
            (PMF.pi (fun _ : Fin n ↦ W a) y).toReal :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hex_k)
        rw [h1, h2, toReal_feedbackOutputPMF_apply, PMF.pi_apply, ENNReal.toReal_prod]
        exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ by rw [hex (strategyInputs h y i)])
      · rw [ite_eq_right_iff.mpr (fun hpos ↦ False.elim (hgt hpos))]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hdiv : (n : ℝ) / (4 * ((n : ℝ) * μ) ^ 2) = 1 / (4 * (n : ℝ) * μ ^ 2) := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp
    exact hle_pi.trans ((kolmogorov_maximal_ineq_bernoulli (W a) b (n := n) ht).trans_eq hdiv)

end FeedbackTypicality

/-! ### 3-variable SDMC type concentration (`eq:b`, `main.tex:501-505`) -/

section SDMCTypicality

/-- **3-variable SDMC type concentration (`eq:b`, `main.tex:501-505`)**: for any ISAC feedback
code `C`, message `m : Fin M`, blocklength `n > 0`, `μ > 0`, and triple `(a, b, c) ∈ X × Y × S`,
`P(|π_{X^n Y^n S^n}(a, b, c) - π_{X^n}(a) P_S(c) P_{Y|XS}(b|a,c)| > μ | M = m) ≤ 1 / (4 n μ^2)`. -/
theorem sdmc_triple_type_concentrate {X Y S : Type*} [Fintype S] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) {n M : ℕ} (hn : 0 < n)
    (C : ISACCode X Y S n M) (m : Fin M) {μ : ℝ} (hμ : 0 < μ) (a : X) (b : Y) (c : S) :
    (∑ sy : (Fin n → S) × (Fin n → Y),
      if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
          empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ then
        (isacCondPMF pS W C m sy).toReal
      else 0) ≤
    1 / (4 * (n : ℝ) * μ ^ 2) := by
  let e : (Fin n → S × Y) ≃ (Fin n → S) × (Fin n → Y) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      invFun := fun sy i ↦ (sy.1 i, sy.2 i)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let Waug := augSDMCChannel pS W
  let hLift := liftFeedbackStrategy (S := S) (C.encoder m)
  rw [← e.sum_comp]
  have hrew : ∀ w : Fin n → S × Y,
      (if |tripleEmpType (isacInputSeq C m (e w).2) (e w).2 (e w).1 a b c -
          empType (isacInputSeq C m (e w).2) a * (pS c).toReal * (W c a b).toReal| > μ then
        (isacCondPMF pS W C m (e w)).toReal
      else 0) =
      if |jointEmpType (strategyInputs hLift w) w a (c, b) -
          empType (strategyInputs hLift w) a * (Waug a (c, b)).toReal| > μ then
        (feedbackOutputPMF Waug hLift w).toReal
      else 0 := fun w ↦ by
    have hinp : strategyInputs hLift w = isacInputSeq C m (e w).2 :=
      strategyInputs_liftFeedbackStrategy (C.encoder m) w
    have htriple :
        tripleEmpType (isacInputSeq C m (e w).2) (e w).2 (e w).1 a b c =
          jointEmpType (strategyInputs hLift w) w a (c, b) := by
      rw [tripleEmpType_eq_div_sum_ite, jointEmpType_eq_div_sum_ite, hinp]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : (isacInputSeq C m (e w).2 i = a ∧ (e w).2 i = b ∧ (e w).1 i = c) ↔
          (isacInputSeq C m (e w).2 i = a ∧ w i = (c, b)) :=
        ⟨fun ⟨hx, hy, hs⟩ ↦ ⟨hx, Prod.ext hs hy⟩,
          fun ⟨hx, hw⟩ ↦ ⟨hx, congrArg Prod.snd hw, congrArg Prod.fst hw⟩⟩
      by_cases h1 : isacInputSeq C m (e w).2 i = a ∧ (e w).2 i = b ∧ (e w).1 i = c
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1]
    have hlaw : (Waug a (c, b)).toReal = (pS c).toReal * (W c a b).toReal := by
      change (augSDMCChannel pS W a (c, b)).toReal = _
      rw [augSDMCChannel_apply, ENNReal.toReal_mul]
    have hpmf : (isacCondPMF pS W C m (e w)).toReal = (feedbackOutputPMF Waug hLift w).toReal := by
      rw [toReal_isacCondPMF_apply, toReal_feedbackOutputPMF_apply, PMF.pi_apply,
        ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change _ = (augSDMCChannel pS W (strategyInputs hLift w i) (w i)).toReal
      rw [hinp, augSDMCChannel_apply, ENNReal.toReal_mul]; rfl
    rw [htriple, hinp, hlaw, mul_assoc, hpmf]
  simp_rw [hrew]
  exact lemma1_feedback_typicality Waug hn hμ a (c, b) hLift

/-- **Source discrepancy counterexample (`main.tex:501-505`, eq. `\eqref{eq:b}`)**: replacing
`P_S(c) P_{Y|XS}(b|a,c)` in `\eqref{eq:b}` by the state-averaged product
`P_{Y|X}(b|a) P_S(c)` (`marginalStateChannel`) fails when `X = Y = S = Bool`,
`P_S(true) = 2/5`, `W(y|x,s) = 1{y = s}`, `n = 1`, `μ = 4/5`, and `(a, b, c) = (true, true, true)`,
where the exceedance probability equals `2/5 > 25/64 = 1 / (4 n μ^2)`. -/
theorem eqb_literal_counterexample :
    let pS : PMF Bool :=
      PMF.ofFintype (fun s : Bool ↦ ENNReal.ofReal (if s then 2 / 5 else 3 / 5))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true,
            ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (0 : ℝ) ≤ 3 / 5)]
          norm_num)
    let W : Bool → DiscreteChannel Bool Bool := fun s _ ↦ PMF.pure s
    let C : ISACCode Bool Bool Bool 1 1 :=
      { encoder := fun _ _ _ ↦ true
        decoder := fun _ ↦ 0
        estimator := fun _ _ _ ↦ true }
    (1 : ℝ) / (4 * (1 : ℝ) * (4 / 5 : ℝ) ^ 2) <
      ∑ sy : (Fin 1 → Bool) × (Fin 1 → Bool),
        if |tripleEmpType (isacInputSeq C 0 sy.2) sy.2 sy.1 true true true -
            empType (isacInputSeq C 0 sy.2) true *
              (marginalStateChannel pS W true true).toReal * (pS true).toReal| >
            (4 / 5 : ℝ) then
          (isacCondPMF pS W C 0 sy).toReal
        else 0 := by
  intro pS W C
  have hpS_true : (pS true).toReal = 2 / 5 := by
    change (ENNReal.ofReal (if true then (2 : ℝ) / 5 else 3 / 5)).toReal = 2 / 5
    simp only [↓reduceIte, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  have hpS_false : (pS false).toReal = 3 / 5 := by
    change (ENNReal.ofReal (if false then (2 : ℝ) / 5 else 3 / 5)).toReal = 3 / 5
    simp only [Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  have hmarg : (marginalStateChannel pS W true true).toReal = 2 / 5 := by
    rw [marginalStateChannel_apply_fintype, Fintype.sum_bool,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top (pS.apply_ne_top true) ((W true true).apply_ne_top true))
        (ENNReal.mul_ne_top (pS.apply_ne_top false) ((W false true).apply_ne_top true)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hpS_true, hpS_false]
    have hw1 : (W true true true).toReal = 1 := by simp [W]
    have hw0 : (W false true true).toReal = 0 := by simp [W]
    rw [hw1, hw0]; norm_num
  let e : Bool × Bool ≃ (Fin 1 → Bool) × (Fin 1 → Bool) :=
    { toFun := fun sb ↦ (fun _ ↦ sb.1, fun _ ↦ sb.2)
      invFun := fun sy ↦ (sy.1 0, sy.2 0)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨s, y⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (funext fun i ↦ by fin_cases i; rfl) }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ s y : Bool,
      (if |tripleEmpType (isacInputSeq C 0 (e (s, y)).2) (e (s, y)).2 (e (s, y)).1 true true true -
          empType (isacInputSeq C 0 (e (s, y)).2) true *
            (marginalStateChannel pS W true true).toReal * (pS true).toReal| >
          (4 / 5 : ℝ) then
        (isacCondPMF pS W C 0 (e (s, y))).toReal
      else 0) =
      if s = true ∧ y = true then (2 / 5 : ℝ) else 0 := fun s y ↦ by
    have hemp1 : empType (isacInputSeq C 0 (e (s, y)).2) true = 1 := by
      rw [empType_eq_div_sum_ite, Fin.sum_univ_one]
      have hx : isacInputSeq C 0 (e (s, y)).2 0 = true := rfl
      simp [hx]
    have htriple :
        tripleEmpType (isacInputSeq C 0 (e (s, y)).2) (e (s, y)).2 (e (s, y)).1 true true true =
          if s = true ∧ y = true then (1 : ℝ) else 0 := by
      rw [tripleEmpType_eq_div_sum_ite, Fin.sum_univ_one]
      have hx : isacInputSeq C 0 (e (s, y)).2 0 = true := rfl
      have hs0 : (e (s, y)).1 0 = s := rfl
      have hy0 : (e (s, y)).2 0 = y := rfl
      rw [hx, hs0, hy0]
      cases s <;> cases y <;> simp
    have hcond :
        (isacCondPMF pS W C 0 (e (s, y))).toReal =
          if s = true ∧ y = true then (2 / 5 : ℝ)
          else if s = false ∧ y = false then (3 / 5 : ℝ) else 0 := by
      rw [toReal_isacCondPMF_apply, PMF.pi_apply, Fin.prod_univ_one, Fin.prod_univ_one]
      have hs0 : (e (s, y)).1 0 = s := rfl
      have hy0 : (e (s, y)).2 0 = y := rfl
      have hx : isacInputSeq C 0 (e (s, y)).2 0 = true := rfl
      rw [hs0, hy0, hx]
      cases s <;> cases y <;>
        simp only [W, hpS_true, hpS_false, PMF.pure_apply, Bool.true_eq_false,
          Bool.false_eq_true, ↓reduceIte, and_self, and_false, false_and,
          ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero]
    rw [hemp1, htriple, hmarg, hpS_true, hcond]
    by_cases hsy : s = true ∧ y = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsy)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsy)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsy))]
      have hgt : |(1 : ℝ) - 1 * (2 / 5) * (2 / 5)| > 4 / 5 := by norm_num
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsy h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hsy h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hsy h))]
      have hle : ¬ |(0 : ℝ) - 1 * (2 / 5) * (2 / 5)| > 4 / 5 := by norm_num
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hle h)
  simp_rw [hterm, Fintype.sum_bool]
  norm_num

end SDMCTypicality

end Papers.arxiv_2507_16384

end
