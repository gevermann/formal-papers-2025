module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06028.SaddlePointExistence

import Mathlib.Data.Finset.Order

/-!
# Impartial Culture: Subset Probabilities, Saddle Point, and Cumulants (`arXiv:2505.06028`)

General characteristic-series evaluation and complement-equilibrium helpers for General Independent
Cultures together with exact combinatorial subset probabilities, the Condorcet log saddle point
$\bm{\tau} = \bm{0}$, the cumulant Hessian $\mathcal{H}_K(\bm{0}) = \frac{1}{6}(I + \frac{1}{2}J)$,
and the vanishing third central cumulant tensor and cubic Taylor form for Impartial Culture from
Section 5.2 and Appendix C.1 of Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, and
Vlady Ravelomanana, *Probability of a Condorcet Winner for Large Electorates: An Analytic
Combinatorics Approach* (`arXiv:2505.06028v1`).

## Main declarations

- `complementThreshold_condorcetThreshold`,
  `Culture.evalReal_charSeries_expVec_eq_sum_subset`,
  `Culture.evalReal_charSeries_eq_sum_ranking`,
  `Culture.tsum_boltzmannProb_charSeries_mul_eq_sum_subset`,
  `Culture.tsum_boltzmannProb_charSeries_zero_mul_eq_sum_ranking`,
  `Culture.cumulantGrad_eq_condorcetThreshold_of_subsetProb_mul_exp_eq_compl`: general GIC
  characteristic-series evaluations and the subset-complement equilibrium criterion for the
  Condorcet log saddle point.
- `card_adversariesAbove_eq_val_targetCand`, `card_filter_targetCand_eq`,
  `card_filter_adversariesAbove_eq_of_card_eq`, `card_filter_adversariesAbove_eq`,
  `impartialCulture_subsetProb_eq`: subset probability formula
  $p_{\mathcal{X}} = |\mathcal{X}|!(m - 1 - |\mathcal{X}|)! / m!$ under Impartial Culture.
- `impartialCulture_cumulantGrad_zero`, `impartialCulture_isLogSaddlePoint_zero`,
  `impartialCulture_logSaddlePoint`, `impartialCulture_saddlePoint`,
  `impartialCulture_cumulantHessian_zero_apply`, `impartialCulture_cumulantHessian_zero_eq`,
  `impartialCulture_cumulantThirdMoment_zero`, `impartialCulture_cumulantCubicPoly_zero`:
  Condorcet log saddle point $\bm{\tau} = \bm{0}$, cumulant Hessian
  $\mathcal{H}_K(\bm{0}) = \frac{1}{6}(I + \frac{1}{2}J)$, and vanishing third central cumulants
  under Impartial Culture.

## Source correspondence

- `arxiv.tex`:
  - Section 5.2 (`\label{sec_impartial_culture}`, Theorem `\label{th_impartial_culture}`, Equation
    `\label{eq:mHKIC}`, lines 1110–1140): `impartialCulture_logSaddlePoint`,
    `impartialCulture_cumulantHessian_zero_eq`.
  - Appendix C.1 (`\label{sec_constants_IC}`, lines 4568–4654):
    `impartialCulture_subsetProb_eq`, `impartialCulture_cumulantGrad_zero`,
    `impartialCulture_cumulantHessian_zero_apply`, `impartialCulture_cumulantThirdMoment_zero`,
    `impartialCulture_cumulantCubicPoly_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open MvPowerSeries

/-! ### 1. General Characteristic-Series Evaluations and Equilibrium Criterion for Cultures -/

/-- The complement threshold $\bm{1} - \bm{\alpha}$ of the Condorcet threshold $\bm{1}/2$ equals
$\bm{1}/2$. -/
@[simp]
theorem complementThreshold_condorcetThreshold (m : ℕ) :
    complementThreshold (condorcetThreshold m) = condorcetThreshold m := by
  ext j
  simp only [complementThreshold_apply, condorcetThreshold_apply]
  norm_num

namespace Culture

/-- Any multi-index in the support of `C.charPoly` is of the form `indicatorExponents X` for a
subset $X \subseteq \mathcal{A}$. -/
theorem mem_image_indicatorExponents_of_coeff_charPoly_ne_zero {m : ℕ} [NeZero m]
    (C : Culture m) {n : Fin (m - 1) →₀ ℕ} (hn : C.charPoly.coeff n ≠ 0) :
    n ∈ (Finset.univ : Finset (Finset (Fin (m - 1)))).image indicatorExponents := by
  rw [charPoly_def, MvPolynomial.coeff_sum] at hn
  obtain ⟨X, _, hX⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [MvPolynomial.coeff_monomial] at hX
  split_ifs at hX with hEq
  · exact Finset.mem_image.mpr ⟨X, Finset.mem_univ X, hEq⟩
  · exact False.elim (hX rfl)

/-- For any multi-index $n$ outside the image of `indicatorExponents`, the coefficient of $n$ in
`C.charSeries` vanishes. -/
theorem coeff_charSeries_eq_zero_of_notMem_image_indicatorExponents {m : ℕ} [NeZero m]
    (C : Culture m) {n : Fin (m - 1) →₀ ℕ}
    (hn : n ∉ (Finset.univ : Finset (Finset (Fin (m - 1)))).image indicatorExponents) :
    MvPowerSeries.coeff n C.charSeries = 0 := by
  rw [charSeries_def, MvPolynomial.coeff_coe]
  by_contra hne
  exact hn (C.mem_image_indicatorExponents_of_coeff_charPoly_ne_zero hne)

/-- For any multi-index $n$ outside the image of `indicatorExponents`, the Boltzmann probability of
`C.charSeries` at $n$ vanishes. -/
theorem boltzmannProb_charSeries_eq_zero_of_notMem_image_indicatorExponents {m : ℕ} [NeZero m]
    (C : Culture m) (t : Fin (m - 1) → ℝ) {n : Fin (m - 1) →₀ ℕ}
    (hn : n ∉ (Finset.univ : Finset (Finset (Fin (m - 1)))).image indicatorExponents) :
    C.charSeries.boltzmannProb t n = 0 := by
  rw [boltzmannProb_def, boltzmannWeight_def,
    C.coeff_charSeries_eq_zero_of_notMem_image_indicatorExponents hn, zero_mul, zero_div]

/-- The Boltzmann weight of `C.charSeries` at `indicatorExponents X` equals
$p_X \exp(\sum_{j \in X} t_j)$. -/
theorem boltzmannWeight_charSeries_indicatorExponents {m : ℕ} [NeZero m]
    (C : Culture m) (t : Fin (m - 1) → ℝ) (X : Finset (Fin (m - 1))) :
    C.charSeries.boltzmannWeight t (indicatorExponents X) =
      C.subsetProb X * Real.exp (∑ j ∈ X, t j) := by
  rw [boltzmannWeight_def, charSeries_def, MvPolynomial.coeff_coe,
    C.coeff_charPoly_indicatorExponents]
  congr 2
  simp [indicatorExponents_apply]

/-- Real evaluation of `C.charSeries` at `Real.expVec t` as a sum over subsets of adversaries. -/
theorem evalReal_charSeries_expVec_eq_sum_subset {m : ℕ} [NeZero m]
    (C : Culture m) (t : Fin (m - 1) → ℝ) :
    C.charSeries.evalReal (Real.expVec t) =
      ∑ X : Finset (Fin (m - 1)), C.subsetProb X * Real.exp (∑ j ∈ X, t j) := by
  rw [C.evalReal_charSeries_eq_sum_subsetProb, Real.expVec_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Real.exp_sum]

/-- Real evaluation of `C.charSeries` at $x \in \mathbb{R}^{m-1}$ as a sum over all rankings
$r \in S_m$. -/
theorem evalReal_charSeries_eq_sum_ranking {m : ℕ} [NeZero m]
    (C : Culture m) (x : Fin (m - 1) → ℝ) :
    C.charSeries.evalReal x =
      ∑ r : Equiv.Perm (Fin m), C.prob r * ∏ j ∈ adversariesAbove r, x j := by
  rw [C.evalReal_charSeries_eq_sum_subsetProb]
  simp only [subsetProb_def, Finset.sum_mul]
  have hcongr :
      (∑ X : Finset (Fin (m - 1)),
        ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X),
          C.prob r * ∏ j ∈ X, x j) =
      ∑ X : Finset (Fin (m - 1)),
        ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X),
          C.prob r * ∏ j ∈ adversariesAbove r, x j := by
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hcongr, Finset.sum_fiberwise Finset.univ adversariesAbove]

/-- Evaluating `C.charSeries` at `Real.expVec 0 = 1` yields $1$. -/
theorem evalReal_charSeries_expVec_zero {m : ℕ} [NeZero m] (C : Culture m) :
    C.charSeries.evalReal (Real.expVec 0) = 1 := by
  rw [charSeries_def, evalReal_coe_mvPolynomial, Real.expVec_zero, C.eval_one_charPoly]

/-- Any series expectation against `C.charSeries.boltzmannProb t` reduces to a normalized sum of
exponentially tilted subset weights over subsets $X \subseteq \mathcal{A}$. -/
theorem tsum_boltzmannProb_charSeries_mul_eq_sum_subset {m : ℕ} [NeZero m]
    (C : Culture m) (t : Fin (m - 1) → ℝ) (f : (Fin (m - 1) →₀ ℕ) → ℝ) :
    (∑' n : Fin (m - 1) →₀ ℕ, C.charSeries.boltzmannProb t n * f n) =
      ∑ X : Finset (Fin (m - 1)),
        (C.subsetProb X * Real.exp (∑ j ∈ X, t j) /
          C.charSeries.evalReal (Real.expVec t)) * f (indicatorExponents X) := by
  rw [tsum_eq_sum (s := (Finset.univ : Finset (Finset (Fin (m - 1)))).image indicatorExponents)]
  · rw [Finset.sum_image (fun X _ Y _ hXY ↦ indicatorExponents_inj.mp hXY)]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [boltzmannProb_def, C.boltzmannWeight_charSeries_indicatorExponents]
  · intro n hn
    rw [C.boltzmannProb_charSeries_eq_zero_of_notMem_image_indicatorExponents t hn, zero_mul]

/-- Any series expectation against `C.charSeries.boltzmannProb 0` reduces to a finite expectation
over rankings $r \in S_m$. -/
theorem tsum_boltzmannProb_charSeries_zero_mul_eq_sum_ranking {m : ℕ} [NeZero m]
    (C : Culture m) (f : (Fin (m - 1) →₀ ℕ) → ℝ) :
    (∑' n : Fin (m - 1) →₀ ℕ, C.charSeries.boltzmannProb 0 n * f n) =
      ∑ r : Equiv.Perm (Fin m), C.prob r * f (indicatorExponents (adversariesAbove r)) := by
  rw [C.tsum_boltzmannProb_charSeries_mul_eq_sum_subset 0 f, C.evalReal_charSeries_expVec_zero]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Real.exp_zero, mul_one, div_one,
    subsetProb_def, Finset.sum_mul]
  have hcongr :
      (∑ X : Finset (Fin (m - 1)),
        ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X),
          C.prob r * f (indicatorExponents X)) =
      ∑ X : Finset (Fin (m - 1)),
        ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X),
          C.prob r * f (indicatorExponents (adversariesAbove r)) := by
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hcongr, Finset.sum_fiberwise Finset.univ adversariesAbove]

/-- General equilibrium criterion for the Condorcet log saddle point: if the tilted subset weights
$p_X \exp(\sum_{j \in X} \tau_j)$ are invariant under complementation
$X \mapsto \mathcal{A} \setminus X$, then $\nabla K(\bm{\tau}) = \bm{1}/2$. -/
theorem cumulantGrad_eq_condorcetThreshold_of_subsetProb_mul_exp_eq_compl {m : ℕ} [NeZero m]
    (C : Culture m) (τ : Fin (m - 1) → ℝ)
    (heq : ∀ X : Finset (Fin (m - 1)),
      C.subsetProb X * Real.exp (∑ j ∈ X, τ j) =
        C.subsetProb (Finset.univ \ X) * Real.exp (∑ j ∈ Finset.univ \ X, τ j)) :
    C.cumulantGrad τ = condorcetThreshold m := by
  ext j
  rw [Culture.cumulantGrad_apply, MvPowerSeries.cumulantGrad_apply, condorcetThreshold_apply,
    C.tsum_boltzmannProb_charSeries_mul_eq_sum_subset]
  set Z : ℝ := C.charSeries.evalReal (Real.expVec τ)
  have hZ_pos : 0 < Z := C.evalReal_expVec_charSeries_pos τ
  set w : Finset (Fin (m - 1)) → ℝ := fun X ↦ C.subsetProb X * Real.exp (∑ i ∈ X, τ i)
  have hZ_eq : ∑ X : Finset (Fin (m - 1)), w X = Z :=
    (C.evalReal_charSeries_expVec_eq_sum_subset τ).symm
  let hcompl_equiv : Finset (Fin (m - 1)) ≃ Finset (Fin (m - 1)) :=
    { toFun := fun X ↦ Finset.univ \ X
      invFun := fun X ↦ Finset.univ \ X
      left_inv := fun X ↦ by ext i; simp
      right_inv := fun X ↦ by ext i; simp }
  have hsum_compl :
      (∑ X : Finset (Fin (m - 1)), (w X / Z) * (indicatorExponents X j : ℝ)) =
        ∑ X : Finset (Fin (m - 1)),
          (w X / Z) * (if j ∈ X then (0 : ℝ) else 1) := by
    rw [← Equiv.sum_comp hcompl_equiv]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    dsimp [hcompl_equiv]
    have hw_compl : w (Finset.univ \ X) = w X := (heq X).symm
    rw [hw_compl, indicatorExponents_apply]
    by_cases hj : j ∈ X <;> simp [hj]
  have hdouble :
      2 * (∑ X : Finset (Fin (m - 1)), (w X / Z) * (indicatorExponents X j : ℝ)) = 1 := by
    have hadd :
        2 * (∑ X : Finset (Fin (m - 1)), (w X / Z) * (indicatorExponents X j : ℝ)) =
          (∑ X : Finset (Fin (m - 1)), (w X / Z) * (indicatorExponents X j : ℝ)) +
            ∑ X : Finset (Fin (m - 1)), (w X / Z) * (if j ∈ X then (0 : ℝ) else 1) := by
      linarith [hsum_compl]
    rw [hadd, ← Finset.sum_add_distrib]
    have hunit :
        (∑ X : Finset (Fin (m - 1)),
          ((w X / Z) * (indicatorExponents X j : ℝ) +
            (w X / Z) * (if j ∈ X then (0 : ℝ) else 1))) =
          (∑ X : Finset (Fin (m - 1)), w X) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [indicatorExponents_apply]
      by_cases hj : j ∈ X <;> simp [hj]
    rw [hunit, hZ_eq, div_self hZ_pos.ne']
  linarith

end Culture

export Culture (mem_image_indicatorExponents_of_coeff_charPoly_ne_zero
  coeff_charSeries_eq_zero_of_notMem_image_indicatorExponents
  boltzmannProb_charSeries_eq_zero_of_notMem_image_indicatorExponents
  boltzmannWeight_charSeries_indicatorExponents evalReal_charSeries_expVec_eq_sum_subset
  evalReal_charSeries_eq_sum_ranking evalReal_charSeries_expVec_zero
  tsum_boltzmannProb_charSeries_mul_eq_sum_subset
  tsum_boltzmannProb_charSeries_zero_mul_eq_sum_ranking
  cumulantGrad_eq_condorcetThreshold_of_subsetProb_mul_exp_eq_compl)

/-! ### 2. Impartial Culture: Subset Probabilities, Saddle Point, Hessian, and Third Cumulant -/

/-- For every ranking $r \in S_m$, the map $j \mapsto r(\mathrm{adversaryCand}(j))$ is a bijection
from `adversariesAbove r` onto `Finset.Iio (r (targetCand m))`, so the number of adversaries
ranked above target candidate $m$ equals the $0$-indexed rank position of candidate $m$. -/
theorem card_adversariesAbove_eq_val_targetCand {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    (adversariesAbove r).card = (r (targetCand m)).1 := by
  rw [← Fin.card_Iio (r (targetCand m))]
  refine Finset.card_bij (fun j _ ↦ r (adversaryCand j)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Iio, ← prefersAdversary_iff, ← mem_adversariesAbove_iff]
    exact hj
  · intro j₁ _ j₂ _ h
    exact adversaryCand_injective (r.injective h)
  · intro y hy
    rw [Finset.mem_Iio] at hy
    let c : Fin m := r.symm y
    have hrc : r c = y := r.apply_symm_apply y
    have hc_ne : c ≠ targetCand m := by
      intro hEq
      rw [← hEq, hrc] at hy
      exact lt_irrefl y hy
    have hc_lt : c.1 < m - 1 := by
      have hne_val : c.1 ≠ m - 1 := fun hval ↦
        hc_ne (Fin.ext (hval.trans (val_targetCand m).symm))
      omega
    let j : Fin (m - 1) := ⟨c.1, hc_lt⟩
    have hj_eq : adversaryCand j = c := Fin.ext (val_adversaryCand j)
    refine ⟨j, ?_, by rw [hj_eq, hrc]⟩
    rw [mem_adversariesAbove_iff, prefersAdversary_iff, hj_eq, hrc]
    exact hy

/-- Left multiplication by `Equiv.swap p₁ p₂` bijects rankings placing `targetCand m` at $p_1$
with rankings placing `targetCand m` at $p_2$. -/
private theorem card_filter_targetCand_eq_eq {m : ℕ} [NeZero m] (p₁ p₂ : Fin m) :
    (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = p₁)).card =
      (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = p₂)).card := by
  refine Finset.card_bij (fun r _ ↦ Equiv.swap p₁ p₂ * r) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change Equiv.swap p₁ p₂ (r (targetCand m)) = p₂
    rw [hr.2, Equiv.swap_apply_left]
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨Equiv.swap p₁ p₂ * r, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change Equiv.swap p₁ p₂ (r (targetCand m)) = p₁
      rw [hr.2, Equiv.swap_apply_right]
    · ext c
      simp

/-- For every rank position $p \in \mathrm{Fin}\, m$, there are exactly $(m - 1)!$ rankings
$r \in S_m$ placing target candidate $m$ at rank $p$. -/
theorem card_filter_targetCand_eq {m : ℕ} [NeZero m] (p : Fin m) :
    (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = p)).card =
      Nat.factorial (m - 1) := by
  have hsum :
      (∑ q : Fin m,
        (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = q)).card) =
        Nat.factorial m := by
    simp_rw [Finset.card_eq_sum_ones]
    rw [Finset.sum_fiberwise Finset.univ (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m))]
    simp [Fintype.card_perm, Fintype.card_fin]
  have hconst :
      (∑ q : Fin m,
        (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = q)).card) =
        m * (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = p)).card := by
    have hcongr :
        (∑ q : Fin m,
          (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = q)).card) =
        ∑ _q : Fin m,
          (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = p)).card :=
      Finset.sum_congr rfl fun q _ ↦ card_filter_targetCand_eq_eq q p
    rw [hcongr, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hm_pos : 0 < m := NeZero.pos m
  have hfac : m * Nat.factorial (m - 1) = Nat.factorial m :=
    Nat.mul_factorial_pred (NeZero.ne m)
  exact Nat.eq_of_mul_eq_mul_left hm_pos (hconst.symm.trans (hsum.trans hfac.symm))

/-- If $a \in X$ and $b \notin X$, right multiplication by
`Equiv.swap (adversaryCand a) (adversaryCand b)` bijects rankings with `adversariesAbove r = X`
onto rankings with `adversariesAbove r = insert b (X.erase a)`. -/
private theorem card_filter_adversariesAbove_swap {m : ℕ} [NeZero m]
    {X : Finset (Fin (m - 1))} {a b : Fin (m - 1)} (ha : a ∈ X) (hb : b ∉ X) :
    (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = X)).card =
      (Finset.univ.filter
        (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = insert b (X.erase a))).card := by
  let τ : Equiv.Perm (Fin m) := Equiv.swap (adversaryCand a) (adversaryCand b)
  have hτ_target : τ (targetCand m) = targetCand m :=
    Equiv.swap_apply_of_ne_of_ne (adversaryCand_ne_targetCand a).symm
      (adversaryCand_ne_targetCand b).symm
  have hτ_adv : ∀ j : Fin (m - 1),
      τ (adversaryCand j) = adversaryCand (Equiv.swap a b j) := by
    intro j
    by_cases hja : j = a
    · subst j
      simp [τ]
    · by_cases hjb : j = b
      · subst j
        simp [τ]
      · have hja' : adversaryCand j ≠ adversaryCand a :=
          fun h ↦ hja (adversaryCand_injective h)
        have hjb' : adversaryCand j ≠ adversaryCand b :=
          fun h ↦ hjb (adversaryCand_injective h)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hja hjb,
          Equiv.swap_apply_of_ne_of_ne hja' hjb']
  have hadv_mul : ∀ r : Equiv.Perm (Fin m),
      adversariesAbove (r * τ) =
        Finset.univ.filter (fun j ↦ Equiv.swap a b j ∈ adversariesAbove r) := by
    intro r
    ext j
    simp only [mem_adversariesAbove_iff, prefersAdversary_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply, hτ_adv, hτ_target]
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  have hfilter_X :
      Finset.univ.filter (fun j : Fin (m - 1) ↦ Equiv.swap a b j ∈ X) =
        insert b (X.erase a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hja : j = a
    · subst j
      simp [hb, hab]
    · by_cases hjb : j = b
      · subst j
        simp [ha]
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb, hja, hjb]
  have hfilter_Y :
      Finset.univ.filter (fun j : Fin (m - 1) ↦ Equiv.swap a b j ∈ insert b (X.erase a)) = X := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hja : j = a
    · subst j
      simp [ha]
    · by_cases hjb : j = b
      · subst j
        simp [hb, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb, hja, hjb]
  refine Finset.card_bij (fun r _ ↦ r * τ) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hadv_mul, hr.2, hfilter_X]
  · intro r₁ _ r₂ _ h
    exact mul_right_cancel h
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨r * τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hadv_mul, hr.2, hfilter_Y]
    · ext c
      simp [τ]

/-- Any two adversary subsets $X, Y \subseteq \mathcal{A}$ of equal cardinality are realized as
`adversariesAbove r` by the same number of rankings $r \in S_m$. -/
theorem card_filter_adversariesAbove_eq_of_card_eq {m : ℕ} [NeZero m]
    {X Y : Finset (Fin (m - 1))} (hcard : X.card = Y.card) :
    (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = X)).card =
      (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = Y)).card := by
  suffices h : ∀ d : ℕ, ∀ X Y : Finset (Fin (m - 1)),
      X.card = Y.card → (X \ Y).card = d →
      (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = X)).card =
        (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = Y)).card from
    h (X \ Y).card X Y hcard rfl
  intro d
  induction d with
  | zero =>
    intro X Y hXY hd
    have hsub : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    have hEq : X = Y := Finset.eq_of_subset_of_card_le hsub hXY.ge
    rw [hEq]
  | succ d ih =>
    intro X Y hXY hd
    have hposX : 0 < (X \ Y).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hposX
    rw [Finset.mem_sdiff] at ha
    have hcard_sdiff : (Y \ X).card = (X \ Y).card := by
      have h1 := Finset.card_sdiff_add_card_inter X Y
      have h2 := Finset.card_sdiff_add_card_inter Y X
      rw [Finset.inter_comm Y X] at h2
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Y \ X).card)
    rw [Finset.mem_sdiff] at hb
    let X' : Finset (Fin (m - 1)) := insert b (X.erase a)
    have hb_not_erase : b ∉ X.erase a := fun h ↦ hb.2 (Finset.mem_of_mem_erase h)
    have hX'_card : X'.card = Y.card := by
      rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem ha.1,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha.1⟩), hXY]
    have hX'_sdiff : X' \ Y = (X \ Y).erase a := by
      ext j
      simp only [X', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hja, hjX⟩, hjY⟩
        · exact False.elim (hjY hb.1)
        · exact ⟨hja, hjX, hjY⟩
      · rintro ⟨hja, hjX, hjY⟩
        exact ⟨Or.inr ⟨hja, hjX⟩, hjY⟩
    have hX'_d : (X' \ Y).card = d := by
      rw [hX'_sdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), hd]
      rfl
    rw [card_filter_adversariesAbove_swap ha.1 hb.2, ih X' Y hX'_card hX'_d]

/-- The number of rankings $r \in S_m$ placing exactly the subset of adversaries
$X \subseteq \mathcal{A}$ above target candidate $m$ equals $|X|!(m - 1 - |X|)!$. -/
theorem card_filter_adversariesAbove_eq {m : ℕ} [NeZero m] (X : Finset (Fin (m - 1))) :
    (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = X)).card =
      Nat.factorial X.card * Nat.factorial (m - 1 - X.card) := by
  have hk_le : X.card ≤ m - 1 := by
    simpa using Finset.card_le_univ X
  have hk_lt : X.card < m := by
    have hm_pos : 0 < m := NeZero.pos m
    omega
  let p : Fin m := ⟨X.card, hk_lt⟩
  have hfiber_sum :
      (∑ Y ∈ Finset.powersetCard X.card (Finset.univ : Finset (Fin (m - 1))),
        (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = Y)).card) =
        (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ r (targetCand m) = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ, exists_eq_right', Fin.ext_iff, p]
      exact ⟨fun h ↦ (card_adversariesAbove_eq_val_targetCand r).symm.trans h,
        fun h ↦ (card_adversariesAbove_eq_val_targetCand r).trans h⟩
    · intro Y₁ _ Y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      exact fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hconst_sum :
      (∑ Y ∈ Finset.powersetCard X.card (Finset.univ : Finset (Fin (m - 1))),
        (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = Y)).card) =
        ((m - 1).choose X.card) *
          (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = X)).card := by
    have hcongr :
        (∑ Y ∈ Finset.powersetCard X.card (Finset.univ : Finset (Fin (m - 1))),
          (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = Y)).card) =
        ∑ _Y ∈ Finset.powersetCard X.card (Finset.univ : Finset (Fin (m - 1))),
          (Finset.univ.filter (fun r : Equiv.Perm (Fin m) ↦ adversariesAbove r = X)).card := by
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      rw [Finset.mem_powersetCard] at hY
      exact card_filter_adversariesAbove_eq_of_card_eq hY.2
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
  rw [hconst_sum, card_filter_targetCand_eq p] at hfiber_sum
  have hchoose_pos : 0 < (m - 1).choose X.card := Nat.choose_pos hk_le
  have hfac_id :
      (m - 1).choose X.card * (Nat.factorial X.card * Nat.factorial (m - 1 - X.card)) =
        Nat.factorial (m - 1) := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hk_le
  exact Nat.eq_of_mul_eq_mul_left hchoose_pos (hfiber_sum.trans hfac_id.symm)

/-- Under Impartial Culture on $m \ge 1$ candidates, the subset probability $p_{\mathcal{X}}$
depends only on $|\mathcal{X}|$ and equals
$|\mathcal{X}|!(m - 1 - |\mathcal{X}|)! / m!$. -/
theorem impartialCulture_subsetProb_eq (m : ℕ) [NeZero m] (X : Finset (Fin (m - 1))) :
    (impartialCulture m).subsetProb X =
      (Nat.factorial X.card * Nat.factorial (m - 1 - X.card) : ℝ) / (Nat.factorial m : ℝ) := by
  rw [subsetProb_def]
  simp only [impartialCulture_prob, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [card_filter_adversariesAbove_eq X]
  push_cast
  rfl

/-- Centered pairwise indicator $([j \succ_r m] - 1/2) \in \{-1/2, +1/2\}$ for adversary $j$ in
ranking $r$. -/
private noncomputable def centeredPrefInd {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) : ℝ :=
  (if prefersAdversary r j then (1 : ℝ) else 0) - (1 / 2 : ℝ)

private theorem centeredPrefInd_eq_indicatorExponents_sub {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    ((indicatorExponents (adversariesAbove r) j : ℕ) : ℝ) - (1 / 2 : ℝ) =
      centeredPrefInd r j := by
  simp only [centeredPrefInd, indicatorExponents_apply, mem_adversariesAbove_iff]
  split_ifs <;> norm_num

/-- Left multiplication by the rank-reversing permutation `Fin.revPerm` negates `prefersAdversary`
for every adversary $j$. -/
theorem prefersAdversary_revPerm_mul_iff {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    prefersAdversary (Fin.revPerm * r) j ↔ ¬ prefersAdversary r j := by
  rw [prefersAdversary_iff, prefersAdversary_iff]
  change Fin.rev (r (adversaryCand j)) < Fin.rev (r (targetCand m)) ↔ _
  rw [Fin.rev_lt_rev]
  have hne : r (adversaryCand j) ≠ r (targetCand m) :=
    fun h ↦ adversaryCand_ne_targetCand j (r.injective h)
  omega

private theorem centeredPrefInd_revPerm_mul {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    centeredPrefInd (Fin.revPerm * r) j = -centeredPrefInd r j := by
  simp only [centeredPrefInd, prefersAdversary_revPerm_mul_iff]
  split_ifs <;> norm_num

private theorem centeredPrefInd_mul_self {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    centeredPrefInd r j * centeredPrefInd r j = (1 / 4 : ℝ) := by
  dsimp [centeredPrefInd]
  split_ifs <;> norm_num

private theorem sum_centeredPrefInd_eq_zero {m : ℕ} [NeZero m] (j : Fin (m - 1)) :
    (∑ r : Equiv.Perm (Fin m), centeredPrefInd r j) = 0 := by
  have hrev :
      (∑ r : Equiv.Perm (Fin m), centeredPrefInd r j) =
        ∑ r : Equiv.Perm (Fin m), centeredPrefInd (Fin.revPerm * r) j :=
    (Equiv.sum_comp (Equiv.mulLeft Fin.revPerm) (fun r ↦ centeredPrefInd r j)).symm
  simp only [centeredPrefInd_revPerm_mul, Finset.sum_neg_distrib] at hrev
  linarith

/-- Under Impartial Culture, the cumulant gradient at $\bm{0}$ equals the Condorcet threshold
$\bm{1}/2$. -/
theorem impartialCulture_cumulantGrad_zero (m : ℕ) [NeZero m] :
    (impartialCulture m).cumulantGrad 0 = condorcetThreshold m := by
  ext j
  rw [Culture.cumulantGrad_apply, MvPowerSeries.cumulantGrad_apply, condorcetThreshold_apply,
    (impartialCulture m).tsum_boltzmannProb_charSeries_zero_mul_eq_sum_ranking]
  simp only [impartialCulture_prob, ← Finset.mul_sum]
  have hsum :
      (∑ r : Equiv.Perm (Fin m), ((indicatorExponents (adversariesAbove r) j : ℕ) : ℝ)) =
        (∑ r : Equiv.Perm (Fin m), centeredPrefInd r j) +
          ∑ _r : Equiv.Perm (Fin m), (1 / 2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← centeredPrefInd_eq_indicatorExponents_sub]
    ring
  rw [hsum, sum_centeredPrefInd_eq_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

/-- Under Impartial Culture, $\bm{\tau} = \bm{0}$ satisfies `IsLogSaddlePoint` for
`condorcetThreshold m`. -/
theorem impartialCulture_isLogSaddlePoint_zero (m : ℕ) [NeZero m] :
    (impartialCulture m).IsLogSaddlePoint (condorcetThreshold m) 0 := by
  rw [isLogSaddlePoint_iff, complementThreshold_condorcetThreshold]
  exact impartialCulture_cumulantGrad_zero m

/-- Under Impartial Culture, the logarithmic saddle point for `condorcetThreshold m` is $\bm{0}$. -/
@[simp]
theorem impartialCulture_logSaddlePoint (m : ℕ) [NeZero m] :
    (impartialCulture m).logSaddlePoint (condorcetThreshold m) = 0 :=
  ((impartialCulture m).eq_logSaddlePoint_of_isLogSaddlePoint
    (impartialCulture_isLogSaddlePoint_zero m)).symm

/-- Under Impartial Culture, the multiplicative saddle point for `condorcetThreshold m` is the
all-ones vector $\bm{1}$. -/
@[simp]
theorem impartialCulture_saddlePoint (m : ℕ) [NeZero m] :
    (impartialCulture m).saddlePoint (condorcetThreshold m) = fun _ ↦ 1 := by
  rw [saddlePoint_def, impartialCulture_logSaddlePoint, Real.expVec_zero]

private theorem three_cycle_centered_sum {m : ℕ} {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((if x < z then (1 : ℝ) else 0) - 1 / 2) * ((if y < z then (1 : ℝ) else 0) - 1 / 2) +
      ((if y < x then (1 : ℝ) else 0) - 1 / 2) * ((if z < x then (1 : ℝ) else 0) - 1 / 2) +
      ((if z < y then (1 : ℝ) else 0) - 1 / 2) * ((if x < y then (1 : ℝ) else 0) - 1 / 2) =
      (1 / 4 : ℝ) := by
  have hxy' : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
  have hxz' : x.1 ≠ z.1 := Fin.val_ne_of_ne hxz
  have hyz' : y.1 ≠ z.1 := Fin.val_ne_of_ne hyz
  simp only [← Fin.val_fin_lt]
  split_ifs
  all_goals first | (exfalso; omega) | norm_num

/-- Entrywise formula for the cumulant Hessian of Impartial Culture at $\bm{\tau} = \bm{0}$:
$\mathcal{H}_K(\bm{0})_{j,k} = 1/4$ if $j = k$ and $1/12$ if $j \neq k$. -/
theorem impartialCulture_cumulantHessian_zero_apply (m : ℕ) [NeZero m]
    (j k : Fin (m - 1)) :
    (impartialCulture m).cumulantHessian 0 j k =
      if j = k then (1 / 4 : ℝ) else (1 / 12 : ℝ) := by
  rw [Culture.cumulantHessian_apply, MvPowerSeries.cumulantHessian_apply,
    ← Culture.cumulantGrad_apply, ← Culture.cumulantGrad_apply,
    impartialCulture_cumulantGrad_zero]
  simp only [condorcetThreshold_apply]
  have htsum :=
    (impartialCulture m).tsum_boltzmannProb_charSeries_zero_mul_eq_sum_ranking
      (fun n ↦ ((n j : ℝ) - 1 / 2) * ((n k : ℝ) - 1 / 2))
  simp only [mul_assoc] at htsum ⊢
  rw [htsum]
  simp_rw [centeredPrefInd_eq_indicatorExponents_sub, impartialCulture_prob, ← Finset.mul_sum]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, centeredPrefInd_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hfac]
  · simp only [hjk, ↓reduceIte]
    let a : Fin m := adversaryCand j
    let b : Fin m := adversaryCand k
    let c : Fin m := targetCand m
    have hab : a ≠ b := fun h ↦ hjk (adversaryCand_injective h)
    have hac : a ≠ c := adversaryCand_ne_targetCand j
    have hbc : b ≠ c := adversaryCand_ne_targetCand k
    let σ : Equiv.Perm (Fin m) := Equiv.swap a b * Equiv.swap b c
    have hσ_a : σ a = b := by
      change Equiv.swap a b (Equiv.swap b c a) = b
      rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    have hσ_b : σ b = c := by
      change Equiv.swap a b (Equiv.swap b c b) = c
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    have hσ_c : σ c = a := by
      change Equiv.swap a b (Equiv.swap b c c) = a
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    have hσ2_a : (σ * σ) a = c := by
      change σ (σ a) = c
      rw [hσ_a, hσ_b]
    have hσ2_b : (σ * σ) b = a := by
      change σ (σ b) = a
      rw [hσ_b, hσ_c]
    have hσ2_c : (σ * σ) c = b := by
      change σ (σ c) = b
      rw [hσ_c, hσ_a]
    let f : Equiv.Perm (Fin m) → ℝ := fun r ↦ centeredPrefInd r j * centeredPrefInd r k
    have h1 : (∑ r : Equiv.Perm (Fin m), f (r * σ)) = ∑ r : Equiv.Perm (Fin m), f r :=
      Equiv.sum_comp (Equiv.mulRight σ) f
    have h2 : (∑ r : Equiv.Perm (Fin m), f (r * (σ * σ))) = ∑ r : Equiv.Perm (Fin m), f r :=
      Equiv.sum_comp (Equiv.mulRight (σ * σ)) f
    have hpoint : ∀ r : Equiv.Perm (Fin m),
        f r + f (r * σ) + f (r * (σ * σ)) = (1 / 4 : ℝ) := by
      intro r
      dsimp [f, centeredPrefInd]
      simp only [prefersAdversary_iff, Equiv.Perm.coe_mul, Function.comp_apply]
      change ((if r a < r c then (1 : ℝ) else 0) - 1 / 2) *
          ((if r b < r c then (1 : ℝ) else 0) - 1 / 2) +
        ((if r (σ a) < r (σ c) then (1 : ℝ) else 0) - 1 / 2) *
          ((if r (σ b) < r (σ c) then (1 : ℝ) else 0) - 1 / 2) +
        ((if r ((σ * σ) a) < r ((σ * σ) c) then (1 : ℝ) else 0) - 1 / 2) *
          ((if r ((σ * σ) b) < r ((σ * σ) c) then (1 : ℝ) else 0) - 1 / 2) = 1 / 4
      rw [hσ_a, hσ_b, hσ_c, hσ2_a, hσ2_b, hσ2_c]
      exact three_cycle_centered_sum
        (fun h ↦ hab (r.injective h))
        (fun h ↦ hac (r.injective h))
        (fun h ↦ hbc (r.injective h))
    have h3sum :
        3 * (∑ r : Equiv.Perm (Fin m), f r) =
          ∑ _r : Equiv.Perm (Fin m), (1 / 4 : ℝ) := by
      have hadd :
          3 * (∑ r : Equiv.Perm (Fin m), f r) =
            (∑ r : Equiv.Perm (Fin m), f r) +
              (∑ r : Equiv.Perm (Fin m), f (r * σ)) +
              (∑ r : Equiv.Perm (Fin m), f (r * (σ * σ))) := by
        linarith [h1, h2]
      rw [hadd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ hpoint r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at h3sum
    have hsum_val :
        (∑ r : Equiv.Perm (Fin m), f r) = (Nat.factorial m : ℝ) * (1 / 12 : ℝ) := by
      linarith
    change 1 / (Nat.factorial m : ℝ) * (∑ r : Equiv.Perm (Fin m), f r) = 1 / 12
    rw [hsum_val]
    field_simp [hfac]

/-- Matrix form of the cumulant Hessian of Impartial Culture at $\bm{\tau} = \bm{0}$:
$\mathcal{H}_K(\bm{0}) = \frac{1}{6}(I + \frac{1}{2}J)$. -/
theorem impartialCulture_cumulantHessian_zero_eq (m : ℕ) [NeZero m] :
    (impartialCulture m).cumulantHessian 0 =
      (1 / 6 : ℝ) • (1 + (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  ext j k
  rw [impartialCulture_cumulantHessian_zero_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul]
  split_ifs <;> norm_num

/-- Under Impartial Culture, every component of the third central cumulant tensor at
$\bm{\tau} = \bm{0}$ vanishes. -/
theorem impartialCulture_cumulantThirdMoment_zero (m : ℕ) [NeZero m]
    (j k l : Fin (m - 1)) :
    (impartialCulture m).charSeries.cumulantThirdMoment 0 j k l = 0 := by
  rw [cumulantThirdMoment_def, ← Culture.cumulantGrad_apply, ← Culture.cumulantGrad_apply,
    ← Culture.cumulantGrad_apply, impartialCulture_cumulantGrad_zero]
  simp only [condorcetThreshold_apply]
  have htsum :=
    (impartialCulture m).tsum_boltzmannProb_charSeries_zero_mul_eq_sum_ranking
      (fun n ↦ ((n j : ℝ) - 1 / 2) * ((n k : ℝ) - 1 / 2) * ((n l : ℝ) - 1 / 2))
  have hassoc :
      (∑' n : Fin (m - 1) →₀ ℕ,
        (impartialCulture m).charSeries.boltzmannProb 0 n * ((n j : ℝ) - 1 / 2) *
          ((n k : ℝ) - 1 / 2) * ((n l : ℝ) - 1 / 2)) =
      ∑' n : Fin (m - 1) →₀ ℕ,
        (impartialCulture m).charSeries.boltzmannProb 0 n *
          (((n j : ℝ) - 1 / 2) * ((n k : ℝ) - 1 / 2) * ((n l : ℝ) - 1 / 2)) := by
    refine tsum_congr fun n ↦ by ring
  rw [hassoc, htsum]
  simp_rw [centeredPrefInd_eq_indicatorExponents_sub, impartialCulture_prob, ← Finset.mul_sum]
  let g : Equiv.Perm (Fin m) → ℝ :=
    fun r ↦ centeredPrefInd r j * centeredPrefInd r k * centeredPrefInd r l
  have hrev :
      (∑ r : Equiv.Perm (Fin m), g r) =
        ∑ r : Equiv.Perm (Fin m), g (Fin.revPerm * r) :=
    (Equiv.sum_comp (Equiv.mulLeft Fin.revPerm) g).symm
  have hneg :
      (∑ r : Equiv.Perm (Fin m), g (Fin.revPerm * r)) =
        -∑ r : Equiv.Perm (Fin m), g r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [g]
    rw [centeredPrefInd_revPerm_mul, centeredPrefInd_revPerm_mul, centeredPrefInd_revPerm_mul]
    ring
  have hzero : (∑ r : Equiv.Perm (Fin m), g r) = 0 := by linarith
  change (1 / 6 : ℝ) * (1 / (Nat.factorial m : ℝ) * ∑ r : Equiv.Perm (Fin m), g r) = 0
  rw [hzero, mul_zero, mul_zero]

/-- Under Impartial Culture, the homogeneous cubic Taylor polynomial $\phi_3(\bm{t})$ of the
cumulant generating function at $\bm{\tau} = \bm{0}$ vanishes identically. -/
theorem impartialCulture_cumulantCubicPoly_zero (m : ℕ) [NeZero m]
    (t : Fin (m - 1) → ℝ) :
    (impartialCulture m).charSeries.cumulantCubicPoly 0 t = 0 := by
  simp [cumulantCubicPoly_def, impartialCulture_cumulantThirdMoment_zero]

end Papers.arxiv_2505_06028

end
