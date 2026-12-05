module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16929.Defs
public import Papers.arxiv_2504_16929.Kernels
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Variational Bounds, Uniform Debiasing, and Neighbor Propagation for I-Con

1. **Barber–Agakov Mutual Information Bound** (`supplment/variational_methods.tex`, L1–15):
   `discreteMI` bridged to `InformationTheory.mutualInfo` (`toReal_mutualInfo_eq`), exact
   Barber–Agakov identity, and uniform-marginal cross-entropy bound with equality iff `q = pCond`.
2. **Variational Bayes and ELBO as I-Con** (`supplment/variational_methods.tex`, L17–32):
   pointwise ELBO decomposition, discrete Variational Bayes as `x`-independent I-Con, and
   measure-theoretic counterpart via `iconMeasureLoss_const_right_eq`.
3. **Uniform Debiasing** (`sections/3-methods.tex`, §3.3.2): label-smoothing cross-entropy
   decomposition and entropy growth via `InformationTheory.add_mul_pmfShannonEntropyReal_le_mix`.
4. **Neighbor Propagation** (`sections/3-methods.tex`, §3.3.3): row-stochasticity of `P ^ t` by
   induction, `walkSmoothKernel`, monotone `reachSet P k i ⊆ reachSet P (k + 1) i`, and
   `reachUniformKernel`.

## Source correspondence

`supplment/variational_methods.tex` and `sections/3-methods.tex` (§§3.3.2–3.3.3) of
`arXiv:2504.16929v1`.

## Formalization Notes

None. Note that `supplment/variational_methods.tex` derives the `log N - H(p(x|y), q(x|y))`
bound under uniform sampling over a finite set; in the two-type formalization over `X × Y`,
uniform marginals on both `X` and `Y` are stated explicitly.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2504_16929

section MarginalsAndDiscreteMI
variable {X Y : Type*}

/-- Left marginal `∑ y, pXY x y` of a finite joint weight table `pXY : X → Y → ℝ`. -/
def marginalLeft [Fintype Y] (pXY : X → Y → ℝ) (x : X) : ℝ := ∑ y : Y, pXY x y
lemma marginalLeft_def [Fintype Y] (pXY : X → Y → ℝ) :
    marginalLeft pXY = fun x ↦ ∑ y : Y, pXY x y := by rfl
@[simp, grind =] lemma marginalLeft_apply [Fintype Y] (pXY : X → Y → ℝ) (x : X) :
    marginalLeft pXY x = ∑ y : Y, pXY x y := by rfl
lemma marginalLeft_nonneg [Fintype Y] {pXY : X → Y → ℝ} (hp : ∀ x y, 0 ≤ pXY x y) (x : X) :
    0 ≤ marginalLeft pXY x := Finset.sum_nonneg fun y _ ↦ hp x y
lemma marginalLeft_pos_of_pos [Fintype Y] [Nonempty Y] {pXY : X → Y → ℝ}
    (hp : ∀ x y, 0 < pXY x y) (x : X) : 0 < marginalLeft pXY x :=
  Finset.sum_pos (fun y _ ↦ hp x y) Finset.univ_nonempty
lemma sum_marginalLeft [Fintype X] [Fintype Y] (pXY : X → Y → ℝ) :
    ∑ x : X, marginalLeft pXY x = ∑ x : X, ∑ y : Y, pXY x y := by rfl

/-- Right marginal `∑ x, pXY x y` of a finite joint weight table `pXY : X → Y → ℝ`. -/
def marginalRight [Fintype X] (pXY : X → Y → ℝ) (y : Y) : ℝ := ∑ x : X, pXY x y
lemma marginalRight_def [Fintype X] (pXY : X → Y → ℝ) :
    marginalRight pXY = fun y ↦ ∑ x : X, pXY x y := by rfl
@[simp, grind =] lemma marginalRight_apply [Fintype X] (pXY : X → Y → ℝ) (y : Y) :
    marginalRight pXY y = ∑ x : X, pXY x y := by rfl

/-- Conditional distribution `p(x | y) = pXY x y / marginalRight pXY y`. -/
noncomputable def condGivenRight [Fintype X] (pXY : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  pXY x y / marginalRight pXY y
lemma condGivenRight_def [Fintype X] (pXY : X → Y → ℝ) :
    condGivenRight pXY = fun y x ↦ pXY x y / marginalRight pXY y := by rfl
@[simp, grind =] lemma condGivenRight_apply [Fintype X] (pXY : X → Y → ℝ) (y : Y) (x : X) :
    condGivenRight pXY y x = pXY x y / marginalRight pXY y := by rfl
/-- Row-stochasticity of `condGivenRight pXY` when `marginalRight pXY > 0`. -/
theorem isRowStochasticCond_condGivenRight [Fintype X] {pXY : X → Y → ℝ}
    (hp : ∀ x y, 0 ≤ pXY x y) (hpY : ∀ y, 0 < marginalRight pXY y) :
    IsRowStochasticCond (condGivenRight pXY) :=
  (isRowStochasticCond_iff _).mpr ⟨fun y x ↦ div_nonneg (hp x y) (hpY y).le, fun y ↦ by
    simp only [condGivenRight_apply, ← Finset.sum_div, ← marginalRight_apply,
      div_self (hpY y).ne']⟩

/-- Conditional distribution `p(y | x) = pXY x y / marginalLeft pXY x`. -/
noncomputable def condGivenLeft [Fintype Y] (pXY : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  pXY x y / marginalLeft pXY x
lemma condGivenLeft_def [Fintype Y] (pXY : X → Y → ℝ) :
    condGivenLeft pXY = fun x y ↦ pXY x y / marginalLeft pXY x := by rfl
@[simp, grind =] lemma condGivenLeft_apply [Fintype Y] (pXY : X → Y → ℝ) (x : X) (y : Y) :
    condGivenLeft pXY x y = pXY x y / marginalLeft pXY x := by rfl
/-- Row-stochasticity of `condGivenLeft pXY` when `marginalLeft pXY > 0`. -/
theorem isRowStochasticCond_condGivenLeft [Fintype Y] {pXY : X → Y → ℝ}
    (hp : ∀ x y, 0 ≤ pXY x y) (hpX : ∀ x, 0 < marginalLeft pXY x) :
    IsRowStochasticCond (condGivenLeft pXY) :=
  (isRowStochasticCond_iff _).mpr ⟨fun x y ↦ div_nonneg (hp x y) (hpX x).le, fun x ↦ by
    simp only [condGivenLeft_apply, ← Finset.sum_div, ← marginalLeft_apply,
      div_self (hpX x).ne']⟩

/-- Discrete mutual information `∑ x, ∑ y, pXY x y * log (pXY x y / (pX x * pY y))`. -/
noncomputable def discreteMI [Fintype X] [Fintype Y] (pXY : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, pXY x y * Real.log (pXY x y / (marginalLeft pXY x * marginalRight pXY y))
lemma discreteMI_def [Fintype X] [Fintype Y] (pXY : X → Y → ℝ) :
    discreteMI pXY = ∑ x : X, ∑ y : Y,
      pXY x y * Real.log (pXY x y / (marginalLeft pXY x * marginalRight pXY y)) := by rfl

/-- Joint `PMF (X × Y)` associated with a nonnegative joint probability table `pXY`. -/
noncomputable def jointPMF [Fintype X] [Fintype Y] {pXY : X → Y → ℝ}
    (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1) : PMF (X × Y) :=
  PMF.ofFintype (fun z : X × Y ↦ ENNReal.ofReal (pXY z.1 z.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp_nn z.1 z.2), Fintype.sum_prod_type, hp_sum,
      ENNReal.ofReal_one])
@[simp, grind =] lemma jointPMF_apply [Fintype X] [Fintype Y] {pXY : X → Y → ℝ}
    (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1) (z : X × Y) :
    jointPMF hp_nn hp_sum z = ENNReal.ofReal (pXY z.1 z.2) := by rfl

/-- Exact bridge between `discreteMI pXY` and measure-theoretic `InformationTheory.mutualInfo`. -/
theorem discreteMI_eq_toReal_mutualInfo [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {pXY : X → Y → ℝ} (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1) :
    discreteMI pXY = (InformationTheory.mutualInfo (jointPMF hp_nn hp_sum).toMeasure).toReal := by
  have hsing : ∀ x y, (jointPMF hp_nn hp_sum).toMeasure.real {(x, y)} = pXY x y := fun x y ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ (x, y) (measurableSet_singleton _),
      jointPMF_apply, ENNReal.toReal_ofReal (hp_nn x y)]
  have hfst_r : ∀ x, (jointPMF hp_nn hp_sum).toMeasure.fst.real {x} = marginalLeft pXY x :=
    fun x ↦ by
      have hpre : Prod.fst ⁻¹' ({x} : Set X) =
          (({x} ×ˢ Finset.univ : Finset (X × Y)) : Set (X × Y)) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
        ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun y _ ↦ hsing x y
  have hsnd_r : ∀ y, (jointPMF hp_nn hp_sum).toMeasure.snd.real {y} = marginalRight pXY y :=
    fun y ↦ by
      have hpre : Prod.snd ⁻¹' ({y} : Set Y) =
          ((Finset.univ ×ˢ {y} : Finset (X × Y)) : Set (X × Y)) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hpre,
        ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun x _ ↦ hsing x y
  rw [InformationTheory.toReal_mutualInfo_eq, InformationTheory.shannonEntropyReal_def,
    InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def,
    Fintype.sum_prod_type]
  simp_rw [hfst_r, hsnd_r, hsing, Real.negMulLog]
  have hfst : (∑ x : X, -(marginalLeft pXY x) * Real.log (marginalLeft pXY x)) =
      ∑ x : X, ∑ y : Y, -(pXY x y * Real.log (marginalLeft pXY x)) := Finset.sum_congr rfl
    fun x _ ↦ by rw [marginalLeft_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hsnd : (∑ y : Y, -(marginalRight pXY y) * Real.log (marginalRight pXY y)) =
      ∑ x : X, ∑ y : Y, -(pXY x y * Real.log (marginalRight pXY y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [marginalRight_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hfst, hsnd, discreteMI_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy0 : pXY x y = 0
  · simp [hxy0]
  · have hxy_pos : 0 < pXY x y := lt_of_le_of_ne (hp_nn x y) (Ne.symm hxy0)
    have hx_pos : 0 < marginalLeft pXY x := lt_of_lt_of_le hxy_pos <|
      Finset.single_le_sum (fun y' _ ↦ hp_nn x y') (Finset.mem_univ y)
    have hy_pos : 0 < marginalRight pXY y := lt_of_lt_of_le hxy_pos <|
      Finset.single_le_sum (fun x' _ ↦ hp_nn x' y) (Finset.mem_univ x)
    rw [Real.log_div hxy_pos.ne' (mul_pos hx_pos hy_pos).ne', Real.log_mul hx_pos.ne' hy_pos.ne']
    ring

/-- Discrete mutual information of any finite joint probability table is nonnegative. -/
theorem discreteMI_nonneg [Fintype X] [Fintype Y] {pXY : X → Y → ℝ}
    (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1) :
    0 ≤ discreteMI pXY := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [discreteMI_eq_toReal_mutualInfo hp_nn hp_sum]; exact ENNReal.toReal_nonneg

end MarginalsAndDiscreteMI

section BarberAgakov
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Exact Barber–Agakov mutual information identity**:
`I(X; Y) = E_{p(x,y)}[log(q(x|y) / p(x))] + E_{p(y)}[D_KL(p(·|y) ‖ q(·|y))]`. -/
theorem barberAgakov_identity {pXY : X → Y → ℝ} (hp_nn : ∀ x y, 0 ≤ pXY x y)
    (hpX_pos : ∀ x, 0 < marginalLeft pXY x) (hpY_pos : ∀ y, 0 < marginalRight pXY y)
    {q : Y → X → ℝ} (hq_pos : ∀ y x, 0 < q y x) :
    discreteMI pXY = (∑ x : X, ∑ y : Y, pXY x y * Real.log (q y x / marginalLeft pXY x)) +
      ∑ y : Y, marginalRight pXY y *
        InformationTheory.discreteKLDiv (condGivenRight pXY y) (q y) := by
  simp_rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y x ↦ marginalRight pXY y *
      (condGivenRight pXY y x * Real.log (condGivenRight pXY y x / q y x))),
    discreteMI_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy0 : pXY x y = 0
  · simp [condGivenRight_apply, hxy0]
  · have hxy_pos : 0 < pXY x y := lt_of_le_of_ne (hp_nn x y) (Ne.symm hxy0)
    have hcond_pos : 0 < condGivenRight pXY y x := div_pos hxy_pos (hpY_pos y)
    have hmul : marginalRight pXY y * condGivenRight pXY y x = pXY x y := by
      rw [condGivenRight_apply, mul_div_cancel₀ _ (hpY_pos y).ne']
    rw [← mul_assoc, hmul, ← mul_add, ← Real.log_mul
      (div_pos (hq_pos y x) (hpX_pos x)).ne' (div_pos hcond_pos (hq_pos y x)).ne',
      condGivenRight_apply]
    congr 2; field_simp [(hpX_pos x).ne', (hpY_pos y).ne', (hq_pos y x).ne']

/-- Exact uniform-marginal Barber–Agakov decomposition:
`I(X; Y) = (log |X| - H_avg(p(·|y), q(·|y))) + L_avg(p(·|y) ‖ q(·|y))`. -/
theorem barberAgakov_uniform_eq [Nonempty X] [Nonempty Y] {pXY : X → Y → ℝ}
    (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1)
    (hpX_unif : ∀ x, marginalLeft pXY x = (Fintype.card X : ℝ)⁻¹)
    (hpY_unif : ∀ y, marginalRight pXY y = (Fintype.card Y : ℝ)⁻¹)
    {q : Y → X → ℝ} (hq_pos : ∀ y x, 0 < q y x) :
    discreteMI pXY =
      (Real.log (Fintype.card X) - iconAvgCrossEntropy (condGivenRight pXY) q) +
        iconAvgLoss (condGivenRight pXY) q := by
  have hpX_pos : ∀ x, 0 < marginalLeft pXY x := fun x ↦ by
    rw [hpX_unif x]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hpY_pos : ∀ y, 0 < marginalRight pXY y := fun y ↦ by
    rw [hpY_unif y]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [barberAgakov_identity hp_nn hpX_pos hpY_pos hq_pos]
  have hfirst : (∑ x : X, ∑ y : Y, pXY x y * Real.log (q y x / marginalLeft pXY x)) =
      Real.log (Fintype.card X) - iconAvgCrossEntropy (condGivenRight pXY) q := by
    have hterm : ∀ x y, pXY x y * Real.log (q y x / marginalLeft pXY x) =
        pXY x y * Real.log (Fintype.card X) +
          (Fintype.card Y : ℝ)⁻¹ * (condGivenRight pXY y x * Real.log (q y x)) := fun x y ↦ by
      rw [hpX_unif x, div_inv_eq_mul, Real.log_mul (hq_pos y x).ne'
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), condGivenRight_apply, hpY_unif y]
      have hcardY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcardY]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm, iconAvgCrossEntropy_def, iconCrossEntropy_def]
    simp only [neg_mul, Finset.sum_neg_distrib]; ring
  simp_rw [hpY_unif, ← Finset.mul_sum, ← iconDiscreteLoss_def, ← iconAvgLoss_def, hfirst]

/-- **Uniform-marginal Barber–Agakov cross-entropy lower bound**:
`log |X| - H_avg(p(·|y), q(·|y)) ≤ I(X; Y)`. -/
theorem barberAgakov_uniform_lower_bound [Nonempty X] [Nonempty Y] {pXY : X → Y → ℝ}
    (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1)
    (hpX_unif : ∀ x, marginalLeft pXY x = (Fintype.card X : ℝ)⁻¹)
    (hpY_unif : ∀ y, marginalRight pXY y = (Fintype.card Y : ℝ)⁻¹)
    {q : Y → X → ℝ} (hq : IsRowStochasticCond q) (hq_pos : ∀ y x, 0 < q y x) :
    Real.log (Fintype.card X) - iconAvgCrossEntropy (condGivenRight pXY) q ≤ discreteMI pXY := by
  have hpY_pos : ∀ y, 0 < marginalRight pXY y := fun y ↦ by
    rw [hpY_unif y]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hgap := iconAvgLoss_nonneg (isRowStochasticCond_condGivenRight hp_nn hpY_pos) hq
    (fun y x hq0 ↦ absurd hq0 (hq_pos y x).ne')
  linarith [barberAgakov_uniform_eq hp_nn hp_sum hpX_unif hpY_unif hq_pos]

/-- Equality in the uniform-marginal Barber–Agakov bound holds iff `q = condGivenRight pXY`. -/
theorem barberAgakov_uniform_eq_iff [Nonempty X] [Nonempty Y] {pXY : X → Y → ℝ}
    (hp_nn : ∀ x y, 0 ≤ pXY x y) (hp_sum : ∑ x : X, ∑ y : Y, pXY x y = 1)
    (hpX_unif : ∀ x, marginalLeft pXY x = (Fintype.card X : ℝ)⁻¹)
    (hpY_unif : ∀ y, marginalRight pXY y = (Fintype.card Y : ℝ)⁻¹)
    {q : Y → X → ℝ} (hq : IsRowStochasticCond q) (hq_pos : ∀ y x, 0 < q y x) :
    Real.log (Fintype.card X) - iconAvgCrossEntropy (condGivenRight pXY) q = discreteMI pXY ↔
      q = condGivenRight pXY := by
  have hpY_pos : ∀ y, 0 < marginalRight pXY y := fun y ↦ by
    rw [hpY_unif y]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [barberAgakov_uniform_eq hp_nn hp_sum hpX_unif hpY_unif hq_pos, eq_comm, add_eq_left,
    iconAvgLoss_def, mul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    iconDiscreteLoss_eq_zero_iff (isRowStochasticCond_condGivenRight hp_nn hpY_pos) hq
      (fun y x hq0 ↦ absurd hq0 (hq_pos y x).ne'), eq_comm]

end BarberAgakov

section VariationalBayes
variable {ι γ : Type*}

/-- Zero characterization of `InformationTheory.discreteKLDiv` on the probability simplex. -/
theorem discreteKLDiv_eq_zero_iff [Fintype γ] {p q : γ → ℝ}
    (hp₀ : ∀ z, 0 ≤ p z) (hq₀ : ∀ z, 0 ≤ q z) (hp₁ : ∑ z : γ, p z = 1) (hq₁ : ∑ z : γ, q z = 1)
    (hsupp : ∀ z, q z = 0 → p z = 0) : InformationTheory.discreteKLDiv p q = 0 ↔ p = q := by
  let p' : Unit → γ → ℝ := fun _ z ↦ p z; let q' : Unit → γ → ℝ := fun _ z ↦ q z
  have hp' : IsRowStochasticCond p' := (isRowStochasticCond_iff p').mpr ⟨fun _ ↦ hp₀, fun _ ↦ hp₁⟩
  have hq' : IsRowStochasticCond q' := (isRowStochasticCond_iff q').mpr ⟨fun _ ↦ hq₀, fun _ ↦ hq₁⟩
  have hloss : iconDiscreteLoss p' q' = InformationTheory.discreteKLDiv p q := by
    rw [iconDiscreteLoss_def]; simp [p', q']
  rw [← hloss, iconDiscreteLoss_eq_zero_iff hp' hq' (fun _ z hz ↦ hsupp z hz)]
  exact ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩

/-- Evidence Lower Bound (ELBO) at `x`: `∑ z, q z * log (pXZ x z) - ∑ z, q z * log (q z)`. -/
noncomputable def elbo [Fintype γ] (pXZ : ι → γ → ℝ) (q : γ → ℝ) (x : ι) : ℝ :=
  ∑ z : γ, q z * Real.log (pXZ x z) - ∑ z : γ, q z * Real.log (q z)
lemma elbo_def [Fintype γ] (pXZ : ι → γ → ℝ) (q : γ → ℝ) :
    elbo pXZ q = fun x ↦ ∑ z : γ, q z * Real.log (pXZ x z) - ∑ z : γ, q z * Real.log (q z) := by
  rfl
@[simp, grind =] lemma elbo_apply [Fintype γ] (pXZ : ι → γ → ℝ) (q : γ → ℝ) (x : ι) :
    elbo pXZ q x = ∑ z : γ, q z * Real.log (pXZ x z) - ∑ z : γ, q z * Real.log (q z) := by rfl

/-- Pointwise log-evidence decomposition: `log p(x) = ELBO(q, x) + D_KL(q ‖ p(·|x))`. -/
theorem log_marginal_eq_elbo_add_klDiv [Fintype γ] [Nonempty γ] {pXZ : ι → γ → ℝ}
    (hpXZ_pos : ∀ x z, 0 < pXZ x z) {q : γ → ℝ} (hq_sum : ∑ z : γ, q z = 1) (x : ι) :
    Real.log (marginalLeft pXZ x) =
      elbo pXZ q x + InformationTheory.discreteKLDiv q (condGivenLeft pXZ x) := by
  have hpX_pos := marginalLeft_pos_of_pos hpXZ_pos x
  rw [elbo_apply, InformationTheory.discreteKLDiv_eq_sum]
  have hsum_add : (∑ z : γ, q z * Real.log (pXZ x z) - ∑ z : γ, q z * Real.log (q z)) +
      ∑ z : γ, q z * Real.log (q z / condGivenLeft pXZ x z) =
      ∑ z : γ, q z * Real.log (marginalLeft pXZ x) := by
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hqz : q z = 0
    · simp [hqz]
    · have hpost_pos : 0 < condGivenLeft pXZ x z := div_pos (hpXZ_pos x z) hpX_pos
      rw [Real.log_div hqz hpost_pos.ne', condGivenLeft_apply,
        Real.log_div (hpXZ_pos x z).ne' hpX_pos.ne']; ring
  rw [hsum_add, ← Finset.sum_mul, hq_sum, one_mul]

/-- Evidence lower bound: `ELBO(q, x) ≤ log p(x)`. -/
theorem elbo_le_log_marginal [Fintype γ] [Nonempty γ] {pXZ : ι → γ → ℝ}
    (hpXZ_pos : ∀ x z, 0 < pXZ x z) {q : γ → ℝ} (hq_nn : ∀ z, 0 ≤ q z)
    (hq_sum : ∑ z : γ, q z = 1) (x : ι) : elbo pXZ q x ≤ Real.log (marginalLeft pXZ x) := by
  have hpX_pos := marginalLeft_pos_of_pos hpXZ_pos
  have hpost := isRowStochasticCond_condGivenLeft (fun x' z ↦ (hpXZ_pos x' z).le) hpX_pos
  have hkl_nn := InformationTheory.discreteKLDiv_nonneg hq_nn (hpost.nonneg x) hq_sum
    (hpost.sum_eq x) fun z hz ↦ absurd hz (div_pos (hpXZ_pos x z) (hpX_pos x)).ne'
  linarith [log_marginal_eq_elbo_add_klDiv hpXZ_pos hq_sum x]

/-- ELBO attains `log p(x)` if and only if `q = condGivenLeft pXZ x`. -/
theorem elbo_eq_log_marginal_iff [Fintype γ] [Nonempty γ] {pXZ : ι → γ → ℝ}
    (hpXZ_pos : ∀ x z, 0 < pXZ x z) {q : γ → ℝ} (hq_nn : ∀ z, 0 ≤ q z)
    (hq_sum : ∑ z : γ, q z = 1) (x : ι) :
    elbo pXZ q x = Real.log (marginalLeft pXZ x) ↔ q = condGivenLeft pXZ x := by
  have hpX_pos := marginalLeft_pos_of_pos hpXZ_pos
  have hpost := isRowStochasticCond_condGivenLeft (fun x' z ↦ (hpXZ_pos x' z).le) hpX_pos
  rw [log_marginal_eq_elbo_add_klDiv hpXZ_pos hq_sum x, eq_comm, add_eq_left]
  exact discreteKLDiv_eq_zero_iff hq_nn (hpost.nonneg x) hq_sum (hpost.sum_eq x) fun z hz ↦
    absurd hz (div_pos (hpXZ_pos x z) (hpX_pos x)).ne'

/-- **Discrete Variational Bayes as I-Con**: when `qConst _ z := q z` is independent of `x`,
expected conditional KL decomposes as `I(X; Z) + D_KL(p(z) ‖ q(z))`. -/
theorem variationalBayes_icon_eq [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    {pXZ : ι → γ → ℝ} (hpXZ_pos : ∀ x z, 0 < pXZ x z) {q : γ → ℝ} (hq_pos : ∀ z, 0 < q z) :
    let qConst : ι → γ → ℝ := fun _ z ↦ q z
    ∑ x : ι, marginalLeft pXZ x *
        InformationTheory.discreteKLDiv (condGivenLeft pXZ x) (qConst x) =
      discreteMI pXZ + InformationTheory.discreteKLDiv (marginalRight pXZ) q := by
  intro qConst
  have hpX_pos := marginalLeft_pos_of_pos hpXZ_pos
  have hpZ_pos : ∀ z, 0 < marginalRight pXZ z := fun z ↦
    Finset.sum_pos (fun x _ ↦ hpXZ_pos x z) Finset.univ_nonempty
  simp_rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum]
  have hsplit : (∑ x : ι, ∑ z : γ, marginalLeft pXZ x *
      (condGivenLeft pXZ x z * Real.log (condGivenLeft pXZ x z / qConst x z))) =
      (∑ x : ι, ∑ z : γ, pXZ x z *
        Real.log (pXZ x z / (marginalLeft pXZ x * marginalRight pXZ z))) +
      ∑ x : ι, ∑ z : γ, pXZ x z * Real.log (marginalRight pXZ z / q z) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmul : marginalLeft pXZ x * condGivenLeft pXZ x z = pXZ x z := by
      rw [condGivenLeft_apply, mul_div_cancel₀ _ (hpX_pos x).ne']
    rw [← mul_assoc, hmul, ← mul_add]; congr 1
    rw [← Real.log_mul (div_pos (hpXZ_pos x z) (mul_pos (hpX_pos x) (hpZ_pos z))).ne'
      (div_pos (hpZ_pos z) (hq_pos z)).ne', condGivenLeft_apply]
    dsimp only [qConst]; congr 1; field_simp [(hpX_pos x).ne', (hpZ_pos z).ne', (hq_pos z).ne']
    exact (mul_div_mul_right _ _ (hpZ_pos z).ne').symm
  rw [hsplit, discreteMI_def]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul, ← marginalRight_apply]

/-- **Measure-theoretic Variational Bayes as I-Con** (`iconMeasureLoss_const_right_eq`): when the
learned kernel `Kernel.const α ν` is independent of `x`, `iconMeasureLoss` is uniquely minimized
at the prior marginal `ν = post ∘ₘ μ`. -/
theorem iconMeasureLoss_vb_const_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β] (μ : Measure α) [IsProbabilityMeasure μ]
    (post : Kernel α β) [IsMarkovKernel post] (ν : Measure β) [IsProbabilityMeasure ν]
    (hfin : InformationTheory.channelMutualInfo μ post ≠ ∞) :
    iconMeasureLoss μ post (Kernel.const α ν) = InformationTheory.channelMutualInfo μ post ↔
      ν = post ∘ₘ μ := by
  rw [iconMeasureLoss_const_right_eq μ post ν]
  nth_rw 2 [← add_zero (InformationTheory.channelMutualInfo μ post)]
  rw [ENNReal.add_right_inj hfin, InformationTheory.klDiv_eq_zero_iff, eq_comm]

/-- Discrete-to-measure Variational Bayes bridge via `iconMeasureLoss_const_right_eq`. -/
theorem iconMeasureLoss_vb_discrete_eq [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {pXZ : ι → γ → ℝ} (hpXZ_pos : ∀ x z, 0 < pXZ x z)
    (hp_sum : ∑ x : ι, ∑ z : γ, pXZ x z = 1) {q : γ → ℝ} (hq_pos : ∀ z, 0 < q z)
    (hq_sum : ∑ z : γ, q z = 1) :
    let hp_nn : ∀ x z, 0 ≤ pXZ x z := fun x z ↦ (hpXZ_pos x z).le
    let hpost := isRowStochasticCond_condGivenLeft hp_nn (marginalLeft_pos_of_pos hpXZ_pos)
    let hqConst : IsRowStochasticCond (fun (_ : ι) z ↦ q z) :=
      (isRowStochasticCond_iff _).mpr ⟨fun _ z ↦ (hq_pos z).le, fun _ ↦ hq_sum⟩
    let μ : Measure ι := (PMF.ofFintype (fun x ↦ ENNReal.ofReal (marginalLeft pXZ x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ marginalLeft_nonneg hp_nn x),
        sum_marginalLeft, hp_sum, ENNReal.ofReal_one])).toMeasure
    let postK : Kernel ι γ := Kernel.ofFunOfCountable fun x ↦ (condProbToPMF hpost x).toMeasure
    let ν : Measure γ := (condProbToPMF hqConst (Classical.arbitrary ι)).toMeasure
    InformationTheory.channelMutualInfo μ postK + InformationTheory.klDiv (postK ∘ₘ μ) ν =
      ENNReal.ofReal
        (discreteMI pXZ + InformationTheory.discreteKLDiv (marginalRight pXZ) q) := by
  intro hp_nn hpost hqConst μ postK ν
  have : IsMarkovKernel postK := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  have hloss : iconMeasureLoss μ postK (Kernel.const ι ν) =
      ENNReal.ofReal (∑ x : ι, marginalLeft pXZ x *
        InformationTheory.discreteKLDiv (condGivenLeft pXZ x) q) := by
    rw [iconMeasureLoss_def, lintegral_fintype]
    have hterm : ∀ x : ι, InformationTheory.klDiv (postK x) (Kernel.const ι ν x) * μ {x} =
        ENNReal.ofReal (marginalLeft pXZ x *
          InformationTheory.discreteKLDiv (condGivenLeft pXZ x) q) := fun x ↦ by
      have hconst_eq : (condProbToPMF hqConst x).toMeasure = ν := by
        congr 1; ext z; simp [condProbToPMF_apply]
      have hkl : InformationTheory.klDiv (postK x) (Kernel.const ι ν x) =
          ENNReal.ofReal (InformationTheory.discreteKLDiv (condGivenLeft pXZ x) q) := by
        change InformationTheory.klDiv (condProbToPMF hpost x).toMeasure ν = _
        rw [← hconst_eq]
        exact klDiv_condProbToPMF_eq_ofReal_discreteKLDiv hpost hqConst (fun _ z ↦ hq_pos z) x
      have hμ : μ {x} = ENNReal.ofReal (marginalLeft pXZ x) := by
        rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.ofFintype_apply]
      rw [hkl, hμ, mul_comm, ← ENNReal.ofReal_mul (marginalLeft_nonneg hp_nn x)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    exact fun x _ ↦ mul_nonneg (marginalLeft_nonneg hp_nn x)
      (InformationTheory.discreteKLDiv_nonneg (hpost.nonneg x) (hqConst.nonneg x)
        (hpost.sum_eq x) (hqConst.sum_eq x) (fun z hz ↦ absurd hz (hq_pos z).ne'))
  rw [← iconMeasureLoss_const_right_eq μ postK ν, hloss]
  exact congrArg ENNReal.ofReal (variationalBayes_icon_eq hpXZ_pos hq_pos)

end VariationalBayes

section UniformDebiasing
variable {ι κ : Type*}

/-- **Label-smoothing cross-entropy decomposition** for `uniformDebias p α`:
`H(p̃_α, q) = (1 - α) H(p, q) + α · |κ|⁻¹ ∑ i j, -log q(j|i)`. -/
theorem iconCrossEntropy_uniformDebias [Fintype ι] [Fintype κ] (p q : ι → κ → ℝ) (α : ℝ) :
    iconCrossEntropy (uniformDebias p α) q = (1 - α) * iconCrossEntropy p q +
      α * ((Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, -Real.log (q i j)) := by
  rw [iconCrossEntropy_def, iconCrossEntropy_def]
  have hterm : ∀ (i : ι) (j : κ), -(uniformDebias p α i j) * Real.log (q i j) =
      (1 - α) * (-(p i j) * Real.log (q i j)) +
        α * ((Fintype.card κ : ℝ)⁻¹ * -Real.log (q i j)) := fun i j ↦ by
    rw [uniformDebias_apply, div_eq_mul_inv]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Conditional entropy `iconEntropy p` equals the sum of row-wise `pmfShannonEntropyReal`. -/
theorem iconEntropy_eq_sum_pmfShannonEntropyReal [Fintype ι] [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) :
    iconEntropy p = ∑ i : ι, InformationTheory.pmfShannonEntropyReal (condProbToPMF hp i) := by
  rw [iconEntropy_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InformationTheory.pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [toReal_condProbToPMF_apply hp i j, Real.negMulLog]

/-- Each row of `uniformDebias p α` equals the convex mixture `(1 - α) p_i + α · uniform(κ)`. -/
theorem condProbToPMF_uniformDebias_eq_mix [Fintype κ] [Nonempty κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hab : Real.toNNReal (1 - α) + Real.toNNReal α = 1) (i : ι) :
    condProbToPMF (isRowStochasticCond_uniformDebias hp hα0 hα1) i =
      (condProbToPMF hp i).mix hab (PMF.uniformFintype κ) := by
  ext j
  rw [condProbToPMF_apply, uniformDebias_apply, PMF.mix_apply, condProbToPMF_apply,
    PMF.uniformFintype_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (sub_nonneg.mpr hα1), Real.coe_toNNReal _ hα0,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ← ENNReal.ofReal_mul hα0,
    div_eq_mul_inv, ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα1) (hp.nonneg i j))
      (mul_nonneg hα0 (inv_nonneg.mpr (Nat.cast_nonneg _)))]

/-- Row-wise Shannon-entropy concavity lower bound for uniform debiasing via
`InformationTheory.add_mul_pmfShannonEntropyReal_le_mix`. -/
theorem concave_pmfShannonEntropyReal_uniformDebias [Fintype κ] [Nonempty κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : ι) :
    (1 - α) * InformationTheory.pmfShannonEntropyReal (condProbToPMF hp i) +
        α * Real.log (Fintype.card κ) ≤
      InformationTheory.pmfShannonEntropyReal
        (condProbToPMF (isRowStochasticCond_uniformDebias hp hα0 hα1) i) := by
  have hab : Real.toNNReal (1 - α) + Real.toNNReal α = 1 := by
    ext; simp [Real.coe_toNNReal _ (sub_nonneg.mpr hα1), Real.coe_toNNReal _ hα0]
  have hmix := InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hab
    (condProbToPMF hp i) (PMF.uniformFintype κ)
  rw [← condProbToPMF_uniformDebias_eq_mix hp hα0 hα1 hab i,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype κ)).mpr rfl,
    Real.coe_toNNReal _ (sub_nonneg.mpr hα1), Real.coe_toNNReal _ hα0] at hmix
  exact hmix

/-- **Uniform debiasing increases conditional Shannon entropy**: `H(p) ≤ H(p̃_α)`. -/
theorem iconEntropy_le_uniformDebias [Fintype ι] [Fintype κ] [Nonempty κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    iconEntropy p ≤ iconEntropy (uniformDebias p α) := by
  rw [iconEntropy_eq_sum_pmfShannonEntropyReal hp,
    iconEntropy_eq_sum_pmfShannonEntropyReal (isRowStochasticCond_uniformDebias hp hα0 hα1)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := InformationTheory.pmfShannonEntropyReal_le_log_card (condProbToPMF hp i)
  have hconc := concave_pmfShannonEntropyReal_uniformDebias hp hα0 hα1 i; nlinarith

/-- Averaged entropy growth under uniform debiasing: `H_avg(p) ≤ H_avg(p̃_α)`. -/
theorem iconAvgEntropy_le_uniformDebias [Fintype ι] [Fintype κ] [Nonempty κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    iconAvgEntropy p ≤ iconAvgEntropy (uniformDebias p α) := by
  rw [iconAvgEntropy_def, iconAvgEntropy_def]
  exact mul_le_mul_of_nonneg_left (iconEntropy_le_uniformDebias hp hα0 hα1)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Strict entropy increase `H(p) < H(p̃_α)` when `0 < α ≤ 1` and `p` is non-uniform. -/
theorem iconEntropy_lt_uniformDebias_of_ne_uniform [Fintype ι] [Fintype κ] [Nonempty κ]
    {p : ι → κ → ℝ} (hp : IsRowStochasticCond p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hne : ∃ i j, p i j ≠ (Fintype.card κ : ℝ)⁻¹) :
    iconEntropy p < iconEntropy (uniformDebias p α) := by
  rw [iconEntropy_eq_sum_pmfShannonEntropyReal hp,
    iconEntropy_eq_sum_pmfShannonEntropyReal (isRowStochasticCond_uniformDebias hp hα0.le hα1)]
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hle := InformationTheory.pmfShannonEntropyReal_le_log_card (condProbToPMF hp i)
    have hconc := concave_pmfShannonEntropyReal_uniformDebias hp hα0.le hα1 i; nlinarith
  · have hneq_pmf : condProbToPMF hp i₀ ≠ PMF.uniformFintype κ := fun heq ↦ hij₀ <| by
      have hval := congrArg (fun r : PMF κ ↦ (r j₀).toReal) heq
      rwa [toReal_condProbToPMF_apply hp i₀ j₀, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast] at hval
    have hlt_log := lt_of_le_of_ne (InformationTheory.pmfShannonEntropyReal_le_log_card _)
      ((InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).not.mpr hneq_pmf)
    have hconc := concave_pmfShannonEntropyReal_uniformDebias hp hα0.le hα1 i₀; nlinarith

end UniformDebiasing

section NeighborPropagation
variable {ι : Type*}

/-- Every power `P ^ t` of a row-stochastic matrix is row-stochastic, by induction on `t`. -/
theorem mem_rowStochastic_pow [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (t : ℕ) : P ^ t ∈ Matrix.rowStochastic ℝ ι := by
  induction t with
  | zero => simp [(Matrix.rowStochastic ℝ ι).one_mem]
  | succ t ih => rw [pow_succ]; exact (Matrix.rowStochastic ℝ ι).mul_mem ih hP

/-- Every power `P ^ t` of a row-stochastic matrix satisfies `IsRowStochasticCond`. -/
theorem isRowStochasticCond_pow [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (t : ℕ) :
    IsRowStochasticCond (fun i j ↦ (P ^ t) i j) :=
  (isRowStochasticCond_iff_mem_rowStochastic (P ^ t)).mpr (mem_rowStochastic_pow hP t)

/-- Normalized `k`-step random-walk smoothed kernel `k⁻¹ ∑_{t=1}^k (P^t)_{ij}`. -/
noncomputable def walkSmoothKernel [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) (i j : ι) : ℝ :=
  (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j
lemma walkSmoothKernel_def [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (k : ℕ) :
    walkSmoothKernel P k = fun i j ↦ (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j := by rfl
@[simp, grind =] lemma walkSmoothKernel_apply [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    walkSmoothKernel P k i j = (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j := by rfl
lemma walkSmoothKernel_one [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (i j : ι) :
    walkSmoothKernel P 1 i j = P i j := by simp [walkSmoothKernel_apply]

/-- `walkSmoothKernel P k` is row-stochastic for every `1 ≤ k` when `P ∈ rowStochastic ℝ ι`. -/
theorem isRowStochasticCond_walkSmoothKernel [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    IsRowStochasticCond (walkSmoothKernel P k) := by
  rw [isRowStochasticCond_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [walkSmoothKernel_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) <| Finset.sum_nonneg fun t _ ↦
      Matrix.nonneg_of_mem_rowStochastic (mem_rowStochastic_pow hP t)
  · simp only [walkSmoothKernel_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ ↦
        Matrix.sum_row_of_mem_rowStochastic (mem_rowStochastic_pow hP t) i,
      Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Set of nodes reachable from `i` within `1 ≤ t ≤ k` steps along `P`. -/
noncomputable def reachSet [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (k : ℕ) (i : ι) :
    Finset ι := by
  classical exact Finset.univ.filter fun j ↦ 0 < ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j
@[simp, grind =] lemma mem_reachSet_iff [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    j ∈ reachSet P k i ↔ 0 < ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j := by
  classical simp [reachSet]
lemma mem_reachSet_iff_walkSmoothKernel_pos [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    {k : ℕ} (hk : 1 ≤ k) (i j : ι) : j ∈ reachSet P k i ↔ 0 < walkSmoothKernel P k i j := by
  rw [mem_reachSet_iff, walkSmoothKernel_apply]
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr hk))).symm

/-- Every node `i` has a nonempty `k`-step reachable set when `P ∈ rowStochastic ℝ ι` and
`1 ≤ k`. -/
theorem reachSet_nonempty [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) (i : ι) :
    (reachSet P k i).Nonempty := by
  have hsum : ∑ j : ι, ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j = (k : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ ↦
        Matrix.sum_row_of_mem_rowStochastic (mem_rowStochastic_pow hP t) i,
      Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one]
  by_contra hempty
  have hle : ∑ j : ι, ∑ t ∈ Finset.Icc 1 k, (P ^ t) i j ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
    by_contra hpos; push Not at hpos; exact hempty ⟨j, (mem_reachSet_iff P k i j).mpr hpos⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; linarith

/-- Monotonicity of `reachSet` with respect to walk horizon `k₁ ≤ k₂`. -/
theorem reachSet_mono [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : ι) :
    reachSet P k₁ i ⊆ reachSet P k₂ i := fun j hj ↦ by
  rw [mem_reachSet_iff] at hj ⊢
  exact lt_of_lt_of_le hj <| Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hk)
    fun t _ _ ↦ Matrix.nonneg_of_mem_rowStochastic (mem_rowStochastic_pow hP t)

/-- One-step monotonicity of `reachSet`: `reachSet P k i ⊆ reachSet P (k + 1) i`. -/
theorem reachSet_mono_succ [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (k : ℕ) (i : ι) :
    reachSet P k i ⊆ reachSet P (k + 1) i := reachSet_mono hP (Nat.le_succ k) i

/-- Uniform distribution over all nodes reachable within `k` steps along `P`. -/
noncomputable def reachUniformKernel [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (k : ℕ) :
    ι → ι → ℝ := uniformSetKernel (reachSet P k)
lemma reachUniformKernel_def [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (k : ℕ) :
    reachUniformKernel P k = uniformSetKernel (reachSet P k) := by rfl
@[simp, grind =] lemma reachUniformKernel_apply [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    reachUniformKernel P k i j = uniformSetKernel (reachSet P k) i j := by rfl

/-- `reachUniformKernel P k` is row-stochastic for every `1 ≤ k` when `P ∈ rowStochastic ℝ ι`. -/
theorem isRowStochasticCond_reachUniformKernel [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    IsRowStochasticCond (reachUniformKernel P k) :=
  isRowStochasticCond_uniformSetKernel (reachSet_nonempty hP hk)

/-- Expanding the walk horizon `k₁ ≤ k₂` monotonically increases the conditional entropy of
`reachUniformKernel P k`. -/
theorem iconEntropy_reachUniformKernel_mono [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    iconEntropy (reachUniformKernel P k₁) ≤ iconEntropy (reachUniformKernel P k₂) := by
  have hk₂ : 1 ≤ k₂ := hk₁.trans hle
  rw [reachUniformKernel_def, reachUniformKernel_def,
    iconEntropy_uniformSetKernel (reachSet_nonempty hP hk₁),
    iconEntropy_uniformSetKernel (reachSet_nonempty hP hk₂)]
  exact Finset.sum_le_sum fun i _ ↦ Real.log_le_log
    (Nat.cast_pos.mpr (reachSet_nonempty hP hk₁ i).card_pos)
    (Nat.cast_le.mpr (Finset.card_le_card (reachSet_mono hP hle i)))

end NeighborPropagation

end Papers.arxiv_2504_16929
