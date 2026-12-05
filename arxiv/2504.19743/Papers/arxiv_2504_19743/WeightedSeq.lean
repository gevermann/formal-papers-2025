module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weighted Sequence Banach Spaces $\ell_w^p$ and $\ell_w^\infty$

This module constructs the weighted sequence Banach spaces $\ell_w^p$ ($1 \le p < \infty$) and
$\ell_w^\infty$ over $\mathbb{C}$ indexed by $\mathbb{N}$ for strictly positive weights
$w : \mathbb{N} \to \mathbb{R}_{>0}$, equipped with genuine `NormedAddCommGroup`, `NormedSpace ℂ`,
and `CompleteSpace` instances inherited via linear isometric equivalences with Mathlib's `lp`
spaces. It also defines boundedness predicates and `ContinuousLinearMap` constructors for linear
operators between weighted sequence spaces.

## Main declarations

* `Papers.arxiv_2504_19743.MemWeightedSeqLp`, `Papers.arxiv_2504_19743.weightedLpNorm`:
  membership predicate $\sum_{n=0}^\infty w(n) \|a_n\|^p < \infty$ and norm
  $\left(\sum_{n=0}^\infty w(n) \|a_n\|^p\right)^{1/p}$.
* `Papers.arxiv_2504_19743.WeightedSeqLp`: Banach space $\ell_w^p$ ($1 \le p < \infty$) with
  `FunLike`, `@[ext]`, `toLpEquiv : WeightedSeqLp w p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`,
  and standard basis vectors `WeightedSeqLp.unitVec`.
* `Papers.arxiv_2504_19743.MemWeightedSeqLInfty`, `Papers.arxiv_2504_19743.weightedLInftyNorm`:
  membership predicate $\sup_{n \in \mathbb{N}} w(n) \|a_n\| < \infty$ and norm.
* `Papers.arxiv_2504_19743.WeightedSeqLInfty`: Banach space $\ell_w^\infty$ with `FunLike`,
  `@[ext]`, `toLpInftyEquiv : WeightedSeqLInfty w ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤`, and extremal
  witness `WeightedSeqLInfty.constRecipVec`.
* `Papers.arxiv_2504_19743.IsBoundedWeightedLpOp`,
  `Papers.arxiv_2504_19743.IsBoundedWeightedLpOp.toCLM`,
  `Papers.arxiv_2504_19743.IsBoundedWeightedLInftyOp`,
  `Papers.arxiv_2504_19743.IsBoundedWeightedLInftyOp.toCLM`: bounded operator predicates and
  continuous linear map builders.

## Source correspondence

* `GH-25-R-2-sub.tex` (Section 1, lines 145–150):
  definitions of $l_w^p$, $\|a\|_{p,w}$, $l_w^\infty$, $\|a\|_{\infty,w}$, and boundedness between
  weighted sequence spaces.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19743

/-! ### Weighted $\ell_w^p$ spaces ($1 \le p < \infty$) -/

section WeightedLp

/-- Membership in the weighted sequence space $\ell_w^p$ ($1 \le p < \infty$):
$\sum_{n=0}^\infty w(n) \|a_n\|^p < \infty$. -/
def MemWeightedSeqLp (w : ℕ → ℝ) (p : ℝ) (a : ℕ → ℂ) : Prop :=
  Summable fun n : ℕ ↦ w n * ‖a n‖ ^ p

/-- Definitional unfolding of `MemWeightedSeqLp`. -/
theorem memWeightedSeqLp_def (w : ℕ → ℝ) (p : ℝ) (a : ℕ → ℂ) :
    MemWeightedSeqLp w p a ↔ Summable fun n : ℕ ↦ w n * ‖a n‖ ^ p :=
  Iff.rfl

/-- The weighted $\ell_w^p$ norm $\left(\sum_{n=0}^\infty w(n) \|a_n\|^p\right)^{1/p}$. -/
def weightedLpNorm (w : ℕ → ℝ) (p : ℝ) (a : ℕ → ℂ) : ℝ :=
  (∑' n : ℕ, w n * ‖a n‖ ^ p) ^ (1 / p)

/-- Definitional unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def (w : ℕ → ℝ) (p : ℝ) (a : ℕ → ℂ) :
    weightedLpNorm w p a = (∑' n : ℕ, w n * ‖a n‖ ^ p) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `weightedLpNorm` for nonnegative weights. -/
theorem weightedLpNorm_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (p : ℝ) (a : ℕ → ℂ) :
    0 ≤ weightedLpNorm w p a :=
  Real.rpow_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hw n) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Pointwise rescaling map `a ↦ (n ↦ w(n)^{1/p} • a_n)` relating $\ell_w^p$ to unweighted `lp`. -/
def weightScaleSeq (w : ℕ → ℝ) (p : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((w n ^ (1 / p) : ℝ) : ℂ) * a n

/-- Inverse rescaling map `b ↦ (n ↦ w(n)^{-1/p} • b_n)`. -/
def weightUnscaleSeq (w : ℕ → ℝ) (p : ℝ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((w n ^ (-(1 / p)) : ℝ) : ℂ) * b n

private lemma norm_weightScaleSeq_rpow {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {p : ℝ} (hp : 0 < p)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖weightScaleSeq w p a n‖ ^ p = w n * ‖a n‖ ^ p := by
  rw [weightScaleSeq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (hw n).le _),
    Real.mul_rpow (Real.rpow_nonneg (hw n).le _) (norm_nonneg _),
    ← Real.rpow_mul (hw n).le, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For a strictly positive weight `w` and `0 < p`, `MemWeightedSeqLp w p a` is equivalent to
`Memℓp (weightScaleSeq w p a) (ENNReal.ofReal p)`. -/
theorem memWeightedSeqLp_iff_memℓp {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {p : ℝ} (hp : 0 < p)
    (a : ℕ → ℂ) :
    MemWeightedSeqLp w p a ↔ Memℓp (weightScaleSeq w p a) (ENNReal.ofReal p) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  rw [memWeightedSeqLp_def, memℓp_gen_iff hp_pos, ENNReal.toReal_ofReal hp.le]
  simp_rw [norm_weightScaleSeq_rpow hw hp]

/-- The weighted sequence space $\ell_w^p$ ($1 \le p < \infty$) for a strictly positive weight
`w : ℕ → ℝ`. -/
structure WeightedSeqLp (w : ℕ → ℝ) (p : ℝ) where
  /-- The underlying complex sequence. -/
  toFun : ℕ → ℂ
  /-- Summability of `w(n) * ‖toFun n‖ ^ p`. -/
  mem' : MemWeightedSeqLp w p toFun

namespace WeightedSeqLp

section Core

variable {w : ℕ → ℝ} {p : ℝ}

instance instFunLike : FunLike (WeightedSeqLp w p) ℕ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem toFun_eq_coe (a : WeightedSeqLp w p) : a.toFun = (a : ℕ → ℂ) := rfl

@[ext]
theorem ext {a b : WeightedSeqLp w p} (h : ∀ n, a n = b n) : a = b :=
  DFunLike.ext a b h

/-- Membership property of every element of `WeightedSeqLp w p`. -/
theorem mem (a : WeightedSeqLp w p) : MemWeightedSeqLp w p a := a.mem'

/-- Summability of `n ↦ w n * ‖a n‖ ^ p` for `a : WeightedSeqLp w p`. -/
theorem summable (a : WeightedSeqLp w p) : Summable fun n : ℕ ↦ w n * ‖a n‖ ^ p := a.mem'

/-- The zero element of `WeightedSeqLp w p`. -/
def zero (hp : 0 < p) : WeightedSeqLp w p where
  toFun := 0
  mem' := by
    simp [MemWeightedSeqLp, Real.zero_rpow hp.ne', summable_zero]

/-- Pointwise addition in `WeightedSeqLp w p`. -/
def add (hw : ∀ n, 0 < w n) (hp : 1 ≤ p) (a b : WeightedSeqLp w p) : WeightedSeqLp w p where
  toFun := a + b
  mem' := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    rw [memWeightedSeqLp_iff_memℓp hw hp0]
    have ha : Memℓp (weightScaleSeq w p a) (ENNReal.ofReal p) :=
      (memWeightedSeqLp_iff_memℓp hw hp0 a).mp a.mem
    have hb : Memℓp (weightScaleSeq w p b) (ENNReal.ofReal p) :=
      (memWeightedSeqLp_iff_memℓp hw hp0 b).mp b.mem
    have heq : weightScaleSeq w p (a + b) = weightScaleSeq w p a + weightScaleSeq w p b := by
      ext n; simp [weightScaleSeq, mul_add]
    rw [heq]
    exact ha.add hb

/-- Pointwise negation in `WeightedSeqLp w p`. -/
def neg (a : WeightedSeqLp w p) : WeightedSeqLp w p where
  toFun := -a
  mem' := by
    simpa [MemWeightedSeqLp] using a.mem

/-- Pointwise scalar multiplication in `WeightedSeqLp w p`. -/
def smul (c : ℂ) (a : WeightedSeqLp w p) : WeightedSeqLp w p where
  toFun := c • (a : ℕ → ℂ)
  mem' := by
    have heq : (fun n : ℕ ↦ w n * ‖(c • (a : ℕ → ℂ)) n‖ ^ p) =
        fun n : ℕ ↦ ‖c‖ ^ p * (w n * ‖a n‖ ^ p) := by
      ext n
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.mul_rpow (norm_nonneg c) (norm_nonneg (a n))]
      ring
    rw [MemWeightedSeqLp, heq]
    exact a.mem.mul_left _

/-- Map sending `a : WeightedSeqLp w p` into `lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)` via
`weightScaleSeq w p`. -/
def toLp (hw : ∀ n, 0 < w n) (hp : 0 < p) (a : WeightedSeqLp w p) :
    lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
  ⟨weightScaleSeq w p a, (memWeightedSeqLp_iff_memℓp hw hp a).mp a.mem⟩

/-- Inverse map sending `b : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)` into `WeightedSeqLp w p`. -/
def ofLp (hw : ∀ n, 0 < w n) (hp : 0 < p) (b : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    WeightedSeqLp w p where
  toFun := weightUnscaleSeq w p b
  mem' := by
    rw [memWeightedSeqLp_iff_memℓp hw hp]
    have heq : weightScaleSeq w p (weightUnscaleSeq w p b) = (b : ℕ → ℂ) := by
      ext n
      simp only [weightScaleSeq, weightUnscaleSeq, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add (hw n), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
    rw [heq]
    exact lp.memℓp b

@[simp]
theorem toLp_apply (hw : ∀ n, 0 < w n) (hp : 0 < p) (a : WeightedSeqLp w p) (n : ℕ) :
    (toLp hw hp a : ℕ → ℂ) n = weightScaleSeq w p a n :=
  rfl

@[simp]
theorem ofLp_apply (hw : ∀ n, 0 < w n) (hp : 0 < p)
    (b : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) (n : ℕ) :
    ofLp hw hp b n = weightUnscaleSeq w p b n :=
  rfl

@[simp]
theorem toLp_ofLp (hw : ∀ n, 0 < w n) (hp : 0 < p)
    (b : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    toLp hw hp (ofLp hw hp b) = b := by
  ext n
  simp only [toLp_apply, ofLp_apply, weightScaleSeq, weightUnscaleSeq, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (hw n), add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

@[simp]
theorem ofLp_toLp (hw : ∀ n, 0 < w n) (hp : 0 < p) (a : WeightedSeqLp w p) :
    ofLp hw hp (toLp hw hp a) = a := by
  ext n
  simp only [toLp_apply, ofLp_apply, weightScaleSeq, weightUnscaleSeq, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (hw n), neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

/-- The norm of `toLp hw hp a` equals `weightedLpNorm w p a`. -/
theorem norm_toLp_eq (hw : ∀ n, 0 < w n) (hp : 0 < p) (a : WeightedSeqLp w p) :
    ‖toLp hw hp a‖ = weightedLpNorm w p a := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  rw [lp.norm_eq_tsum_rpow hp_pos, ENNReal.toReal_ofReal hp.le, weightedLpNorm_def]
  simp only [toLp_apply, norm_weightScaleSeq_rpow hw hp]

end Core

section Banach

variable {w : ℕ → ℝ} {p : ℝ} [hw : Fact (∀ n, 0 < w n)] [hp : Fact (1 ≤ p)]

lemma hp_pos : 0 < p := zero_lt_one.trans_le hp.out

lemma fact_one_le_ofReal : 1 ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp.out

instance instZero : Zero (WeightedSeqLp w p) where
  zero := zero hp_pos

instance instAdd : Add (WeightedSeqLp w p) where
  add := add hw.out hp.out

instance instNeg : Neg (WeightedSeqLp w p) where
  neg := neg

instance instSub : Sub (WeightedSeqLp w p) where
  sub a b := add hw.out hp.out a (neg b)

instance instSMul : SMul ℂ (WeightedSeqLp w p) where
  smul := smul

omit hw in
@[simp]
theorem zero_apply (n : ℕ) : (0 : WeightedSeqLp w p) n = 0 := rfl

@[simp]
theorem add_apply (a b : WeightedSeqLp w p) (n : ℕ) : (a + b) n = a n + b n := rfl

@[simp]
theorem sub_apply (a b : WeightedSeqLp w p) (n : ℕ) : (a - b) n = a n - b n := rfl

omit hw hp in
@[simp]
theorem neg_apply (a : WeightedSeqLp w p) (n : ℕ) : (-a) n = -a n := rfl

omit hw hp in
@[simp]
theorem smul_apply (c : ℂ) (a : WeightedSeqLp w p) (n : ℕ) : (c • a) n = c * a n := rfl

instance instAddCommGroup : AddCommGroup (WeightedSeqLp w p) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  neg_add_cancel a := by ext n; exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  add_comm a b := by ext n; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℂ (WeightedSeqLp w p) where
  one_smul a := by ext n; exact one_mul (a n)
  mul_smul c d a := by ext n; exact mul_assoc c d (a n)
  smul_zero c := by ext n; exact mul_zero c
  smul_add c a b := by ext n; exact mul_add c (a n) (b n)
  add_smul c d a := by ext n; exact add_mul c d (a n)
  zero_smul a := by ext n; exact zero_mul (a n)

/-- Linear equivalence between `WeightedSeqLp w p` and `lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`. -/
def toLpLinearEquiv : WeightedSeqLp w p ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) where
  toFun := toLp hw.out hp_pos
  invFun := ofLp hw.out hp_pos
  left_inv := ofLp_toLp hw.out hp_pos
  right_inv := toLp_ofLp hw.out hp_pos
  map_add' a b := by ext n; simp [toLp_apply, weightScaleSeq, mul_add]
  map_smul' c a := by ext n; simp [toLp_apply, weightScaleSeq]; ring

theorem norm_eq_toLp (a : WeightedSeqLp w p) :
    weightedLpNorm w p a = ‖toLpLinearEquiv a‖ :=
  (norm_toLp_eq hw.out hp_pos a).symm

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSeqLp w p) :=
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨fact_one_le_ofReal⟩
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun a ↦ weightedLpNorm w p a
      map_zero' := by
        rw [norm_eq_toLp]
        change ‖toLpLinearEquiv (0 : WeightedSeqLp w p)‖ = 0
        rw [map_zero, norm_zero]
      neg' := fun a ↦ by
        rw [norm_eq_toLp, norm_eq_toLp]
        change ‖toLpLinearEquiv (-a)‖ = ‖toLpLinearEquiv a‖
        rw [map_neg, norm_neg]
      add_le' := fun a b ↦ by
        rw [norm_eq_toLp, norm_eq_toLp, norm_eq_toLp]
        change ‖toLpLinearEquiv (a + b)‖ ≤ ‖toLpLinearEquiv a‖ + ‖toLpLinearEquiv b‖
        rw [map_add]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun a h ↦ by
        rw [norm_eq_toLp] at h
        change ‖toLpLinearEquiv a‖ = 0 at h
        exact (map_eq_zero_iff toLpLinearEquiv toLpLinearEquiv.injective).mp (norm_eq_zero.mp h) }

theorem norm_def (a : WeightedSeqLp w p) : ‖a‖ = weightedLpNorm w p a := rfl

instance instNormedSpace : NormedSpace ℂ (WeightedSeqLp w p) where
  norm_smul_le c a := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨fact_one_le_ofReal⟩
    rw [norm_def, norm_def, norm_eq_toLp (c • a), norm_eq_toLp a]
    change ‖toLpLinearEquiv (c • a)‖ ≤ ‖c‖ * ‖toLpLinearEquiv a‖
    rw [map_smul, norm_smul]

/-- Isometric linear equivalence `WeightedSeqLp w p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`.
-/
def toLpEquiv [Fact (1 ≤ ENNReal.ofReal p)] :
    WeightedSeqLp w p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) where
  toLinearEquiv := toLpLinearEquiv
  norm_map' a := (norm_eq_toLp a).symm

instance instCompleteSpace : CompleteSpace (WeightedSeqLp w p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨fact_one_le_ofReal⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    ((toLpEquiv (w := w) (p := p)).isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨(toLpEquiv (w := w) (p := p)).symm b, ?_⟩
  have hback :=
    (toLpEquiv (w := w) (p := p)).symm.isometry.continuous.continuousAt.tendsto.comp hb
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hback

/-- The `p`-th power of the norm equals the weighted series `∑' n, w n * ‖a n‖ ^ p`. -/
theorem norm_rpow_eq_tsum (a : WeightedSeqLp w p) :
    ‖a‖ ^ p = ∑' n : ℕ, w n * ‖a n‖ ^ p := by
  rw [norm_def, weightedLpNorm_def, ← Real.rpow_mul
    (tsum_nonneg fun n ↦ mul_nonneg (hw.out n).le (Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- The `n`-th standard unit vector `Pi.single n 1` as an element of `WeightedSeqLp w p`. -/
def unitVec (n : ℕ) : WeightedSeqLp w p where
  toFun := Pi.single n 1
  mem' := by
    refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
    have hkn : k ≠ n := Finset.notMem_singleton.mp hk
    simp [hkn, Real.zero_rpow hp_pos.ne']

omit hw in
@[simp]
theorem unitVec_apply_self (n : ℕ) : (unitVec (w := w) (p := p) n) n = 1 :=
  Pi.single_eq_same (M := fun _ : ℕ ↦ ℂ) n (1 : ℂ)

omit hw in
@[simp]
theorem unitVec_apply_ne {n k : ℕ} (h : k ≠ n) : (unitVec (w := w) (p := p) n) k = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) h (1 : ℂ)

/-- The norm of the `n`-th standard unit vector in `WeightedSeqLp w p` is `w(n) ^ (1 / p)`. -/
theorem norm_unitVec (n : ℕ) : ‖unitVec (w := w) (p := p) n‖ = w n ^ (1 / p) := by
  rw [norm_def, weightedLpNorm_def]
  have hsum : (∑' k : ℕ, w k * ‖(unitVec (w := w) (p := p) n) k‖ ^ p) = w n := by
    rw [tsum_eq_single n]
    · simp [unitVec_apply_self]
    · intro k hk
      simp [unitVec_apply_ne hk, Real.zero_rpow hp_pos.ne']
  rw [hsum]

omit hw in
instance instNontrivial : Nontrivial (WeightedSeqLp w p) :=
  ⟨⟨unitVec 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    rw [unitVec_apply_self, zero_apply] at h0
    exact one_ne_zero h0⟩⟩

end Banach

end WeightedSeqLp

end WeightedLp

/-! ### Weighted $\ell_w^\infty$ spaces -/

section WeightedLInfty

/-- Membership in the weighted sequence space $\ell_w^\infty$:
$\sup_{n \in \mathbb{N}} w(n) \|a_n\| < \infty$. -/
def MemWeightedSeqLInfty (w : ℕ → ℝ) (a : ℕ → ℂ) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ w n * ‖a n‖)

/-- Definitional unfolding of `MemWeightedSeqLInfty`. -/
theorem memWeightedSeqLInfty_def (w : ℕ → ℝ) (a : ℕ → ℂ) :
    MemWeightedSeqLInfty w a ↔ BddAbove (Set.range fun n : ℕ ↦ w n * ‖a n‖) :=
  Iff.rfl

/-- The weighted $\ell_w^\infty$ norm $\sup_{n \in \mathbb{N}} w(n) \|a_n\|$. -/
def weightedLInftyNorm (w : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ⨆ n : ℕ, w n * ‖a n‖

/-- Definitional unfolding of `weightedLInftyNorm`. -/
theorem weightedLInftyNorm_def (w : ℕ → ℝ) (a : ℕ → ℂ) :
    weightedLInftyNorm w a = ⨆ n : ℕ, w n * ‖a n‖ :=
  rfl

/-- Pointwise rescaling map `a ↦ (n ↦ w(n) • a_n)` relating $\ell_w^\infty$ to unweighted `lp _ ⊤`.
-/
def weightInftyScaleSeq (w : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((w n : ℝ) : ℂ) * a n

/-- Inverse rescaling map `b ↦ (n ↦ w(n)⁻¹ • b_n)`. -/
def weightInftyUnscaleSeq (w : ℕ → ℝ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((w n)⁻¹ : ℝ) : ℂ) * b n

private lemma norm_weightInftyScaleSeq {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (a : ℕ → ℂ) (n : ℕ) :
    ‖weightInftyScaleSeq w a n‖ = w n * ‖a n‖ := by
  rw [weightInftyScaleSeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n).le]

/-- For a strictly positive weight `w`, `MemWeightedSeqLInfty w a` is equivalent to
`Memℓp (weightInftyScaleSeq w a) ⊤`. -/
theorem memWeightedSeqLInfty_iff_memℓp {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (a : ℕ → ℂ) :
    MemWeightedSeqLInfty w a ↔ Memℓp (weightInftyScaleSeq w a) ⊤ := by
  rw [memWeightedSeqLInfty_def, memℓp_infty_iff]
  simp_rw [norm_weightInftyScaleSeq hw]

/-- The weighted sequence space $\ell_w^\infty$ for a strictly positive weight `w : ℕ → ℝ`. -/
structure WeightedSeqLInfty (w : ℕ → ℝ) where
  /-- The underlying complex sequence. -/
  toFun : ℕ → ℂ
  /-- Boundedness of `n ↦ w(n) * ‖toFun n‖`. -/
  mem' : MemWeightedSeqLInfty w toFun

namespace WeightedSeqLInfty

section Core

variable {w : ℕ → ℝ}

instance instFunLike : FunLike (WeightedSeqLInfty w) ℕ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem toFun_eq_coe (a : WeightedSeqLInfty w) : a.toFun = (a : ℕ → ℂ) := rfl

@[ext]
theorem ext {a b : WeightedSeqLInfty w} (h : ∀ n, a n = b n) : a = b :=
  DFunLike.ext a b h

/-- Membership property of every element of `WeightedSeqLInfty w`. -/
theorem mem (a : WeightedSeqLInfty w) : MemWeightedSeqLInfty w a := a.mem'

/-- The zero element of `WeightedSeqLInfty w`. -/
def zero : WeightedSeqLInfty w where
  toFun := 0
  mem' := by
    simp only [MemWeightedSeqLInfty, Pi.zero_apply, norm_zero, mul_zero]
    exact bddAbove_singleton.mono Set.range_const_subset

/-- Pointwise addition in `WeightedSeqLInfty w`. -/
def add (hw : ∀ n, 0 < w n) (a b : WeightedSeqLInfty w) : WeightedSeqLInfty w where
  toFun := a + b
  mem' := by
    rw [memWeightedSeqLInfty_iff_memℓp hw]
    have ha := (memWeightedSeqLInfty_iff_memℓp hw a).mp a.mem
    have hb := (memWeightedSeqLInfty_iff_memℓp hw b).mp b.mem
    have heq : weightInftyScaleSeq w (a + b) =
        weightInftyScaleSeq w a + weightInftyScaleSeq w b := by
      ext n; simp [weightInftyScaleSeq, mul_add]
    rw [heq]
    exact ha.add hb

/-- Pointwise negation in `WeightedSeqLInfty w`. -/
def neg (a : WeightedSeqLInfty w) : WeightedSeqLInfty w where
  toFun := -a
  mem' := by simpa [MemWeightedSeqLInfty] using a.mem

/-- Pointwise scalar multiplication in `WeightedSeqLInfty w`. -/
def smul (c : ℂ) (a : WeightedSeqLInfty w) : WeightedSeqLInfty w where
  toFun := c • (a : ℕ → ℂ)
  mem' := by
    obtain ⟨M, hM⟩ := a.mem
    refine ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    have hn : w n * ‖a n‖ ≤ M := hM ⟨n, rfl⟩
    calc w n * (‖c‖ * ‖a n‖) = ‖c‖ * (w n * ‖a n‖) := by ring
      _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left hn (norm_nonneg c)

/-- Map sending `a : WeightedSeqLInfty w` into `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
def toLp (hw : ∀ n, 0 < w n) (a : WeightedSeqLInfty w) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨weightInftyScaleSeq w a, (memWeightedSeqLInfty_iff_memℓp hw a).mp a.mem⟩

/-- Inverse map sending `b : lp (fun _ : ℕ ↦ ℂ) ⊤` into `WeightedSeqLInfty w`. -/
def ofLp (hw : ∀ n, 0 < w n) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) : WeightedSeqLInfty w where
  toFun := weightInftyUnscaleSeq w b
  mem' := by
    rw [memWeightedSeqLInfty_iff_memℓp hw]
    have heq : weightInftyScaleSeq w (weightInftyUnscaleSeq w b) = (b : ℕ → ℂ) := by
      ext n
      simp only [weightInftyScaleSeq, weightInftyUnscaleSeq, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (hw n).ne', Complex.ofReal_one, one_mul]
    rw [heq]
    exact lp.memℓp b

@[simp]
theorem toLp_apply (hw : ∀ n, 0 < w n) (a : WeightedSeqLInfty w) (n : ℕ) :
    (toLp hw a : ℕ → ℂ) n = weightInftyScaleSeq w a n :=
  rfl

@[simp]
theorem ofLp_apply (hw : ∀ n, 0 < w n) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) (n : ℕ) :
    ofLp hw b n = weightInftyUnscaleSeq w b n :=
  rfl

@[simp]
theorem toLp_ofLp (hw : ∀ n, 0 < w n) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    toLp hw (ofLp hw b) = b := by
  ext n
  simp only [toLp_apply, ofLp_apply, weightInftyScaleSeq, weightInftyUnscaleSeq, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (hw n).ne', Complex.ofReal_one, one_mul]

@[simp]
theorem ofLp_toLp (hw : ∀ n, 0 < w n) (a : WeightedSeqLInfty w) :
    ofLp hw (toLp hw a) = a := by
  ext n
  simp only [toLp_apply, ofLp_apply, weightInftyScaleSeq, weightInftyUnscaleSeq, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (hw n).ne', Complex.ofReal_one, one_mul]

/-- The norm of `toLp hw a` equals `weightedLInftyNorm w a`. -/
theorem norm_toLp_eq (hw : ∀ n, 0 < w n) (a : WeightedSeqLInfty w) :
    ‖toLp hw a‖ = weightedLInftyNorm w a := by
  rw [lp.norm_eq_ciSup, weightedLInftyNorm_def]
  simp only [toLp_apply, norm_weightInftyScaleSeq hw]

end Core

section Banach

variable {w : ℕ → ℝ} [hw : Fact (∀ n, 0 < w n)]

instance instZero : Zero (WeightedSeqLInfty w) where
  zero := zero

instance instAdd : Add (WeightedSeqLInfty w) where
  add := add hw.out

instance instNeg : Neg (WeightedSeqLInfty w) where
  neg := neg

instance instSub : Sub (WeightedSeqLInfty w) where
  sub a b := add hw.out a (neg b)

instance instSMul : SMul ℂ (WeightedSeqLInfty w) where
  smul := smul

omit hw in
@[simp]
theorem zero_apply (n : ℕ) : (0 : WeightedSeqLInfty w) n = 0 := rfl

@[simp]
theorem add_apply (a b : WeightedSeqLInfty w) (n : ℕ) : (a + b) n = a n + b n := rfl

@[simp]
theorem sub_apply (a b : WeightedSeqLInfty w) (n : ℕ) : (a - b) n = a n - b n := rfl

omit hw in
@[simp]
theorem neg_apply (a : WeightedSeqLInfty w) (n : ℕ) : (-a) n = -a n := rfl

omit hw in
@[simp]
theorem smul_apply (c : ℂ) (a : WeightedSeqLInfty w) (n : ℕ) : (c • a) n = c * a n := rfl

instance instAddCommGroup : AddCommGroup (WeightedSeqLInfty w) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  neg_add_cancel a := by ext n; exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  add_comm a b := by ext n; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℂ (WeightedSeqLInfty w) where
  one_smul a := by ext n; exact one_mul (a n)
  mul_smul c d a := by ext n; exact mul_assoc c d (a n)
  smul_zero c := by ext n; exact mul_zero c
  smul_add c a b := by ext n; exact mul_add c (a n) (b n)
  add_smul c d a := by ext n; exact add_mul c d (a n)
  zero_smul a := by ext n; exact zero_mul (a n)

/-- Linear equivalence between `WeightedSeqLInfty w` and `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
def toLpLinearEquiv : WeightedSeqLInfty w ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ where
  toFun := toLp hw.out
  invFun := ofLp hw.out
  left_inv := ofLp_toLp hw.out
  right_inv := toLp_ofLp hw.out
  map_add' a b := by ext n; simp [toLp_apply, weightInftyScaleSeq, mul_add]
  map_smul' c a := by ext n; simp [toLp_apply, weightInftyScaleSeq]; ring

theorem norm_eq_toLp (a : WeightedSeqLInfty w) :
    weightedLInftyNorm w a = ‖toLpLinearEquiv a‖ :=
  (norm_toLp_eq hw.out a).symm

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSeqLInfty w) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun a ↦ weightedLInftyNorm w a
      map_zero' := by
        rw [norm_eq_toLp]
        change ‖toLpLinearEquiv (0 : WeightedSeqLInfty w)‖ = 0
        rw [map_zero, norm_zero]
      neg' := fun a ↦ by
        rw [norm_eq_toLp, norm_eq_toLp]
        change ‖toLpLinearEquiv (-a)‖ = ‖toLpLinearEquiv a‖
        rw [map_neg, norm_neg]
      add_le' := fun a b ↦ by
        rw [norm_eq_toLp, norm_eq_toLp, norm_eq_toLp]
        change ‖toLpLinearEquiv (a + b)‖ ≤ ‖toLpLinearEquiv a‖ + ‖toLpLinearEquiv b‖
        rw [map_add]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun a h ↦ by
        rw [norm_eq_toLp] at h
        change ‖toLpLinearEquiv a‖ = 0 at h
        exact (map_eq_zero_iff toLpLinearEquiv toLpLinearEquiv.injective).mp (norm_eq_zero.mp h) }

theorem norm_def (a : WeightedSeqLInfty w) : ‖a‖ = weightedLInftyNorm w a := rfl

instance instNormedSpace : NormedSpace ℂ (WeightedSeqLInfty w) where
  norm_smul_le c a := by
    rw [norm_def, norm_def, norm_eq_toLp (c • a), norm_eq_toLp a]
    change ‖toLpLinearEquiv (c • a)‖ ≤ ‖c‖ * ‖toLpLinearEquiv a‖
    rw [map_smul, norm_smul]

/-- Isometric linear equivalence `WeightedSeqLInfty w ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
def toLpEquiv : WeightedSeqLInfty w ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ where
  toLinearEquiv := toLpLinearEquiv
  norm_map' a := (norm_eq_toLp a).symm

instance instCompleteSpace : CompleteSpace (WeightedSeqLInfty w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    ((toLpEquiv (w := w)).isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨(toLpEquiv (w := w)).symm b, ?_⟩
  have hback := (toLpEquiv (w := w)).symm.isometry.continuous.continuousAt.tendsto.comp hb
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hback

/-- Pointwise coordinate bound `w n * ‖a n‖ ≤ ‖a‖` for `a : WeightedSeqLInfty w`. -/
theorem mul_norm_le_norm (a : WeightedSeqLInfty w) (n : ℕ) :
    w n * ‖a n‖ ≤ ‖a‖ := by
  rw [norm_def, weightedLInftyNorm_def]
  exact le_ciSup a.mem n

/-- Upper bound `‖a‖ ≤ C` from uniform coordinate estimates `∀ n, w n * ‖a n‖ ≤ C`. -/
theorem norm_le_of_forall {a : WeightedSeqLInfty w} {C : ℝ}
    (h : ∀ n : ℕ, w n * ‖a n‖ ≤ C) : ‖a‖ ≤ C := by
  rw [norm_def, weightedLInftyNorm_def]
  exact ciSup_le h

/-- The reciprocal-weight sequence `n ↦ (w n)⁻¹` in `WeightedSeqLInfty w` with norm `1`. -/
def constRecipVec : WeightedSeqLInfty w where
  toFun n := (((w n)⁻¹ : ℝ) : ℂ)
  mem' := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw.out n).le),
      mul_inv_cancel₀ (hw.out n).ne', le_rfl]

@[simp]
theorem constRecipVec_apply (n : ℕ) : (constRecipVec (w := w)) n = (((w n)⁻¹ : ℝ) : ℂ) := rfl

/-- The norm of `constRecipVec` in `WeightedSeqLInfty w` equals `1`. -/
theorem norm_constRecipVec : ‖(constRecipVec (w := w))‖ = 1 := by
  refine le_antisymm (norm_le_of_forall fun n ↦ ?_) ?_
  · rw [constRecipVec_apply, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw.out n).le),
      mul_inv_cancel₀ (hw.out n).ne']
  · have h0 := mul_norm_le_norm (constRecipVec (w := w)) 0
    rw [constRecipVec_apply, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw.out 0).le),
      mul_inv_cancel₀ (hw.out 0).ne'] at h0
    exact h0

instance instNontrivial : Nontrivial (WeightedSeqLInfty w) :=
  ⟨⟨constRecipVec, 0, fun h ↦ by
    have h1 := congrArg norm h
    rw [norm_constRecipVec] at h1
    exact zero_ne_one (norm_zero.symm.trans h1.symm)⟩⟩

end Banach

end WeightedSeqLInfty

end WeightedLInfty

/-! ### Bounded operator predicates and `ContinuousLinearMap` builders -/

section BoundedOps

/-- Boundedness of a sequence operator `T : (ℕ → ℂ) → (ℕ → ℂ)` from $\ell_{w_1}^p$ into
$\ell_{w_2}^p$. -/
def IsBoundedWeightedLpOp (w₁ w₂ : ℕ → ℝ) (p : ℝ) [Fact (∀ n, 0 < w₁ n)] [Fact (1 ≤ p)]
    (T : (ℕ → ℂ) → (ℕ → ℂ)) : Prop :=
  (∀ a b : WeightedSeqLp w₁ p, T (a + b) = T a + T b) ∧
    (∀ (c : ℂ) (a : WeightedSeqLp w₁ p), T (c • a) = c • T a) ∧
    (∀ a : WeightedSeqLp w₁ p, MemWeightedSeqLp w₂ p (T a)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : WeightedSeqLp w₁ p, weightedLpNorm w₂ p (T a) ≤ C * ‖a‖

/-- Definitional unfolding of `IsBoundedWeightedLpOp`. -/
theorem isBoundedWeightedLpOp_def (w₁ w₂ : ℕ → ℝ) (p : ℝ) [Fact (∀ n, 0 < w₁ n)] [Fact (1 ≤ p)]
    (T : (ℕ → ℂ) → (ℕ → ℂ)) :
    IsBoundedWeightedLpOp w₁ w₂ p T ↔
      (∀ a b : WeightedSeqLp w₁ p, T (a + b) = T a + T b) ∧
        (∀ (c : ℂ) (a : WeightedSeqLp w₁ p), T (c • a) = c • T a) ∧
        (∀ a : WeightedSeqLp w₁ p, MemWeightedSeqLp w₂ p (T a)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ a : WeightedSeqLp w₁ p, weightedLpNorm w₂ p (T a) ≤ C * ‖a‖ :=
  Iff.rfl

/-- Construct the bounded linear operator `WeightedSeqLp w₁ p →L[ℂ] WeightedSeqLp w₂ p` from
`IsBoundedWeightedLpOp w₁ w₂ p T`. -/
def IsBoundedWeightedLpOp.toCLM {w₁ w₂ : ℕ → ℝ} {p : ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)] [Fact (1 ≤ p)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLpOp w₁ w₂ p T) :
    WeightedSeqLp w₁ p →L[ℂ] WeightedSeqLp w₂ p :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨T a, hT.2.2.1 a⟩
      map_add' := fun a b ↦ by
        ext n
        exact congrFun (hT.1 a b) n
      map_smul' := fun c a ↦ by
        ext n
        exact congrFun (hT.2.1 c a) n }
    hT.2.2.2.choose
    fun a ↦ hT.2.2.2.choose_spec.2 a

@[simp]
theorem IsBoundedWeightedLpOp.toCLM_apply {w₁ w₂ : ℕ → ℝ} {p : ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)] [Fact (1 ≤ p)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLpOp w₁ w₂ p T)
    (a : WeightedSeqLp w₁ p) (n : ℕ) :
    hT.toCLM a n = T a n :=
  rfl

/-- Operator norm upper bound `‖hT.toCLM‖ ≤ C` from any uniform bound `C ≥ 0`. -/
theorem IsBoundedWeightedLpOp.norm_toCLM_le {w₁ w₂ : ℕ → ℝ} {p : ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)] [Fact (1 ≤ p)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLpOp w₁ w₂ p T)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ a : WeightedSeqLp w₁ p, weightedLpNorm w₂ p (T a) ≤ C * ‖a‖) :
    ‖hT.toCLM‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound hT.toCLM hC fun a ↦ hbound a

/-- Operator norm lower bound `C ≤ ‖hT.toCLM‖` from `C * ‖a‖ ≤ ‖hT.toCLM a‖`. -/
theorem IsBoundedWeightedLpOp.le_norm_toCLM_of_witness {w₁ w₂ : ℕ → ℝ} {p : ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)] [Fact (1 ≤ p)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLpOp w₁ w₂ p T)
    {a : WeightedSeqLp w₁ p} (ha : a ≠ 0) {C : ℝ} (hbound : C * ‖a‖ ≤ ‖hT.toCLM a‖) :
    C ≤ ‖hT.toCLM‖ := by
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hop := ContinuousLinearMap.le_opNorm hT.toCLM a
  exact (mul_le_mul_iff_of_pos_right han).mp (hbound.trans hop)

/-- Boundedness of a sequence operator `T : (ℕ → ℂ) → (ℕ → ℂ)` from $\ell_{w_1}^\infty$
into $\ell_{w_2}^\infty$. -/
def IsBoundedWeightedLInftyOp (w₁ w₂ : ℕ → ℝ) [Fact (∀ n, 0 < w₁ n)]
    (T : (ℕ → ℂ) → (ℕ → ℂ)) : Prop :=
  (∀ a b : WeightedSeqLInfty w₁, T (a + b) = T a + T b) ∧
    (∀ (c : ℂ) (a : WeightedSeqLInfty w₁), T (c • a) = c • T a) ∧
    (∀ a : WeightedSeqLInfty w₁, MemWeightedSeqLInfty w₂ (T a)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : WeightedSeqLInfty w₁, weightedLInftyNorm w₂ (T a) ≤ C * ‖a‖

/-- Definitional unfolding of `IsBoundedWeightedLInftyOp`. -/
theorem isBoundedWeightedLInftyOp_def (w₁ w₂ : ℕ → ℝ) [Fact (∀ n, 0 < w₁ n)]
    (T : (ℕ → ℂ) → (ℕ → ℂ)) :
    IsBoundedWeightedLInftyOp w₁ w₂ T ↔
      (∀ a b : WeightedSeqLInfty w₁, T (a + b) = T a + T b) ∧
        (∀ (c : ℂ) (a : WeightedSeqLInfty w₁), T (c • a) = c • T a) ∧
        (∀ a : WeightedSeqLInfty w₁, MemWeightedSeqLInfty w₂ (T a)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ a : WeightedSeqLInfty w₁, weightedLInftyNorm w₂ (T a) ≤ C * ‖a‖ :=
  Iff.rfl

/-- Construct the bounded linear operator `WeightedSeqLInfty w₁ →L[ℂ] WeightedSeqLInfty w₂` from
`IsBoundedWeightedLInftyOp w₁ w₂ T`. -/
def IsBoundedWeightedLInftyOp.toCLM {w₁ w₂ : ℕ → ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLInftyOp w₁ w₂ T) :
    WeightedSeqLInfty w₁ →L[ℂ] WeightedSeqLInfty w₂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨T a, hT.2.2.1 a⟩
      map_add' := fun a b ↦ by
        ext n
        exact congrFun (hT.1 a b) n
      map_smul' := fun c a ↦ by
        ext n
        exact congrFun (hT.2.1 c a) n }
    hT.2.2.2.choose
    fun a ↦ hT.2.2.2.choose_spec.2 a

@[simp]
theorem IsBoundedWeightedLInftyOp.toCLM_apply {w₁ w₂ : ℕ → ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLInftyOp w₁ w₂ T)
    (a : WeightedSeqLInfty w₁) (n : ℕ) :
    hT.toCLM a n = T a n :=
  rfl

/-- Operator norm upper bound `‖hT.toCLM‖ ≤ C` from any uniform bound `C ≥ 0`. -/
theorem IsBoundedWeightedLInftyOp.norm_toCLM_le {w₁ w₂ : ℕ → ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLInftyOp w₁ w₂ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a : WeightedSeqLInfty w₁, weightedLInftyNorm w₂ (T a) ≤ C * ‖a‖) :
    ‖hT.toCLM‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound hT.toCLM hC fun a ↦ hbound a

/-- Operator norm lower bound `C ≤ ‖hT.toCLM‖` from `C * ‖a‖ ≤ ‖hT.toCLM a‖`. -/
theorem IsBoundedWeightedLInftyOp.le_norm_toCLM_of_witness {w₁ w₂ : ℕ → ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₂ n)]
    {T : (ℕ → ℂ) → (ℕ → ℂ)} (hT : IsBoundedWeightedLInftyOp w₁ w₂ T)
    {a : WeightedSeqLInfty w₁} (ha : a ≠ 0) {C : ℝ} (hbound : C * ‖a‖ ≤ ‖hT.toCLM a‖) :
    C ≤ ‖hT.toCLM‖ := by
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hop := ContinuousLinearMap.le_opNorm hT.toCLM a
  exact (mul_le_mul_iff_of_pos_right han).mp (hbound.trans hop)

end BoundedOps

end Papers.arxiv_2504_19743
